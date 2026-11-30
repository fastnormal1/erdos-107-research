import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,false),(581,false)],[(1694,false)],[(2749,false)],[(1930,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10f700ba8730400e50f500ba87104007600e987504007400c98750403000002fc100edb670400e100fe9650400bf00ec9670400bd00ec9620400bb00ec9600400e70b900eb9600400b700ea9670400e300ba9660400e100ba9630400bf00ba96104010036e19c100000033c100db8650401c02ea18410090b600b9865040242d002e5d941002d41fc02a1d941002cc1f402a1d8c1002c4e00987650400af300261d8c10029c02e1d5810029402e1d5010028c02e1d481001c402a1d54100000007c1009875504007100e965504006f00e965304007b00b965604007900b965404007700b96520400a100c765004007f00b765404007d009765004006c00b874604006a00b874404006800b87420405802a1d14101900e96470405c03a591410018c02e591810018402e5910100188021d90c1001a401d951810019c01d951010019401d9508101400b8734040000010f0402a1cd4100400e963504000000ef0403a58cc100d00b963404038021d8d4101500765340401002e1c90100000027c100b8722040000006f0402e5890100000003c100876230402001d9498100600765240401001d948810000000bc1007651204058024c84c1014007321104048018c8541010006321304038018c844100c004321504028010c84c100800432110401800c841c10040032105040000008f0400c840c1 0x43ee1d601008bc32e1d601008c032e59601004b432a61201004ac2ea612010089c3ee1d2010089432e1d201004b42ea15201005c42e5d5201007fc2e1d5201008802e595201008a82dd95201003ec32a60e01003e42ea60e01007d43ee1ce01007cc32e1ce01007c42e1d4e01007c82e594e01007f02dd94e01004ec2e5d0e01007a42e1d0e01007a82e590e01007d01d950e010078c3ee1ca010078432e1ca01003a42ea14a01006f42e1d4a01006f82e594a01007a02dd94a01003842ea10a01004942e5d0a01006cc2e1d0a01006d02e590a01006f81d950a01003f42e5cca01006ac2e1cca01006b02e58ca01006d81d94ca010069432e1c601002bc2e9d4601006842e1d4601006b81d950601005f42e1cc601005f82e58c601006a01d94c601005dc2e1c8601005e02e588601006881d948601005c43ee1c201005bc32e1c201005c02e594201005ac2e1d0201005b02e590201005d81d950201005a02e58c2010058c2e1c8201005902e588201005b81d948201005802e584201005a81d94420100600fdba5040101a803b6e9410000003fc100dcba00402c036ea441001e818c03b6e141001e00372e08101600fba8404050032ea101001d81c8036e6101001d0032e610100600ea98004010032a60810000000fc100ca9800400fd00cb8700400eb00ea8750400e900ca8750400e7) (cond (Nat.blt j 3) 0x100eb89ebb58c864100eb3b18c864100eaba98c864100ea0cdfa58c864100e9bf94c864100e93b14c864100e8ba94c864100e83a54c864100dfb254c864100df2614c864100debd94c864100de3994c864100ddb194c864100dd2594c864100dcbf90c864100dc3b10c864100dbba90c864100db3a50c864100dab250c864100da2610c864100d9bd90c864100d93990c864100d8b190c864100d83950c864100cfb150c864100cf1950c8641001c3b72a4241006fc897b6ea4241006ebb6a582410099baa5d824100bcbb21d824100bc0aebaa1d824100bb8ae32a1d8241006c3b6a54241006bbb699024100adfa595024101cedc93090401a8eda930904063b718c24100abffa58c24100ab7a594c24100aafa590c24100aa7a594824100a9fa590824100a97fa58424100ad08c661d84241005dbb6944241009ffa5944241009f7a590424100000017c1edc3109040278e963109040276e9621090402e5fe321090402e3ec321090402e1ea321090402bfe9321090402bd98321090402bbf6321090402b9e6321090402b7c6321090402b5f5321090402b3e5321090402b165321090402afe4321090402ad94321090402ab64321090402a954321090401630fda9880401610fca98804013f0dca98804013d0fba98804013b0cba9880402370fcb8780401370ca98580401350ba9858040231 0x100d9bb6990e41011bffa590e4100da7b6190e4100fa3aa190e4100f9b2a190e4100fa3a6190e41011d8fce61d90e4100ce3b6950e4100fbe61d50e41010ffa5950e4100793b72a4a4100cccde7b6ea4a4100783b7298a4100cb3b6a58a4100ea8dcfb6e18a41011910bbaa1d8a41011890b32a1d8a4100e90db7b6e14a41010a3aa1d4a410109b2a1d4a4100d9fb6d94a410109ffa594a4100e8baa194a4100be3b6a50a4100cffb6dd0a4100febaa1d0a4100fe32a1d0a4100feffa590a4100fe7a5950a41005fbb72a464100bb4ccfb6ea4641005ebb7298641005e3b725864100b93b6a5864100dc3aa5d864100ff3b21d864100fe8f93aa1d864100fe0f8b2a1d864100aebb6a5464100ce0c87b6e14641005a3b719464100efffa59464100acbb6a5064100eeffa59064100ee7a5950641004fbb728c64100ec3aa1cc641004ebb718c64100ec7fa58c64100cb3aa18c64100cbb2618c64100eafa594c64100caa6194c64100e9fa590c641004b3b7288641009e3b6a4864100affb6d8864100dfffa58864100bebaa18864100defa594864100de7a590864100fa3fb0c864100f983f3b70c864100f93fa4c864100f8bb24c864100f83aa4c864100efbaa0c864100ef3a60c864100eeb260c864100ee3a9cc864100edba5cc864100ed325cc864100ec8bbe61cc864100ec3f98c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ca3b72e524100c9bb72a5241011d52efb6ea524100c8bb729924100c83b7259241011b3b6a59241013a92cfb6e19241012c7b6dd9241013d3aa5d924101683b21d9241015f95a3aa1d9241015f159b2a1d9241015e93dfa61d9241015e13d7261d9241010f528fb6e952410119d287b6e55241010dbb6a55241012d11f7b6e15241014e3aa1d5241014db2a1d52410139fa61d524101397261d524100af3b7195241011c7b6d952410109bb6995241014bffa595241012abaa19524100acbb72a4e410108519fb6ea4e4100abbb721ce4100ab3b7298e4100fed187b6e98e4100aa3b7258e4100fd3b6a58e4100a93b7218e41011c10e7b6e18e41010dfb6dd8e41011ebaa5d8e410149bb21d8e41014913bbaa1d8e41014893b32a1d8e41014811f7a61d8e41013f91ef261d8e41009cbb7294e41009c3b7254e4100fad097b6e54e4100eebb6a54e41009abb7214e41010d8fffb6e14e41012ebaa1d4e41012e32a1d4e41011a7261d4e4100983b7194e4100fd7b6d94e4100eabb6994e41012cffa594e41010bbaa194e41010b32a194e41010bba6194e41010b326194e41008c3b7290e41008bbb7250e4100ea4f8fb6e50e4100de3b6a50e4100fd8effb6e10e4100ef7b6dd0e4100de7b61d0e41011dbaa1d0e41011d32a1d0e4101097a61d0e41007f3b7190e4100ec7b6d90e41 0x1019861d650ac101b898fe1da4cac1018f61d64cac1018ba1964cac1018e61d24cac1018aa1924cac1018d61e550a81018ce1e54ca81018921a50ca8101aed0dd94a8101ab50ae5868101ab99e21daa46c1019da1d6a46c1019d21d2a46c1019ca1cea46c1019c21caa46c101b920caa46c101b89ccaa46c1019aa1ce986c101af9cca986c101af20ca586c101ae9cca586c101ae14ca586c101ad90ca586c10179218a546c101aca0ca546c10178218e506c1016fa18a506c101ab18ca506c1016ea18a4c6c1017961e50c68101a994c9d86c101a910c9d86c1019ad09d94681019a5a80c9d94681019f8c9d90681019f0c9d50681019e8c9d88681019e10c9946c1019d94c9906c1018d17fa1daa42c1017f21d6a42c1017ea1ea4c281016ae1d6582c1019b0c86582c10169e1e544281019a0c85d82c1018bcc9d9428101990c85942c101988c85902c101980c85502c100dd3b72ea64100dcbb72a5a4100dc3b72e1a4101598dbbb729da41015a3fb25da4101598dabb725da4101593faa5da41015892d3b6a5da4101583b2a5da41017b0d8bb721da41017a96d12bbb6a1da41017a16cbb2a1da410179958ffa61da4101791587b261da4100ce3b72e964100cdbb72e564100cd3b72a56410128d3a7b6ea564100cc3b7299641011fd397b6e9964100cb3b7259641011e3b6a59641) (cond (Nat.blt j 7) 0x101f8a1e99528101dce1d6592c101fd1dc61da552c101cd9bff6e3b0ec101aef61fb0ec101ef6597b0ec101eee593b0ec101ee6597a8ec101ede597a4ec101aab6a798ec101ca1bc76e398ec101bbf6df98ec101eaaa1f98ec101c89baf6e394ec101e9aa1f94ec101ea659394ec101bf1b976e390ec101e82a1f90ec101e8e59790ec101bdae3724e8101bd2e3698e8101eba1db28ec101ddaa1f24ec101dd2a1f18ec101dcaa1f14ec101dc2a1f10ec101c8661f10ec101dfdd6e58e8101df5d2e58e8101ded52e58e8101df1d9a1daa4ec101d921d6a4ec101b92196a4ec101d821d2a4ec101b82192a4ec101cf21d698ec101cea1d298ec101db9ce21da90ec101cda1ea58e8101cd21ea54e8101ad21aa54e8101cc21e994e8101cba1ea50e8101cb21e990e8101af61d658ec101aba19658ec101ae61d258ec101ce9ade1da54ec101ad61d254ec101a9a19254ec101cd1ac61da50ec101abe1d650ec101a8219650ec101be2a1f8cac101bee5978cac1019bae3690a8101bcaa1f0cac101a8e61f0cac101c85d6e58a8101bfdd2e58a8101bf552e58a8101bf9ba21daa4ac101b9a1d6a4ac101b921d2a4ac101b8a1d698ac101b821d298ac1019821928cac101af21ea54a8101aea1ea50a8101ae21ea4ca8101ada1e98ca810199e1d658ac1019961d258ac101b9998e1da50ac1 (cond (Nat.blt j 8) 0x1001867060c36fb2a281001865060bb6fb26281002060e007fa06188182bdbea98a0407f8cbda98a0400609f6fb25e8100183cdb8fe6b040061a2a5ff9ac10018f4d87fe6b0407b6da9ec6b040060d1ff76e3b1ac101fef6dfb1ac100183ea97ec6b040063a9ed761fb1ac10018e8062caa1fb1ac10018e60618e61fb1ac1001828b8dca6a0400609ae3725a81001824b8da96a040062f818a8a87c96b040062f21f2a5a8101ffb6e3f96c101df36a7b16c1018b371ba56c1018ab72b996c1018a3727996c101dd36a7996c101893723996c101fc1ee76e3996c101edf6df996c101dcf61f996c1001870a87e65b0407b1dbe985a0407afdbec65a0407e4b8dc95a0407e2b8da95a0407e0b8da65a04006192a1f256c1001862a87c65b0407f3987c65b040060fa1ea59681001861965ec4b040060eaa1fa92c100183d965ea4b0405e2dc6e94b040060e6597a52c1016fb72b992c1016f3727992c101ca36a7992c101e99dbf6e3992c101db76df992c1001828a87e64b040720da9e54b04077e767db8e54b0400608aa1f952c101d8f6fa6128100182396ec64a040776b8da94a040774b8dc64a040772b8da64a040060b21db292c101fd2a1f192c101fcaa1f152c100182375b964a04006091fba1daa52c101fb21d6a52c101db2196a52c101fa21d6992c101f9a1ea5928101f921ea55281 0x100a9540045068060f5fade9ddf4e90b98aea1d7292c16ed7343d9654c93b07a55086417fc001a81afb190864164a932a05691cbc1b003e37663bd592ac1cc1c03f725601597619698e1fec8988908881adc6d42a462600dc535043f71520110247a0b87fb63e002ea58e010600616601c05970b76c03b18d416dc77976f72367657843e301d50ca01ec5421907b1950e417ee00ee07f1281373b0b863280578c18880fd8748055c8400ec545044b439da2354e3c95310905ffc00bf42100ec435059b1be5307421080548575401f21f40bc3fe0b01aa3d06f766a63645fb54812e945565d800ebd1dc3f6a0e016c3f725e010fdc98805cbce99cbafdc9a042ea5ca010ba9738057fdf887a520fdc658043f7192011e91eb0b33f500fda8405fcde9c3f61ca01c97210906e3f71a810a362100ec6450403b195417bc63b62743b076432805ef42ea592010ba9658053b92a02e190a010b865480725908641c9654290415084201015f803718d410763108056e9ad08ea5cb0c6c17e200280da94f10b003725941a8c973a05fc59e8b886c9eac0060a5be9dc9d81084626d1af5b9001820dbfecaa040060ab6ffb268101ff01862dbaec9b040061df6ffb2281001875dbfea8a040366cbfda8a040061c76ff2a28100186fdbfe98a0400609773ea6281001823061af6fea6281019ef72faa2c1)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10ea0a44f80f0364217630a0418b40018a1520067ed1a0372a160185a964a056b8316a2890a00ec7a97af1e16a4ca8101190372a1201061f019f60ab0086431055e04ec64209041ecc0e77a47aada9fe3b04d002e990a010e0eca6439056b6df729a810f90fdb75804043812307606142a0fda84805ef13957e51c518d094184a947f4dfc18702bd2b72b5067b1ae4d7db6882ad7652930659802e191010ba0ba632805d9d9d53a42e1082010fca6580612a4ca81ea6542905df02e407b53fe5f242268de018692ae6b2351a87f802a5900106181d4538c07b34681f45f042060dd818672b44bc27c3fc2ac6b011215cf0a0d6a1d52a4ec11a37f201ec51987c97b8ff9637406194ac92e89e8fe8aa9ab81d8c82013d8f5ce43f29d601075430804150c42011f0769061adeedd698c681b8fca6a052e807aa3f35e73f73cdb4183e2a36a70fca748043f195201b7c654a0403f299010b74308052d09e9d298ca81060c004fe132060edaa000096432041f4197ee94320904053e17807b6b800fe4391df970fdca8804f996e8fa83f29ce0133f060c09d419ac062ec1b108c9dd39d0c49f54a46f55cd2942f803b299c107100dca65041bc1b83f298e010fca648040325900100c9650041973064e5abd9ec1c8182e26700a64310498802994c410fd8648053f92f0037219c10fca548043f721e01 0x106bb0187feca9219053e4372a0a010b27602f872400965370403259541060fddd855aa0aa3f23c1ab47320b82108041ae282a631a0418f9060ccd881d4c420100cf81e83997d9e98c98d882f030ba6548041b003ba0762108053bc025951416ac17472c0b1402e994a010dca65805ca3b2988641a64c93b07b298c6414c2148420117175ba62a040214c901094d14a868c2b0007f0ec061a839c1d90c6013e9b250e81fe4310904fdc9fe4b045f2df725a810a6012f46a00372a1810dc8658052f41dc1862442887842e194a0100b8654044f7a99486410b853280619324ec1075210804e8c1981f45d05c94942e44da16a50e81fe43209072a7f92c10002594c81063b419f873a005e8183600953220470628c2e994e01009654307b2995241eca9549046c037298e0132b7290f30002594cc1739ca9e65b042ea54e01066ad9a47ecf84187842903b2994e412f51a912800dc8ec1ae01a76003c401d080817e57eb0648418cdf00068b418645354b184a632a04bd8c889c3b194c641067dc18ae0b842180509d4c681000190c8c100763220418b10b763280401d8c901062c54c003195141ec65429042f3b190c241ec64319042150c2010b706a4eb2397b200b875004187700765200549d8c681c65e32b042e1486010c4cc81e1698ca81521005d8aa3b258c241ec9643905ac0187b) (cond (Nat.blt j 12) 0x10e6066d5481498196fec9651904bb41962128015e89989955a02fd206a815f02886955d93501ed65c68d106606506cd019b506c8019ad065dc196f0b93208041adfdc1a3b2a4c641063a42e4c42012fb2a50e4106c0ba9428046423066983721d20106e1fc754932b041938875c63b0540095323043a8000743240419c6fc1abb25086410002a50d010b9431805b44023656a173063c4032a58c123006a066901a6feca960907b2a58641eca962907b2a592410658bb2a59641064e4032a5941067abb298424153e1ba4b2065ed2b0c7bc7c18b3069fc1929064bd2c0d381a2622b0fe069a9eb1ea82d21f724e81379b7dc93a052c914c2a82dd4ca013e90668819240fd87580571b91e6da9fe6b057065b8fac4759431a042a7990c42412c000a943504fb7da94a0500019244a55330ba9758042ea5d20100e64350403994d41339ca9e63b04ceb2a7992c12bb0ac0b83208042ea4ca010b73108042ea50e010a94eb531960b050ca582c10b75318042dd0ca013b337d063b8193a754962b05d0a586c11af02df7252812afdc9fe6b07f9908641014902f818a9064f40194c8c106adbb2a58e411a327600a9652056bd4ec1a3e0649818e458db4b941a551d8ca810f406b0b8542804486152a4ec10b90e272e0f5060f42bc2c42ea16990a8106199cec68c01e606a00eca9705d8403254d41 (cond (Nat.blt j 13) 0x7fb2a5a41078ca9fe6b042f01a232a70db7508043b43a56ac1a200dc87580721f992c100ae01ab76b463a5ee27d281a67067fc19e92453acfec640907f19086412ecea9fc6b04a8802b406bb819a30a006d8819f969b701a2308ac41abb067062061982d0b980fec9619056e8380032a5c410b101ed818ac56a3a4066fc02af2a6187fea964906a5bf92c126256d27a061e419fa3f500ab01f81ae81a80672a762e309066eddf0e808c06ca642190419f2ca96439072a590641a96ec4b048f55a01876067d508000ba6438045fc7d818a22b60b200b76440401a07c9fdd8040ec21a81ea81af506af8196953e6f26f806cc019e92872c94cc0543208042ee15258ec100a859f418b1577067b8fd41928067c32a58c241a96ec3b045b418fa068811d4017a649e5ce83988eb2a58864130027c7a25366ea06ca02e10ca016ef067819dc1ab5065a909d8c681ca963190419e8181aa7060aea1318ec13ec066e419e5842961b04c9d84281ea961090402740658c9e09c725d08641181cc18252a5009c85b8d26d66e06ab019370658615258ac146f065983f6d5201189d09b661314ec1984c63b04306080ba8a809f81b41979c9754290418350659818d9fc012a0a327c065959f8bd018888018260199c1abc5c1a790dff419ba0a2a96c53b0419632f067a1fe060060900069dddbea1718ec13bc 0x46af2a1486413ae3b06bc067bc02a595416113a9b7da95a041a65009532104697b1948641fc6521906a1710ec1a85e63b0403b18d8106e2a52ef07b481a3374b852a041c8a949ef2550864107f138001b392fa0ec134069b825f106690494488006ce0be43bc1ba00689c3eca9539045503b13dc1af52fa5ff23a0e917d244b8418dec01a90b953280405fc2370e6184ad12f50e94f417a343b01ab11c3a8fc81a2b12f4760e80e706bc8bdc1b6f06dc41b34066fc1b36242ea54a011a9ec95219055fadf72568117507532080461c9e8812e075270063c04803e85dc030bc03913bc5d480e706ab3b29882410e5068c4390fb01a251290698c3881b2e066e41b300628bf99486410f43651a23670f70ba9548043f6dd2010f974ba62a055e09d09a950a586c106e12701888ba43802f01aa90e10bf067dc48c1a3d142f53a120bb06d8c1b655f016706ca0afcae53061f03c03c4d805f43d05f97815d05b85b214a986c1c85e63b0437214a01001b247c206a2e52bb0b70ff3d6f01a39061e03c03b402e9301bfd781b23066b819b8067a8a94210842010054324040210c90118b84aade884b81a81d819bb07c2e3061a81e661318ac1984c32b07fb188641060e4be4194fbcac01a320e83ff18c8241001afb5f10f607c0e00db754805d5258ec1017c935e013706be072b92af5ee0ab0ac0ae))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x106af81bf13702b4ecafe9b041e0a20190842012f70ac5b75b500c8642040321900107084032a108184a652a049c8885cc49a8ea41fc7a8cebb2194e4100af4aec01d9080147006ac4036b1f906f00965350419207a406acc1be6063a06953c372bfa6c132273b2fb068e9d218ca8146c2ec2b60018295695a53621a5071bc036613207d06fb81bbb06ef41a1d88399be0fb018281e674b441ab34be1c1ab70e80ee21e90c941aa30698594b0c6c1060225fec31090403b259413713731cca86fcaf41cf2a150e4106217a2e6542631b04006207706ed4182214b06ab52e01bb70e01e05cf99bc81be806de81a2506abc6063b81b6c291ca96539053fda068e8ddcdb4dbc7fccc86ec1bdf2e30f195086412b81760bd00cf41939064ac1a6e0b600cf01cc1bb178f8819240699500c18f65fa4b206aa4007206ec1d3bf3e10bb06dd41a3c475244063ec1923387ac1a64160ca96519057981af7ca9510904033806a9c1bad06ebdfe86e0f3bc3be6ea06dc819fd0065322046f8800753200403194d4113711106a8803b18c413a63ac3a80630a04ac2b73210ad0640699540a52b82ae542cc5b0033306a881c21542cc1a83bc9a95e63b0402e54c0111700653200596d4ca8106ebc032e06506e8d03b4063d81a37a96ec5b072a594241063998912881a7900cac1b6513146306e801ba27ed 0x17fe0ee3784b80a22a32632be22584a952a049fcbb18b48bc1983721920127a2e34223a107b00865330589cec9fcc1ba006db03de14a4c2c1e95210904394da4040197a441b31268315e0032a54c1001dc319086010dc6428041b2532e2f77f45a64e406cfc1d0c42016fffe5310904bef71bf96c1001cbb06ae4dc41dd426006cb593254e815a3107065c4806ca15cd5bdc85bec33732b43e93f536fa64c53b041974001b2a23d072ac1d0192d110071a4036e00c964205be4e805c55ad9d41b24001c402590d414e74f9065ac196d007632004af81b215686f4ca9fe5b047fec32090422ef10801b9d49cdd8196b0e13f7b7da96a04006e9ce80eb02ffb2590a41225000314c8c11d488ba4df7727f96c10bb222001afb22e4ac5704ee170068d4cb80072a01af2064060067a48dd2e52fd2f5f8c193f410854c2c10688c1a27068941d9086015b1587070dd2a57a52b419ed964c32b0485d082813e506c98e816d42a48ddd9fb2a4c2415b03be521930b04cf01b28865c32b040069f823b93b13740b10003190941069f31938cac1ec621090419f60076212041afd5725ae5ac37776673eca9fe3b04784db08b42ac9d804419302287f2071e41ae306fd951fa063b063ba7b8ec9653904cc8d89dace9cedc1bb1fec643905e806fb6bfb26812debee3f69a812fa0699cf00dd1ebc88c1a72) (cond (Nat.blt j 17) 0x107195706e903a819e956965fc49f02550ca017bc138085432805efceac5acf981977009643304cf47bc1aa575ba94a054ad4b41b6a06bd80321d401074c41a726200b85208047268348cfb24c4241119a0182a3ff328060802dd90a010b7621804197e06a84f980071851a50901c3b0e42e714be01e919cc94c8590a4c6c13f93e40ae06a8400bf7e93673b95b185ca64a04dd4073906bb01b6000cb752041c3c06f8ceccc803f6196011fa27a0628c23bf1aa141b68061cc006a841a7b75c932a0489c29f727f8ec12fd0019731793b7061ec2a800054322041b6e0b4066ccddc1ca70097545054b01950ca012644a71350b60a3965c43b0403b2a5413f63e23f407081fe5dfdebc1c312b73ae071b81b7006cd01ae0064fe5d70c6c1975c32b04c902d01a723be3b32f31a53b10683792f00a1061cc288072a3ad0da9658048ac57b97653be00ca650055d93b81c227f63a906698b84abcb943f6a1601002b43072d018a036e3a900c9652042bcee800ab072b81ae93a5071a51e8187e0aa073bd514e993c9ed1cc8ee41c7e06cd55d01bfe176109d169212a54e8106cf1c6ad0668418fb063f46a43f718e0142e0a62e200192f27b0608418270752a737b42d2a60a53e82e12282f001c801ae906cd41c6860032590c1064c54bd2d41869066841bfb42b6003fb25413e506cdc9064f87278 (cond (Nat.blt j 18) 0x10fdc848043f72d20139eaad7259281b4c872a042d50ca010b421080552a58e81542761b042e950a01004ad09d3e81b39070f9dc01ce3065a1b801b777282ee7e056a064899c10e5ca81b7f5726e4074981a6262a2f106ef42f5cc01a2606b83b259064106684c9d042814ae0b5320804cf6d7258e811240fdcb5804012540306dcc1b6542107a13632a060b9ee90cc032591c15eb071dc1a3d067ed88cc981bb600e075f048c1ce4101be106ec41b7b005421104ed41a670699419b96b306dd95a55ad4f41cfd7a9462068e49bf2a7952c100b1204f90608cbb81a3762f0c1d217e97e753f7bd4384607b52f0eca941904eecbd1bd8ba0c896b98c9ef81af32bf360066d81cb92e40fe0094f7068d58b41d772ac066dd3bc1a31323068fcbb01ce90fe0b764380401d9090110032a50c17b07ae3b7067d8bf41bad5b85ba43b37d43d2eb10bc0b909ed6a98b89981aef068b07f4aa0b8cad9bd10c51f0adcaeccf019b275b862a04afc0065c89997e109c1babec96549042a9bfc19f353975c963a041b63001ce10f606a06129f3b50a5432804a7f22fa7e406eadf89fa05804982e94ca010642a27f70f056f701c6b47943410fb86065fdff5ea4d996ed6fd4d41aae00c8650041b7306bfc032a148144bf89c8c80ca40073c94c1eb87d59650ca816232b0003bc2ea58a01591cd0b81c63 0x1ec96319057809941c23005e159c1bb6474062858fc52f447937a070a81da3070b0182d5b706e4720a94328041ba5072a9ef01bf706f941cc18a847d4b72ef1744690723f7066068c01a22b5c642a04fa02d48420106cbce840072f05d11c018295b306a46e56306e881ca77b9074b019b172906f81dc4cdd289fcc1abf7a30779c1a6f66b1255c1c265bb06eb9ebc1d690759c02e9d18123e0ba432805406fe1320c072f1fbc1a3f1c7c48d418d1cc98ba61086413d0b5c984a050aa586817be06aa4c973a045ac37290a01001cb416c0699d98c1bfe46847a066a5c854ec1bb876906de81c7f7b106207490cbcf06e981ab777b7a7060856ad1983f56cc1d3f237381bf2341dbfec96219045072d41a387e807494f0787ea06ea5e22f06019f7ba769725ce8100b4324043729520120595601f98460c22b0dc985805495ed419a741cbed725ce8101f8da9d8a519489c8d3b25842412326f672c0dc9848055bc87b126d325ce81001ca8068ec581643c7f557f43a0f15a7074cc8ae12a58e8106f94197c63606ffc1dae6fc06aa9db81bf177a52e073ddbd01bab73c32285a963a041b78076c41b6c071c5e8c1cf800ba756041b7b4e2376204e9ee819f018372d520167f62143d1ff22c06ba48adbbd5a4372d0a010db432806d3258e810121c36d4ca01213d87ec057d074a488613258e81))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x40078b41c7f52336730ee8d82a651a0418f17396b3077ec1ca8369217530a0400bc5cf565520066c5887b29d52410b00e5061c83f729e0106bbcde400789c1c790b950c5624fd0885fe061c8187032833d002e2a71946812d2295813ec6ec02a58d810638c18e1063a552ea468100dca64042e994601071d4e980341d770648402e5508100e9545041dfe071c06cc1df837d06ce41cb60053100041e300af00c9653043719460100dc964058fc1ab353567b6790b865180431d4ca01074cc192900b65420419a046c06af90b02d42cc186036842f002a0300c9651044b819fe064a9eb8dd01c3d6a4006a92995e419e7062cc183f06fa19c57a42812917070f8c98eb01db8070f1d9421c196d06cb41a2b069a57c5bfc1c34071c09d8ef52ac067000b7541042d5086010b5420804bdd9cc1c30272427310a041b3f006915cc1d3c06f8928018ad66b44c80c841c3806ec81cb77e9065edba41bf04b20d294a3220075431059c01c2d17d26f068f0b07252807e3b81a000f070d81db01a247e060dd7841e11f15c41bb0072d5f9c18ab669066fdcdc1aed7b1070881d3a4b006d99485d82c16f63af0719cee001d884013b306cf0ec617258a815243b417c07a0fdc858041b5fd41b25b5c874a0485d0c281669005ed5a81bb94770629198882f7070bc18305ba0714754a947c10372596013ac 0x4e98fb1ac888dbe81afe5fc5f81d0901b3406ce81b387247327220dca438050944a018b73ea00ca64104ef14df71bf92c13bc0dc6528051801ab675ba92a04f8c00743ab141a364fe06ad819f00f906c5a24323c1bb00731a06f63e61fd6f407253d12d4f74bc1321381c1aa8063c0c851bc2e14420163d06eda1698c681076d4192a080437438579439001c0b06eb03d41bc5f1bc8f89aa07e5bc01e2706857e53906fb41bbd0052101044a13c9de41cf6009643105cb8025949412fa06ed01bb21321e0072f1da5dac18ff063f4032a4cc11b71e04f047700c9636044e90864c2c1529dc6fe3b04eb86c43719520143206df01a2a12807542080400660eb0651726e83b867e06dd07bdb981aea077f4191e5740065317041e38073c1e072a81ca871f079ad23c1df13018f5062847adae5addbb41811ac1d737f9065a52b432d9460106780800cba6404206ec0c761072c80071e41e350729c7a81e2f0e706269b700372a44106016d076acddc019485c1081832060b81c2123d3e147c4b201abc3f72de010b543f10ce02e5ad0acc1c7101d0e2705a5afcebd9d41e30072881ca05565ca1c1de906dac1ce8501e6356b1e66bd06b844061e5b9518dfc529419b9063b5ac5806cbdfddabdb1e3069b418f5061c5cf58c41ce0072b01c62071c001d4800114182e3e406db82cc2ded3194a81) (cond (Nat.blt j 22) 0x1079c81d2f0748503f226907b881b66063f0aabaa594241381d22ea96219041c67062a81d6dea9510904183b25593aa590e4119dd0ee84b7c964a0432e0ca010a15ae01badbe41b63da6fe5b040073b81c7c061956ac4d84cad3258a810169c186d06e941cb8a96e54b0405a5381e75073c9188186306cefaa5946410ca96380400818a800a070f00241c63008071b001c1c7d00657d00eca92040115ec03b2a401002075bc023312f0aa078882882a56e06d82a08079a01e3c073941c7d435060d81d6606cb81be64ef3b8069c018e8061e0025d4cc17e7071f99cdfa41839327510a041aaa37b072a5fc002550d410dca838059e08b01ca30fd060bad3254e810b432080401280a307b5b122c72306c9d4112b93f81933062fdbcd9adcad1ed2a52b10b5bec2067fcee81a654eb06add4b59b51f81ae5072b01c3a06f994a50e018750b81270b7008adc881b261270a207a5b00d2b418be66a064c9bc91e9ca92a10b02846b9c90fd1bd80372a4c1481ab1077ac1e31072e14a01c682296f33ef3b306b841be4063061cc1c626734224bd4f30110a012507f1ac7223f206eb81f81e16b95a48981d3100dcba5051841d37101e2f62e3195281071941c0898ff8fb0ec99c81abe064d81cb11fe6f8427530a051b0012107c0745aa5655c02594541301e869dbf41e4884e91e94ec402588441 0x41ee2074d41c41bc1801cf5301cb9252981d730637e8007432604363f07e06c076f81ec1cac06ee41cd6d96941e01d19075a1bea6421905bc000a80a05ff0a145206ca41801d3207afd6e032e19201008651305f941dba4705b206f843951b041bfa0cb843805afc05fa07b0758c1898e16cc8d1e801a2606de032e15201854932b0400a0064ac1cb8073a81bad07b801981d2a075801eb7079cc19e54aa5c74a5068bc19ff0ca95480432a54a01563954e32b07a550824126d5774a7071c88bd6890060dc1d7853a0cb6548041e3006ad8007207a0740730739129001d90981063f81cb1075e41dba07b891d01d614fa00985330500cb853804193000da955041bff06bd432ea5e01832950b0418bf0649c1801c3772b071d81ba343356f398bd8ae94681842951b041b3d0fdb6280432e10a010ca642805aa81be457b069801a620cb6428072ff69a81001b10073801cf607a8df076d49066c6e32a5a810ca964804857a0b6063fd6e9c8c19fd06aa51941d32075e832a54e01071ac1b78da95209076a7f96c15ad0fcb748041e6d74b952a05a895801bba06cc15c55d1e9000630645bb201cb8073b81e7b5640648d6f42c2df2a5a81ea96539056ea9652907aa58c241a96e53b050e81d27401eb7071855acff890064303046253a8d77b01c756cd75b453d063f0032a59810ca6548041ce5)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10e00b94208042dd50a01076c9098c4281772067076954c5d4a4c6c1068fd1a000f00f16685f1066c02d819d406bd9bf1aa839832a58a015b106ff520a65e5068dc76691fd13c0ae076994941bb9060c5fa41aad070e41be51f30628ed72192812c2dd8820123c062a401908081072efaa5082411aab5c942a0400e96610ea060357a819a90af302813a819ed0a24e520306aad9650c681060b85b4063f0e70e8781aed182d50c601501f705e7066982b09078c0032ea441241f02ec1bf307c981b314a673773b22fb5ca94a057c52dc7c8182e635068d81abe4fa5f40a306ec065f862b072ec1cb55330ca93280400e365bb928c1ba009cd0b5ef070b000e16390e26138819e507a4bd7a3142dc1bef5e20668429c40785b7078ac1aa306c8c1b690608c18270639d3dd2d17e02801bab2254ae12e073a0b066952e58a1d6e50a810fcb7580406360bfea96549042cc1beb47e06b8c1da8074a01cfe073d8c079d41aed0689c19ad673067bc0218c801086320805d618ca81008764104299ddc606ddd7995a41ce006ff432a50e014b0da9fe4b041ba10ca65280432d94a01067a41a80063881d50c601069d5c9c00ad62a0ab3432e19601008654105c9819b66c32e14a010098531052a9eb1fd01ba4ea94319041865532076abaa4c4241852931b0400aa0ab6220a462107e06eb96ac196a070 0x56ec2dd48601063f01db7143131078949a10858c2c11f2014bc8590c281068d4ac806ba4f147c06ac12e401621616b913a4b5070dc18f566206bfc9886b89bc1c81da407d0680678d4844a819c3539220063b41e2d725ca81076c41b19d0384f1c013f1606b71380096437041bc1952c81c34063c93f849faa50c2410b100ea943041ca663d06be81afc075fc1e01dbd066f8e0686706382610bd063d84b6d325ca810b85408041bae009732104e077fad3214a811c1da9097e9c801aba071d94b801371386af068076e01f31638069d61f2a568100fdc8407aa54864162bb4c952a05c841aaf071c4ec406aa547210a052dbaa5c86414a7004bc4c1a981ef61286a7077d81c3b060075c81ad8c019b10c9421805b381ba200976130614a586c1076f49e077ac233076fd2f149d0c281752961b0615298ec10618d2808b41e2eea9740906d725d281004983fd9f849d7075e589c1d755f83fd4b624025508c129ba6df2552810ca97480529c025d08c1060f01dbf004883e99e41df607591d075d07f088c3b42d0c42012244a40063103041d0fd81839073852bc1dbc226e65420905d0a4c6c1075b2a5f996c1474003ec3f19ccc0ca9658051b81bf0062b92e838c1b81aba1fb167228074f56075b41daf5fb068fbaa58c641b7c965a06d7258a810e81b61fc526431a07aa50864132d) (cond (Nat.blt j 26) 0x41da3076bf69bf8ec1629006c06c5c9dca03841e23078c41faa6b107bc8ac4906ad9deae3259681b8ca95a04021d50c1527073ac0399514106bc01a7842a079cc1e3506ca01cb8076a41cfe5a467e079954a63b041e42e550a012afe6542190401a81a97201f52b6142e42bc1e296a97dd5c18ec0a0d82d0d1c1a74067a02c53d801a71a86ff0c1a7707eec1bb7102e02b9aa01f72078e81de87212b51f479c5828350862108042c85bcb141a72182c099401a507da8699bf403aa51410b50ab07894026194c16a40f35776fd2b11f06818e5602831482bc193356316c23aa590641069b819e20ab0ac4f0261063981e355e1527641a042a41a75079a0ab832a5d6012ac752941b04c9904281ea9410904017c17417d6f40ad0a3064b14f05941dbf0b8077bc1f7667d07eb81e25341cf6073b81ce40b9543806a57992c17a87aab7ca95a06d7290e810af0b75438048d9fdc1e2a077d842a3432610b041d3847a066a01b41dfb4eda97e64b0406ec06691d4e58ac106fad3a801736ea07913aa59024107e8c1dfa0b94328041d7b005c1b9c5a01d81e240678d485902c1078d56bea5b90ec10c1d74005b4595b901cc1e2107fd92ba1650ca8107df56b04d81d8016a16b6e21b727800fdcb4041e81dac0a5070077f99a92f6a5398ec10bc301c3e063f08075941e2f06ab04a81c54858c2c1 (cond (Nat.blt j 27) 0x5db849c3f41faa4402a591c166613e078e04c41dfe1c1e66078d9dbcc8c4c8be44073ac20748c6dc2d02c4a88076c07aed2b81df156b075daa5f98ec1069841eb6007cdda81e3512e0f900a9635052ad5a01d7300a9735041a3e07acc007ed07a1d9c28a3120079c01df45e59853109049060c81b018621dda08ec25710c18ea066901ce4007b47b9d943f81fe7079b81df246b6ee0f607506cc50d01eb4077a801ed7640f307a8429d5bc29819221ae01d8c7b079002a150c157b00a9547041cbf07116a0f70078c7881de11381b517a16806cc8187a9842109041de430a0079dcf81df50f70ed06306206fd81b3006ad8283a07fe8180aea96209046baa5b8cac1008620204286b0a1a568c19ff076d01eb812a07aa01dd4077a9cf65a90ca816ef078b432e08201da4fe3b046acfc4192c061809ea42109044fc4548632a0401be1b67355d906ab41ff106c9c3b8390196939cdc1e3a078a0196b184f45a04bd3941cf70d6d4286f06c07666d076e86a01ea4079f0183d17f0754218041e007331b40b0528631a054a1906814bd0e16018ef4b007988183943c6ab06401cc1cbc1de7078ac1e39079b41fb206af9e89ec01cf6350daa5790ec10cbfc1d29076f81cfb063ad6bf69bf92c15ab7b0006d9cb1cb41e3677f52f0bc07da41e2807ebfa9950e41ea9543905eb4a2d9538cac16ae 0x41ea107abc1ff97f8062996a01d6c0a3078ac1d344ac076815f81bae7200a1064981e790799d8e5ca8298cd832d50a01070bf2ff69681001ff013c079f81eac0a0942a41e3a066181ff4071841baf7f50608d7fc1d6900a9545042e5502010a00affe65409041d1e99d214ca810a0bc1e724af7a12743286cb5ee0089889ddf84dc4b41e7972744406da84b96073f019ba5e61ef096d86990f9e80cacc9c7dc007fa8899df47f84d84b03541cfb12d0602c187929bdc1ff4061a428db1a627206a77f1751b706dbd0a18c681007f1e24187721bd424fa007ec88dde8d204cc4a41ef70a2a87ac19ae5fa064e1d061d870098751041ea25b11a177b0b926e322b7ca94a052a1690193a07af4456e074e81d3e7ee1256f70fe0ec7e8b4c853a04ba8898c914c9842c15a4522007f47f9dd44b81e70079f81ff76fe0a57e90ea074ec1d51ecc881b790eb007d9dd07f44b448c1fb05c84ef061801e6f07fd81d76075a81d6e0a20a617a0a37760a4269007f1dcc612c12207ebd61d9b13b85901e3e13707ab81e7a079b01e3c7753292fc138101ef00a28c7902a032ff00b54340419fa3264fe0a5007e47e87c9dc44a84801eee0a2847881e3c1356fa069ed3c12cd6a43815c03a01c710bf3202fe007e5dc01e3b1340ff074984808073b82dca9802d509011262b616c63612706d955b801f7)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x11a6142e19420163c659210a041d32074a998019e227e5271f73fa628122606ef59f40062f019ac070a002601c9988f81aeb4032a58601068f81a6007fd81b2606ea81de4071c81b325b407ca41ee507cac1eed075a818f65bd5be063d018fa231061d8182e060a8689ed46b479c7f41aae069901a6263a853961b04307c81cfc197d4ed5e75f306453a0dcb75805cd0eb002620e213f5e7066d5dd4372dd2015e50e807ac578c197600323700fdca504023e16e1644c1ba3076f41f24081e3a06a9c18ed17b008d48f4416d163481c6a06b882f455e107ab419e806e881972355906f07072c81a3807c8428ad07c8c1ebd0a0d82e484201633073f44c1cdcd812ced32a4a8133b7ab063c0182a075801d785aa4b85a87a106ee83887d8023a085a8580f072bc1eac0b14e37ff1bc008c48e4e16913f06c98286a143a41bfa241ee106df81eff0758003590d4106af432a5ce01072b01a3207bec4d17994b4472833a062985ccd91e9c18ec078cc1d3c76a5a65bc77d07bcc5e01970cb7d64b056e4023516513b281b2207af41caa076981a34061985f4022e07fe08d05904e89072a4282d0aa06cdc7b01a311178c1b210098643041a2c06de01ef90098631041c3f079c87f868c19bd0638c1dc1e2e629008c45844dc600da965041afd07cd81dbb07ae01b7507bd82829079c85ac02ea5581 0x185ca62a043fb21201140060981c8cfea9639049bdfeb73faa2811c1bfe079f5bc819f407e9402a4208b03c0192b547630a055a41bfa00182006084a84a881b4726c07ab01f7226907eb028ec3c1e7e0a3a81ea00e50e60065201041e79005420604ea96fe3b0489e1728ca817f20dc85480402a41aa23b081f6c06be41ea6078c4193f0a2ec1f2e7b007ac0038a8ca801986d01e71060e061a9060f028e3079e41e3a065901c3407aa50c41a640fec87804407df99d12b01c396d0c81a3d0828b907d891cd1c807f80729818f6215430a0458c07f529fd8727f2760620a2fc1e75068c86c01e6d3ed23d1a5070c1455d0a1ac29321bc1f3060d02e188601064fc1ea4068fc0250c4c10a2fc03a98dc1079c019e5068cc1e6c7acdcafe3b041ca086ca32a0479d9ac1ba54c00c1eaf0020a09c0081fb4011080275581cea26a17b1a60a2d430798c1e6b1b2068a01e266e3da9f53b051c01e64079d01f6c066f41a3307dc01bf34691f701fa89cd6381ce81c8a85e49a027a647876e072f81cbc67d07b9c7d080a1e88c41fb8253013272341ce7267075fc8a4506fc41b7522c066b402594c4100965410418f16f107ce01f30075fff9508641064a818a86fe1b701f95126e241ce31740a18498c1d7b00ca9640418261ef22573266807cb41bfe1af00fea95041fb507ec488b72ffaac1) (cond (Nat.blt j 31) 0x107ceea1398ec15e45f507e9978c18215f05ef5f100a07ecc2002bcb9c1ee8099141801e71066841b3907ec0006188bac807ec41ee52e0fea960907aa7d8ec106cc88980060fc1c8b80ba052bd07eb81b392af07da01eec07b9198418b16bd0a3855954b820f45be07ce01906c95d019c0060f8b9c407eb41ee32bc06ce85d828f807dbc1ef117717f42e7b885ca94a0419652d6901e69c87e63b041b3207ea40060e828a8060ecaec29c292606907ae01845dca981eea07b981fac2a316159ad4507db001950c4108643280402a5914142806ec01be616f1a417e07eec1903f41a01eb1067001a4aec1837060d8adc28d274a84a881ee207ea09fc1f741794cd077b5cdc1bff0a4881941eb40a5cc1eac2aa0064313041f7d0c2150c60122b06f8c193d6fe57c14343064406407ab800662b8065060d0ad418332b40a0689f81f7b1783c9fc1ebf07e949f01f7117607cbd007307ff8a077a9cd01bfc0a3fc1881eb10a3f41eb312921bf471a323d121064f15ec40fec858050b97a64e32b041841eab001830060c4ac41f5727b0a3f1f07ab81c296ff07eca1f28ca81c87e32b05e07aa002b20602ae7c1e8182e060b5427807dd45c89e41eb9281b41ff807791cb81bf607dfc9d81f29123b8ca65a05aac02150c41071e1b941f6916e6f51c03fb29410a3d01eaa2c1faeea621090613298a81 (cond (Nat.blt j 32) 0x1062808edf061a81ff21c807fa01fa62840ed0a2dc20f26a12ff072e5adc1fa4073f5b881ff00619d8c800a3fc19a2064881824fe65439040062a0ca41fef101ff72380c3bc3c428fd066802938064801822073eba6150e4144006307fb40190c841071fcbe436b1072cc1cfb07df81fea6bc62c0618400629132ec4e70a08c007f808d00194c84167800ca4c8418a10ed32a322071edc5c19e3067a41db907084187600dc984041e360063205041e2d006320304bf028aadcafe6b0418a56ae1610bf2231a644d5fc5bf07dd81a3b063d420e60a4b419fb0658c7079ec0061ecc94187c078c8be81e30b7ca63a05a88018c4041626081fa322b079819c00322078bcbdc29a520cc52f00194c401014061dc2ac2861b8c964a041fa563c6a20a4a0193c7fa2eaea8421904372dca017750a5a8206ae9ab05a818f4007f82b81f6ea96fe5b0402fa061c4bc8e07e8828762ef0a0ec1fa423d16b0b8543805882617992c1060afa5d0864107ecc1a300c1e680b57e8065980061b4b817841822078e4007df4b801e66678002dcbd0bb8186000fdc85041fb7727077e02876061d018720ac00d8734042f0286e077ac360c8201e9732090402ef0792e70cba0186607481ab81be6075a8293106690b901fb32e22b706c981f6f16d66807ddc18b8062f999c1f6d06488192617b07dd5b901b205645ec 0x13e5b294e8186ca53a0613294e81061a0ca4192627a2b6560062a4287b07ff5fea95409042e10c601b8c954a0400f706394dbc28c18e636613207681cb828571250a2c01e7c079e81e7436406a3372e1f298e810689d8b1a98293c06be4193d0a5dc1afb066add941869ea85219041c17e8d85ca63a0613298e8118ca8ab8283300a6530041ff4079e402950d4107afb72bf96c1b8ca54a0599000f107f986b81ea373b003b418bb12833c365062f03bcceccf41e4cf86075d9c901e7233a32d077079a81801e70070f01de00a2e4d0fb0a29828293381c1b7c0798999c1fe51e3668201fed0b024a07f8ee3299281287c01fea73906dd61729ce816600bf84ca73a059a437210a01061d19880360337062d83a048cce818b73380f60a2841e6b07207995b241e6d335070dc1dbb21af01b39078dd98c297d0a090ccc3721ce0106dd81fbf1bd00a6535041fe60a987ca65a0402990d4107eb21f299281547610a041fe022006dad8c18bc00e1062bccc03f03bc287a0ad072a81ac1982976078c03079901e3e4146b5b8ca63a0400e23370fa06b075a1bd81dfe070b81ca876c108f4bb89a018ec2f5077f0182c0f50f70f0077b11c0293e74b862a04186c72d065cc1831077fc1e21728061941c6d074cc1fe0720e543109040333062ac3dc1a0c07fe81c770729419818419ed067cc1c2b))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1065dccac0065d4ddc0065d41ef300197307ca003f407cd40065c84c80065c3fa99024100196f6fb00196e3e000196d27900196c36900196aea631090403f22f8005ec18fe00fc0dc801787ac005e436a5ce0100fb0f8401760da95380403e93a1005cc36a50e01005bdae003e52f6005b41834005b0183a005ac2e98c601003d02e884201003c9df400f17b4003c018b7003bc18ee00ed449c0064c05b80064b803fa994100ed8dec0064b003aa55410019297800a5c802a194c100192722c00192500ea6450400648c03a990c1004d002e9908100296b00a763304013000ba6260400a59c029d84c1004b0e8c18f9063e8598de81ac1db4073d01c7a5428697fa56707388286706988907fd4aa4aa86c818b9079e086a15ba0a0fc19a80d9841a4bec286136d062bc1eea07b9a1f290e811800b512c1643780a0f419a606980296f065c01ca8076e1c7781e955cc18bbaa150e412edea4310905dae17290e81dcafe4b0401253730b0126063c9fcc1cbb062bc187723a7f706cd41fec0606b40048c18f137213e0af076b0d53f0a0fc1a3406373a0798837218a01073ac4c028bb0a5bc50c286207aa41ead4e1f294e816b10a6881dbe066d818740c1f190018ef3781230ac337074ac1931064b5da98d81e61076bddbc0063b4db8ddc4e818ee0a5b003a995c10a0f1dc4283e32e07a941ea9 0x42aa30a4dc192c4018ae0c4c41be006e801e240a10a40b117f06c8990a8c6c16250029710a5cc39870a6a4297b00874350401d0c481063a42e4217b16a17a1fa0a4f41daa0ac073b000790a73c3bc02a584c1fe64319041cad6439400a5b5c0e00c20aa0a5dc2d4590290c072981fb6060bc1b6400484287c0bd0a5d858c1d4b0eb07ed418281ec061587d4d904cc4c800a5ada1200f40a68c3b82dd8c601061076075fc5d02c0296c07c066e81ff507fc44b51007849b001e02b4008d8bcc0234336006f52995d4023026b23e008c81a20009a51f46840230068e804a4068f4026647a13c0019f9ea9f65b04047706984047f369011d49844880067d3aa7d92c1011c81aa80019f13250019f02ff0019ef46a011dc9dc047687ca94a0401fd75ba64a040067a49fc0067a1adc00679cca00067990c4006794c84046312b011884ac0463761007cdbc8046177001180894043f33b010fdd9c043f070f8043d3f3010ee14a506c1010e4ed80066dc1ce3010d81cfa0019b5fea9659040433074940066c9c940066c4df40430075e00066bc6ac0066b8fd8042d077c40066b3faa50e410019aa3fd0019a827e010a01e3c0019a7fea9629040425079fc006693faa586410019a23ff0019a12a8010801eb600197f32f00197e37a00197cea643190403fb07b8c0065e8fac0065e4bb80065ddfd40) (cond (Nat.blt j 36) 0x177d0a1d0286c1202231037214e01004a0296b0c28720a1a8e8c887217992c11217a50b20049930a5ddfd019e81ad0ad1b72730b21ac120063b0be401250a5a029aa0fa2829bc1ec0f90ef0a917b072bc1cab72d13a0dc7528041ac18ea0629047a20b5121068ac1c360c4c9d72992814225370048829a72fe0f50ed0a6c4ff43840664ec8521907217a92c10f263b0a6b9498c42810bd3f9171062ec5c81c800fd0a5805b01a321b63c8183c802a58dc10a6cc3c03981ca017207299c91be5fac3bc2af200754220401d50801060078e802e1500122f63c003167068b4a0a8ec3e02969106c41882a2a1271ac17c1e60adb86b48d029ad0fdb73804398296607cac1c757c2aeb0a5b818bd17d22d26407d84280efc1cf912e7bd7e57ea17e0f11a80a3005941a2b203d829670ab803faa16010a8c46b9f1310ae0b90b606112400a963304585300a9623041ec1c6307fa42ae776b0a5a8183d06abc1cf506ab5f8430a589b761062e41d214e986c15c1c829a5072e81e01dc68c8fdb0018c1901be5c87e65b044b4182e23207fd05bc00aaec3f6d96010a5cc2ab80a5ec4901a83801c6e12207e884e44802f07875ca2b041804884a82f82f46882e5482010a50a263f99482410fa0f713207f85d060d02aeb87ca54a0418cf9fa9508241330003a03f829750640ba071a03f02dc2aa5 (cond (Nat.blt j 37) 0x41878073e41c3f163002b341ad5320bc1f21291630a89c2a250a1c83c479c286e0bd01a2265c58029fc08af42ec4b03004fc29fb4820ba0c01230e50adcc29e60a2c41a68004f501700b70a1a02e190e01202ba3064d42a220b8653804196f066e85c45f040adc029e30699428ae432510b0721b952c11611be074e0007f87b219524106ea8c95042811bb13f074ec01680a1802bc1a280dc871805fc04d0707fac1bf3270142074fc18fc06e8c4cc18a5073841ce313e175176074f41ffb1b906491cf001a50acf068fa50c42411b2063f01c750b3064861b290e810018e9066c81c7100754340449c1ba00029ea07cac49c3e998c1d9082010a716e068ebb2190e41070ac1c69063ec6c4192517907f941d35136066b9094c42810f80a7a40102afd1761f00a10a9a458c5941ff31387770f20fe00a96530429ef0a8ec1d3a075903a4283a1310a78c7b4790390a9818241e7c84e53b046d028350a40068c3faa12017c7b029765ca8df88183c00dc8740479440eb0e80f60f307e16113e072881ca00a0a05a059c1e4187b842a61b05eb41b351e27afc84e63b04a7fe2290a1e800a08c371cca0112e0a5fc79c1e02a60284f47881c22070909a801d4c98100c7534051d058458823281e20a6943d01d3c77f063c8dfc6c84a1ea82ec00750a8f4297c1bf2670a5b87904dc6e49101d0c8201 0x400c2200086b401261ae142b3e0a7945d04b84e44d84ac2a2b1210add82a6b0a1a85b01bf6062f94c41b2e0bf10fd44c427e2064e83d43f85d82e42a211aa071f9fb818e8063d03bc3ecc8c1a360f20041731381201ad12d0a8a8286906fd418e016a0a790287f532960b043885e40085c44d83f86ac4ac2a280a19c1bf3062f84a029ea1680a2c418e30e617b006a44901f7e17d0aee428261a4008a1c5330a18c31a61a507ead2dc5c84882))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v581 : CC8.value h 581 = h 2 4 5 := CC8.value_turn h 2 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1694 : CC8.value h 1694 = h 6 9 14 := CC8.value_turn h 6 9 14
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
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
        exists_eq_left, v1694, v581]
      cases h 6 9 14 <;> cases h 2 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1694]
      cases h 6 9 14 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
