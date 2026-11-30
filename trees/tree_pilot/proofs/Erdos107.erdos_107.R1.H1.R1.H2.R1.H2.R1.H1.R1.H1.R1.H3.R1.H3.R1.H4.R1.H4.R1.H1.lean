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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,false),(581,false)],[(1694,false)],[(2749,false)],[(1930,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4007000dcb8204006e00dba8104007406c00db9840402003aa600100600da98404010032a61010000000fc100ba9840400f500cb8740400f600ca8720400f400ca8700400f200ba8740400f300e98750400f10ee00a98710403000002fc100edb670402403b2d881002f403fa5941002ec03b259c1002982e403ae5881002902dc03ae5801002d403aa59c10028002ea5981001f802ea58c100000033c100db8630400c03aa18810070aa00e9861040140366184100307300b9865040102c40261d94100000003c10ae00987630400a600b87520400a700a87540400a500a87520400a6009875504007700e965504007500e965304006000b96560407802e5950101c00b965204007f00b765404007d00a765404007b00a7650040079008765004006c00b874604006a00b874204006b00a874204006c009874504006a00987430406c03a5914101900e96430401002e591810000001bc100b96420400640076546040062007654404006000765420404c02e1cc8101400a8732040540261cd4100600e96370401003a58d410000003bc100e96330404401d94d8100f0076534040000009f0402e1c88100000043c100a8722040000001f040261c9410040076526040000002f0401d9490100c006321504028014c84c1008005321104018010c85410040043213040000008f0400c840c1 0x402600fea87804023e0fda87804023c0fca87804023a0eca8780402380dca8780402360fba8780402340cba8780401f50fcb9680401370ba985804022e0da875804022c0ba87580402320dc76580402300db765804022e0cb765804022c0ca765804022a0ba76580401270ba98480401310ba97480401f90cb87480401fa0da87480401f80ca87480401f60ba87480401f40a875480401b50b965480401f80b765480401f60a765480400f30ba98380401ea0da87380401e80ca87380401e60ba87380401e40a875380401a50b965380401e80a765380400f10a974380401bc0a8743804017d0b964380401e007654380400bd0ba98280401b40da87280401b20ca87280401b00ba87280401710cb96280401ac0a8752804016d0b965280401b00b765280401a60a874280401670b964280401aa07654280401a00a873280401610b963280401a4076532804013d0b9651804013b0b9631804017e07653180401740a872180401350b96218040178076521804016e0da870804016c0ba870804012d0b9640804017007654080401290b9630804016c076520804016a07651080401c03b7284100e00fdba50403003f6e84100a07000edba5040201b803b6e8c100600dcba7040100372e8810000003fc100dcba00403419403b6e541001ac03b2e5c1001d018403b6e141001c80372e1c1) (cond (Nat.blt j 3) 0x403aeec532190403acea532190403aaf9532190403a8e9532190403a698532190403a4e6532190403a2fe432190403a0ec4321904037eea4321904037ce94321904037a9843219040378f643219040376e643219040374c6432190403729643219040370f54321904036ee54321904036c65432190401fceda76090402a9336e98760904006eedc95090401f6eda9509040330e987509040321fe9650904027ce986509040064edc94090401eceda94090401eaeda8409040324e9874090402f5fe96409040270e9864090402f1e9654090405bb724c241006fbb6a4c24100be3a61cc241010edc63090402e7fe96309040262e9863090402632f098763090402ee98753090402bfe9653090402bde964309040000005f07b724824100ae3a594824100b8e61d0824100ad3fa584241008bfa618424100687b694424100abba5944241005f7b69042410069bb650424100aa3a590424100a9ba58c424100ac661c8424100a8ba588424100afff8c8424100af7b0c8424100aefa8c8424100ae7a4c8424100ade60c8424100ad7d8c8424100acf98c8424100ac7d4c8424100abf94c8424100ab654c8424100aad94c8424100aa7d0c8424100a9f90c8424100a9650c8424100a8d90c8424100a8550c84241005f43f6a5e01005ec372a5e01005e43eea5e01005dc32ea5e01008fc3f2e1e01 0x47abb7218a4100fd0f87b6e18a4100dc3b6a18a4100dbbb69d8a4100fed2a3a61d8a4100dccee7b6e94a4100fa8edfb6e14a4100d9bb6a14a4101283a61d4a41006e3b7194a4100d83b6994a41011b7fa594a4100d94eafb6e90a4100cebb6a10a41011d3a61d0a41011cb261d0a410118ffa590a4100efba6190a41011b261d50a41010f7a5950a4100ee261950a4100683b72a464100cc4ddfb6ea4641005f3b7298641005ebb725864100c8bb6a58641005dbb721864100bfbb69d864100ead0e3a61d8641005c3b725464100de8d9fb6e14641005b3b71946410108ffa59464100dfba61946410059bb725064100bbbb6a5064100feffa59064100ddba61906410109261d5064100fd7a595064100dc261950641004e3b724c64100d88cbfb6e0c64100afbb6a0c64100fe3a61cc64100fa7fa58c64100d93a618c64100d94fca61d8c64100f8fa594c64100f87a590c6410049bb724864100abbb6a4864100fa3a61c864100ee7fa58864100cd3a618864100f8a61d4864100ecfa594864100cba6194864100ef261d0864100eb7a590864100fabfa4c864100fa3b24c864100f9baa4c864100f93aa0c864100f8ba60c864100f83a5cc864100ef8eb261cc864100ef3f98c864100eebb18c864100ee3a98c864100ed8ddfa58c864100ed0bca618c864100ecbf94c864100ec3b54c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x404a4eda76490405315bee98764904052f5bcc9876490404a74ededba5490402f2edc954904047aeda95490402eeedc85490404f84e5edb8549040474eda85490404e1edb754904047fed875490405aae9875490405a8c9875490402e0edc6549040468eda6549040575fe965490404f0e9865490402b8edcba390402b6edca9390404674adedba9390404654abedba8390404634a9edba7390404614a7edba6390402acedc9639040434eda96390402a8edc86390404b247fedb863904042eeda863904047bedb763904042aeda76390404b7564e98763904027cedca53904042d473edba539040278edc953904043746fedb95390403feeda9539040272edc853904047c469edb85390403f8eda8539040532e98753904026aedc65390403f2eda65390404fffe9653904047ae986539040262edca4390403f3439edba43904023eedc94390403fd435edb94390403e4eda9439040238edc843904046242fedb84390403beeda84390403bceda74390404f6e9874390404f4c98743904022cedc6439040423edb64390403b2eda64390404bffe964390403b9ed96439040438e9864390404394e698764390401feedc54390403a6eda54390404e098754390403fbeb654390404afe96543904042a98654390403a53ebedba8290403a33e9edba7290401eeedc9629040376eda9629040 0x101995da10ca8101bd50dd94a8101c810caa46c101bf8ca9d868101baa1ce586c101ba21ca586c101be20ca586c101bd90ca586c101b8a1ca546c1018c218a546c101bc20ca546c1018b218a506c101bb20ca506c101ba94ca506c10189a18a4c6c101b98ca19468101b90ca19068101b88ca15068101b814c9d86c101af90c9d86c101abd09d9468101ab5ae8c9d9468101ae0c9d9068101ad90c9946c101ad14c9906c101ac90c9486c101ac0c86582c1019f21ca542c1019ea1ca502c1019e21e48428101aa0c85d82c1019e509d9428101a90c85942c101a88c85902c101a80c85502c1019f8c85042c100e93b72ea64100e8bb72ea24100e83b72e9a4100dfbb72a5a4100df3b72e1a4100debb72a1a41014ad5c7b6ea1a4100ddbb72dda4100dd3b729da41014955afb6e9da41016a0dc3b725da410169cdbbb721da41016958cbfa61da410168d8c13ffb661da41016858bbb261da4100d9bb72e964100d93b72e564100d8bb72a5641013cd4e7b6ea564100cfbb72e164100cf3b72a1641013b54cfb6ea1641013ad4c7b6e9d64100cdbb7259641012fbb6a5964100ccbb7219641014f14a7b6e1964100cbbb72a5241012fd497b6ea5241012f548fb6ea124100ca3b729d241012e53ffb6e9d24100c93b729924100c8bb7259241012abb6a5924100bfbb7219241014a13d7b6e19241) (cond (Nat.blt j 7) 0x101583727952c1014fb723952c101da1cd76e3952c101b936a3952c101ffa61f952c101db261b952c101d82e371928101cfae369928101b8eeb65928101ceae361928101ce2e369528101fc261f152c101eb9d6e5928101fb21d6592c101ef7a5bd4ec101eefa5bd0ec101ee6597b0ec101ede593b0ec101ca1bd76e3a8ec101c99bcf6e3a4ec101a8b6a3a4ec101a8369fa4ec101eea61fa4ec101eae593a4ec101a8dba76eb98ec1013bb72398ec101be1b976e398ec1019d36a398ec1019cb69f98ec101eb261f98ec1019bb69798ec10138b72394ec101bb1ae76e394ec1019a36a394ec101e8a61f94ec101dce59394ec101b91ac76e390ec1019836a390ec1018fb69f90ec101de261f90ec101da659790ec100595986eb660e8101ae2e3690e8101dc261f14ec101dba61f10ec101cb152e58e8101daa1d658ec101da21d258ec101d9a1d254ec101ad219254ec101ad5d8a1da50ec101d821d650ec101aba19650ec101cf21e550e8101a819b76e38cac101ce261f8cac101ca65978cac101c9e5938cac101c965b94ca8101cc261f0cac101cba1d658ac101cb21d258ac101caa1d254ac1019edca21da50ac101c9a1d650ac1019d219650ac1019d5c8a1da4cac101c821d64cac1019ba1964cac101bf21d24cac1019aa1924cac101be21e550a8101bda1e54ca8101bd21e50ca81 (cond (Nat.blt j 8) 0x13603b80fba748043ee9d60174a832a0402a1d40175a864a041d0842010b8075432807a610864156ee985439042a108201a7c964a042a150a01328e654209042a5952010001d0c841e64320905dd83dc07eadbfecaa0407e8dbafe9b0407e6060b36ebb26c100183ddbfe98a0402e6cbfd98a0407f7dcfa98a0407f5060df6fea6281018a772fa62c10189f72ba62c101ee1ffb6eba62c100182f7fcdbec98a04008182601fa8182c7f9dbea98a0407b1badc98a0407e6cbda98a0407f3dbec87a040062edfc76faa1e810018b9cbea87a040062df2f6a1e8101ffb6e3f9ac1001828d97fe6b0407fadb8f96b040776da8ec6b0407f6b8dca6a0407f4b8dc96a0407f2b8da96a040061f7a5bf96c100187be96f95b04076ada8ec5b0407ea7b7db8e95b040766da8e95b0407b3db7e95b040061fa61fa56c1016db72f9d6c101d9deb76eb996c1016cb723996c101ef1ea76e3996c101ce36a3996c1001872987e65b0407b6b8dc95a0407b4b8da95a04023dcbd985a04023b737bad985a0407aeb8dc65a0407acb8da65a040731bad965a0407a8b8d965a0407a6b8d865a040060fa61f196c101e8b6e3f92c100182de96fe4b040060afa5bd52c101beb6a3b12c1001834987ea4b0406f6da8e94b04056adcae64b0406fb761dbae64b04077273fdb8e64b0406eeda8e64b040060a261f992c1 0x10756c6c087630bafe43209041d8842010a864380721bf92c15f06b4a5c862a0549d902812803a148df544bb00dc981069726128106e0a84328042d50ca014e54afe98430906d7219281527430a050f02e9482010a863280697210a817260a06007bd2033720018b042f3b93a736d0babafdc8a0429d50e0156b3e536f3f929ef2eb21d6812f40ba5328042e950e01a5c873a069721d2815f24a80a73208041f4801d8dccd0902c428c18a95644383be36e0b836645098ec0df8d90ac029d8ca010a76438043ee8ca015f52251e3bac973a06eb258e815e76f65e953751fd01dcab59fc29d0ca010a731080401d0c0c147e7eb1c2950c2010054324069725d281054210807a5d0864101c941d4d81cd428d0a97598bac985a04073372307333e0a80a13ae062b8cb8db0df0fd03ee9ce0100fba7405c7402a1cc01a7c983a0402a1d001a7c984a05ba7c985a046e47b478d6d459c4f58d5394eec2a0c82010fb75080466270764328051e926e56e17e30a96328050dcfbc2a195201a7c965a0528c07256f506533007a062801ccc8167a36e90603be0752108042a590e010a86528055ecdcedf25968101dd9c81bc0180cac1d4c8c1b8fd4186633954a763a0520fba548042a1502010bcbac975a07a5d50241e65310905cf029d4c60142001be0bcc2a190a016e75cc881b01872065330)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x16e500e95330418bb110526748532a042e9d0a0144c0018f000865200614a4c2c15a773907ba65c93b041a8006381b00ba844042e90ca010ba842804183b066b018abca754390419f00ee0669c19a90074324042e69f1952813003950d41142ea14a013a6148424198542190448004f41a21418a90b85328053dc02194cc11e674036a19c16d3dc0060ac19b8060edab9aa1e9e93254e812b30fa74a5ed00196b0668003a195c1065f41828066d403a150c100e9543042ea15201a7c954a045dc03b150c122c592f908179a1254ca810f7842951b049e83c5df406bd6bf3791f9060918e4ca4183a066b47edac44b8701edc183d0744c1970065c853f83ba12d0750a85438051dd1b6617992c1a7c865a043b5ac50c41840065b01861060adfed9a0ae019a860c6ac0ba8438047a47846f5abdaa5a941836a7c943a04ac8a9001d4c9812d0e5b9d0a4ddc2cc2e9c8201065b03a7c953a0418706790299710ec12777780b162da7c652a042e994a014bbbafdc6a04006584bd43869d7252c14604e40fdc9880407e1065c002e9d5010ba7508042e9d4a010ba7538042e9d52010fda758043f6996015a55353ff331005432605e6419a96320ba73280498c8bc88457ae2bd2731f127d736639065d59cc1b9d618ca8107b6224704ee00ba866042e990a0101a4613e937b0ee59aa58a4e943f21d601 0x41a781763c19b94b74791ec134bafdc9a058b98d89908e06c17b861777aa6a85ac4be42e064de9f219281bac864a0419310f873e07d00a743604cc42c50fc183667d203fa93218a813f2006b81a29068ac01950d415f65f4654e63b046b5cf42ec5c42a14ca0156066e576127bac854a04182c0ba4208045c293214a81852961b040068841a23063d818e0062c01a74357bd7b42ea1960116a1f6ec65439049a43f7196010e05345f2666064f41925854963b04de4efcef5ebc2a02ea0ca01a54c63b048bcbcc182217a0b721080799508641b7c542a042e950a015bbbafdc5a040063a81bc1a3e0a513c064c818f8062a019f958192a0637776275a327d2670085401042e10ca010086433041bc03950cc100ec437042ea142012a31f10735a91c21084201728421a05fa9fe3a54842410ba721804d8cdf69f254a810ac5340019a2067bc03b595c1067b01877062f7a5508641ec5421906a325528127d0a752f471739637377a8c964a04fc190a546c16ed07ca7c642a042c719354ec10a00018730679018e3063f4186f0678019e26a80096525041a6f33500e95370465e4069c98543906152482c1854932b041f5dedef29d724ac112600186c6a1069ac18e827b77c748520a04214842010ba740805ecd2a65c32b056fc2e9952010730018ca2cc0619819b70618819b3066d495672f5075) (cond (Nat.blt j 12) 0x106a9c1aa5065a019380648002a194010fca758049883f299601068e5bd17a0547e1f81ac283513c97a87d43f2952010099189003b2a5c14fb1634f323e068dba5d50e411f45e47f2620ca4e63b057eca5439046ac1a02a068d9c01b01b53c81ec18a506e06373e0018e412d063981a7f66506b9879085f32b31ff63d2530fca438043d002950c4100a6433053a81beeb2992810750fca538041881a29483f721e014fd4bf5275e7301c9eb40233231068a418e518e3d013e0760018bc12563d06af86f01a77062f97acaac7dd8d4b4e50c0372a14110c34e7802418ba123062f139ca00ca845043f7292014f74b94bf0fca748046c98882dd0ca01b7c854a06df2192815bd4fd0680a8653805e880069ec193049e8405ea383f7296010fdca68043f729e016f7455e53c52dc5ec6f8192c1bd0019b3062b43fb2de010fecb580403b2e8810feca48043fb296010feca68043fb29e0116c0f00ef2419f26314fb4e94af1fc1641720649168d7c52cc5b46c2eb21d2810b6a4c873a05bb4ce418640a7210805bf0c0ba42180435b12710a7532805dc00063a8581509cc6c106200590187e062e890fb0fe0ff1200075431057f95e1a91e9979818af4300a100ba744047c84e84f5ee52a44e0580cc5f0ba540805509d82c1547632a04f060e69321ca81547210a05bc000bf13c068bc2a41a31 (cond (Nat.blt j 13) 0x17737235ed4ff1f01d48419ee067b003a5d1413a40618818681f87a65e807641080549549d906810689c7b90ca9f650e81064d018f21f4253b6d7218a81015dc19a05e71f81fb1fa266b5c984a06d729d2816a7984e63b07a610c6416bb6ab527431a047e18d07ec19212330b52108049ead7210a81000372a1c17819e9309d82150ca011f14a93b15edb5ca84a041b340ca85280547256a1008432005d610ca81542dd482010b7521805df54a10c681528310a07a50c424100197806c9c19a87e700cba81041aec066dc182a1a0368360060b81828066d50c96a868875e20087541042e150e010086543047b8c865a057a0037219410032a14e0111fdc2dd4ca010019b4066b8cb7ca85a048bd6e1d981d5042014b7728541a0432a0ca013e9a8d943a0418ef062b48a038d94a506c1b7c652a040066989d1484bbd7856dc039951410c8e047fc57c1ac001a24073074075064801c91066906101a680710680612724ff06bc56fd6d4cdc2dd50e01236b7c865a05fe55e46a40081b01b4784594026e5216292e90690018fb06b981ab206ac0192b34e26f3d5f0510032a15c10690fdc858053f8ca15a94906fdfd06b078c9662006f058000649c1a386f226b06ab8a063dc032a11c10fca40805100ca745043f72120100a74020518d3f4182d1a5b5c874a0402691d4845a53e418f02c1abb 0x17291f401800b764404ba2df2a1a8176410f25bc00067c01b79068981a36069b089c289cdc18374e747347d7ab7293ad2f90ba8648044a08844a4036a18c100da86506df2a528100da855040372154100dc86705ca96d1cd9cd1c9adf299281b7ca54a0403f299416b3141974065e019682b5069d89d7197f8ec16a2bac965a06df19528173600ba05c05cadf190a81170060d819fbb7c964a057cc05be066b5e1f607123f07d5fe5ee5b03232617265d6d0777a6f80087437043dc4c001d50cc100b7544043dc021d4d0126df2616815f13772e02e32aa2e616900bf5d816a97a16d01a3f0b9201b627287686b637600754220462322ab0608fa6148641114b4c862a06d3214a815ec6ac0f1137061c802f85a55391637b52a400bdc18ac5a456c068fd0d91801961065948ec1a630796746b80a600bd99f418ab06ce419ea26000ca7540421271d5a8193f068f50d002f467b5a10b542080432950a01427630a0552a18e81063a402ef7322257f67a257c1d52a18a811c3f881227f1019d1cc1e8018a2065ddb5a40ca760804029d890123c27f07c0fda5480419ee066f88d149c4dc8d5509d86c142a064cc3c42d0842017ebb4c872a040065c1457d065900372a5c1481b280688419e9066847c57815c8b9435f25765e2237088908ec285ae80777523061ac19f03a7001abb00cba710419a6))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x4ac4232d2ba061a1aa97a03941aeb4f6067e4ae43b818aa0e7018e42fde94b84b803a04f8b8ddbc3ac3a9dddbfc3b0b9819ec2fe0ed3660ee001b6a27435e9887ae0fdb65805dec1c270b9432805da8337f37d281a3b06606e81ea98fe65439041fcfd44880270258d019327247a006a0f76782bb085c9dc82844b98b81a712e72ee3311ea0af5f20679c1ae54bc01dad8a599c02e1d00117207a7f27706f81a92bf07d0a5063881be03f433d1e21e6363009b4606d8c1a74069c81a7062b66bb7ca96a059c0277c06662607d32576e66c16e170001a6e66726b11df401d95001377375dafe98a05d7753c1cc02ff101c23001b241731740fecb48045d019fd120102b899832fd0065433041c200019fb00fdca0042ac98c19ee0ac0be77506e06bb01aa8068b159ddedcedd36e5d78c186f26dd324ac1b7ca84a041bd973f0f268036a14c13e43b670037215c1060773765067575728431a041820e95431906df255281001a3a06f844f402dd50011b84ea738062b832a10a0114196e748632a04010840016e50b541080493c182e068ec0062a401d509813230b7420804bbc577f6e10086320050a18c6811a6065d8182f428310a0400ca8658047061a01a7b0019f6765068b01bb9068f01bf022d066806892851d519c19a806690197e06a981aa45296b3101bb30b74218046aa61084241 0x106f883a0aec406d942e150a01060b51cd29c6a9fff9908424106d840e54210905950842411538c1af026b067e6a1394ec106d941a67001ab206b983e42dd50a011ec57a57c072c41a67068ec5e579819f40bf421530b04006bcc193406abc1b294c31a3193d14a019f6068e48550c2815bf169001b23071905dc2fc1846885c9fb2dd7192c13b5065e6a17992c117d16d46601fd41aaa06c903f6dd60117d061b93b8dac197a00964350418eb063fccb4150c42010764208042dd90a0113b0688faa108241b7da86a05db10ea864390549d8c6810b864280402dd490176422f728631a04006bc41c666e634e98c88cf4db56e80190c8811327a900e943506dd7252c1b76c94b041aff0b763280419b9062dc633aea84219044063994990c681130134526310a04036912512d1267a70019fd521630b0568c4b4006b941c3a06b9c19385620c1a2d636067b4206c8c4e54b0da406335ff0668c1abc001bfa1352b006b8c1ae536407aea8521907aa1952411432190e011610c8653807aa1906411325f900aa8cf81abf6b612e6f4201876008754305b96df214a810fdb728047d9ba4600b7534044b419e10b7320804c9504281001ab813633a061c418b312d132066f87c9ca19068100eac03f7290106cb45a1988aa803f72981dafdc8a0430f006afc1aa7068fd9f98c0e8c18367e66b05e0) (cond (Nat.blt j 17) 0x419b206e9c1bfb23673037807f06f1c1a2206891af819f653a06da44e2df210e81a86e54b043a002dcc901432510b04ae41a7f6b60620b8643805d8c047206fd48c1ca8dc81be76e0065b01b27061e00372a0c1070f88e41cb106ce81ba00f86c2dd5060116c0750b75408048fd7bc942c1a306563900b43240418a406682d32a4e81063b450da86580418218aa46c1546210a0400098651041874072a81b3b066e04bc1baf6c05e5066a579c197100542110448802dd09011252aa0792c032e18410c86428043218ca01ea8630907aa18c641542630b05098c428106cbc2e195201071fd0e953109041ba9016e4197d7b306395ca41cdd2194e81069b40194c8c1386d9d4e186c1002f81c241ff0728c6dadd724ac10fdb76c92b04d3bf069366ea8621904a064f832242262251ae7224a2122060a0183612a632728651a0418b90639cf804a0183d00193c5b05b2008743305e95ee5fe4ef803219001071c8183a064d83f719201065fc1b7006dd8a9faa194e417e406490384321952011b20e97a5272425310a041901a3f00fa04fcb904b56a5e8c196d0e2001abf060c01af306a842c4e071d86a43c7aa150e41746103f6dd2011f80eb46e5a85f200e9535041a66001a7d0ad1f81f71a0474081af70fb6f07bc0fe06db55b01a6f00182f23d3b2069a9de41b6a001a7b0ab06bb41c7e (cond (Nat.blt j 18) 0x41da8075dc1d60074913853b9eb1db99e18917d98e0193c5b2074a81930061f8182653e2be7780637667681d2a81a740e8171063a06cc48054a706cbc1b2306ca42e18ca010ba9328041864da9fe3b041b6c00cb019f206edc2ea592017b1001bef4a2060a81b351fc0b86528051b41bec067a5f8c2ea59601001c6c071ddde4f8403b2e9c14ea283071c403f728811362b52b62b727742a3ae00806cfd1071944d803f2e881112d1385d9d3a5cec67e500fda9304c1321a4a9fcb4a0403c3f72da0106212f01391cd88801b6f001b3800cb755043f2d52010fdcb580402dd50814aa73d060d5eedfbd52dd8e810b76438041b681e972f0a54328043f2e96017bb001b2706ccc1b2f06cfc790df04d4426630032e51410fdcb48044a528dca81872174001b2c070e83f2e8e010fcba48043f2e9e0100cba8604032e9d8147d7685204f05b6063d1cd08c818284660a43f206dd79d50864106ba829084201001b2837112a23b12e001c2d4a24a1071f09f84ac9f49f04a83e41c2526073a3a20f806dec1b37481d33073881c6f26a2c1caf06c952a8700fea65043c43f6dce0106cec2b44090b5fd0192606f95a8019bc0d6c80064d418394bb6b106f9819e5b7c832a056f0047d00fea9505576afea96590418354b9b7c863a043f41be1067a21aa54e81737011e08071949801b61073c81b71 0x17b27b47f07b6066441baf070b41a6c0cb8328041bec5a9061c4197b0708979d7f419a7070c9a8c183d065cc1be806fe11992fd3c81a372364f44832e14a010cb842804183756d5abea96219041c677ee181c71070efa99086412695ff4efea95439042e550a0150dd769bf96c13b9014b5000a964307aa5906414b00864108041ab406a801aa4070d769bf92c167dea96549056a01b350718594a906c1001bbd57a06188196c06fcd7917b819780708d9d01bb94c1be900e984504182d0658c1c38450d92bd3881a272260cb862804f801d2e101c2f4e223c069e81aa0070b42ea50e010608c19bfda9fe4b041841ba72a63e43fe06190052106aac6a1bcc18e70ba942804b06e9480096422044bfaa590e41741928070ffa5508241fe54219042ea55201da9fe5b04006897f9908641536a7f9ac100ee078c18ee063e908ccf91001bac060c41bf263966362f070a1a8c1ba800e9855041beb141b3906cb41b3306d941b3d070e4d4b2070edb90186a060f8e4b4062c018a04c32a54a0106de0ef2a3619681063f0d94ed0df41c65064f0076f06ea01bbe06fb81c2476d06e901be84e84f57b377500e9835059f98a98f819625b8064d8182c564352c01a7a0ee177063b86e4498b4ad06cd41b2906cbc824186c281b75001b7006e3c3f2dca010fcb738043f2dd2010fcb758043f72de01))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x55ad0c9842c1016a96ac1c24067b418bf5fb6231f933206bfc039950c13f000ea64705de40214c801776a95e43b041cc1e01ed5941cb006ca405a6071cc021d9041072f8021948814a012aa96ea5b041f3aa59464106c06f070941ce30748ded10a194681073a3a950864106c43706e6e86e000ea8450598d9cc1ae507306ea01c81cbe642a51b059b0057d07a600261884113506bea96529052b01e64015e81d347fa7f6071c41c2d7f8070c42a90072b72f6a5a815b30ba96380432e1860107406ae432d8ca01141a28066e17b8021944410087521041cf5078efaa5442414a4779015c81c257c32e14e0106b8c1cb8101aa365ba93a06db6a4e811eb015b8906b071ec0260c8417310a6735651f81cec068dddf4affaa4c4241001be406eb176b36ab67f67106ef01bb406ec01baa072c81cb03c4c8da96a056904a45008653105cc418f9072f16426015a159faa58c241444801c380cb86580418e0061a88618c28108643280432e08601066006430305bb81ca163c0754308041b7a421630b07a9950e411065bf3e314053d53e06e7bc06fd41c3b071c5ee81bf17be7f8073ac1d2006199bb19e1ab1a88187a641d2206edc906e8c1b7706ebc1ba70ba6328053ed3881ca4da6fe3b053f04e4193a0cb8548041d5086010cb8648056e55cfa9950a41ea96539041c28014d54d81ce3 0x44c84bdd6ea5281521930b050864c2c10764218056b41d627a1067e596e8ca810709d1e4b1280669b2ff69a81001db7072a41ca30758c1c7f060e81ae82d3f5612b128075079a81b2e282e42c81f01b3e074cc656306be0206890196647d4f706bc95d805eb076d81ca81c3a02981f832d90a017f477206bf01aa606d9992ea4e8176ba94a055b405e7071e91ad5218ca81069881af8065801dc032e19010cb6548040341b01b250ff079844881e25076b81ca0074e8183106afddaea4a814f3071e41caf072fc1cf500ba850041a23065c418f54690087531048b81ae6079e81e674bc0763208042195f11e11b5cfc1b2f001ca1072d41b3c06ce832e10e010bb6a106dec1a7906d9e0ca502c17e60739c2a02ea18a01063f5c8ca981b31071802e805b90f606b987a81e3a0f9077f01dfe071f4c914fc1f01cfb4320e006db81966842950b05cec29c36190a0167c0b8001c6e072901cea071a81c7a071f01a3f067ac18b700da96305db9dc0025d9041072f9abc1de653f5723f2842961b051c02842898917d99e19b82d01b36572016cc38c1831071a81ca007398182f071981caa073801833075b41c2c069697067ac192d062dc18a3086210804e0a176a76c53c56f341ab8072cc1ca3201fc1e0188fbd4a18c681528641a041b22ea9610907aa58c6410a472a3f0072ddaa01d4c8201) (cond (Nat.blt j 22) 0x44a95d41a26001cea636069e5e56c06cf418e3064c41de862c063f418bf4890cba73805f501ee9079e1d6a18a8107ac5e9c1e796ad5e307acdc84d5f80cba5280402a108810658c80cdbc1be106eb41d600758b65bf92c1065f1ae05d01b3c018c0193d062f418fb5ba1a6068cd7d57b17e01b6147b13a7250749b65bf96c1001ce262e064ec19b506b841e26064b418e15a0060b55fd0a9d868136a0cba3280432e90a015a1760067c01a2006db03290ca01075b18ff2b65d2815a6001cbc068ec02a1480162706ae94a9d868132c062e41e6b401e69001cb9062c98941a6853b06cb032a18a0106ee41dfc5a05e61a633774a862a041a764832e9d2010cba408041a66066b1a899c818b400a540204294842013340749c1cf9fe6540904c90ebc1b776330b85208041d390ca5328072b65d681e975209040072b57e41926066801bae06298186e07585ce1db1d881c63071bc1c6756a0758d4f568c1d65062b01bf2065e019fc066e832e9ca010cba758043916cc02a190815b75a207af17b02f032e992015b87a80e1065b01a24070cd5298ca81d96fe3b0432e952016790003f72c01064f41871061cc18af061d41cec074a01cac125077801cb2063281c360e173d7357296fb6f9071981c3e070e81c34070c9f9c1d3c7e5074e9eec4b819bb06684196b0cb7528041be0343d42ea54a01 (cond (Nat.blt j 23) 0x107a841d3c07b941d72073906f8c077c01dea0096437041822009643007f98c4241063d81ce577c472ca9e63b06a5398ec1070e003d90d41ea9f63b058f0da81d7f075bf997d92c1074812fd1dc1ceacb8e65b055954f2a1798ec1019e803fa4d41072c81a3d074c01eb9076b01c6b775073801de0061a41a330688c1db21b82bc2bd067bffaa58e41a96e32b042e548601078e81cf90779ea578cac16ed0b8521806a178cac10da85480615258ac1104c81db007bbc1a6bfe94309048590c281002e508601134009642705d900079c41eab1377b37ab77f771072f01cb4072c01caa076c81db012f068944906a80381def00fdcb404c0639418e7063a45e44b01d60073f01d20638081caa1357b17a977d76f072e81cb2072b81ca8076c01dae12d0688c4886a00074d4207cf189548418327e606dd81efd001e63073e81d2a077b0206f942adcadc85bc41bf117006ef41d7207699ebc19ab06c944cc880187b122065ac0079881d79060e0607b901a602a1fe9421907fa50c64112106431080418210659ffa4c424157313f061c80661074b81b6b073e01cf40749002619041075fdce85f04a05a4bed7f819ba064c1be97a84b82ecbfbf99486410b26af4a1125001ced072f58e58a418f2005bc2001a019c1ceb064c818e4637069e9f56d06cf820748c4e41eb606ab819605f956e5fb374 0x46ec02a5954172cfe95219041d72079c01e36070d418ab17d5aa6ac5bc7b35a653b2f201bb9ab01da51c1eea07cb81dbb07da01e37076fcdb1cf8a06fb818a86ab1f77a853a241d71077069fea9619054bc4e8bac2e108201f6542190550a582c1ea9f65b047bc007ed99c801d4c901062b4186306fd41f7c01b981ee26a4076dcd91cd81de7078bc1d7d07c981db307d800194844106f94187f6a2181e2a0618d49c1c210743208056b5feaa1398ec10690da8428056884bd4c9842c1133001f7506ec01a36542631b041ea3075420804af0a84ba41f436a14a01852931b0406bb07b841d72077b81f3906ad5da41b3106de5d9c2e990e010642108041d41879061dd98d7a81bb90ba962807b2a59241fea9649041d31074e419b20818a863b07307cfcbd819fa077bc06b56b4075b01ef5070f41c2b07781ff6a5b90ec1067e02e0c8201077e01dec076d0c9904281ea652190418f5fe9410906e3299681852941b055b95aaa1790ec1001da907cf41d63675078c41ced062080081cfa07481ea41db4077c01c6f0648406aa0769c1f3b073ad3b41ea6075841eea075dc1dbd061f062e507cfc1f3d00ea93306a53a4ec1ca8e93b041f25077b04c01825147801d327a1063ec1cea477063bc1929665070fc9fea960904dc93a01da7075dca074a52815bc1cf32cc56601a941db8061dc1f7b))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1077bc1f78078941e35079ac3edc85cb43bd52bd727dcbfeab0418e5061c418a5061ec1ba97ff7f506df41aeb069cdeaddfc1ef318bc01e2827611bd5bdced5d9402e1950133457c6f3075bc1d7ba96fe3b041e7a011b01caa078f6a5bf92c10018e0727349b86ec1c74281e79064881aee070a01d4c420121d8dcfee32a5a81965fe3b0403f99141eca9539041d66fe43109048c9ba41d50c6015a33a9079b002682ee070c01b346b46e8075ec0068c41d720065321041c6e6e500fe655041c3373533d26506c941a6d6ac078c81cb101c987c2a5bf96c1079b01c6b01c901f2a078841fb5078dc1fe8076ec1df16ed0790bd741c2807fad8d41c241a9062f9106d3e16e11b8064b01924070d9817600a961307b2a586410dca938041da406e941ee70c1f631a0fe95109041ea101bf81dec07184187d07fac018c40c10743108041db4061e41dfa07eb81929078d81dfe077b81b41bc2078f01f7b06eec1b8196106c171001c30076cc1f3c0064215041b710064103041e237f447a15ae1798543190595e200853220402a14d41005ac1ca216a46d071a3aa15064147101bd01dab341ef007cd14dda078cc1dfd7ee230100190c841064d41c75071cc1c2f06ea41827078b01de40610b5071fc5a1d8c1cf846a063d54c07c56bfaa7d92c12fd075d406f1076a0a076f81f6b6af101f33277170 0x7b25842411e91ea001a34069a01ae007df01f70068a1dbc1ea7078acd07ed01e7f06ae0cb41ead079d56cca0a19890ad1367e44eb181e7d061b96118c055b1073981d791e81e900207ceddb9cf81a27001ea5078a41fb26c1f7a06af81a66068c9cf41f6e2c1e7d06ad8cac1eab079cd6c480a19070ab1347e24e9101e7b061b140075434058b42ea14e015ad073881d751e41e5001e2607ebc1fed070b44b019b3063d61aa50e811e262e85a943a058a46f43801c3d0be07ac82f00076ec1de1061a81e7507ac41d30067880079d81aaf07a90193d729061941fe906d94e984a03f08a01c793ab069bc193186a932a05bd02e1886010fb001e3507f881e6507fe4607ea81b2206ff81bb407481e99e901eaf07ba41ee7072d81cae069fe952090588818a7065bc1923060ac2d435b384a953a057f58cdc8c19ba076b41eab0618800669fd50c8241079b5fc80077e81b6907cfc1e3007ef41f3407ab01e64078d073e1073bc1b3d7b307a88607c07f0718c18fd5f272026c7fd5af11d2a58e8184a963a04607e5f86211ae0a1075980079fc1df707e801ff5070c028828ccf8c8e16a592810fe5fb0a4001e3f0065431041b37079f01f39078b8eedeb41e76077d01b63076a97f42074bc41fe224001df307df216a58e8157d624001df107de81fef074b01c6837e5be0e762385a932a040738) (cond (Nat.blt j 27) 0x419cc9019f0ca86549048ac07e3482826074d01fec7b117b0727c1f73060071061079bc1b0286207580196822607b841cfe007632605bd01c650a2dc1eb00a0f41d616b7842a91b042873067b819ea47f06fe802190981ca8621905bb002a195812a3196fa9b254e81a6c943a07b254424174da50bc1ee7ea65419040187075900219504107b90007a942832074d9ab01fa907ad41cf26e2a7c963a06a3258e815b65f9ca8e54b07b2a15241074f819ea07afc1c78001e6a07eede805a8184e07d88f060401e3e6c2831074bc193907fcc1eb40889c1d25067dc1912180169060341f6139f3c1e3d77f07ec01fba68283200ec647041d29079a01ff136a5f0a86c43b041ead073a8282e074b019366a673a07ba7b194864107ac01e7c0a0a41d2d6a307b881aa3259ac18ea325968106ab3b259024100c9643043532640b040065e99a818280608371bf92c1c95e43b041cfe001e3e07f9c4f9500fdcb5041f3500cba93052dcafe9b041e2f7711f40f71803259141ec9641907b258c641ec94109041ee50ef001e3607efc3c8ce16f81f7006495a9037259601726070e15faa3250e81a86c94b07b2a106415be1ec328410a041dab001e6607fcc1cf766d079d81cb3007432305cfc1e2f07ee01ea1061c97cc1cfa066e90cc01d50d81ec9651905c801e67074893f5f993b586321d6cc1ce8 (cond (Nat.blt j 28) 0x1ca8e32b06a324ca81078ff727f8ec1001e6d0054322072a394ec14a9622065a1f9007ee17b2594e41ec96509041f66069cc1e6807d9325b94ec1001f30067bc1eb40a0f5fa81ffb0a094ed81f3607bf81eee63c241f3c063ddeed8f420a2c84078f00079a41f610e107985af003994d41061ac007ac4283a7e706d9bb258c24100c9633050f0ae4afd9f1b843806941868061d99538cac1dc6fe3b041e2f01f881b610a1cc1cfb2590e4142fec9430904ac01e321a506bdc2a82ac007bbc28a307aa41fe31a90a006d07e841b81fc1bc1e7d7bf101e330798c1e69079941a6c0799d8d72a390ec107bf0197707be97c5bd81e2243707ce01961779065c96e43b041a6607cd4007bb01d2907a986981f41a81f7e06b07c06c079e9ef01ff70770a1b41d6b065d5b95de5d073d441725b952c1ec96549041d7707be0007a8c282c6a807d269074f8197407ccc007ba01d2507a881ff37b81a207906607de819c1e01a01e760730a1a41d67065c5b85dd59073c41c6d852a91b04307cc498c1972064e98b4ca01d6006e0608b727f92c1001ff07b517f07606307ddc1901d41941e730700a1981d64065b16441d2a22a07b941d22079fc196e6be772073b8282a19be41fe60a1a18075801d38158ac1b2a3254e8108dd01d713018a7067b5ffc8b4bfd8001ee307bc41970072a81af44397fe 0x16a5001f74068cc1ef80a2841f2e3fa0e40b46a072a6fdeca862907b2a18e4124bf03075bc2064e5ae9ff5bd9a841da14fc4f627a6a27fc1a2113f53f81e72001ef507cac6ec1d36076813d5da5fedfa01d6a5af1446f5001ef40a1f41f700a4841f2a2f10689c1a236e16a07fa7e70a8eca831904684ab01d24079bc4074d16b6a1324ec10759dbc802190801001ef0064cdad05f1bc13e0007dac19c1a2a06ff01eef0a1e01f250a2c81f350a3a428291ef0e60b307f9c2d03942d41ee306e901e7967b6028c28ed079dc19fe73c18fc5f802ec2ad9dd8e1c85bd03bfb2a192416bb6f42f45a7110201e6e1ea4fb6eeeca843905ac48610c281078c4038f079b50007a83842b81fe20af0e00b007af81f300a3901e746760624c1f828e8079c81f66068941eea0a1cc28f706dfc77f157d158cc281bbc026148416ef0096527041fa4079a019f9067859c01e6a0e80086212043a09061a0b3000a0801ee6067d5ccc1f6207991a8dff01b7b72ea7c962a041bf0701e65061990d83981fa10e5067d99b40060b47902ec2a01fbc0a90ba0aa07ae1c07ca828be079b99c0d07ff81efa0780a3881e6c067ddaf0a07dd01e2707d801e626a107b90286d3b207ac01c33070dc28b407db90cdac48fdbd819f94f64203f106194362d7efa7c932a0419be201e6503b2a14e41218530a042ea08601)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x40dc9fe6b041c2227054a963a0418f96f50098c1f3b12813912907cdc1d42ec187907d8c287d72706c076e1ab03060d1ec0007ef82e81a7d138061e09881f620a1f02fc1cb5062061a41db706f9dd6190a814e0dcfe98a05eb418e1141c6b6a97a8001fe90858c1b81df8076e01fef069c91ec186546c72006381c881c3001bcdd210ca81065a850618ceac18be6fe19c800062941b82d01f3c23c1331200a0d04844c84881f3042a07ca0187200eca870419028e6682922201bfb2a10a410ef6ef5f1069ddbd0182d7b4076a428221038c02e19101733062e9cf83bd7b01cac07f8dbe8e9dbf3727f96c1000210c8816e206407ec81a710696ec2e5526628431a057a17c43ad7c1ce8007ec01a6f1fa076fc1f340a2f5dc5cd11067008643705aec9076a3b210864100c86450420a48c1fbb7ff738067f1d8c1dea07107f84cc800729596ea1281060d93d1d6ea1281b6dc84a0528c2d90ca01141c754a601e6b307d85fac6f01831073c80190c981ec86429041fed07d9419f4b7dc86a041de146a6ff74ba82a0419fb2a08641738548210a04007ce94d802190881381d78523060a400a2b41f380a3948b1b98025951410dc9648054c8021950016ffeca865905cc3b2a14a4177b2a146416ed075add2194a81060850a14c6812e3730074e41e6e073cc1faa42a076cc6801f4ca144281 0x428357ac062d002a10dc1069bcc225065951e802e1518107dddd83aa10c6410018f207ea4293207efc296c0a09429b6009842104cfa10a4c6c1ea942190488c1d7736100a9645041f710a2c8282d067a14b436a10e01079ac18ab14286a069a41a6b72f0063101046f08a47c1ed7aa14c64122be65431905ea8193a0018e933c00a9635048a8df48ad2ac00639c9f96c01fb40a5841f7607df828b80a3bc58c1ba7062d05d03d82c11b05901f6a07dc8977e07c1ddd818a406299ed0cd01df37c19e1062956881871185cc40a0801fe807ee024c8a459c007df429261a57281ab223008542204895cade941935005bc032595410a1904a007818a46e201de81aab068fc1df10788ea1b24ec1577009d81f6e13b16c13c07da82a03b818ac07eb02061f01aa9681def0a50018be27507db44e85ac4ec1f6946307d843b4dec18ab0a2f029c1b7e5a707eacce81de81dfbc607ffc1fafa8c654a0428ff583a870be07ff02b42824ec64219040254c941176727065fc19a73e0dc6fe5b040062e42881fa63350778c01d909817e916543d07cec39cdd418a506de028e026f07dbc28f8381ff134397b258864107fd819b1069bc18610c7e5bf5dd44dc192700b8544045d9c880061cc1f6c0a3d40150c8010a95428047dbb2550e411019287724b01774aa13276e4751f7ec931090403258d41) (cond (Nat.blt j 32) 0x1079e8183000a653504b43cea96409050baa5bb12c1070dca881a90b15c41bad06dec1eaf07ee818e106c9ceaca9baa5042412a97f21dfdaa1710ec12a900eca82041fbf07aa803fb2941070bc884baa17298e810649437214a0100193007ea419b0066a10a0ea81ea600192f07f981aab0a2b11b81ffc0a6a42838068a4207ab540608ce85606400192e07f941a2807fec29aa37a0a0ac1e6806ab001d0c9810a1c828780a4cc297700ba656051ac1ffd0a0b4296c4e50a0fc18ea26906a99db9fd4f07ebcb063a5b7e34c8bcdf82065f0196e066c9acce8ddc90b01afa06690ff40064a81e6b614a5ddc981dc719508241409a2a3b1968142f079941e6700fec6506a7f99681a84c63b04af418f907ec437210a01dcafe6b0613298e810003aa15410a7dc1f6e07d9818671272a7ea531090419700b85318040063f81fb5067e0283d07fec29af4a3279832960b05d808b41f6006d94a810d80063f01ff9078d9fc90ec1fed0a7c01ea8079f81e7c07dc41afe06a99a8c18a63fa542961b04196b108a93e54981f7e0018fa0a08c1ff7078d01fb1069d9fc10e41feb07f9c29740a6ac29f01018a4079e01ea6079f01e7e066d1a84cf8196a6710d496a17192c107df01fa247e22d22606be40063e01faf0a4e1ed06a5cd41e6a36a36c36d0018f707f901a751fb0a7b428fd0a5ec02e99181 (cond (Nat.blt j 33) 0x10a4c93a00066994ac00669003a995c10029b200e86530400a6d8026195c10029b400986530400a6c8026191c10029b00098643040065e003a98dc10019770a0b829b70a19029bf0a1a12d9e3ea0b0431073b4c80307aa41ffa06d841b3d2828f00a2d81a71110dc9081921064d0ae42bd5d4af15bc18330019760a6f828674b574fa41cec00a96330428620ae07a9c1b3f0a0b08069bd0bc28ee0064301050d0600964360428b22fc07fd89282a280a2b029b30a298be81fb007eb96dd0d01b2932043a065c1fdcd060f0caaa170cac132007ff41fab23e3c196585ca32a043721520100196e065bd0c41fe8066fc19ef0679d0d1181184ac45e4192c07ea00065b8196d0a0952b550a707a801b34073901fe70a2dcf840194c4412ba0a29829ad462081ee307ef8c465063dc1bcaf419ed00196c4ab07f46f0a08d30a5079f81b32a96ec3b06a5ba8ec10a7fc28a30a6a948c287d06cf109c18efea9431907aa50c241071b01c72071c16a01965063c8bbcbe81fa507e8c03fb25410a2e07fcbf8bc6a5b0cac10be07dfc1fe10dc86580772bf8ec186ca32a0400658aa5ba92c12c1e81e733b42ae07adc1fb20094323041eb807ae803fb114122d063a41ae3a96c43b04bd419310763108041fb8dcafe4b04fc617290e812a02c0064e4193a4790a0ec1ff10a5e82837079d0286d0a1fc1ab6 0x174ba93a042e01f2e5e25f73b5865c93b045d46b400770a0ec28370a0d4186f00fec3504296e3b206f8c18a52e55bf068c429b72ec278004536079c01d4287d4a307cf06a01b6032807c982aaf0a39c292d0819b70a0e4286306f98296106fa9b8d7b41da65be068d00062c81be306de41ac02a54d410028428e40a9c428f40aaa01ce36c181d701acca046900a1c02aa20a48829780a5a8293e0650a1e81b81f6106ecc1bff06db4183a067d090a4f01a81c6b066d018e4062b87781a02920070e4c9c2c4eb8306aec1abf0618c5bd7e850f307cf428a20f54ea00dca6304039a0a4f01f3f6429200a4d81ce10a1b802a594c1062bd3e4bbd39c19e706b883c018600f2a84c53b0729bf96c10a1e400a4c00190c801341f7a0130a3e82a3306b50293607cec02950d411c1f380aaa81f306049cda96c53b042c428362e807ccc2868066066a819e200fec55043f4ec4e8c286d066ff72bf96c10e7b8ca54a0613294e81060d4bdc1f730a4a060019e8a96ec5b04006797a9bd52c10019e4a96e54b0400678aa5b94ec10019e0a94e32b040066f95900066f52d80066f12980066ed1840066ebaa590a410019b84370019b742a0019b6ea95319040066d01b00066cfaa5486410019b10e30019af4a00019af07b840066b41eee0019adea96509040066ac1900066a90e00066a41d00066a10f40))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x429601418ad065994ec1f350b00a2e04066e801d90d0107ec01fbe07ef019224765320a2e57876a7d52c10aa069b41c396694795be01c37b10e0aaec01d90901065881f310ac0a2d02ec2a733790a5c818a95376610a8dc193e56d0a5901b77078a426fa47706ecc1c6107c698982a806646fb6660a2d41a6a076f14dc1c2007dd800a8d4b064f028fc0aaa430aae029700a4e918428a66f3f5421090418e506962e0a2c402573760a19044b60ab88286c06fc42dd886010ab8c2d028695680aaa82d828e30a4fc1d7007aa01e366720a5cc1b7c06cb0287d0a19c1bfe067a81be2075a01a290e63e31a414b9021d0f8a4650a5fc1b4c06fd028650a29c3a03a43a8054dd028621c293e0b50064216059c0297106de8287b06ff032e20a3841e34067a01d66075b81b2a0a1941be00689c390f846892cc2ae10b20a19d4ac2818c8297d06fb01bba061a43982863a86c32b0439c28b40e6015902aa6074b01a620864218041dede9421090549c03d2b81f670aae95842bc28bc1b30096423041f30079e81b26141ea04eb065ec01508481074fc28620a0f819f206fa41bef3e87730a2910c9d6e19281a94c32b04bc80294f12a41f621ae06c881e7606ec8cb81f2c0aad42a82a620a89828af0a3b428f3062ac70ba9538050b41f6f0a5984066f018b8079c41be9079cdad819ee071067f01d79 0x400c292118bb8bfc1a3f12c4292ef0a3f46b01d662f786a942a04f0028ff10bb0bf41a3d12a4272ed0a3ec6a81d740a68c9fc1c620eb0a3cc8e429274b6008642505a8cbd0edc19f4ec9431904c0abdc1c2e6b7067e16b1ab800a49029a00f70770697ced59076c41e770e80a3c16070fc1a2b076ac1da9069a81a3c1274324240a3b879474b30dc862805ad42078c82f01aa6070b16a819f607dc80076bc495088ecc2a7156c2442e80a3d8032a19412efa65c94b047801965067cc1f6f00ce4467e0028fe0f14c1e71401a250768c1dab076941a641213fe1bf0a5e81c3906364ebc021909013559c40c18a51222eb86ca94a0428f02e2003b90076a028fb079b8d068881da0068cd1cd9c41da20698418163ac565ec94219061d7252c1069a01d7c0fc3f91ba00dc8760428fa0543208041a95f02aa20a8c42921865c94b047bc297a6700709d9610ca8176ca94a069db252c1ec9320904ae0183b0a3986fc884000a9435042a42981bf7668065a82c81c6900388407bf0a0624e107de95d02ab60a4d41f720a3bc1fb406ef01bbe53627647a064b81969067881f3e091f81877071881be00b00a5fdaac00a8f41933075e55cc2ab507ecd4d41d7b0b20a2e8025950c167f7215740a2ec1a70075981ef2535601c6407eb0297d06e98044737d7d2f81f775710aaccdf82fc2a770aaf82976) (cond (Nat.blt j 37) 0x1a5c963a041ffb2360a8981fff06ff4074e3c1f3e079d81b360639ff9950a41069a48d0051b073e028340a6fc1b3401b68b31e0c29b40a6c01a66075b42b21079ec1f770a8981cfd0a0bc2a22067a42b700708c1ff50a4a02825069f08fc1a79066dc3729d20100250933a00470032ea4410030a9a4010296a00418ccc0101d6700447b00446c004541ab600a4c1a7e00a245b00241d6900b076e00281e3100907bb00201f3b0070a0f00182a7e00a337009069d80201d7c0070aabc01c1aa1006074b40141d6a004075e400c1df00020a9a400a6cc292f501a6d32d2fc13a069ad0dcabc9a46e8bf41c721260a4acff41fe2188b81facec96429041ef7ca86429041c6a068ec19f51f6062f41fae064dc1efc1fa864c93b0429700f722d061dd9dadd324ec100c0a6b8f328069a04d4aa81c6d2643e32818ba0fd0c1ea52403250d413586a9070e07a819ab072a8034c981a661332623e12018b80f70f50fb0aaec6cc1d7d0669419a62829ac2a8071ac3fcfd81fbb5b10a4a0bd50c0bd829240a9dc1d390a4c02ab90ac8829ba064901a5aa419fe064dd3e819aa64a953a0419610dca548041ca707f9c032994410a6f7b194c64152d66aa85c93b0479001cc801a6012d1ad0f92f123c3bb0818b20f52a242a068f82a640a4d01e7d076e55068c47ac7bc3b41873061b586af6a46a0223 (cond (Nat.blt j 38) 0x106fb90aa1468162a3ca9419e9001fc1a01e01d8281307df01a36060f120ad8829f3601837201ba0065b02155983942868060c0007f06f07007d06707e07906d072481f7b068d4183b07ea49d81e7742a961a058ac2a67301bba06f80283e066e02a29974e63b0418e1069dc18ff0019c1c81901f01ec1d0f0a0b01f78068c8183806b88b069c419b607bc02a3d341ff2068fc286236a30a4ef42a861a041dad0a4981a29327610a04007607907107a07b06906a06106407806f30b0a7b0183006b801f755230dca64804032e99c1068b418330a94328041ebcb65c94b042b3f5eb0acdcd0a0941a320098547041ab8067a4183c06addc9d8853889ac37290a0106ae6eb2592810699c19ac07b9a93258e810a8c82928427631a04006f06e070081f6b06894182b0accc1e2f06d9c1ab1064e41ab306ad8006f0670647c1b81b41c5959e07da81a2450019509c1078dc01950dc144192907a80b075802a330ae841c2a06ff01c3e0a09829350a4bc2a35068f01a2f079901d7e079a828e4734217630a051f02a3e0658c1c7d0a4a0bacb921724ca810dca758042b2b06aa5d6a0ca810acb16ccf8fa6150a41e9852090552a0ca817bd17a0689c1cf723f8ec1a5c832a04064188a60d41c4930612019f706a8c1a3d07fa12fdfd090701429b5e9754290418f2069dc2827068ae9725ce81 0x401030604697250e81004381abb0040b80dca528040101942e41866004543bd4aa1068100340f1018119800cc06be000c3a01ea90032c3ac2840082ba90020ae07e0033d2068f801160cef80102d02ccdfc0143941ae90050e1064e001500a2e8010f0a6d00102f428780040bc07a9c01c2ec1cae0060afc00182a69007482e3a6104241006341a650050a9f401460a38c010c0a2d00182a018730050a7075d80142981aba00a0af06ff80242b828f90080ad07fc801c2b01f2f006078d00181dbd00707b078b00182bab0051b00050a706b880101ec29d90a010020a99c00a30a806e0a20a406b07307407dfc1a39060fd60a0cc40a9a029f806ab869c2b6b0ada41df107b8c1fbf060ad20a9b82aa80a99019bd0a1dfa6144241))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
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
