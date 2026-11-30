import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,true)],[(3567,false),(1691,false)],[(3567,false)],[(1932,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4007500cb87304007300cb87104007100ca87304006f00ca87104007c00b98700406802ea598101800ba9640405802ea588100f00b98600403402a6180100500ca7660402c02e5d801002d5d00c87620400b300b87600400b100a87620400af06600987640400ad0640098762040000006f0402ea548100d00cb8530406002a6140100b00ca756040580325d50101400b97500404802a5d40100290400c87540400a200000cf040321d481001fc02e1d481001f402e1d401001ec02a1d481001e402a1d401001dc60098754040075100261d48100000007c1009874404007000875460400ad00b65440400ab00b65420400a900a65440400a700965440400a500965420400a300965400400a1007654004007f006543604007d006543404007b00654320400a100d872504007f00d872304007d00b872504007b00b872304007900a872504007700a872304007500a87210400c02dd8841001c4000003c100876240401802dd484100400a7521040085001a400001fc100875240400660087521040064008742604006200874240400600087421040580195090101c00873210404801950481018008721504058021c84c101500732140404c01cc840101100432140403c010c848100d0043210040000005f0401950081007008720504014021c80c10040032102040000009f04000023c1 (cond (Nat.blt j 2) 0x4026b0d965480402690c965480402670b9654804026517009865480402631fc08765480401710ba96380401f81af098763804016d0ba95380401fc1ab09875380401690ba94380401a709874380401a009854380402330c654380402310b6543804022f0a6543804022d096543804013b0ba95280401390ba94280402270c654280402250b6542804022309654280401310ba95180401e016f098751804012d0ba941804016b098741804016409854180401f70d654180401f50c654180401f30b654180401f10a654180401ef096541804013d098731804013609853180401e906543180401e706542180401ee0ba32180401ec0b932180401ea0c832180401e80b832180401e60a832180401e409832180401e20b732180401e009732180401be09632180401bc09532180401ba06532180401b80b432180401b609432180401b406432180401b205432180401600f709876080401660f509875080400b30ba94080400ec098540804017f0b6540804017d09654080400eb09873080400e4098530804017706543080401750654208040173065410804017a0b3210804017809321080401760632108040174053210804017204321080403803fb71c100c00fedc50402803fb6dc100800fedb50401803fb6cc100400feda504000000bf0403fb68c1001a0032ea50100198032ea401 0x100ea3ae1c824100e9b6e1c824100e93ea1c824100e8b6a1c824100e82ea1c8241008f7fb508241008effb4c8241008e7fb6c4241008dffb684241008d7fb604241002b7fb204241008c7fb5c4241003ab5d504241003a29d504241008affb4842410029772084241001e6a5c8424100d9be1c8424100d9361c8424100d8ae1c8424100d82a1c8424100bd6a1484241002d9d5084241009883faea601009803b6ea601008f83f2ea601008f03b2ea601008e8372ea601008e03aea5a01008d836ea5a01008d032ea5a0100aec3ae1da0100ae436e1da0100adc32e1da0100ad42ea1da01008a836ea5601008a032ea5601008d83b71d601009843b65d601008fc3b25d601008f43725d601008ec3ae5d601008e436e5d601008dc32e5d601008d47e02ea5d60100a9c3fa1d60100a943b61d60100a8c88c3f21d60100a848843b21d601009fc7fc3721d601009f43ae1d601009ec36e1d601009e432e1d601009dc3aa1d601009d436a1d601009cc32a1d601009c42ea1d601009bc7f83661d601009b47f03261d601009ac7e82e61d601009a47e02a61d601006d832ea5201006d02ea59201006c82ea55201002220009807bc261d5201009f43b595201009ec3b195201009e437195201009dc3ed95201009d436d95201009cc32d95201009c436995201009bc32995201009b42e995201)) (cond (Nat.blt j 4) 0x100dfffb6d4a4100df7fb694a41011ccdeffb614a41009bbea194a41009b36a194a41009aaea194a4100dcffb6d0a4100dc7fb690a4100dbffb610a41008a3f5d50a410089bedd50a4100893e9d50a410088ae9d50a4100d97fb6cca4100d8ffb68ca4100d87fb60ca41006e7fb20ca41007b7ee60ca4100ceffb5cca41006af6a5cca41008dbe9d4ca41008d369d4ca41008cae9d4ca410089b6194ca4100892a194ca410079f5d90ca4100796dd90ca410078e9d90ca410078b5d50ca4100782dd50ca41006fa9d50ca4100c87fb6e8641005ecbfffb72064100bf7fb6e064100beffb6a06410069ffb2606410069f72e6064100bd7fb690641006bbf5d50641006ae9d90c641006aa9d50c64100bb7fb6c864100baffb68864100ba7fb608641005d772608641005d72e60864100b8ffb5c8641004cf6a5c864101083fa1c864100ffbf61c864100ff3ee1c864100febae1c864100fe36e1c864100fdbea1c864100fd36a1c864100fcaea1c864100abffb508641005a29d50864100aaffb6e824100494aa7fb72024100a9ffb6e024100a97fb6a0241004c7fb26024100a87fb690241009fffb610241003dffb210241009effb68c241009e7fb6c8241009dffb688241009d7fb6082410048f2e6082410048f6a608241009bffb5c8241002ff6a5c824100eb3f61c824100eabee1c8241 (cond (Nat.blt j 5) 0x6168c8681017d4fb9d68c8681017cd528c8681014e14e61c681014d90e61c681017b5924c8681017ad524c868100d8950dd06c100d8150dc86c100e894dd086810178cced91cc868101784ce951cc8681016fd0dcc8681016f50d4c868100baea5f202c1016e21cae82c100cc1d52c82c100b965d2a02c100b8e5caa02c1016c21ca902c1016ba1ca8c2c100c99d52882c1016aa1ca882c100c89d52842c10169a1ca842c101691c86102c1014e9485d02c100be9505cc2c100be150dc82c100bd9505c82c100ce14c5c82c100bc950dc42c100bc151cc428100bb591c8428100bb151c8428100cb94dc84281010b7fb72a241010affb6ea24100add0a7fb72624100add09ffb6e624101097fb6e9e410108ffb6e9241009f5087fb72124100abf72e6124100ff7fb69d24100feffb6d524100fe7fb6e8e41009ccfdffb720e4100fd7fb6e0e4100a8fb2e60e4100a8772e60e4100fbffb6dce41008ff72a5ce4100faffb594e4100a93e9d50e4100a8b69d50e4100f97fb6e8a41008fcf8ffb720a4100f87fb6e0a4100efffb6a0a41009affb260a41009af72e60a41009af72a60a4100edffb6dca4100ed7fb69ca410089772a5ca41013c8ec7fb61ca41013c3f6e1ca41013bbfaa1ca41013b3f6a1ca41013abb6a1ca41013a3eea1ca410139b6ea1ca41013932ea1ca4100e87fb6d8a41 0x4066796c874a04066595c874a04047798ca54a040475c98ed3b040473c98db3b040471c98da3b0404b6865da3b04047a754da3b04042fa97c83b04063595c873a04063365c873a040631b4c873a04062f94c873a04062d64c873a04046c754ba3b0404a4865b73b0405f664ba93a0403fd974a83b04047e865a73b040630659873a04062e649873a04062c549873a04042fc98ed2b0403f1a97ed2b0406beb87ed2b0406bca87ed2b0406bab87ea2b0406b8a87db2b040423c98da2b040423b98da2b0406b2b87da2b040464865da2b04046c753da2b0403bda97d82b0406aab87d42b0406a8a87d42b0403f5b98d32b0406a4a87d32b0406a287da42a0406a087d742a0403edb98ca2b0403ada97c82b04042e865ba2b0403f2754ba2b040434753ba2b040674a87b82b040672a87b42b040670a87b32b04057663ba92a04057443ba92a04066a87ba42a040379974a82b040377973a82b040422753a42b04037397a842a0403ba543742b04063e872db1b04063c872da1b0405f1852da1b040638872d71b0403a3c98d21b0403ae754d21b0403f0753d21b0403aa754ba1b04062e872ba1b0403a6754b21b04062b42475b321a040339973a81b040337972a81b040624872a71b040622872a41b04037a754a31b040377764a21b040376754a21b0403b8753a21b0405f8872a21b0405f7))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1016c6e7b6a281016b727aea281016bf2a76e2c1016af2e76a2c10169f276ea28101bdfb6fedec101bd7b6fe9ec101bcfb67e9ec101bc7b73e1ec101bbfb6fe1ec101bb7b6be1ec1014f72a761ec101ba7b7ee9a8101ee5b9fb7e1da8101edfb3e1da8101ed72ba1da8101ecf67a1da8101ec727a1da8101ebf2f61da8101eb72b61da8101eaeeb61da8101ea72761da8101e9ee761da8101e95cb6eb21da8101e8dcaee721da8101ea5abfb7e1d6810168a1bb6968101e972ba1d68101e8eeba1d68101e8727a1d68101dfea7a1d68101df71ba1d68101dee9ba1d681015d2e1b696c1015cae1b5d6c1015c2a1b5d6c1015ba1b6dd68101dc72f61d68101dbf2b61d68101db6eb61d68101daf2761d68101da6e761d68101d9ea761d68101d971b61d68101d8edb61d68101d869b61d68101cfe5b61d68101cf5af6eb21d68101cedaeee721d68101ce5ae6a721d68101cddadedb21d68101cd5ad69b21d68101ccdace5b21d68101a825aea5681014aa1ae9d68101cb69ae1d68101cae5ae1d68101ca65aa1d6810129fb23f52c1018afb6bed2c1018a7b63ed2c10189fb6fe92c1011ffb23e92c10188fb5fe92c101887b6be12c1012b7263b52c1012b6e63b52c1012a7263a92c10129f2636d2c1011a6a5f612c10119ea5f212c1019b6a721d281019aedb21d281019a69b21d281 (cond (Nat.blt j 8) 0x13b1159e45d76a54ca41d87320905054c828179f4d9156d003ad33f4a545525cc681570c97e82b0725fb4ac13a00d6c1a51356a5990018e54f971ea96dffa08424162e16c00ed823059bc732f01afdbf418637b30b67c6a19b03b6a5a010fea96805946d32a4e811018bf55e916c58a459fb608424166aa93d82b04ca406eb6f776b060f401d4844137f0b95218045549721a05925c868166432a575cac137157d53d4c06f132c472765060dd4f89808b0dc1680a00d821306a4f486c12592608681873d21b054d84e8563e549310a0406eb32646c6ad060c5cbc63202d01d90e60ac1537533369731820b042d904201649731a0406a8479060b12fd90e5cac1543972b043635367131155b4a9c01fa1e61f86347270b64308042d90c60112e4743642f6a9ed75a055a4a8c06bf2fa6a15384e6da8732904bcc7c47842d94c6010b4310804cf400aa06a3e401dcfb6ff6ac101dc7b73eeac101ee1dbfb7eea68101edbb3eea68101dafb6bfa2c1017dfb27f62c10178dd9fb73ee2c101d97b6bee2c1016fdd8fb73ea2c101d87b6fea2c1017adcffb67ea2c1017afb27ea2c1017afae7ea2c1017a72e7ea2c10179727fae281016bfb3f6e281016b7b3f6a28101cc7b7eea281016a7b3eea281016f72e7b62c1016f72a7b62c1016e72e7aa2c1016d727b6e2810168773b6a281016c727b6a281 0x58f81c05f05d9bfd9769ca8101bc802a600c17a63e1063b002d904810be0edb41805506602c16f4953a82b041f9ccaa02c1f87320906d369ce8116c01dc8a85df8ee418e4a8732090460b60043102041e2a1cc4241653982b0401d4c4410bd009efea1cca410f2676632063e42942aa086882c15b9973da2b0725f68ac106b01af9aa09d802a608c15b92ef2b946d065a3728842415b419ac0fc07202a8fd8f3806a5273062d8199dc0eac192f1796ec253b5f92d0f28ac12fe38298037288c13f7256d56c7b68842414680658c0372a0416ab3ebb4ca83a061ce886c10a33ef207019d1da4e9019281726e500fb96405395ca818ae7ac1cdf42a02b49f42901fc02a5c94100a9821056b4ab5184193c5a96a53e500a8735041fa0c6882c1649831a0407244f5062a01927064954dc1e550e60ac10a03e40087103043206a727b5d681062ed4d8072c062917cd7f57e44c44ac2d90860167c0ed6438059369ca81570721a80b0403b63bc6aa7bb28b952a71b0654aa06c100a7103072ea042415b8678952da1b056ac3b6552010ae01a85bd1cc9e9818780eb5c1d19bc03faa14119dd4536652a52c06d06e1640706a217e5e87b3435210a06cf254a81da9521904077172d3684ae061cc1b41c89881a41915e95d8eb019419819c03674ad00b6432048b92b4c973a07fa1cca4113cb4c953a049)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x106101cd5d0638c18ba0cab4abc3f2e5a015301b401ccc19b3689fc3f2d9201681925064e0f6e6065b4187706095fc5f9d0f002150841ecb732904c7627372ea0241ecba829054995a09832eb61ec1cbad84b05554ba72a0402e95001543a82b0552a08281541a80b0418a063b2c2f72df60ac13007257ba7f83418f8064ac3f2dd601062c9ae019774f81d33552e1ce8154b731a042a372e886415bf543ba2b045061e552dc86816a901ecdfc419395a43ec67a061dc284259042016a7cb7da2b0592dc868101be9ab803f2e101064c1fa1ea9da03f2d52014221e4066993c3b2e0ca416b2fb61a81172cbaed8b0402ea0d817220fcb94805fc019665394e72bbcbda75a0652d94e815770609801e676523e0feca6804186c0edca680448c186f0fecb38043fb2d2010fecb68043fb2e6012362321e2060b5ee5dec3fae56012dd90fcc8e43fb25a010edc968048261064e83e05bd2ec608ba4ae43e9fe95b440c4c56ed8b4fad0dc3ec0064e52e9f1300ed9648048a65b69d681873da2b050857d401ba73d23c7b13ec065c1cb41a94b81825063dc1a429c18aa590c641060e9e4c06fa2281b873b0b37af3ea065b9cac1a14b03b6e56010608818f46fd07d0662b17c1979060e1c45bb403b6a1415e24a84b620d887d829029873bc0e00095327042d1486602c1c97d82b042d9486010b7 0x10b9742804db53c4652336314b00187d0cb54380419fe1b30b721080570cb5218053bcfd72fb6a6811c1b81bc3b6d4e01b54d82b0418af421a80b07e1084241b5da42a04ce40067d418e1062a419d48019432d4c601431063001a6230d4e601f9d694b9c2e550e010629419f112a00a9843059adafc1a3f069c0248a250cde5e501af99a819ef062ec18a35a22e40cb9538054e610a812d7881810c6082c1319820a06e7610e810cb93180407bd068dc4842e5c860142a008421304187c0b7421806552a0ac1421060914539821a05558077d063f8295cc419702730668c1e82b803b72c015c02ea58010685311f7229062895cd78c99cab72e761ec100da873072eb60ec1cb7d83b05f983f2d4e0107f7a8061fc02e94c01067dcba84907b2ea06410663f754b973a0596e5ce81062f0186a062894ea10a8153b972a056a50cd29f2df612c153b742a04fbc2e5d0e01437210a050c5c82c10653108054edc868153a821a041884f807660628c1b81939065b018dbe922477782e00726418ab060e5fed4f801d5004146f2776772dd024106d00ba74605a54ba73a05ba73d82b059d407600608c1a32fb6a281064c81965732fb69e81063b002ea1cc100da871058c94d04d86e0906a2b4065dc182f7f10965218051950fd5b45b42590c6010ba86480652e1ce8164b873a04186c1b6190ca41) (cond (Nat.blt j 12) 0x10edb43806d369ca8136d2ed07c00186a06ac58a0c982d9636a2fc061fcdc01c4490d886b82981a75062fc294196136e0edc6380544462401d508410740ba7428041ab9064a158c34f10700bf066881e478d5cd5d5cdc1dcefed769ca810775b80018ee00cb9750489032dc86010a8652c41dc1e198edf690a813ba3b0073001821069b019385ff33906f0648019722f3061d8d9c1a12a42f002e5d0810796e6cb9d82b0460ba72180428dd0ba00a9727054ec18fe921a80b041cc1bc2e81b94ee48681013914063065d40060e41a64064c17dccc419c18f8065a8ce4bac186e33f0600f319fdc7077076078639203d09553065d0a2d8f2dca8136dcb606c165dc5829700183606984192d5f432e064063d419672f20a20edb96804cd4187c2e7061a8cedc0ef00a9813041c01b977f20cb9528041c41c98cee5f612c10ed539742a04d2c196c63ba42a058f2e4a8111140f439810a050e484281767180069f8193f0652108050aa04281009521305d8ee4b606c10068c38d4ee9ca810639d845001f8ee5f60ac1439721a0401d084c10cb94380418e2b94d82b040255084101ff81a29063d5a5bc06b101a6e758e610a81241868064e13e656a10a8152a1bd016e41a02f01a26063c8bcc92ad060c0c843b6d8e015fa0731d29152e5ca8163b972a041c018b9064cca30db5d874a061d084241 0x154a721a0729fb4ac101ac0fb8ea832e95201316bc6bc6c019ec7eb94cba3a06e8f60ac1001b34063981abc3fa3aa1e01a6161fcba81907f2ea0a41fcba8390402e9d40106495aa03b6dd60137b3e11a3063f8fbc3c01b802e990815d0a01ae9065b419630649c5f8e81ba03b724e010edc94804684a0964308045c802590d015fc5f6543a80b056b419b606db06818ee9ca810087101043b6d520123c7fa067e499a4f2d4a81b52d81b040065d96b41abe5190ea06c1643a82b0592e94e81487bc19f9066d48d851a41f426b531a80b0594ea0ac109653180401a264a821a05ceedcf60ac117594cb73a040062c818ff6703640639cee17065f5b805b07d81fcdb83f818b607e3b20690075431051d55061bc32e55201b97d83b0402550cc1543981b04888197eb94d83b0419eb066a432e5060146d64ba73a04029cc9411be2251c3066f95260868156e72e140419320a0506608281b93d82b05df800618432e4c2010e564cb93a064ea08281931a80b05de46e41f03190420126100187d32f062c8e8c3b6d92010a33741e00e9cb9d83b042e5d0601064fc95640bf5781401950c41065d8190c4201065bc7b56b8187e0b95318046ac04381a4caa02c14bf080417320a0558c19a8001af04fc4fa07b0e764b973a0419ac0cb542804032d5101065b07adee5f8c7910ee5ca810cb4218041873)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x17bba85432905f069d418dab0063d601ae500cba8604193c06acc18e47360cba8680432ea160106e8c18bc3c03b6c901062b4036c84c15e4a54d21b06e93486c143a25700dba7305b5dbfd9e61529cec13b04260cb85480498ae3b6968196cba4a048248ac3fa19201864b21b040062d9ea97c97b81a3900da21305606e53b30e94062c06a8c18b4062c94bae9fb4ac100feb84043fae1a013712818fb7a55ed061068db6e88424152256e0fc96480478d1b40062b068003fb2c0100ecba7041a7900fdcb0041a7a062ac1a7606c8419818b7111cc1a3e067b019ae065c988c50c18818f74818c7c5074f069c83fb25201061d8f89a001a78062a41aff0cba7580418b4470067a58836e9cca41065b819aa068e81b300649c18a506dab6ea08241ba8ed2b076e9c8641dba7209057d59a58fc6e0186f1f515ba4f8509cf8ce6c198664a731a04bdcc54a310a05aba3d21b040062ad19c19e05a306ca06d17dc19a2066b01929063ac35cc40773b38d64a873a048258f0a0707640152a1ce8154a731a04bb00063981b3306299188197d0669c19bb06c8c19241c0150c841769943a82b0497ac060817a86b4250c42010656350cba648041a2ebb61a8173b00f897b01a3b067de52a1ce8100d8733061cfb4ac172d060f6ebb5d681574001b261b554a821a041a35067c4af0186294ca73a041839 (cond (Nat.blt j 15) 0x16b67aa06a9d6989e09e41ae70ee7e47222832a1920113527c65ba73a04aec19ff01ae49c43b6a1a01066e025220b0063c0187e1dbe9ac84901aa310801adc183367b06b88ab56861cee8ac1003b69d6014feda73109042ac397ae1cca4157c001a2e00a7535061929cec14f90cb8648040067982a01b3706de81bf6070841b24064d5e9c19330730cba84804c6ac06900dba53076e950641ba5ed2b05eac029d50410ca54080432950e0153c0610ab0ac0a86f46a06ea57c063e82610420106ab2a13486c1dba532904ffc3294c6010a16e80be0b4001f01b29066066841af8064a5dec1a019270709c1ae6069a81a604e72b00c9641804fe06da854390418b6e150e413fa06aac32e14601577667b87da3b05ee00068d01bf206c8c180197b0618cdad6c5377506106206f901bb6069a81aa20075321076e1cca4106ad8a0cba41804036e90c114fcdd8403b691417a43c18b873a420a0432e9ce01001bbc00da875076a14ca417794757bb068f85dd7fc1c818e5067001a29060e0d836e9042410cba4280453eada8542906a17692c1774068f45cb69084241015e0036e1d417337f37fd00dba7106e1f692c10cba7480419e7743a21b0400a40cba51805e06bac80658c1aba063adcf4a00a5411044067b419e54a8da8541906152886c126f3b83bc56e7f4001ab60639da739181ba80c1aae 0x1b87ed4b072ffaa281067980663065a418f77fdc9ea85a042e82f81b6906db41afb77a007420307f50842411f2ea7fd4b040071bc1c3906ac41ac03255101062d5bfd2872769d681fda7219041ba0001a7706ddc9f04803f41c6b076403f81b7900ecb97043fb24e010ff32f0feb948055941c3006ba01aaa06406706de9fa45072bc18af6f900a765504c8c197e6e66bafea7219041801b662f3069885bcbd1016e4da1697653b33adb52da1b041964001a7006a981c6406b91becc241c2c060063060dd6ec035d95417e406dd4c5e800b7655041b702b6688141a3e00cb764052eb2fa9da81cbed76a041b7c061b0183a06c844b4ad40070f83070981abe06a81a741b6c6f51875e313d0818716b97c1b20062a4ad1332917352b2ee1aa001aad070f772e9ca41070901abc069f986c1b6e6f306da9ef4ac14fea73290402a1cdc100a732107b2e8ca415bd137071cc1b2a539b6ea75a043b6e1a0100edb66043fad920106898a334073067acbac73387351651018f300a720304db1cb992e0c6812e301ba06653da2b0592dcc6813a72e000a88cc0d84cbc3dcaec18792bf643ba2b06dcf68ac106cc858419632be2bf001aad5ac2a20f45f0731a20b0418e9001a3d068e5100a76350459b2f69da811730688edb69d681001a7506a95af01a6706fb41b64062a018fa23a06b3e43ac)) (cond (Nat.blt j 17) 0x5bb98a8006ed1ca418bb0658419b577306de8cee17690e81063001b2807488032e5081c9da74a041bb007080c071f0029d4cc172400a95370418b5149c01a725368ac1064e819ae16276c06c9ccd36e1d0a41724c6882c15f22f72a074006ff81a7106fe81be606dd3fa90824100a42030419a96af5ef06127db95ea4b06e5fa92c12cbb49fc0069b01ba506fd5c789eae769d68127b2eb009532104c06efc1b6d209f2e5f692c1b97ed4b041924065e0196a7387aab93d42b06e5f50ac12eb539721a04c65c828132401d0a842c1a87420904a8819bbb9d874a05bd80073a01a3f072e81ce523a00a5421052eb9742904187db94da2b041922065d84a81aef874a20b061d2886c1539741a04be50c6882c1319740a06e7690e812bb001b20072f81cf7ec94329056b0032591010096433041c7d06dac1cad16006eecbfc182e062b818324e05ae96ba75a052d727b61281064b819a067a13a0feb968048f50c5cec1ba224622adb9542904025508c140ab7253b4ac106afcbacba8bb019b272ea87d21b040072f81b7f06cb4988197ed842109056f6e57b52c12a92a8001a7206495ccc1abc06de8197706d801be1009754104a8c32550e01b9ed85a06e7a9d6812c5072cc1ab62642e206c98b8c3a6e7aa16810ca8538058de14f486c106698af80669da874290425d08201065c6a1fb52c1 (cond (Nat.blt j 18) 0x10759818e7071d04832769da8106dac2e8be02809f42f01aea074dc1c3d06e8542e41ae5f686c110cadfb50e5c4281871a20b041a21060327069e41c642fd2fb7800758418e2071bc2d8bd01f09e41ec9001d60063841ae500da8140403690501068f4029040c100a810304182d070e025d04201113919b97ed2b0419a50a606dc8df46b41a65b9da74a05de8c80bcc006af5edfae5c8641066890e5c82810a02fd001af8074d418b606ae8a074cc1c630054325041d6d070b81bbc06e801b7c0ba5428041d2506fc460a8c6da75a04b94ac41b432e5460133633700a84210418f506d2e70bf2f6060841a67068bc1c322ed2e9009521104b001af1074ec1afe074801bec06dd81b7a06ed81c2800854240403261141070e94ec1ce3072d8029d514173e00a85450402a551c1060067a1bb98b8af065f05f426132e2a878cbc99a10a842c1a8421090402508441068941c28b92da1b04af8006ff9b0678c1aa9070c81b705336e96292b7b97da2b0432e58e01073d01be06eb06ea850a35c32e50a01429721a0650a842c173a067f80073d81ba600c9545050ed8e550a81065bc1bfe2e219bcd8bc0075881c2952a1ae0709c6c01b42b57e01b81bc1ceb06ee41b05854d94b880ae5e00af073cc18a0064b9cbb27b6168106cd056e3854da2b0614f68ac143606e801bee065adffcafbe9084241 0x13b8064a1dd81a7806ca01cb106b88193406eac3e832e5920111585cd5cc5cccae81c6007198bc8490187fd854329041c250ba85480479c0070dcbcee5fb4ec1069e4006fb44cc1ca93ae23222f075f46a05888c01cab101a20069c8ec9db078d490182e064881d6f06efd6981c3b065f99f83c88b03d0cc03f03071dc3e44b00361d141076c40076a41b20067f8182c071cc1d6d069c0bec3cc48ce801bb33be3bf3e0060882f03d81881aa6001b6a3ab22c072988bc1d7a1a513f1300729060a0077841ca85a966d076956d56b4198388193f501c019ad071c81bbc0ccb59fc7adcfc1bb2068e5d0e882c100ea48a81ca422d075e068c4f44b81ca2101f99ac1dbf5b35ab064481a211c19ab06ee81d6a0768c1931143bc3009543204abccf98f838418fc0a20f9001b66076901dbd072808a01ca23a722b075d86844ec4b003b724815b05a866807b0613c19a806edc1da0064bae5b696c10eb2f406be76e5d0a41067f03250860106eb81c6a075901ca05a16290739c3b6dda0100db971048dc196f5b300a7543041cf90670650b7064d2e57692c13cdcc2d4cd650f686c1943a20b06a50c424100d9545041a293afc6ed95a0419c2a83fb18e01069fc1c6a323321064001d7506dcc1d67075c82bc192c2e7063a01aec076b81c751210c1b6d0bc0be2fa0b00a227f0e009fe14811001b72))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1073e17e41d99b41dea077d41897f41cfc065ac19a36a12792cdf4ff466e713f6ef061b419fd7a71b3073c01caefea210906592e8ec1965a21b0418621ff006541004006fbc1bf15f8076b41c6506fad0e5993276a1a810a0067c4196900a8655045f41ce9741afc060f90d81a2e7aa001c320075411041c35071843d1b98006fd01dee077801deb065e4196106d94d80bdc1b36e5d0e41504d9e19a98bdcbe5dc84e0420025d0481070c8becbb94da3b0419b001a8cbd1dbc1b6706d85df42e84993e0be41ce2072801af3565072e01c3611a9c18a50edc648041a7632238bf01c734bb001bee077a01dba064ec1b3f33a2f12c3d4bc9db44cc6070b830b81244a52f7071c81871341cb6069d5065c8281062880076e0193906cf41db60688c1a774eb00a8203061ce882c1101cb2061b54c06007874a32b0419a7001b381c1ecbc1065cc2812f5db9732905e893001be406e80b9c29818330678c19a3071d21d368ec1b97da3b05cfc1c22071991e419f9069b41829741a20b041ca9001bb806ed99b9da76a058b01c7d06ec45941930061d8187a141a6a06aa8036195417717e73fd001bf9070bc1ce8068b01a7e3be1ef530064b818f8183f81d71071ec1c2906ebc694ff003259001062b418a3c9ed86a0419662f11a4c9ea86a06193486c176006ac0006ee01c2a2bbda87439041bf7 (cond (Nat.blt j 21) 0x5806798bd46c8fc0a072c42e9d060100a874506a1f692c11e23ba079cc1d3407388fdc1b33da84209047a4a99dc32ebb52c143e1e943dc9ea75a0656e90a810c9521804006adc18e5071b81d2c078981b29078cb6a1d06410074211041c6a072e91d91d49f51df6a0842411bf1b21a9436062e11846b1f981b3c001bf106acc18e1074a01e22465066d4a7ef06c9403b6e14106bb01a7806f90036ea001a87b21b041e29060c819ac067c2a1f6d2c1072801c642d1c1d0ec82c1391c06b018b295db74a043b654e01001be9070f01c3443d066b403b661417e606bf01e27074c42cdd072b4cf82941c7b3bfae9ca4100ba723058f019b6060b01b64067d819a406b881a6ea87db3b0431e31b276dda81070a4006fc802dd5141061b1d06c82c1073f0007295ec95a41ca1c9db75a065b6dd6814e67ae36d063e9cc6c82c12e576dce81001c6a2600728019694003fb2d0142e065f98881a7c5a006bb819a40fba7580402ea1d41a8dba7a0403fae9c15b8065f85062b16d0206fed1a01c019b4001c7a7a732c1693a70737a37a5072c8d936e54ca41063c03254c601071d86808e4007094ca01bc1c657e40719c8a85ff2faa16810c954180432d506017a154ba83a056b0d876a0c824106b9c1ca073b001cf5073dcff0a809f89f41deb1f61b01a106f097d18981970420001e35071c81c70 0x1181a1b80032e55816b3061a41c37441c296b7075f01ce6073808951e5ea50dc6884074b07f6d5368ac11edc6edb5a051a44ed19c5b41bb9065cc1da443d06e850ec5f8007ad8191ad01dab0b70a900edcb205aed1981bb706bdc1da2c9e874a05cc84e10e18f250a81db9421904025084c146317816706dec196d001caf00edba605aa41e7a067ec1bffa87432904796a1d04241db8741904ebbfae8864106b841d72070a41cb8973ba2b0403fae14177933fa1d064142643a7221b01bd1f4549421a054a874219051d90a0067f079c019f10739018ff079881d2e181df6735224079a019f500d87430418a2176068d05eb25f692c1060de1d368ac11760974218056a81d6206afddfc1973176001cbb079e418fa078f41d292a90ab073ac1cbf0074315041e6a079d41a2306ea49dc19eb06fbc7aca1c2e8025d0c01430106990806d801d085414ad073c078421b206c9c006fb06906d46c86dc6d91c40074900254c8c106fa81e65079c01aa606be8a9c1a2a062e8192c1ad074fc1b3e1a41a546f1a61a74aa014ccfdc02ea5401768953a42b04acc1a27001cb10a1073841cb506e80b911981c033f40a01b6766063d018742b2eda42190400f217a068901872001cae079b01e3e075a03a81d01981ae1473060b4a9179419e36675c18ef078c01ca0073f01a3f3c1b7d067bd9d403fae941)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x17ad073901cee7ed167081c317257ef063ac007bd41f32075bd19c19f2068e01ca6fa87429041d3a101da4061d596ea0e815ebfa83209050e0007bc41bb6075a4c857a41876061d0fed0ce54ee8ac1066fc3c4007298f07b841a6207afd0065c81db9524101a322c1c760b3068d9ad81a6600b9823041bb3fa8210905e9148c981490b4ef4e4001cf8076d81ebe068fcd069ac1ebc070cdbec1a6d06ed43a2ea150a41ba8210905a8d482e9d0c241c9da85a053fc8ee5769d2810b14e9953a21b04187906c8c007acc1a3607ac41d7506d881a28065da086e82c1062dd3e82e53ec8de552e8ac14ba4e5064f0187687ba21a041aff001b3406ce1aa1bc01c6806ba018fc001ea407a88196d0658c1af707bcc5b81b21072e16d40073941d1b90307a8cfa01962a87431904192f281afb001db913b0e50b7401c9ba9b8818001d0c44107bc41ef5075b03874a41b05306bb80071f01eac06f6bf068b41beb32f076d83882d0d6e7070c44e01ce4181af706dac03b6894100a721304bf49e0193b1a04ee076881cec23e4ef4ed1ff22b06ed50f656e9d281b97d21b045c12b51bc192f16616701ad81ea706a6ba068a01db10bd0af21b884cc186c061a01c3a502075fc1ce90738c1ce10deb01e2d76c43a5b0068b071ae074bc6bc0072c81eed06bb5788980ef85887841cac4397ab001daf0bb0ad 0x4784190a07be81db83783b576506c95719cac5a003fb2d8172c72e0eb9548043081b63066ac1df406dec18e11695fb4e317500a909a9388007bd81941bb9069fc19ed330062f418bf077b11f81b41a2b13d001f3b54776a3b0373068e84fc19e4141f78076d52b53070801a18cc1daf062f9ba51f41872068abe9cc42410edcb68044e9d9a56e9ce8146201107dd01db107bd41cf413b0c9540805a0dc95480419be068d1d90536d1633aa2dce97c1bf8d06fe81af427c1a600b964205d84372d92010edcb48057b1ff418a3062cdb91b941a21001cb20798803b2a10107c895d01aa373506ab4395bbfb3f6a68100feca50403f61d4106aa01b62a96d75b05ee41d24179001efd066d0b941da33631397305e706bc01a6a065e0036e8cc100fa875041b6606281bd03fc4c5cf1bd9ca83ae59201062fdffc0074b41caa078e00372a10107be01d7e42f07d8c1da006aa55a4906a9c18ff1c1c3706b9dafdaf41ae9075b03b725601061a01dab0818aa1495e06e00ba72a069e04cd784062eba8732906ea0c8241468001d27075e50aaea1d0e4107abc1be9067ac2610c20106a81ae158802ea1dc107bc01d720628c18a10ec9548058e41db343f6b8ba843290419ebba73109042c03b6a12010fb069b65769ce810019f900dcb910419f600edcb4041c7d0ba068f41a296bd069b41d78761767) (cond (Nat.blt j 25) 0x49064baa4f20ac12e04e607989a85ccb202c165dc73a05f9c06610800759c26bc6ab06bf4e44007da4187c6665c02a5954107ee41b75064c52e01ea40798880740ecb6480419264f4dcb9729056c3f61cca416f2072b887240eca968041e76dca94390772a4ca41077a92e80074f81e3b079f41fe007d84187463e07d8c1870b64c83b041df26b619bfd9a7725c824106be01a7019cabb2bf62c1feca82907f608424167d721001ca207291ef0183c0eca958046dbfb2a0241ecaf87b05ac59329ca81001d31073ec707bb818ff20eac1d2307e9c1f36061a58c81b63241ce928b34032a0cc1074a81a99c5ca9cf8d0eda858058c4ddc9732905e91f061881e3907795525cc2811b3feca209041c26065819c1a8dbc01e6d071f80074ac18f900db98504e901cfc07e801f2f061898ac1b3c00cb833041ce1db954390402e59541a9543290490799c02ea0cc1073fd999bfc1c77733ecbfa8b05d898983b2e5a01779501837076e9b9e552886c1666fda2109040071e81f76063b81f25060e18a93b81eb8954ba3b04183f954a83b04de002a0c8c1767fdba329057f5ce0006d06a9cce00073e01dbb077e5bc59c41ef700c9823041aaf060b41aa72802c1efb07ccc1d20165065067a8206ad117666b4070a1bc818e2063901df14a36a9068c0588007cc859019e92fa68c76f068fc1f7d2e5 0x4197507eb056e87bf873a32b0418be6a77a07f406ed13ec1eeb6a80c29c894b853f81d6c22600da826041c2d0728548148c1ebc003adff04b42a81a70001ee61f40ae00fdcb2047941ee7075f018e4074a01d264b706ba00075fc1ff7065bd3d81fa606ece55320ec1101b2e06ba1eb82a037254a016e06f6075e41d77063841ee0079f81ae30748d106b9520a007a98cfec940904700196b07e8818b567f081d750e46be7f57b1281f849828c1a69001ff206eb8196a07e841ef606d075d818be07f07c801efe074881d2007cd01db92c1ae207cfda9818b20ecb758041e4867606fcc1b2f7a34f16f2702881e760608419c19019e70c032e5c4172852c0b264182e001ef3075cc1f7e062ec1cfd06afc1fef06eac1a81f01f316a3181b2d6f007ae81efd073fc807707bec1db6062bc4154073941e2e73d01eb1ae41d7207df418ba073f87075c01ae006af01d320dc9418049fec972907b27e1ec1301ce1739001ee4075c81f7906d06e07bd01db1062a81fea065893a418ac074b19d403b2590106906306e941da2441df207495b981d6d075affb2ea2410703400000fc1070e41be306bfc1ab500c9813041e0372a5a014e56e60699c19a5a94c83b041d41eaf521970b041dfa101a35731141cb9721c80b0419307f67ec0a3075e59771ca81061fd9e8006be01c3207a841e21077f4187e))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x196ba85a052883001b627f607ac44f85801e77577002830078b0980282006adc1ab9079e91801ee006db43b590601007432304286907aa16801e7c063e41efc07b901eb86e70f6281e74574141eb400a8321048d04f0183a3ff076901bf22725b2072a9fd20cae82c164db83a04006acc1e78063d43c9b8c1b61065bc2fc30b306e9fb2ff6ac16e11be001d7f06ac41ef606fb41cb5481ea406b8c1b375adb94d32b06e5f4cac153526000dfc68099018323f7dcba329041d7b06fa65d2e8ec1c97da3b04325d0601001fab078994a4c06aac0261508107eeeea150e4107e9c20f80ff064ec007a9c1dac063d92074e818e20634ed68206cb81af8065a0198007cdc1d390620b106a941e6a0639c1e6c063a41ea407a99ab83901b37dcba8390589372e5ce41073079f8197753a079560fd8320904007fe02833079c95a81eae2232290b47eb001bbc00eda35048d41ce3078f14f00065e81fb106390c07bc47f5ab5ab8a6ed7a67e27fa075a090ad2370c283b07bb425cc42017226f9070c419a900a1fb0b5065e01faf21badf88506389aade91fe01bb84ff07bbdab070ab2295227e0075988d41ef90819a80aa07291be08c1cfc8d01ee10091fa0b4065dc1fae1dba9f84406385aa9e8dfdc1bb74fe07bb9aac60aa22852107be01fe20dabc2a41ca300a8213048b548d4981ebf0071f80b2 (cond (Nat.blt j 28) 0x17e93f25ff001df00a0ac196607df003b2e10100fecb5041fa806598283f20283107bf41838061d85948e81c3e3b4001def07dcc1eae07b9828770a0a0193b0658c1f7900dcb84042c9c901fa6065901bee0a0f42839181e7b00b965704282e07be81ee2272722061cc6b08dc6a81ce706eb41b6f06eecec5f8c1a3d17b069a48fc1c3b5f9228162366421ba0b041832065a88ce576d0a81001868060e9bfc007fc41e6c0a1982822064d41a0282456f072641aef06bb428a107bf01eb407b8019315b83b14c19c1df75166ff061d524a320227113d101c2b5ac061ac1bdbf800a1941e6b07fc019d5b81c580a2801ebf0a084ec019911c19345b7077d81efb06bb01aee07acc193049355bf8187412d07dd81fa217b6e8ca41061dba3209050812c56a41dec07aa76e1d0e41001fec0799c286106d06ba81eaf064b15a940a1f01ebb5b3062077c81ef706ba0e3d112906307ff4eb0d47e061bbea150e41854a32b04192e6f8061ba152e8ec10d690507b9019a35ff68c82410618818326f500283c076cda0f13c287707ad96b81ee607a89c874ba3b05a07791467c00283a0ef076c41ae106b8c1ea446a07ba81b77301ea607b9055bf0edb858049fb6e0c824145972e0e81678001cb37fd2cc0028350649080a1c01eaf5a7077981eeb06af01abe07a8c19200cb64180592ea0e810dbb01862 0x137ca92c81b040421980b059e41eed067a8006f07b90197f077c43e83b2d8e0107cb49d028be07b9419a006ecb725c864176417a723dcba8190440042103041db5741a80b041e2c6b572262262800197507e898f41aa967063b952a05acd8f81cf8dca9219044ac494007fa01981ebb065d82867065e81d20073f818707641731eb062e11a05801cfc13f077b800a198197907f9419a3070b4b101f247c9adc076cc1afb0ec9638041f7d1e58ee8ac1002832078a81fae202863065d8197e07ed1d0ee76007f8819a0070a81d81fba0a1e4197806207adde07bfc2a42865b9542190479138cb10f904f01eb007dd13ae5ae9d28100cba73053e4406fdd2062a4006f9840a0fc197a781f6d065cbf6e88641524707f81cf307ab1adc00a1cc1ef90a1947f0507aad48d3986f1395ae14c1adc00788c1fa707b88283c065bc197707eb560e773907eec19790a1c819716c1eb05c1ef80a190ac81ee607db8900a7421048a8ac21d2e8ac107be00108408106f8372550a414fe061f56286dff6e90a41fdba2090656e90e816b03b9001dfb07dfc1eba0a1e0aa81f660a0d01fb3065c41fab0ca7418041966065b81fa4342f9cc01bfa0a1a520a0ec1f275e90a2881ef1301870241de618ef81c6a069f12bc02908541061aff6904241c95da4b047e43b254e015fc001eb4520ba7d42b06e9ff52c1)) (cond (Nat.blt j 30) 0x163f6a872507c8cdd9af51b80070941bf91670679c1a3107c89a9c0078e819e20a2917b428b913207ab858c4e81eac0b80a3841fad067b01e22077f81e2006f881e7a065d81da807698616011ed81d7c06fe0193416916653dc72a0419e5068bc3b54c60107bfd0e80066c725f612c10a76a2001f280678c28bc07ea04d8672906fdc3b2d4e011bf066a0007dc01b42c41f260678428b22b70a49db68d07a9c19ef12b741e33062d41d7b284f01d61721980b041981841df81aa741980b044dc3725ca01b9c974a04325d0a0106fc002e508816b41b8cbd874a043b2d0a010028a9067981f672ae0a3e02a01eff066e81fe167c18e0eca638045958ea10a811800a507d881d3d060062cc8b003b724012290028c1fbc677241e2507be019b30a2901e79079dc3f44b81be3feca819045f151af06ca9a001e7f078fc1f602a70a3e41fb20a107be019b307fc40372a54100ca98504032a5cc10648018ee061dc1ff4ca842090772a08641070e0a95dc81e72380077f41ef0066ac1ef2066b40372e9417711280dcb638041ce70669c1ab907bf883a2001e7207cdc9f828ee00874110428ef0a39d307707bb019a70a2801f6c0a1e019ab078addd12079b41e6b066d41bb9dba8219076ea10641077dc4805bc81ddcc1d390738c1bb500c9803065d3206c1121066841ef807af1984307eb199c1ab3 (cond (Nat.blt j 31) 0x41fa7101fbb0fc0a4941ff107ee41a30062ecbfc1a281c7d86a1fe83b96801b664e7071b1409fe4a8c00738c2932064e43bd7a8e13806cfc1cbd07ba5e84007ae01fa10a1981a81fa507ee4296a0b60a3ec1a2e0a1f81e7c079e1d0a4c402a1d0c12f600a974705a062d9bb2a5084241383062d8be81a230dcb968047c06884cdfd01cb852d072b9500bc909970f50a3d81a290cb071841a357f34bcc95d42b04007bb428fc07fa0bc1090743407da01a23143220070fc1c372037254e0172f00bb90881c3f0658dcb81af70e44b806486a1ff52c1001eab1e92a3fecba4904b001ee7381a35063f4032610c195c842a05ca02f8007dc4fec298c062a029210ea07cfc19fa0a3cc1fbf07e9c28eb067f8282b3377e72712e47e81f72e5070c01dac00edba5041c33064ec1ea30db9428043941ca000b9541041c3900dcb530452e90ffa908641068ddc89c84500a97ba42a04b95be5bfd0ec00e20a3ac1fb70b44ad072f81b2c00b8d08803ea11410689818ee0be2ef0028e0067cc1e9b7bc001f6507980ab82f81f33067b81f35067c028e707ecc28bf07ad01eb21381691b807119ed47ac1cc26b2061f01b66076001f6407acc1e3f0bd07cc819ed0a3981fb22ad07ac451ea72e773067a428be13716807da06061ec187c6ef1372e5d2416ff06ca11c0de1dd419b253ba42a04a00aa81f65 0x1001fe6061e8007f9418fc00283e7bd00283d00753010400a0e401d8804100283900752010400a28878800a494297907cbc4d41faa069949882936069a418330a2b4d0ca7438065729d2810a4f028280085321041d6000c9833043b41cd30a2cc28b907fb85e0196107b9449002614c01108a88a41efe156c8196a0deadeb214e886c14a722b061bc0078d81c24530077c000a5881fea0a4d8197f072fc1e393347747a87a9001cf45e107fa429350a29828a06e70ecb768045a3fb2e82410c1cec070807e1e94aade994b01be806c98ab81dac00296e0e506b073c4b6e012907df81a391c28f75be0d3a09ec1933236065ec88c88bfb2e8a4107bd83c0012707f9028240a4c02928068ec1f7606aa56c769d0c641fa743290450fda75804985e80880192e064d0182207ae03dc186447c0028f30a5a056ba0bf0a29448c1f78068cc1fe00a4b02924068dc5a9697ea150a41064f0192c064c8182022f07ad83b019740f51fc1fb07bc030ea07dc56b29d0c42411fd77d061851e40072a179d4896a91a81f6f001fa60bb0ff0a4a01ff40a480296f07ef81bc1faa181a3d0a4d81ce71cbf018418bd6f34301022c193d4c3cd1817b81b69001fa50a484500a9645041fbc0a5b42e428fe068edf062edbc4706d07ea0be81ce5068c5fe94065ac007e8c28680a5b02e028fd0c1a3a7818ba6f006c))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x1a94c82b04e801ffe001fff07cc829b90a2941c0282506b80282706b8818a72bddcba829041bf706fd4df8182807ff1feb72a50a41fd87429049ac9c400ae06b1680a4b86b0282106af028690a6b41ae00c1ffb56b2fe066d8ae419fe2a6081f7a07de0a9419b8062a4ccc04f51735ad074cc01660ec0ac1aa0a19c28b90a6ac1abe28182406cb06062a070a49028fe76515dd14e427e6006a428b81650eb0608c906cac51829ba0a4ac28660ab0a6a81abd0629c29230a3f5d9045abdb821090429b107b0608c18240a4c1d0719ae1f486c17ee07ba41b73062901cc1f029800be2fd0029ba0a18829ae074bc1ce9066bc1842d01eaf2fe7ec0608018210069028b3101b261600e67fe0a607fe41ab40a18429a506ae018a22b10cbcc19f6078073a81d6607fb45df6a550a4132a2ba0029a306ad818a01a20a2c6a1d0c24195b874a041f6e0a213c0a0f49e9ef02061f4de819ea3272f7005fc28ae13b0e17f90a6d0283c0a6a01affb2e0a4107aa0bddb7f97e57fa001f6300fec8504007d8c03b72141001f3f171001f60173001f3f00dcb8104007cf4ad4007db0e94007ed95a0007ed55a0007ed158800a4800261908100293e00985460400a4f06cc007dc91e0007dc56c4007dc148000a3e002618c81001fb16b4001f3f269001f602bc0029a77f70029a76f90029a65b6001fe73b7 (cond (Nat.blt j 34) 0x1fdb7219054c825c842010070b95428041afa0a1c41dc3e4296006ca80081afb00407fc000c1f800828800a7a81afd1e90a7c828be341f6907cfc1b270a4fc1d4a0b40639c1a3d36e076bc1c250ac0679c1de306cf463ec242a02a350a8e428fa0a2a0f99ef45ba84209043060941faa3f706cb257610a810029e7281f6606c901afa0a4f01c870b1063901a3a070881f3c36b0a9182942a367ba0a297ed0842410a8c41dbfc95db4b0479028a13ec07dc029ed0a2e61f6e9281ba4210904ee01bee1b506c901a2c00507cdc29e207d841aff1e10a1f81af50a4dc1b40372e9810ab062f8fa0d941a3400dcba104292d074ba8742905eec282d0a1f4cd4ce4ab001bd0a0c81aed0a0d01aef0a1e828ec0a79829be1790bf07c56d481fb307ec41afb23707cfc9a0adc5c0b1c18b42ea3c1e33075bc18230a09840a7a820a0a9027b2a107afc1e6d060e01837060e4a8c18240029e90a1e428eb439821a05eb01ef5109e49fc1e6b2a1060d403c1fb00a6ec1af807cf06e8282f06ba82f15a81fae23426516d10b9cc16f061c05d8ad01e36ea10a41073ec1e01f7b0609018717770028750a39c1d72068e857b407c8800a1d028e6079ec1e25075841cf726506fa470a091ecc407bfc9a01a75068cd5371ca810ed54380400a3b5e981bf41630029bc0a2a01cc4074f41cf300ca823049801bfa 0x4036ea18106a941eb107ff4192f874b21b041b640f10a39c00670a0852cc2a661f6201a79378069dc4dc2a2638506d8c1b6b5bb064b4192c1ec0a6855e47dc2941a670e80b7c9db85a047e4cbc7e87ca1ae90e8112623507386572e8e810a3a535b1001ffd1003b6a10107fb0fd4be02a210a38428a36b96bb0a59dbc4c987c81a6407fe11dccc72ff6a28101f4028e73f406b4ac37a068c860a89c29310a2fc28a10a19c28650ec0e9073d838c1ae45aa3e85ab3b03e70087435052a83b72e60107bf018ee0a58c28ff07fa01abc06ad81a6273f0a0e7ee88424106ca41c3b00ba325047b1ccc1ff0068c1e9dce98b98c18b4069b2cfbcdd41a2d4a7078b44ac2e828e21c1dff06606cdc1921069df6e9d0a4133e67a101b3e5ae6aa1ea22d381daa0bd201ea407be01a680095434041cb51be225ae90e815a50165c73eb062069ccdc429a107507fac1a2b7e908da0c90e981a2f0155863ea4a2078a04982d428bd00a5423041df90a8d01db5c95da3b0579c1af83e747f079f81ef20b70974318041caf060d0254c420106c98fac04110a8c01db10a9ec2a793e00b80719c025d09015b816d0a1ec32550a01282a2006cac1b230a3b090e2063d57881e31071841e2dc9dba7a05590ccc1eec00dba23041c2d42f069b4207f8c1b312ef2ee063c8df000a89c1bf000b8743047cb6dfe92c1)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1075941b7307807d841af932e64dc72a0400af078941fbf401d81b730ed0eca54805e8c00e8a73c82b05ef110a5c400a9d828f0074fc19220a2d81b330a4b81d65138064bc1c81f3b07b941e21076dc39ae9f20ac17ba7a140296f0dca54804193d94ba53a0694f206c1f8741090694f20ac17b906bb41a20327326002901e2c07eeb61d0ca41d874109043883d02967064d8ccbb2ff62c10edca980419c3b29d60107f943b2e5201dca7329041b2394ba73a0428a166406de9929c86810eca64804007907a323067f4ca41b650b9001f0283a0a39c1dc1ba22be06dc029e407f98cf8bbc007a07b07ee444f862216b07bf5b811876ea1d2410fd06812106b42e0736e60a9ac28bb061ec2ab20a4dc1b7606db81e7a08193f3e9002a78069fc59c8d4ced7b400770780a0c82a77168641aa806aa99dc1ff43a9343fd0b1880025d08810a3882abf0094325041b72009543604193b064e87e82930069dd5e42976241ac7069d450c5d7f6e9ca4106dd01ca65aa57d22806b071d1dc8006abc1981c77079d41dd89b69fed2c10002ea18c163a06ab05c0006e06f0a0a50103d828ba0c1aa106dac7d15cc2970064d01a714236bf070ec03f691415fd001b41aa133d06d84282306dc418bb32f001b02826341aa033c06d8021829b632e0aa062e81fbc00282530a07fd61d36cac1075069e81fa8 0x42922548210a045f49b41d0197e0a2901b7a06dd81bbc0eda548043b6e4e010a3e64ee94a8106f9510608dfe550e042c1069881ff6a52d81b0400f007d0a0c9207a07917b6260a29828b00a9a82ab32429fd5293e33360feca98053e91cd1fc2aba0a79029720a4d028f87ec285f01da917606da432e9da0106d902d1e9dea828f106fd1eec30a0901b01b61d3486c10a6c819a107fedf8c1cdf9400ec06d0a1e81bb27e57e623ddca8209072a3b4ac17b2543821b041aa007fdded5eadf91eb000e90ec0750a0a8a0720711735fe0a2882aa06ef00dba770428a70a2a44dffa1d0a4106de803b6a581068c81b41bef0aac029ba0a5a0292a0a3c028ee172075fc5b01b6d0620a1cc1b6706d941bab0a3a81b7d06edc03b699810eda64804437822e37400edca705eec2a5f9cce41b3e06e90196636945fc002e950810a6a019690028eb0a9e028a006916b06d0a088036ea1c15f50a1e42aaa0a5885b01d790a4905981b67701b630edb948041ba40a1b028e70a6cc28a01403b72dc100ecba5044aded402ea08c1002a727028af0a3941b620a4f41d7406307fe02aa509642180428fe0a1e4287b07ffcb0f41c193d3c2801fed07da41b21ba7c80b04cd4031cc941335225771ce81064b019fa0a5d54869c2c17e500a5325042979340204e8706488297a064a819f70ecb54807e1d0ca41) (cond (Nat.blt j 38) 0x419e100b7325041ffa067a9c86e02c1ca7d82b042e801370e034036ea081341e640db9548041c290709c1bb70a4d81c2f0dba648044f80372e8c1a8dba5a04036e99010dba5480469019ef1a12230dcb948042ae50a4a01ee10a8e05f41ea10a9a41c330dba758043729d60107094e801eb11640a6b0296e0a4c028367b2da81066c1ffc1a750a8c4283c06de8ef81bc0082d08ac1e3528287d002cc28680683c1ea0067e4907ab8a3029fb0a6a4296b0a4bc20c2a3353f3f95314aa0608c00a1b5ff86f001280b1341af21c2b46bdf067dc1eac0a198198828292b06df01a710a4bc1ba84419c29691ab0abbc1ba40a4a41c2207b88036e14c10aae4182506fa428e30a3942a7d07d841fb7079f4de8807cf41e79078bc3729da010dca648043066a41c4183107906dccedc1827068069c42a24a52c81b04e002b08067c81ea7eda874904286006000db8730430a4a01ba10600a6801db71aa0aba028bd0a89829e40717a307406da428310780a3066c4007a90292506df8292706e9029610a48438c1821066801b7806ef8e8c1adffc182a7029e30669000ff0fb0a2ec28bd06fec1c253610708c2869375372062c41e273e106f9419e53ef00b9542041be206942f06ef03b72ce013f93f2067a81bf50028828b80a11a3081c2233e0a00080a7e82a200a10a2e428390aae82ae20a7b0293c 0x1072841ef30a0b41b038650ee0ac1743b82b0418a90688402590d81061f819ef06af02a35079d029c1e2c78287c1403729cc106f8c28c30a9e81ae793ca52a0429800a2cc1842f47018f29ca8193ca72a0418f40a9d71b6dd2810a2bdd0c6421805936dca81005b957028b62250ef06fb02971071801a028ba071e0297706fc018730a7c41e281fb0ace43dc7e42b260fb0a9dc2a33287cb8db2b042927fb8742906e1d042410a28c1b3f067fddc82a43c69cf6cac1ca7db2b04183f005a045828b01ff0620a2d01c720a5c4f06fa8186d0e9070b02a2d142a7106f98296b0a7ac1e220ac81f0a39018c2b651c036e08010a3fc1c6d060f5407fe5820287b4c1bb1480372dc41061f801654c28ad1fc7c28b1071bc296e301be7061a83981c290a8aa53294e810a9b41be20a59c28f20a79c1dfe0a8e47d02b2f0abf1b0f14df0a0921d2c82c10a3ec1c6907aec1ff5502a69cee0ac1060e070c2876381bac00db7240401643828a81f76828ac071a829691c1be200edc94041aac0a7881df91ec0aca9a060d83954067ce94ee0ac10b90a7f41ab906ea159dccae02c1029cae02c1201e3907eac19ef061c405028a607190297f1e10a6f479c38c79550b80f506e0a98c03b6c9410a19c01380a2807bc296107b801bba060f42e41bfc0a6ec1df20a8b42b230a1f8fbbb2fe1ec10aa061bc19e0)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x570af98718c2c28a300ba20306886c82c1873b20b041eae07ae82dc1a7436192886c106f9c50036ea1a01074ec1d610a9f02aa2062a41fe707fcea190ca41063c02cc3b61920107aec1be3fba7209040079cc02a1ccc110296606f8051a00af078d8068e079ac9981cb7068b450a8e81e71066802a620abec2b6b07e941feb078941e21076e403ee1d410a9ec607fb81ba8062ec18ac074ea1cf6cac14e40a58c1bbdfba7329045f02ac1e32006dc1cb30a8d92902ae64ed0aec81f3d07cd7276e1a815b8076c81e2007c9bb6c8424106fc41d7307dd57c401b407b882801ca86320a5f82b390ab8c29b928372592017ea0ec9648041cb60aff82bee079992bc2bad3f376507cc01d6007e801e7c5b40a9bc694d981db2011401cf9075841ae80c8e42a663ae0a9b01ef7069df2576cec15b207e801dfc001ab43f006e841a7500a1ae0b0842ab307ac819f007ac02a7f0a9f4025500810b95408042aa3072a01ca4072801e3c0c964080432d902010cb94080418f8061c76e50ca41a96432906e590ca417790a3b8193807bd801429bc0040a7dc00c2bb50020aed8012a07807706c095d41da507d8c01a017c06a0a3908cc3f44a41d81ac28e807707ab81b01c740acfc2b34125072981cc2b670a78429a52230630a4a81c6006fe81bfe0a5fc18a106281ab4f0ecb874329041bed06f942933 (cond (Nat.blt j 41) 0x1070e41c2906bb000a20a8fc2aab0a5906cc02e9c94106384fb018b4069a36e150a41069a032e14e012bd002848881f819e70aaa41f300ee073d850afd42aa70a98c2a3b7a2073f832590e0108ad01ae75f1567264564070f400a02712f30acea5ae1d281007f81f82b3e0aff41eae4eb102ae1069c428300a0b82be50759823a85f90a5881f7c2b162006b9001fd27507cac3a41cf10dba76805dc0bf0bbc1f7c2af7af06b88007a1fb07aad3a02b2806e067802aa22a60afe81ac1a01cf70a9e81a6d07ac4194807de41c390afd802e9c8415f500fba740429ad358901bed07e8428eb07ed4aa36faa1a810db62080429f000b6521041cee65b873a041fab181925007d01cc19b90a9ec1ea44e10640616819c9fc1cf006999e0a9cc1eaa0db7218042bfb0afd81fa907e9c29ec073ac1caf20287d07d8c7075b42aae653ba2b0419220c2b2e07ac0372dd60107bb4a9018b9063c81d71002bed0a6901a6607d901be44eb0a3894c4a8cbcc1eec53b821a0418f0062de532d4e8101fb81af20a6841be1007b02a6b07a892e42b2a2600afac7d87d4186727f0a68818ed08b19fb401eb0680a9a81ea10b0952e02b2b0ace429ea07de428e14f50a9b01d65075ac2aa6062cc1ee7063eee994ca41070d829bb653db2b05976dce810a2917b001e70ac948ec7c418620a5f42a66079f42ab84b4 0x42b0407fc418ac070976a190e4107ed01efc063882e5506013ef46a074e5ee549c00e10afa41c665aa082afb07be819b74700aae50d50cc00e0071941d2706cb4b5277f62e107af42b3e6b60a4847dc186406284fdc1c6300980988384aed4bc2610c6010b18070a1cdfd01fe10819b0077c42881bff061800341926dc9532904286d07fbc2c3e101fe90a4cc1cf9da84329041f3a062ea5aea1281066b51881d314ff002ec286e7ef07ef001d0c841201921070f56847bff69c8241fda73290418b20adcc1f35062f42abc85ba73a076e14ca411e4070dc02365230aeec296c3b20b2a42b3b06fb419a5008d42c3407b94287b0a2dc28b5070dc1c27070b5fa41afb5667e8002abb7200b1f002330b20a8e02c260aae02a6c068d1ecd3281d2750b981af9082b6d241d370acb13d5f853d02925008c82c25481a330749932e506be02ab7242b720aed418637b20a9ac2c230a5c01fe20b0c4a8829e81c02a151c1101c293b60c187b08290a0adedfece2400a5b81eae0a2b90941c3028ef0022f0ad0aad9ccdca02b30002b0bd7ea1086410aad00572062a41fb6431002b690ad9418a6074bd3b53b10c0bc81fb5571001aef579002942b632e4077b47069b01a6d2e30a1cd3b41c3b070ac1aee008a02a0291ea15b82a610aab42966282b620cec4187a062de152e8ac11e2077ac28714eb)) (cond (Nat.blt j 43) 0x1067a01d69002c7b341d780abec1f320618c286e0aaf41f2c0ef0adb40368c5010a5e4028840c100a3103041f79065841bab077e400f8241d740a9fc1cfc23b1829b60aae41de00b1dc2cb80a6b81ef607ba819330adf42b770a2a8bc01d78064bc186206c9028f606c942a2e065ff72e086410c1ff7732061c01b32065dc2a72065fc18710678990ee0ac1065e01f7406f881bbc060c429740030a6cc2c74064c06075c42ab60a6ac2b7a0a29c1d75060fc28f30a8acbb428f70a9f01cf90eda768041ae2060a01b37071d800f3101d6f0aad01dbb0b1c81c829a90a3cc1ee50a3dc2b780719c28a50a28c2a270b1b81ebb07fc428a7074bc5982cfee9c8641071d829fc0b407aa82cc296e065d29c6c42c107dbc0081bc28f05bd071881b36009bc2c6e0a6b5d0c2b7806cd01981b3563153c074cc1ca10afd01ff307fbcb91dd4182207bc428a10a1842b32077951ee15368ec106eac2b250ab8c2868064ec1dfe06cd95c4026d6d953a1c293f081b330bb32006e07584907c8c1b72077f41de7066f019bd07da4026c68657107ee185390a6a81ffc0a9c42c6b7ff07fb032c20acbc02e40c407fd4186a002a34062842e42ca6567009a42ba92e2077e7ea190e4106db418e407bf8fc91b447bc074f14a802675535345029a507fdc2a6c0ae9c1c39070fc1b2d0b62e0482e860aca81df7 (cond (Nat.blt j 44) 0x4433e071f4bf05f4297d0a4ac1bb00af94cf01f3b06c8025948201065c8286607e9b73aa1a81066e42a7e0789405829e60b29c2828064a99076902b2707cf8186f0a1e8408c801da81818720a8f818e30049ca9d80b29828270768c2ae8401f375740c2066a02aae074ac9a950a7941929077bc1afa061f8186d0fa0ac981f3d0ade01f7107c842965064d81b71062a01cff0a8f42aa2180076882b2507cf01d24060e41b7007c8028f000494a956076842ae6381f3557233006bdc3e02ca40a0942ca207fed30a78c2aac074a42aa80ac902b76077b42b26081e2506699b856a018380a184193a07dbc1eff0a58c193407a84186f079a42a3b06be95988900124541da00aaac1d28267482ca30a09029e2064981dec0ab94d07cd01af7061ec2b65065b028b60a2c0187a0769020a588186e0a8e81e680048cbd54075fc2aaa0749c9991077ac2ae4301f3306bd829e106494187a061a5cf8187c066902a7e0818780788c19ee0ad90187d0a2d401224c1d7e0ac841f380b2f02aa90749899772e0ca410aefc18fc3c2ae20a6fc2ca0061a028735a507894197f0adc81de906e80432b07e8419b1b65da3b0419eb00edb64042a70061b8293d07dac1bb707de4186d06cbc00fe1c330f075e82abf0a6f02c7d0abf41f340619428705a207888197c07cb82aa5074889841de6061c21cf686c1 0x42b220a0bc2a41de10738c18ab6f6063ffaff6a2810a8b002bf13f0700789c1dbb0ac81506b07dbc1b325ac06d0a7f42cbe0ad801e390ade8b0c1e3f0ae8019a70a3c418e20638c2062f828e50639419ef065ec1fbb00228cb81bc1dba501a8da41b3006c0a7f0286e0aff8287c062e4193a46800932d06e076e5306936806cbc1ac29fb0a1b480828670a1ed3881939004f07202a7206d076e1206836706cb84bc1a829fa078901cee072f83b250601009641204206707cc8196957e07ad81e7e062900139072ecf062e050ace81a81e21076d42afa06507da41b2c0670a7dc2b240b2e3f69cc64100fda750418bd062fc287f264063801cb7075bc030196b678073a002c1981db10aaf01d390acd02bf50b08c032a58010afc82bee064bc2078d01b2923306c88283e063e52e56c4196900acc2bed00ba8710418c1dae0abcc8781f6257f078b02b6d33d06c902ab9074d82cb10adcc197a0a39018b50828700a2e01b20067881b7507eb81cb4079003062076b42af21dd07d841979102ab8074d418b00a69418ac07eb41b7406787b3ea1a81078b02aa300abc1801dab0abc056c1f3f065dc3250c60157b078a02b6933906c802ab5074c82bee0aff02aad0a680286a07ea818ad066f82838062a76994ca41078a41b700aa83b3f69a8101c0769c2ab2074bc2b2a07d842aec0aef02833))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x100a8540048a48cc068bf5e0b0a82c287365f0564728067e958c2ba007edc8bf2bb6e281064f82ab26ac071cc1d720abfc1e22067a42b25075d818b7066d41daa142a3e066e02b610b39c1c760819bb066f05cc1fb007fe81bb0066f4d072bc19e80a8a819f2067d002fb715842b600adf82ce622d0b48019ef067d4206dc81a2b0b0902be00a8c46e0a84193306ebc1c76002b3f0b3942d6407eb81a2a0a8c01a200aff41c6a1a5dba52190405d8599121066cc2826082c250b08dcc57adc8d4fc19f501654bed82f7504802825142077bc1d7f0b70ac881fb1078847f568568169c05d517a2f65135819b156d0ff0a09002e9d481067dc900ba7540402ea1c015b90ecb938049d43e01dfa0add42b3707eb052732b933047306dd07dc2aa057b5a22742760ba7318049db61cc4241066f01fa4dca7219042a25142bf200d38b2002e9d9010abc81deb0a5f429270a18c1ff91ed1e526106d901fa1a72c81b064ee9ca810afb82a290a7fd5a08cc1d3d074cc8f01c2f00a2482c3cc1ff8066942bf77235bd6f52b10679c0285b402a1d1010082700070aa880182aa30050aa900102aa50030b0f00082c79001d41de00ad8c1f7a0720a889a0701371baa1cca410728403b6a1810a9b01bac0818e507cf019715a60638c1ce40a9e1bddba41b30001c81dbd0ad801f7706f0a7fc3126065e41c7f (cond (Nat.blt j 47) 0x1dcb8109049a82af4266541d2e001e8ce41d81d41e5b26b57f0aef01ff30b5dfb2a0ca410b0b42d23061a73b72b047d828af0abbd200b8735041d2a064f49d07b429f60a68802dc80c1a73b21b0428320a0e01be8831b20b0592a0c681001bc1c8cc42c3e2b2076bc2b340788d5dc2b3a076cc1a36077d530a0fc2b760aed02cfc0b0f1da98915e102c2ae9078dc28a90a78c36e98e012211850c2a64076881d7a100372dcc100cb81bc2c3b5740acdc1db0068cc2abc0adcc2cf92af07f88c06e941a24068f82bf30019c2bb007f9c2cf81f91b91f8071c41a65068f42bf2001981a830a9a89d0283a06f801bb62210729c7bc7a42bf1068f01ba307f807e02a60075f81d7652f1be001b01a402ea00c1315c02bad07f902b31070a98caa02c11ed075cc2be696db73a0400683270630b0d0aa01da50aca81df9195b42b30076a41a2c0aad42baa07f842b6c0b3cbee1cca41b873209042a3d073e41fb926306df01a350afa819fb0c1bb9070a41ca0b873109041a373b2068e002a9068e47c0297300c8818df0607845680ae942ced0b0bca8c8e32a36cac12670a1ec2d760a5b4287923f07ffc2ab906ed61cec86c10678402ff0605dc5650ae881fb90aca02b640afd02c2a7385f25660b0b0a81ca88c480a9844067f019bb065842ab56af071d81d79066e030aab41de5067e019f9470 0x10aa997bc1de4076e8af0b8c2b672bd072d97c02c31101be80b0dcaf8bacafc00b23750ae0a1f42a210acfc1e7b0ade0c3e10afd0282b073a01de9072f82bb60a0941a682f706fa0ba41c250c2c362ea2ed0b0c01cec071c57c81db92bc002c42b4dc02b82b3e079e82b7b077e02bf30a0a82bb52c1e428f85f9073a8f89880bc4cdc60aca8bc02ab607f2f3079981df6064e0eb82b75079b8bdc40aa9828240699cbd81be72e30709190e9cac1073a82c34dca532904b9c00ae0acec1e770aec82c760b1c01bf5069f49ecb801a73dca5219041cbc002a02acdac29c28f33bd2ec0afb82825197d17ecbb4bbc6dc2c60066b402e1ccc1075b8ab3f6dcca410aaac2a290a0b46ab2b6dd68154a730a04ae800a73660a30a15ac2780b4c42c3b0afa428200b690f0682028ee068dc6c9cec03b6a1c10a58c2a250a6c42afd87db83a0403b6dd410a09e1ceccac10631a30788829363f00a198283ccaed86a041a753c1bf50ad929976cec13c9f800a007d33f07b0b1b0b80184286d36d5a50af881ff90b4a81dbd0ad881e311de3c2c68081a65069bc1a2c27d079941d3368007c33e07f07a5a40b1acafc1dbc0ad841e3019d382c65069c42594c2013ee008730505e0a1a82ba10b1941be4231078802b65076f81a600b0fc79c2aea0aefc1ff60b19ddd58bd68c283e072b01a66a52b81b042a3f)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x12b1634003ac39c194fe82cc2b7807ad02c2d0afbc2bb50a1901e3207485b24863b081e3807a814e19070b8466032d3710a48028b62aa322681c320aaf82cb3003983a8ea5a202bac0addc1eb30b0b028630641fb2bee2c10a307ab82b600ad898f58e42bb1078a82b360afb42c7d0b10abc02aee43f32906ab41aac079b0a902aea0a8e829e43f727926714306ae02c6d069f89c7fb29ca410aaec1ca732d07c0039c3802ae42ee0add01eb00afac1bfd0a0e82aba441dfa0ec64380400e50adc81eae0afa42cad0b29c1c2c06ad08bc1a7e06aa81a81cf401408332a00e881ea0078802ba7323078a10e42aea003888942f520acbc2b6f07aac2bac078a42be607bac40b2a82ca41f80b79429f100da823041c2806ac0bcc1aa6079901cf00718d0dc29ba0aba0372e4e012a0079d4ab400bf0be2220b837e0bc3c1ee800eca64042b74079acbfc2b2b0adac1ea70b08028370af8980a60aaecb94b0ab942ae34345622fe7e607984c84bc01a65202831069d01bf423526a77c00ed8250429ecfecb7290403b6c8410aaa01a6f64cb73a07fac84241b73d21b04af41fe5078069e428ef0aba400aab82aaa0acc0983fb2e024164cb72a0498000b43770ad0b10aac4aec40ad841e7d0ade8e3e30afd8282d073a81deb073802b7e077ec1f01e69fecba79041bf62e42f53392e90a888aec2 0x1074b82a7c078d09d803e9744a84994497444941aae07180287d0b8b490acc5280da94e81ae30b8ac1aef0a3ac1d290b3b01d39082b77079ac1ead07abc2aed06bb42b2b0662740a894be42ba12f50a99c1dbd010704a5312544fa16501aad070fc287c0b8b080acc11fcda54e41ae20b8a81aee0a3a81d280b2bc29fa4620a3902de30a99028240aacb27b5da8110be419a2caed75a0418c3b402e040c10ac9c2ae501812548f3e41213040acb11ecd942b2a06aa41c3b0a1e02e2606ba828e00a3982cab0a7e19d0d90cdc2b7e07d0b78f6e1c4241fdb7209041de601512230d3e10ff203f8f06a981c380a1d42e2306b9c28e3074842e250b6a81eb7cba8219041d2b142ce3074c194aa06c113a08d80e9850a59c2a3b071ec1ca60ee66f073003ec5191d42a6e0a3a8180cd8bb294b202c10070f6283070cc28700abe82af20abc0c901e2e0748023a30a9b01e2463932d003083e41eb12fb070fc1e7d0f232a63200407988010d0fa06a800102be10030af880082bfb0020f607afc0082ba20072373b30f10f00f43b7102d7e07d9c85f90b3fc2b210abfd8f4032ea1416290a3819882cf06782b80a8b82aa007aa81bb706c9828660a2c81b250020b1c00103c4ec656a1ce810020b0cc02310ed22d0eb3ad0ea0ee0b6068102d7896a874a057842afa0abe18d8032e9d410a2fd8ec2ceb) (cond (Nat.blt j 51) 0x401517f2bb5da81003343e800d90aca400940ac90008e0a4e400db0a6531804014a5d13c299607f802a3ecadb86a041cf0060a82c340addf6d94ca4100dba670400c2947db731090400911018c015b0a8f4011a0a8e80110b4eb8011a06be000c2cf00064e100616a07d06be401829b00050b8880142b6c0040adb400c2bf00040a200407aa00102c220030b08c0082c24001c84fc1a84ec194913a06754c07bf082fe06cc8292a3e50619c333c077c81cf10a6981ea006407bb01b2306bae53194e8107c8c1ae90abb428fd001a1307013d24a067181b3007bb850afa01ae906bb36e994a41a65b72b042cbf06b982b3c0a8b828faedb720904d00f1390641367c4d41b060a68196a1ce8106cac1ef537e066072cc2d35072f8de9a9c1c700ab941ae30a3dc0081a81f7c003063071b000c1801c6a0037828a70024a1004bd812e2070b7b029790a9b42a670c2bc2b3300dba85042a72141e76072b02bf5072dc1eee6a037700fbc4a866850ac942cf80a88d1a829770ab32d461370cadb76a069b6dd6810afc000c4a44b543ec06b982e3008297443e36d53d06ad42b2c06ae42b320a9a02ba60ae881ef236c77c0afbcbf82a660798801284849c206a0afb8bac1ebd0a3dcca4ec81dbf442a6906ae01ef1004ade552124601aaf07184287e281ae4082b200abf82b2207ac01e3c0ae882b2c 0x400830aee000cb0acdc00c874f8800c5fc1c800d180dc80102ba1))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1932 : CC8.value h 1932 = h 7 8 12 := CC8.value_turn h 7 8 12
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v1691]
      cases h 13 14 15 <;> cases h 6 9 11 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1932]
      cases h 7 8 12 <;> decide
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
