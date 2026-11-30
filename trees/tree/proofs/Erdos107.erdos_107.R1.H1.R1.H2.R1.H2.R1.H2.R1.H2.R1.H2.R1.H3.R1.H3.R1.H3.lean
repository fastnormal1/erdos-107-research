import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,false),(292,false)],[(1435,false)],[(1113,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x109872080400a409862080400e9098420804012a09542080400fd09871080400f40964108040124095410804006200fedc504006000fedc30407803fb704101c00edcb50406803b7294101800edca30405803b7254100494036ea40101200edc8504007800dba8404007600dba8004007400cba8404007200cba8004006000cb9850407c036a614100400edc7504000000af0403b71cc101a00ea97104006500ba87604006d00db96104006b00cb96504006900cb9610407402ea198101b00ba8640406402ea188100f00c87640403402e1d80100b0a000987640401930053402a615010042c02a5d50100240009a00000003c1076009876204048036e54c10024803c2b402ea54810000002fc100ba8520402802e61501001a80261d58101f00d9654040740325950101b00000df0402e5950101800a965404058025d9581001e402ea508100300b984004029900987440404003659101001800365510101e00b9540040000008f04021d5141001ac02d950c1001a402d950410019d500965430400654c025950410018c021950410018401d9504100000007c100987340402802550d0101a00654350401802550981004009542404000000ef040255088101100654250403001cc854100a00732130402001cc8441006004321504010010c84c10000001fc10043211040000005f04000013c1 (cond (Nat.blt j 2) 0x1273b732109040271a73210904026f0a7763210904026f0ecba9804026d0dcba980401e20feba880401e00fdba880401be0edba880401bc0fcba880401ba0ecba880401b80dcba880401b60eba8680401b40dba8680401b20cba8680401a80dc87680401ae0dba8580401ac0cba8580401aa0ba86580401a01f509876580401a60eba8480401a40dba8480401a20cba8480401be0ed87480401bc0dc87480401ba0db87480401b80cb87480401b61780ba87480401b41e30d987480401b21e10c987480401720ba86480401170075437040086ac0086dc01641b909876480401e20fd95480401e00ed95480401be0dc95480401640ba854804013a1af09876380401600ba853804012c098653804013c0ba84380401781a7098743804012609864380401ae0c95438040129098543804012a17f09876280401300ba85280400fc098652804012c0ba842804016817709874280400f609864280400fb098542804017109873280400f009863280400f509853280401620965328040162096432804017209543280400e6098651804013416309874180400e9098541804013f09873180401250984318040134096431804016409543180400b809862180400bd09852180400fb098421804013c095421804012012f09874080401380d954080400b3098540804012909873080401320954308040125 0x401f5da742190403a617576542190403a1fec321904037f2b0edc321904037deba321904037bcba3219040379ca83219040377fe73219040375ed73219040373fc73219040371ec7321904036fdc7321904036deb7321904036bdb73219040369cb73219040367fa73219040365ea73219040363da73219040361ca7321904033fba7321904033d13fa87321904033bca63219040339171e763219040337c8532190403351277653219040333ca43219040331a84321904032f16ff74321904032d16de74321904032b16bd743219040329169c743219040327167b743219040325165a7432190403231317643219040232fedca09040230edcba0904022efedc70904022cedcb70904022aedca709040228edc87090401ad226edc7409040224fedc309040222edcb309040220edca3090401feedc73090400edfa873090400ebea873090400e9ca873090402e80b77654309040133ec74209040131ca7420904012fba742090402e00af76542090400f3e7632090400f1c7632090401e8fedc1090401e6edcb1090401e4edca1090401e2edc71090400b1fa871090400afea871090400adda871090400abca871090400a9a87310904007776521090400f3a7421090400af764210904027fcb3210904027dea3210904027bca32109040279f732109040277e732109040275c732109040)) (cond (Nat.blt j 4) 0x100c95d0a842c100ad61c6842c1012c4c861c2c1012c8a85951cc2c100aed909cc2c100bed085cc2c1012b09ed951c42c100ad590dc42c100acd909c42c100aed8c9c42c100b850c9c42c100bbd09cc428101281518c8281011f95188428100eabfb729e4100ea3b72e9e4100e9bfb721e4100e93b72e1e41009cffb2a1e41009c4e83b72a1e4100fc4dfbb72e5641011bb2a195241011b08efa9d9524100de3b72e8e4100ddbfb71ce4100dd3b729ce4100dcbb721ce4100987faa1ce41008fff2a1ce41008f7b2a1ce4100dabb7190e41010ebb1950e41010e3a9950e41010db29950e41010d321950e41010caa1950e41010c07ffdd950e41010b87f79d950e41010b07ef5d950e41010a87e71d950e41010a07dedd950e41010987d69d950e41010907cfdd950a41010887c75d950a41010807bf1d950a4100ff87b6dd950a4100ff07ae9d950a4100ca3fb72864100c9bb72e864100c93fb71c64100c8bb72dc64100c83b729c64100bfbb721c641007b7faa1c641007aff2a1c641007a7b2a1c64100fa3e995064100f9ba995064100f906cf1d95064100f886c69d95064100bbbfb70c641006f7ea1cc641006efaa1cc641006e72a1cc64100ee069dd950c64100b93b71c8641006cfaa1c8641006c76a1c8641005ff1d948641005f69d948641007e7e9d08641007dfa9d08641 (cond (Nat.blt j 5) 0x1017ba9971d2c1017b21971d2c1017a99729d281015f17a19721d2810179996e9d281015e179196e1d2810178a1969d2c1013bbb73dcec1013b372bb0ec100eeea1fb0ec1013a372f9cec10139b72b9cec1013937239cec10138b71b9cec101496a5770ec1016c195370ec1016b99535cec1016b19532cec1016a995328ec1014a6e571cec1016999531cec101691952e8ec101689952dcec1013d948656ea0e81013d252ea0e81013f656e9ce81013ee56e1ce81013e656e98e81015d99529cec1015d19521cec100d85d970cac1015c19529cac1015b99528cac1015b19521cac1015a8ce5951ccac100d9ea1fa86c10158dccb2c6c101585ccb286c1015899531c6c1014f60cb1c6c1014edccb1c6c1014e58cb1c6c1014dd0cb1c6c100e95d0b0c6c1014ce0cae86c1014c5ccae86c1014bd8cadc6c1014b54cadc6c1014ad0cadc6c1014b19529c6c10149e0ca9c6c101495cca9c6c10148d8ca9c6c1014850ca9c6c100dbdd0a8c6c10138d3f4ca61c681013f99521c6c1013e54ca1c6c1013dd0ca1c6c1013e0b9d951cc6c100b95949cc6c100bfd909cc6c1013bccbd0c9cc6c1013b4c871c2c100dbdd070c2c1013a4c86dc2c100cddd0ac42c100b9e1ce9c2c100b961c69c2c101384c869c2c100b861ce8c2c100cb5d0a8c2c100af61c68c2c1012f1952842c100ae61ce842c1 0x10953208055ad2950ed0e49c425484201102891886852c71b0402a653c1a20fdc76804feea1b1d2c15605303ec56e2e407e0fdc858061530cac1854c73b056ccffc8fc0a85c43b06a171cec1a85dc3b04da40310c8c100c7323055945ff6a150e41538017d372faeac1017cbb73ea2c10138fb67ea2c10138767f2a281018d3b7eea281018cb73eea281017a372faa2c1012ed79b727aa2c1012df67b2e281012d767b2a281018a178373aea281018992c767aea281017d2e772a281018892bf276ea281016e3b73f9ec1016dbb73e9ec1016d372fb1ec1016cb72badec1016c372fa9ec1016bb723a9ec1016b3b73ddac1016ab72f9dac1016a372b9dac10169b7279dac1017db6e79dac10168b7239dac10168373aa1a81015fb73b1da81017bae7b1da81015eb73adda81015e373a9da81017a2e7a9da810179ae7729a8101792e7721a810178ae76a1a8101782e771da81016c2a771da81016f2e769da81016eae72a1a81016e2e729da810159372f9d6c10158b73aa1681016cee7721681016c6e771d681016bee769d681016b6e7719681016aee7699681016a6e7619681010bd69ee721d68101696e72996810168ee7219681014bbb73dd2c1014b372f9d2c1014ab72b9d2c1014a37239d2c1017e31979d2c1017da9979d2c1017d197b21281017c99771d281017c2d971d2c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x17675ff0ac0a547d4730ae0ca643806e9b9d2c1652a71b0419c00605f56375ef5e13f90054321048a0f0fdc94804032e508118c8818c32fe2c18a53298a81014a14803298ca01ba6e73b0405e73f15a994ba73a0616e9ce8100943240432e152010942108042e13e2a179cec1001999883903e36eb9dac16ec583254ca012f41f20018d6950d578c1ac1843e403f721010fdc838043f72120107a0fd86580617298e81511e00321cc417285b93c02150c4136033e0781e05fe5b60fdc65804ae52943ec3e52c589cff489613298a8184ca73a047b4260c820146613e632a70b043f72e6015b484c632a0438c6ac032e18013e44e486ba73a0403fadd412be2e24f0eba62190432e99601016bd8b5bf56d418d0cd0c50a4ad55de1b69d28113ceda71090617290e81232017a54cd55ef2a35f100a873304fd17b215328ec12ed1e946185ca74a057d89c801c54390b76003f729013d9bcb88b56820fe03f6a16015a506443fa85c74b049f179800fdc74805a4203225a8014d4039d91412fc3fa5a6036a39dac1eda863904fad5ec05ba5fa0feda88043fb6a6010fdca68043f72a201218f53b834382be00743010455bd2ed01bf16906b1bd55f0db800000bc13f31b31311336e90ba6528043f721a0120cb594a1c6c100ab4032a18415323e2570355814b07378168a86dc3b040254c901 (cond (Nat.blt j 8) 0x43f0bf43e98c48a72a39d2c10feca680400e84fc29cbd7808a03e074b40c2d47b86e8e880372a0410f10f4017edfb83a16f854b227e66e0f467c7ed46c7bc0fd4e200e7545053a5ed56d45d4ddc6ec8ac032d94011432d94e010ab0f44b717d53f0f936b018e83903893d96e88883c96c801d0c84163f2a36693a97b767f2251e70a90ae17b1713a343152126933f0cb6528043dcbd805e90bb4d8cd88c1fd44b3547a560c4e42b029ce6676653e51a1293a4dc422a1199f518400e05e8481f87a02ad8c98892c9300ca87105313731994836f50294f8c5fc5b567bc4a94a154c873a049c8965d079706d01b11890d25321ca8107657556d63b740398e09f19e0312c42aea8643904bc58cc027a6a86365e07a1cee82c170ccd8c403bc5ac783eba7309051fc82772eb7ab6730ec33300329cca010617005e8197d92998d18980150c8c14b52eb5002150d017a000a764504d87ae9cc6410e454cd803a71f76354b1017d02b82b1b898817c12801b0372196011b500c865204490f98dc84d81dd9f0ad98a0da91b84e90f8029d0d4100cb6560432d4ca0154e33923706673013b5d8780250c981258b8f00b54310552e9ce81cb4d73b04032d50010cb5428043f7152014261786d4e94c9882a1b9cec1012911e97a2a1b9d2c186ba74a043b832e1960101e895c032e9da01854a73b07ae9c4241 0x403ae9d4100eba6507aebddac1524203721520185cb63a06172dce81eb632090772ff9ec184a632a053d03dc01631b1dcfeb8a06ebf9da81b85e73b053c003f90ee0f694cb73a0652e9ca811e5fea72090406316292158d1b4fecfaf72ffaac108008183e6f56ed2f92ef523004e0183e1e64bc060b0306099af85914e85b49f01dc1d059d4a91d05b06a0ef98fa1c6e82c1004d92e8182a1e42ec2bc3fe0751a663c07e873ba1b04ec4da45a8062a7792d0d10a8ba83fb1da010fec868053f0bc818267206ee57610b236222ec8730907b21cc6413fc3ac06616526c36413d018dd894b953e4bbdbadbf4182300a873505dd58773ecb8739049cda29b3fd3f547b56b3b53a9ea831090458594a0c6c113828ff5c001830771518818e1dbdfe1af9ac0182f1365245224ae7fe13f707e8372a1a010fecb98072e39d2c1404d8cdd90a1c6c113366a23a19aa196e10e814803b2d941488dbaa3dd2c10dc652805301da1db0372dda016f0ecb71090403b72c0162c7e532c2f863e0dcb53806a179d2c1cb5e74b076faa1a817bb0db64280406206b64fa73f0dcb86805cf002a1c4c1ecb8719050b48ec8d4372d9601cbea86a055b50bc01d040413786e61264e41437194e01435dcfea6a0406754ed7bd7340d5b50bcdd4512322b4e10ba65380407f36730f96a17f24717e11224e74eb5e3732)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10639579ddd53fc036e50c194b862a0403b6e501db8e76b0491969f6ebb1ec1baec76a041b407b0125315c818f37a23ae5b63a2062f9781db96e0e91b91a99a819f9db2a1b1cec1b85c73b0761b9cec100a86330498036e152012ebca6e73b05fc03fb6e6012ededba709076eb9cec1190ae52e8ca810078d59c18e87773a35ab3774616ab58032e9cc14ee0e35a036a0ef77262c7ae7f27f00dcb848048d4372e52012365612e98e8184ba62a04f8a52d8ca81cb6e73b055b19b372bf9ec1467068eca62190401b95a9005432604de13902e55d8d803945952f93994f1a8003214d4100cb63504372cca0185dcb3a04032e0dc16c02d8c8810ed854804372e160177266842e16916794dcb3a045165cba710904eca16e98e81cbae76b049220213015b55af2fa9da81cbfa76a047f454002220eba7680403b6e8c1355bbb7f2e281339cbaf76b0436e9960101ba0039d0d4166b0f36f32f12ad85cb43a0436fa524158898d1ce1a85cb32a056acef4019c915f8dea172dd2814b3005f1ecd01f400dcb8705e946848a541f50fed94804ba86f98e19d0187f73673413372e4a84a6854cb3b043fdced584fdd094cb61729ce811691c02dc40c1feb7109057a36badda811fb1837299601a62cb1b04036aa62b71b04e94da62a0769b9cec1005b9e95ba16e1ce9de84998d800000fc10a41fb66b 0x10179819677f642262c3f87385682b2129ea8f76b0405e406595fd019306327e077c5818224be2ba42062a064ad59821e807e4604f02292310f3008fcae418214bd1e777b3ff6818786d7c578c19647f36273f3061e8192f6317bf065895955a53cd94818f7063d767a99681d9ec76a07b67ddac15f217307127b0742b219fc831f51f306ab94d73b041ac1a807765be064fdfb8192a62c7ba3fa6243f0730064cdbc9ba1af1baba98842417b77f11f30701c1c8985ca62a043c005bb064f1fac19276297b7350dcfdd884fb5cb5fa4f0086321061a98ca814e100ea63505b89b91afba9bdcec11eda64e73b041af73faa2810dca64804690e8a1b28ca810018694e2219e1a64201cdc03b661415b0064c5f8018fc5fe7ac76800a853505fb52a5bcc1f90acfad7d4f85c840218c981862a71b052d5addca86f73b049c002272a100eba7304183f00ed977042e96a4192a7b93e55ed3b90618018f55f77a55ef3bb52f06632d32b2bb0bd196d47d003fb5d410feb948044e8aff73f9da815b83a65cc81a1b6e3f9ec100880ac018b227a060edcf169019257b4063c17c9e8149b2179cec11d7148f89d49efb2bddac10fdb948076ffb228100eed795efd4958d56c4b976e3b1ec124057d063f9eb418e95eb7793b9382e96b43fae1201ebafc7b0401f627057a063edea8ed96f8ea998036508201) (cond (Nat.blt j 12) 0x4197a67c46a6744605b867066c7604ac0dca768057654d5a6fd2fb7618b286c17e295c873a047eccc40086f419d8a819a923d7e2066ac183a065d99e018264665b043406168bf0192b2e506a63c01eb41831629066a81839065d59dd1959bd0edded6adbbc187d06a2ed064ec192a00fa8750403ea19410af5d98d7950c41900060e1ef989819a7060d8197267406089189bb06e420ae23b064e9cd1ce0b850d8be01941a407ab0767bd625066981835065c59cc18214615a9198cc72018634ff060b4bed9ad0ddddd6bc55e547f43d4354ef00ea865049d08a18a9999989980bc8db8a4263f67a9da817b90ae5120649018bc4754c3f6d9601590b8c9951ab5c3d1801e9ddd588419a02340727b9066881831065b59bdff50f56943fb5da0162ea85d73b0403b6a1011b1060f13e16916996a0029d94416802e9d9810dba7680402e9948109091128bb018fb2b5698b0077f77d06a5f9065e818290659599d0d58fd0ad68d8ed8dd8d7b69cca4147600ea87504cd763a9da81d9ea75a04db4029c40c12e200edb960653618a817a40d9532807b6e842417a600fdb9404fed1876e3e9ec195cb73a0436e196012f0b8ca76a045d02f402665ea065adfe90998c0ff1cf32a39dac15731eb064d58ddf955ac7ec7e87f41f440a636d36b2fb2f50680fd2e106906adbfca8a0419b2bf9da815f3 0x419e74b15fb72b6a76a5732c10b05e8aeb71da8112057b94ba62a044a0a73e0eda6580698b706c101ad5285f849ca152dcec10fdb85804f123375577b8dc63a04372a160115c859eea371da81edafc7b043b6a160102e371ce810f66ec061818cb1c2c100b8106640679418741c99dec9ed0193e4a06aa4767b6061ca1929cec1339066bdac5ca41977064e0187f7f50730eb0ee53d07546946d0f027bdbafe7b049995b99d11c19b92f84bd1813883fc183c94b832a06e1b1cec1db8e73b04d01ec8306263e066fc186e066a9ab11e9a911c17997a1a899f19e9dc12f19f818c190df1c06a2730eda758041901ac18f6061e41b5c53756546906a06507006e281c8020cc98f019bd061b019a86aa4786a246e066d579802a1940147347146bea8543905983ae9c864167b67767532743b854ba3b05e59fb81939063c418740685e152842c1463fdba109041a52a01ac1a81b0ce848c07bb32b0a6635066d8186506685a8c183147167b5b95bf065e01873060f5fb54bcd5906635d8152bd1953fca948e59cdd9cdfdb4d4f43801981936862ba1b0419036e1920143fdb8ea7b0407a524c1e4061bd4adfa58c419b206184197d67f060b51b59dd18de8dbdd51080b926606595d95cedcfdcf41c0182b07907b2ec26707d32322107786ca73a07b29c424101ec8624186c52862e066bc183e)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10698cbdd9a99b8552677a6f66f407b42a072dbec76a04717966f0b772500eca75053c8bcc3b29960106d72907907a2e4063fc1b179c033c061901a326e00698418f04fc66855be13902fdff1c993c81832068fcbcd9a881c9cc03f72d410608c81752f7dbea76a0652e98e8106c6fb4ed2eeedba719045dc98d4f01928062d85f05b36db9cec10626e77e77ad17d0711e42be7418f95e300196d068b1ae81a392edb94c73b053841a3a063a53d5984e6f14bd0b8065c81a257276ff4eb060ad8ed8fc7a43e8d00dcb9204186c254d0795dc73a05e70d9c5dc3b6e0e01a86320906e371da8194b863a04006594789fd81a246b2068c4b953b9988ec2e9f1c6c16ed2e2001963068893b1bd9ac01a2f2e313094b873a058dc6fc8b0032e1c415bc7f200fedb3041a2e062f43f6dda016e44b00ab7e8067e1be818a84be7fe063b019f362e6322f106c45cc98f0ea8ea00321c4c16e76b7063dd2ecaf17dba710904595c5b4063a06f86cc5baccb1c2c10fdb32804036e0c41145cfb63dcec1ed8f76b04d7af00db863056b04b83e00064d86cdf9c19f56253ab066bda8c1a24062cc19ef6f1061fd2fdba52d418a785dc63a05e94a632a06e9b1cec13e98b1c6c100652110569818b27a853446485dc32a040067a1ba8187885dc73a06db71ce815403b6e1010edb85804592152d8ec100036e9cc1 (cond (Nat.blt j 15) 0x54d94b81a7277406489db01a6d6a86ae632061d8dccca419646207f83765a236b23506180fe88e8885cc818323711e862e22e22f0a8233001a7706006694ea0ae1c941aa433824cd81aa6064d54d4189585dad4dc18776ab00fdc73076ebf1ec1061c47f4c9819610ef5fd22694dc73a065369ce81561733060bcdc76bb1da8162817422d0659b2e988641a62b10b0418627ec0185396a3068cd6068e0a2dcbdcb50d45dfaff1da810c7fc2e767ad96810019ad1c800ca732054d5ca403f29d416f8069e419285284d006991d9818f467e6a0228edbfc7b04a274061947c5cc4beaebf1da8185db73a04784ef400669cf354c19f9cd82dd1887dc6c4890006698e31bcc1a740648d4bdce5494186567552328bd818630cac11d46c088c8d87d84bc2c367aa168100db5bc41a720648548482f4060fc18613a9309285c41a3d73f52d7375230618d9ccff4df80372e9410a61adca8f76b0449d3b7b6ff2ac1dbfecaa043f47c3b23ddac1d9ec85a040065f450edb94804036e5081067d9ba01a69063e01a34736063919a818a00b43a31eb1f8064e86946911a85e459c5f36fb2a28100d89b981a67063d81a3273406389489cb13e01a3f66c6703f643042c064f9c99be9ad8f4f646a4683f83f243a3be854c72b04e80187d001a366e40699418f452066c65bf13a038c182072a4f6060d81924 0x72d8c824122d85db63a040067c95edb9c9bcaf1de5cfc1ae0065bc1aab7ad064edb941a41a81ad09c8ac0067c41ab006273e06af4dc5598826e06288dbc4065f18e08b56e83f95e9e901aa53a306afc196e56e1f96682676e62bb77856207b079065f88e02883b450e95be0edb658043887f5bb76dbdcec10be061999900067b8506ab5cec1aba36e7cdb09ac187f1f66655776e32b877507856306af0196b7a156d062b41aa26bd33e0ee062a43c4767fb6e9e4100ca83505d8c1f5da438803298c4137d0f80f2001aa973706ad8da9b36807407206ae0196757377d569062a5ae47b421230f433a06294198307c0f607b7635b7333064c4006aa15c927660711ec73606ad4da5a36707353e06adc196677c5686b86be3cacddc03065d0ce43a418a4223dbaf76b041e83d01e56c5d856d43d43dc192f16a0f600d06a99cd01ab5065915915c1076406a81e898069806061e0700ba65004af01ab23662364d206e066cced87a4d901c18b418253a3108b41dc7a83c96cdcfc7cc1e47ae536d8a811ebb62c71b057cd8e4006980eb01aa273006abcd8cf62a060881ab1065801a7c77e501a3c94a532a06e971cec1009842204d942b818a594dba2a0436e95201264ba2c71b04183e54a210a040069e9ca01aa733b066988ac0372508194ca73a04656209cd8506106698ea4ae4a33706a9c1936)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x17e256817401fb401950c41065f81ae86a042e00b062acec9df419e77e300c87320419bc060c803721d415bb06bc9ed402dcc5415ec0dca0186806390a818d8da19e0da8196e86cb74a0402f50dcb74805bd5fcc197900406adc0259098100206b88006b95dcdbf5be56bc1af406bc9ee419a33a606ae96941dc3942c0f7b77b57af357c44d8dd459c699dec6a06a4c27694db83a0450715b47a406188af1cca842c117e3b666b5e1066bffb2e86411390ecb85804006b81db81aed3a15aa7b4284c419ec1c9c41a037b06f806bbc197e5a00720e00ab7aa1a11a31a47b237021dd9eb0606b9dcf84066c82066b04dc8edbf0ab1780006afddb41aec3a05a97b3244c019eb189c019e5321ce8106b95cf00321c8c1066bdbd41bc2a1e9f6fe9da81641aeb065e9eb8db0477256c39ea03fa9da0116f5e7061ed98d9c45d8183b17a656ecbc8a9c0067ec1aba5a411ea9bc9da01ae9065e1eb95e81ae737b06c0ba0a57a417b17d17e7ac36a00a732305dbd5a44ec1ab37b50658c19a76ef2774656f37e92e42f02345a9b73ca0b048e83e43b08f88c80069d419f806adc1a4289d941ae437856d06b98197506ac5ecc19615a17ab06ab1b9dbb5bbd93763c9d403fb6dc1062a0b85df95a0bb4a066898f88cd780ea470688d0277db8f76b0418bb062847dfb6fddac111dc838d31f327b237 0x418e4475001931064ec49c9d836d90e015a80db652804dc11cadb29d281063804943b2a1a01001c41c8975fd81a0a4e4064a018f23f97e4066e91d4182a06906890187a06a3b23419b23b47bc7ba652ba1b054ad4a51989e4390484036d95010db54280430678c5d152e1ce812ad2631f51f606088f8cedc192e26d00eb419ad060fc183d060e419a30da6438061b29d281472143f03dc7c8ef09a8ab0adcf90006906a55fb8180032dcc814bb063fc18e93f07bb066c51b1fac1821067ec18715fd38ea419a9065e5ecdec41829521066dc42714819291e17ff2aa3be3e2066f4ad4183b060d616990e81ba6c74b0400660657fe067e0186e063991a4e9819a67ae16f7b062044031c40c13ec7b7066b5f9d7e5d8d40628c6ad94b706c17f80bf00ed654043b550a010c19b63b754da73a045b05ac03a0060c8182c065da1b71d2814660ed865807b7f2a28100193d064f81920063d978019b0060a0031d514100c764505581488326273824c803b594a01062950d801bb2371b700ba714040064d160678818b63bd7a8067c9fb8d067a0183e39199ee1ee8031d4c413326a5067dc197b7694ed2f17a91c1a68063e418ef5b9067a419a96a3060941821254eccd803194c810ed6538054f5587b7f1da810e323adbeca6a048c036d94e015620019bb32c067c5d94dbc193f3710c4fe19328ec1) (cond (Nat.blt j 19) 0x15c196d06f0019ee06eb82e418dd061c81aed066d8197e065d01b6f63e068b92d018ac062a818a24bd4f6eb9d2c13d2d9add2d019eb5e311290ee5cf4032a1141067982a0187a6b4064068a196e90e81002cc1baa0b5062992c12e4197a062a0c4b3061f1ad019e8061f81ae94b15b82ce8d791ac01a7809621080419b106da8197106ba818cded6c47e5cc418b16a93ba841a70b0597290e813670688c03fb29416ae37e3a7797916e9cc0ea8372d8a01b85c74b058ae106810db8538076e39d2c10019ae1d4994c8ec4de0eac0066841963065941967065bce9018f76ed6e56bd063cd084dc48bbb6e8c24106298dfc3faa1a015bb5163a4061fccfc0066f01b7c0a7067f12892ac196c2c80929418f23d4f8ac00066a51d419bf06bf149c19fb061b403dd9141061d819a206cec1ab94a15b011cb11c4e9818f2538066d3fb1c42416a32ad6a1663066dd5f419f52d97710e81201b0056136900dcb9004aa93f1bf8dbd6c00066d4197f066b41b750a047b4a40619c1871065941ab400c763504031d4d4100c7435041aa25265a45662a6151ed9f11e4dac19819b05a85acedfca6a0403729d41ca8f74b04d8400639818e03604ae061b8196a871ca0b040077065e4197a060c01a2a62c06281ff1fe818f847b06e413a818c7064f17f019ec061a8186806191e7d5f958022a077606733e060 0x12f057042b46206542d0bf1e70bd013fc19230699d4e01b1f063dc19214715b500c8643043981c7b1bdd2c16f90c02e9c4c127247f1ba2b5001c2112c06bd418ff0698d4d1006f527530063cc18f5063f51b41a3d063b41a7b069b5299c841841aed1d1fd1f85dcbf74b05ea8dec19ee0dc85280614a9c6c10019bf3680e385ba43a04dd01c00068dc18e700dcb8506e1b1d2c12ac1b1079ecaf74b07fb29c24100eca67041bf6fa9968134a62d7290e81001bf30fe06b9c18f1068d402a191410638818e646e4f8521063910f81a2e062f91803b219601700372e0415fa2ba00fec85054e41af106fe86f74b076fa196810db532806d7210e81394ae1c68152b841a048d88254ae9c68106ad0bf4184006f9c3c819f5063941a295418bb4630638d0c53b53d818b94330688c18b3069841a3306adc3fb2a2013f7ca6e74b0494335e740abcee14bfa9bdd2c13eb335cb6e74b07fa9c4241467864a71b072fa9968152b641a04372d4a01001bbd0e8062ec19ff4e34ec062c418b907fc86e74b048b03fb216014606bb4aa3625e3001bba0e5062e019fc426067d818a6068d108908d3813a418b40689802e19401cb652190594adc6c1501af0082f443b33aa010893850914a00372e1013fc001bb40bf062c819f600a86430418adedb7109069b6dd2814b74e00b700cb71307f2dc4241))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x43f4385806bb9bb01862061a92e8193206d901a2a0c19246f047506ea57e973a25f42844421d2f16b9fe92acb063b14841a20067d81ae63610159c1aad1791220e00fc5c1aed4b906d8c18690edb7680419226ee47306e9d7e153a0068a1ba818605f2badc65a04e06a9c193706b941ab75a106afc18e94fe067f419f30679c19fb06b8dabc1afd6f93ee37c7f33f2ca6f73b044e84e4ed21b71ce8126b065b5df405625f80fd3fa25fc02005cc2063953e819f9067dc1abf2b6003edb90183a5ec00dc6540418630dc5428055329ce81063f723e9da815beedfc85a04812c00183e2b227400ca73305380016a060c97907b8db01ab6067c13c418bc0ba5428069531cec1edfca5a044995371ce8154dc63a041867721014c87c438c1aac63a56e5e862a001c371624a306a8d4f41935064cc192d064ac1929566069e6a1b5d2c12c2915a41b6240e4a40f8292ec353736ada6e74b058bc0070d04fd4e958d2801aa04b9064c81a760a2069c0192047c06ff01926070bc1aae6387bc2683bb5e14e9c6c1ca6f74b04254c42010fe121064d43b614a01431c70b0617710e8100192b069bc19294790648418ffa86f74b04447a0eefca710904183d00ca71305680197a33e0f7001b29569d86e74b04cf18900068d41a29064941a6953a063ed28c192347147306e06106bec347507257721c4241 (cond (Nat.blt j 22) 0x1411985a458c49c1f81b3407653506a881c2c00dc854049566064c41c01b7b5e206cc4a06c9564e4066061958f418e5066ec590fcd532a0e8154ca63a05ebc1a21064ec1b2952b863c71b048426310a045b60c69c2c1b54c73b0548818373f80f02ec52b831a04be0bb0006bad6958ec743d16013a0fe07506ca61931cec106bf0d4bb741b2a4f606bd81a3c068c81a26068a81a3a068d01b2206d814ad490ee0be41a78069d8afb6faa16813bf066c4a0db521805fa2d728ca8154ba32a05862e060c15b55b8006b946c484b6604e84d03e01bc1b254f106b84197106bfc1af15bb06be41abb0648d6f94e01a37068b41a21068d41a2f06bf41b377334283b600c863304442b3b700ca637048ec1a293b585ba32a04ee0fe8a854bc1a643fb0019a9dcaf73b05f821728ca81001abe06ebc6a9113312d0f106806bf9bf018724ea06ae8196a06be01aea065890b18906ec69492819360b37204a53085b406bc818fc3e0531068801a300689819fa06bd836d8ca01edbf73b0721bdcec106cb72dbdcec185db32a07b6ff22c13e232b3ee2b7001ba806add5c4193b0ea4e312c12606106bdca06acc19636f5061ad7f4037194811b300db656042a908c5f0192d6f747c0d894e427225ca85439048941a60001ba44214e100cb8660428dffbfb6e1e41b5c873a044bc372d5201001aae56817a123 0x106690197a73e141bb806e981b64381a7056f57132154c863a05e5fe569863a71b041981806b018418958c187843913100cb83304188006cb01aee1f813f40032a18c153753900dca84041b53ec442a065d1cd9ce149819f4067c85fc5e42d01b6a35de18f17d41f41b36065a15f41a7c069c81a66575060a8183a06d8855b556400cba3304ecc190ec43d418ad720ca8107a3a1061c95996c0006c9c7cc5f05d84e82c41b6528c8c1b677755332d4d58e57c81a93e01e81b23066cc2945065955e81a79069bc1a7157206cfc2e98ca015b15603ff3b053b5ae3ae0cb8648043c4df83e81ded729ce81001b235bd185e05c84d82b41b637611d7b8032995810654f3062d81b3607f0ca5428055881f5ac4ee8dec196bdcfea5a069539cec1001afe1ea13152a094b05cc5b42a01b3e73c062f019a2065e81a6e67866257107a4fb064f01ec006bf56dc7a45c85b04c029c1b3d062d4180cf01969733070062ed4a419a166d64b46f4d5c0193b06e941e8010c80810c1e8197e065e019761f41ea53c36027d06588dac1a1cf0c8deb05e8ce5532dce8117a36c63d36e42636f007981afa5b416f16912d0a406ce81b59a01bb8756ed6d99a96200372140100da85604e56b064d836950a0107c46907976553806a8d5b442eb43e36d3e5dbeca5a041b2e174065f152e98e81006fc7801af45ae664)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x14d534b590069ec1a79066d419b3066c418a506adc187d060ed6e4eadc84f85bccec01aa7668069ac032e84c1ba3ca1b05ec5edd4c018654fd06ac61cf286c106cd8010c400106cc59fc1c2167553c469b64ca1b04bd42e14dad8f286c10a500806ed801d0844100a064a8024192d008065e801c1a6900706e800181be100506fc80141b2b5fa00706e980181ba70067e000506dec0101b6c0076321040081b7253a001bb922d141cf8067946d91414a81beb5b406fbc197f0658c1be9061f41b731819bd6bb0dc6428043220067f81dd9321ce8106dfc19337af56d00206ed8e52706fb019600c19ba6b8066f81ce852806df9ce019fa001bef52e001afe06cf0c06f9887b8064c819e0281aec7ac06df019f0070ec1bbc061d87f14a5ca86c46adcc9cd01ae256c5214bc52717700feca70403b2848152406fd00329c4417356b7fec871904342c2bbdbec86a05cd47d0006490699ca07c0006eb41af706cd46a86903070d05066e41ae57a506ed4186f1f552272b72d56506efd3e93f81be36a74ff7317b772f064a419276b54e7064b424290648c695c9c7bc006ae93d4adc7c5cc801ff0c1cea007210305694197006ee8186e06d914f8cb81b2e1f2001b311fc1a61a016453d06cf41b2d066f42ec1b7106dbc18ef0a4074522557f0753f663dcfca8a0474ccb01b622839819f8670430 0x42063ddac018af0679c1b1b841b6b001f01ab6873ca0b05afc1b6900aa41d01e81c01981d8b3f00dc6518055d881018ad062ac1bef07e6ac23f063cc18bffea7309041aae33d38d09547106d89bb97a17a8007707307106306d00a73150418aa57c23300ca714046064ed7e596e9c68126e5c2c1e57ffecba09054e4006b07207a781a01b03064e19a55bca18cdc0329c5813d4d461bb5e11c8501d8d06294006606906a06d701e199c3b29da011ee5331b95bf0818a306f956cc8d50f5784006e076066e94f50f01b3c001981b41d590630680676643e356a064cc65310fec658046d96f04331c6ea74a0723a9da8106f063a8187e3f9181abc34006507094b1ac061e55d81c3b01b27706379400a721104ef48141ab900a210304fd59e418e6061e01bbc56c22c223097a9ea0f571065d80061edba739056cc1b2e6ba5b45b60018cf7419291d6cc64a006c9c03fb2d41feba71905adc1b615b34089c187506edc055671326f3203251ecfea7319041c8187167201460a5e22de806061c81bb45645bf1fb5e05696ac01d26c2570648c1b3106ca55891e8a77f18029c4141101870061b95899bc7e418b656706989488029cc041dcba3090406994540e152306adc1b3d25a9c1c2956428b53f0af00b4c99c4601ac18b866b53e061a87d548819a20ecb658041b3becbfa8b0403c1b3b264) (cond (Nat.blt j 26) 0x10ee581c801947b5006497980143dd6cc0101bb8003074c000c3a819e000263b0070e70ea38c0e12fa202d8f0e6070e81bbe063f01932a190e4106d9c021cc4c106959d88250c420172f2264ff0fd942804e88bdd1f402e0c4c166655606df400cbcdbdc00c1c390030bc064f00082f01939003802101afe49ce96d93e18c1a070c000c2ec19a10050be066880142a5fec0102e818380030b9060f4009fe80086002b42b82e02d02d82c40371d901775081af5063dc1aef06017c06b8c1a000ac0b30b10b02e506ef02d82c819a2774064b81930070b1ba46dc03721901065e57d4198197b07776b0639d8941c25002c02802c42d0b8c2b82bc1bba7b05b1617d0e4ec18192c064b81c2a6e7063981a22eca7319056889c4dbc7c988c1bb51e746a873b31b04a633fecb319072e9cc64106da0006ed42a42bc2942ad7bc1aed063f7b29cc24157c26c36a5fe06ec07891961cec42c1873b30b0430708818e0a73cb1b055d41afb43e06dc50cc40029c1d829a1932cec162a06af72e9cc24106d8800a30a70a40a1071ec7181ae5fca7309069cf042c1a73c30b049889e01af206ad97d01ba2277873dc1b046062dc1bf9001f41f0ac42881f81fc1c76feca7390418f9063ec1bf76b4062cc19effca7319069cf0c6c123d2730679d7be19370ec1271001cc1dcab01f55e9de4fcc44b5066ac1aa1 0x10020c3e8187000350ba400c4a1f0e9002061118c0009a562001bcd5501273c19e92bd32106284183f06cec1963002128067b8074a1273d91210f33965c1b4b4cabc5061cc61018f70c18692e332753f0679caec183d00ed65204020c49b1255cd0ff61512106b40ab41871fec31090403fa99010fe6528041836842c31b041c73063c42f90bd4e7fb69ce41067810eea371d2810030fc067b80083ec19ef00341c9c0101ced0045c192c0030f4065fc00819280080f70699401c3d03bc69c0183d419bd0066c3d3fb21ce41004)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1113 : CC8.value h 1113 = h 4 5 9 := CC8.value_turn h 4 5 9
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1113]
      cases h 4 5 9 <;> decide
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
