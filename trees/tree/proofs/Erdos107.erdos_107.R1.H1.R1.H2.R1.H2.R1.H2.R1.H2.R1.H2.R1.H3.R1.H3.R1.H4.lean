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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,false),(292,false)],[(1435,false)],[(1113,false)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ef09843280400e70dba8180400a509865180400ee12509874180400a1098641804012109873180400ff098721804007b09862180400bd09852180400bd098421804007509865080400be0f5098740804007109864080400f109873080400b109852080400b109842080400eb09871080400ab09851080400ab098410804007d00fedc504007b00fedc104007900edcb704007700edcb504007500edcb304007300edca504007100edca304006f00edc950400e600dba900400e400cba9004006f00dba8404006d00dba8004006b00cba8404006900cba8204006100edc7504006500ba862040100321d90100000003c10a2009876404007000db95304006e00db95104006c00cb95104014032a54c100300ca9510400660a700ba9520404802ea148101400d9850040480326140101400c97500407002e595010000002bc100edc4304009901307700ba94204000000bf0402ea11810053802e611010034c0094006740261d1010034c009400000023c1600261d08101100c95410403c400b954504034000037c100b95430402802a5504100800985470401802615001004009754704000000ef04025d50010040098734040000001f040261c90100e00a32150403001cc854100a007321304020010c8541006004321304010010c84410000001fc10032103040000005f04000013c1 0x1007dfb71c4241004e7f1d04241004dfb1d04241003969d904241007bfb70c4241002e6a1cc4241003e69d884241006f2a5484241002b5d9484241003e79d084241003df5d084241003d71d084241003ce9d084241002c5d9084241008cbf8c84241008c3b4c84241008bbf0c84241008b3b0c84241008abecc84241008a3acc842410089b2cc8424100893e8c842410088ba8c842410088328c84241007fae8c84241007f2a0c84241007ebdcc84241007e39cc84241007db5cc84241007d31cc84241007cadcc84241007c29cc84241007b81cdd8c84241007b83faea601005e43faea201005dc3f6ea201005d43b6ea201005cc3b2ea201005c4372ea201005bc3eea1a01005b43aea1a01005ac36ea1a01005a432ea1a010059c36ea16010059432ea16010058c2ea196010048868c261d9601005a83b61d201005a03721d201005984ec2ea1d201005905ec3a61d201005885e43661d201005805dc3261d201003d05d4261d9201004c43aea0e01004bc32ea0e01004b42ea18e01003b05b4261d8e01004a42ea14e010039c26194e0100312e007543704012e16509874380400e109864380400ff0dba8280400fd0cba8280400fb0ba86280400ba13b09876280400b709865280400c3f801d509c1003f84d4261d0a01002c426190a01004c4261cca01002b42618ca01003bc2614ca01) (cond (Nat.blt j 3) 0x4cafb71cc641007d7aa1cc641008aff1d0c641007e69d90c641007a7dd9486410079f9d948641007971d9486410078edd948641007869d94864100be7b7108641008afb5d08641008a7f1d086410089fb1d0864100897edd086410088fadd08641008872dd08641007ffe9d08641007f7a9d08641007ef69d08641007e729d08641007dee9d08641006d7dd908641006cf9d908641006c71d908641006be9d90864100cc3fb0c864100cb8adfb70c864100cb3facc864100cabfa8c864100ca3ae8c864100c9b2e8c864100c93aa0c864100c8b2a0c864100c83f9cc864100bfbf1cc864100bf3b1cc864100bebadcc864100be32dcc864100bdba9cc864100bd2e9cc864100bc859ea1cc864100bc04fdd94c864100bbbad0c864100bb32d0c864100baae90c864100ba09d2a50c864100b9aa10c864100b905c7dd0c864100b885bf9d0c864100b805b75d0c864100af85af1d0c864100af05a6dd0c864100ae859e9d0c864100ae04d5d90c8641008fffb728241008f7b72e8241008effb71c241008e7b72dc241008dfb729c241006a48d7b71d02410069ffadd024100697b6dd02410068fb69d024100687b29d0241005ffae9d0241005f72e9d0241009a88ff6e55024100897fb70c2410088fb72cc24100887b7108241003cf9d908241007f7fb704241007efb72c4241007e7b7284241 0x1532641b0404b2321ca0b0404b0321c70b04037b741c30b0403a9a74c10b040367742c10b040365742ba0b040373741ba0b0404a4321ba0b0404a2321b70b04033d742b10b04047e321a70b040369741a30b0402e9765a10b040478321a10b0404792e5654730b0402f1642730b0402e1651730b0402ed641730b040325621730b040327521730b040327421730b0402b7652710b0402eb632710b0402f1432710b0402f9621710b0402fd421710b04043e321710b0402ab657320a0402a9657310a0402f5427310a0403bffedca790403bdedcba790403bbfedc8790403b9edcb8790402a33b7edca8790403b5edc96490403f6fed95490403f43e9edb95490403f23e7ecb95490403f03e5dcb9549040425271fe7654904042326fec7654904042126dfa765490403ff26bea765490403fd269ca765490403fb267ba7654904037ffedca3904037dedcba3904026d37bedc9839040379fedc739040377edcb739040375edca739040373edc873904023dfea8739040235ca7653904036dfedc43904036bedcb439040369edca4390403aa37fdb954390403a837dcb954390403a6336da954390403bb227b7654390403b9225a76543904033dedca72904033bfedca19040339edcba19040337fedc719040335edcb719040333edca719040275cba74190403a91f5a76541904032dfedc319040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1854b73b0405775a995ba83a0405a795ba73a0405a595ba63a0405a395ba43a0405a195b843a0405aa53a954a73b0405ad649873a0405ab5a6549873a040561dc4e32b040473a74e32b040471a74d32b040421765c32b04046db74c32b04046ba74c32b0403fb765b32b040467a74b32b04056995ba62a04056795ba42a04056595b842a04056395b642a04056195ba32a04043b74ba32a04053d95b832a04053b95b732a04053995b432a0405624f2954a72b0403e3765a32b0404ee95a732a0404ec95a432a04053a549832a04056f3bb654732b04056a732e71b040435a74dc1b040423742dc1b040564732dc1b0403ff742cb1b040560732cb1b04042bb74ca1b0403f9742ca1b04053a732ca1b040538732c71b040536632c71b040534432c71b0403ef742c31b0404ee943ba1b0404ec942ba1b0403e9742ba1b04052a732ba1b040528632b71b040526532b71b040524432b71b0403efa74b31b0403bd742b31b0404bf95ba41a0404bd95b841a0404bb95ba21a0404e4474954a71b04036b873a71b040369872a71b04046e952a71b0404f0832a71b0404ee632a71b0404ec532a71b0404ea432a71b0404e8632a41b040335765a31b0403a1742a31b040331765a21b0404b14e0329871a0404be632871b0404bc532871b0404bd329654731b040327652731b040333642731b0404b4 0x406e595dc84a0406e395db84a0406f865db84a0400afa8dc74a0406bd95dc74a0406bb95db74a0406adb5da74a0406b795da74a0406a396d874a0406a16b395d874a0406b195dc64a0406af95db64a0406ad95da64a0406ab95d864a0406e0865cb4b0406be52a765cb4b0406a567ab95ca4b04066bb85ca4b0406b8b65ca4b0406b6865ca4b0406b4520765ca4b04067b670b95c84b04067966eb95c74b040677627a95c74b04063da85c74b0406aab65c74b0406a8a65c74b0406a6865c74b04066d95cba4a04063385cba4a0406a065cba4a04066795cb84a04066595cb74a04066395ca74a04062985ca74a04062d96c874a04062b63d95c874a04063b95cb64a04063995ca64a04066e865ba4b04066c4b8765ba4b04066a865b74b0405f463162695ba84a04062f62495ba74a0405fb62d62295b874a04062b62095ba64a0406295fe95b864a04063e865a74b040096fc05f262963b659874a0405bfedcfa3b0405bdedcf73b0404bfa74ec3b0405b9dc7eb3b0405b7dcbea3b0405b5dc7ea3b0404b7c74ea3b0404b5b74ea3b0405afdcbe73b0405addcae73b0405abdc5e73b0405a9dc4e73b0404abc74e73b0405e8954db3b0404a7a74cb3b040467765ca3b0404a3b74ca3b0404a174ca83a040461765ba3b04047da74ba3b0405ba5af954ba3b0405b85ad954b73b04057e) (cond (Nat.blt j 7) 0x40060b5ed373aea68101a93727fa2c101a83b67f22c101ebbb73ea2c1019f3b67ea2c1019f3727ea2c1019e367fb2281019db67fae281019cba7f6e281019d327f6e281019c367f2e281019bb67faa281019aba7f2a28101e83b7eea28101dfb73eea281019a1ddb727ae2c101999dd3727aa2c10198b67b2e2810198367b6a281018fb67b2a28101dc9db373aea28101dc18eb67aea28101db98eb27aea28101dbae772a28101da98db276ea28101d8bb73e9ec1005dfae3e9ec1005d76e3e9ec1005cf2e3e9ec101ceb72bb1ec101ce372badec101cdb72fa9ec101cd372ba9ec101ccb723a9ec10059f6e3a9ec1005972e3a9ec101cb373b2de8101cab73ae9e81004fee3729e8101c9bb73ddac101c9372f9dac101c8b72b9dac101c837279dac101bfb73adda81004eee769da81004e6e729da8101be3b73dd2c1004a72a3dd2c101cde57f7128101cd657f9d28101bc372f9d2c101bbb72b9d2c1003ff6a39d2c101bab7179d2c101bff6d79d2c101bf72d79d2c101b9b2979d2c101c976579d2c101c8dbe2e579d2c101ba6a179d2c101bfe57b61281003b6a3b1d28101bedbc2e57712c101be5aa6a57712c101cb95e9d97712c101bd5baae57692c101ca95d9d97692c101bc5b9ae575d2c101bbd9fea575d2c101c921975d2c101bae5772d28101ba65772928101b9e576e9281 0x5d989d41e803ae9dc14da0682762627794a552f5255bf7396ff2383e936300b7435049f48fddc18a0d7bca42b70b0657290a81242548420153d652a71b044ec32e99601266eba643906e9b9d2c1526431a057ba10e9c6c17750018ad000002f05ad41a860099c02a108c1008432105d00a432405bba4e73b05ac002664ab47722c4bb00ea735056c08bcce9891598e61df92c9a9212e8ca810098dcc1af01a1f881c03f72a6014730637bb6e90e412390fdb768057e5a7672c8f8029d0d415fa1102272254b20f300b84350402e1cc415a873e01bc49948f02c864a15a7c9da76a05cf12edb87390428806ee0cba768047e11f4900ea875042b402366eb23223f4676afedba709050edba72907b6e9ce41460843a70b04bf402a1ccc16b81f17320fdc9580429aa139cec167805421080610a9c6c17720cb842807b6e10e410730fc9658050fc3d02590c2015f4864a73b05c9c05ae37e225edba7190406f200a7433043290ca012215a2430dbae74b0432e90e01007f12843f0657f727010c83f71d2013d6849ac6b9c9402a10c4147e007e06c06916c55fcd72343d00a8433076ebb1ec147b1f800fdca4043f729e015b343f0fda7680406e36f31ff7690fedb98043f72e6015b71301261a800d74330403710dc100c7423056994916e83f71da010054200049f82594820101edb73b2a681))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x12600dca76807293acec16b7eca73190403facd4162d2fe060cc18237f14ff3ad5f2badda814380dca658043a596908681724ca4e32b0407a87f40e33e85682bd5fa3aa0e6060b1ca9cdb72becec184ca32a0400fb529061b5e0feda980403b6e8417ad76517016e16c0ac00fecb40403fb2d810fec958072ffb26810fed958043f720e0177b0660fdc85804199c00ecba304186522c0a50e80e71a627406085ebd8ddfae17290e8185cba3a058edfac03210c410df91c0645385a22f42ad4eafeb31090508402bd7e800c8533058bd8b4d9e1329ce810543208055d45c3adcc824107000feb7506172dce810543108057ed9ae8c6dc2c12fa2f82f6a32b70b046b83f714a0152ca31a065728ca810f952180407680629cabc7071213c018320720b43c2904e44a42bc2b41f497ba5f00085437042900214c8c10c953280437b15fb5f132bdbafe7b0407632aa00edba7041ac03f72d01201f53ec4893a4182b06b0ad1320a800a8437057a0df803aa114100ea435041cc1a402a1cc4156907642f2a60705a94f507b005421005b983254860136701e89dc938818240640a763a2753403ae9cc113813c2a226c0fdc848043f721a0100a7425058a0b23f7a87bc7ac19e88dd80321ccc153f2b54a7093b54c4d8ced5afc1cc006887cba3a04fe7ae8c424100029cc8413b25b452c84cba3a04072e 0x5c868c2c1cb7e32b0612dc868101eeffa8c824116e0fea768059ec036946e061e83fb2de01360ecba41904dbd35e406272462843a6ae5304ac0633aa062f05a83fb2120184cb32a054c80061ac186f37437d4ef6dc5ef0feca780418743630f45ea07100763210418754670a32fb28c424150f80ee950715974c186a0cb8658043721960143c1c43a6c86ea3b04b3a32be1b03360a638e9f67adda810018213755b113665eaca1b813f3198d9ecb061ac25904201864ba1b04006198da5ff81864372411cba310904edd6b44c8186906606d76173f061de192e8ec109643280470dcb768072dfa8ec14773fa9e811af96dc74a043f659601016cdbb4ca13ec0060e8da0cfc028c40c1060fee1f28ec10fecb8807b2e842410075321042594ca01865ba1b0619728ec12dadcbfeab0721fa8ec1fea310904033c33344d060f801504001eca4109072e9042412b83260fecb9807b2e1ce410dcb86805681ae8bd53a00060e4cd4ca8029d04c12fb2eb0f4eba431907ae9042415e45b40700054102042a8259442010018233260609c02e1cd4128182c00b84310402e1ccc13f851e99de869468c685761969b7b626b7818a27a20a60feca98055d5684ba8aa03fb1da01143ae9da01c8eba7a046fc3fb21a0126e2a25f53357f70f173d3eb01ec9fe8be5ad001d0c8410608c489ff43b0fc5594a) (cond (Nat.blt j 11) 0x1eb7fa3b050001a38066982b3b21cc24117a060dd7ad3952e4192d0fe078181e41827001934420065a1edbfae9ce4139d3dc0641e4007430104187c061d09ecfed9a0372596017c61e75e7060b419290c29818721b8cac106206088026422e9ff8ec1b86e32b05ffc057a6ea063ba5b2dd28186cb74a047941ffae190e41dcfeb8a0400639c187f3ea063dcfcc39418eb0e81ba4bf0ef3ba6dea403ae9d41eba731904ec801d0c441286e95c9b8818e63af63a0619950b966c37b12e6be4f600ec87506ebfb1e8100eca7505efc89818650feca8806e9f70ec10a2ca8643904183a07cdbfec7a065b6dd2810018733e73ba3be062fc6b82e4f77d3a863300ba73505bdae9fb0ec1ba7eb3b07ae9cc2413aa6310eb5b15af5ad7f37ef063cd1063bea130cac117023d0dca868047921968cac117e0db8658041a2e1b0cac186cb32a041e7b2e9ce41060c8dcf72ff8ec1ba4e32b05f8003b04a5062c4eb890750a2cb87309041cccdc21a215fc00062ac029d08c1eca421905ac5a00ed16802594860147727a76743d00feca405ef903b80018a53a4062d4ea018a90a60b93a607e0ad062bc6b828c1f505fb12847d07b00ecba7051ecb731907b2dcc24106236b0dcb858041e1d855bcde81c818bf061f56a56ad4b51062ec2a8985ba32a05cecba30904032e8cc14fe566dcafe3b045cc18eb7af 0x1129b86e73b042b7fae9c241ebaf73b058e032e8ca0100196046f00e74350418e5065d59fd3501ad8d610a9c2c126e1b1cec11d1d32db9d2c1864a72b042d9082010018f3cbea86a059e0c34372d960162d65ba32a040064d419b53418b500c743504fec4e418b8229465062e8196a062c018b6c86e73b061b2dce8100ecb8504b00cb85204306389fd11f988a172cca8103b2e9c241cbae73b058882f407e77bd064b721b9d2c1001937064cd0f01939063c51945b458448c3ac193d5310658c490193f22c13a1370730688019fe067d819f21720fec758043fb216010feca58043fb2d601066a44ac7fc1890d82b1fd4822b73773972f00fa875048849dc19037254a01680259488152276476e064d040ef0f0c96ea4b07fa9086410f127f0f20f3010c8498741da540fd063946d40064b90b50e90c50bc2948dc183c065a8015084810a71ab1c2060fd2ed10a02a642674550e4fd061bc042b43842fa84fe3b049b9b11d9c186d865ba3b04bc9eb86a0404f84ec1f41310ab0ac0018bf43342a00a873504186e427127064d01d110bb00dcb84049e8800e832204183600fe83506e93f8ec123d3fd488eb7fe3b05ab87ea3b04186200fea35053bc3b47ac0063f8ff50a8182c064e81d52b2a138cac1070276dcfea8a04fdccc9eb76a0727a9da8157c4ea7fcfea2109041839064c6e1ba8ac1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12bf3630fa0717f42f32301fe00ba71305e8472a6124eba710907fae9c6414ac4aa060c5b942c42d65b2dce81067b01cc3fc5ed4a58c681ec86319040068ccda0d987f07f92c10a9df404e1067b0bac6809de5b29d2810672771bb77b3644281fc013b019a8066c01ab7066b92fc1a300a8060c0029d4d416fd0698478419e9648c5aca5e73b040329d4010a6060941bcf90039d8d415418c182e5660641a76ec00cba7507b2e9c64107ecbae76b05700cb733058b09b8abd2f48881a20642a70b060c69c2c1066e0626652b831a0432019b11ac865b73b040652831b0499c19622ae012f41a25066ed5f55e72d39cec1db8e73b072e39cec100dcb860469037210a01864b73b072139cec11682ef96dcb4a045b00069fd29d2d019f80707f83c19b200a8435047e402a14c412af06ba018f6063c818ae062d8b27b3ad066a0a6b6ba4c73b06e971cec10680dcb5280402e94881521a70b050869c2c10fa6196e90a8127b642d90c6014c047c4a90669c19ed065063a49c8bd82b44062b4197f06afea10c42417ee5261059ca941926209e0197813a23196cba4a0419b52385cbf04c00069c52991e4196a067a8189fb14900150c88116400543240419a206ac86b09b819b406c063b818e80639018e2063b0021509c10f1065f5426c23c42e47816cba721090523a1969cec112a2f61819fd 0x1001a7e0f6061f92093c4f2673b30019e5067f41b70539442fc181ac41a7773d07324b9418b9062cda9c19ff4e45af2220095326050cfb2dc42412bb0a90dcb538059a07d596e90e810e300b6522042f594a1c6c152b641a0419b6340067d54c42dd0c81a75068bc2b02e90ca0106523b1f90feb928052e92e12bae710ca8156807951598894584d9c58d0dc183206698794cc41a2432c16596dba4a046fc0067c14b13fc2c81a7023406aa019ae066a8c8d3950bd9e83a8de41a2a0a70771302f70750a62f81beb84e73b04bec4e01a21060ad3ebaf76b0548c0068b419ed4fc0af069b48c4b06bb8a3260689c18a90628c187d067bd2d07cb2eb9d2c1cb8e74b0419a5065f54921929c6c13f7067986b9aaae1b9d2c106884400eba4507aebdd2c1061b44c031ac0e10bd00187e37b37722f1ab4e10bc7ae0e063685cb43a0400689019ac4f3069907068f8029d0541061b4ac019fd07a065b4de0dd8dd0ba88a88ac8b08b48b81a144e0069d41a87d42f45110e81a2d3a885ca42a048a42b71b0404ef066e13f019a8069802e01860061895e81e06ec197a07c067b15065c8ee419fa2e53691202f9ca4e73b041d9fe5efce2eb067c4600a87130598190a9c6c1068dc2ed3912c13887e8aa990adc6c1feb7109041963013a53d81a72068e82c8183a060f15d01c86d4197407617e065b019f4) (cond (Nat.blt j 15) 0x100fea7504d9ceb0da0685f1ac062ec186f381b3806cd81b2e06ca837254e0113e13913a13b13c630062e0b069e9991a158b87a0322e081a7236c0e6067e899de80056e366061f428c35743e40b70e4067c4550057a0ae0f40605193bb23100187b0a11d5c80069d83a019f6067b9184cb73a046843808a4f805c0d9c03aa1941069b3a9908641061dc02e99101bafe76a040069d81d018e86e012c5e8bafe74a0419e93ba56e1fa001a7406ad04b01b7e218c97066c0ce81c9217f0618818a827853152f589067986063a818e66be4fd4fb43f0dca438049948e32bf9d28146b0670fca5380578dae43e54ca01001a6f068fd5ac1b54b14c81aaf12706de4362d4819ab335345e8183d088d13d8dc81839060cc5f49885f85fd1d0e90186f0678c680db88881a613691a2066ec7f468c6900069b94f55a81aae126062c17a01a682f42a80b83674418a227206de0029c854162b066a4ccc1acb178060ed4a372ff9ec1066fb2ebf9ec152834cc818abecba439046dc3fb2ebb1ec1eca84390428c18a01a4561068d042e85f65f81b0b84c73b04e907ea5b7292811f4332068e0186406a07e53b0018210a32e607d069dc98d4ebb2990241014c81aa30fb061dc99c19ad3b83b626a26b27b26c26d26e00ecb7305cfadca814fe06acd3f002dcc841dcafe7b048c418b70619d1d81a39239338 (cond (Nat.blt j 16) 0x1066f4006ed97acfa01a725f306ca0182606da847f4226cba7319051b01a6b10bf8c93b69cc641561001bb35e8064dcf941a6f5f00608c1b670ff19dd41ae9141a690699c00000fc1061f8bec6b803fb2d411f346846632027a53e1fcda7eb3b05ca0c98006c8d7bd792e9cc424177006b908a4f801a6a7fe06d883e84a0ecba7109049f418e10074101061928c6c12781003fb6d411ecfedb719051808886017a16f4192c2f11a4fec31090488f69fb0ec143d96da74a043b659601001b2d068d41a39dba7319047e2e9f0c6c17e1066cc013a64cba3a049c4006b88192206491e38381f06006106210193e064e01aa44e586ec74a0510fe8658056e400699c1a7f5ae06fa41cd9f419fb3a53a600e743104039cc8c100e43270403a108810be06bd41be35c773ec71a04031c40c106acc400fed7504197884ed73a05a9c006ad81a3e06a996956c818f65164803fb1d4100ec73204031cc8c1062dc1aada84ec3b04fc49943faa1a013aa06eec1959bc19ed37773ec72a04031d0841061cd2d12d9a8c03b29dc16780b106ba02b0acceb4ea08ba4ec3b0419f74202e52b871eb70a0403adcc814f400b71010418e6fecb109076bb2de81013801dcac88d767b1da813f51b9062981a78001aa55745a10a306b94aa44f41baf0639c18e56598c1a003a1cc8100ea7320418b7066fc03fa1d41 0x46fffb2e9e4107300cba45072ebdd2c100cba430616e98e814e100ecb840419bdecaf74b05ee9706da8dffb6fdd2c1edfcb8a061b6d0e813c006be01ca363f06cf019e65fb06da019ec06cc9a067915fdee819e03f81737e406ea81bb606af91bc1ae253500cba470419b70edb4380466e01330d9532804fb56c0184fb81a330eca65805db329bdd2c12bb7f2a2812c006bc41c7c638066e54b819e506cad3066f6e9b5d2c106d8019be3f016b06e881c29badc74a04036e1041068b3b63dd2c1765ba4c71b043b61960185dc43a061b710e810ed8528041b3651eb0f81ac00254c901018b41ae653906eb00372548116006ddd6801a231c66af95cb43a050b94a41b3806ae01aae00a821104eba2c71b04eea576e8a81001ae062763400a8641044e9eac02594d810fb009632604ed4258842011c1ab00dca85805096a1b1d2c10fa06be81ab2862c71b043ef6fb21a810db6528040852a71b056e037214a01268dbeca8a0449d89036e14a014f706bda16e90e81069ecea8feee9b1d2c10dba65804006ab97d578d5bcfa41c275f712e062c3b69c42413f353c06ba41aa1069f54f8032a10415fd06bc01ae07f0065a01b3a201a76cba4319061690ca817f2095320804260c820195dba3a0402a0c841064b0006a941abd3e006bc59cc18a55b837a065d41af7333843cb1b05ccac42c1))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1001cab073d9afc1be306dadac8182d501b3f068d4798785ad01b615484b573507700edba5056cc02e90c8106ee4df11a41835064065066068f41ba3068c41a3713d00dca81040372a0c1feca84904032a10c10a06c06ab068e01b7e0a6068c81b3a0b506ce01c6d068c17ac1a2a068b01bf64bb0edb8580568018b90a95a20aa06cec772772f72db8dc74a04036e90c1069ffb6bdd2c17b80eda86806a3710e81001ce86b1068955e8dc01a2b43d060a41bef17a0694355f817f069ec2e994a017b466365dc43a07b7f29a810ed652804006ec01a245bf7fa068801a261ae6a112c63b0c1bf64af06c88032e9cc1062b44f4badc6a8060001bae06cd81c76073841a2463906e990d86c418224524dfe019fe068806b19fc4a81be85a30db53280464a747ffec7109051fdbf829018ac1712fc42cb82c71b041fc02e148010a11f80a0b5ca43a056001b30072ed9dc1b7806ea01c64067e819f45a74f10dc9438041c7657a06dfc6959e0dfc19e77f1067d419f7072cd0bc48c6a9fec91c2c803b72c415730b21a04f94f73b10dc84380403725401ec8f74b0429decc5fc1a03b214a01167076422019c01b29071a41cb467d06e8419f7067f41b6306fd45fc1af967a2bfb86c74b05fa836e90e0106ddcce909c689fcc0250c84100984260426084201066067b019ee66d0f806bb8bb00372e981 0x113906dfc4e01ba732d55b80a8c3c4eed0e13e56801bff068a48c4881c8804b922c57f95da42a050d80070a9be41bb272622d07190c1be7e84f04f1071892070912c09d08a1bec6981c6c064a89801f02c40372e84100cba63041970064996ac7a81aae6fd4eb77e07d262070b1188031cc541b73c71b041bf8fe73109049836eb9cec1141bf006e909893c1290ec9f81ed1ee36d39cec11bd074a55b8ee44f10b81ae726b95db42a06d0b286c1001ce76fc070801ba86ef6fb223070e801c840811b37bd4e54e61c1bf91fd6f017b071ac03fb2941fea8439053c50fc18753b84a36f623a38f906dc36e10a017ac96b842a048f51ec3a18ae0c681238383b19e4006e841bf9074b1bd5ba07ddba85d47f0186d060d52841a71069bc1a6d069ac1a69628380254c8410095323041a3b061bc025949810e106ec81bb00e36ef6e36a15f506eb01b700eca86804cc4186b063d419ffb29c2410a1063c8258c82013ba6704f2325410a0436e14e01dbea86a04d2836d94e0162b841a059ec372d8a01001b7406fb01cff6e86bb069a01bae060d81a3e069891d07a9af45a07bc18603a7741c7d06da81b68063b1e07333c06d457852ad2f8181cf86d06c43b03b2d960146b242e52fc18edb290e8123852b631a046c86cc1b693271e0863a71b076e39d2c106ef54ae10681326410a061069c2c1) (cond (Nat.blt j 20) 0x16be5e047c001d2c17b06ed81c6606ec81baa2ffecaf73b041af35be064851ea932cca816a5001c6d73c769074a41bb30718c1d41c6726b73e1e9072e41c01c56d8db4672a72c0bf27d00dc954044c0ca8b06ef81bbc3fa06d805dc5e11dcc5bf36aebafe7b04ba4329cca0100ca7340418ff069f41ba34ca001c6806fc1cddd901c2807007188999ce47901cb406b06c5b136806eb81c3e075e93b95841caa066c019665f122a06bb94adef94a818fe071b01c3c0c54328048550c28106206e80ec01c702e8776ea4f73b061728ca8163796ca32a04037214010fed8580761b9cec128accfb88590c281db6e74b041c660d962180436d8860186ca32a0765ba92c1b6ca32a051902d8206ecc1bab7324b43be5aa0019383ab2e22e3001c377333a12357281b3102f8ea9facb883654860106c6abb64ca3b05485a98198006eb81ba42b45201602b36a95a743f001c3372206eec1cef236071b551e77f14f96c1c2d2317241af071fd65d5f14b0a06e941ba313e13f0dbc03dd0f9698cc7fae90e4118072006ee41ced070c48bc1bab72a06ff5c886b41ba113d06e8c4f01bf7234071ad3061c41d340b61e57ef4f7641c2b071f54555e81c7b4b727b52a071cc19795b61f306adde9e0a9cc68123646a309af6939cec10c8bc44af2ed26d6f607084029908c101ca41ce9070b48adbf86a41b7d 0x41ac187c43907a0b34381be7252a2001d3b7204254f236b63201ee419e6070b01cbcfedb87907fb6e9e41edbf73b0508436e98a013661c5c46821b6dce8186dcb3a07fb6dc24106fb402e9c0c1498869c2c1073940fcba709072ebdcec1065c036e8ca01001cb807181eade9cad9ea48d019e4074a01b1113f2ee57b4a9572579cba730907f2e9ce41ba7cb3b041c31070b4197f065ec1be37ae073841cbd072ccfcd4fc1977073c4b2bfb6dce41141bbaba7c32b04fc91162cb72109045c21b6dca8102e9ff0ec1edbfc3b057c61b6cca8116b012c52dc3001cab2a977c2275fe5f63e33ea06abc0072a8aa1dec899bcdb8c786e930cac106ab40072a01d6477b071e0a98d00dca9605de088c1d21070941c2106fe41bf721e806c86cc1ca5071cd2b01b7d072c4706f8c1c7b551e17067b57d92c9bc05adb886d3b69cc24176106ec92881970065a002dd094106e9c1cb10738769f8cac142385a721a041b3d721b30b040074f5dc01ca106f9c1c7727f06fedde81cfb00dca84050961b2e8e8106ed43728ca01071a81b74072a01bf00a6071e0ba018e2073d832e0ca0146d067bc6a01bfb0dca748055d5db47e01b9ea9aa43fb5da0100ed73304706ae81bbc2cca4369086010cba428041afc06de1086dc2c1071a61b2d0a81562071f98a43b70b040071a2169cca8100d873307fb29ce41)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x57a019631419a3073dc69b2e190e41064992c88e407f20748c1cab321441c7b7fc073bd8326074f44941963078986a01cff1e9068bc1d735287f427f1aa12b2b7063857a57a81d3b0043202059b54b5dac6101cf65e5065808e401cc4081065f48dd686e8b0c6c11e8001cff2fd7f0fe73209048f407ec073f41ca5320074dd20ff2b1062ed78cbedfb8ccc1aed2791a4668528762edb7109044901cf65f529cd4da32e908641067ec372e0a0146a071c9fcc1ce6068981d6a4ff064e81dfd17f5a00ecdb7e73b043b83f690a010618a0adcc681577531fc73109041ab457757bdafc76a047bdda32e990e4101f881dba7ef073cc1c7b2f17e426f17a067cc82f6074b43d4a9c18b15b90fb073b54d4196b4ae5795b45ed5b623f1680739c1a2506c9c18ef143c1fa0bdc1ce510ab402e10cc14b963d0f03b947f4fd072f95ddc9d5cad0b1c6c10f001efc1cf0071e052f3074a83c8a9018ae5b62ee7e126c5ea23c0688b6eb9dac17e42f3073843dc1ce95e800a6437056bd6c41ce2163063a865ad338574061914a0ca41b225b5061f83cd5b8790cb329b9cec1072e42edf990a40073b1eec19f8074f03d01ce63365e52ea7bd268077f81c320738802a18c4107f064067acc845c94073bc1cbfcb73109041c2a070981c24a84c73b06e9b1cec13344247e1072d01bbe073c830969c394197e 0x1073bc1f0da81da11692fb064958b41d3b0648419a506f067961b6dd281074e00060e01834075941ced06184d8c1836502881cbd060f89e05b41d3f07a368075fc59cbe4192362b62c0a116afeb8439043ae19601141d37626066842bae9f9cec1da7e73b0419bf6b4074cc9ea1b69d2812781fe4ee1ef740060c81ce7060b81d3f060eccf41830381f01cb7074362075e4584bcc18fd62562607b16437506cbc032e1c412ba1e5166074e01b7e101d3062a4ec0c1b7400fc87504866a47227600182b060e18d4ea0bd8cb1a9c9d40060b81ce3060a81d3b339060b0dc41b7707033e075d44f4bbc18f9621622281dc58058c1d3506ceccfc1b37060c3b6bddac1cbaf76b04306dbc1c8bce13698e811e7180edbfc7b06ebf1da8184db73a059dc3b610a01001cba060841d323300608c1a3213a067335075b04d0b9818f05f85f9075a91068f81da2074b0df0197662b2ae537060076981caa376137060ac3720ca0146f5623cbac032e1941301d64074901ebfb1cc24106d95100ec73604480c8003b10d41157e41cff06cb4cc72d908641dbec76a04182077cbaec76a054d59f407f8072c41d2906094c9c1ca1060881cf532c0758c4acaf418e75ef1310748d6bdfe92dd6b96a4453467cd96ec4b07aebf1ec14ba63e01cfc3f0c001d25072b5a328074fc49cae418e35eb068c41d7512d323) (cond (Nat.blt j 24) 0x4bd8a073a8a986881d740af37d076d05f0cb81938660661077c998976e106a981dea073b0a955fc1db2079673241835076b81d6e23e0f507c5a516e6ed627001e35074841868075e4ddc186a2f5241ce92a51a1075cc2b8df01db317b32d064dd8fd9801df166159b801aa5077a41ceb2a457e073cc1872075941db10785ff67200dcb73047075f01d6c00a7315041e45ac18a51696246ea6e85a23bc7bc5ac06d941b63068adbf3b2bedec12ee7ada42cb1b045ad7d41b355f65fadaeb76a048a5f9e9932cec1001d72078b81cfa069f81de2081ce427d5773700618cbb81ce227e073b0186b0a7375076b05d0c981930638635066c11c01c819f06e56e3075915f53dd1e5eec19a627f5a4001d71061801cf906190186d1790a6374076ac5ccc94192f637638076a41c01d6b66a36f06188e9c1b610602a40ad0ae176073a4e061a8f083073075958d158819af0bc46f0be067bdb901d632aa312988bd3fc8801b807a97b53bc6c1ab406ce1ecc0073dc183e061881d6f36d06181e0ac0739c18680ab07794b00eda84048b028cdc41da8170322064b18d18d5c6bb3a406cf85d81d68667078843b654a0122e1c1ba9681c9806e8cee4386dba4a041d3e001cf3075acda4183c682a01ce70a036e076945b4bfc192963117307594dbc1b6706183b6fddac10a384db63a061698ca81065d00 (cond (Nat.blt j 25) 0x418ae074ac71e5076ddad8f801df7151a81c65181c7d101dfb072941a632cc071d6a1370ec14eeba4dc3b048959f818b4076bc1da7073ec19ab41a858eda88f065ac1969076b4b31a9dbd15a4e340076e81dea062a41d62062d9d61ae4ef41df400c740504031c4041071e01c603b6062a41d2600dba73046fc1db100a841306a13706c1ba4dc1b04d67b06df019b6dbafc7b07b6bf1ec106d887f139018ab675075f81da6066887181cae632076901962065819fae135cec1a42dc1b054f9ba65bb692810fe9658040401cfb06eb4ec43062880061ecf073e86d01da663206da98b58c6eb71da810eda65804187fa64dc3b040076a01d78075a0187743500c742504a15a981ded073e41cf53a5061e19b41db30739e129cca814b8070f81bac721c30b043ce129c8681001d630768c1872181de91ab075f58a4e8418742ff00dcb92041af87b17a7060a5ff56f1a8c1e3d6a400c7413059d41c6ffec410905bdea130c6c1076f40074981d7e061b41e3a1a6075e0fa019e262467737c061bcbe8e841db806aa81dee0b31a0332064f19919941db607d381df6073e01cf0073b848999818772a92aa6c1d6a5a36e51803b6dcc10a25b506abdcd8306b8c1c216340639402e9ccc10bf075c16d85c0edc1f85b85c57f10e8ee81861075b8e840078dc1d23061a81d7b379061b0300dba71041c26 0x10018f30789018f70a7079a908818f5075c870e70a272306c981d7627606c888b01dfe13c560063f56a51b81a680f4201df8321843c70b058d01b736fc421c70b041d22074f01df42a1931cec12b81e32bf078a61b710a810018f2063b81dff07b98ff418f00a2079941d7127107d6fe06bf489c1df93c1b631372ed4690698c1d6dbadcb7a043841b200ee00c8731041df1071fc0329c0c162d06db1bd5b881e280dc4218041a7f074d51d4032909c1ca4f73b0418f9a21c70b04abe1770ca8184dc32a06eb70ca810ed851805fd41a2e851a70b043a544201001df1075e418ed0768418e01f9077adba803290d4150e07306e30ca5bbcfb818e1074f9a00da871041e35075841830060c968419428c18e42886b50964218041d220668aeb71ce81074b41de164a732a07fb61ce41135feda739053f01ab0234072881bf0077c818e31382a806786dc72a041940077a018e4062dc1ac1d362a206610182b07c065d87c0c855e95d9b9cf9818b96af7290b0c6c1065dc1db906ddc8b93e486b30799400779818e2075d81a41d3428a8019003b6e501060a03b654601067e8031d91416418b81eb2fc5755710776e2076f4f8418b40788419fba41c30b048a41c7a00edb84043b6e1a014f20ed8418041e3d06685aae1371ce81073f81db06a43e2001dbd077b41d7d0759418ac062e4181b6bc3bb)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x137c06fc000c1e3f00a7411040078f41de5064b10ed180192e079dc9941e376e30e0076ac20c4f59dcde019b3012d41a24066d81c7e00192e078ec1937077ac192a0be0b9077374439064b01ea1076b4ab5ce81b39076a5e0fe06cf498c1fc1e533418723f65770ef5e9064d1780b7210799c1b81da184a632a047121928cac1864ca3b041d6c001e37064982e81da50ad064b01d7d078b42d5cd81e7d076a50d41928078e4192eb8dc76a041d8bd21b71ce81075d41a85fd59c1afb06be41ced070ec1e3d079cc68c1b42c82c400648c1e340649c1d7a078a82dc1e7a432064941da25c3dc2c9ccc1b365b923c078b91f81a7812407698a981eb006de01cb661416d641ab8079a01e28064ac19e0241d6eb86d73b045dc1933073078ecbc61b70ca81001db9078c41ef7064802d02bc1b50bc1922079dc1da32a373006cbc18680e5009852204032a114156b064a0bf41d7d237078a50c81e696f60799c19bfb8dca4a041b83f0bb21b729281077fd0c41c290a106bb419227e407aa41cf3fed730906e9b5cec184dc63a0438c1a28001db1078a418fc063e08c41e23473069b42b01e6f427063e81d77303b029dca01b2b0f9075ec9ec1b270656af72242c0798da641cef06db41cab16100ca731051d20c71c2c1563064801df32690b1c6c1066d02e836a606f81191ef41df8061d590b1c6c1 0x10778c1b6d87dca3a076dfa8ec1075cc18f406a958f81d2f066d41b3f62e001df806085a88c6b9069b803b6e8c1063e81de387dba3a040079add801def07bb41be7074fc19ef074f41a3500ba74305507891ff5fedecc1db86b506790db818e56a10eca768040065dc1b019791c4123077981b7ea84d73b052c03fb6a2017f93a26b1063bc010197640200e00fedb4041ef306ebc007cf819819734aa3ad077d2e9f086c13b14b700c210304d0073103041b71b7c731a041d3e30029cc50107a94032dcdc1ba7dc1b047a41da9077cc1de90768419741ec001f36781bf4067c177600d54218053c01fab20196a1128c1def065c833a4077ad5372ce813b43a8076981c28141b6a5aa181ea0077987987a41d7e019f0301a07780e896b81de63ac3b2019065991fdfa1a8018be3713a20072103059c0029c8501075d47c0007e9019b806fa01bee06fc0b7710dcb81d2406a91f97b6cc424167c066a4007980196325b8c1bb0fecba39041bfb5fe376ebb0ec1edba3090403fb0d41071c17841d6e067c01e7200b872306e1f0cac1db7e32b05ed018ae674001f24373076e96ec1bf406e98666100dba33041aef067b41d27075b41a33edafc3b043b69da010019aa06ee81be2141c3e06ad01c3c0dba76805bffb6e8c641ba3ca1b058e9d801be3004066d81bb6064c4d9c1ea6076b9cfc1db2572) (cond (Nat.blt j 29) 0x41f1bf41e8fd000bb0a0a41df506fac1df1067a01d94801928061a9bf1c88fcc19600019e50b8067c81ee607ad81fb2067a41f40150c8016b007bbdfb828257bb07c856e55b00290850172e63e06d7677a9078e01ee86e52cffca241a366a34457a487ba32a041aa70dcb848041ef81a66a9ca7210904192e070bc18a60019e31b36e1078901e20cb7fa3b05a981a2d067b4df83b2e1a01079c819bb7ceb01d6c06dc21cf282c10bc06ecc1ef5001e220a506ab0007aac1fa7079ccfd9e801e2f07afc1bf57fc2b65a81c1c210a4001eaa0679819bd77f078b81ebe63406074e07dc5bd4ad43fb6d6010cd9073f55e9feb873904182f001ea777c078ac1ebb078e43077f5206a9c02e9d8810019b86b60689c1a79674077e7fb2dce4167b060bc0066d9ad01e2933e3ef4819ae181a77077d41df35bd66a0d96328065b2e8e81075861cee82c1067981b7006e9a5b2cca812a3001df406ff81a7e77a001e7d772078841eb1081f683a106099f901c292e0001e7c066bc1929771078801eb03c1efe065fda901c26730063dc031d0c4100c84230483e607c8a1f72ce810779c1a61102062f9ee1dcc9063d9da40dc4fe3b041a33076e40077b01a760fba7680419aebfb4e817b3076e01875068d00079cc19a6768077dc1ea7feba429050065f5db018ef081a727620630019a4063f9a881de5 0x10609818b2669074ec3c1dfc1f6335b85bf0c068a99bcb063d3b2fe9ec1842ba1b04187c5acc84ea3b040068d01eed069841f65063c81822062b99941f3f060f99c9807fe1dc0c9418b8062d3b610c64172eeca431904036e1181066f436d0ca01356309541b650d94328045063be5b2e12816ed00d9644041cf6d9ea76a040d9ecb4a05c82d0f286c110000cba1305bc7fb2842416fc01fc96b01cee6e4001a280688018a807ca57b5c9b2e1cc641873ba1b04187e43ffecba1907fae84241feb731905fb019e7063bc1bea0dc6508040067f41eb607cb81a2163b062edfac18770609c197b3f2065ac19f1843ba1b0418b8065a10c86732a10b041f206fded8731907b6dcc6410fed86804196e064f01cf907cdc1be30647e56b8072b4000ba10307b6e84241077a0193f079e10900067d01ead0e973b07bfdff819f625cfc314280186e101930060910b1fcdfa01e7d07be419fe09cc1080fa400688019f30e807bf9ff76a10c64107eeda431904192d06085fc01f76660ea8431904186a621ca84319054a01873061bddc18ad4a54a9d85ba91cc1d3a06fb81d3807bd88e94dc1e72576072a1ab96bc0190c4c16a4eb863190589c0067b038419ee57210196606591ca15061c1091498369cc20100731010400be067ae9f50c681081f3f7f8079ac18fe4357fb0779c00bc07090ffc1f68)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10a2842ec4dc2b1bdc1da86418ff6f8068ac2f1dac1c207e6061941daa076901da669b066ec18af066f4cd81d7606c7ea0648c182706bc957f10a2e1d98186d063e5ac01da207ea8193f481c4c76300fdb940418ee76f1836590a0162407606ed8190032dd001cb4ea3b0402e50cc1001f320619c18f3076b05a32fa9da81fdba109041bb206eb990ae86c11c372d92011c192d001f2d0660618818ee06972c00d9645041da6eb7310905cc40259088107dd17a037250a0176894cb73a041927001a7b07cfc1f3707c9c1f6f0aa12607b6e6075dc8063b9b9c1a22060d0029d8c4106fb9ed01d78075c81d74209066a4187d066acc901d6469ee018f17f500ba63507ae9086417bd060e418e567c075b84060e17c8032e99014b8075f5ca5e30f07db5ca00371d90129cac18f773a3cd001f3907c841f690a4120075075b419286e0075c4032a1d410639db8019f3075b83fb69e01eda42190419a1061d418e97b7060ac029cc8c106f95eac1d6f06688bec1d3b45ebdcac1d6707dbdd06dfc1b7dd9eb74a0403b2ddc1074f4b075d41f6525c8565b973a00cb8640767ae1a81063e1cbc32d90a01063b5932dce8172fb64ea3b0437190a01dcfeb6a04007bcc1a6706dcc18fa060a018b466b068b19c4d063d84156c026fe3326fd62c6fc0018a9061fdca85001ef1069941d01b71074f418f8 0x177e06cd0f0778827fd068dc59107b23f5001ae406580193c7747a8001aec07ec01ae307b801c6e07f89f8402dd0c417a56ef4fb0a8fecb4390449c27f90658418650be06fd9bd1df0185dec1f804b1068881ab006aa018610708402cc40c17fe07ab81af006ef81a2f001aba06b9c1fbb07dcc1fab0f61720e7070ec1821062801de5076fc1de3074732077841d41d819f6063a819f8371076c429c182500a310505e801dbc0f67a507f9018e30a3c85b0d7f518307ab81a217301fb2760a3a3cb70a05585580007dc018a5064c52b01aab065cc1a23065d41a252f777e06f810068ac2820065efae908241060a01a207780e27a706fc5c56d067f372fe9ec100197206888bd028ed16777b0ef0a0b41f35067e9dc41b270ecb768041db4068a4ba76fb29e8172b766068f819fa21ea01ea70f63e606ef4f8c1ab07a307ebf6d3a8ec13e1061881da4652b71b041866dbea76a04fd81a31b64c73b04007eb81f6607df81ab11657f40e90ba061cc1db8076c81db6067725076d01a01a419e9062f419eb364076901e9fe028e6160078801c2e774065ac1db007ee0192d726761068e4f064a5e8c032e1cc1b84ca3b072e1c42410a5ec8fa7b04efc19f9842ca1b043fb59601d6ec84a043590ca0106cb8407ea0900c86450767b21a81001db5642871b06e329da8106aa0007dc01f3807e801aac) (cond (Nat.blt j 33) 0x41efb07ae44941a64070a41834078f437e95f6fca421904190197b0652ad001b280a3d55901fab7e56ae6fb6fe9ec107464db73a04bace3403b5d90178180006cc47e428f107fd41b2856007e9d5941b260789c19b0078b418ea56e0a0bdb888b89e01abc069e1f9cba5f8c1bf164dc73a06d371ce81309078d47c4182cfedba09041eb0871ba0b06dc7282c107e0ecb8480610adc6c12fc6334bd0ecb648072fe9da810028e753607ff41bbd0ed642805edcfd9fc7b7f2da81066a801ec0a3901afb53307de94e01af9078801dfa00a7103043b6dce0100db87107b63e9ec12f2183b02f84cc3b6e1201069071066881bb50fd642806dbf6d28100fdb660400a1ac5dc19b4078849801ff17ac001fa606bc418e17ef0840758819af637001aec1e1071b610a8c6c106bb548c28345360028b706bb81fa306bdc1eeb071e41fed7ec52607db4283b7a700ba737041aeb077c828c80a19819af1ff28c4241a31c10b07b7f29e81064e12b81eb726a07dec1be516c96ed74a07b6ff2ac17a32367a2001ae306b9c1fee063b5eac89449d6bde85e88006b99ea41ee3071c41fe57760bd7aa06fac499e95e81e84006bb81fe207ec81f7a06b943f45e418280fe7ad0ee7390629c1dec077981de4071881dea077a018af07b07c064ec1f419ff067f4de018f1076e02b8182c201fe66aa7e30c1f62 (cond (Nat.blt j 34) 0x1614079063c1f45d416d019e50a0f01872e8c8241ba3c71b049d01e3a1018626a406198ba2e8f706c107dcc1c81d3d0a29c01508081066481c7201a079a5e0650a29402745ab009cee9f1c6c1009c41e37009c1ad8026f065e4026e68026d6e0009a81825001b7678006dd469c006dd01ef3009a16d0006dfd6f0006df8183d001b7d0669c00a0a1cf4006db8197800296600984340400a1b01874008fda8c023c00a43110400a1e1e9400a4cd688006dc828760a4c81b6506da42870065bd6841fe857406d842ccd066941ffc1777a35af301824078b8a0a1a81eb20c1c7013f06216a0a2c0696e1f286c1002930238078b05d95fc1fe6077d80329c4417af061b01df9a864319041e6a06da41b63fcba719056841d3f0a19f2e18c6414ff0ed8648048ee18f706c1341f2e00292907fd55e01fbf064c21cf286c1574077b81b3d061941e6400286b06ce8282b06d9c1b3efa8431904197916b7770658c1ab596dc84a0610f1c6c1843ca1b041ded077a5fe5889bd01dfd278fca431907b63f1ec106698ae25bb61281843dc1b041f23732c10b068cb042c1073ac28350a1e76e1cc641063c25b6e12810028fa2220a0b81fe607ff81b3a57756907ec0287e0a0e018428720a188283216400a731105756d7e906cb81b7f7a4078c41e2f078d41e8398dd091a3731c10b05cc7282c1070d41dab 0x10030880022a5001f3b07ce41f3707cd41f3307cc428a106ec01aee0650c19be5429330a0dc1bb87fd5606b70818ea068c81a2a0648145dfa02831061901e677e6001f3806ebc1f3206bb42066f54068dc1aef0638c18c1efe0a7a8f5a201906007cdc1bae07ce4287f07ccc29eb06714282f52f50f6910798c1dad06c821b71d2815bd0ed9538041c27070bc1eed5227f706ed1fe55e54f15a801e50e90640a3e8282c08549306eac1ba507ab01869173001a2c0778c19ea0a4f9aedfdb9a041eaa00fedb7041ba83000e50600a0a07848f418ec1e25428b0))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
