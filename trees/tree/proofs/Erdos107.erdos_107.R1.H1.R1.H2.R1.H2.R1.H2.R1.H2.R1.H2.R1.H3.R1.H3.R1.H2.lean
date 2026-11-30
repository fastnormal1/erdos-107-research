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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,false),(292,false)],[(1435,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004e42e54ca01003e02610ca01004d43ee54601004cc32e5460100212b003d84a0261d060100498261cc601004b02e54860100294488261d8201004a03ee54201004983ae542010049036e542010048832e54201003983e0261d0201003d8261cc201003d0261c8201003e82e548201003c0261c42010018003fb714101e00fedc30407003fb704101a00edcb50406003b72cc101600edca50405003b728c1003a803aea501003a0036ea40100e00edc870403003b7214100a00edc830400ad00eba820400ab00dba840400a900cba8204000000af0403b71cc10029002ea1d810028802ea19810028002ea1901001f802ea188100700b9764040180321d8010040a10098764040000000f041f80261d8810029003ee55010028803ee548100280036e5501001f8036e5481001f0036e5401001e8032e5501001e0032e5481001d81e002ea5581001d002e61401001c802e5d401001a00261d501001b802e59401001b802ea518101900ba8440402c0325d08100900b9744040280361d00100800c874204019800987440401160098742040000008f04021d514101c00b65410406802195141018007654104000000bf0402ea0d8100800987340404401950dc100f0065433040000001f040261c9010060074211040000007f0401cc854100000037c100000cf040000005f04000013c1 (cond (Nat.blt j 2) 0x42bfea1c4241002b7aa1c4241002af2a1c4241006c3b70c42410029ea1cc4241003a39d0c4241008fc3eb9d084241008f43e29d084241008ec2d1d9084241008df9cc84241008d71cc842410089436ea1a010088c32ea1a01006b43721da01006ec372e9601008b83fae5601008b03f6e5601008a83b6e5601008a03f2e5601008983b2e560100890372e5601001cc3fae1601001c43f6e1601001bc372e1601007ac36ea1601007a432ea1601001a8372dd601007e02ea596010078c2ea1960100306400b765504016b1e809876580401bd0dba8480401bb0cba8480401ad0dc97480401ab0fb97480401ac0dc87480401aa0eb87480401a80db87480401a60cb87480401a41ad0ba87480401a21b40f987480401a01b20d9874804017e1b00c9874804017c1ae0b9874804017a1ac0a987480401a10ba86480400c4f400c4f80104fc0105c0025d514100217000217600490684261d9201005d82ea18e01004805f4261d8e010068c3ee54e010068436e54e01003dc26194e01005b02ea10e01005845cc261d0e01003c426190e01005982ea18a01003c05b4261d8a01005cc3ee54a01005c43ae54a01005bc36e54a01005b432e54a01005b42ea50a01004e02ea10a01004b44fc261d0a01002f426190a01003b82e950a01005842e550a01005842ea4ca01004d4261cca01002cc2618ca01 0x100de48d3f1d0864100ddc8cbb1d0864100dd48c3add0864100dcc8bb2dd0864100dc48b3e9d0864100dbc8aba9d0864100db48a329d0864100dafad90864100da7a990864100d9f2990864100d96a590864100d8f2190864100d86a190864100cfc6e3dd90864100cf46db9d90864100cec6d35d90864100ce46cb1d90864100cdc6c29d9086410051f40041f50031a70985428040331335163765421904032d27aedc321904032bfea3219040329eda3219040327eca3219040325eba3219040323cb83219040321fa832190402ffca832190402fdfe732190402fbed732190402f9fc732190402f7ec732190402f5eb732190402f3cb732190402f1fa732190402efea732190402edca732190402eb131a8732190402e9c8632190402e7166e7632190402e50f976532190402e3ea432190402e1a9432190402bfc8432190402bda8432190402bb164f7432190402b9162e7432190402b7160c7432190402b513ea7432190402b312e76432190401fefedca090401fcedcba090401fafedc7090401f8edca7090401f6edc87090400edfea87090400ebeda87090401f0edc85090400b5fe765090401a3fec74090401a11eaedc740904017ffea74090401e6fedc3090401e4edc73090400bbea873090400b9ca8730904012efa742090401bcfedc1090401baedca1090401b8edc7109040)) (cond (Nat.blt j 4) 0x100d99d0a8c2c100aedd96842c100bae1ce842c100d81d0a842c1011f10e61c281012850861c2c100be1909cc2c1011f4ce1085cc2c100be18c9c42c100c810c9c42c100aa595cc428100afcf83fb72624100afffb6e624100af4ef3b72e624100eebfb729e4100ee3b72e9e4100edbfb721e4100ab7fb2a1e4100aacecbb72a1e4100ec3b7219241004bcebbb7295241004bceb3b72152410118c9c7f9d95241011849bfe9d95241010fc9b7a9d9524100e93fb728e4100e8bb72e8e4100e83fb71ce4100dfbb729ce4100df3b721ce41009cffaa1ce41009c7b6a1ce41009bff2a1ce41009b7b2a1ce4100dcbfb710e4100dc3b7290e4100dbbb7210e41009ebe9d90e41009e3a9d90e41010848bf1d950e4100d9bfb72864100d93b72e864100d8bfb71c64100d83b72dc64100cfbb729c64100cf3b721c641008cffaa1c641008c7b6a1c641008bff2a1c641008b7b2a1c64100ccbfb70c64100cc3b728c64100cbbb71cc64100897ea1cc6410088faa1cc641008872a1cc641008d31d90c64100aa8c93b71c864100aa07efaa1c864100a987e72a1c8641007971d9486410078e9d94864100ebffb10864100eb4be3b710864100eaffa90864100ea7f290864100e9ffa10864100e97b610864100e8fb210864100e87aa10864100dff2a10864100df48e3f9d0864100dec8dbb5d08641 (cond (Nat.blt j 5) 0x10169a5b61d28101692d761d281016fcfb5d97292c10019ea5b1d2c100a92a571d2c100a8ea171d2c1016de9971d2c1016d61971d2c1009f2572a1281009ea5729d281009e61729d281015c2db21d281015ba5b21d281015b2d721d281015a89be9721d281015a09ba5721d281009b257299281009ae17299281009a257219281015a65aea1281014fa5ae1d281015e61969d2c100337f002526014e15a95d59661d281012eb72b9cec100ec6a1f70ec100edee6328ec100f89d9328ec100eaea1f1cec100dddd9710ec1008c61529cec1014e99261ce81014e08b15261ce8100ea6e631cac100db5d968cac1014c90e61ca81014de10b706c1014d610b286c1014ccfb9d0b286c1014c590b286c1014b60cb286c1014adccb286c1014a58cb286c100db6a1f1c6c10149e90b1c6c10149610b1c6c10148d90b1c6c1013fe8cb1c6c100eb1d8b0c6c1013f4ee1d0b0c6c1013eced9d0ae86c1013e590ae86c1013d5ccae86c1013d50ae9c681013ce10a9c6c1013c590a9c6c1013b58ca9c6c1013ad0ca9c6c100bf5d968c6c100cb61ce8c6c10139ce89d0a8c6c1012f90e61c681012f14a61c681012e93850a61c681012e12f4ca61c681011fd4a610681012ed90a1c6c1012dd8ca1c6c1012d50ca1c6c100b9d949cc6c1012cccb1909cc6c100db1d0b0c2c1012bd0869c2c100afdd968c2c1 0x1014ff727fa2c1014ff6e7fa2c1014e7b67f22c1014efae7f22c1018e3b73ea2c1014cfb67ea2c1014cfb27ea2c1014c7727ea2c1014c6e7fb6281014af67fb2281014b6e7fb2281014aee7f72281014a6e7faa2810149ee7f6a2810148767f2a28101a9fb7eea28101a9773eea281013ff6e7b22c1013ed7f3727ae2c1017eb72faa2c1013dd7e3727aa2c1013df6e7aa2c1013d72e7aa2c1013cee7b6a281013b767b2a281013bee7b2a281019c53a767aea281019bd3a727aea281013a6e772a281019ad397276ea281012f7aa3f9ec1012ef6a3f9ec1012e72a3f9ec1012dfaa3f1ec1012d76a3f1ec1012cf2a3f1ec1016e3b73e9ec1012bea3f71e81012b76a3b1ec1012af2a3b1ec1016c372fa9ec1016bb723a9ec101296a3b29e81016abb73ddac1016a3727a9ac10169b72f9dac10169372b9dac10168b7279dac10038f2a79dac1015fb7239dac1002fea7b21a81015eb73aa1a81010f767adda81010ef27adda810169727a1da81002d6a7721a8101686e761da81015fee721da81018890cddbae5681018810c5db6e5681015a3b73dd2c100ba6a17dd2c10029ea5ba12c10158b72f9d2c10158372b9d2c1014fb7239d2c1014f371b9d2c1001f6a5b9d2c1014e37179d2c100ae32579d2c100adea179d2c1001d6a5b712c1017a6197712c10179cfd5d97712c1001bea5b5d2c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x52293b19c4e904080eda864904a661468008cd1cc3f6a12010e872063107228680ec8581ab0b810d14d83ed48601b5ca74a040329c4c1b5c842a04ab005f622d46d6bd00e7645076a39dac11690e100fda8405be01a83ed50a01177b5c864a044db61b9d2c14290fd86580488802255733bd2390fdcb5805b957bd7916883f6a1a014ed3a736767d2bb2b96775275564fb2ccb6e72a1a810b965280594a1c6c10d4c8bc36a39d2c162800260842010b5210807b6a08641b5ca82a0401f71871b734e1b1283f69960138fda6e74b0549c01f467c0fdca58043f729a013c3f72a6011e134dccccd2e403721d4166c2a46664e44f66254ea1ac1aa06100a953606a5b1cec16b15bb5b02a82a60ba6328042e990a01a63c71b069931cec10963108042590c6014fa431870b0459e97210e810079d9b43f72a2010feda98043fb6a2010feda68043f721201601d135e10fb965804e940259488116e16a0fed76804ed4353d205fc3940371d0c102a1b5d2c15e95b53f427a478b9dc76a04dbcda57d87b6a1b1cec14c150c82015f05e22af2254bd015e14d803ea19013e5177865c32b043e990a0146d3f709643280699370ec100032a1841243bd6f8f9405bb00c7421043f71ca0100c7423043f720a010fdc868040321084116a5b3528a86c74b056d968899d194cdd792a131cec10198b72fb2ac1 (cond (Nat.blt j 8) 0x16e306e4ea1f400ad0ad53d41ac03f729013e20b10dcb6580588446e06734eb4e70fec768052b027a00f20610aa06a0ab1f001aa95b5af8dbd39458c5947bd18c2a8b8ca00ac1ff9aecee960f00b00b965380458458d4e51a5162d19c007432105590021cc94122b1c2c82b96d50b4e96d721ce810b532080402aa0aa6e53f8242d90ca011830ae3650aa43b4292bb2750b543280404e700b5424041e6d72a1281475016e8de02e590a0157d2b300fc09aadb2a12814213e1471a84e73b04285ad41cd6e0294000a8645045191b96c14d1ae4fb3aa10c641070526431a0428403a53a907a41a104bfaa190e41a86e74b043994bc04b87e64a85c0259090178795d959d81bc63ce8cfdcedc695bc4c95ab11e53dd5ec19c1a1a069b5c862a0438e18a9c6c1000002f0425884201018a09c98d9984b6710b36bc009850205d8403e615c100fc853054ec032a140100fdc860438cb019dc3814f90c02c88222009ad8bd9d96e5300fdc84043f7216010bf0fb6686380a90aa009853204e0660fda8580450bb5394ff42b0adb96dc4b051f87f02cd9cc03729141ca86439041fc0223b96c74b047f9d07d0d9bc40af4fc4f82281be3e085ca43a04b94047a474145e0ef88d0b800864a73b0619368ec137b4a3b9ca76a049c801631d0d43f71d2015806205969cda40321d4010fec758043f71d601430 0x432e1960100ce325b9d2c100ea743058d57c727a9da811a3004320204dae192e8ec1fea32090727ae1a81b64ea3b07ae3e9ec10feb65804032e6e267c4602645222a87102b65306a6432dcbfeab0504af46f7a77a106efea730904ea032d082010df64ba73a045dd6f8f9018dbfc05f153b642870b041c5ba004c20003f72d014257ff06f1e9093e50dcab48fd9f4642900c91ae1bb47a065261fa00fdba5051dbafe7b047f050c8f3276a1a810f65355b772e16e0a800c81ad003aa1d41521365ae9d2810c9642804032591010c9643804ee56dd2b43250ca0172f32c57a16296ba73a0652e9ce810c963280432e50a013ec3a65fe00bd0bd5af999d8ec3f6d96010ff31dd8fd06e9d918f832e596010096502076e79dac1edb9649043956f95e1491699c9dbf44f7b6e18e41edb6439041d5eb432d90a01cbda86a043fc79bb6990e41cbfda6a0402e82e96375c3981fd63f355417b1599c3a03a4346b06057d3a3ea8f74b05af401ab22944c2b72a94671f57611c84bb36526565c842a04052234fd41a3faa192411a80fdc94804d00c954104ac91887c1cf003fa9d415b5fea7109052d0af0a90cf88f8990032194015a395c842a043f714a010fdc658061929c2c173323b52c640a0406e66794ed4ebea8f76b047d85f0ab83f72560100ad93d8f80f91e903d82b82d41adf0af065)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x59f8029d51410b563b6617fc2297676ff0cba75806132dce811a2109ecbbafe76a0403aa194106d5e500372192010dc8428061b2dce814377f006d4af01ce0edc82fe5b424a0aa7283202cc34aa9f943b21b2dd281199b4893ae190e410a607d101bdb6205fa0aadcfea8a04e00dc86404b00aac4e829dbc4073277b7bfdcbfe7b04bdd6b65b2dd28100feb7505bfcbdc03fa1d41dcbfe8b04032dd9011a15f73f9da810720dc64280423322a272207e009ec180188e94e6635f31f664cba3a0405e776b3a72797ac00985220479df9402594481061f432d50a016f25784b62ba07726826671d6d07b1118f98e0e80606b3dbd19ebaf74b0509c32e90e01002d55d41a8199eb89cc7b81b459081403fae9415432e9d201063465feba30904037c5716ed06f201b4190de61968cac106606a00fea740400cba718061969c6c1feba73905e6e7b86e74b0406ed6fb5af5a74335a50cba76805db50eba7319058be169cca813a07ad5e41ba14fc8fc032e992014baebddac1b84e73b05afc0eba710907fae9c6414626bc7a3b86e73b04036a22e0dc96580727aa1a8122a6fa6284e04a246c70c5a24263e05784ffa9cc6410cb64380432e1920154ba73a061ae9ce815ff1ab77a77e43984ba73a061c6e82c10a20cb842804fc0ef837250a01c9ea84a04019bbdda82590820107010ce21ae9d281 0x16ed629105c852381b706a3bb067010e18b0780183317faa10e41627ca8e74b04021908412341b30663b7063010cdfa1fb90d1598dc18a06f17b818aa30190d5341a20c96ac061a401cc808157b548c91064010c418a44305ec5321a06ee46a4ec73a5b45ba007410105b2301b10b641080436e50e010b9643807aa5906416c07e07e67e86201b44c4705626b86c74b0418ea093a4d5bd27343d010a5ef9f910a94f0d997f803b261416403b21dc162252817623bca6e74b04560dd48987980321ccc1530273060ec0372990167707cc64e73b040423060b0a844cf6e79d2c15ec1a034de83ad00ba6ea56400dca94053bd0c54ac2d90c2011a000ff57cc69d8ad2f52d56c5c9d68569c18344f51fe6710b963280436e59201a96e73b04a01edc032e61410609dfcdee98b98b12e1ad9e1635ac060d5888182f42c672173262b84c73b0485ed66b3a1a86e73b045e5db8182f3d3b90720b9ca84a0529c2e50ca017fd0db942806a539cec1dbfea9a0407a63f20f45f400ea873041909bc36e59601cb9e76b043fb2d601b5ca64a072bf9da811836e9d201dbfecaa072a39dac1165dbfca8a056e040018a40e6db8fe7b05da836e10a015b501891d90f90f8deb018be062f1fa5cc83fb256010602242b57530e0601eccacca565577330b5775317f57dd2857a42bbae1cc64107d5e41227f73f4) (cond (Nat.blt j 12) 0x52a0695c843a04a4290018664a906191ba92a839d6a87e02c4288190f36e64dc8dc018321620bd065f018ad061ec2ed716340bac02594c816a32257332680db532804c67c201f9ae321b9d2c17580cbd1d85ce528ed7210e811509006b54c9a026654bb61ba5a64016f2696a65e24a000dca84043721960100fbc18ae061e89e9aedacd4fdcf7723ddac12652018bb062d52c9bc8ba32139cec1c86e73b0439418b54fc574240060e51f1af4183747d0ae36106094a67723c07500eca8104196e0db5428047dcfa44cca00ecb91055e87a028460629c18736b453873616523fec873190418b41b9062b92aca6f12e10db864804282e1b1cec10b3062b93d55b7b29c424100182f4753397fd00ec975059b818772b512c12d00ec96504196506b00eca86041a1a880259088107d1f6ffaa2811b0b9ea74a044e9ca58bd294af036d486016b2c64ea3b06d7190a810036e1960100db864051943b897236b1b64ca3b04ad4006085fed19df0a407716906057d66106d342e8b941e08988b372bf9ec121088d89ef0207d01190182106c63f6c19245651b35edeca86490485ac4fa060e53061e49dcac5af2d931cec1eca64390436d90a01dbfca6a0400dca858048f4f98795bd0aac0eca8439047061ddbc807ef7f543b4c1ad406162f3e31e33e17b1060d8032594010710fec658042061d0182e 0x418740619819e546e1c50662a7066fc187e2ff2cccd8aae7729a811cd802e994a01063f52f2e7fb1e816f700218da4a91ec8006498ae8ad8dbdafc05b072867a2c032e0819e028cfd8e5fc4196d012e0d8dbc9ce9080d98cd80b9da86a04bd4187446418032a10c1101930362279a84dc3b04acc190c42017ff56701ea9ea12c91c030018e64e933e7a95ab4b1671b9dc86a0404ef1e900fedb2044ac19403b2e54112bdbfec9a0403fb2d010fe064e418ee062f03f0183b060bc7e8cb071853c20609cba848830052715404e81035e92373f30ad671631062f938418fe4fb5a30a57613313363e50a7fe73209042a0395201bdd5f418232e60fe66f0018f30ec6fe2350018a17254e5064cc7d019b706b0f6062d818e81220ec1c18f2062f9bfdbf568de86e7a9da812a9233063fc5061d01b72e1cc641063e13d5ceccac3ac1b43fc18fa5b9cb87109055c83bae7aa128133a53f4c1b000fd065d8c0710f70652204a206000187b4be4bfb9ea86a04bfd2b96f88b0395bba57190a81232e590e41cb86439049e09f8d0711c1b3b2190e410c029cc8c113e063b985f901c81bf01c41b01e36ffb1a81012d52d96d818306b422428d936ffb22810fd965804476a32127396db74a05ab76ffb1e8101b86e5b9d2c113b0660670feca88072a194241008c11f403b21d416a626b2f976676273e)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x41f95d1ec0dccf9419a5864dc3b04057506aa09c02a01dcb9018e4062f1500986400419a2065b819357ad7ab7a97a7633060c46e4b90edcaf9c9c19b077d76b066a969dfb4ef471a000b964406e7219281b9ca64a043cd2aae77212814653b53eab9da84a0400648c9c5c8419a47ef3118d29d5846b47197fc02a1c4c1061d9bb0185992db29ce81066902d8c4201ea86319040065c48b05025329ce81c94e73b0448828003f0064a8fe76a045c9edc017c3ab061065eea531cec1639065a8186b5f30158558818f617223c0740632b026f062a0188e88d88ad0fc9fb04ec197b73c4c4d53e9f28032a1cc166b0fe6a91256e90dca9580418be065d41969064d4d85cb97e819a62b80643208065690ca81b6dca4a06db721281ca4e73b07723f9ec1073001964063b48edced0b442ac065b8ac402a1ccc1b6ca74a059d40063a94d859831ee3b21a972a7a84b8502065c4ab8adcad806b77e95ef26e064a80063a08d9cd9396ca84a043b803aa11417267a41fb4ae2b317095ca43a04196c7bd014b94c1fb092ae5ee008642305795b85bfc18376b1561007310304dd8150c42016230064313044bfaa58c641ca963190481c789acbb258c6414eb1670018bc52652822a72aca96439054de5929cec1ea96439043fb2a601666dcfea9a059ac6ecfde5b29d281660014847ed300fdcb504186e (cond (Nat.blt j 15) 0x147d10d9d6cc3a321fa8ec11706726e2fea31090405e64aa27e6a47f616e27f5b6224014cc3adc950c83d84b00065e17902b520fec868051cc1a2042323f0e91264300d2ddc84e90ea019f0669864ca3b05db8077537e67f067b80061917c8ce55d034b4165064470066065a83faa1201061016f891e94a2061897c0cded77252814a51f00c19ea3b67f77f14f51f163d73b0763a2060f4ff723a9da8146c016ec606b842e90ca01726570329060c8183e5ec3334a21ed6e43365a642206c9c19f547e2726843fa3ba46a0ed772128173966f3375e948013a2c3c4c34a98e3c4810003e9600183a5e832f56a067c51f87a41ae20f619872256c325060b83b94c73b044001ae6068f018019e10617ee3753790fec858045b84cc05b2067b43c802a10cc1060d578cca95941abd4dbf559cc8018294791e457d3f906bf91d49a51083d10016c0fc0ec1d46000964330487c4c7213a8ec10e700e73230403fa8d4127a00fea77078fe9ca810f200a732604000fdca5055cd2d5bd41b9c9dea5dec1a21378b5da74a049bff69c4241061a478d88e10e9c2c12e7526430a0419fb002a0fbcd94323c0b34b0016850d47b4f842c829e1931cec13ed015fc18235b106bb019bab9dca7a051c9e8848c03b2a0c13f6ca84319050b003fb29017f300c7313041b8ee83faa1a012e8d8fec7a0418a4 0x1061cd8cc19e7433063bc1a2c063ac0150c9413bf7ee4aa06de819b04361002d50d011d00e406bac1aab432fec7109050d5038006df58bc18eb068a018e74a7066b4e8418b942f3bc3a57dc9d0d01939430001b7c068e4e8418b0063a81a2706398eec3725420170e4fb0eca9580529019aa1c23a271c910c4193642d001a3637e062bc1b6db5da83a06d769ce81061e7b69c4241098320805bfc006dd018663b37e206db90a818be95a710a0654a9c6c142937fb5da82a06d771d281a82c71b041925001b6e066d018b43ad1460b36a46ae350950001b6d067a138c0372e401062e08062e819f7062c818b63ab1241613e33a15fa476067c53b018a8feca70907b2bdd2c1feca719041a34199fc70eb20928b6af4200019e306da0bd04b03ec03fb6d81064fc1967064f42912f53852fc8b03fb6d60128e9418b4062c818b0062b819f100a76450480fd13a3bc37a5f346f067a93ac18a1573775062ec1a30864a71b059e8259042010e5b5ca43a061069c2c10dc95280402d4c9016a53f6017c018a6062a818ac4b42a84303621e34a0061e83bcae45d41a2922e4e456c76e0e0674017bc19ec0668c182f4b32a74001d8c8410688c2dcb069f05cd389cb05067ec18286ac3b3ed873190418fb1751f05a15bd0b54208048a9098c42810e300197e5ea0b316f4be7284ae2a2190a82e594201)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x529c2fcbb57c45e538d097b6a10e41101aea06aedae1ad84b419e017a42b212af613b0ec1b5d842a040060fc1beb060dc197f77d73f7774a84a70a1b5d872a06a0b0c6c1d87ec3b07fb0c4241001aa9068c99f8294fc4193a064d81934069dcd06cc8e805a909818fe2ff00feca50419fb067856b55ad8f4032a1c41201b2e5bcb9ec86a057943faa560100fea9404aa89b12d58cc3fa59601dbeca9a065bb2128107f064981901a6b478001929ec8f74b07fb21c64117f72d069a00672068a99c0192e069ac1928064a81e5a06d981afe2a300d9857043fb656014ac0fed858054fc03b6a0c146800da8660436990e0100a96470418f923d34300ecba7054d819b64e2429144019a419ad53952d321064941a62063f4192306e141bcbfae729d28116732e066d836590e01529d9ea86a04cb59880067e418f9535066a4b8c1921068f818ff0f86e56e96f76ff2e40eb932804a066c9499da032e10e01329366eb8f74b0436590a01d9eb86a040068a18fc19f3270063cc03dd91415222f6ec9f76b0418f7067063e41a36063d403b2e40117f4214b452a0610620ef6e06eeb9ca43a0436e4ca01001a646394fd2f1063b418f1063cc18f53ac06000dcb97053f803fb6d01060065ec0372d481611d90d8ea08a53a938818e05ee13500feda40403b6a041069b418b61c252265a1246b8001ba1 0x41b210f34c193ed84e73b05bf51913ac1b657770bc1c1b7d1337370684f0062ad3b11c03b2196016fa12946806276ad8ea76a050a806e80ef06c06b06c8dfc1be9185190ac96b0e804e3fb290e41067f419fb4654b86f70eb1647a91e5b290a811406e577106cfc1a01b202af5a937d3f37e50b06f743e6b14e50ec7ffb21c24112c7b25f24257627644b796c842a051842e5886016f2216430a0519939806e0069d14815b13803e0bc418c39d6b86811145c4bac30e9b5da84a05d4386f1015f01a3fb21ce4123206b06bc8193576d17b06b9006bc6ba4fc568341ae5062a01bea0fed74805e06f8c4881b634bb2ec0e20a8281af06ed064bd0d148c74f74a706694183f5e306a981a397ab06cd403fb1d41064c9dc92ec2ac192c2bd4bfda4e73b053a820630e202d7729281721b5da42a0406b3665a96d73b04584adcafdeaaa535cec1066ec1aba763001a666b24f253e0c1abb061f85c818667f27f677000dc846053b50bd8ec06b0069913c14f12c03a0b85306bac2dc6f0a56e0b910186439db8036a1cc17f342d00ed875053a818a463e01ab462be0b4401ae81b91d5ac2d84c8187f5264ed5394ad06c841af106b89afffb1cc24113306799094680e2094b1061ab21948641430d8ec76a041a28467b5d864a0406a82b90af2c1ae31b4fec8439055942c1fd44b018795204e7533) (cond (Nat.blt j 19) 0x429c19a41b3b64e73b0767b21a81464666069f99f94bce4f3066b8072f72e0b206da84d90f4d80182f47d0700b3060dc31385f52f9062c418713394af7bf4a70b9420805cf90992b0006b841b2a72d065b44d01b82c55b56e50ec182d1650b00f8207d819b1061bffb29ce4113f5f032f3e4141c654a71614a4101a3a7b46a59328ec14a97fd1617f5963ca1b05901ca54a5f9df9529d4b88a01a3d01af13e761fa8ec113b7b1161060840726724434060983c4cdc4b419c182e5fa0aa5665b252600ba961042a01b6006da41b3a73747e56d6f14a12ef5e93bd78b30cc06c81931735006432004c9c712a4f524192426cec8fa7b041967d84ea3b0445ae7b212811f441409431080401260a30a206ce9180c62d386bdced24a407c52401bf84942882841b392e85e23b61a10e9c6c177b96ca73a052845521065b81e52014b8cbc192f63301be94e9698cac48418225ee06cf81b2f72c4287fa0e507d4736e607e06cd51d8b916f84f8b4c500a7315046cbb2bf9ec100eca7504196931be406f65365a23270fd7fe5ea06ce81b2b7284247f60e107946f6e207a06cc51c8b816e84e8706dc0f6aa06900a731104029c40c1feca31907fb2842411dcc003b71c410f0001aa40734696a453806cac3dc68fb61c4241061bc3d47884dc6a078e10f286c1732a10b0419ef01bb14b15e01bc1b27 0x41c315f306b9c56e90eb9658041abc1624a8071b04a43ec1bb35f11e4d9ea84a043650ca01001b2906cf83e01bb017c06ffc19d212c663b9eca6a041ae02343d78481df0bb062986066981832064a3fb1cc6417a55ec4ec5bb06df0406ccc032a18c15e15b9ec8f76b041ba80619c1a7b16206085ef46e41c45e8df5284006098197e0fe0f6001b2306ce0031d9141648b81b7b5e6070bc1aec5a172e5a30f40e30b206f8800f01747c1bf7284901ab9216e98ed906ea01a3d06595f8580669418e10648c1b7a2fd26152a0ef069e41c2e2b0b64ec3b055fea13b0ec166932ba64ec3b056e36ffa9a81b9fea6a056981aae0fb9428059bc7e0006dc6e5bb12c15240649d6e4006dbd616b0e818a2b5b96ea4b041937064a403fa90c11b800a74230403e9d101001af31660e3443881979065cc19717fd27cecaf76b07ae7ddac13f700fecb5048941be006aa1db94852d45887bdef1fb0dc07ac49cda05951b0006bdc1b240be5a81620618c2fcd101b680fb43f3a606fe95bbfa990e4166e081c2c13d6a85394fd3d3fc59018ac7e466806826b179001af573906bb4580b00eb985041b653a306fdd5ac02990cc10716edb9ec76a041f41868060f82e803ae5941070ac4f83991941ba3464107f81877289e3ea190e415bc0f96a24f90787f80bafeca309045c80079061901b3f06e981b67))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1067a54881cf467d48021cc541070c8186806fb5fa9b47a6202c1b2667a311ffae3ddac1181839632a10b053dffae842416e134182f94cb73a04036591017807b279c89b06bd85f13881ca616313506fb612e98e8194ca63a0767ae12816807ae1b5067801c419e869757323d1b4060b8006dc5eb419bf641af16fd585dd2f41ca113e67d42e4f6671465066f41ce8061ac19e706eb90a19bd1d0343943aebafe7b0407ab06f89706bbdbed41754bb071fc4f19ed0b01a6b062bdccae82c14684646b6d9ea76a0472407a806cf146f8441aec1724b8071f04e59e04ac6bc8ec6b90f55b50d41af6069a0192066a06ce91bd1a0527b7ba27c5f027d061fa18ee86c106ef807a606191206ba9bd8f1704b6071e84dd9d909c4a41b6606b91694183c06bd019280699818fe66a16166843e06ce119802e1c4c1873ba1b04192006ee5ed9ff97b25b2dce81061e4301e881b3606180e6f22c1ae616c4b2071d84cd9c84946a49884064d81bb77b4068917a8306d881838066c08d41aac130437061e01cd2a83658ca0101e801b34123060f819347b25e800ca875041bb4068841bf3066c4b06b8dbbc81694af071cc4c19bd0813a040eb942804182e23106aa10cc9c418744a65b406ed72a18c64101df1ce01af221bb0506b805992b01c7012d0ff1a3103c76ebb1ec1d9ec74a0528c501de468018a1 (cond (Nat.blt j 22) 0x17f007c06cd1d801e46e94801ce41a16e0471173070ac81437e85af4f32603ba06cf818f4feba43905acd54a701fb81c30183541bfb07a73e07706cc86e13f81ce217f6be17163b081cb14b45b147801fb41c2f06e8541ad17063a07914a80187d07000a7415041bf90751f3072aca5ff06ce86942063d03857ad6bc006ed1fac1ddcec1d01b2f1b54fb072fc5f01f921ab105b98e01bf86bb46c1f26b7d9eca6a059897fc6944fc192c070f807e906ec9006fd81f01d41b2d7390721b34f9072f45e9ae51a89146a767b1da810dad003b29d8163f5281a2071841969007b47b0301f941c41b2973506e1af4f5072e45d9ad51985a01c207bd10ebd1f5aa407e406fc41c1cd01b41b281ae4f4072e05d41c304f31671eb6311a4081b327325a9064d018a80e20b20b522301f8c1bc1b2773306c1ad4f3072dc5d1c9d0d46907a81c630638d2d85f9a941b754aa4b47bf0678c007091f881b81b2673206b1ac4f2072d85cdac83111dd18d685394806cc01ab6064e9bb81838433001c237e106d06c95cc41a86ad3c41cb51726b100a741107fae9064147416206fe8606fb002190dc143f3b44a4feb8639041b3106ac4186767d6e9feba319051d12a58a65b2e928142c064cc183101ee9ee01981afe72a0631a44ea072b85adaa90ec4f478419f4067b019e6061e00190c90146a61a941f14 0x10e10c18e6063b01c3d06fd8bd32a3ddac114048183206cf819ba064a840b4665001be73512f36b300fc875041a2a071d818f0065e05d81c3fedfca9a07f2190e417e81211f0007068b401c182e4e6009060b15ec0201b6e00706de40181b7e00506e8c01819240050728c0101ca40030738000000fc100182322a1a60af06d9c2b1dcc7b54cc1cf71b46f34a45019fb721319c081876ef081c670638498c78c6f80060882b9dc82ac1b661ec532073d86cc8a53067e871466ee1a52d9bdbc928dc80d066d81c37060d01aa44f910bd8bd41b2c062c82954ac2b767ad928106febfc76a046ec1a385bd070b407ff0ab0a806d8ddbc7a54bc1cf31b06ef4019f728400ca742041c3306a814986841830666225ecafc7b05ba4666a47e6fb06bb41c38066cca8960a707d0a8063cc18a906c9c07fc071b81bb017f159a42a01b6076c0a51e652c073c06b5bb11f4d067d1be8183a071a14ac88c029d0141067fc18a507d6e712a2c029c40410638818e6063d01c744bf073075865a10b0400708c1bef7f806eb09074881aea00dc975052bc28c1b3b7670a01e1527073ac6a1b9c19efebafc7b047f59a819b8060d01c62525179070c5fb9fc13e765bb12c12650b500a74350419f8061f8d84607665ab1a6e0964ba3b0419bb1222b5b96ca4b04028c40c112506cfc18eb07098196906e001c32)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x40070e418a30a306d8530658c1a39062ddbb41cba06addedc1ab106af41acd94f07194606d9c19ff067840321c4c1063c9bac1934b9dc64a041cba312b98cb1c2c194dc63a040062801f81c3412206c89b9aa371da8112832c7694aa17fb69c641edafc7b04cc01af3064b65371ce81140061eca96da73a065369ce8147c0ed942804196e064a01ba2001c2b061dc1d41b33141935068ac18a96bf072b1d18cdc192d37e06e8418bf36a065b419f136b47a36c96dc73a0658f706c1732c10b041b74001873061c81c590ed9658041c7f62f06eb8a0729c19b8061f01b6e3419ae065981bba383b6dc74a0510639419fb001b802d909010b64208042d884201117ae5b71d281964dc3b04192b06d8400686b0375062f0186e067d00064061a01cb1067071d98981d2a67c06e941be7068941cbf076b41aed00732070418785e63003f71cc1769edbfcab041bae0edb65805ec5aacdc3b63f1ec100c760504186f76300c73010419ac06ce1fbad9370ec16afb9ed86a043ad90a0106e8faff69a8101706fc5b441ae1061b56ec1c6a5fa073f99c01bbb2fd0658c1965068d41ab37fd3fb67236e3fd06e976fb29a81001bef5590658cbec1af7071d9aeca2419ef071c0186d061ac1ab16a36b40758c1c64181cbb67ddac166f069b19b4029908810086420041cf786ba42a040507d82901a68 0x5de01aa406fea5b21ce81067a53d800e80f00e5067d01a266b706ec01a681050749c19e806dc13d47dc00e4072943bc18f1064141c397e5068a479c18f906ebc1a6700fa87505fd1dd1dd9cd81c7c07f66e066b819a6873ca1b061c7282c10748c19e4064c93c41e40063b438c3903843883ac1801ba9067ac1cf04fe060fdcb90c9bb09073e96c90cc6e96e7b6fea2c14a44a34ac063a15c52941af0cba320907f28c8241edfca7a0429003b5d90164dba3a043b590a010018e50bb0bd0bc0e36019e34f66e400fedb5041ba0073fc1afe066881af46a9077fc1ae80679942faff2a281edfca8a041f41c700ed8658053dcffc1cf6063cc1b3d7290c794193f40ed5c4e9fc7310905a6400b40bdcba71090402e9c4c1066cffb6dc641073ce1b6dce810018ba0b8071e02c02d02c4d00ca9850419b74ea06bcd9f819bb37a47c6b806ba41977072f01b75073d3f29cc64100fca7506569cca81063901b2c6fe4beb96c73b044fca710904ae8e9c19aa19ba81ceb43dcb863190400a8062c82c02b019b04e306bb19dc19b40dca848041ae3064c4192f0dca648053b05cf6fb2a281001b6a073a5c281bf60800ab081c6d06fa41963068068cc00a40aa065a81a60073841b2806af81ae407800ca865041981ab5070bc36e99201069f1c8c1b20bafc76a07b6ff1ec176284db73a043b610a01) (cond (Nat.blt j 26) 0x44841aa87b2060983841c7a4a00ab004a135449c1931064c04904bd49c277e6a96f0562060941a2f068cc3b50c03841b31060d4012e06fa81be44018244f30c1c7806298192c0654e7012126444b5ddc1be906f9c1be35253c4071dc34f20dca8680418a4064a818d39401234113c4ac2071d5dd41be519bb0311e941cf8071a419e50e806acc0073804a8488f40e77406f9056eb009643404258c820106f90a0dca74804ab81a2f7fd43a7a106ebc1cf4001d330ff2c192830488499dc0867b06eb01e6a32206dd01e670ba3208041bbf5381b04fa7fb068bc1b771819b9067842e4c8201073eee76a0e81b9eca3a06a371d281065cc1a7d004801922062e81aa8065a83c81a7c0b10b7001cea143fc3d03dc1bb52e4060cc37190e0106ee8ca81a760688819603ff6e567e003073e00081e64003cc1b3d072c43ec1bb9070441c657f1069cc1a350648c52f77655e9064fc192f0d542080553720e8100a873505df81b68003bc3dc1b0d07185fb419fb069bc1bb5181d2606ccc1b2b066dc19396be060ac1dd4902074b81aa92ddf41c39003d81cac0f106ed819fa069b8193c0d3ec19ee064f81e02241bfe06dd819a83b15ba003d5deddf41ca30a02819a7003a41caa0f4063d87efe9cc824119fe5dec28029000ea0f20e7067201c3c7e8068b07a819f6101a286b9672066c819aa0c1ca0 0x400c20758c00dc20b003141a2600206ffc0081b9edc00c4fd07280035c1aee0030659d5e000c91641210021630698c00658d0181a094c19642d6162072b04811d54dc18fc063067f159c506fe019fe062e01d39ca8f74b044cc3ca5b710e810f7432c70b041c23001907304f8f075edae03c10941aba069f019ac7b9075a400c6063fc0101c7a003072ec0081d2700229d7b3001d3178812c144c0193a064e4c13800c7435041bf106cc419ad075d1e99ac44a01ae37b90e8063ad29e5b69d2810f50b10bc072810f8785ee8182262a064f1196dbb61281075b01d600e4065c41c3700306ce800c4cc1a3b003073a06d80081ce73f3016064c84904c02079881bea06ca8197077f)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
