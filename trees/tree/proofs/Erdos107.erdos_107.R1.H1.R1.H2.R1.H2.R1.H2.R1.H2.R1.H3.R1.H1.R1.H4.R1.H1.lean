import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,false),(2493,false)],[(1418,false)],[(3021,false)],[(293,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400e0120098750804012b0fe0987208040126065420804012406541080400f5098210804012c095210804012a065210804012f093210804012d063210804012b053210804012904321080400e300fdcb50400e100fdcb10400bf00edcb50400bd00edcb30400bb00edcb10400b900dcba504010036ea4010000001bc100cba900400b200dcb8504006a00ca9850400ae00dcb750400ac00dcb7304006c00fa87504006a00ea87504006800ea87104006600da87504006400da87304006200da87104006000ba8750407802ea1c4100b00c98600402402e6180100900c97640401c02e5d90100600b8760040101dc0261d90100000003c1074009876204007700da85304007500ba8530402c1cc02a6148100b00c97540402802e1d50100800b8750040181ac02a1d5010040640098754040000007f041840261d4810019002a1944101d00987460406c0261d10101e00a85450407002a150c101f0096544040740259508101b00765400403c0261cd0101700654340405401950c8100000033c100dcb250404c0361c801011100261c90100f000001f040261c88100400a852504000000bf0402a148c10040065426040000005f040195090100000027c1008732504020025484810060075210040100194848100000037c100542130401801cc84810040043214040000008f0400c84081 (cond (Nat.blt j 2) 0x1005e43b6ea601005dc3f2ea601005d43b2ea6010021fd007b08b0261d5201008d03b595201008c83b195201008c037195201008b83ed95201008b036d95201008a832d95201008a0365952010089832595201008902e5952010040b70086527040086e001ff17f09865480401fd1a0087654804017e1f109876380401af1ef09875380401ed098743804017509864380401a609854380401f10c654380401ef0b654380401ed09654380401e00fb97280401be0cb97280401ea0ed87280401e80ec87280401e60dc87280401e40db87280401e20cb87280401e01b30e987280401be1b10d987280401bc1af0c987280401ba1ad0b987280401381ab09876280401a909874280401b1096542804016209854180401ad096541804012b098631804013c09853180401a706543180400d800a8321040081900105a80141e801cc81c10031a10031a50021ab005fc5c8261c860100698371486010069032d48601006883a5486010068036548601005f832548601005f02e548601003166002167005e03fc26148601005d848021d48601005d031948601005c82d948601005c0259486010058819508601005cc260c8601005c4318c8601005bc2d8c8601005b4258c8601005ac254c8601005a4194c86010059c310c8601005942d0c86010058c250c860100584190c8601004fc150c8601 0x1004ffa9d90a4100dbbaa150a4100db36a150a4100daaea150a4100cf3b72cca410079ffb68ca4100797b728ca410078fb6e8ca4100784cd372e8ca4100787fb60ca41006ffb720ca4100cebaa14ca4100ce36a14ca4100cdaea14ca4100587f9d4ca41004fff5d4ca41004f7b5d4ca41004ef71d4ca41004e7add4ca41004df6dd4ca41004d7e9d4ca41004cfa9d4ca41004c769d4ca41004bee9d4ca4100c82a150ca41003bb9d50ca41003b35d50ca41003aadd50ca41003a29d50ca410048fadd4c64100bd2a150c6410038add50c641003829d50c64100b8bf72c864100b83f72e824100afbb72e824100af3b72dc24100aeb72e9c24100ae372e1c241006fbfb5d424100ad3f72d024100acb72e9024100587b69cc24100abbf72c8241006dbfb5c8241006d3b71c8241006cbb6dc8241006c0a9b72dc8241006bbf69c8241006b3b69c8241006abee9c8241006a3ae9c82410069b6e9c824100580a9b6a1482410049f6a0c8241002b69d8c8241002b6dd4c8241002ae9d4c8241009c372dc4241001a9d50c4241009b372c8424100483f9c84241003fbf5c84241003f3b5c84241003ebb1c84241003e371c84241003dbedc84241003d3adc84241003cb6dc84241003c32dc84241003bbe9c84241003b3a9c84241003ab69c84241003a329c842410039ae9c84241005ec3faea601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012a24ee1ca81012998ee1ca8100cda16e90a8100cd216dd0a81009fe1969cac1011da1529cac1011d214e9cac1011ca14e90ac1009f5d4e90ac100ca11ba169d0a8100bbe0e9d0a81011c91959661ca81011c118d9261ca81011b91855261ca81011b10fd8e61ca81011a90f54e61ca81011a10ed0e61ca810119899594e1cac10119190e1cac1008a9d53486c100b89cb69c6810098dd4ec86c1011b0af1d6cc868100889d52886c1011858e548681010fd0d94868100ad9c86e82c100b9214adc2c100ac9c86d02c100c89d6e9c28100af909214a9c2c100a960ca9c2c100ae20869c2c100aa1c86902c100fdc8661c2810089d4c5d02c1010a50d48428100997fb6e62410098cfa3b72e624100f9bf72e9e4100f93b72e9e4100f8bb72e1e4100f83b72d964100efb72e5964100ef3b72dd24100eeb72e9d24100ee372e1d241007a76a194e41006c3b5d50e41009dffb694a41009d7fb294a41009cfb7294a41009c7b6e94a41009bceab72e94a41009bbfb614a41009b3fae14a41009abb6e14a41009a0e8b72e14a4100998eb3faa14a4100990eabf6a14a4100988ea3b6a14a4100980e9bb2a14a41008f8e9372a14a41008f0e8baea14a41008e8e836ea14a410069372994a410068f72194a41006876e194a41005ffaa194a41005f76a194a41005eeea194a41005eff9d94a41 0x1016a372f9cac1011af6979cac1011a72979cac10119ee979cac10119b6179cac1011932179cac10118ae179cac10118169aa179cac10109768f9cac1010f361790ac1010e9682a1790ac100eadd4f90ac1010db2176cac1010d15eaa176cac100dfe1976cac100dfdd976cac100e85d4f6cac10159b2d768ac1010ab21768ac1010a2e1768ac100dce19768ac100fb6e0f68ac100dd5d4f68ac1014eb2eb5cac1014e32e35cac1014db2d75cac100fe72975cac100fdee975cac100fdb2175cac100fd2e175cac100fc94e2a175cac100cf61975cac100ed6e8f5cac100ed6e0f5cac100fa6e9750ac100fa2e1750ac100f994b2a1750ac100cddd4f50ac100de5db6dca81014b93eb2f61ca81014b0e968f61ca8100ef2176d0a8100eea175d0a8100ee13faa172cac100c8e1972cac100c9dd4f2cac100bfe19728ac100bfdd9728ac100c85d4f28ac100eb13caa171cac100bde1971cac100ea2172e8a8100e9a172dca8100e99d72dca8100e8a1729ca81013ba5721ca81013b19721ca81013a95321ca8100dea172d0a8100de2171d0a8100b8e196e8ac100aa9d52e8ac100b95d4ee8ac100dc12daa16dcac100aee196dcac100db12caa16d0ac100af5d4ed0ac100aca1ae9ca8100d9a16e9ca8101290d9216e5ca81012c256e1ca81012b996e1ca81012b252e1ca81012a952e1ca81) (cond (Nat.blt j 6) 0x1014df27b6e281014d727b6a281014c767b2a281014cee7b2a281014b767aea281014b727aea281014b5acb2e76a2c1014a7276ea28101abb72ff9ec101ab372fe9ec101aab72fa9ec101aa32e769ec101a9b2e369ec101a932f6e9e8101a8b72f9dac101a832f6a1a81019fb2f69da81018c19f32f61da81018bb2761da8101a92a3f5d681018f767a1d681019d32db696c1019cb2e75d6c1019c32db5d6c101286e1b5d6c1011fea1b5d6c1019ab2f69d681018bb1b65d681018b72761d681018aee761d681018a71b61d6810189edb61d681018965b61d681011be1b2e96810199aa32dd681011ae1b2dd681017f65b21d6810119ea1add6c1011961ae9d681017de5ae1d681018eaa17dd2c1018e2a17b52c1018daa17ad2c1018a372f9d2c1018caa179d2c1018932df692c10188b2eb5d2c1018832e35d2c1018aaa175d2c1018a2a16dd2c100fd5d9368ec1012ae5361ce8100fc9d532cec100fc1d5328ec1012965321ce810108e196e8ec100fa9d52e8ec1011fe56e1ce81011f652e1ce81017d21529cec1011e57b59661ce81011dd7ad9261ce81011d57a55261ce8101297297b4ac10128ee97b4ac10128b217b4ac101282e17b4ac1011f9792a17b4ac1011ef697acac1011e7297acac1011dee97acac1011db617acac1011d3217acac1011c96e2a17acac1010e6e0fa8ac1 0x100eda75043fb5ca012cde8029c84410fb68842416bf6b74b43665e8018bc0368c941266b95da3b059e80634667415d9bf09d0c6c3f2e5201215ad4e4029cc94100a7525043fb5d601cbaed7b0652e9ce8196ba75a059e96f52a406b36ab7a533a42e33c5bc0ba864804eacd9c2590c201016ec3ee58e010fcb96804cef2e7b5ec16a952c0003f2e4810740be2dbb89915f4833252a6a3003fb2a2010fecb28043fb2da010fecb88043fb2e6012703e80b86e623e24557732c0d9f41b949003b61d41015d468998c6155af2bfb5e810f7463002d0ea2e72a1a816323fb0003ee590157056617d2d8f91ac053d0b03e60feda980498539daf5ac41d43f2a0e010fca868043f2a5a014e63f43a80f20653208059c0259482010b6520804035d514143642e46237cb6ca75a043ee14e010fb96480403eea101da9643906ebfb5e816374645723f4623ed42109075d084241ca7ed4b042e9d0a0101cbb72ffaac101cb372fb6ac1019df73aea68101687727fa2c1015ffb27f62c1015efb67ee2c1015e7b67ea2c1015e7b27ea2c1015df27fb6281015dee7fb6281015c767fb2281015cee7fb2281015afa7f72281015b727fae281015af27f6e28101597a7f2e2810158fa7f6a2810159ee7f2a281014ffa7eea2810158f2e7b62c1014ff727ae2c101b9372faa2c1014ef727aa2c1014ef6e7aa2c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x172113696cb75a043f25920126e7355626704f2721120121ba7ed4b04fc406f74b4482a96b96817a8284c88926e26806e0cb85480418ca0c02e595816f907d3e201bd1b841f49ac1ac281c98f941f81b86f5be8285864fd4fc49a5c8832d90a0172f254e950e9cac12abb6da54a057836bf9d68100182266c66a6667233ea07c1b83be3e006185355bdc32e14e013ef55bcbfda8a06db6a0e81b6d853a076179d2c12ade74210907f90842413e1da7fe4b0406e66375fa6b47018386ec6ea2391bfb6da75a05be4288029d4cc100a754505488ee0f98029c84c1eda53290432e54e01076b96da5b046901c4036909410cb96380432e592010cb6218056b8ef08c002d8c9016f6527b6d543a0476e1a74210907a908424166eb87da4b0761fa92c1660cbfed8a04062ab54da2b061535cac10cb5438072ff61681cbfed5a0763fa9e81d54ea2b04b019e1fcdfc4e98ea99a18a17c432e55201b9da76a05bb9da75a051f55ed3d4eed1b65d72b05afd35e76b900cb764072ffb5a813accbfea7a06d3594e81fea210907597a8ac1019b5a803fb6e6010fedb88043fb6d6015c4903fb6a2010fcb9380560fcb95804186e76a1a812c956c00d732504035d4941b94d73b06e575cec1b96d75b05ab9a999e97c6d4f5cac13604e00fcb538055dc58406bf6bd33643c33e0fcb8680549c48c063d 0x10be0e20e34a30e4018e8ac867b196b542a0480fdb538076d79d2c1db5ea4b042f43bd1f11e87166011ce152dcac16a60fdb858041d005a400ba530047edba74905d53a742a050869c2c10b553ba42a076eb9d2c1004ee5ae9d28146e0e20e353b742a076dfa92c1003f6dd60100db72605084036e894101d8169cd8c03b6dd41edb2109043f6dc60100b72110400606f25b696c13a7eda542907697b52c177217101da59d003b6e9c16d4947bdba54ac7c53d55acacc3fadd60100edb77059858e53ad01233c18b876c76a503258860130ae3b6e58a4112577843b6e9c2414344a400532030475a9071db6e75b065ae952810fdb6480432590e01643b72b0402ddd8ac652e14e810633661a200ac42c4707fdb9e75b04ab9681dd4043342567c30066063c63adb9ea7b043f6e52010fdb96804473a2a7c96d75b043d08f1d9d68055fa0643208045e4a9da019f90b0f899d43f6e1a011b6e3a9ec1109f95f1da4067b4eb7a277a4296ab67257bc9da86a04029d95413f9c9da76a0578804ed0fedb48042b43fb6da010fedb78042a82a42a0277b7797777730e942a4284221ae0ac06806b6a40af5743f40a05be01c99aed88c02dd494100b76250424e1386ac04e60feda38043fb69e010a6cbfedaa04d85894ce4cb432ea0e010cba8680432e9ca015f04ec1ea0ee0fed748072ffb5e81) (cond (Nat.blt j 10) 0x40060881cdcb42ec3d42c9bd46b1acc1c9794aad6bc3fb712010734fc3740ef065cc1823060d42f5200543270419742cca4a0e312800c9644054d89908e83250c601523060d054ef96ba72a0713614e81dbafe7b04ed1ba807e81396fddbfea7a043ac5e3136e0e813a700db02e018331266646fc06d01c842bd6cc9f418b713b553ccdad70c6421804183163c63a543b72b071b615281c6db54a04eaf6ff9d6816e001ef93adfc8b9c19620ac0a06e36a1061a1bec2a56b49dc19257670b319fe12fc1b84bdbcc0369c841c6db85a04380bdd2c44c836d50e014ee13b7f9c6d543a04033e7ff00fdba50460d3865add0a8106b0731aa1334be004804c41b81c25ae90a81fdba709041a806f007e5a226c3387f94e8009543005873b0608818a50feb9680449c3fae1a0100eb9450538803b6e1c1eb4210905fac02d0c941c6db43a0430f51260f4dbfa74a0436bd4ad012d9ef4ac8cb9fbddc92c849c4952c12b91c6d853a043d0df43cc06ed00e754504dfc3c03c5dbf61ff92c1db7fe4b0403f6e14100b874305cf4007bdb9fe7b0578c00fedc9805aec1a428d5b48ddcc55cc8e54f43fb71a010670639018e27ed72c7287260ba543805f892cd2a432e50e01063fc1841a41c1c16b6a0605061b85d01e83c41f88981e36e79d2c14ad5613715b75a35eb7b80bf7b4c6da75a071b6a0e81 0x4187e29e8403a9c8410f15706e800ea42505fc4490700ed9850403b6e1410fed858043fb65a010a91e600db96005580187d0ae01ea15bc18760ea1b236b063810b47802ec182b062806f55d4187c1b80f237d1a7327001dd4a86dc036e18015730fed86804187d42a0b8015cc6c419e212c062f003fb6d8149de3fae9d2410a953f5655af00e7425044b03cce5720e11c19a27e413053c061d43c7dd0842410a595ba42a054d3ae7dd2c10eb9638041861c9eb85a055a42a418744210af015b01a0015080c1175c6da54a07276952810c64208043250c20153f436520a04490012f061d8ed41945a0fe49ec0060fdec1dcc182d53a06184cc0ec81873062ac03fb6d0100db97704e062fc4e402dd4cc100b7545053c13a1c808d002dc84c1edb5329043abfac84241c96db5b0439403ad09412bf063c59959e42b369fad2c152cb74210904183c62f7ab67f123061a8ea5913c3bd26f0018750fedca8057cc28c291cf57d4aec7f44a58d4900dba7504552c3a4060cc1865c6db75a052f55bfb6e8824100a720104077a7aa771378c9db76a0402dd954101fddfe1ddc1e81edcd438c3f579cac4a0ba6bb6fd1b3241937060c1e9ddb86852ec3cc3fb25b5cec1c9db86a0459dcb5cad7d41838dbfea8a043f43e5ba93b86983f0dd0254c82010feb638059c94b003b6d9c1060e869313594e81)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10fec75805f855843f721a0139fd9ab837eedc9ea7b0443c05b63a21ec060a58f996e9ca8103723a9ec156942d301920dcea75a05cc800639018b27ef0075421043fadd20117c00eba7505d2e9ca8156b1ffeba2109040060ec1877509dc8eb7b043f72520153f4230fdc5480418f5dceb75a05c9400a812a0b967a0a700fecb6041ecc0679418be060d5ff9ff0ab08bc36abdb9e76b0419392b01aa0de9807fc065edfe818bc06807930494b064e02a8abdae59cccfc6a9a9c0062d418a306088197800e7525045f019362ad67147517dc96da3b047c9ef1ee1ed990638c9a7276e9e811a877500dba23046994e9bf82a818e71a3c4db93a04ff55bd5d418e27f00c93208056d88af27594e8122e00187a07b7c1c02b43f83fd6a108019ff063e418b1062bc18e106f00edb73044f1cf403fadd4177e6e053a6bc77a2344b817933416b3322300fec9680459803b6e84143c6850639418bf3fec64d73b047b43fb192013b00ab2680ae76ec6eb85a0419c40168019f7161063c44d5de1cd96a82285a029d6f02a007b83f7062e169d2c4cac79518cbf55fc18a637b063c15dd5d614edcac1853d72b05e9de9480b5303e091741ee1e06ef3ab53f060e5fd418651e600db9620418755b61eaa74310904b0c631080418a700ed957042cf5539cac100182b577063a04b1dbd2a4c8dcb4fbc18b0 0x4c984065bd8d828773aa1a815f706288186365ca72a04d0018fb06590039d89413fc5243bc07465ad819e90777664b868c9819792dae818607d7d13f294edcac1dceba8a0403294c010fdc828043f714e0100c8521077179cac100193d0a56ae067841bc1c01c5be8182c06e0682fa00ea7220430619cdac2c81af72badec1400064e92b4196e06562b063ec03fa9d412f66aa63c27a63406aac19b36fc00eba770403fae9417a6060c873ae3e0edc9659053ec7c83062b58951a4193e26e26f62d1b813a117bcbf4192e269c9da75a049a49bc06a5066b87b04e84e256e9ca81278064ad2a37279d6c1065b9de40064c418fe6f46a2066d418dcc9c2ed00ca730043f71ce012ec62a064cdaa128819636ba066a41d1e00cb94204032e580143023496ca75a050d4bb403721c4100dcb7105a9fb729d2416a067e00b9741057fe5b2e96810cba848048a41a296b3eba5329043f6ea20194ca53a065b294e81064f01932843a72b0618e9cac109843180432e18e01635061ce192dcac11e5bf9d6810f96428065b295281eba542906e979d2c1064808c0073e13f061b818ff5e6001938063911a4192a667065e8800a7203048d1ff9fe3b728824106694e8d594dac3f71d6010fdc9680773ae9e811f84d5f806198419740fdca9805bc03fb2a60100edca705aa818f306298186a060c50c819b0) (cond (Nat.blt j 14) 0x106900cb75604e12066b2e54003725881404d03e01805a14c9100ec95505163b33b067e018b72fa6b1066c858c1829064cccb4606793153a8ac1239b54ea2b051d9eb85a0773fad68106003e90842412ff065b432dd0a01b87ea4b07adfe92c1dcfeb8a040069b03850d25b71d68113b0018e3064d948819e36b264ad92c0372592011252d48f27add681c9ea75a0419e80629cba9a85fe5894037215010dc543805532dca81066c4bccbcb21fa92c1064fc0065d5be01a2b0ba0bb7664018aa4362e6eca21090418af5f55f300cb766043fb21a01063906064ac03721901c8eba7a0418bc0e465cb72a05972e8a816b97fb00196d062881a303f4064a818a8068e818a02be0ba3773faa2815fffba210904bf018b7626b65ea2b0773ae1a81dcfeb6a07ae3e9ec101ba41af3067b019ea0679019e2067809ad9f59ec1ae006af99cc80dc9538047ac9674063d18e1fb1b91bb8cee572e0a8167f00b821304929fb1d999891f16f8182e0dc86480773eea28100196e0ba6e3067d8295cc4290806bb419e6066f819bc066e99dc1aba06ae19b40255084100a821304790250c420166c063b18c3b72886417e36bb6e55bb3320a46770ca86480432e1920173d639473281827002cdaf019ef07d07e07f7283d4ab72b9cac13e10af08186d075065c019230639d6dc2902800065a54a1ae819ed07b 0x1068dc4062b1eb12e9086dc2c16f9fe7420905ac94f8085cb74a05a907e1da1c8818b0ca7eb4b05abc9b00066e95f01a3d6fa4437214e016a506567f72b00dc985042c5de01aab13a7e648ce819e813b0b006215a80206488cb81ec5f80579068e889dddc1aaa139060fdcd418710ec1631ef069896c56ad5ed1965b7296810fd964804006bfc19eb57a009854605dcc1aa61351367e10ab062d4187f4ad0bfa21b70b05cf018f05b65bc0dca538043fb20e010fec848042d60f28868184ca53a04260c42010fd431520b04056c068b5ba9da81a7d12c7b858432c12d0a206088519906ab101c19705034fc4f723f9ec1062ac18e76a75af0b601da01a7b12a12b7b60a056a068adba1400cba8604ca5ffc03214c010fec53805408196b06a9cb16b3402f76e2067ec80760bb063896c018840b16a6530fb42109046ffa9fed2c16e80068ffae9c2416e62731a40cba42807aebdd2c1016c53ed3fcc948b8c919fdb8c1eae9ff92c101184fed6a403fa1d41062e0053b067f1ae456eb0720db53d068901833060bdc0638d9dc1d82986014e819fb4ea2ee12b0608000cba548042fcbd18068854e807393ef67d77d2f7439015eaebf9d681062c4006784dfb17a9ca810fc066c00066b418f31277300698c3c83cddf81b81a0bf818e80638818e0681a7046e436434065a99067954c819f36e2630)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x106bd803b2e9c15dda82d8df41b3660eb0182c4ec77443617437c4fc648902f65b69d68107400eda73044fc196662862a6e2a53cb2b0439e53694e81064901aaf1751802150901069f046ed37b06a00eb72105ca09808f9beb71fad2c10018ee7ee06473c6f62255a2001a6e06eb01be40085421069531cac10098425065b69528116e096421805e8a1929cac1066fc065206b9475bc069f5ce910a636d06c98837c7fc4bc404064e0262007a0a4069c419e0738001b626113ffb29d24173eecafe7b0419351fa577396e41a7a7370a3ecafb7b04193e6f436816006afded819e606aedda0e98acc1ae743e5f800a8743041b697ed06b8003fb2d4136706c83fb2e1e413757f54b573d1ba1204e56c3fb652011ec6ba6e600dc942065b6e9681062f03f1213d96da53a041a66069e01a6ea54b72b044f44f84fc37218e0177386ca54a0419b0001a3a3f72803fb718100fedc4043b29ca016b400feca505fbd2b52ac5068f16a44ac1a6a07a0a97397271e15ab0e00733cda41a7295ca72a041a2bd9ea75a041883f019ab0648c1bc187f5ebd9eb75a043c4192e6e201bfc3b03ac196c0019ff1797a206ad4590595fc1fb83802e81cc3068ddbf85a4372a1a017f36bf064ec7dc192b1f90f65bd0ea0e9065a807a006acc58858dfb82e16881a6372006c68d89721ab0706699bf81a73 0x1165329068c9dd84060881d01b3727494cb82a052b45804f4192b6fb0028c1f0182406cb41ec3070b81b2706c941aff06bf5ee1e901bfb7ae7a01633271650f0068c3b6e50a4106494ed41b347614ab065944ed6c400a107a0780c1ab777e09d807a4ed0186e4be001af20a00780794c19ab064ec5d9bdc284007f078060801a3007706c941b2962206b8dec9e80fc0bf41b314a8061b019d600dca860420a7001aad06aa8906ad40295090107c07506c99ff41a2d07406c897fc1ae07af3ed2fa06cb9294191306ca14394bc8dc2a11a5506a77d0e93b006da41acefc183f4ff0f0483fa9d60100eda7704197d1019792803b71c410fa00dc72605bcc1bbf017e81abb5dc80eba972dd28151cec9cc9c5df49c8006a8c1d41b81aff7f6068981b41afb5f806ae5ea0f98bcc1b2747e74c06c84d1d4a08c0284195dd8388ea0680ea41b620643b800b85230402d4c84106281df9dc819fa5e60f400edc7304193100fec750694f1cac1065bd8cd1306801aba001a7f06b841a6d066cc1bc1a01af97f00688019c1af55f206acde88f80bb41b214785c677a43c06bedd73272e00b72030499419292676e56e92696214fd0eca848043b2a1a017089d68450780ed2622681c192b773209a41ab606a905f0d001a7b069e41ac1901af57ec067f018c1af15ee06abddf8ef0ba41afd4744c03b72841) (cond (Nat.blt j 18) 0x41ae93d9c01b3766e06cbcb8819e87660edc7580419f100ba722050e01bb400ba75205e9419637ed00cba25076e884241069b55fc95f996cba4a07236e9e81ba42109043b72160106bea1531cac10043f7c9db75a043b725a010030709400000fc1002ec2001ab806cb02cc2c81b660a8610a56067cc19ed06ded584f06bc18f41afe7ed17434b7bf064dc506d2b1067941823065d4acc196373513a671feba429048ac78e572e928177512c0d95438049c82d4006ad01b28067e81ae6247064cc1a3d2c1aec63906be9eed0902d82bd44819e906ddd4f5fa45c01b620a40679d4ec1a7116e575067bc01c840414240ad3e11dcf9d80fb01abb1351291af270464d9ec85a0569c4b02c89ac03fb21412cd87fa1c42410dc8718041ae912b002c02a4e3019e306dc54dc506b998cc1af47e316a56f0679419e9241a4193b26b7f90ad95cb72a041ab5001aac0c1ae463106bc82b829cc2819e106dbd4d55b419e73fd0054322041af96321303e47ee76a062e87fd8804b4006aa81afe0ac0a506cd8a2019bf06db54c41a673ae3fb06784ef11c95ac19bd06794291eddad41a39067f89b0036e1981067e44f41a6200dc86607b23e9ec1067cc4e5c7f20659019327220cba758044e767b21a81064907e41dc1af1d8eba7a057dc00a507e060981b2f06cc41f41b2906c841aff06bf5ee81bfd7b0 0x41b304e2002b81c276eb06eb0187b7d2e4806175a84183524bbd106dc214f68ac166cc9ed85a07b63e9ec1002a81c296e706ea018776d2d41b6600854350529802e14c814e300cb87505a589060d19e8182efeda20907fb6902412e6b5da74a041b761c1b665252d2dd41b9b5d742a07b5fe92c1001b6b0a1061b924ac528060f0182446f53ba72a04db91f43b6d4e010edb96806d769ca814ac2356bc06cfc1ba32c1abe060d81b6f190feda70907fb69d2413e956fb5da42a04be7b6bdd2c10018fd77b67decbfdab055a3f50842415682b766d060dc6d72ffaa281ea7fd4b0400731018623b1066991b05ecbfa8b0462b30638f27b5d6815b8067a1da000705e15ab070a018eb001bc183e066891a17e81a2a7665e0cbeda8a04eb018bfb9da54a04006a06cd81b01b3439343200cb754041b2743c0686a806da418a4fedb52907fb6dd241edbfa7b040372e44117d065b81a324f206089fa91d836e14e0100db85005a93b6fea2c106da818333a294ba72a0440bac9d854a041ca00c942180407f963506cc8afc006ca5f190959f01b3d060b03b6dca0164187706c8036e54e0195db72a047d03b654e01068994f01bb4001af2681bbf67706ce0bac1a2306884183d3118c77b1286a0fedfba7a055c83b6e9e010fe964807fb6c864196ed75a05bc004944250edb758050fedba09056940)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x540ed9648059857f5afc19e333e07051501cd81bf7068901c7866a06ce93b81a3067606ffdbb1ce14a0006f881c240bf4be73506fd818e5062f41d34061353a42b91f81bb40ad0a95230782ee06b9c606ce424ed0726eb07b52753b737068bc1bfe003dc1c76081a2e06ff5cd9063c63e7b807201b9ee369d6810edb86804006ef5cc01bf10ba7084b94e4062e01d2f4790a906ebc2a01cc19240b5060d87072cd0eccee16e9d28106f903b214e0152406dc889c2062c018a41240698802255f6dfe92c1524634ecfdb8a04cbc006e901bf906edc3b5ca81beb0b4583f2dca014b24bd062c41d284720a206ea02841b01ab7071941abb071ac18fd2e20ae00b73250418b806edc18818a8781b6000db871041806067e41bf072964cb73a043b25920162f5eb066c4cb215368ec1c6ed85a0400e500ba7260402e90941181ab20718818f4301d13b850ec95380432550e01628062aa56e9d281701bb24f54f306d8400bd06af43b6e160106aa76e3e9ec106ab02e89cd3945c9edb5a04bf7b3f6d681287f41badda42109053b53bc1b3b001b7106e8c2dc1ab70b606aa09bd3841c7747f06f4f4070e13883b2dca012b27b69e812f823f6884241b8fda7a07b3f6a2817bb3ee168106c883b150e0187cba4a047cc1b3206e8d39004bd4e94e506e881b314e3001bbb0af06380a94a2d3a13901ba1 0x40160162070a81ac1cb977f07180192f101caa065ec3ec3cc4981a6906cb4be97b418fd0709036e592017850fc7a013e46c0fe0719dbf819bcfed874904192f06f851f84843f86dc3fc1d7e120004fc1a0032e9d0177b070f0192b597a43855073841b2d063e43ae14e0153a115a1e5ee695b0bd5df01d7506ffc1c630cb9218043a81b7d063d41c2e0e50ef0e10e24aa630b9da42a04ee838c0777070e018f55e5063072bc1afb061dc1927063fc1c286ab0eb060c41af500fd87504406ff43ae54e016a30988c7b97c01dd8d406a8060b81af20e81cb6ea5ef001b346a7060e5b9ee729d6815ff15a803ae5920143c773ebfca8a041c39069981b74063b01c256250be063d329ff52c1001be913106cbd7eda881834060a0035c84c1fed21090403b5094106ba42ffb2bf5ec16200fecb48058817f81bfe063941b6d068fc1c32070b9daed3214e815f8772636001ca956d67b535001c3306fcc1b27070d449dd981c2700a7505056bd4c01a33068bc18e73e5064e41ca7407ecbfa7b0436fa6a496cb85a0448cb3672006767620708c2a0032e588100dcb90048364140072859cc3b2e16010ecb968059f5bcc00ff063b19c14a99981e81edf99bf826bc0af075069d81d14e41bf1532234060b81f8006f81e95b742a0418e653006fbc00fc071d57f418e106fa01a2b07089cec03259081) (cond (Nat.blt j 22) 0x41c33072d86b81b3b854b71b041cb7299e49b85d74b050941d7906df5baee975d2c136976c3e60edc86807fb2dc241c85d74b0402e9c0c10b14ef0b4064d36ebdd2c1001ae87a04ed064c8006fec5f01c3017e06bec18f7073d4036e9c4100cba710419fd00cb985041ce90edca9804193b064bc483729d0241067884c419ae0ecba88055901b6f268fecb749072dfb52c1fed410907fb508241a83d41b0418726ba3373b4001c2a17206dc1ebc1c7013907b073a41ce7541b33069cd1067cc18f53ba57b06d841b3d0668c1cf112b06b8c1f4192557a298ac80a2102f7b3f69e816a696ec75a044e9ebc1c7606a9c1bb116a071882dd68ddbc1925005bc1b6d070d841367ac071b4e3b7067c07141fc18f206cf81e01ce606ce84a01e95dd2066801ae006489b980369494157b060b65bb6968176c67a13706489eb16801c73070fc1aa44b506eb80070d01c7806da85b04cdea41c6a2ced019ed1003b2e10107b063b81b3a074073881b361240765736e2065f0d846c839839c1828060a9daa5bb2d681677063fc4d15f5ea41c3c071c12c81aa106eac0070c41c7506d9c5a48063b01b38072073801b34122074571065e8cfc6c04c1e981c67cbeda7a0418838c390182906095d9dab418fd0fec9480403fb2501579070e12b81ba7069f41c6c071a9e96532d4e8112fb53da2b065bb6d681 0x10f686ba54a043e17843ec1c29fdba749053b019a0066a01cb9466535068065e801e60718ca0ff060941cec2c1bf4066ac1cfc06ef41d52801bad0608c1ce406ee419a1301a75077a81b3d06e8403f69d4100fdb7504300db985043d85983cc192650e070901bbe5bc068f15b807ff0738019a7073e01c41bb5065f41a630638c37770ecb868059a8c5ae06491de03c44b8006ef9ff41cbe066941cf606f06ecc197b6aa06bcc1c21065e51072c8192316b6b20f006687b3eea281ba7fd4b040081d7d06ed01beb066881cf306c4770f47226ba062c82941b78001c741bc06ee81bb306fa819a1073c81ac036e9cc106eb81ca7075901a6a068f19d0ff1c81ca8b062c018bc0ac06cc81b760ad664ebafd7b0418230ad7ff5a74e36e95ad77100da863041d645ab065e9a8c037218016aa4ac072a81bf9065c40070d06d41b34064c16901bae066074b9b068e1d07495e069881baa76e1c3ecbfd7b041b710629cde8af03bd6bdfd41cbc006d5fc81cb366b3f60703790629b6e94ca4106cac6832bb5d6810fe963804dec01b16f66f8062998b81b28001cbc1b006cb419291b606d8c1d277ed072b9f06e8c196b070ec1da1065a4a072f81ca207382a108424100d84240516a042ded8f74b043b614e01382545006affb6dc241edbf74b0499818b6001cb41a65c1b7b065841c7a7e5072981963))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x48a81c6722c06ab41c235c56e50630bb4e6061a41d2a06cc57f42941c6d072c42c81d7a0b306addb881d8fc0035d4cc1068801b3e078fed5329043f01d2ec96ed5b04186c3f10e3008981ca5228073c81aa906ffd30ae7c4941ab7075d82bd4078b01b7f06f8cf066ac0369c8814e100dca77041bed06f9d7b0c070843b2dd6010650ecb848041af3069f4032e9cc1cbafd7b041835065f43d9cd41d20073c81cc1c631019f106cd57ec3fa50e011ed5ac00e9644040072c00210c8810749212e94e81060f09a079e5bb2968100d0665e85ec066c81ceb001cb2072a46069ec1bf1141bb562306fb41be91ef0a9075e402e8c941073a41c60854ba3b04182d065ac799812506efc18c18b9064ec58c3b215201164001c731f407c075901f41aa1078ec1d34074b019e50789819bb372066f41c3d06cd41a2d6a4067a4dd0dd419ad7e706df4006fb01aa4063a84883081d2b066b019684f142f001cac06fac18ef063a44841827073c81aa300ba8620403b6e1010638c9081ce2066a419655fb1e7001cb9238062f81a723b50a0068b8032e9d41fecba79041b38062e01be20a50a60ecb5480419fd853ba2b043f402e950810ed82180418be71be01c2c1b55e4060a81cf1007a01d7d06f841d7306fe019c19af0609c1d20073a01e41bbd06694f3848c02619081060a01cef1018be062e818bc 0x403729c4194ca73a040272068e41ca200edc7405206bc81e24536064383070d819ec2c1a2a07199fc8036e9d0124027106fa01968edfb76a041c7065dba2a04565da72a041a25edafb7b043b6a1a01001d2326b674070f8ee48cc0268074849a81a2f071e0906ba54b5b072c468019e31d10dba868041c69075b41a20edfb86a041b7f070cee3e9d681001c7b073f49981c7d068ac1cad14afedba79048d11a01a68070c05ec7f9099976dca812c1c64075a3b7e9da8106de9888026206b8c1c3906d381d320c03b6dd0106ee01c28064d819bc16e009801cf806b841c3706b0c03b5c901131130001c73073d4907588a072941d2e06afd76f7070d41a41d402e1944106298506cb1b9b2ebb4ac1061c50fc19af22a070ac5a460708c18fd0f617200eda2506532dce810f3001cf1073a01ae8626067c19888b818419ac94cba3a0727ae1a810f1008d82071f41d2606adcf6ef070b41841ae506db41b6b22406ff419b1163064ac5881bad0709419b9067b5afd88c0073f41dfb23523306ad8e6ee070b01801b01ae427c067e818720e4074cc1c284ef06ce98982b802615101071d4906ab41b7d6bd068fc03fb5d4106ea81ba006cb81928064817af25b9d6c10edb848044f83b7252010eb00ba8420433f962809843080419d2e01c6d00186a074ac1d33074c4186c0e91f76a50eb001ca9) (cond (Nat.blt j 26) 0x528d2881ea54a50ab562073dd298706ccfb7eea281101cf80ca5438041a6fba5f74b041da7534015fc8b01ef296d854a04ccc0075e81d2f2b0075f0ac9b07107688867816106e068ac18252af6a3078a44a41ab7068dc9a802e5d0c1079f836ea12010728c2841b31136077f84dc1c27065fc18ed076b80372e841473436477076cd1e42894e41cee067478076a51e8c821b70b04bd49943903b618e010fe86db54a041ced5a300aacaa54075ec18e8076a41a7813a071f81bb80708819a206fe19079ac1c6e11ea89c527dfc830ec9438041ec1a79662076c078c18e9001d71074e81d262a90729ca9d2075e41c70071c818e60769c1a760708019a0071b1713806ed81c7c079a403ee1d417a726e3dc7ef1e72a353806706abffb6d0241069881e2aed8fb7b043ec19b300eda71041cc1c3e064b81b2612b077cc4b0197406fc802e1494100b832107fb6cca41189fd18729f6d2c1dcafb7b041a61537075c81a39073841bb5076981da4062fd1a253214e81a53d72b0419711327ab268001c7b073e14b44b01c70062e81d7b068e0d858d72536cec1065bd2f41da01acecfea8a041bb0072f01a34075b54c8dd01a3c375009e0595da72a050e01d3b27642f001d2f072bc9d89e01bef065bc1981c31197068f41cbf1419f3067ac1c3bdbae72b04d1dbf41a2e62a537301a01bac2c1d7b 0x162a46806acc1d33078e81a770709c1b231736e177a06ddc1e3d061a41abf06dfd1a83b21920106a881c6a071b08e09f9e940141ea400407aac00c1cfd00b8655040076b81d632e42e606306d9c5b01e3416d06dc4294307cac1e24077f01df80f106ad41ef606aad0f11881aad074b4ac41c2506bf4197d19dd01ab94640ed8648041ba0069f0f071a00075841df02e42e2075f028c1b6516a078c85ac1ea42d8f893315750729c1aeb06b9ffb6c8241071e9c74ac819787e2141db3074a81cf1065f019f6c9ed76a04813f073881d036eb072d50c01e672b90dba758041d3006fe048c1de517b063c80069dc1cc1d5cf40072f4af41974078d818fc16e076f41bec072c81aac065e819f4069e8a94aacac01981e6273c77a060984d07f819ec2ba56f082c0af11f8181f06a815d81db1069e01d2006fd01de50778c18fe0612a9065c9fb00072f01d3956e063ec1dbc16d072c41a79065e419733a2676065c53fc7dc7b818fd22b077901bf3073fc1a77076c15d4edc1a7fda7fb4b04007698af0ae98d81e336a2068d419e300ed764041cbb078076ac5a9ab01dcae0182e001d3707690ae0ae81e41b3b160078a05841a3f070c419a9063076a818f7169076e01cad076069d4c41a801a330722c182d00edc94042a8ad91f5aa91801e304a24a1130271076cc3b658e01076f01abd201a6d)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41cfa619069a03b71da01062078c822a44ee062dc193f0ff001de5078e4198cac188cb41dfd07cf4a073f148c1cf807ab01d3d07af018a8061078c4f062a92b21936cac1735073f55581a631a9073fc1d3a00ed86404b074ac3fedb87904b8d7b439c3ec1b2d064ecbe4c840062064062994074cc02d9494100db625049a9900db825049a8781972e0a81581d27001e3065d7cc90c881cf3077d13e81cef07a8c1d3407acc187f601e281818a13c1d2e078a81d321c1c7b67b067f4af499c1a2123b26859932e0e812790edc6480727b61a81765c65d72b046e81d224402ff06aa04074a49d418a6001e2a4c1ced481e22074b81ead061e41e7d4f4077b82181aa70c1d287b90629402fd481e296c188da802fc075c41aa5064d41d260ecb948072fb61a812ad066f49d4007894bdc1db145448e2e7073808f01ce8341dfd077a5c881cea0edca780772884241068c01ce24ed074941ea4061d08ec7dc032e19010748080c9806bc6c11801cf800ec7640461a51098000788092f22f40748839403725941073887077e53a41de306ef09b818fcb65da2b0719768ac1401cf31abecfdb6a0401c407698a2ef1ef2bd072d88948c82da532e0e811a7066cc9a40074908074d01dbd070901bfc6ac6e2061c8186a073dc1a760032ea1c1f31078a81e2207881de01abb07bf81efc06ac5198183d 0x10a907694db81e3e077c41db5075f81801b2506c9dcedd8c1eb806fe4182c341e720728451c1ce5101828cb8ed7b072fb5da8106bd41d76002881da20a0101d26076c8a079bc1c7e00d7655041e3a701b2173707ad01bf53b923eecfd76a053b41d6b0028c1fc1f4da01f3d1c02590d81076b81e37641afe7f4079ac1b3a0964318041cfb0963108041e41de806bf8d73a068f01a30063a03e81d6f2ea06bb9ea41b74703b6d8e0163b821a040077e41f41e4d801dfa36207707a078c9406be5cbc1eac06fb4ec41d72060801de506bedcddfa01d701c1daf104cdbd41a39233073f48d08a819adc9ea86a047efb2ff62c123413c0661e57ea001d81e81d01df607789106be03ae152010d9a41d6e078b81af572b07aa01be97fc7337e4077941f334fb243a9bb9fa01af90729ca06db41b6b30e09ec41a35068a418e13c1d6834b001d0cf41c81e2d3c1af472a07a9c1be83ac075b5fec1cb4073e1f988c5fdc0077073076ec1df133a07133c38029d8941078ac1af272807a941bec00ca76004d06f941dbd06bcdcbc1eab0db8548041de007cb81c2a06ed00361cc0107bc0037214c16ea062e84a01d61065a2532a0e810b806afd4e53d81af1341c7f7f10065324041b6406d881cacb65d73b05054c8281067f83b6d920109641080592e08681001de706432f32d074f41dff738074801cfe) (cond (Nat.blt j 30) 0x107bb81eec07ba80150c4010689992e14e817760ecb648043ac19780628c1ce206ee8ac818b22b7064c0ae4ae818f02bb068b000700693e406e0ff060077375078074c4307ba81ee80688ddd1fcc3b6e5201060e8006706e07007106c0fd06d6da0f73e2781d81d2f065d5fc81d3906ae4dd4c067954365401ebc101e2307ecc1b7b07bc01eb4842a70b05cbd981036907eb6da42a0406c3e81a41a91362341eb909ee040140704c1a41bad06efc1bb153a53c316520a056a01e66001a81a0184ef0ee9840500edc62041bc1d3206ac8db81c2c661074a0196e06a983190c6010cb6438041d6e7b307507607701706606440ee1d50188c0630f3341b3fb5d0a41066e81d24065a81d2e06a881aaa4605fb0fec6380593214e8100cb632041eba07218cde5ae14e8107ab41bd8ee10a810084213041ea306da81df296b854a052841ac019b51a2070e43af36006df9bb418c1d2606a98d881c202743637a8077c01b6807a85bf58b89d4cdc00db7370060e206ef00141bb700606ba001c2fc1bbd007078a80218073c401d71a50080bb0759c02513a507c009401cef0083c1bee00707bcc0182e0032ea10100537d2ee3b71e810070b83380060b77790050b623f0040b500b8534040081e23004081b320060ab075a40141efc005079c80141e6100407eb801029888000c19ad00206cd000a5 0x10040c1c8258c82010031380a706b00318a06b00360bf000d740010196a0040a6066ac0101f019fa0032419fb002077cc18bf00312906c0639800c1b054c00c1ee400207bfc00c1ec1ba900207f800081e2f00607b0771282848818c19c1d200668018a509b2ee064f81ae4066901da843c2e1001cc507a241d81dc49c1881984841c41801cff065fc81c3b2d8e0100b86300418a236207b9002e58c815b4690e0290af41d7e076902941ab40a7001c448c1d81d4fa03f5e062141c8282b)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1418 : CC8.value h 1418 = h 5 8 10 := CC8.value_turn h 5 8 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418, v2493]
      cases h 5 8 10 <;> cases h 9 11 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418]
      cases h 5 8 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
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
