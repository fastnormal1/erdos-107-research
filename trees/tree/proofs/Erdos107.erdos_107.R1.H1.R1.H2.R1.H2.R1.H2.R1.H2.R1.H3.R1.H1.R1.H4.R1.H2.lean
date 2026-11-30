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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,false),(2493,false)],[(1418,false)],[(3021,false)],[(293,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ec00dcb930400e500eba900400e300dba940400e100dba900400bf00cba900400e200dcb850400e000dcb830400be00dcb770400bc00dcb7304007a00fa87504007800ea87504007600ea87304007400da87504007200ba87504007000ba8710400b300c98700400ac00dcb630401c0326180100500b9860040140365d9010040a90098764040000000f042980261d881001fc0372d4c10029c03aa154100294036a15410028c036a14c100284032a14c1001fc032a1441001f402ea1541001ec02ea14c1001e402ea144100f00b9850040341d402a6140100c00d87520402802e1d50100800b87520401802e1d40100406b00a8754040000007f0418c0261d5010019802a1944101f0098746040740261d1010018002a1514101e00a8543040280319510100800b654404018025951010040086540040000005f0401d950010000001bc100ba932040240261cd0100000033c100dcb23040304009872404028000007c100987220401002a149c10000002fc100a8523040000009f04021cc94101b00c53250406402d4c94101700a5325040540214c9410130054327040440150c88100f0054320040500294854101200a5213040400150848100e00542100403c01cc848100d00632120402c8005321204024600532100401c010c848100000037c10052105040000008f0400c84081 0x401fb0dba9480401f90ba9648040087cc01be22009875480401f10dc65480401ef0cb65480401ed0d965480401eb0c965480401e90b96548040086d001e616b09865480401e416c08765480401e50ba96380401681ed09876380401a91eb09875380401bf0ba94380401e7098743804013d09864380401a009854380401b40c654380401b20b654380401b009654380401ba0db97280401b80cb97280401bf0db87280401bd0cb87280401bb1b30e987280401b91b10d987280401b71af0c987280401b51ad0b987280401691ab09875280401a9098742804016409854280401780b6542804017609654280401a10987418040172096541804008d0021740021a20021ba006845e4261c8601003bc261886010078c32cc860100784324c8601006fc260c8601006f4318c8601006ec2d8c8601006e4258c8601006dc310c8601006d42d0c8601006cc250c8601006c4190c8601003fc584261d4201004fc261d0201002d42618c201003e02614c201005844e4261c8201003d026148201004a019508201004cc261c42010049019504201004b026084201005ec30c84201005e42cc84201005dc28c84201005d424c84201005cc18c84201005c410c84201003f003f72c41003e803b72d41003e003b72cc1003d80372e9c1003d00372e941003c80372e8c1003c00372e5c1003b80372e541) (cond (Nat.blt j 3) 0x100e886b76dd4864100e806afe9d4864100df86a7a9d4864100df069f69d4864100de8696e9d4864100de04eae994864100dd84e6e194864100dd04dea1948641004a2dd5086410049a9d50864100bfbb72e824100bf3f72dc24100bebb72dc24100be372e9c241006effb5d424100bd372dd024100acbea1d024100ac3aa1d024100abb6a1d024100ab2ea1d0241006dffb5c8241006d7b71c8241006cffadc8241006c7b6dc8241006bcb8b72dc8241006b7fa9c8241006aff69c8241006a7b69c82410069fb29c824100697ee9c82410068fae9c8241006876e9c8241004b7b5d4824100ac3f72c424100abb72e8424100ab372dc4241009aaea1c4241004d7f9c84241004cff5c84241004c7b5c84241004bf71c84241004b7edc84241004afadc84241004a76dc842410049fe9c8424100497a9c842410048f69c842410048729c84241003fee9c8424100b83f948424100afbb548424100af37148424100aebad48424100ae36d48424100adba948424100ad36948424100acae948424100ac07daa548424100ab89a2a148424100ab02dfdd48424100aa82d79d48424100aa02cf5d48424100a982c71d48424100a902bedd48424100a882b69d48424100a80195d9484241013764210904049d5084241008943faea6010088c3f6ea601008843b6ea601007fc3f2ea601007f43b2ea601 (cond (Nat.blt j 4) 0x519bb72e1e4101193b72e96410118bb72e1641011abfb6a1641011a3b72a1641011990f372ea1641010ebb72d9641009abfb699641009a3b6e99641009990d372e99641010cb72e596410098ffb219641010bbb72dd241010b372e9d241010ab72e1d241010a3b72d52410109b72e952410109372e15241010b3faa15241010abb6a15241010a372a152410109beea1524101093aea152410108b6ea1524100fdbb72e8a41009f7b6e0ca41009fbfb5cca41008a7b5d8ca410089fa9d8ca4100fdaa150ca41007c3dd50ca41007bb9d50ca41007b35d50ca41007aadd50ca41007a29d50ca4100f83b72e864100efbb72dc64100ef372e9c64100eebb72d064100f8baa15064100f836a15064100efaea15064100ff47b7f9d4c64100fec7afe9d4c641006d31d50c641006cadd50c64100eabb72c864100ea372e88641008cffb5c8641008c7b6dc8641008bf729c864100fc3fb54864100fbbfad4864100fb3b6d4864100fabfa94864100fa3f694864100f9bb694864100f93b294864100f8b7294864100f83ee94864100efbae94864100ef36e94864100eeb6e54864100ee37214864100edbae14864100ed0dbbaa14864100ec8db36a14864100ec0daaea14864100eb86e7f9d4864100eb06dff5d4864100ea86d7b5d4864100ea06cf71d4864100e986c7edd4864100e906bfadd48641 0x183ba72a0405a193b872a0403fb83ba52a0405b953b852a0403f783b742a0405b53a7753a82b040574854a72b0405b1572853a72b040570854a52b0405ad37f753a42b0403eb83a742a0403e983a542a04056b563659872a040569561649872a04056753f549872a04056553d639872a04056353b57f539872a040561539439872a04053f57b365653872b04053d643872b0403bba72db1b04057ca52db1b04057a852db1b040578b52da1b040526cb5d71b040574b52d71b040572a52d71b040570952d71b04056e379752d41b04056ca52cb1b04056a852cb1b040568852ba1b040566371752ba1b040564652ba1b040562a52b71b040560852b71b040539329753b41b04053ca52b41b04053a365752b41b040538363752b21b0402f9865a71b0404ee854a71b0405324ec852a71b04053033b752a41b04052e339752a21b04052c52a741a0404bf549871a04037d75db70a040363721ba0b040524521ba0b040472a87b70b0404baa85b70b04037ba72b70b0404fc521b70b0402e5753b10b040375a72b10b040466874a70b0404ae854a70b0404ac852a70b0404f0521a70b0404ee521a40b0402b7753a10b0404a4852a10b0402f3752a10b04047b219870a0404e42ef521740b040278543710b040468216540a0402e7fedb9890402e546cedcb98904046afdcba79040468edcba79040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1c86e75b0404bdb86e75b0404bba86e75b0404b986edb5a0404b786ed75a0404b5b86da5b0406a0cbad75b04067ecb9d75b04067ccb8d75b0406a4ca8d75b0406a2ba8d75b040676cb6d75b0404a6ca6d75b0404a4ba6d75b0404a3c86d75b0404a1b86d75b04047fa86d75b040674a8db75a04047b86db75a040666cbda75a040627c6d875a04062596d875a04047386cba5a040668a8cb75a04046f86cb75a04046d86ca75a0405fb96c875a040469a86b75b04046786ba75a0405f596b875a04063aa85f74b04062edcbe74b040636a85e74b040634a85db4b040628cb5da4b040626cb9d74b040624cb6d74b040622cb5d74b04062aa85d74b0405fecbda64a040626a85cb4b040624a85b74b04043375ec93a04043175eb93a04042f75e963a0405f2cb4d73b04047bc6d873a04042975d963a0400b7c6d953a0400b9b4c653a0404735ed649873a04046fa83e72b04062d3ff753db2b04062b853da2b0406293fb753da2b0405becb3d72b040465b83d72b040463a83d72b0406213f3753d42b0405e35b6cbd872a0405e1c3d872a0405fb853cb2b0405f93eb753cb2b04043783cba2a0405b993c872a04043383cb62a04043183cb52a04042f83ca52a0405ed853ba2b0405eb3bd753ba2b040429a83b72b0405e7a53b72b0405e5853b72b0405e33b5753b42b0403f375ba72a0403ff 0x14724a86a238b20035d954113d0e35f900b6534057859ab25b5d6c1279b4c963a057999baa5b5d6c13e70feda98043d005754fb6afcafed7a04f9adb29d6815f1002981a03f2a1a0113d5716ab6a93e32715f10fb963804dd8012d0ad4f5003fb29a010feca88044c0e995b1799a98ef807a2dcbfeab04077bedfba9a040779dceba9a0405f3dc9fe8b0405efed9fa8b0405efec9fa8b0405edc9fed8a0405e9d9fec8a0405ebb9fec8a0405e3e9fdc8a0405e5c9feb8a0405bfe9fdb8a0405e1c9fdb8a0405bbe9fcb8a0405bdc9fea8a0405b7e9fda8a0405bbb9fca8a0405b3e9fba8a0405b5dc9ed8b0405b5cb9ed8b0405b1dc9ec8b0405afdc9eb8b040736dcbea8b0405abdc9ea8b0405abdb9ea8b0405a7c9edb8a0405a5c9eda8a0405a1d9eca8a0405a3b9eca8a04057dd9eba8a04057dc9eba8a04057d724cb9da8b040722cbdba8a040577c9dba8a0406fedcbfe7b0406fcdcbfa7b0406baca8ed7b0406f8dcbea7b0406f6cb8da7b0406f4dcbe76b040672d9e876a0406f0cb9d76b0406eecbda86a0406eccbda76a0406f4ea8f75b0406f2da8f75b0406f0ba8f75b0404f6da6f75b0404f4ba6f75b0404f3a86f75b0406e8a8fd75a0406bcdcbe75b0406e4da8e75b0406e2ca8e75b0406e0ba8e75b0404e6da6e75b0404e4ca6e75b0404e2ba6e75b0404e1d86e75b0404bf) (cond (Nat.blt j 8) 0x55dfb69d0241072018940215094106289ae74210906e175d2c1d85e74b0432e14a01cbfed8a0406720cb9638042b44df2fb6a68143a01fc18853fdcedce47cbfed7a051c8c80389a803f258e0196cb75a0400fedb7805489363021fad7f13e9cd9cc803b61d41cbaed7b051b03d802e9d5816795d8069b96da5b065ae9d6814b95230feda78040301a03061959d59cd9bd71b75018c4a402e58c8122c2f435cb19a8ee14f8063f6a5206f491af0660790618401d5084115cb1bb1ba97c17b97b1698988183e00d7425058ae52e14e81304904e01a85818dc3f6a520107901980bd001d50c41060ec3fb6e2011b60fcb8680469d7fc68de0fedb98043fb6d6012ed439ed74329050fb6d50ca4163b0fcb548046e01803f2e520100fcb94043f2e4e010fcb96804032e55810fc943806e5b5d6c1b96d74b0403259501009653405ab8e0feda8807276a1a8113e536863a72b0727699281543a72b0402e18c81643a72b06e76952810fcb638058ad1d479e1929cac193ba52a042d9086016e65bc003fb5d6013aa3b24a417a12c93b852a042ea192010feda6805b84acd4fd6dc2e990e01a64d72b0425908601017ccd0bb0a30ef1b976612500ed855057b51417d0a99af95c16caa5354ac10b942180405ef2a90fedca80550fedc98043fb2ca010fecb48043fb2da010fecb98047fc2c4036a1dc1 (cond (Nat.blt j 9) 0x177473a00643020550a9c6c15f047edba710904aec07ee7f04fadb8ea7b07b6e1d24100b8630053f5ca43efa9d0ca4100ba723058b65ae9d281c9da76a0432590e0101bfc18a63af0fedb38043fb6d2010fedb68042bc2fc3856c02b82a83f49a89d01e818f80be2cc29f91f89ef0eb93e948038cea9bf84911482a15e140ec0680096526049d4258842010eeb9da84a0588e10e9cac10ee0984308041b91ac287b69c424122e862a71b06cf618a8101ccc187a3a307100954350402615181063b42b89a43c9a959f58cdaac2bc26108601b84d72b05c3a1543d72b05bc03fb552010f56650cb95380432e50e01b94d52b06e769d6810c94218058e038038d9a803b69441440190c84176400864220476191f71f100da86007276a12810fda8680531b6bf9d681197ff6139cac1019ac7f402a19141843a52b06db610e810cb8438041972ffaa281d84e52b0403fa954162e00d9418c2a02f830ad0b43ae76192810601ee0082891e101c94035cc94163b062b58fd99dcedcdcac6d3614e812dcc88863d72b043fb61a01d8ea75a057f429432ea1a01cbfedaa046e45bee76a1a812000cb863806d3618e814c7840670b96d73b06a5b5cec10cb96480521671b10018a047e25db18b000a46b16af6ab0731f3060cce331062bdda432d8860163662a3f45e4b6da75a06db614a8111b8802a1d041 0x71b614e813abb9ea75a07b61d0241060cc03190d016f87ecc6da54a044b4685ec407a243c26a73c00a765505cbc182713313f064fdfbc32594e0176017b0a61ad6f617c1a3c4d863a0727619281060982f50da52e14a810b901cb9cf8ac89a01b4180ab8991ca8197c7360db85380480feb838071b6e0e81c9db83a04ae9fe9fdb276e1a8142b770129b96e75b044d03fae4e011c5e5384072606572e3ee4e018fa8cb1ba03fae1a01b8ea75a04073373507954d72b7230622a3103f6e0e010673ea3284bcedba7090404247202360a975e0fdb96805bec196d72700edb850559182aa00b8530045ce5ae14e810fdb53805f9dfbf6fa9d68100c96340727618e816ba16116201c9c9729060cc1831060bcfe485f3569779773063f54c7b6e9524122c0f6edb965904bf531675b9c96da5b043e04cc7932e3f9ec1edb8549041803bc03fa9d415e71e500fd0182a3f2060801822060a1c893d1c8003b6e9c126f225c3da82a041dc3b802a084c12bb6e8864128e90ec83fadd60100edb77057a8500ba860044c8e730edb8719076e39d6c155fcc4f57cd0fc3cd300fa8df83f6dd60163b7fd2651fb06edb9e75b043f6e4e013a97fd3e50e36f5dbae75b05ff97e24ed94a81db6e75b043f6d8e010fdb6480590ee8ac1737286b43f6e1a010e0863ba2b06192e8ac186ba54a0458deec19084201)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x100b9306044c002d0c08112e57700ed86eb6e3e9ec163701aa17fb6e3f9ec1060b4ecc0063992c018e4062f10c01982b46c97d0bd04d01973065d5aa818e27ba0bc32a336c3d862a04c088807c92cc3f8006298029d4141065c0b8418daf4ce618a9c2c1dbfea8a05994422f1b10c9620807b6e9c641693ec0062a0029c81410608c259482011ec538b9ea54a047d41e404a6062e929018b61f096ba52a0432e4c2010760f70094302041d1ff41a958c790029c41410fa01ea550ab062dc7ede7ddedde5dd47b8bf4be4accabc1b01f02ccc95d50186d17906663b852a041922078dbafe7b07f6e1d241728060b35d39cac12c6061af136a0e81064c4db63a04f9e18e94ac1dbea86a0402a676c4760fa06210182877e1eb0fd06100c96440619294ac11b701dbc789c8c197b5bb1654777efc96d85b04384076796b852a065ae15281c96d74b053f832588601531011a9fe818a400fedb004900a752105d8019b22479975aa06876407e0677740762e427a0ed0a17ea2e827e0a37661b96fa52a466069060d04d0b3aec6db93a071b6d4e8128ed3ae5d02412c6cf6ff9d681060f0b06581fd8182c6f2c6da84a044dc2f1fdf27610e8176c0f30e301185cf43fb71a011be3df2e807676c06e2bc2720e52e027673e1b16f2738066a9489d903fb712017314f56c843d060060ac4ac3fae5a013a4 0x10a80a65e90a700193c5262aa22c1750b207e52a0c943080432a19201436210a045f40061f8187a061e109060a70720ff06f061d3f9d0c6410791f7573c3d852a04027b0be243dc28419350621036e15201c6db85a0599418750018a8062a81f819304f834e064a061c1926064c818260b21282780bb15bc99a01878061d01872636330202804a88884ac029d48c17214eb4ad854ba2b05ae11069b848591f8fea421904afd3013e81e819240fedc38070f6e0a81064b13d81920060802b0488192e2720b537432a00ba8220403f6e8c112d1221234a61f00c18700bd6660e637e3f42ba0e377023123a4b6c9da54a05ac40061f82a019227fc370326edba329044a819254ed00db9850436e58e010648419252730e20c96308047b0388ad002ea4c013770db8648053c04ec4c13925ae9528112e301863061871b6dd681eb8541906e179d2c1b85ea4b0418ef147b7b6e9d24106a93a742a07f9d0864101ba54df6ffa9e81fea4109040632543a70b047942e40063a90f818f24ba063d1fa01d03a82ec781ae023430f20018201b61b7060ccbb58a4cdc04ba062d0197f2f0063c018e843c0720b91be620063b818f27e60e832013f2cd883cce0903419e20af1e20b0508b14b804bd0608c18f128cd418ed0b52018370a462d1fe0a36eb129009652405cca9f6e428112e43ba72a064ee9ca81) (cond (Nat.blt j 13) 0x10f3d8eb75a053fdee4056c27046a13313c015ac186b069bd584437d16326f07b565064cc03194d01138c6da75a0549418250189818667ae0698831e5341a6812207da84b72b05ed406247ac063d0186cb7421090418f547d0159135003fb2c41068c81a2423d3752b03fb51758183b060dd885fc4eec1aa9238448e4f9c406ab401950c01062f018b8062d8b910c08cc6bc4901ab4063c3b5d08641231121064a54ec28c4983bd3014f018ec068ccf06884dc94060e0ee0db8784183423523641100feba50418353a733f06a9c6e88a09a018651bb1bc3002e5944117715ff90ebafe7b057bdf9c91ea5334a70ed0c6421804193006c0f65361b1064931b610e810018323be060b884fc067ecdb0e3b2060e83fc2954d036e5920100db9620419204a20fed968051f43b43b83e8192bd9ea75a04a903bc3c1fc018fa7e01ab0f11e300182d060a48a88acee4d8c3069ec7f42f84c81923064842ec2d80061e94d0182c060a08a48a8ee036e14a0100fedb60419f336418ea818320f800fedb40403b6e8c1068d03dc9bc9c45f018fc0f57ecfeba709049c57843dc2e018fd00187452a52e067bcd836ffb6a81067f089cab41ab006584193f064dd4ad49c250c420106e36e1ad247d59d99f02f032e1520130e8c580884ebc1ec1bc40f226c08009ce00064f549c193906e0a217c5b91a1277 (cond (Nat.blt j 14) 0x405bc17a1793363353693340bc0e40797d6c87f54981ae0067994e819ee5b60679019ec067c01aa10ab0ac0fec9680403258c810eb2b60fec638040194c0811fa3742b87b046c2b0edb964907fae59241281b2606c901aee24fa3b6e946411e20e95650f4064ac19290eac6eb75a04a0c2cd8917b84abb6e842412b766903b61506412a5d85ea4b0419b60ecfe7410904acd8943a007a01c80ad2c193e06489ef99b8188a001939063d54acab5e94cc4cc81f42c41ae7c3da52a04ac02acc11e81bd93a803fadd4106f063fe5badd6813b61d7b804211e01b43bba82b41b06a0adc6c1101937063ededd99f6badd681feb7109040722d85eb4b0419a9feb41090402eb0fd292f70f658a812f65b9d6c10018e200b8651041a6206d06bf41877061d4187363b3292ea4311af1b2eb6f75b04182a067a0c84fd0e62e628064a8a9835724e612d5419703ae1b353c16a065915d82f82c03e150e94ac112d063bd8f58a40061c819e62ff3f23f8061b81ae0061d0187806a2ceb06c54eb136e0e811680659c193d5772e31fb00db9320652e94a810fed9380452f8064a8187c2e90d942180592e94a81d9eb64a0400fc0c96428047d81875011b01acac47e46f48b55c8193e0c3d445227bc001867066ecbd0f9cfb4186306ad4186d061bdf148dc41673a146b06a2b01f81bc22c571064f713614e81 0x512dbb81a76308dcae75b04e00cb93205791bc8032e14810a96fddc8e75b043f721a0100cb860053e1dd90f198818264f45206ec001a31068d5b9ca0fdc96804032e58810fdc938041a6c0fdca9805fc5d9c03add481072065d8197006490be41afa436edca54905ffe4f294a812fe7be6e496cba5a04006681af81a3000dc98504fd4faceac1a73069c5f9403b61dc17fa7ee2cde07065b0196a72eedc854905dbd3ed09c1b69141a275ef63c852a04bb0bc03f718e014f32f7dc6e75b05af9f98b9c5d07e4ee806af2e3060cc197f017b1ad845ee27214fb81a6a7f406a94e909c41a2806ce09adceb7279d6c122447946b00c954404ab5af1ae0bc83f97a01a20062e818f40782730023eb0699dfc4e85acc1a210678418e55374774692b52ac2f16b7017b01932065986cf7279dac100e76550418e2734067f80064b4192f5e90f11a71a63633623763610e90a70b90a606ab81b41b019fd067ec19f35e75e32ca00b765504b892811f0b807065886bdcc9ce3276dda811f922007c060d46de18edcac12307f20ca863804ca44a93848e0fdc7f04ec8948f41937135643b72b051a3276d928137f2fe0178819f60c19ec36422f0fc96480428178cdf5cadcc42f11952f44c4fcc2e80065b1780472e77607f064e8322d00196b3370bf0af07d33906b8c4361c96db5b04ae1dd002dd48c1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x65b7296810dc8538041bf30fd963807fad0864143dc85eb4b04006bf464a796dc75a0459800689dd841ae907f0a407e07c141979061e5b95adc1aaf06aaf72badec106089fb1fa24f29ca815fb067cc8b8d0a1070060f418a1dceba7a040068d0281b73d06b941ec190196f07168193700a7325045241a6894ca53a065329ce8106ee3b729c241725019b9f55cf1ce01ae0076065a81b01ec1cc37254e0100c965104db41e01fc18e0065801f9890996ca53a041a3b019b9b06589106bc1ce8d8c192e738065a83f71d601062ddccc1abb0710659419c196376106dc41a210679ceb019733b1543c72b041a383bf0cba548053064ef73add68143ca52a058f294a815f4063f03f710e010750fdc8380550edcac1dceb54a04192c101fe192d4ac107f066d54fcea560cba6480539003773ae1a813a9eb8f75b04bf819674bb0019a4064d81d51f12d0193e7240677c1803f72520106aac185cc4d8432e9d60153a06d8019f0061c019626ba3af06df9532d4a8194cb53a043f715201068af73a9d681063c992e9ca810cb6438058e04c432e192014bf43101be9d5cf541aa2601a6c069a01a645ba5f2720343f72160193c852a07b721c641edc874907723a9ec1060859fc1a33065fc1833dceba8a07b729c641eba710904029c40c127496ca75a0436e9d2010770668d98cbc83fc0065b01a38 0x10658c00dc9308041889cf27adda817b4170001bb2c8eba5a0439470018610b6062d4196d0a74350018600b506580192833aa52b70b050cc29405e45e006189cb800730bc0dc85480418be73c062e373fae2810befeba7190406e5068bc1c210698c183312052706891b9c3f837250e01078060e0ec41b9eb818fc060e9ec91e1c99798a0628098439d3903fb21a011bd852ba0b044064e323a9d681c9ea75a042cd10109c8af27a952810bd3c07a706bcdaecee41ae906bc41af5181bf90983be060d53edc8418e50e93e57ab001af26ba068a01ae80664be47606cf3faa086411773faa681062caa5b9d6c101e89ad8ed16f1ea01881bf63b11534ba4b64720ed06ce003fa1d41068bc18affeb854904aaf73fae681001a6477e6b23b01bc3bc7a206fc89b56e1e06c9963b5064a0182c7bc4ec00b87430418ab0689d4dd4c54b725b9d6c1fe74329043fb24e0193ca82a042e82884b42b72979d2c10af3710cba848043729920100a854104fc4fd41a230dc8638041a2006a86cb54a040068e01abe6a606b80391dc81afa281b79062a9bd9ba1991fe803ae1d41060cdff41a25067fd2958b41ba90dc9638042c8606fb88fc6b8029509416630a006fec03ae9d413c19b00dca538049ca5eb4b0400bd57fdc8eb7b05da81af20feca980418610619c19ab1c18ab07a063eca66d66b) (cond (Nat.blt j 18) 0x101d941c3c3e43e5072c41a6f3e676717a0a2068fc3bc4060dd3e612e94a815b0564c9ea84a04fe4fdc006bc9d881c39068f96f0f84f881cae069b0f8dd905dc1fc3d81a64c9eb75a0419f9121c9eb54a041a2c84cb52a050b0be01a390e906b0cba528048e070ca843804fccba84b52b044cf73eea28152ebf9d681074067a2e139cac1001a32068d0ec610edcac10abc9eb84a056d83f01a62001bf61331360dca8480437210e013e700182606aa037190e01864b72b043d00733069d85ac2e41cb606d9c1b6506d8c1b3b7312280a807306b9c1aad2fa1680628c187d061ed6a5a00a6523042a89dce9450e800ba52205fed3864f2d4a8162e57807d52cc9ea86a04fc8ad8006ae8b8c18785a4061d82d01b6606fc5ff0d95ff8600eba55056bd6a7aebdd6c1eb543290436e992013e94702b1069f0fb41f96c81f418007f706fb10ac187357f7ef06ddc29d68d6a418713f2727068c43ace543b71b0441250fb718901d432a18a011e18adc6c1001ae306ab402dc85411403260dc10700fec8380727ae1a815a713c074001aac2b506e93ca62a045e698adc6c13bd0eba64804a9118c1c01a6f071001a621357e206da81e818701c48c5caeb75a041967001a606fa7e006da01e01a74061915d0186a3e312f2e11336f848032ea1810be1ef313241a211dce4186d10d93cb72a0723add681 (cond (Nat.blt j 19) 0x5ee01bee1ed5f406bc4fbc036e180147247e37bdcea76a049fd1c82809fa5b61528164cb52a0549407ad070fc5841c70061bc1aa506abc1ab1176167491c01a7100ba703053d019e606ca81b244ad4a11f60dc9618041d2106b5bb009861204010840c1409fe1a9d068177ceb74109051f6172dd2812e10c380006a857fc1867069f41aa706aa4186f06fdc49ce06c8c1afd0729ddd41cfb264181a05b8a156d45f07bc37214a0117f4a5eca74090419bf777060b51e5cc72179d2c10a50018631c847777501e801af806bf84a8186a061b94d12a018b41a65a25a01ea1344790e185ba74a07fa9d024100183f069e41aa10601660cba83806e979d2c1062eba740907f9d0824176d001ae206ca1de01c6f331069d06cd6e97c8186206fa83e97d81a7a1b5069c01a72069f04881ce43f722206a88fe0fe541e2243fb2120106362196ca54a053b4e10a0ddf059419889d92e14a81381867068b419002736746220e8574061885919d8000dc8640437219201061777001a724a13294a817f9079066a41a2784cb72a04006adc1afd76d071910e8183706efc3bc1a695eb0699cfb0fb41cb9069dcfb90848079267246dcc981a65072dc1a6f1aa00dca84045b45aa5b214e8196c854a041b3a4e112764ca52a046d430688773adda811b906a940225584f92c57b44a800f0060e13e835b23fc566 0x4a1367aa1a81d9eb86a05bd1585bd87ad906388ba82dc18aa002a01aed06bbc1af506bdc1b340d96218053e87b5bc018e01a4edc8709047f58869c2c1621870b054864a62b043b0006cddfc41af13b706ac41aab4f5d9ea76a0436594e0101fa81ba82260bc06bb81ae2074d14075b01d3a0084320041be106efc8852f9cdc5f5580306aac1aa76e512a127444a653214e81001be906cc41ba87351c1ae322262966106afc1ae106ba41aeb0072101045c018b0070e05a05d4c074b81dc1c19c05062e018b457a00cba57049d9b9d8c45d432d902015e42cc1b4864a70b042e407e2074a9cc037259201175062ac1c3316363f0ed0a44ba18a0dca8680528c6f99805c01aec0dc94180471a50096412041f838a192dc6c123d00598aec1b06b1af06cd9a02d43d8006df05a81ab706af41abf16506abc1aab061c41c7e071d16ec21a40f247e0f95280ed06b1ab2b16670f5016e81bfc062a05b1af05ac6a83fb25201864a73b042b8006c847cc2a41ab31f25f9631061e41aaf06aec585ee5306aac1aa7061b41c705b95b70f44b02c18f7062958543ba2b05ae01d221a606b81ef06943069d13f86903e54b48825b2d5281001afe7b41f00a606ae01aac061d84f9006aa0186a06a901c6d5b65b44ad215433074801abe7b60f106ac18b819ec060da532d4a8126300d95440418a06b41a2))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41bb2060d92e81b644bb06cf02a403659101d9ec84a0457a60fa06bc01c3006c907e0f001d2e06cbc1b3106ce41b9b071d5c741cf60b479f6a36396818391742121c192506bec5060cc1b6152c4b74b82e706ebc3b82995fc037258811f032412fd9ea84a0767add68122b06bb0bc8006a5c3064841b2b06cb590b0073d01c71601da9070e502f2ecfba8a048a4ca02d818e8001831301d3906806cad706ca550ae073c18659f58cd4060cc5ba53214a81071b956305291f606ed81c6c063e92d41b2c469063c81b3406ec87e54e01a682fd974ba0b0418b1874ba0b04bf01d2a06f803076901be2a742109042bc006cc01b3600b5425052b0aef67ad5281d9eb84a07afe9d68184ba72a041ae300974a07190b06c801afe3028c1ce534e6726264ff1ec06c89a801b2a063c13c821ef72852e068f87d87ac1bbe062a0182c0f606cc01e55f4070906bfc1afd2c2881ce430d671627065201ce6064ac1c632818f3115f01b2f2e406ef432950a011fb230feba54904006b9818f0622073841afa06bf01afe06c901b2800654200593214a814f506de15a06e8194182656d0f0dcea86a0405403fb7101070ec03fb2d4106bd81af4ec8f75b041e01cbadceca8a0403fb29416655f94f21bf5fb063fc1d6306bd41afb06bf418e3075ec1bf106fbdd9d24e5655c00372508196c852a043fb65201 0x61b2d0a811fa025b694e8196db83a076979d2c10619d5d400b50a2065b01b76077a01a0f101c3285cba4a041df333c070d59e41cbb0a21602a9064d41a3fae9024136a6aa001c3c06cfc8a82c81fc196906506dcd5c01bf3081d3e23577153e5e3241c730e4001be2075c41c3806dc95bc1bf2061d93e81ba44fb06cf82c41f8196806dd81de40642cc2ad6f406dd01b7c072e01fc1cb606db85cca53d6a81ee0a53683c67744c1ab6008632004192363cb52a044ea53718e810ec8438041c6c4ef001c36061e48903b218e010ec8648056e42f17801c63071ad7a96d82fe5b6dd68123206b900061c41bb9075a0186d4f106ded3c82a01d41b6d06da41dbb6c3b214e0100c865104a8803b720c1072a819384f34a7072f97ddba9ba01b7076e3836a1920130037258011d02fc14406b801aa832a0608818f696da84a06536a0e815e1071802f43e00076c5d855a82a81d712675e01f9121070fc3dc006d91b881b6a76286cb52a041aa3063c4006fc81f41a9988032611c106e00c8645041bf67b21a8100186206cf81e41981c7e064b139d1ec1cb25eb6be0da8628041b6b071fcb00ecb85041be663c6ba06d881ba132e1cbc0417d061881c387ae0a0561069f002e1c0c1063a41c65b2d4a8106d001d01841b396b706cfc03fb718194ca52a042a48e418e507c069d5ccc0074c41b3252f) (cond (Nat.blt j 23) 0x1073846c818fd2ba00cba80048b15eff71c42415305fd53122e22f070b4edc6f298b1c6c100a073ac18b3070841e3c073b418b73ae0ec0b9073cc2e8036a584106fd4e898a07066883070b01a3e2e9068881a2022f72e7302e05b51ad06ca1b889d1ed04801a036590e01062e400e90b6073c02dc197c1c1ce8062c16b81bf3feb9659041cfd076088b1acc7e019e5001db20e70b40c197e06af0df81bf1073b82d4af0aac2b9af9fb019b85b106ac018fcecafb7b041a2b6b97e900df01bef0e50b2065e030739018ac5aa073b02cc1d325b66bc06ad81926061e1bb3fae886411f2061848a16b80062b038c2c01976531070b81cea0b1073a01bb006ea01ba4065b9395c981d81b446a8070c9694327506b901f8192e07f076a01c3e081bed37a5b43787fa0729018ae1e90fa0a1078881c600a012e0018ab06fd43882bc1baf089d01ae3064b41df1073a41d41b1eb49ec1ba72e66ed2ae79c941ce7065d54c1390de01996cc9d81db30718c1ca106ed44e58883f80062a81bf20e10ae06e981ba2077d01d1b70af41ce6073a003b2e1c100edb83041a5685b065c94b53841cf8631065a81ba206ea81bac0ad06d065d81b6c381dfe071801c3c367076a95ac4b4b06df06841df06b6376765b69d681596a15ebb6dd024106b89af85061ea152dc2c1421b70b04f8c1c74065a9eb17a81c68 (cond (Nat.blt j 24) 0x16002e150c106887fb259641781d26074c03dcde365bad6c1060bc1aa91e6001c3a1270f4066e81d62499e5c065079dc1d28063c8fa41d26074b83d41c68069e81a64068f81a3c4ba76c14dfc49426fe3b61e973c06d99bc03f18e18d8aa96dc19be7f2001c391260f3074b43d1b32cd9eb76a041b3e063074901db37ee2b40da8638043e8cb003448c3c019b6074f8e675061074901c64068e9db9da01e73063b8f941a76074c81cf8074801d2a0f13794524c18ae4fc066f0f983081ae27ec36a255e41a645ad1f93a406cf003e5504001c341210ee07499f074881a3832572c070a549c1a3e073f81d280ef3b07a4f2e8a81068fc19b70649dfad0d4613906cfd6a96ac0741d20071801a3c079bc18ea3e1069c81cfc073f83fc3b01d260ed0ad0eba758043aea1a012bd1fe06be118d0bd4f447e01f300dc862048f01b355a662b37d065ce4f614a8106da81920001c2d0fa0e70748403b2e8c15c1cfa068c0bf5c91cf01cee073d81cf806cd81a3a1f72a21e91e700cba60040076dc3dc39019aa074c80372a401668501cf7070dc1a2d76173b739068ac1a330799818e13b80699c1a690098544041cf4062f08e4a5ba073a81cf2073f038c1cfa0a37e2601b499cd916fd79819ae06ce01b3036d068d819ac96cb85a049f403724c8193da82a064f698a810648002e1c4c12e52ac337 0x106b88187c07ae3fb6dd2413fe0ee075d41b3f066ac193dedafb7b07fb6d064131d941869001e3e071b01a7a06ef8192807ac8a064ea5aea0e8107adc1d714f1070cc19fddba740904192ed742109058c32175d2c1ba5d74b05cf43b214a014b63a0ecfdb8a0419ebfdba7090403c1c6306ed41a71069958801cad0748c3b258e0137d536632762738073ebf6e15241db854190589c1d3a199c1fe3b3f6e6810edb938057d4de99d31bb5d6815f0068dc1e3cfed7429051a801c1b250658faebf5ec1fed410905bc6e17b52c1003078f000000fc1004f02004a03a41c0300edc9505af4cf0ea5d9c9b41aa7001b84e449819ec077074e019205fe074b81d36074e81d740758049c1d3e0e706427d6ab4c1e24069b01a380728018260608019f206652d3cec41a08532241aae062a0aac1b70141b24062f818b62a307696dc85a04aa418a5854c72b041b2c074801e762fb066b0a98aac1ba6da5eb4b04a88b064e40135073074d8f069a01c7c074d018fc2c03fb65010fe9638044801d28074c01d38277067997e01820067b018149ceae4f6e0a8100b8213041aa6062825bb1d68100fec75041d3e3a5077e81d6a69a8419029d7e41b6a069c01a20736854b72b064edd0a8106bf81e6c5fe435067901e0c8a4f694a81064e4012b0f8141a41d2a063c89bc1d2c068f81c72066f97c1fe019e4))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1074a01a66068a01a26076f9c6251bfb50ca4106500d7433041930063a1f90341590e49bbf2ff6a281001de60779019ae7226ac0a36f0002ac1e74079da5b6e9681070c0197c0cb853804032ea10106c981a2006fa81a3e078c8032e1cc1078cc1ab7074f4197707c865b6e1681fedb879041eab19abbfb2e1e4106fa003b5d1413f1062f5ebffb695241081dbc076e819a46f86a10796e6001a6b068ed4ec4001a36671074801ea6181ca2069a81a3a06cf74210904186353996da52a041ac18b8da5f74b05c881b3b3f6a281001d2b66c073ec1db5076bc197d52406e0ecb6380403b26141060f4806ddecf214a81ec9fd7b043fb2ce01001d290756ff1c1c7706ee41b73066c41b2f076bc1dadcb8ed7b07ae3f5ec106f1c19756e9315b41a7b7a372635cecba3217b52c1369001d2306f074941c41ba1079dc1aa70a3481de70edca980506fa3bb36f00d7523041c7106ecc1b6d063c7fb6d524106c981b28076a01da607288193ec96ed5b04196f06abc036e9d4107b981b74fed4219059c07674069ff2ebf5ec10fecb88043b2e4e016ba73aecafd7b041c25bb2968106cb800ecba8804dd3b2ff5ec106cc4ba4ae3297b52c1371001cf1073cc1a7700cb985041dea372101c74241be6077c998019300edb86804196107ae58e81d792c1a25073d76e1d024101d06db42effb6e9e41776 0x418fc081e32078c01b6a067e018b26f6001ef00769c3d53994b0036e14c107b84a076b04ec02615081073d41cf1074841cb777d062c418afed8f75b059dc3b2e1a016e11ef0658daac1ded66e067dc6ad9ec186394ba72a07b2ff6ac167c43d42ac9ed84a0727b5d681843d72b041c3c001d7d6bc07cf5a341ebe2710c19ed078941cf306ac45a5bdf69d0ca414bb075894842b40075ec1d7d2c1aff0aa601e710608c1eef079f403725dc106fa9ba1bd13d01bf6069901bb6079b850c2ed7d41baaecfda7a05ef43cc3c000e607e4345f33f606506de32fb69e81065f5ba800e406fc81e6a068f81a6006fb9fc08feda41904036e88c1b85da4b0419797eb174edbfa7b0400bf381e677f90788c1afb6b0074f418b7201df9077cc19e115fd5afc18e76eb06fb41be9068ec1823078ffb63e9ec1126582c50b5fa9e810bbfb688641c6ed85a041934002ec19bd6ac074ec1e7c079841bb306cfffb61524106fa158c1de86e66ba76d0eb963805eddfa4180187d76906edc19f50730b50647a1062068007073801cba072d01a7e1366e47626b16b507cc850818f2070902901d6e01fb72fb6a2810ecb9680400b407aebfb69c241481a694c00758819ba0b26a347907c901eb83e4078f01881e7d079ecd24e077d81c3806bb819a406688a0eb8538041f2b281ae106fcc1b2f00cba73041d66) (cond (Nat.blt j 28) 0x15390b409cec19637670b706ee42c01ab3004e8187006cd018ac73becfda9a043912a419b5b3c652a041ca8130001f3213706d076cc18419237e1079cc1baf077bc5f803659541079c0187fb6e1641063cd8075a50a5c801cbb063dc1a3f77f7a16aa6fc571063bc0077e41a81db079de1ef81d3a073f079cf9c6078c019a6253ac3075a03b6e5201060f418f5063fd09ca81be818ed071d53941aed004c81d30074e03dca501d6c061b07e01ae096db52a0419355eb94a862a04998012f07ca81d351e2073b41945d81de7074f5ad01dab65ee7fb659641068d1de8fc83b650e01103063e418370ec9648055a018e6181d6400ffca068d418e56a0567004a81d28fedb70904b06adc594db52a05ad40127068b41d254750ec943804cc9db54a07276e1281181cf62f2074e0bab6ebdd6c11b20f300488f801d3a07480fd81a2c67796da54a065b6d528117b6fdd6c1073c41d330e106384dddb999f018ed6b9060ada951b41cb31462e51f21ae001db00fe07bac8062e818bc07ac13bc1e7053500db957041ca32818bf35bf5bb419ff065bc1e37077e41cfb074ac1cef0688dda4c6a26a776cedaf75b041cf210dd1b8cee99e418ea6b6060a1a891a81cb0ecbf75b06ebf5d6812e01ed1a9003e418b3722fecba79052a8ae41c684666a56b234b001cf906dac1e33001ee3174301d727223e3 (cond (Nat.blt j 29) 0x41aea06ac01db6fedb71907fb6c424123306cc0007de05fc193906ff5fc402a1c4c106ad81eaafed710904017c069f81db400ecb84042ac1b6b06ea41c2d6e177122c079ec1965061946925bb5d68196ecb5a07fb5d0241066c0017517707a9c1eaf4c3b724e0107b881eec12706ec8fb1aa81f7c07ac01a78776065f91e43b725a0100edc92041cb8071c819f6067b82e0c076a01bb6201ef0071f003f6dd41071d5de01ceb09dfd1c9b941a6307fb44a44bddf01bf112a06e9dfe41aeb7e512d7e9070ec4b81ba917c061940078981de6073a95f8029d4cc1071fc1ef7062d42b46e44a42841a2f079d4217a060fc1867064a41c33005f25bb696810a9fda5309040078841da10edb728043b6dd60112000ba722041a2262706ff01c3847a005a41e6f066fc1cad00edb7507fb6c824106ba402dc8041001e7f0699c1ea1081bb9066c41de107b001df6164155ec1eb800dca96041e7d069955ec1e7f069a5fb41923136061b43181e41dbf06ecc1bb906eec1947d9dbc1bf96c4a109c187d7c190196706bb5595ae159990e142c10058418217fb07b841c6b76d126061ec1b7f062d41dbd06ec40160079e81a62076c0600da9630419ab0ed96380403b6a50106cdc187373d06595e842e403b6e501004ec1a37079d41a3d076ac1e6f079dc1c41db706506eac1bb37e57e712e4aa141f24 0x41f234e207cddfac19f3073e4192f2331fd06d944a7fb684241c85da4b0419fb062ccf887c81afb96edb5a04007f8079479c1c41ef707bfc28c1c81f3307cf45e01c2343d6fb07fac1fed4ea00ca932041f2006ba1c0a97e60722647f24e500dca77041c7d06ad4283f40e06a3ffb69c64100eda7507b6bf5ec1161feda749046a3b6bf9ec106306ce01d3000dca53058841ce307bad2d80371c8c14edfd7421905881f881d6b0611aa067d4d801b250edc86804ed44cd3b218f1cac106bc4680390196f00fec84043fa18e01006d86e01881d01f2407cb85a41bf407bc81aba7b806780fa01f32065d81c3613412d06cc001b51b707307c8c1892e81eef07cb45a018d2d81c6f06a9e4ed50a8107bc01ab87b67e206007b981bf242c6ea07ee8c07906393cb82a05a286f850be4e5101ca3071fc1afd06c8c1de9062bd517d072bc9a12b01cb9c85db4b0772bedec1061f401b07c03fb250107bf41f2716206fb41fb7701ee907bac1ff34e04a8fdca54907fb295241fec85490418780eca8680419777f723e006a86b01a01ef807c884f584ab071901a7e07ac01ee606ab9eb1ee1607af01ee45c1be84226e007ec92bc03b7250106e49d073ecd4bb1e7292eb2976d2c1dca5419072975d2c107adbfb5d064100d7427044920add068100db423046801a64ba2d41b048d81db7169006881c70)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x113206512812d526061d419bd0af071e41828075ed39c1c7b522072ec19e3479067a50b41f3d06c941e4398ad89a81f33078dc03b6e8011240a25a447a7e977f061b1e803b618e0186db54a041e7a624061b90ad0b001fd1ff341e7b07cec2ec1f6b07dd46c02ac1c774fe072dc186b07ce41b210750e2071d4ac81ce73ae081ced06d9c1e3307f001ff906c887f01ff71fe301e7a07ce82e81f6a07dd06bc2a81c764fd072d8186a071d01823075d93882a41f367a75e91280678a4f2d8a8107cdc1aff7fd060a49914801cc38028a806c8d7e81f2d1744bb1e2071ec3b6d520107f06dd01f28061c819ba0681c2801b323f5b82d71b041b2f0edb848046f210ed46c1761777079cd7f54fad8b5c6c10edb64804007d7ff0e96438043b2d9201539007c41ea707cb41af50af07cfdfcc19fb07da46901fc1f81f2307cac1c2f46972707d357fc1d2307484193723b081cbd52307294406aa41b3507bdc1d7f06ec401f207debb7ee9e81063ac1e07e801ee281ef806ec82b01ec1f284e707c07ca81af207cf1fc019f8073f8193423807a00da751041b69073e41eff07d946801c2b4657230650b207cdc1ca1075ec1aa7854ba1b04a85fcc1efc07da8192c073c040a007d1f700fdba50418b7fda4109044007a47ac5073d429c1ddfc0192907c941aed0610ae27e12c07bcc1bad076 0x1062b8182f001eb106dac1b67261263681ee507dfc18af0a1bde070ac1ebd16d06894df41cb338f411063ac19ad73207dcc1f7b06df5ef5ef8d067f5eac70ee242824068c419b5a82d71b045c42ea18a0193ba82a0618b5c6c11f8c9ed86a045c12cc007aac1b6523b23d50b07afc59c18e50669c1fb31ee07db41f755604ed6addca7109048841bb41fe062c818819fa0a8001ea906d8c1b3f23b48dd41f7707af41cab187201b757b57b60629c1b612459418e306695f941cb372972a07dcc1f757af06291ccc0369c4c10629019b47baedbfa8b04182493b862a048bc7c418a71a313d001ea506cfc1b3b23523707d9ce07ae458419f930dc41f730729c03dd9541ed9f76b043b654e0106db9eb9ebc18a0067f02e594e01062ec197d07ea479019f3072adc881f6b07db518d4809bd3c432e98a017f906af9df84c0036e94c1a62d71b04187a7b00edc838044d327b69a817f9067e128c19fa0ec8628047f4000ba82404373f008a0282522a07ce81f6207d983981f760b50b607e814b46ed827107a984d01ca00728819ea060bd4a52801da207389cf93b8c061f019e4079889986067c819ecba2d71b053c128418777a60de9cde41bf1cbed75a042b002271314c2590c2010ad06fb82a800a08088c8941f614c1ea1071d43841f7107dec6d81f3d0b01d4d0037295410a1993ec03721441) (cond (Nat.blt j 33) 0x4007b9c1ba127727907ecc1c01efb1a30670648419e307fbc8a81a3907ed4806e8d9f01a6732b0be3460638c1daf6e67f4073c41fb10c2d82c1fe40369c5c10c48d3b5e069901a7e066888f400668c7893b0186293c862a0618ae86c1001ee206df09d01ac1881ef617e063f019be077c00369c8c11f80778c18f924007b801b7a07de01f3827027206906007bd05f018fa066f01fe822307eb81cea0618c287e07ea81b41c3a25bc8029c8541077dc1d2900a7101054f41a76069c01dfc0b5117077b03d03063d88a46801a2e063981d68075887d43b2152010068044b0001ebb06dd49ac191b07bbc5dc18f5066dc1fa907395cec183e73c07e972369d6817e00f756f56306cc81bae066c19a8007ae41b73062641eed175063cc19b5060f1ce81fa31844e056e56206cc41bad1f8669001b7207ae09a81841eec0a1d81941c3207b905d01a2c063c81fa6072e9ce41fa207e9080ee1440a0d41a24074e05a0036e95410689c1ea1060c028ab0629418818b34e5060d0be81a35c8ed75a048e14fd2f4026707ad41b6f26579cd81ee9171063bc2873062070bc50ebc9ed76a041fa2062c81ee05019b0072f9cd01f7e5247ae08186f6b65690f14bb7ba0c290007acc1b6d71307b9c5bc18ed066bc1f7d1fe1756b50688dec418bb06ef4006db01fa06c1ee6072d1ccc1f7e176066d818ad1af (cond (Nat.blt j 34) 0x1001fb13ea001fe60a107cb01d221b4069c99095dd5c41e30063e0007bdc1bb107ce4a9c1ef52a90a007cac6cc1dc1931067cc1fff23a069a41fe5601bb36ac076fdbd81824074841cff061e83069cc1aa706aa56ec282107b078841d611346a757d5ee5ac63506abc9069b49b81deb0b606ce42cc029c4001062c42c44b0007bd41baf2a507e07ca46c41a61075064bc19f107ff48e01a6707f8d606ec5aa81dbd728073fc1bad07efcb0719c300ba514047201bfa074916901aac071b95e9cb01a6472b063f0007bcc1bad07cdca8ca941fe1501baf33707c07c9c6bc1cc192d067bc1ffb23606995aa01dbb726241c65203a81a73073f41bab6521402e60dc15a772912f72a071b0206aa95e01a87bc4a0388007bc41bab2a12a307a07c946b41c4192b067b41ff92340698c1fbf481bad6a6069c49a018ac0edb838044981a6e068001e01f231ab068ec1fb96f1063cc1cff0a3dc1bf500a51030425944201001eec06e981d41b01f201a80649819e807ed88dc49018f4068f0007bac1ba527b07407bfc69c1ac19250679c1ff322e068f41fb9301ba76a0076cc292806e8d9e81fb5078a590ee86c1088d42a5ef01a60001ee906e8c9e41fb507207bf46941a41923067941ff122c068ec1fb7281ba567e069a4cb41e270e03c8063941ceb067d41cf30c693b2fea2c106a801865 0x12660a606a9828b206e1c1afc06c881db20a707f0a1d850648da80032a1801078d41bc207867d060cc1df167e004c41e6c7a7062d42c41f6e07ef09901f82901aa40a2c01b01b200a1d81db00a1c95918c5597236dd681061004bc1e6a7a5062cc287407ee81da806ac02bc1f6c26207c0a206a8828ae06a06bf81dae0a1c0287206cf019a2069c8807513856206ca958c18000a1cc4b81fb90769c2b81f6b07c07b2610a106a8428ad06900dcba10419a25f453306bd81afc076b0286e0718019a4739562079b01b3a06ab9e8c1a701818b10730ed8648054fc1b27560740334067b803330fb00cc819f200cc7b7eea28100cbc9c0032eedbf76b04032cedfba6a04032aedfb76a040328edfa76a04032622800c948a8032423300c8c1cef00c88b9c032127d00c807b002ff073e402fe0748002fd2e300bf3fb6cca4100be81d6200be45e402f8fedb2190402f6076a802f5fedba090402f31eb00bc898002f10798402f017100bb4a8002ec17a00bac4c802ea0edc7580402e80edc9480402e60edc8480402e40edc5480402e216f00b842d4006f982bc006f9436e54e01001be3061a0006f99eb4006f942ac02bc00fedb50402b8130001f25665001f260a3001f25064fc007c917dc007c8de8c00a2bc1838001f7500a832104007dd81873001f75563001f7100843220400a29802a1c0c1))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x41ff10a90b6066d9de81bfc0a2981cb00db943804ae820a0fd2801ef10a0c41dc0741848fc814029d09411a56e9d281064cc707ed005924da6de0a00a307db41f6506a06eac292507e0b1074073074ac1d290e40a0b5f811f0283b00b742506576dd2811b276dd281c9db75a05cf832550a0177007eb81bf2064b4287c94db72a041ca52730064d70a3f01b7c0b20660b50b14bb0668e5b2dd2810a1dc28390729c1fab0ed64380419f764db52a04015307cc802429e70090e100a0e100a0ab00a0e000a0e000c074e402c1f6c00a07db40241f6e00807dbc01c1f7000607dc40141f7200407dcc00c1f740020bf0028a40a2804fc1fea0ac0ab064e49c81dbe077802c82cc1ab20a2f81e82fc1f7c343073d01cfa07ba81e2007607906da1aa81c7407c0a50fd63f079881c78603b6152010028a213d07fa01db60bd07de81842a89c02c01ab00a2f01e1106c981dbc0a90a09829720a1d8287e0a281007f805841d2e2890a35bc5f63a2061e84ac02e884c1072f41b98f0297d543cb2b041fc58818460dba8680419ad864a71b045882590420106ccc589506dc2c106e002d84d82883c9dba6a041ec28760a207f809a02a01aa80a2d01c0296a204e41d265ee123072d98d41afe5b407dc81b240a1e81db40a1b81b626e0101981c86002d01f710a1e44d01fbf076d436e9d6010a399c0a0 (cond (Nat.blt j 37) 0x428e4070e8007c07a0780730a00e20a688506cec2d0498037255c107ed02a2e00cb5360428af0ea0e30a4cc293b0f706e941be97290a6b839b25b6cec1726062f028b807e89c9c007c0790740e10a4c560f10b5075c41fa32403b6e9410e10e40c2a3c4bc08ae5dd8bcc196c073a028be070d019b2067b9dfc4942c01a2b06cf0007207a503bc1d6f082a3b4bb1c3802a2b0b307e842f0297c0f80f46b05310a2ec1a3c5c0076079183b050a1d8287e0bf4c2c82f8480292e07fb94f02a300a1f02878067b1ba83cfe9d04241361695941be90c9543807276e16810ab001a92cc1f240a1902a8007106c074383a41d690a8942e4283f0bf00b97430429ba0ac07de81f780b50a5d43fc292207f06bd01af20dba848041dc36ea0e0100ba743054c03f83b83a81caf075c5a9a5b2d4e8157d0a2c028aa2795b3064cc1a200668450a0c16ac407f90ce0286e072c2e97dd2c1075ac2941d7f1b50a1f61b6d4a81002a2d068b92b4ad0006b06300643250419ff07ef56f4193606ca6136d4a810a00ed84380405818c19df0f30a4b01ba006eb03881d8a143943853ac19b30a2a029ba0a1a8283007ef019fa068a440ad06c0dba5480419fe07e956a82827079643a52b041f16e01b2401478185c0a90a3e429210bd06dac1f8293906ec59f59f81cb57ae7e606c941e40581818182a03a9bb01ae4 0x10cb4218041ff2069f01a786f506fa02067e41bfa070d08d41f705ef077a000e00bd0be683981beb37843b852a044a04ec3b6d0e0107796d3694a810100b3583882d82fc2e428a30b96438057f41b723ea081a7907fb01b7631bed6e0034f302e83802e1a067b89ec1be12829e612906de41ffd7bc6fa101aadecaf75b0465e20ec64380400aecbed76a072fb69a81132069f000ab0baecfd76a07b3f69a8107ecc1a790052c60b10ae0b40b7067941bb80a1e17ccf81406da9bc56b9ecee369d681076dc4b00182bc1bbc0050ae06f840142cc1fb80050ac06eec0102ac1be00030a4ec00c2acab000828290029c2942a42882b43c83bc29620a5a84981bba06ed1206da1edc1bf807d89fdc29f6065e4912b127101fb2122072b9ed81da294ca83a065b2a12810a3b01a6d073f01e050771839c00a40a60a207d0aa184904a0f7b40a9ac29b807fa59c42a3d0ef0a4fc296712306ec41bf57f406d941bb706f872b6dd681195fda903b01a6b0a3a993694a81073e432990e010730e50e307ea2992dcac1002942902841f4a07df1ebc2a68075b01b600b90a6cc1fe406fc060a0cc406ef01b11fc3b6a1a017261039c1978070f653694a810a398af81cf0001e81f81f028830e70a4dc293f0fb06ea4706fb57adeb02a6306cf42d83903dc1d77075c538d3fcb8018a32bd2b9073bc3b659201)) (cond (Nat.blt j 39) 0x1864d73b04dfd6e48c000740794cb1bd0a59829680ab981d6c1b9067c451002ea188106ad10b46881ce994cb83a0400fa07107506f8d6d8773d149186dca003ec3c03e41d43f84846a81c263b3069ec590cd819f41771bc078881e2cb9da52a0432e48601003e03ec1c83f81c31071ac9b01fa7626077fc00690f707167419ce16c01c3006db800f60f90700fc06f1ea737070bc1c6926a36c624070f41dfd4f5434433001a83ec3cc1b83d46cc293c0a4f86d02a2d06ff0d807e88c81c200cba828041a280a0cc4f46bc1c2f5ae06db5cd41c2d1ae8f5cac194cba3a065b2e8e8184cba3a056a4293117642d06a9c1c274ee003b43d43bc4e01b680aa985b01ff0235dafd75a041ced72a1795a707094f813b400ea0617c3c03cc3b41982ab4074e869c19bf068cc28b66fe142a660695aa73906b9002a108c107ffc29a506a95d8c187506fcc287196cba4a048c6e935cac116200399b0e30ed0ef0e90e70aac01a2f06ac4e075801839070901b6c141bfa06e905f90ed94a8107fe4183306a8c29ad06ffd39c306aec3b2d0e013b9071c01baa0180e60e30e00ec06ab8b081ba107fdc1aa10aab41a2c06fdc5ec1831074f4183607084df87136181c6f002e595db0e50e87c3ac1aad281d3c060d41c2077723c643c72b041d3700964360429240aaa81d3017d066d4287300cb646048f01a23 (cond (Nat.blt j 40) 0x49073fcee828710a1fc29a91aa06be41db30eda548041a360a2882071999b4183e069981a39068a5f9c1a3e06ff8ef9fe8f80efc6f0f8400b313e305904f0286f723069c81a28071e41a6506edc1a317f90a0fcec5867143053a004e82dc4e058c28b80a58830a4d01aa7082a3c46c06a951b51d82960004fc8282d8647206ad401611c613b0b51300c28b60a580ef81c663f310db43b6e5a0136a066b0013413f0a2d0293e073801ff24720a4f0013b13613e1e7068c46846d07e41e3f079a5f0600041b80041b60030a3a40082a3100a0801300ac12f1380ab12d1321351347a91428ad0a4ec29390a4dc1aa406aac1ca70718c2aa507f95bc4293546b072e51b5ebc1fe1078e41e350abac1d67079a65ae94e811fd069c42972069e41927069ec3b6d8e014243e8b6da52a045e0012312e142af5075ec7a01a200620a5d430a2cc3b2e5201070d1606ab4ea81c38004c82984bc4a418029730c20a184283d071fc29ff43b481f41a760020cb004844a829e306f841b211bb004bc4804a43f9d5479c29700a5c82af0075d878c19fb1a60a0a80369c881070ac8c09b81bf12b300fda7504032e9401142a578110fe8648056fba3f5d6812b85ae00ec8530401221280770a8b81c3d0a1941a360aaece85c8d6ec01210ff0760735429680a5a86f830a8bc1c3c06f801cee16b06b941a3507c 0x400831a107a8800c840196b0044028280040660ec9628040105e41881aef0043403b2e5010022d0b0016e0e4285c05c85e01bf5071ec2a7e072b41c316802e548810a2d0cc82b385b800b9546041b3c0c1de30a80a4cc1dbb06cc02ae7072841b620b85a73b83a506dfea535cac1070e0287001c68616e0a6dc29b3074b428f700c964204ebc1b663a206cf83fb19201074a41d214b11e000216b071c800828ef0059c206fb01bb40a9dc6cc0505a03884f45071cc20a6c429af0749c1ae806a94e8c1af90059038459551670b9101c726e42c2b2e076d08841a3906ab41dba07f068f8196c06698e069850b9d854a05fb8ff46c01c253e506084f9cf9878cfa2a135cac167a0058459c58d00be0bd0b91621643c5a82e12202b2b076c47f81a3606aa8292d0a4ec406af419aa37e0a0dc036e9cc100edb96043a01d210a6addcc1afb2b4063ac28a1071a49fc1a761ab071f4506eecea4013e0bb164167304fcf16106aac50aca01dae1fb068cc1aa70a4a87c02a60201a7e470068e8036e5541))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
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
