import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,false),(2493,false)],[(1418,false)],[(3021,true)],[(3038,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10048426084201004f834c84201004f02cc84201004e824c84201004e018c84201004d814c84201004d010c8420100900fedc50401c03fb704101e00fedb50406403f72d010176803b72d0101800edba70405803b6e94101400edb970404803b6e54100d00dcb960402c0372e48100400dba94040000006f04036ea40100400dcb8604000000cf040372e10100000037c100edb7504006e00da97504006c00ba97104007100fa87504006f00fa87304006d00ea87504006b00ea87304006900ca87504006700ca87304006500ca87104006300ba87504006100ba8710401c02a6180100700d97640401802a1d8010040770098764040000000f041d00261d881001dc03aa1541001d403aa14c1001cc032a1541001c4032a14c1001bc032a144100c06d00a985204008400906a00a98500402402a5d50100800c87500401819002a1d501004740261d5010000001fc1680261d48101d00a8651040580261d18101400987440405c02a150c101c00b6544040680259510101800965420405801d9500100800987340404801950d01013100261c901011000001f040261c88100400a852504000000bf0402a148c10090087425040100195098100000017c10065424040000009f04021cc94100c00932120402801cc8481008005321204018014c84010040043212040000008f0400c84081 0x10dc65480402630db65480402610d9654804023f0b96548040087e8023c1ba098654804023a1bb08765480401750fdcb380401730dcb9380401710dcb83804016f0dcb7380400b30db873804016b0dcb6380401640ba96380401ab1fe09876380401650dcb5380401e11fa09875380401610dcb43804013a0ba94380401f4098743804017c09864380401b409854380401fa0d654380401f80c654380401f60b654380401f4096543804012f0dcb82804012d0dcb7280401e10fb97280401bf0db97280401ed0ed87280401eb0fc87280401e90dc87280401e70db87280401e51b60d987280401e31b40c987280401e11b20b987280400f90dcb62804013b1ae09876280401731ac09875280401aa0987428040132098642804016a09854280401b00b654280401ae096542804016409854180401aa0965418040126098631804013e09853180400950061700060690073207040105cc025cc9410021a00021a4005fc5c0261c8601003e026188601004c026148601005d81950860100690364c8601006882e4c860100680260c8601005f82d8c8601005f0258c8601005e8254c8601005e0194c8601005d82d0c8601005d0250c8601005c8190c8601005c0150c8601003e44c8261d4201003d02614c201004f44b8261c8201003c026148201004d819508201004a0261c4201004c819504201) (cond (Nat.blt j 3) 0x402a3fedc7090402bafedb70904027fedca7090402b6edba7090400edfcba7090400ebecba709040233fec7509040231eca7509040273edc74090400e3cba74090402feea874090402fcca874090401e3fec73090401e1eca730904013bca7530904027eedba209040223fec7209040221261edc72090401ffecb72090401fdfea72090401fbeda72090401f9fca72090401f7eca72090401f5dca72090401f30a5cba7209040323ea85209040321ca8520904016ffe7520904016dca7520904017fea8320904017dca83209040077ecba109040223edc7109040073cba71090400b0754310904006fcba2109040179fe72109040177fd72109040175ed72109040173fc72109040171ec7210904016fcb7210904016dfa7210904016bea72109040169da72109040167ca72109040270a9521090402b7a852109040125f752109040123e752109040121c7521090400ffb7521090400fda752109040069764210904006875421090401eb0fdcb980401e40feba980401e20fdba980401e01e50dcba980401e30fdcb780401e10fdcb680401bf0dcb9680401bd0dcb8680401bb0dcb7680401b90dcb9580401b70dcb8580401b50dcb7580401b30fdcb480401b10dcb9480401af0dcb8480401ad0dcb6480401a60ba96480401a90dcb548040088d4022423d09875480402670ed6548040265 0x100fd3b6e5964100ee7fb71d24100fc3fb6dd24100ed7b729d24100fb3b6e9d2410088ff2e9d24100887b2e9d24100eb7b729524100f93b6e9524100ea7b7215241011e7faa15241011dfb6a15241011d7b2a15241011cc7cf2ea15241008f07c72e994e41008efaa194e41008e72a194e41008abe9d50e41008a3a9d50e410089b29d50e4100dcfb7294a4100dc7b7214a4101187faa14a41010ffb6a14a41010f7f2a14a41010efb2a14a41010e46e72ea14a410088faa194a41008872a194a41010cf2a150a4100cffb728ca4100ddbb6e4ca4100ac7b2e0ca41008a7e9d8ca41006a72e94ca410109faa14ca41010972a14ca4100897f9d4ca410088ff5d4ca4100887f1d4ca41007ffb1d4ca41007f72dd4ca41007efe9d4ca41007e7a9d4ca41007df29d4ca4100fcea150ca41006c3dd50ca41006bb9d50ca41006b31d50ca41006aadd50ca41006a29d50ca4100cbbb6e9c64100597b2e9c6410058f2e95064100683f9d5064100effaa14c641006fff1d4c641006f7e9d4c641005e39d50c641005db1d50c641005d29d50c64100b87b7288641004c7b2e8864100af7b7148641004b72e94864100eafaa14864100ea72a148641007dff9d48641007d7b5d48641007cfb1d48641007c72dd48641007bfa9d4864100df6a1508641004ebdd508641004e39d508641004db1d508641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1017af4fa1ca8100eae19768ac100ea619728ac100de9d5328ac1010f6e0f28ac100ed5d8f28ac100eddd4f28ac100ccee971cac1016c6a171cac100dee1971cac100cb6e931cac100caee8f1cac1010d29cf1cac100c9ee9710ac101696a1710ac100e95d4f10ac1016aee721ca8100dae196e8ac100cf1d52e8ac100df5d4ee8ac100d96196dcac100fee0ee9ca81015fd96e1ca81015f652e1ca81015ee4ee1ca81015e54ee1ca8100fc60ee94a8100fbe0ee90a8100fb60edd0a8100cce1969cac1015961529cac10158e14e9cac100d8dd4e90ac1014fe169d0a8100f860e9d0a8100efe0e950a810158d4d19661ca81015854c99261ca81014fd4c15261ca81014f54b98e61ca81014ed4b14e61ca81014e54a90e61ca81014dcbe594e1cac1014d590e1cac100bd594e14ac100a9ee9f1c6c100a96e8b1c6c100ebedcb1c6c100a86e8b106c100c85d4f086c1013f61529c6c1013ee14a9c6c100b9194a9c6c1013c98a61c68100b861969c2c1012c21d29c2c1013c61529c2c1013be14a9c2c100dc60ca9c2c100bb5d4e842c1013908661c28100cdd485d02c100a9150dc42c1013a88595028100cad0a3fb6e624100fb7fb729e4101093fb6e9e41008effb2e9e4101083fb6e1e41012dffb2a1641012d4f8fb72a1641012ccfebb6ea1641012c48c7b2ea1641009ebfb299641 0x1011df2eb9d6c1018f36e79d6c1018877239d6c1018e36e39d6c101bbf6a39d6c101bb72a39d6c1018cb6db9d6c1012d329b9d6c1012cf21b9d6c1012c6a1b9d6c101b8ea3b1d681018965b72d6810188d2ae1b72d681012a61b7296810129e1b6e9681012961b71d6810128e1b6dd681012861b69d681019d65b61d681011f10c6e9b296c101abd0beea31d6c1011e10b6e9b1d6c1011dee1b1d6c1011d6a1b1d6c1011ce1b29d6810199ee721d681019951ba9b21d6810198e5b21d681011ae1ae9d681018fe5ae1d681016a7b73dd2c100fe72ebdd2c10169771fb12c1019d6a17b12c1016eb6dfa92c1016e36d7a92c1015f772b9d2c1016d36eb9d2c100faf2eb9d2c1016c36d79d2c10199ea179d2c1016b36fb19281016ab6fa99281016a36fa1928100efee971d2c1017d2a571d2c1018eea171d2c10128e62e9d281018fa5ad95281010ddd7fb4e81010d5d7e58e81010bddb6e4e81012e65361ce81010bedd728ec100fe5d9728ec100fa1d5328ec100fce196e8ec100fcdd96e8ec100f89d52e8ec1012ae56e1ce81012a652e1ce8100fa61969cec1017ee1529cec10128d7d19661ce81012857c99261ce81011fd7c15261ce81016c992614e8101185d7f28a81017bea17b0ac1014d36d7a8ac1013e772b9cac1014c36e39cac1014bb6d79cac101796a179cac10178ea1790ac1) (cond (Nat.blt j 7) 0x1015ddca58c58a6e5b1d6c1b96ca5b05f94ffcdf4a183f72a20100eca850403ba3a212a6a862456642a6fc00eac5bdadcfec00feca68045cc3fb2a2010feca78055c5c9403b21d410fec758042a428c1a43f6a0e010fda868043f6e4e010fdb968053d4ee4e84194c82013f80fda758065ae9d6814be0965218064ee9ca815386e601cbbb6ff2ac101cb36fb2a681018af727fa2c1018af6e7fa2c101897b67f22c101c93b6fea2c101887b67ea2c101887727ea2c1017f767fb2281017fee7f72281017e767fae281017df67f2e281017d767faa281017dee7f6a281017d5bcb6e7b62c1017cdbc36e7b22c1017bdad7727aa2c1017bdbb36e7aa2c1017b72e7aa2c10179f67b2e28101b9b6fb2a2810178f67b2a2810178767aea2810178ee772a28101caea772a281013d72ebf9ec101aebb6ff1ec101ae3b6fe9ec101adb6ebb1ec101ad36e7b1ec101acb6e3b1ec101c9b6a3b1ec101abb6e7a9ec1019cf723a9ec101aab6e3a9ec101aa36fb29e8101a9b6e79dac101a936fb29a8101a8b6fb21a810199f73aa1a81019fb6faa1a81019f36fa9da8101aeee721da81013f7a1be96c1019dbb6fdd6c1012b72ebdd6c101cafaa3dd6c101ca72a3dd6c1013cba9bdd6c1013c6a1bdd6c101c8ea3f9d681018bf723a96c1018b771ba96c1013a721ba96c1018a772b9d6c1019836eb9d6c1 0x15ed17f1a5b9ca75a043f6e4a01527b9ca52a041cc04803f728017a05f27a607d0a60a500fda840439d7b58098f02ac5850f41983bc06f67f7722061c50b9df97d01811889983f6dd6017b76ab5eb5f5339279076680194848173000fb964041c100a35a70fb621804cf0026190813372770e912700b6324043ed90a01731a86e74b051916b2db214e81b6ca54a04b0fd8538061729ca816723e0854d72b04ca5bdc70188ddc1789dd81b42e19f81d81d5d5be79a91c6f40618d100e75450480651bb594c41a82fc3f4ffd5a50b4fd43f2952010772c1e90f11b169019c3f214e01703ee592013ba26a324726e7421090550e9cac16f066a854c72b0406ac7685ba76e0650b06760c808c901c050f057801aac700c752505ba818395b4766cb9652905f065210804fd15d03f729e0106200eca750406b97615b376778198306766906d22d4214257006b831d816c9d99d34e67406500a8323041956b45bc2bc19c600ec7530403b1d4417003b295410fdca580553ff66322701ce83f6e56010615a73d24fb06527fb95c72b04b983f721a010952108055b039807355a773b4803f6a08100fca860599d9060dc557757557b17f0fca75804d12c4b60fca528054869c2c101cbd685cd4c0772f30fb9538055f018387267227202f42f00943108043ee58e01111a91a03f71d60112b4ed4ae4f1cac1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x5fb4f84ef53843bdbac02e58c010696e86dadc8720520ea54329048a47cea5b9d6c17f73faa6813e10dc9638042e590e0196ca54a040407f772bf9ec1560011b46edbc58c53d5fa407f066606c00fdca40403f7298142e195890072060a14f8213e4a21b86d8b8076515fb598d5841c4182753d42d63b06b0f50600b50610624b10637a511bd439839c0371d441cafdc5a0404f64f00671e45b80650a101d850a58ddfa5db418bc062e91e5e4ad0819c3c4cf590e30b06f12b5010a18d84e02610c12983d0067a76b1375b9060b04cd8fd9b5a90e8cb8c2902d94860177a5fc4b44e4005320306db29d68143237a101d81e9da8dd1b913a8190c82017792e5b4c853a041dd1d048806397e11ef1eb0ab0fdb638051c81b006a13ff7bf63142162d6356376650638d4cc18dfe54bd17e912f060f54a4c621ea5210904039d95411ed1b700a532506db294a811710ba864806d3294e810fdb628059d5db878b65b9d6c13a1061ddc8c36590e016223740b64218040622678062f9eb1ea1e90de8ddacf214a810a7082a03cc6d50b53bdacc0122b9ca86a06e5b5d6c11e06b84ec01c9cfbcd0b60b70fdb94806e72a0a8100a8321051c2e5328ec176311df5ddee4f28ac100a8213053ac05ec5ea5f00a11a20fea75805abee72952815bc7407a55f77ab0a25f30ed5861418a93690781f50775e7 0x4052f2ed7f3ec421090401bb1b7062c853479c267b10ebdfbc01ba062c46d84061e8187016716815c9cd99ff95892b02c41862060f90d10b01d9ce90a090642108045e49c53a5795ecc01b8062bc6d003b21dc1061dc186d1642478c596e76a1a817233627fa53e0639803b215c16a7473675ec52109049909b17e83fb2a6017a9a96c75b04031d09416ef2fb2f933f7ab79fedab509c185ceea5314ac101c85ef86bc18a61a900ed8770418bc06f1819625ae06e405cb6ffb2681dbfea9a04b52e0a02361f26f94c194185ba8ff8ce818307ea7f646a07f6644225f00a100e732505c7374c039d0d414d801ef460818310f653f3f576101df1de86a18a8da0187d061fc186666e66000a752504029d8941141945a02cee729da810dbc8533119fa4fe406f61a47b8626364061e4187b0782341ea0b9520805bc0fbccbc3c1f9d9a58ecfdc03fa1d4106116495ca72a0437254e0101db5bc45fc18ad00db98505f064d019325643f279467043c07107222822e2325e20731e400b953405dcdba9ede4f294a810fec9380725b9d6c13cfb1ee2db294e816b50fecb680592e14e817e13ed2050bd005421005525086811402e55101005cc18312b1cb9e74b05db02e50860166d01bea53294a810dc9438044e881f0a94e72b0589406ec1c518016b2c186057143b061e4182b43d060a419257f37ef) (cond (Nat.blt j 11) 0x418a83f0b94c73b06d3194e810db9648045887a07eed971cac17a700db764076ffb1a81dbfea7a07197a8ac1400060b4186806185cf418697bf6ff00a721304186c066e44f418c7a5c6f800ca72604032e88c143000c7325040329cd81450f9da1bd8032e9cc117e0f438032e1c41549c9fb1d91cf802e14841853b72b04cd90f0183600a7533057ac7ac18793e1864ba3b043721920117fa94c641fea210904acf2d7a8ac11f82ee06a0018fe1ffdcfea7a041a25b71d6810018fb22873e43c3ac7aa061bb2fa9d6815e100183306a06380186806198197e3a23b47300dc95480436e5520195ca73a06e5728ec13a4683fb2e6016e5cb8ea7b040060b43fb1c6011b00fec768045a80329c48100a721107b288424100ca32504f9cdc4183b01be9fa8182a5627018f1063bcd5603f63ea39b8003b2e94100feca405ad1ad81b803fb2d011a60fec74804698b6f21e0203faa0e010fea868050b86b0537e060e96a1e815881826571d084241437ba7ec4b0436e9d6011a824694049eb0b1313069cd22238f01fe9efc18e67ff3bf6ab17e1b953700cba8004032e1dc16ab00b7525045f018e16b206200a732504f9d9ad4c4d2dddd5fc182f1468d4dc36ea1a01dbfecaa047ec3a252e9ce810097a3b9fec7a04db818265600ae0b03741270fd9648045f25b6dd6811f6dbfec7a043f6ea201 0x1cb5e72b04a00b65210418a30018e1062e9ed818a60609018e6068cc6dc2f498c2d9dc92b01f83e05cc2801fc2bd4a94981c0a12c85ba72a053cd4ee9ca811bd060d1fa1ee82ca52e14e8126a063dc186726b6654ed65ca72a04688032d95810dc6538072faa1a81dcfe76a051a9d880061f418b8062c5eb418b9062f41a2a1ae0b423a0ad7690730744a30750760a64b37bd76b5211f407276f065f819401950c01061801838061181f841b24ec3832aa7b23b00ab06081ee9e062fba90842417dc4e300187a0fea74804183d065e87c03ac29c61c8b8923d4b6ffaa281060800061dde9c18b2062ac3a41a241a847d06f0700a04f700954300436e50e01060c4183906b06c4ab7b57c1bc7b130a30fecb58044a43fb2e20137f1ac228b9ca74a06e1728ac14e12350db963804032909413d3b418b9b6c543a0470618b6ffb2281c87ea4b04186e4018aeb54ca2b07153a8ac11b6ffb168100adae1f292c100db8540418680db5438049b54c72b0418a600196473127177922a37796ba74a052c81c403a9094177fcb7ea4b06152dcac185b742a0418a0a7421090401291241630601f137032c781a81ac032e15017802e148c1001839061d0186d7697b7061d5cace061e419e616a0701f60697253d043f45206246f00b7655042a92e036e54e014bb1ae2c1943fb2d2010eb16f5fe062b018aa)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12e376262c421a70b055b40290c94126c26846006b96ba43a0418a3065958ee90a810018f7063c5fb49b8193700cb98504c9111b131390ae89a031ce568200064a418f50707eb2018b1561064dc1a7b0659558c193506a888984b0ac8495f849b059c48c6a828d02cae429836e14e01302a15c8193eb6ca83a048ef21790ac1c85e74b07f9084241262ca7fe4b0558c0064a41922063b8494aac1a5d91f90192e069ec7fc3f9ee89943985812a92903e418fa00542110490fb1a207bb95c73b06e171cac1064e436e1520153814ab81ec2e36ff2a28107d5675634a3064cc7c4193f2316ab23cc85e72b048c5eb32bf9d681009ec7c8ab94c001374a10f00fc2a206073b47b064946c84512060c72e79d6c16da98ab0193aecb9659051f42c40063d9fc8183e0f927f75ce11e018ee00cba7705ebdedc1921069c01a6e1f20f17ad4bf4e71ae00b865107b2e14a410a66c19b27f74f74692a7064bc3064d51e42f82fc26af7a33a960ae4ebc4ac0060906a4be832be019fc73818250018f0008432204193184ba53a051d294f1cac112596dca5a04022a643b72b061ae95281061bc07ea7f87aa063d25ae1528100b854205ff8927a1a946a06489481096b853a041925673cb6e75b04183a7f81660964318043e590e0176e96fe75a04258c420177063b521a04401e813d0372a1a0117476d475 0x100187606acd9985f819f65e4067b819f4067e81941b26233749e9d995f018a645f98c32f00cba7105cc59d57f57ec02a1d0c193b652a0419e32c18fbec743290470649818fe06af0f412d01a35061ea4ee94a8143b294864140254d80ce8df10a9fc8042f0a8cb5e74b048a7f9d0ca4101bf8fd850a0061d00061ac193b681afb0678d8ec19e9489bdced5c4187b173067ac19ef00a752105f99f89093b852a0436fb721cb8e75b051a8187001606bdc03b2dd416ea7b61a8067f96d07f488c18fa063c8e008542507b2e1524100b854305d9568c19b506898186b863b72b0437218e0117fa948641fea420904f8f2d7a92c13283fe0c0068b84c8cbc4cc3f658e0100183b1637b3281aeb066cd8ac19b993ba82a048f9ca9580186a7aa56a17c067c819ba5a81f1066f84063ba5b29d68173b1380619c49a14ae86c106691f897b80060dc672d13f7af1f46ef6e5543ba2b050c018720fec868044b7b21486417a60dc85480470018a01741ef065899e8706ba019b6066c89ecaa56916801ab806ad95e8025508410ad2b10b257b063954fdbf5b950d48428100a765504afc2590c2015a42216782b85682bb7aa7a64301a6428060d84b03f84b773faa28177f001930061ac193c06aa48b45b84ccae44b1fa01ddfc9d98f06a8819740638018be062e0196c57e56856a0a8064f88181832) (cond (Nat.blt j 15) 0x10bd0db8528045800066941af81fd0aa06dad8ac5d418af2e40628418a9451bd8b44dee72a1281843a72b0418a90628cda41875471673eca74090419419aa224201974cb97409041afd0b2073062bc1963098421804be6e131cac12bc0db8438042f04e02fb2139cac10619c03372419ac2818aa0019bc1792bb3652b0b9c852a06e5b1cec13342ab185aee729928143c067a819a83819f2643a72b0418a506d064dc5864c72b040066d818ab07a061eccec186717347d47f6651ed1b33373381a94a37ed27e1e2065f478c7dccfcaa93c6e5b1d2c11660668019ee06289880259086010ba6438069931cac1007a01d41b365f6160068a81a26068917e048901a429ce9ce09a51e00372a18110343508cc86f5df4ce1d01cd9ce11d8036ea10142b1e507206ccd7cc4f5cecab17c44917d43fd0ddfec9fcb9832aa063510f53127336007901c41b325f213c306801a2619ce8aac481cd91e1cd01a225f01231034367fa27e863a72b040283f81a2411cd11d880db8638051c419ff32c1b7ca86329046d401bf06c06cb57b44dc717b4790fecb7805c883e819fc5ea0fd064c019283213224a006b99de8ec8cacd981846e65b6e16811b9cb852190418780fdb868043f6e0e01067a0ea99f11e96b1ff09326006e419f75e50f806cb419fb5e92f706606c9d79c4c42063a4290295cfc192b 0x592e14a81b8ca75a040066c219294ac123c46f4ad1850018f44f807d066b81a6a4f6063c818f800feca504ca418e53660600fea548048e48bcbc52a938192e94a81061b436d90e0107a46400196d2bc26106af43fb6a6013a70ed06eb81e418ee063c818ec063a818e84f24f02ee4c1d12c92064c819241fc401a623c03b2e1417710b64b700b8530044f10ee14a81065ec1a37065fc7cd8ee14a81062f0197413b067c819ac564063c8cf41cb2fa952812e81cbb05845ad9bd1fcad41c8464ca52a0437190e01005a773fa9a81062a69939cac1012bc1cd00b3065f439d90e94ac146ccbea64a040062f91e818e40659018f86244f236d060980062f51e41b7f062e440638c4f652e94e810a72bf063d8dad3c01824001a3b066dc1b2a0bc062ec18d29528418bd37d062a41b7d062dc0214c9416a60638001c8404122d63b1a50e60f82f44e11a6270062c578d4eca7109041dc02a1c4c1066ec8d59105068bc1a2b864a73b04acc36e1920147516b1b74a1001b766361a0062e8bbc18b412e2e27f646c1053636702b81c0066bc1b222270b406dd58d45fc18b92ee062ac18b36d1f58dc585864196f47930d062d418af375062859fce072066dc8c550f226a0e006b921929cac14c036e59010db96280458ea588424162f0db62180419fab6c852a06db210e811019f0066d0c82e171d2c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1065c55d5cec1969065bc19750a3065e41a7b069e41a7753700dba60043fb69a013cd00cba5304a07c7a647a741b81dbb2bf9ec100a870304fe5cb1ca85c819307340dca52805abdce41a6d00e74250436e486015ab067b42e8e92db290a81b85ca4b04197d067c46dd8ee94a8106ac8000edca1051e06b5f01cb43065ac1a6906ef41a6d0658c1d7fb295241067476474743e09a018ae0b65b406799a980065a41a67062cd6dc1a6327f001baf06ad9b881960562064e8193c064f81c8c6bc12c3819fc0bb0630e82c1b7a00eba8204cad4b4cf8c8c03fae94106c062e83b294a015403b2a0814c1b7e0feb968042ea10e01ec8f75b0610f1cac1460b9ec84a0478c006e941bb4064e0197606490193000542120448419f1543b72b0419a06b00098546042b9ad41933535064ac192f064c4193706543f0db9528046f92064a0e94fecaf75b05624036e58812d1914e09dd3a252e94a810d942180403655101d9ea84a0767b1d681a84c72b0418a6001ba752b96ba84a04700a8423052fc9b94bd0ec3fb65a0122c96dba4a0418a362900032e944133a96ba54a0419380019311fb33a3e8064dc0063d818603730dca548040065f019b806480193e063b01922120063f948018f8063e818fc864b72b0419352928c83aaca52109041b3a081a418f2063b8647814d011d43b2a1a012ffb29c241 0x41be7061b9b881860066e0187e00c721304193d066acc9ffb08424100ec52507697b0ac10d22d470c9c1866d85ec2b053fd95b3001afc67e060d13c857264a45f04a3d96ec5b05487aebf1ec13261f14b8b85ec2b0402ffd9ea86a053e41a2e47e001a340e8071d819b6066d019b200c7655056dc1941d99bc606fd41bf35bd07d0ba3b82fc4bd3b673b56d2a306ca43e0036e5081067e08469068af67b1da81d9ec86a041926864c73b04006db81ae406007166a138071c1cd08d419aa0f5066c16d019ae066d0388f283b29d6010eca828042d53893813a019a43bf0fb0fed948043803dd6cc1a31182c8eb9bc559436e9920113006c8253694e8194dba3a076bb1d6816af06494006d9803b728c10eca548055e8fe43fb61a0106be763b2968194d853a040066c98f04a81c62065f039c197a065f819a60b007252852c4ae071270246fa52109050b82a49ecee96ad6cc19e5066e42ac7fc1af57270b70ec8648041a3400fec850419d3fed3214a815ee2c0066b58dc9ad037e0c1af10e006784ed8ea4ee0295ce55219650a040066ace0ba257a41a2f20a0019aa065c819760a85204a40dc9528052941a01a4c065f41979070e40325944107842dec6f75b041fc19bb4240693780b00c942180653294e815e106ba436d0860143ba52a06d3294a81068980066841bbe070c4196b0b6) (cond (Nat.blt j 19) 0x1072f04fdb440150c841282068881941c3107e560063d049c1af062a001b6713d06dac1cba6418770074212041cbc072881b6c008542105dd5dcc1ae5420063b418ebca54329057b98c0372a120153b17f122098431804036e5801436521a043f01abe1ac171001b3f06d94713506e06d8c1c6506152b06fc44d92f1dfccb81cb244186f061ec1c3642636a12a00da8620487a8722062801f819f8062065f81abe06356406399b9019a56e9ca8157b0d95218044c43d992e9ca810fa1a796d854a04077912f06806cf41c3f6d494ca01cac061a4187506dcc1b71281b6d06dac183d6b56ad4e52158c6070c002ea18013630dca76804036e190153c067c01a6f65ba72a04006cd04a818c1b38070e9652006f984ac1ca718187476252c2ed067b81b3b68842416796e9441cc0070e1407294406188197200eca7405bd5bddbf49b41d84f80068901b2806da9ab81b681267c1b34070d924fc06f8849c1ca3feca52904183f00cba5704f26a52652400fed94041943b2536e0e810fe9648059c402e0c9412ea1c500fec75041969066c6d4f1cac16b694db53a0407344b273806bf01b2a071e4596ec75a04187177b7ca30006c90af419be066ab63b29e815376fd0635e101cc1c812b94a25b6e9681001b2006bfc3d8f06c901c26fec8529053ac1b3967d2b106cdc1bb10f6071c8032948c1 0x43841bb6072d0c071906a44c8691cb81be667606ab81ecb5cdac1a666cde1973a5a60ea1710ac666b53ca2b0402aa32400dc7210403728941001bef06f941be71a306abcbbdefd20698c1a61596fc181da614f28ac164db83a075bb216810fed64804006e9c1b6c181bae7e817e070902dc1bac060072a823773b23f27b672053406ef0316c00fc168c006da9ee0fc00329d40106efdc8c1bbd0729c2d01ba917b070dccdc5f14c0a90494183f06ab7b2bf1ec10fc2e6068c81a2c32f27e7325780bc16307e63807d001a776c1ba90b206e9dfa442a7068f41a357b37b106c8c19291344ba16863306acc18295732f31641ef0064321046cc7d81b2006dd818cc59482814f5001b6406e99f802bc5d81bfc0cfa83729ca017ad3e752b36e163001a7206f801b7e06b80cf01ba45d60ad06e881cf100a542105ef45cc029c80c1335068d01a32068c01a220feda78041c6077556b069fcda81a2decbfa7b05116cfeca42907fb28824133e738081924063e88f99b84f16e01a7452406ac4599de09cd6a8006aa82981b7b073a803a949417b6070ed598d945b01afe06be81af60d95438044e57ae15328ac12fa00a7545041a751c4c84b7657a8ac1d9ecb5a0767b21681066c002548481ec8fa7b04bac3a9d899981a68000372580196dc85a058fd5ec0071b02803a818f606bc8006dbc1e01b6d)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x7dd08424106f9c1be506f8c2ea10a01ecaf74b07aa3dd2c16a2061f0032e90c10dca4280579818a80608018ac17222b06cf8496e7290a81172173b8ca42a041bf806bb81b6207594200c9c1c232e02bd06fe4182306dccc943001ae63ad12106fd87a079019260759439018b0064b81d63074d01be406f801b7a06cbd5f9eb1fa01aee64506a998060881820069e8bb52e58b98c1df81b2906caccd5006d8023fd380070a402590d81060e8c981a741b53293d8ee08681001ae23a906ef1f981af20fd57a7e47a606f80b987901c6a06fc818ac068074c8ef41b2900feca30403f2e8411be00fba730403f29cc100fea73041c0406c07084206c882d188d7ec1f1cfdae41af1001abc3a37be06b91e91fa065fad9ecb6a042f03fc006ea10c42c98981aff001be406fa418f9064841d36069e4b3ef7f57f32e4069b4b8188c1aed77106bfa52ea0e813263f1b65ca2b05fd419e906bbe0869c2c1061a992e08681415320a0425904201001c201b0067ecaf72b0418803e9c8817ea00fea7704bdc1a63765001bba2b432e0be202fc006ec41aad06ee46bc1c350e806ef41c41cbb4c1c6506fcdcdc3725920136a06fc01bbe0054324041c691ae074a12b1fcdccdabd4c44ddaac3594860106fa81abefeca32904032e8cc172606ae0833f0cab8ca02e003b289410b8001bf406ec86a01a81c2e 0x116600fc8750403b109417e5257b59857d436e9ca0185db72a051b83b6582010ed8538055edfba8a05ee01c74067881bba065f01c601be225a9d0281ba7fc4b04006fedecc1c6b061ecf941ce9061a41c3b065cd2842c08b85439061b769fb12c196da75a047d18bd0e1780dd43e56f4c983e8e88614006fe01c341c67b0071a01878070e0197047e43f1ff074e01d36065b018247f81365e2138069d18803b04e58e8f886e3f10842417b95be0f70ba7408050cc79c3dfa9ff12c11f0d9ea75a040070cc196b070856ecc9c183d43a1fa074c419670e75bd001caa2200840c1c325ba06588183c37166a06d9401018eb1425b9070060edc3690638c0075b81bfa06be09e01bb4063a85bc7cc006fbd1d5e9c1c3f061bc2b47bcee418bf47313a003f06f81d7d06ba81c2e001bed07085e941c3d1a1065ec18e7060ed1cc6076c4ccc1c63071008543705e985ac18bc062f8ee81c2c3357205a25b30ed96480418e306387b7f2e6815fa321fcb852904006be01be617c06ab3b2bf5ec106ab51b818e900cba630402e9d80106bfc1ab3062fc51f30619c30709c183106e8419a51b253866b06cc479d7c418b737113007a1e20709402ea18814e763e075c41afc061a81c47d4bc54b5eb01b6e400074c01af3feca749049fc1be41ea177062a818bc00cba83047bc1ae906b9cb9d0861c2c1) (cond (Nat.blt j 23) 0x10ed8628043b618e010ed864804c84ae81cbd0739c02594d012e80ed843804500cba55072d48424184db52a04b9c1b744aa59ef80201cab06db41bab06ce46d81d2107a06dac1b671c3b2a0e01064d01a41ab8062f802dd094167d5836e94a01070917d6176dd28100ba703041aa401d9dbb5db58bd2b00071fd2a81b3e36306d0737f8072d018b208f80dc59d81da47c6899b0006cf4d881b01d3e097f5e6a7001d20071f41b3c36106b343dc0108414106da529dfd41cb1062bc1c01bc6ec03b2a1016746720ec8538048e8db217150a813a700ca547072908424185ba42a04317767d0659ddfc5bc18adfe7420904006ed41cf706cccce01a06cd9c47f8188021949c10c3b41b6086a542a041941de606185ea52a1d001cf4071c41c3606d992f01b303350651a837606c911f1f7ea0729818a40641b0077941926459a99a0d8cec8192a141c78062881bf20c183406c8003f29d416732955c01700dba548041a5699fb41ca900192606ce81c382418a40744707682a61217710a814ca069d5da4cdc36e90a01001b37070d50871c2c1601a6a85dc74a04fedfca8a04500fca45041a6f0723310019a2064e002e9d0c1064c492ccedfcb8a04db85c42b051001b36070981c6206dd4f074d5551ef81c76061d01c66065f92b05e0d981af446b074bc197a060c8182672e16606bc0031d5141 0x419a50668d2a819a70699427b1113d81a6f33f071cc1c6b361078a5ed5afc64b51eb066d41821001e740758019320653108041d61064bd8f41d3d064ac1aa106a9c2a9bac1c7167f4fa1001c19a0281d3c064a9eb836ea0e014f27376a10ed9638042072d019204b01e6066c1ff0006ee4710197d7ab4f0074f5eb47f8cb41c632f64fd076d819a1074e4ce4cedebdcad28c197b06af41c655fc2ab0771b872dcb54219042861b6d5281580072984074d81924065d90dc1d3a064a10c81d38064991c01d3c074d14b1ee19be52e9ca8166c0709c25084201072b81c6806af81aba5f75770602a63fc2743346b6336001cbe0728d4a53a41801ce306e8c1b7f065b47b81d390b21f57caa9ad4f2f8119b41977fca7409041b818bc7b485ba74a05fe41b6b07094bac1ca72ea06ea41cf72fc2f92fd2fe01d073801ba07a41eb06df01fc31ca081e5c901ae4658b40072e81c7f701cbf1ea074d42b81b7f06dedb58196907e06bb418f35251f17a30dba628045201cc1a81b684faed8f75b05abcbc892a44e37a32f12e70728c036151012e506e9036108601073c4bdcbccbe001e506dd9bf01b7c76c774381ab886db52a054072dd8869c2c1001cb2077901cab06e9d40085327041e01cb6065801d41ae4333077b87841d2c0a506dd81b7248d063a83b2a120127c6f700853200418fc4ba))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x48a88b80073d419819f90778cca0182957b6bc065841d77068cc1e6f073065b59b8c9c1ebb0769c19790690769419730658c1da30c1b3d06ba4192315cddcec64222092db2f0288c41af9001cf4065326072076901972072801eba076981978068065881da2076a15e81ab4072e01cb0065b01e6e068c8196066d075d8b078fc031d48c106cec1ae706487fb21524106bd3fb148641fec420905be2a5b716c14a03226b60608f697b12c17307343fbb85ec4b0434cba24f694a8122806bc007212312323e06e9001cea068075f81aaa072981a28072a01cac072b81d7a065a018686cbf01da2071d81d7c57000fc7520403f71dc100fec77041a77069d6a5b5d6c15ab7ac2d7b003658c8100fd960043fb58e0100fdb64075bb1d681151c9aa19d819b70718dbc5f9c236f528373371001c7c067f81d6e3b7072901938639075a01aaa067b01976065d20a9d06813a707597b1d0424133201ba54f819f5001cbc078a4d2ef675071e01928074f9a072801934635075b0193a075901d6a562076883fb64e012b646c00da93204036e4c8193da82a052f9ea19fe4ed50a815eb141aa10678cbfe4e9d0a81074e81f41b727feb52c71b064f6d4a81001c6f078b41c7710b951075864f6e8a811ee06588182406a81fb01d38fec410904006f80e07580192e075881d6407598b076f4032e9d41 0x59f162f932b00dca7504dc01dac06f901df05ef5f1060a81db016562b0718019aeb82c71b058ba4f6e0a8162c06c001d250a307bac1db90669dad4c06bfc1827076cc1db50668c1d8cdc197d67e072c5680b4b66ba0729cff16adbb01afd076b41b2d060b48076955b1ef5d9c1aef3e524a001e73077882881db82d9dc9fc9f81dac07ba819a66b406bf81826076c81db4066881d4cd8197c67d072c15fca4b56b907298fed8e018e02f206bf02c1ce11f1cd8df01a8bfced0ed8452a060a819f0072a01be0066c05073065a1ef00079c850a1076ac1ee9076dc19a56b3281afd060941db1076cc19a1074335065ed9f01caf57e252d1ae01ca53fa637062fcbc59d81afb3315607250fea848049f4182a3b23f737a73673452809843080419cecc19ed0609c1bbd0729419ada52c71b041bc19647b8001cff07d07b941db306685abc606be41821076b41daf065f41c0cc41977678072ad5e854b06b407284fd9695b981af70769c1b255eb7ed7eb075fccb5598c99edc1ae9a82c71b04efbfb1c424152a710a0407276e75e7329001accb01e01daa065e01cb6092adc99c895b41a320bb328001cf9072d41a37072dc1a8cac1dc1da957f6e0067bc56ae071ec37297ff09a3a75603ab3a9001c76264069076076a01976609996500072cc3067ec1de50683290750769c1975227703fa58e01) (cond (Nat.blt j 27) 0x419e46f2381d2606cf0186607b801c2006cb01a2e2b74653e6001cbf071c440bf07c9c1df50678dbc4d074941b39060b41b3b061a41cba6617b34ed2ad6b4072e01b82c8dcc1def7752af331c7ea81a04190bcd9dc1de412e0738802a1c44172806ca40072f02f019a86b7077b8fb81f24077c819e06ee281d2206ce01866072dc1b3663e7b04ea06c901c7e6b106b0af370077b0032dc4c1543b71b041ca8ecbf75b0420a176b76f06184cacfb59c9fec1cbd423724067c419e5001cb80b8077b86073f81b20071e819e806690025949010962108042a41cb107bf819ba6e806cc18e1ea81e2636b6f1077801de60a00a17213f666c06789ff819e4862a71b04b0a693b862a04c7ee4a0071f80074d41ea4071941ea20620a63670b30779419b3073841efb077a419b76e50779c19b5076f41de35bb066b5ab9c063c41b2f06cb5aa0c8c18375b06d3fd398cd402e594416fb6e97fa068a81cb642b66849044c93fb2886412cb98cd54a8dec19e900ba54204fc8b00ba720041db53f9071f50881bed7f100cb85105f8073e04203e286ca54a041835479073a41c7573f071de10edcac10743a4f6d8a81436210a06d8b1c6c1001e77074a82a01ef0076f819ac6ba441b2206c901dba066a01eccf019a26a3072d969504bb6bf072b01db85b0076f019aa4f432a187feca7190419bf3f17e9 0x1b9c742a07b1fe92c10195c193a077c81a223b40c1a20078c81c78071d0bb41ea707a8ded9eb81c15b0197eb95ca2b04ddca88054f064e01df0081eeb065f0da01b9ea1ed14c41ea576706cf00061b5cd1ead4c00073f135403dd95413af07ab803658d41077a052ea00fc76304b9c197500fc756041a003fb14c118afc1c6f074f41e2d06cf403c1cf607aa4ea8ab01bf400fe753040329c84100ca723059ef67b29e81074e01ced1bf5fc078a11d81b3c002079f80241bfe008075c50e001c1dab00a7321040141daa00a72150400c1da8561002077a48b00073a03a01f30077f81dfa077e019ec6fa0bb37c077581d74074b81ce30738419b606d901b622b6061b19a9ef13d871427330b2073b02c032b833206f98ae46001ce7541d2d0e707b9c1dfd07cbc19eb6f906d8c186b199b019ef46c46a5b0101ce206d859a5eed3d41d73066d41ce00760ba37b077dc1df921eac19ff06f9450d0c42c41ceb0afb9c854a04adccc000e507cb41dfb067a5bdd3074ac1b61061a441a4071fc1def07b959a819ed46a068cc2e0de41ac1842ea18e01077d81be2863c72b05ae01b3d5ac7fd501cb1072f01c81df306095606032d0ab2b4001ce207ac50072f43881f2a077e019e66f4074a01b3c6647b606cf82d41df2066b8c347102a82b1cb433ac381de893d862a041bff060ec00e007ca01df6)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1065a4182900db766041d3d072f81eed341d6e072d81d6a0758402e5940100b963704032e59416fe00b6535041ce87ac067f08f9976dca8100eb86207f28842410ed65380403b619811b4001df6075c01b41c4707a9049849036e4c20100b97300402dd4d41074f41e6f079b41e6b068f41a3b068e40250c0815a456b063984b5dbc1d7e06e881aa65fa6f3fca710905e8c006606f074e9fb81e78141aa87ae7aa00feda5041eb607ad003f21dc1070e01ca6079a01e6606da01a3406cf159f67a9da8176a074b0006b074d8f9840fc7e07bc07ad4cd81ca6070d803faa0416263403f2a081001a0f8cc196077f422ff070b4a71d075d4af41b711fc079940074f81d6206506707b84031d8d41066a4031d4c4107c6c1ca4079881e6006dbbfb14ca41075c4bcc00616c19283be0748c1964077f05101e3c078d81a2a065f03658c201358840194c08106699ec81e14edef9dc41eaf070880060781a293bb071fc1c7b2f407ab81eaa7bd7b507757306694937f2aa001cf77c1960077e01a283ba06fc01c2473d4d4065a003fb29c1070a41ea87b35385755710689419613a71c1e37077f49c41cab067dc9d49995accfc3105001cf574ee09073f4193e077d81a26141bee07089ced148ac8ed0182c7b25375745700689019603a6181e36077f09c01caa067d89d09955a8cfbe9084241 0x4be01a7e5e0101d6c2275f0079c02a97cb2dfe92c196b742a040078ac3881cfb061ad9c195e71d7941e2d5ef079b4181785fedfcb5a040078a41e270e0073e4186900b7625057e01d7d66d07c95ff81cfe07af819e40ed95480403654d41079d01aaa1447ee068f8a801901d3e067cb8fa7b07b7f2da81002e81cf92340749cdd4066f42223806fa819bc079e00078f01e210999818fb2091c1d7229f079c44002dc2bc1cf600db852047fc1e3f0748c1931429074dc00ed8528047fc3b615201073d97e41bba7e44b2079c88c819b6002c81dfb078d81d6a00b7325058fc18f400ed864041d6a65db73a041e68073b81dbc3f82e2073f01a68078e16a87e07e8a5f5301d36356c81e3a077e96f000c1e2f00b9734040077bc1e2d0769c2b01d640aa00b9837059075d81d7869d07ae84f04e97073a81ce407bc418347e800db754041de72419ab6600798c8a41a73066b402e54c015bc079a01da272b2bc069881bba5ae0925a85a4078d16b16d81df4001d600768c2982a01e29581d77501cbf681eb71391370738418310739c1d731c19a9079841a715bb72a073d41e311f1072cc1a6100ba42505663d226066a81e6606ee0ae81ef57ba1e5076f803b6150187dba4a043b550e01077bd536dca815b0078b800788c288280e072ed407abc3fae4e0107ac04c84c01ee77be076fbae3e9ec1) (cond (Nat.blt j 31) 0x41aed1ad56a93d852a0559d3f4007106f9c1feb078a41eb506b958bc40800700fb0f3464060ac1d3a00b9634041ef306b840076c43dc3e41b81fe807ac81eba311d01aa232c06ff81bfa06ac8307490c8516265e8227074c0c941e6493b742a057ec197f061c531a7001df206c0f60f007f981eb006ac0029081c1069fc1bf9062b41bfb07d918f41be706fdc1e2306adc1dfb251c41eef7b806af474f537b064bd4b41cb9069d614ee8ac1854ba2b05aa81eb907afc18ad06c8d1affb28424152d52eb52ca1b0765ba96c1065e869c68000ee075a51ac1f2a078acca01fbf07aa41df5077dd0d05d4186d177127feca40904bad8bcba475652fb3f2061a000630e60e70ed069dc1bb906cbc407ff41eeb07ba41ee706aec1ab51ab5e8081dfb06abdff9ec01c2d061dc1c3b07cd03060b41a6d1ae072c4dcc00e50ed06ff81bf4065a19d95b41d6e060811801cbc00391a89ff06b01c2b060ac1f32001803ac1e6f078d03a41a7406cb01eea074a81d24073d81f3907cc41874060a8307489b679545064b84881d0e983b29d2017fd22807885b06507691c07107a8d606a8c19c1901a01981e75078d57dc00e300ba325041d71075ac1a67066f41ea10039dc078c01d7f763075981d6c074801f2d060981870074981a7006ca19d41df893db72a04f1c1fb5077cc1deb079fd9f10bc3b658a01 (cond (Nat.blt j 32) 0x106bf01f2436b27100ca5450519c5e41aa737566f12706cac03654d0100dcb7105bd8371d0a014a312647e001df60788d15d013c35670f10282d07bdc1b2767106bdc1e63076ac1ee72703710639c187b079ec30e70ad63907d077941dbf2a006b07ba448d9ac1ee1add0a81001df45153912da061e418e50a608282b07bd41af50b636f061bc9e81e730b70b80b907a9c2e99a41ee700e44d1d7209294419139076a168c1a60071b1abc407cf818e4ed9fa7b04187767307d0a2079dc1df895db73a04186a0ba07bc01aba0e00e106c981dba0e30e407e07f2772fc0e2004d9607bd42865325085bcbb004cd1418f012d94db73a04fcc0101e7c077003079f5b880081eb70a3003401d69004410c80201a00201f750080a1063840201f6f00807de80201eac00d97340401c49c1d340061280758401449c1d620041260758c00c4941d6400407ac400c1efa0020a09c00760ff06aa9447c18206ed01bb206ec01c32062e0282e07bf81ebe2ee074b0ed41de164183207deccb41d3806a88dc41dbf2bf138062e83ddc1b0001d43e03f84801beb141a256744d1ec1aa9065ec60768423bb473477137073acad018b707bf56801c27003dc1d03fc1de6481bea07cd91ec1cec06590f904068919cc5076fc1fe6065e81da047a06aa01d3e0f407bf01ce4070981c2c062bb63b1d68157e3b34b13b5 0x400c21c1883e800c90628c00c1e2b00506e1c2dc0141a09edfa76a0400c19818f600207dac00840690cbfc015d069ac1c01f2367d06ccc00819c59db9c00c19108c0081e2e5b2001dfe06368188598191b16465610de41db35ae30283507c9c1e7307bfc1b2f06bfc625388db84ad9cd8d49d01eb1151ac5f41aab0c19ed00b87430419e2077911fc4ad2a44b12900061164060077f1864588189544a0a0cc1efd076c56b07079c5380029d50c1))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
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
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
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
