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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,false),(2493,false)],[(1418,false)],[(3021,true)],[(3038,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004ac19504201003f026084201004e430c84201004dc2cc84201004d424c84201004cc18c84201004c414c84201004bc10c8420101200fedb40400c03fb2d01002f8e00edcb00403003b6e58100a00edb940402003b6e481002d80372e48100400edb8604000000df0403b6e101002bc0372e08100198032a614100198032a5d41001a403ea1d410019c03aa1d4100194036a1d410018c032a1d4100184032a1c4101f00ba87104007d00dcb620401402e5d9010040a80098764040000000f042940261d881002a003aa154100298036a154100290036a144100288032a154100280032a14c1001f8032a144100a07c00a985204008400707900a98500401c02a5d50100607500a8754040101b80261d5010000001fc106b009875204006e00a8651040600372d081001940261d1810018c0261d1010019802a151410019002a150c10019c031951010019402d951010018c02d95081001840259510101f00965420407401d9500100000033c100dcb32040380261cd0101100a85370403c02a14d4101200654340404001950c81011100261c90100f000001f040261c88100400a852504000000bf0402a148c10070087425040000005f040195098100000027c100873250403801cc848100c007321004028018c8481008005321204018014c84010040043212040000008f0400c84081 (cond (Nat.blt j 2) 0x402260dcb7580401740fedb480402220edcb480401700edb9480401fe0dcb9480400b40ba964804016a0edb548040087d401bc226098754804022e0ed654804022c0eb654804022a0d965480402280b96548040086d00225174098654804022317508765480401380fedb380401e60edcb380401340edb9380401e20dcb9380401300edb83804012e0edb6380400740ba963804017f1e909875380400700ba94380401e5098743804013c098643804017409854380401e90b654380401e709654380400fc0edb7280401b80fb97280401e40dc87280401e20eb87280401e01b30e987280401be1b10d987280401bc1af0c987280401ba1ad0b987280401611ab09875280401a9098742804013a09854280401af0c654280401ad0b654280401ab096542804013517f09875180401a7096541804012e0985318040000006f042ea48601002500105a00101a801cc81c100217e0031a00021a1005f05bc261c86010039826188601003f826148601005cc195086010068c2e8c8601006842e4c8601005fc260c8601005f42d8c8601005ec258c8601005e4254c8601005dc194c8601005d42d0c8601005cc250c8601005c4190c8601005bc150c86010039c4c4261d4201004e425950201003802614c201004e04ac261c8201002f026148201004c41950820100494261c4201002d826144201 0x10069771d4c6410068fe9d4c6410068769d4c6410058b9d50c641005831d50c64100da3aa14864100d9b6a14864100d932a148641006cf71d48641006c7a9d48641006bf29d48641004f6a194864100ceaa1508641004bb9d508641004b31d508641007ffb71d4241007f7fa9d4241002e72e9d024100aebea1d024100ae36a1d024100adb2a1d0241003fba9d50241006bbb71cc241006b3fa9cc241003e39d50c241003da9d50c241007bffb5c8241007b7f71c8241007afb71c8241007a7fa9c82410079ff29c824100797729c82410078c1ef2e9c8241005b7f9d44241004869d4c424100389d50c4241001cf2e884241005d7f9c84241005cff5c84241005c7b5c84241005bff1c84241005b7b1c84241005af71c84241005a76dc842410059f2dc8424100597e9c842410058fa9c842410058769c84241004ff29c8424100ac2a1484241003ffdd484241003f79d484241003ef5d484241003e71d484241003de9d484241001e9d5084241009b83fb72e01006f03fb6e601009a83b72e601004803faea601003f86d83b6ea601003f0990372ea601006c83fb6e201009803b72e201006b83fb6de01006b03fb6da01008e83b72da01006a03b6e5a01008d8372e5a01006903b6e1a01008c8372e1a01006ec3721da01008b83b72d601005f03b6e1601008a8372e1601005e03b6dd601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x58e61ca81012c128d4e61ca81012b92850e61ca81012b0a9594e1cac1012a990e1cac100cb69cb1c6c100bbdd4b106c100abdd4f086c1011ea1529c6c1011e214a9c6c1012b5d28c8681011bd8a61c681009cd94e1c6c100bf5c87282c100a85d4f102c100be5c87102c1009f5d4f042c100ce69cb042c100cc5d708428100fc21d29c2c10118a1529c2c10118214a9c2c1009c5d4e842c100ba5c86842c1010d48661c28100aa5485d02c1008b150dc42c1010e485950281009fffb72624100ee3b72a5641010bbfb6a1641010b3b72a1641008abb7299641008a7b72196410109bb6a1524101093b2a152410108b72a15241010806a72ea1524100ffbfaa14a4100ff3b6a14a4100febf2a14a4100fe372a14a4100fd85ff2ea14a41007d7aa194a41007cf2a194a4100fc3aa150a4100fbb2a150a410078bf9d50a4100783b5d50a41006fba9d50a41006f329d50a41009abb720ca4100f8baa14ca4100f832a14ca41007c7f9d4ca41007bfb5d4ca41007b7f1d4ca41007afb1d4ca41007a771d4ca410079f2dd4ca4100797a9d4ca410078f29d4ca41006c69d94ca4100eb2a150ca4100683dd50ca41005fb9d50ca41005f35d50ca41005eb1d50ca41005e29d50ca4100e83b6a1464100dfbaa15064100df36a15064100deb2a150641005bb71d5064100ddbaa14c64100dd32a14c641 0x1571b9c875a04056fb6c875a04056d96c875a0403bb86ba75a04056996b875a0405b6a85f74b0405b4a85ec4b0405b2a85e74b040337ba7dc4b04053aa87dc4b040333ba5dc4b0405aaa85dc4b0405a8a85d74b04032fba5c74b04052ca95c74b0405a2a85c74b0403b375ea83a0403b175e963a040372754dc3b04037b865da3b040422b4d873a040377865ca3b04036a754ca3b040368754c83b0403fab4c873a0403f894b873a04036d865a73b04056a854a73b0403f2563659873a0403f0561649873a0403ee53f549873a040338754ec2b040336754ea2b0402e5ba5dc2b04053ca85dc2b04033b865dc2b04036b753dc2b040536a85d72b0403bab83d72b0403b8a83d72b040530a85d42b0403b4a83d42b04053494d872a04053264d872a040530b3d872a040327865ca2b0402fa754ca2b0403a8b83ca2b040333753ca2b0402a7ba5c72b0404fca85c72b0402fb865c72b04037eb83c72b04037ca83c72b0404f4a85c42b040325753c42b04037683ca72a0404f696c872a0404f4b3c872a04037083ca52a04036e83ca42a04036c83c742a0402ba754ba2b0402f5753ba2b0402e1865b72b0404e693b872a0402bd865a72b0404ba854a72b0404b8853a72b0402e9753a42b0404b485a742a04033883a742a0404b84ab659872a0404b64a9649872a0404b44a7549872a0404b24a5) (cond (Nat.blt j 6) 0x4f8c7b618f1cac1864c73b055dd7ad6b4abd50f1cac1edc7409053fc58c05605701ca08d43c1a8574017ad79ccfc8e54853cea5b716c1015980214c8015e61a424053b52f4f156b00c751504031d48c100c753304031c844100dc52507b714ca41edc2109056f80525eb9fd8b0404ffed9fc8b0404fded9fa8b0404ffeb9fa8b0404fdb9fed8a0404fbb9fec8a0404f3e9fdc8a0404f7b9fdc8a0404efe9fdb8a0404f3b9fea8a0404ebe9fda8a0404efb9fda8a0404e7e9fca8a0404e9dc9ea8b0404e9b9edc8a0405b44e7b9edb8a0404e5b9eda8a0404e3b9eca8a0404e1b9dca8a0405fcda8fe7b0403f5dbafc7b0405f83f3ba8dc7b0405f63f3ba8ca7b0405bfb9c876a040666ea8f75b040664ca8f75b040462ca6f75b040461a86f75b04063ea8fc75a04063cda8e75b04063aca8e75b040638ba8e75b040436ba6e75b040435d86e75b040433a86e75b0406303b7ba8dc5b04042fb86dc5b04042da86dc5b04042bb86da5b040628ca8d75b0406263adba8d75b040424ca6d75b0404223a9ba6d75b040421c86d75b0403ffa86d75b0405e896dcb5a0403fb86dca5a04037fbadc75a0405f6a8dc75a0403f586dc75a0405a3b9d875a0405a1b6d875a04057f96d875a0403edb86ca5b0405ea373ba8c75b0403e8371ba6c75b0403e7b86c75b0403e5a86c75b0403e386ca75a040 0x46d13884981dc1cc1d800fda868043d9480036ea0410654f56ab5256e44f37685b35b15af6351b7603fb1d6010ac1b006d4b412206700b964604ba58b4ab6ca74a06db29d6813bf2bbdc8ea7b0520fdc858061531cac1620a74210907a90842412a6dc7ea4b0404fa6b94e8726edca54906db294e81474edca70907b729d2412ae2ac53a742a06db214e815f6e74210907b7215241421a70b0772b9d2c10fdc838049dc05ba5335ea7315fe57839f4bc4e80a100c7545050a48f49ad2d428d7b429803728941b85dc2b043f729e010603aa37a36c0fda758043ee14e015ea00fba84071d084241ec4210906ebf71e810ba74280769fb12c10124af4b16396376356332a92a7442c43f6a0e010fb9538043ee58e010c1c0eaae5b716c156b00a983ee50e014ab6614a9063431b93c72b043ee4c201233b96c75b040250c0810b55652f1427425dcae75b07b71c4241b9ca75a06e72952812a3543a72b0402fb0e553b379011f803b729410feda88043fb6a6010fdca58043f72a2010fdca98059f0c704c121364204111fe5ecedc52090446215fd26f863c52b054a0da96c75b04353536f00ff07e9698fc11a8afb7239d6c13e9443f72120125ab05c8e5685ba470843c72b04261086010ba843806a131cac100037215410fdc548043842f43f721a010ba8638042ea192011c3f71d6013ef))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x167456d3e356f7257fe1306af6ad7eb7e22a760aad7b01a5406b16b066019cd5b018833e256e72456267e7ec7ea1170683826ae6ac7e106a2aa065019c95ac18403f729013e056067c7eaedca52904b7e7503b1e56b7213630bd141e048d4aee571cac10095212043ee486015103d899180185aa806b16b700c7505040329d5c12e500ca70207b728824100a72010405b653567100e754505581bd95c1cbd6a1dd14f84f04e12156f4cc09e02d94860167f2213fdedc874906d3214e8162f67f07b43566f5f73ed02e72a1a81b96ca5b04f99e018f94e5bbd4dd4b59a5ed402a0c8414946761f85687270ab4002e595811ccb4ca49c4800b6424059f10b97c01b4194199090c8019c1e01a01a59a01a81acbc01b005657245335350fea86806e76a1a8100ca86204fc029402e589810e632700b632407b7214a4106c010b85c84f9a992f800ae07d08ec45c58f5484063107c52a52c12c07d5c02a0c8c14d9cd9c59b499c9943ee552010fb96480420af1e53b70eb52107d34057073c2385286be52637eedca32906d3298e81232b95ca3b06e5b28ec100a632705007c66163f4e3100329d4c13f04fc00ca726052149ec2d805206b65687344fe241f53a9a2e4863a72b058869c2c1096521806d3218e8162a4f0521a70b041da1b294a810040f90694f96af4f72f306f0cfdcfd4fc43fa9d601 0x106f098fcec8be8a99c883cc841290301785ddd6fc29c7e42a03c83955a4e9404621e406d0fdc958042c4183b5c03fb298100fdca2058e8bd4032594412a06fc683b52a9900fea750558e5b29d6815723a20f4dc8e72b065b214e81821a70b058f2086810b963180401ac5b2316d1da9791e8c2a06c01a50a086e4060c82981a81981e51c98c43c4e91bb8194842010c65218041d0ea019502743c3f71920107400c96320593214e816a12e5b21528143e27c6e00ec018c5fdd6ad394406189cd5cb4e9ecf214a810943108044dc3a92fd9940060ed2d13884ad6a003fb704107d07c5b97785f17bd5a9704d47dc3981b436a192010766e26ea643852b058f214a810b96438043f718e01376dc6e75b05f859e43190860157e001d5657f503f133793f15a17372c3ccc343f724a0100ca9220445790fc0b9921a70b042917b9ca52a04057a3c1c110f738dd15f1cc861c82560a953c0ee4c8f04d16b1dad45450095430058e58dd8d43c43d002e591010ed06a37006b0b10aa96ca74a0519cd8c2a82ec2ac2b1aac2b42b8ccc2bc057606c34fb03e41adaa0b0f3295e1cb920a55383700ea3d04419003f2e4410fc9538077279d6c10fdc96804306c2ae96ca54a05ae43c91c54f41f0057c72f5700661cf98032ea041103b032c1f94c4be402ea0d816a45707265c1a41d1ac8cd11b94e81e40) (cond (Nat.blt j 10) 0x5eb98918985e05e45b9dca5a048cc18271b1b9dc86a0421e65201786e20188588c32bf5a91b91bc01e98fe05d5ea0fe85d1ea8ff05e046227b862017d0bc1a00e9b9dc75a05db5aff73fa9e8157817f17d5ac017fded5a8c18695fd0775050f307f0b47a77a57a37a177f77b4733f93f73f555117517117248394dfee5328ac1177173094210805bdc3faa0e0156426a0027a13006ea5f825ca91f07f829c1c9d7818780b046e3c46880fb962804039d49413aa5b01297806fc5f506f69b19c9c18730e00f11ac08c85cdc01ab1281385f415c991e07e828c1b996818740ac2d7d9eb1899f94fb82c05a048c6b96d82b42b82bcdf03e82e05bc5a43b8398fb0cc029039dcf036b012912d72812607e3e012afea421904ebc4ac04f21731715e2017c41ad65c2723061c42a519d35007fd5f006a5561d7c9ea018a13ea1640d7b17985bc5b44b002a1c0c10f74370750aa0053e81625ee0684d44645f07a6674060e9de1dd1dc9dc1db0fa8f98600a8213045945887edca21904db859c58dab0183d2ee00a5435045a05ac05ea064670060d879193d04602c187b19db9db1da0e82cf2a0a81edc8719043effaa0864173f3ffa9c42411ec4aa3f0145d06006061d941bf5e777d5e55b75bb5b90085325045c8882e7214e811e96fb0fdc938064f214a8101781a3c5190d86e9bc818604640781e6 0x7729486414691316060a31f217a92c126a01fe51adff59d4182b673395b5ccc22711e81ee1e923701ff15b1cc9190389cb9cc1fe94d9fe11a9c901d9a901863674060e55d96d1fb8691e2a24f017f710424147500ec752047f003fb1d4106601fe15a1ca99c01c9fd94c9cb1a80183f72e4600be060d56c0681a27e36e572005421005bcc18b97ef423dc8fe7b06db72168100c854305fc11880371514100dc745046fadb71d6811bc6407ec43e6f86ec062c9fa0ff0f81f91fb9fc01a9fc99b19999a0ac018c823a2643818602b652c1ff4660606e50b963080438d0dce280190c0814380b41ea28757e1e62ecf614a8135511ce7a95086410f21bf2722aaa82c71b0525807e64386f27ec7403fae48123d2af65af9fa5f9db9418ab7e13f56652a91f843f0bd43306421080501ea060e003a9d441061a96e75b0773faa6810dc96380428ced08b803b61d414ffa96d75b046f86eacf6a0a810fea93805ed1ee98d98e14e8c98c91ec85349f89985cf72bf9ec193a742a07f9d086410003fb2941288fea0b106c1013e4efd4b55ec03b21d416ea7a42242fcfec4209040d8ec75a046dc3fb2a601fec7109051d5b954b4bdde97fb10424101ecd8b49c46fdeb4ffdae418be7b142307f6297bf627b96e75b043d83b9b989b0182853e1ac1b42b2a9dc86a056b478007b062a26e7aa3fc7ac3fe)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x13a366db9ca76a04bd2e5b1cac100ca723048fc188258842012621c984323932f2b50019018664b86e006e060f9d981862061a9a2620aa0fa2e60a76ec1ee065dd2f04e0391b8818784b223b13023507c2b432eb3d862a0485bf12818bbc8f1f543a71b045b88f84f02e50c2014bd436210a049d618a9c6c100c897e01e8de003fb29010772720af4b90b1076525001864060f92c1ae8187023300b9632043fad8e01060f92d01c80194c08122a76726173b060dc183f0633c8dc1fc18336b56e7064b1dcddc44cc1bedbb1d6814a80770cb90ed16f02941b41830edc41090402a64a4122581801834060e9b9018a3738063f9ac88becf294a812818c61e347d4f5502ffb7284241b6ec85a07617a92c1852ca1b041ac00b06ac732307a52d92d14a9d06810690609f6179d2c1fe741090405f07fe47a0f830182e4a06a858182672e060a8183200feda4048a41c4384ab41bb25b9d6c1060a82a9ae01877063c89f003fb25010fec938043fa58e0100ca932045286d03abf729c6411be4ab06e0f8fe74209072179d2c100c724063a81820434060999f9ac17b91a86c42b142c073176f2c03fb6981722063a1ff90c818224740609018260a067c67e6ae00e753304dfd5d54fc18f273b7397370e3411b5153ea72a065ba9d6810e900a7521056f1193f69486410618ae5b696c12a61eb0f4 0x1686065ed452d6351dbdc18e573f6333a33a573b2f25390ba6438046da9935cac1227b9fed6a0403b6990137b0019630686300fed75805bc418bf73962d37d62b63163347100985460532e31367640648dcc9cd2d975cac1b6da75a049883a9bf9ae0ac45360064c8b8cfbb723dd6c12e12e82bf52f00c864506db72128112c206ad484052813072e06391cf818fddcfedaa0772bdd6c13cab0aaadb2952810b94318042e5086010b64218053e837e01a4864a72b047d40062c1ca8db94818724524436521a04af08acdce53294a813280dc9438040066d5bf80150c94100192b060a92122730063bdbf9c801973061a1ef9ef1ee818603b0064f0399792e5b5d6c13ccb48dc6e42dda94d060c4a22f0e9fdca709048e5ad94f08f802a1d0c100e7325055a00290c9417b100e7435042e5886013e723a2fd96ca42a06db290e810bc060c53b4076b00a7545052fc8a48a9f9f61fa92c101c8c18e23b5143d48992e429daef723e9ec10168cfbc182323c7e3667d87ec4b054e08f0182047c003c5bb5bbddcc1877061d41873061bc186b4e507b06726f0b712107114ac51bd1f57aff72886417ac7a82fc4be2623345a013c26150182062a2e0fec4219042a7617b12c101db41b4187307706326b061c539d394186b0ed6eb06285ba5dbc031d954125ea02e594e015e71b7b9dc76a04029d9541) (cond (Nat.blt j 14) 0x1063a92f9fd1e90193a7a2549c89a818e03e84ee06690ca018b433017e77c33d42e00dc723040062b1fa819418e40b47704113740a30a1062d12a85a18e018e84bc7f21a4066d9e81e89ec95c92e85a418e232656a3e60628899818ce8ad36a0e8132db4dc83a049062c09892d85ec2b05cdf6bf9d681168b4da53a04eaedb729681a53c21b05497fb08424173adafec7a0400aa17a77677877016c7385223a62f307b52e27e00187c06285efda062e4da4f8ed3618e8100863270429d1f44edcc4a062ed2bc5dddcddd4f8ea188424137837060876200a7325049d529ed369ce81062b818b200eda7106e5b5cec15381b607845ca36179cac1061fdd9d0acdf4ba81ca5b294a81274001877061e018794018b34a776b37144da41fccfc1b81b0187f7b5062bd1d44cd88cf9ddddca52e47f818a100d73250419a047c16e76c064881935b4ca73a04de40369ccc100a731505b94800da72604029c844127800dca2307fa8842410df8898858818a1863ca2b040335064165075062061d5eac6062951ac4a57e4ef5db5bfd2bc7d01877763064b0dc7f728ca4146e76077253247a1a906289cf01872224d85ea2b043e43d6d3614e816e6853c72b0407e00703307dd73e063d1cf18d98f01e09065f9753010eb0d8830dc9648041e0691ee8073c6383f836a63263406e6dca8aed480f001b4cb5c 0x1063d9388cbc18b600a874105ce58ac18f356f32fdc4210904cc52e0d9400f37af61f8419777bf5b55a72b8061ecd153bc31e1063f5d9c22a75651018f17b501f8019765d6d0adc3c9eb9698187a304b96c83b0418fb0609c19f37bd0a42e106484b901818dc04747bc7be066f86f0da86ec00638945b12b40ef7ab7bb7bd00c83230444437621bc00dca7505eccfa4c0018bf0639018aa7ba7b8676456b8ac43b1ea16801874186dc19647be00c832504e4211bb065bc031cc94100c7525054f6e5b1cec132f063c8ae86d0f90cc42e55b0af0030ab49fd3bc28018fb02e5b5d2c11b00964218061931cac10018bc576061a875a42a70e27ae7b0064e818e05342dcd8de46c00370c9414f36ab063d418f34e9b94dc3b04a983fae52011a627b2b15710018b80be77a5720619831ae7aa7ac7a06a4660062f018f217600c852105394ee4a8d4bc63743724ef2ff2792af56f002f06b1fc819be7aa37c0ab0a9062f01b418ec4ba4b217076619df98f93a818ba13d4f42c253a17410ee09b15e98e018272780018b500a721305dc8190196d3a40018b37ef06a063a42e4de52bc5b5d8c377b062dd3c473a70a80a6062e53958ec6a5e9dedd9845c41d8ed54c4031c84c176634e0018af0680639cddc2ddfb419b93f14020608846d94c196a76f0018ae39fb019c18e63763f03c2d92b05a9d819)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x58d81a254300ed954807b73e9ec1fedca09059bc2a25771ce81065f3fb728a415b94e9741abe069d4fb21371ca816aa0dc954807b73ea2c10670ed8438043b61920140f060c818284fec9fa75a0767e9d681271008542704186f24862f3e36330fd9438043b590e0194dc72a059371ca811290a0b9dc84a065ae152810618c0062c018366d3d01868b8ca75a0459c1973065c559e52e14e810fc9648041879272166062a004b600ed8640418a065dc72a04193832c85dc72a05b0ed8548043b6592016f953f065ac0064b8182c064c0196e061e41974060c818240608819ba2261367e800b7325041e818e56504802e9cd81064d8384d007421204193300b7425057d002e9d1812f60ba4218052f8decbebb7290a4100a750504029d50c16b37f5064e4032951412b932b2b4fdca20906e77216811f8854ca2b05df418b10633701f42fb57d01ff818e60638018241287ba00b752504b00cba730402e9d5817f306a062d6e7729e81066a0182206785fc01aa57ee0f15ec063b018ea0ba5428041a640f2367321329064c403b661411ee729d2815b97e92a90fed96804688c88c8c18fe96dc75a06171d0a81322003f47b5fa5facb063f43a83b003b721410fed8380403720c8110fd8032a0c811b10ea32277f3275b500e7425055f8c9c0062d45062e419ff0f77b300a752505fd018bc0b3 0x419ff067ec19e95f33b10eb9648044c1388b4be00eda230721768ac1853da2b04de400b16300edc7580418f1b54ca2b0418b406391a981970065b8196c483ad50e013785730bb00dc871043b7216010651be152e6e7b61681feda2190615368ac1001861667063c4187106595500eb854043ae58e010feb968059fbaff6a281ebfdc5a0419e0fda21090715368ac1b6c543a040066b81fc19b40fb060e18f818e8061a018e6061a99d818c906580193c0b9543804b0638420630656b15fd0d7655a4a8418b5001a694ae2418b45680019390085425055371ca810770ed54380403b615010019a6065fc1dc1862068f418419ac0f3060c18d818e00618018be0698ce4a80dca7580418e5061cdddc19a9066fc19bd5b35ab46e3729e813818b8062c2152dcac16370dc8548041c4de80321494185dca2a040320c841fca210907fb70ca41edfca7a051c95d25bb5d6810fe9648040065e41977063bc1a8183538197f661068c10ecd0e60608d8a418b13d167d5e90b695dc72a04f066a99a0b0689bb63e9ec1b8dc75a04036e1c41102e5486014f6062d0187c57a530066b0db1d981846883b594e010c0065c818e8063065e18e9ad0c068a4d434181981ae7069f8fd41860060d8681491044a852edfa76a04372192015d8f99891496e16e84f02cee761d28154187700186a065b8196c7c1974) (cond (Nat.blt j 18) 0x44fc895bf558c1a7122b0609c182377b064fd0f10f4898fbdbfcea5cad3916bd5b54dd3efb6bdd6c106b0ed94380653694a81feda709050bc0064c0197c065f41a32066a849482345e600a7645054f44d01b6b0679419a4176262065d419290a61b564ca72a0652e9ce81069a5fec03dd9541edcf76b0437190e017204b90bf5620e9001a71065d81a2d068ac19a30fe068cdbd4485c0072101041ae15d672a179063b018e876406b9c1fc196a064c8192c06489865a5b4719f01b818e216906d54197d53823b3fd07123a0b6063e9ff90901a6406989a9ad971cac1b94ca3b043b721a01422065d88b3721c424100eb8640460b6531805fb01a38b95c73b043ae552015222ffb68ca415fd003cc1ae706af5c9018a8b4c653a04258c42010d1b9eda7a0459c1b4706f14000da2150618f686c1c65da2b06e7b61a81ebfdc6a0458400658419f80e9067f83b0029d0941164062cc18b706ac81a8029d504106aac3b72a601dca542907728842415198d5007421005bc00328c9410639c18f7064bc1aa84b37296b55fd3ac06895af44062fdf8ce9c1a2b5a75ff58ef4e07b13d4b54ef4eb34ffeda109042e54c601244025b69d6813f10bd06c85acc6e80062e9ef8e881a260688ad9328ec13a30feb6480614f686c1b6ed85a040c8da75a045062d019ea0018bb0648c18a506a810d8b9818b3 0x1067d05ac186b2b206885ce64ee14a8100cb87107fb721e411310ff7722e60964308050d484281001979069845b85f8180196d270069ac1a6906f901ab1769186b83729ca010634a00669819a24ed7be1321837254e0195ca74a065729ca810a3126068fded418bf144d019a9001974069e05a5b26b06efc1aac764065a01a6617906cd47941934064881b2f72a53a066c819b0181932484cc4b41a30143d1f12e06689df13a44842e550a0112495dc74a05ec92d61d3282c1068ec0066f45944a499c1bbb06aa1d801b2b5360ed9538041963069849cdcc4196147b290069dc02dd0801068e081c197a62e0feb87ca4b043ee1f7292810669849a14ed0ac11c3b614e0185dc42a04013d23f06ecc1aa072a27b73e92c1064ec1a3306def29084241165064e15b0480fe1087282c133d95dc42a043d400699c1a2b066c0b886d0a23a06eb81a7b064dc1a33068d41afc065b41967064f41cd1ad7f41d499dc94032949416b86ba46eda4210907e90842413ff067902981a2ab87da4b040321d0c1c87da4b0419fbdc7fa4b054ebaff722810ac004bc19a7488f8b0818fe063e82c41af5065914801c40064e419a6068ec4b9123d13e2840659c58c8a4de06fe5329ca8109ca81a76069c99a87987d0197a77e001937066904b01a617233c8ec4f0896ba75a0419644ab0ae666069b9c983ae54e01)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4c3351d7c7fb69c641feda7490403b69d417ec338439fed7419072175d2c1006f9806395ae4b063ec1b3b4362b29fb52c1c85ed4b04ccd6cff5d04241ecafd7b0401b9dca5419047ca5ed4b041b34feda54907fb5042415e2a82d41b0401b306ce9eb04b8dc01b3206cd81b3e068f018b0062b18b8fb1788600dca53072bb5d6810a95be636a82d71b055abfb5c42417b07fc36d007201a3706cc41b357a71295b706ce418ab631b3c862a04193c52f7aa066c819e252e2a62f27fa0b5dca710904228bc91e90ade84006cb81b362f27ba56521eb10f10a801019b500cba77040081b76001a2c681b3206ca9e90b068c019bc066b1cf862e46684ba5272e50ae06fb01a6600b9546041a262eb7793f07f300b652406cf258a810ac0b6210805ec80068dc6881b66182f419a7068ad5070e81b2b7a11c1b2977b06c941b2d2018b776f062d418a3dca5319041b6b06d9c1a62069801a3e46b5727742ec33e0fc20fc8bb96b96a95d18d9f9bfb690a41c85da4b04bac4e02fcfdc39e14b686c1001a3217d401c3506c99df0194c420106c8ddd41b2706da0700a75330418ae061f01b6113f068f15b03b658e011b17b76fdfedc21904581b925b729681fca5319044ad5f04b0bd800668419fb176241afd76f7e733e06bec1b211a62b300ba752058f84818d8efc19be066cbfb72864106eec1a35 0x1f742109075d08424106cb9cc81c760797246640a24786281322c2f958018782a5b694a81062943258860101798d002b48cc1a38068b96bc6b81a2c06b997805b9ab99898f002e58d0106dac68c03729c4176c06dd01a227fc069fad3258e814f7b4ca83a0725b5d6c15e40edc93804363a070a9dfb69484241066c4407c008ac1a2012612353400dca51064f294a81002888a019f906cf5fc41ae506885a9419fd060956a825393243237fd4a7060a5789ab59ad8d57e448c4804854c44880227071aadb695281b6ca84a06dbb5d6810fc066a58c6a135cac1001f01c30067ed9fc19f7068dc1a6f06ec57d7fb29c241ecaf75b0598d0cd4a42ea18a015b9621870b040294c941b6ca52a04c9ed3294e810eb621804ac01b3feb6f75b05fe81c3c06bd032590e01067ddfb4bd0006ab01c1cc81b3a7ea06e881b7e4687f006aa930edca88044c418b9064d568c1b675be064dc18bf7a7063d4b62d06acd7fc1c3517c17106cac3b1b858aeebb71e81b8edc7a043faea2010eba868072a18ca410eb8638044fdc530907f71086416656e518006406600dc87505c9c1b2f062efaff71e815e496eb75a04da4072406cb25bae96810eba53804d997a1793f694ca4163f01f1e506db1ef9ee10d81b6406da1c801b28067a81a6e22e00dca730418b167d56053a13f5ed481aa10708c18653fd5f3) (cond (Nat.blt j 22) 0x1069f01b740698ae171cac1b85c74b041baedc742190418e5061af729d0241003bc1ba506bc03c43c8b7b306eec2881a690618c1b7b069849e41a7d16e7635f4b96c53b056f819a80658018280ac6ae2e00a30a46ac96ba83a04284290294806eac183f06ccc197506efdecf2a190e410eb8648044fdc5319042a59b25badce81228025bb716816e522666d016f4ac41860762001b230e87a906ec41e01a3f060e41b7106efc1a7306eb5506e841cef063ec31e91647395ea636065fc1937061d4adc1e81eda8c1e41f01f42881f8283f708424107e6e47b20a5003941b7b26c0e64c1b7f7a706ebc1a3d060dc183f069c41aa106ae59d42841939068c57a1fcd7899ec306ec54ccd181a291c2cf217b4ac16620038c1b7926a0e406b881b7d07f068bdfc59e41ba9b63c72b05900dc873054b41a3906194700d72130419ec06893fb4842410a600fd875059c98c9ee0ec403b509410610a800d7545041960060c8d06c801b78060b000bb0bc262006521204db12c01d9106dd01a327aec85d72b059b44ec1fc18a3060bcc59482814b833e4be060d0306dd0cec1828b6c854a04023d068f065a006cd3b6bdd2c172996da42a058b038800b40b323a06bb5dd41b7d068fc1a6f068cc1a2d062941a351ab5b65e728e9491b517506bac1b736636b5dc87409059a01c7406cb983a51c1b7e181a38 0x1062e01d2806eb1a8419ec067a19c41819c190f01e77dda8f9da0eca86805a7736dc26b1bf00fda7505c06aa8016606c858b01afb06bac1be324196d0670700680c18bd0b50b612e1f31bd3f206f62f86ca42a04016406ba41be1065afaff2a281fdca749041c329ff52c11b8064cbf508424106fe721750ac1001aa90ef6c186b7e5fdc7409041bf6064b8006ce84f01ab3062b41be5629067cc1abd061cc18e9067876bb71e8132a06fd01b7e0ec6216e9ca81065d41d1c06fd4182762efc42109043b6a0e0123b062bf69ff12c1001b341367f706ffc1aad0629c1bbf0d88c19ed061b419bb6f33250e806de439c3aea0e01065c01b41bf0004d01be92ba072a81c6906bbdfd41bfd06aac18a55fa06afc1ae922b069fee531cac1487dc1bee749421a0418a1073c41b7566a066d419b163a258e6e76952810b81af1dcc8ebc3b2a1201843a72b06db210e810eb84380521a4069c32135cac101da81ae0b84c72b0402ea1181062b01b660edca48042e47a690f1cac166163a0eba438058fc3b6a5a01ebfdcaa058eea772128137c007e41a6d76106a9c1b7f082cdd9c182f7a90b706eecf2018f306df418e7001aa606df87e1d801c7706af179c1ab6064a2db2a0e81283ae14e0100eba8407fae1d241eb8fd7b07fae9c24106dd81b3afd743290578c1a438adb290a81dcaf74b045bc00f7))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x42a48c4ea4006ed86ac1b222c1bb1074951b81b36073a04b9da76a041af5081c63637062dc18f75f9006a41c3c06ed0cbc1b3406ebc1d23b9edc7a041af337a37c071b41c2f068e5cdc1d75070ac1b2d3a006bfc1bac06dec1b2706c8c035d95417b022db9ed76a07b67ddac106ac035f46307b0428633738b9c864a041c6f2252224250649d8cc89088c03297e2074b1fa046e21e18f5cac123e00684680c9c1b3c061881c6a13106be018f20ba064801c646670b04dcc04f0037214c16bc270067cc1aeb7bf34c062b40372a041260070e1ac81afe06be81970dc52109041b77ed8f75b041a7a061801d3e06fe01c6c00c74250418ff0608c182106ee41bf9a94c72b041b203fc6b300b954406e7b61281a84c52b06e7b5d6816b006a8a10f5cac101dd819a606bd01c2e001c292fa17406dc81aeb063958e9ca41d450b4069fc1ab70b513a161727061bc2dc4f818eb082e01af30e4070b41c2f0b00638dbc41bb75f5067dc18370718c077cc8ed75a043fb21a01005c0bd81ae7063858d9ab02dc1867070a5c8c1aeb1f11ee5ff0ed0fa632001bfe06ff45bc1c242f507e06cb01b2a060c01c380ff06b9818e00a8063b81c326350769402618c013a3063bc1af906c8c7ac98003ae590126fb9da75a04182f0f9072841c3b063bc3ae50e01583ae9d60194ba72a04e26006ad0422d070918 0x1001bf31e836e06dcc1bf7068070bc1bee401cf9073d41cf10699c1a6b069b4188afc4f83101d257770637f106bcc78ae5b5cac10654ae6364b47f21ab77a007981981c2d381cf7069a5fa41a6b076cd6f47f87f4196d726060ac193317706bec036b06dc01941c2c341cf606988196807bb9c854a041db3276069a4aec1b790609c1a677e7073bf2e5486410096526052a450609df8c1aa7177721102fc3fae1a0121b847d4fa2e3b5d68106bac07c1c261c1cf006990ad81a3e073b01aec43872126c001d741be181cef065841d01b73781c250698c1821069841a3d0739c1ce9073ac1dad43406f901b6906fb45bd8b6e72a128106bc99a02bdb945d02610c2016e3066bd0e86dd2a64ee18a811b50feb93805f8c8c401b9641bbf070f01da6076a01b6406cc01b3e3b13c9acc077cc1b3806cd01b3acb9531905efdeec02594d81071f061686267bc66243a06fe04064e990e9cac106cb9ca64a0400719c6d01b6906cd5fdc5acaac1aff3a606cbc1b3306cfc1ba7072841c7f19988ec5ef48ac3b720e0143f431063c9988007194aa41afd3a406cf41d3b7f77859dbc5bc83b729a016f3a64c72b048f50810a419370ad071f4eb6e531cec1006b81c610718c1b253e506ed01bf506ce41c6763b0678418fb1635fd066fc18bb00edca404ec41af80eda86804a8c4f81879068c43981c79) (cond (Nat.blt j 26) 0x106906d8ffb71c2414f9a52c70b05ce837295201001ca906efc19ced81941d61074f419af061075a48f5a7e707184cc56481aaf1c1d3b061c480dca828054fc02a14841863a52b05a26100dba5504183d201b3b3c2c1dc0c24d281dc1c6d001de17c18c188ec41801d3c074e019aa701d6423855f881c3c32c44d06aa0cfc1aaaedcf75b0418ef4a0074d4186b93ba62a04372a12012a4060d48dcf941b3fcb54329041b3629ac83e41c2276b3214b1c6c106b23a00db851042a43b618e0186dc54a041c644ef643a52b0698b1c6c10dca64804050e956074a81c6607188197822e3bc077917dbfb71c641fedc7490418a0a52c71b04901006fe47ed33a149ec81c2c0758c372a4e010749c1979074941d29074adb9c1a69064c41a7f00fca75044071801c3c7a4065c89d4b881dbe4fe5f006cc0187230187624196856d181cf6742c10b0471003ce37d074901976201d302242f8078d41d26065f08881d22074a0183c068b81aac76206998192e069f17b81ceefedc429041c3d070e41abb066d5bcc9c8afc1dbbfedc109041c267b020187222993ba52a06e17712c1a52dc1b05dd65bb696814f60051cdd88073f41cff074841d2d7a17a7060d4699cec1a3f069d5fadfb41c3500b863205e881c26edafc7b051980107b0dcc88c00c7b0dcbfb729e410020c0071887a4ebc1a6206d801cf8 0x1062ec182d076c41c6b3fb2a543306e9694f1cac1066805009d01d27074882a5806fad2ac1d63864a73b041d60064c01d3c067901bf206fd0187a062e0182a501c686f23f194ba63a05be4494ba53a047ecb06282e37296813e2076cc006ff8298fd49bc1bea06606fc0036e94c1061fc1df3703c80329c0c12cefdbe61b714a810748c026826b073f81e210a2073e8fc428019304e13d3cde8c1be24a2064a81928074d01bba06ba81af0773543b72b0418418af681c650608418c1c2713c0984318041ba60983108048ca52109047c434c3ac182e0630683e206643f072a219294ac1009941e8fac1f018aa7fc07088906ef0eda13714a81521c70b051061d0187896ba53a05f0749dbb4026107607806299fe01bfe0dca83804406edc19ad83a521a053901ca04e243796ba54a041969061bc1b6d001c81c48f41d0f8c1d6e075a81d62066f01b81d7633e26a0677f4071b818df06ae8dc43073d98d09d4dc81e69066a8032084c1066dc1b6f26a27320192b0678ceb8007023b0733e1072075b01d68066e81b01d742680657f2071b0cf0185d06ae01d6606ca111055223080c1b7206db819fc062a8706706ff0efe14b706c137a26e001b8efc1d66066e01a8ce81d722660637c1d6a7f0071a9b06c98f096520804025949014fe204061b1cfdb88753f2948641edfca8a0403ba06b234)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41cf1067f41d693c18f3061941c6b24609e89dd451ca077bc1f0bd88001d602ad0e50e22aa2ac4330e407106ff01cf64818c1cf43818f2061901c6a063f8fb8ca41b81c244e4065a81d76067f81d2806890c87fb61d241064941ba50b02f4fedc409041a7c069a01d6442e002fc1d3d4300e12aa06e070853841967075cc19fb2c18ef061841c67165ae14e8139f073b019f8075901e6e77d1f8770064b07b85e74b0419c1de92322f02f185dc74a041d600757366c0074e42e8a982eca942f50b07063ac183d077841a81bfd2dc073a419f5075841e6b073b52f41963075bc19f7301d6b2b37312b54630740aa421c70b061531c2c12f8069e41cff074ec7cfb73dd2c1ca5f74b061b710a8106d07e001d332a00b4071f89fc2dd0982e01901bf74b7064f41d69067c461560738d6fbfb715241061f019ee074e81ce606881db01aee0708019b6773201d380aa1677f4067d0b8818f82fb166070f0684395da72a044ccf8004230b0167060c0e80dfc0074bc9f02c09ec2cd0882d01801bf34b3064e41d65067b437214e010749019e8075a81d68064f88074d1ca01ea200c852307fb714a41061d8406ba01a2600fc87505fa9fb419633fd3610ab060acda8bd1dd41833071b4fd88767a53dc2b05fe829cecc0074a49d82ac2b43074bc1e7d681bed0678dc8c1d65064e41d634ad064cc1d3f 0x41e2c145b41aecb9da84a041cf45710608c5d81ce9074b419b3069cc1dbf001d7e060073b4189e4757bc141976075b01c7438706488590d201cf5072b19e2e771d28156f36c0c2a0e3c1865edfca9a0418b8060801c34073985cc19b0074a81dbc069c002ec74bad1c81c63076950b819f9070cc1d43fc186106f32f01c00fc752041c65070c41da3067dc0681af8062b81da207190007395b073995651b9ed4192b072a50a0196f075941c6d0649c1828074ac19292d6a918c1cbd4e0466076d41b67069bc18ad5380d0fc19e7461ed8fc7b041c2e011b3b7f1da81edfca6a041c2b135001d72073814401ce1581d36491a5ec018f6138064981ca4423063e0196a075801c680648818231802614c0147c466463325341d7b070f41f0d80029509410c1c280968d0f01cb64b943f43a076b90e01a68001ce6071f51f46c119558419a3360076bccfc1a6300afc1d722bc072f10301cbd49195eb018f2134064881ca03ff065981d3c0719018fe7ff00c7645041c2d0749c1c354f5d9fc75a043c0036e9c41141ce2071e51e6e769d2810fd9648054ec197d94da72a041da8338068f0057a433072b52c0cf593694a81076910b81a3e00ad90f01c2d43985da72a041bfc0e800507194032ea1c1003078e40081e3a0030e50dca8680402ae0758438d0d03941c81c254e5065ac1d77067fd3064) (cond (Nat.blt j 30) 0x1075e00185c53811cc01c1ab80070a906e8401c1aba008078ec01c1e3c006078fc0141e600040798400c1e6200207db8032f077882801de416632e0a24b507299598307ca41b78069881df8077d94cc1c7607cac18780b8067d069018a416247895da73a0404b316407e0789050a313806ba01a62063077984901afe521c40b040371510100c7403051066c41da7001db8076881ebd07a07c4af1610680c01d508410768c1dab5b50668c1c27066845f41af93a42ed741ce51bd001db6078804f81e01e92b44fc198a12b1ac7fb06390031c80c1071b41de113fb70824106d801ce6075a02072981baa076f81df2067c9fd128c5e81cfa138686e80324321323074bc1dd2a81cc2b418790638402ea1881073901dbe071c81d6c071e978c1936edfc75a05189e17700eda55041d2113406665da72a042072f5aa550ba06006100bfc1db207207013706e076e81b3a062f0183f071d94d81a0dec2e5eb002fe073f01cfb071074a52904d41bcbf41f2807afc1c753bd59fac18419a500dc74004193e064f01d7a2a5060f41ca2060d533a33c3d01c2c0eb068a81a30060dc0321c0c1076d41aeb2a50ba0769ea7714a8100c5425049141cef072de52ea0e8196ba84a041de54f0069fd93714a8156746e48012a4ecb9dc54a056995da5b714a8194dc52a051e0dc819b6069d81de2011e003b6a501 0x10020d50689000ca064dc00c6e94a46b800c45281b500407006ae000c1bc1bef003406dd7dc00883dafc0081db400306466d00206347c00214c061dc0061066681acc242753fc6c01eb4076a8e98eb45ec69c1b340ef004074e40106b93f45ec0106b53f03e00103a01cc01039419fb0030e36b100206dec0101db4003076d40081db6015782ecf6c2fd94f41a5067ec1bf3065c419b1074bc3075fce8a4eea0a814ad6b41700121a34f20bf713594067e41973065bc18ac06bcd6f01beb1631e9b715281a9dc54a041d88804b9eda6a041e5db8dda5b715281002d82e0e5c2e8a4ed3c19f4065a818a706bb81be6064b0306fb01b623e57be075b5db0187a1c1ecdd000b5075c42ccd2d617d0b60b94c7393b019f3065a418a606bb41beb066a41d27626ca54329041be4543c71b07f150ca4116600fc8550419754a2062dc6dcdd8dbcf801d7396da54a0588dd980082c41c25002c8f441df873606dc81f6b06ae0187f06ae81da606b98ddcdd80181d77006078d0018d73b005)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
