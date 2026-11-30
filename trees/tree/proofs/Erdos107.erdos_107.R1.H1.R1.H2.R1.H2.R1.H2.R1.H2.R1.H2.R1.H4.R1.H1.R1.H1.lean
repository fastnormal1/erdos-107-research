import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,true)],[(3021,true)],[(1385,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10a600c87620400a400b87620400a200b87600400a000a876204007e00a876004007c300261d901002240095001e0800987620400f600dcb5204012d00ba952040000001f040261d581003c803659501003c003659401003b802e59501003b002e59481003a802e59401003a0025d95810038c0372d081003d403e1d141003cc03a1d141003c40361d141003bc0321d141003b40321d0c1003ac0321d041003a402e1d0c10039c02e1d0410039402a1d1410038c02a1d0c10038402a1d04100a00c76410402002dd904100600a76410400c900318008f002d8000003c100876440400b300876410400b100875410400b500b65410400b300a65430400b100a65410400af007654104007300dcb360400a500874370400a300874350400a100874330400a5006543504006c009652604006a00965240400680096522040077008742704007500874250400790065425040680310c88101800b4324040580290c88101400a4320040480250c90101000743240403801d0c88100c0074320040280190c9010080064322040180190c8010040054324040000009f040150c8810000002bc100dcb1204000000bf0402594481016006541504044030c84c100f00a321504034020c854100b00832130402401cc85410040087405040000008f04021d00c10000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x43eea4a01009dc3aea4a01009d436ea4a01008e8372d8a01006e05a0261d8a01008d8372d4a01009b42ea54a0100588261d4a01008cc3e594a01008c43a594a01008bc36594a01008b432594a01008ac2e594a01004ac26194a0100890372d0a0100888372cca01004c0261cca010049825d4ca01007fc2594ca01007dc3b10ca01007d43710ca01007cc36d0ca01007c43690ca01007bc3290ca01007b42e90ca01007ac3650ca01007a42e50ca010079c3210ca01007942e10ca010078c2a10ca01007842610ca01006fc31d0ca01006f42dd0ca01006ec29d0ca01006e425d0ca01006dc3590ca01006d42d90ca01006cc2590ca01006c42d50ca01006bc2550ca01004c0380261d86010079c2ea54601002f0261d4601006b436594601006ac2e594601002ac26194601002a426188601002a426148601002a025d486010068425948601003f02b0261d8201002a8261d4201005ec2e594201001ec26194201005dc25948201005bc310c8201005b4190c8201005ac150c8201005bc25944201005a803f72d01005a003b72d010059803b72c01005900372e481005ec03eea501005e403aea501005dc036ea501005d4036ea481005cc036ea401004e00372e181004d80372e101004d00372d88101700a98640406403a5d90101700d97640405402e5d90101300a97640400a800d8762040 0x403a887421090402f176421090403a7fe321090403a5fc321090403a3ec321090403a1dc3210904037fcb3210904037dfa3210904037bea32109040379ca32109040377f832109040375e832109040373d832109040371c83210904036fa83210904036d873210904036b0ef76321090403320fedcb80403300fdcb9804032e0edcb980403650feba980403630fdba980403610edba9804033f3260dcba980403240edcb880403220edcb780403200fdcb680402fe0edcb680402fc0dcb8680402fa0dcb7680402780fe87680402760fd87680402740ed87680402720ec87680402700dc876804026e0eb876804026c0db876804026a0ea87680402680da87680402660ca87680402640ba87680402621f20f987680402601f00d9876804023e1ee0c9876804023c1ec0b987680402ba0fdcb580402b80edcb580402b60dcb9580402ed0fba9580402eb0dba9580402b00dcb8580401b60dc97580401b40fb97580401b20db97580402a80dcb6580402a90fd96580402a70ed96580402a50ec96580402a30dc96580402a10fb965804027f0eb965804027d0db96580400c59c0085b802792af0ba96580401f41a409876580402720edcb480402700dcb94804026e0dcb84804026c0dcb64804026a0dcb5480402a10ba95480401e6176098763804017409875380402650b96538040279)) (cond (Nat.blt j 4) 0x100697b2e906410068f2e9d0641006872ea0c641005ff2e9cc641005f72e90c641008aaa5d0c641012cbe1d0c641012c3a1d0c641012bb61d0c641012b321d0c641012aae1d0c641012a2a1d0c641012b07fdd950c641005af2ea08641005a72e9c8641007e69d948641005972e908641011f3e1d08641011eba1d08641011e361d08641011db21d08641011d2a1d08641011e07add9508641011cffb4c8641011c7fb0c8641011bff70c8641011b7b70c8641011afb6cc8641011a7fa8c86410119fb68c864101197f28c86410118fb28c864101187728c8641010fc48f2e8c8641010f7fa0c8641010eff60c8641010e7b60c8641010df720c8641010d72a0c8641010cf71cc8641010c729cc8641010bc68aa5cc8641010b7e1cc8641010afa1cc8641010a761cc86410109f21cc864101096a1cc86410108c5dea58c8641010845ddd94c86410038fb2ea0241003872ea10241002ff2e9d024100fdbb61d0241002ef2ea0c241002e72e9cc241002df2e90c24100fbbe1d0c24100fb3a1d0c24100fab61d0c24100fa321d0c24100f9aa1d0c24100fa84f5d950c241004ef1d948241004e69d94824100efba1d0824100ef321d0824100eeaa1d08241001ff2e8c8241001f72ea04241001ef2e90424100ecb21d04241001df2e8c424100eba1d0c4241005871d8842410048dd9484241 (cond (Nat.blt j 5) 0x595cc428100da595c84281017d15188428100beffb72624100beffb6e624100cffb72a5a4100ab7b2ea124100aafb2e9d2410178bfb21d24101783b721d241016fbfaa1d241016f3b6a1d241016ebf2a1d241016e3b2a1d241016d89f72ea1d241009efb2e99241013ec9e72ea19241013e09df2ea15241013e3b71d5241013dbb2dd5241013d3b69d5241013c89bf2e9d5241013c3b61d5241013bbf21d5241013b3b21d5241013ab2e1d5241013a36a1d52410139b2a1d5241016809872e995241015fbb2195241015f0bbfb1d95241015e8bb72dd95241015e0baf69d95241015d8ba729d95241008d7b2ea0e41008cfb2e9ce41008c72ea18e41008bf2e994e4100affa9d94e4100af729d94e41008a72ea10e41009c72e610e41008972e9d0e41014f3fa1d0e41014ebf61d0e41014e3b61d0e41014dbf21d0e41014d3b21d0e41014cb721d0e41014c36e1d0e41014bb2e1d0e41014b3ea1d0e41014abaa1d0e41014a36a1d0e410149b2a1d0e4101492ea1d0e41007a72e990e41009df6a590e410119f2a190e410078f2e950e4101193a9d50e410118b61d50e410118321d50e41010faa1d50e41013e32d950e41013db21950e41013d2e1950e41013caa1950e41013c098fdd950e41013b89871d950e41013b08fe9d950e41013a88f71d950a41013a08ee9d950a410069fb2ea0641 0x176b432a04047d964a82b04072a654a82b04047b765a32b040720874a32b04047596a872a04047396a752a04047196a842a04046f96a742a04046d96a832a04046b96a732a0406bb46996a432a0406b94a576a432a0406b795a432a0406b565a432a0406b3758432a0406ee461654732b0406af43f657432a0406ad62e547432a0406ab469637432a0403a7ba7c81b0406be874c81b0403a3ba3c81b0406bd732c81b0406bb632c81b04037dba3c41b04042d765c31b040379ba4c31b0406b0874c31b040463762c31b0406afa32c31b040420974a81b0403fe973a81b0403fd963a81b0403f9982a81b0403f9962a81b0406a3732a81b0406a1632a81b0403f3963a71b04042f762a41b0403f1765a31b040676874a31b040429762a31b040675732871b040670742831b040671732831b04066f732821b0403e3652741b04066e3e1654731b0403bf652731b0405af642731b0403f7627431a0403b9657421a040661321c80b04063c874c30b0403b0973a80b0403ae971a80b040639321a80b040634874a30b040632742830b040630741830b04062e743810b04062c742810b040573642810b0403a1652740b0403bb621740b04037d652730b04037b651730b0403b5621730b040624377654710b040375652710b0403a1632710b040371657430a04036f657420a04036d657320a04036b))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101e9add7292c101e921d7292c100183eb65ca4b040060f2197292c100183a5ad765ca4b0404f9ba7c84b0404f7ba5c84b040778b75c84b040060cad97212c1001830a65c84b040060bad971d2c100182c65ca74a04076e875ba4b040060a2196e92c1001826579765ba4b0400609196ea128100182265ba74a0407fa874ec3b0407f8874ea3b0407f6874e83b04056d765dc3b0407f2874dc3b0407f6654dc3b0407ee874da3b0407b895dcb3a0407ea874cb3b0407e8874ca3b0407ec654ca3b0404abba8c83b0404a9ba7c83b040537a96c83b0404a5ba5c83b0404a3ba4c83b0407ba874c83b0407be654c83b04047dba8c73b0407b4874c73b0407b8654c73b040477ba8c43b040475ba7c43b040473ba5c43b040471ba4c43b0407a8874c43b0404ff765ba3b0407a4874ba3b0407a8654ba3b0407a6654b83b0404f7765a83b0404f2974a83b0404f1964a83b04077e654a83b04077c654a73b040774874a43b040772874e32b0404e7a96d32b0404e7765d32b040433ba8c32b040431ba7c32b0404bfa96c32b04042dba5c32b0404bd765c32b040429ba4c32b040760874c32b040425baca42a040725b9c432a040723a9c432a04072196c432a0406ff4eb76c432a0406fdb5c432a0406fb65c432a0406f964c432a040734654b82b0404a5765b32b04072a874b32b0406f14bd (cond (Nat.blt j 8) 0x48edc7439043f71d6010fdc768051fc88c150c42017b4edc310905d4b0c6c1009f549d0c2817ba019b7b67f22c1019afb67ea2c1019b6e7fb6281019aee7fb2281019a6e7f722810199ee7faa28101996e7f6a281018ff67f2a281019876e7b22c1018f7727aa2c1018f76e7aa2c1018eee7b72281018d767b2e281018dee7b6a281018c767b2a281018cee772a2810179f2ebe1ec1017972eba1ec1001868edf876a0400619b6be1da81001864caf876a040061899b6a7e1da81001860dce876a040060fb6fa1da8100183ccbe876a040060eb6ba1da81001838cae876a040060db67a1da81001834c9e876a040060cae7a1da8100183063ba9e876a040639a9dc86a040637a9dc76a040060ab2b61da81001828bad876a0400609b2761da81001824b9d876a040060898b6a761da8100182057bbac876a0407feb9c876a0407fc627a9c876a040061f6e7659681015ceeb21d681016d663f71281015bf2eba12c1016dee63712c10018a4a87dc4b0405f9a96dc4b0407eaa75dc4b0407e8875dc4b0400628a997712c10018a0865dc4b0405efa96d84b040061f2997612c1001874a87d74b0405e9a96d74b0407b9a86d74b040060ea5b72d28100183895dcb4a04057798dca4a040061a21f72928100186c65dba4a040061921f6a1281014a6e9f2d2c1001860b87ca4b040060faa1f292c1 0x106f06400e87350769fa0ec10fedcae87b0419d9729ce810254aa06c1652a81b0545c3fd7958bcc94015080810018fe42b07d00fdc84042c8291b81ce1ca86dae5b712c1b97dc4b04037291417fd7f706f4e94afb9da86a0403b6a14101de1707907a07b1418f74240780fdc8580401d94841060b9df019674ec00c8751041f01c10cc1f41c41ecccc07744c1db713a0ec167b6f16bb12f12d4c1a018e0060cde8dcb4f9c2ac193c4b74a7062adb944a44843f69da01edca80907b72a0e414fb69d0e412c2e548201652a80b054990c2810fda658048f43a7b6990e410b96428056b6d7299281007642104bac2d5082015f402569d0a81318f95d9a916a14d8ba015084201019a9b809e8b6aa0fc00edc850418ae7716fb2e727b079064a92951d4031d0c410fdc65805acc3d47d42dc3f6a56014fa1b40c4310807a1cc42413620b52108042e54860163495a832a04026e78fd9ff818b73e41fc00c875307b71d02410fdc86804aedca54c9d02c1766770865c43b04063800edca5043fb69e010feda88043fb6a6010fdca88043f72a6014260e8062acee04bafdc8a059fc3cd1bcfe419327317632ea1f10ec10039418a87216ad0fba768048e8fb0524a2c87e072e278a9c752a051f4f94e215430a04c38258842012e3000371d141a95dc4b0487a84a60003710d41edc430907b710c641520)) (cond (Nat.blt j 10) 0x4072e49706694780183675e067bdcf818ee0629adb29d281fea743904029d0d412b73a9da810e465c742a04665c732a0771fa0ec125894daddc5db42c003faa14174a832a058bc0732a80b059942addb40066b9c8862c19791b4060a8196745206795e0678c1934064c9a98d93faa18e416630acfea3209044db71fa8ec106195c732a0407e7007643104186e37a061dbb729d2410608ee5b292c1b9ca76a04736d003d0031d0d410f500dca75040329cc8122500a743107b7290e4101fa9bc9c89da01969061803f71d20122d1a11a3066c8a7f97bf7a36370ff2d4acc73b06207a20fbc1a7b71cc64100ca650042a44fd8ad68c2b001d8c84136a526431a043b0b2b7b54c73b04ea81f01fd098c4281001976061a9f8818386ea065845f1df03e1491cd01cc18fa0fea76805be48945e402e995817b662e0ba532807b7294e41064ac193f060b002190dc173b0a4340218c8c10a43320b9632804032a54010fea958042e5886010fdc958044fc01d88441edc9639058d6d7258a8107ae872109048590c281066a4a901b01a800609c197a72f0d7d4b3356ab06f0775a3b5c742a0406ef1272d7841c69d3a0ec11f401ad560fdc428045c81820065cce062f9bd05a05982c8037211c10a0063e1eede85d942a40371d1c106494cc0388031d08811a51a113f0638dbec1b18edca819059686 (cond (Nat.blt j 11) 0x1569171062a46946b40068dc706ad418bc063f05062a02e9d4a01cb87539055abb6e9d2417eb49eb40068cc1aa5062d80321cd410075433041aaf062e108818ae064d819604d49d042812c18bb00c8431045a2e1f10ec1edc41090418ea063a03fb21a017e3873c41b07b6ea1241c87e43b04a7a2fe43109076e3f92c10018633f7064ac807e063cc187996fec4a041934069dc18a81087bc1bb21cc641436ffb228177c00fcc1927064c41a74062954e72e1cc641061c949cc4281527431a07b10c424101db819367761373003f729010fdca78044e84ec3bc2e95888888a03f6e56010fedb98043cc19e34f0062e058839c5a9e997a14e88c818eadbaec7b0403b21d41061a256e9d281dbaec8b043ca56ea1281169ca8430904076500edca1041a01b419bb07310032a1d810b700eca83055a9d01d841941a81c41a22510119f59d5a8c6c40329cd817aa143e8af83a19329ce8106485d01cf818819c19b51f00ee066dc3f7212010f55691e306c06d3b91de9de8c2b839985651ad0fdc648040329908164c732a0590aa06c164a832a0520ee72a00182f7376c18019ae1e9063bd29c39c3a402e591010650664bc37a6e016c5c2e5082010fdc94805694c732a04073259b066a479018ea061067ccbf02eddf019b34b86741c5a1289f891964ca3b048edca309043a9181971d0281 0x478019e206a7ea65a420a04c01e0b97caf018018418b20730620dca958041aea0619ff7210e412b606b9c1b2f06690894c2b8b95c84b0419ad064b418b7067cc9060f49ec9fc6cc1919690c68165a742a0418f293a0ec100fe83507fa0c42414f41b665a421a05eff2938cac1005bc6e93ec6f06c86c5b9cfbeea3f8ec11b27bc00197906af003f729c1061d01982ca56e9928123f5f173516b7711b695a732a051a0965a732a053d46943f299601095210804691f9c4f02e988601da6e32b069b20ca817b2dc8fe3b040066882e994a011e2eda6539047883f698a0162a731a04007c00fdca5049f80372a48100fda940418724c03b72801067c43fb1da0106aa5a919ebb1d0c6410658dff48ec8fffa10c6410fda638045c43fb6560195dca4a07b290c64100a64310418ff437064e49ec18e72ee5b1d2c101f9c1a6a5b116400cba870403fb698106ae98064b50e41ae6065dc196d0639418e3063bc18edca86539043faa1a010fda86804a26c26a00ca871043fb2a6010fecb98041821eca75390729fa12c1531533063f42e9cca012bb29cc6410607fa10c4241001a3c42d069e818ab301aba0638c18b9065841a78064b5eb54cc217a1a62311751a91aa1a24b11a3001a3b7ac53242c062d819b22c1ab90638818b8064801922568eda74190403b6a1c15347f80c1844a48e2e7721a81)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x152b731a072d7a92c1065ec006b062a9774032e90c13e3062d4187d063a59f403aa1d412b4064b8eb82e5bf019fc069811904bd3f018227624e0060abb28c824143d3f900cb8740418bcdcfea8a05de4f9f1d3a8ec1dc8ea3b04bd4032e0cc10fec9580442220a3b95ca4b04186e0e265b832a04ba418fd01f43a6f695c832a06571d0a81061a9d888a0055c0be780329d141293b8196e065e89c8b380684802981d9000dca8204372a12010fca858043f2a1a010feca880403f6a10123306bb018a3365187c188c7cc0369d14100a8751053941965065c49a619690ec1eda43090406e24b8eca43090429003290d41261766eca31090528d4c41b2a067cc8d48d000f1067183f29da0100ca875041a6e0080649c01d94c4100186518280183907f671679061fc18a71c1ab27b76f366b23700ecb850499039429818ec061803cc3bcb9ae771da813ab6b5733238439b96c32b048e019ea4ee22b22c00277d001afb065a81b6100ba4283b29d0e412e406bd4d0065431042064ec194b94ffc1fd8a40064a838c1a4b981f41b0c2e21ddb92b842e407e628954a83b04ff481bf7b71e01e30ba642804076b4ab069d019e7063842e550a01067f25529cec1441f55fc00bd0632e0064065062d81dc19818642a22a61ba06b3fa3f829d8b29fa0ec162177b6b54a72c1dd4f53fcaf425508201 (cond (Nat.blt j 14) 0x655328ec195ca32a041a6a7ec0751f0b5dc74a0407c193606db428c5f418ea56a067d0e064b041381f41f0b9ca86a04372a160107a0019b3567067b47b81a633bf067cc1a7b06a941be8067e41a39064cc1b6a06dc99e402e9d801063f9a81d1835ea177069d019e686b752a05aa418fb0ae002c7b2d0c641865b43b0418f80ab6a616e169067885c9d16a07f3c4b000ae0a7561067b41a75069fc1be2067cc192dea865390461c80dca8680419bf16f1706859c19ffdcafe4b0400aa0a353d0679c19e9069c41a7b06ef819ef068bc5c018bd06ae598c837106bb44ac18f5cb7e84b046ea8753907aa1cc641a87e43b0419b916916a12c16106887723f92c1002901f41a295370678c1ab3cb86539041ae6063b8decb7409041a69069cc1ba006ed819e77403fa91412019f6071875a43b05cef2faa1a81066ca1ce906c1066a4589485d02c11602a613862b731a072df90ec1001b3c52d069841b7812c1472a25b12a3001e418b8065063e04fdcc1cb1ab14881ad140fc818e43c1b77069a81a60066e019b62273bc06ac8183813006ebc19be201a22067fae5f292c10f9cb7ea4b0435ae13b2a0066a89fd9bbfa90c241063ad103fa90c641ea4310904e063a0ec84c819a6136001c9a94a7250688d3ec18257636b727a2a60639cce49eea1cc4241303c95dbfa8c4241cb7ea3b0403a90d41 0x161e8819acdafec8a05dcc1b73066bc6a1de41b6f065e4fcc19a923e2c6bcfd41ba85bf136067e41a6b1f40709819a313e0fecb68051e83fb2d6017693f51ac06dac5f0193f52d16b4c1abd061aed725d281136dc9e87b041aad729d281067b8b9b72ba0ec12323b92e90e7dbfec9a04b9c3f6d960123edbea76a041ac198012476106285ef5cbcdfceb41a2f0678402e9888165ba73a051fc02e994815fa22b743a80b05d0ea06c152006ac8ccc506ff41ae6068e0c9f67a9da8132717262a831a05842a133cb4e83b0402196a0ca81cb7e83b041838006f8192b065dc3901bae0a006206fb83e9d9c18ab7e9733061bd800ba762041962548d05e3b2dd0e4106ea019ed0f273b065ac2c488088b2fa9da810688019ee066c81bbf0c1ae61196dcca8156d0a60609c05a42a1062c996dd0a8100b74240402dd088196b742a041ab60dc65280402dcc801068b81a30187cfb728c6416315ef52b740a058add0681067e4bcfb2d50e412f100032e8c4147a2fb2ef2f062b431a058ae8c681cb4ea3b041d40063d8196235cc8cb819a806b06de42bc3940329d88113206ee018395730dca76805ec81bb91a706cec1aae067f819ac066a03a4cb8c80c903fb6d6017251ea064d727a9da810ef07e089fcacd8c17c98901bc794bcc6001bb4060d41b721f695c842a0437f81e3536842a30b058fc0)) (cond (Nat.blt j 16) 0x5ba5a8d969d06811a40b9510805ae59e6569086810b5410804ce6d7729281065886940066ac1b355fd1330757bf067a5f7b106ec419ed1e67b706eb419b74310679c9f01a47b50cc1aa906ce41850d47b1ea4fe4197f79b2f570ab8abcc062ad7bc2e5882012e100762010463c9c01fc029cc0c100a731305b85bbd9ecccc5f8ced0aa0c681b5ca42a0401ffa9cc241fea7209059d9af2d729ca813350019a0065d01a9ed019bc27177e128066f947a642a1e13ee4d02ea457c81ba6067886edeb01ba2066b1099e1e2428069f9600feda204ba19149abfa9cc6410da742805667100b5424047330064b80069a4197b065bc195ebc19b726c779123066e4f7a14251bc3e938b2e5301ba1066f46d9e9c1b7d0669d08591bd4232a42af2e262f2f900ca652043fb196015eb3cefc5c6ea74a0510dc642804c802d5086012a266c200065d44d819697c3f5ea419b325decffc6d819b12667733e32052bc2f35e706dec19b71b07a106ddc19a13fb4c6dcff4b06fd18104e6d5328ec15342fd2fa642a80b040065c8196671e9819ae2637700fa066c067783fc1b33e014372996012bb0ca732804bb94b81b76066c86addf01b72065f0fd8e1b23f806ead7884e419fc069b87dc1c2906698584547e181b701a106b88d947731a80b047663067d4c90f843bca2682c1d8c07100196e52c0f6 (cond (Nat.blt j 17) 0x11be06ee8fac7c0017d0bf060a41a330a97fb47f23606fec30f61b827c072b81a2b1e60688d18c294243f52323747d06bcc1aa10bd7418f5001a720a95324300019f30bd0609c1bf94cc848b9ffc1bf5067fc9e81cac17b068c429dfe41a291e44ff0679f72bfa2c13703393717f05b046833cdcfea9a04c9c032e9cc1069d802e9d58146116f2c806d8e5729d28100a743304ae42bc2c0cb8bc4f8818edea731090478d8c0e88af825d086010665e70c1b7306ba4ed11cced48b42c10d402e9880106ad800b16bd0cdf81a6716a43322b0018285aa1ae00ba6500402e55081069903430228006941c7006cdc1a7f060946ad0bc89ee729d6810b95328046b25729ce8163467c0019e11a2268071e85a42adfd419ff0757e7067dc6c919d1ac7f1fb41be3067b419fd0688c1be7071e019b52b27bf42707f0fecb48048881d81d51a13b81abe069b0a00873230419af0639c18bf1cc98ca59e4aaed329ce81329077072a40371950106cbc2d08420154ca73a0418a30dc54280401fa42700dca94041a01a3e57a62642a06ca86b41ccd0740ba4200019b713f0a17eb067d41adef41bbd067e47c9f8c1bb90678d0f419f32a80751f943f0698c1b7f06ad41b3506fc91847e1ed509403fb2981071b419aa62830cd72a3f8ec1063ec1835edba839046902d4190021cc0c10087313042d3f29d0e41 0x49c46f9ee81a740ea27e7eeb9da76a041b292e02a6001a341ee49aa01b32070b81b7e068a03f8aec8109db2e5d064111eb41b3326e00eca8505ed09d5fd01a7427e27f2bd007c81a311eb00ca877049ada901b3016f070d01a3c06dd81bf000ecba507b2dd06417b0271069c09ec01ee141c746a106cb49a81c3506cac1bb506efc1b75074892dc032a1cc14b426d069b89b9e81e881b6c27109090ac492736cac04b49c801e506bfc9e7fa1d4e4126d644ac0072b07a81a2926467d06ca45a01c2d068d41b2706ec41ce806dbc9f01a3700fec840403b2a04100ec8730403aa1cc14ad0699c99dde44f81b65238fe8430905bf0fb4fb800ed1ab072f01cba060dc1c29069941a610b7060a52b499111f31241e61c02a1cd817ee065a018a2da8fe3b04192d267eca7309049880210c4c16716f14a7070e81b7d06bf41aab29cddbcc1be746d0713b406c0af95a741a04ea4481ca1ba01c8ea87d81cc19b41f7006f869439c1831068ec2c418234a723e0708cb0fe1e01ed4a3068cc1a3f072d0a909561065ac18a7064bce9d9bc1cba212941a6d23f101b713f214aacec01ba52257eb3e6eca65390437298a012263e5006ec1ae81be5bc1e00aa1e70c19761e13a200192b06db4fb8a9c7dceb1f9dbb47e47ec2a419e1eca643904cd47ef29b8cac11fc066b47f40064a19a01c3106bd01a7e))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106ebdbf41c3b44cb47b41b12841ba70728c1bf3501a7d3a406fe41ba5edc9649041ba257406ea0032d0cc14636b91ba00ca866041ab206ac0ca41ae060433100dcb9006e7729a8137e01bdc1b7d071ec1be906fb41d7806b069dd9edba4190403fb2941feca419041bb697dca4a0479f6dfa92c14c36dcca0106eeedcf286c1843a10b07b7284241001b3923a71bb41c212fe471075b81b7f06aec02a1cd4100a8733041b75071c41be197ba84a041b6c37106f9a5bfb528106dbd5841b75074d1d069a56ed4310906a10c42411a6865d43b041bb0069f03fb61a01441b7d2e700fec45041aaa2ec00dba84046af61f90ec14f02f9edb8409076e3a92c1dbeca8a076e390ec1076886e7fb29ce411ae06dfdacc7e90cfb6e90241169dbea86a060c6902c1dcae43b0436d94a0162b831a06d9728ec106cb8006c84889ad41b6106ceccf01bb152dcb43109045cc1a6a06cf81c3a06ea88068d10c453b32ebdb8ec4b041a795393b3145d47c001ff6b206f98b8d0d81aa006cf01c3806cf81bf0074cc1b6406ea06068c89ed4e874230dba86804b850bbfb10c241ca4310904eb81b712e6dbaec4b04006be448d7074b8cd1ab41b3f06ea41beb06f841b2f2b80c1a7b7f7ca8731904ff41b2c2bc2be2bd001a371f812155aac1b372741003fb290127406cd01c3006e801a2a2bd286278101c3e (cond (Nat.blt j 20) 0x1001aea2ab73e06fa98388a41cee06bd9d881c300b206af81bbe541cb63754ab441b2006bf95c071461024bb50f417d9c00a8c1871073c41db26771db20bf01c293637cb6b900a7520040075a81ae72a82a173f0af541bbb48dc81cb34a8395b42e98ca0100a6531041af900fec8505ce01be42088c1ce806bc01c6c0768c1c2a3377bc4ae4ad1d9b99cadd710ec1576dfa12c10bf070880210c48133b52a831a0436e94a01001abe27f0a6301bb224da41caa47f141af473206ef8032ea1411fc073841ae90708c1ab14ad0a200dc845076dfb12c15e7340074f49d01bae061881ce272e071881d7907088cb418321cda50061b0369d4a01da7ec4b041f7fb10c6414a07af4a1001d3906dd89c01aaa3b107099ca81bb23c1bb4072c01c3e075d41c2032907e490a54f803b710c1875c43b052941e5eb11f51f8006dcc9b41aa73ae0708dc9c1baf301ec1af5181ba7061c47d420ccf8f4eb3ad001d35726070e81d71325064d819fc7aa47b47c001ba506fdd7ad79c1abd06bac19d1feca439047e16b930db7528040074c41b6e0768c1bb406bc1872206eb01ca806fe1906ea01c3607180ea41bfe321070881d81aa24a633307158cc87c81930191fc1cd08765bb12c13382e212576e92810dba76804192f6f501bf81baa075fc1bb00715e45e206ad81ab420cb41ae4001b6926a06bac1d7e 0x658f1c6c1001bf32f406c9d0b81c7d7a70728c1cbb070cc1c31070bc1d2d0ac06a3b808ef82bd2996ed49018ad4ef37f001bf22f37a6072e81a4edd4a828018ba074e81c2c070c01c32073901df142d072881e27070e01c78071e83e81b26681cfe4f3643dc1c604ee381c7b6dd0241edb7419049d4e913e8e9cb96dba4a04295afd8ddaec1dfc00c84330436e8ca01071b5df5ec41a6d1018a53a6daec86a04cdc36994a010c18fd01df81cbc077fc1c305b05b80dba628041accd14a8c4281731840b0403b53a006307198ce4006c94b983b5c4fd303a81c33779072b4ea81c25073069264074a41b31062b41d2d072dc1dfa070addf41c6d071bc1af900db764042a03f6dda010e0b65c43b04032e994171d6af19e13f6ea124145207181ec03f4dd36eba12c1376070d4348e8c0070b01d0180197c6aa37210dd6dcf106c1001c2a062901d2406cc0eac1c9e065e9aa0dc14a9cc681372374001d7d06be8aec1bba3f5071a9db81bf8edb9649041ce54ba07285037e4f106fe419dd238073f41b25061f41b37062841d2106fcc1cab076e8db01c6d070fc1c61077b83841b76a3b12c10617803fb6501070dc369cca0107a0fe952804495ec84a04e8f210c4241069377065d40061e81cfa00ec845057e419fb6ea0241edba819042d81c25431a80b050ea04281371fec810906dcf206c1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41ae3547b588c1b2306b955813b4d948bcda001d5084106999fc13a878c1ab406ab96fad3698a8106ece98b206c1580074f41a41b6f623339077a15b40074f01a01b6e074b13ec1db55fc6226e20779c1a6a56c77033800927b42406706db4453a3a75fd623065edb841de657756b070843ee54a01336b9dc75a0419e906bbd5b01cff56d56e016b819aa06ed01bb8071a01e33078b53b019785f8076c41c7454b962a04cf94a818a7062cc18ab061a40150848147e07aa8a1e206be01aba4e233a7342245694fa527ca64219056fed7699281009cc1da13fc074cdf13906d941afd0689419ff067f419fb0074313041ce206e917e97e17d16d8f076ac1c6e5313403190dc12d2e729d0c64133e1e3b5da74a07b69cc641113b4187e062a9707a88021c4041eda7109041fc18287ec47e017067dc1b7f067f41d21078801b3d7b5a43c81b07b7204241366732810b0404c19f706e941d6b067e41cb706ce47f88a09992b00266067e01cb606ce12067b81d74067a87ec7f2d772528106fa4fb81d25067c57ac1c61075f96a6d77192815ec067d01ba206e901aee079f44a81c6e00c643305dac031d0cc100c943305d85d9403b1d101078e41c781b54f247200b97440401908081192f431ff4a9b9ca74a04cad294006af9284186832ab9dca7a053900329d0c1001875526310a07fb1c4241 0x43fb5da01075c01e2200d873607b60c82414c193806390d07bf818b4060a801d90441063a42e59060123fb28c2412661019375a1872a31b06d761ca81001924421a30b054825b290a8102d728ca8196ca32a052ad5e53f14880074e81cb206ee02c819f45f0071a81b381ac685911ac03f728c1fca310904cd1cd01bf836096c832a06d720ca814f75744f9a872109053f01ea44a5567565001caced73109048dc1ef8064310804ac95a12881aa256256400dec0254c901075f2e570cac1b95dc3b041aa8011882941e6e079c10f81bab60f906077c98e5d066dc0361cd416bc00fda8504036a0c814b800a843104006e98843d642801e6917a6d59d6c019b4634072c018e4063c018a2062981ee80681c192c724060bb21cc424100dca8507fb28c64100ca81206068c4281001e81e63561437556a819ae62e072a818a01fb4c18e21fa062f81ee2063a8189c4b606cf05d01ba000edca3044acd077b83fb6c60107ab8ab01be006ef8193b720c2410e600cb8110419a65ee4f2081cfa57d0672f946006fa08e94980071e41d41e3e06dec600ba81307faa0424106f9d6c41abd0dc952805fda55320ec136c0002a0c54136736a069a5fcc798183b079b0790042b1c1c72078f43fb6d20106d078d81b735b7066cc1be11c1cf1067c45076e81c7d0709d2d94d018b1062f418b557d06cbc1eb5) (cond (Nat.blt j 24) 0x1634065ed0945016ae54a8c6c106f87b68c42410f2631065e10882e550201004a01ce2638068f01e380696be077a01c2e06ca81efb079a81ef12220b06b61ba6878f73aa0e81071ec1c7952a0609d6dd6801a376af67f5a300dc634040318c8c156b063ace06684a5bd1d7ad690192b006521304036a5481dcea95a0418ec4696a4b4d962a06d7659281277076901afa2795bb27853e2e400fc402d4c901b5ca73a0418e9062856ecad13b56d80078f818627ee0642108041d7b5370724f75e1742a81b04ab1672a831a056422001bfe0f8068a15d19c01ee11b3071a96a1fa01e3a07d941bba06fe8192e061f0aecaf057ea075e03b6c974a041caf2e101fa01bfc0f607afc6c41c685a6064b01a2657296ca74a04ba4185590b854f81b27061ac0065e01e365ac4e7063f0ac42e508601b5ca94a0438e52a0ca8164ca32a041bea2bc001d7706fd41dc3bc1ca95ff0688c1dff401ee2078c47a4e071841a3106dd58b41ca734036a0c4100dc8360403720c4100dca310403b720c1139067e8407cdc1bac06faa5760ca81610c01f29062fd9ad53436590601001ce707ac01b31061ac1e295a506afd6855fe59320ec15225ac66d75d0a8106bdf5d3a0ec1001d6b06fa438c6f41affb2a0e41070d01a24620071e81da207aac1b2c064e8186606da01ead0624f800a8731041c7b5f1067d41df1 0x1062f0bac1bbc06ee01b0cd81cbc6f20678819f212a0087103044a84fc046563a07ed018f01727ec7286657ea0b326c071e11b58c11a81df66792f9066070a17c58e2d770ca8106dbf5d3b0ec1da4ec3b042ad406d9690b206c1072d84e8007cd81c6f2818f1468001c720e407cfc1e7016c07cd41f37266341b6e00fec35041873123077ec1d2567b069fdc858f8191ad41ab107a8c1cbf37e069d4a071b41c33063bd198706f8cbac19b5066dcbbd6d0186f062e418bd46d721830b050860c2c195a721a04c941974da7e32b069d30cac112c001d650919dc84186906fa418715ae5ff5b45fd060dc007cb41c6643c62c475077a01c62070fa9d320ec15be129001c6806d90186200dca36045841cfb671069d5bdd8d01e2100edc33041f3323a3018a607dbc199698806bc81832077815f02dedb729281625667a42c31b040320c4c1b5da42a0403b20d017e71aa43d464062e7693a0ec10019b56ef62c07cb04e41f22070fcae81935066cc193f6615ffa72c31b04282d769ca81872c31b057a1bc97cd0e00074d41df1135073bd9941a696eb62806cf41efe22f070ed7b42e5902015ee007640104183f07dec1c7b071e5bbc6890d41a636b10c1cc1ae500a732304192e062d97c005f907dcc65f7b5da62a0430fc06f98207d841db45ee0f15200109c18231cbc419ad0e600020c40c10f5))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x1293f460dbf81afc00ca833041eed074a53701cfd074ec8f418e106b8d9c80073981fa71b42ae27e23743e060801cf2081838441be03e7063f8000cb876041cfa76c401d34463240072c46c4182b7676a42ab00c8322041bae071e8e0608b6a3b0ec1073ddcc41cff060cc1d6106bd403f28d416e8011fd28018250ee1261ad2a700db952065770ca81060ae56e0ca8106ea01c7a6f6e3b0ec195d742a041cf4063a8007a85b9cc981ae9073ec047907698698a801cac072d958c4e8ee83fb6da0107b9c1ea916712107de1a7ff7fd73b7390e62c4b5ccc03728d41060a01cec073a803720d411f2083881cf506b941c296e1074ec2f41ff0071941ca30f207f8c18ef0ef63d63b001ca81a206ac97f9ca81e6207dd41ee407dac8f42ac1cf4067f98c97efb72a0a410a66390a36676200669c1f81fc2801965065ad3a1c8c284288be01e2506dec1c292fa63c54c973a0553298e812f700432000419e0368632a80b04d845a41d355e35bb963c81b0400788c1d7b17b7f572f072843cc1f6e6e506b841cefba8dc3b04447c736060b01bfe0c1c78063c178d7957a721c84241061ac1f70631633011ac1d7817807d841be0063f1fc02e49c98d81b6e632630061a96d18f880b406dd89001eaf3aa073ac5ddfc5cb59a81f60071f656a1ca8163e07ee81b3e0087217049101b6f063e6552a0ac1 (cond (Nat.blt j 27) 0x41d24070807f81e01dbc07f9c1c6806688306fd8192a06580196a6bc7b8075a81cf2073f81da0db8ea3b041d001fc07e941b2a07e8c1fef06007f841c20064f01d3a074881bfe076076a81fe7241a280b7421804d8c283407b9c1ead40187ee5d0e41974ba3b043ee54601865b32b0436dd4601141d32517420a04193f06ccc9f41d6125242d5001f406e076c81fe7601fb906fe01934074c9607df41b2206ce81cfa06fd81fbf17407ef44d0bb9007dcc1878fec7439040328c8c100ecb7504193b279edba439042065075c94dd881ce0ae801ef07de01afd07f88193927707dd81fb406fcc192f074b41fb807ee81cf535695ba42a04eedba30907b6dd0e4100a4213061ce8c6c12c4d3b6e88641206074d41b2707495cb6196e8ac152f07aaa576dca810698c1a61b72c31b05bb801e506c9c1b2d07db01fb057e073ac1d2d77f07b951cd1d41d672a9edb8439041bea95ba32a0656e10a81edba3190610a8c6c1001fa8563b74c83b05de050758004b01bd5c1d7b07e988141bf700a8323041d2e06fb01c260629018a2065801d28073e99e8a901bb406fa01860b74ca3b05dd656dd0a81074f001b907e904e41fa20f932d18193d677081bb1066d41d2d06dac04ab060c03e46e0ac8206bf9c813fce441bb6069001eef074ade074f48fd9d01ae5006d90075d01fa113607dfc3d81cb6 0x41c6d076fc1fa362c60ab803b2094162a06a829d320ac100ca322051ec394053972509821080460a1dc19ea070bbb6e086410a1a01cad072a41ca7066b419a306085ff5efc18c648aa7fb6ea241181a3033e1c8078b01e327fe16807888928007fe14d41db72c2f898c282c33d065bedd30cac1065881da87fe7fa2b106dc9ef0972009421080428720679419a90a1901ca34347c036d950134a9036d4ca01068ae52e9ce8154ba73a041e25078adfdc5841dfbecaf87b076fb2a681001fef0075427042d01d3f2390a090196507687b7210e4138cc81d7e2a706da1ec9fc01dac07dc028215f1074e819bc0954218047d81ef16fe0d952180559a576dd2812b6eba1ec12775f4069a83bc029d08c163746600a6427041d2a074b1886a02c1dcaf83b076dfa0ec10db6218050badb28ca81076f4028acc19ac426062f01d2a0019377e3075fc192b07d8c28223aa0728cacc36e99201201a64064b01feb065c9aac18665296e80d952080460e02b024193307bd4a0028c8a01ff1322074b81ffb06c07fb41c2a070b019680759add70cac1281f3f075ec1d793a6071fc1bb91660788c1dad2af0689402a548410b106cd01928066a8192c6e300954240436e94601064c01a20068f9ef1b8836e996010baa65c32b05969c868107bb41eaf51a420a0767b29a81064a5598a98006207f8c1c22)) (cond (Nat.blt j 29) 0x14a795dc73a0418380ed954807b7f2a681001e29077c41871061d4187b0edb948041dea94ba62a05cfedc819052809d40081a650698428a6076fc0077b81ffb077b01e30332078b01ff40a627b07dd81f747a30e95218042981a6123700b97540403a5d5010a2901bf706f8c1fed0a84218041df60edb7680428ac3530a74218041ae20bc3fe06f901fa20f9b74dc3b072e5d0e41066925d3b4ec1076f7fb6a0e41072b90fedc309043b69da0195dc84a069d74cac1842c30b042e9d46010b8001f33068c41dfb077fc28a6075e41ab9075d419257ac132077bc183b95edc4a07b63f0ec1fedc809041df006ef8193a130edafc8b041da56f24a15bc369b60ca81001a2b0a1b81da707fc81df707ef419b1077b4183d060fd6d41daffedca8907fb720e414b616166395da74a04192c5b464a732a0518c019084815b55b7075e003e1cd41edcf83b07b6be1ec1a6dc32a043b699601001fb8076b0287f077b8bc01bb807eb81db80779828630098526053075ec19fd06323807ccdd801903e5486010c19a458183057fb6e0e4106c140076a0287b077a8bb01bb40778803b6e14106ea4182b0a2cc28700758418e700ec435043b1fb802ea0cc195db64a0657fb1281fec2109046065060a01ba6064881d20edbfc8b041d6d76264b832a069ae0ca817eb2640da62080400a1c01d37062f41f3b (cond (Nat.blt j 30) 0x1073a9bb000a3f8adc606cec19a7da7ec3b0418b265a731a04cec00a2c45801db60043100041deb06ccd2d0ce418af4819a306ba7fb0c42410028fa0a5f0010840c1077c01dec0c28ad076c81de81c4f0019485814b03599c0079d01e72063903d448c28ed065a0e8002a1480152a431a054860c2c1066e550028a7076b01de21360608d4a9d0681072acdec8071dc369946010a3940078dc1f257bf079e4dec1c63079c42c41c39062ec28f016248283d07efd8e48078cceb41c3362b123062f428a40a2881c3b070f41da9c842109042d9ade9ae10a817f61310c36988601062803065d01a2a07480007785dc36bb1da81071a836990a01001efe7b80a39c28e907fb9afcd842ec1c36421a80b05ad8fdc1e6562036c070b418770ea0db6428042e9d0a014614ef12c65ba42a041eaa0c3b41b6676947ab64c83b045010fadb290a81b6c842a05cb06b94a7fb20c2411b30028a9079a0282c0c1ec01d508c1790ecac81fad069e41c210678cded1c800a0c028a75e4079901e6607bd81e828e159ec02b5fb82c91a429230075425041c79069e41a750095425041cb826c0a2e41aee074d81d38074c81a38078d01e38062b100a0f5181e8c014c80812bcfed8109041da400dc813042069fc8001eb20edc768043b72a60127b00dca7104187706db4ca62a041ba98b606c10018fb73e1ec1 0x4073946407bb01cba0029602f9074dc1caf067ed1c41e7d00a4312041e3200a731204be46068f402e9cd41061f01ee007aa74dc3b04573443b07b9c1cb9002926074c8293d7b60a1b81865481ca03fa0a2b01cf806d981c74061e41e2e436068e81ebe0110608c1c7f4b7077d419f546b4028210a588a00ca3130420cfe01cf606da0186b061b006620a1ec1e751ea72c07dd51b419a1071dde94da4034293f0a080283a0a3b45f01ca6067c9cbc5fc1ee2066e01cb407aa81cac07ae90d8fc4ad019a6066801ba6dbec76a04282b07dcc36d94601007510105788197f871a30b04186607da18ae1c681018ec0194c5410a0cc014c408107fd01ff6077a81c7e067a91801e6c061b970678019b800eca350418f90639dc89ab03726dbaec3b041eb8068b01caa07ac10b000a5fc282f20019485410a4ccfa81ce807fa0183d3e9060f81dfa06cd0007d84292a076a41ae5320074ddfed0ec28e016f074841c790799c28ea00a7424041ab400a7422041eb307abc02a1c9817e6071c882e006d881b6407db818f26fb6ff0dba42804f060e440a0a401504081077d98a9d0681365070b4d8c18b97019ad06be4c001efb0a48c1da206af8be41d304f000a97430481425d0420106bd000a3801eab74183e081cad6f807cf46c8007cd9fc0183d2ad072e81cac5c1f3c601ca013463c068b01ffa))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x5aa0196c0a6a41d2e068c818b30638018b406dd80088c8286f07ef55074b4007ed8297f077f81b3a069a1206184407cf0194307c891e81c70071b028f043e0739021af061cc187e076b01eb4061d000e20b1076ac007b981cf2069f10a81de407ca01afe0a4f50f01ce2001fb33c183e4ad0a4c8784297c077ec1ceb068dc1eb9070fddc5dd1ca81f277e8073e51b87906b0a081bb506ea4cdc7cd1ec1a7b07bfc0073e0293b7e70a1a1b981ea806bf81afc865a32b041bbd0dc86580450eca768051dd9a01efbca42109041cec85ba42a041f35010bcbc94dcbd81bf886ca42a04283f001f7c00a763107b6e98e4107381da41efc073b8292f7bd068b029710a5cc02ea1801417bc1ee37bd7a05af076d41ce55321be06bcc1ef306eb41bb31e46bb1e806fccbc596e10a8117907cd82c00072f429700a1a4283f07edc1e540c1d250748dd981cfb381ee107be41fab4740738c292c073fc1a6f07bc41fa31e51b91e262b841a041b7a25ca800a0ad2007651104296b077a81b26361075e11f029211b0075881cba07aa0296d0a0a018a932406ea029750a1981fb407ec8c865a31b048062f5cfdd88a0db9528042981ef476246f4e60739a1d68c6c106dd596e8c6815e607e91c906c802ea18817b3841a30b041eb8066a196e1068107b9c6e0007a807d5cdc1fa0064ba1d70c6c1067cc18a1 (cond (Nat.blt j 33) 0x428b1066bdaadfed7c41fa71f5410e90ec7a8301ca848c1eba00fd429be56906de53bd707ced1901d25270065bc19b107beda26c6f707ddc1871066bdfc41fb30fa282e5cca0106ee01c2606ff01c60062c803f34ed541f394620748c9b8196d07be429be07cec6f029bc078afb720c64137c56606fb95c81b760ff062c029508601070f47a96068b47901b6700ba9500402e5888107dc419a90028a62693ee401f360a3c01d2c0a4881f2c4e807cd10f41cfe0ea1e706af82e5d0a01db9e87b041faa066988b81f6e0789029304400a1cc1feb0a2941ef14e5341f3143a073ec19630a6d81f331b40a3b5e9029b4074bc1d314a6074b41e7100dca86041eea678159ec032a0d8167d07de6db20ca811bb060cc183733cb64ca3b0429be0ec0628400a5b4287e0a28028e800cb843059d4dbc1deb565341b31070c428711b80c1bf1a842109043bdf07dd000a2bc371946011ee65ca32a0597210a817b95f8001ee50a6a81a610698c1cf7069c490a7e028ab0a1c428692018fb0a2f436e54601062c41b828780a1d80148408107ab41eb307aec79cd07be41cfb07ca47e830a1a422429640748c1cff06ca58952a47a5ed81c97d58006d418a4001a6d07ae41a3f07ac42873875c32b061d68cac107a94523123001aac1fb8081c828a40730a1a01ebe0a4dc18bc078f08cddd418630a1c01fbe 0x1075c4296707dc54b41f794a20758c19eb0a7f01f39288801abd181fb922a23143d76407f8c1bb106dec1b29223079d429a406b8c8bc18f10a3f47e09992e81a390608d081de883ff066d4b9836590a012c1b240a2c000a3a4191f07e9429692ac0a3ad0c41cc19e90a7e81ee74754b922f06aec1b277630a3ecff8007eb10c14a81c81f7647f0758028e82ab066a81f360a7ec1f781f9069c07c42930682a741ec301fa4077e018db7829f90d72c7a8036e5401078a5fbc8ac042e52807007dd11f41d3e066a01f340a7e41f761f7069b8036d94810fed6580436d942010a4b41d690a4fc1f690678c29f400cba71047dc1ab407ec08848a10d1cec1ba806dc996a042811f9079ac1ab90639cfd47b83b5fe4af01bbb12ed6eca4a06d931cec10a294007e890994801a01f6c475074d828be2a1066801f2c0a7c41f6e1ef0699879c2926402a6a1e200b9823058401f790678429ee301a46fc36d442010d951080401508441077c802d50501009541405f801fa2066e81fbe1e654795ff0494036d91010709c286106f8cc54b973a041bea0a3a15cedb29ce810a0c436d8ca0142b971a041c6d070bc03fa4f4701f60469074a819b20a78c2a6707bf07a81c6677195ba62a041c2b5bd07dec2e5cc601066c8d07ed8028207da428af1498cfdd907cfc28f96a807dad3c41f3d4660749c9c81971)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x1fec83190419e97ae4ee06bdc4f94a90c28107c901ca447143206fd8053f4650a707ead2d02a2e0a3f4b8110a5f41e01bc1cc1c01e77181f670f6eba0ec107fa93b1dd41aee00b101c793c1b41f3b46353d0a507ea52c81d730a3ecaf819bd408d81d81b828fd067fca8596e8ca8107f901ff2067f08d82820ecaf83b0489c0308341a82aa4401c2807307ed11814e82881fa64af075c028f82bb066e81fa80a58019fc0a8a4193c1fa101e3036716514306ac25ae9d28107fbc1ffd060ec8948900281fb0068079e062c193a0aa88e070990f82a2707ec828f62b90a007e98293e1f80064213040259090106cb8292406f06a06ed81aec0d621080403590901078a8293c075e0296e07de14d01fa04a9075a81f604489c1ae41ff0fe069801bb23d09d34262ed00507eb418c2a7d078849070841fab079cc1b019028f10670a5c4ad028f343953307b07dfd2a01d6907e842939067c419f50a8881f3ffeca8090402a0410147a0eca958050892f88b48d01bb406b801b7e76806b988c81f380fa4bd068f07c0ba5df4b06098f066e028b4141b28010d54bc1dc1f7b4a40759428ed2b0066bc1f3b0a8801f7d1fe0a4dc1d730a5a41f73069cc29fe4f023806b7690028ec2af43407607df029340a7f41fa807e9819de10189f0a9e01e6e06ff01dfc09b1ee33b141aa407f90043307507dec2935 0x10a9a41ca0065d95a58aea068106ae42877011e028fe0d9b4197f50406ff10dcdfd5c82e81fbe4e7076a072657ef067c81fe00a5e81db60a6b01fb607df82a63261068c17dd2ed9b0197363c071f82a69567065d01ab80a1d99a5bc19bd27a12bb26a0db7428040091d95c02e01fbc4e5076985263067c1206b98183656507fe01c7c068c01c3a0a0d028c2ac007fc5da11d55bc2dc1fbb4e4076944262067bd107ef42975068c42a3e0a9f81f77071d41ebf07adc8c41fe90714b84b922f071841e6f37c6670a0948d836d50a012380a4f828fa060d01ff6068b8283223a0a923963f0780a1d81e54ae5c681073941ca700e47256c0b407ee13841da207de02a3d07ee88ec2972068a82a3b536269270074b82a3306ab939850085213041e3906ee50c023b106d9c74e40a4ec28f743e2c1f2743d063c429350a1f419f37b84f8078fc1b210a9c85a11dc1f2f070851f0007dd91c02a3b0b207ee08e41a282670a8c41aac4e4302970534074a829aa4f8075f85a81d3400a7522041d2b00a8522041d2406be01e222ec07d3f807c071d01caa1300a4c94a904281131528310a041c26065d0046b0ad07ecc296b52f0749429a54f31c1d2f07dc42a362340688c9882a2c06a9c9a0029d44810075211041e3300a7320051b92f09995881fae4b7075e02a313a877a06cf92ec292c0a1d028ee) (cond (Nat.blt j 37) 0x107cdc1e7300edc84045066b419b907fd81fbe066b81b2c187207a01c7000282d3028e10a5ac2aa20a694036e6141069901a6a077b01b2a07cc81e6e078901a7e0a8bc1dea06dd01ffa066ac19b7fedc4390419ab182823baedc8a041fbaebfdc8a07f71d0e41fdc3109047841c69001a6406cb82a33077c03b72a201dca743907728c4241062dc1c7f0129820028a50e70a6dc232006188193043d0a2d407770a29130604a457e0e607fa93cc1db407fb029a40a9b41faa067f89c50062fc1c287fb0a946319de84072a9895eedb8319041b6f0a0cc6ac6a0193d079ec1ff74e64e76673aa39e881ce5063851bed8f206c10034a157b0e307f9d3c01db1067ed0741fa7067e41fe90a68c2a6c26a0bd068e42a6a0a9c829657bb6a757006dd41b3506b841b6b62042b0a1fcb84ad41ff506bbd8841c77077e428a70609d485cc2c1125065f03f406cb0708d0f91fd5e43841fe54ee076bc19f9381fa50a9a81fe72680a6841dbd0a6cc1fbd06af42ec2a68060e054e307fcc1de353a077841f250798ca881e770b672d065e819a60a9b9c88197b07294296356e06afc287d0fc62b751a05bd837226a6db7ea3b04b8c7002a23071c9aac3f8ac028a212106088047b5750bd07f853a81dab067d5707e842a6607f8c990297d076e429af07ee41ab90a990407fbd4d81f2127e873a81b041975 0x1fed74390400e7fedb8290400e5fedca190400e32ab0038bfb6e064100383fb6a0641002fbfb710641002f02b400bbfeda3190400b9fed83190400b7fed43190400b507cd800b4fedca090400b22b0002c7fb6e0241002bffb6a0241002b7fb710241002affb610241002a49f800a8feda3090400a6fed43090400a4fedc1090400a223a00287fb4c424101fd81966001f803fb7141001f003fb70c10028315750028307c00a0bd4bc00a0b8032e95c10028be00c76550400a2f0029d94c10028b600a98430407e75620028e50648000aa9c187701f91f9c00a1b03b000a3bc197a002aa200864270400a3b019a60028eb0649807bc463002971064d000a6919c800620a3b428f7081e3d0a0bc1a7f06a84182107fc41bbb26506dbc00a9ec184ab829a00aadd30c19e1067886067b41ea607a80282e22222911d0f206c101f07da01f620a0b08808f4371d0a01743c80b0400a9d9eb41ff3701d7b0a7ec032ea0c123d6f30aaac28e62001d4c9c12a7142827069dc8f48e0aa1fe4df41b211e55f706da5ff1cc7202c1f87310904371cca011f801e9d6075d429f500dba83042aa50a380021d4d41077bc1b7d43b2332c8a81aa706a941ffd069a41839fed843905fc81de606ab83b698a0117d7f4071cee9f70ec1fedc31904007f994a81df207ff828e40a5b82aa507ef81a6eb9c742a041ded)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x106cf41b3cfdc4309046d0296c1b30a6d01f300a31b8dca43090400a5c83a829a8fdc4319046c429691b00a6c41f2d0a01b5dca43190400a9842a6b0abd42c2c0a5ac6ac3b6e4a011740a6b82be307e8028e007ff81f7a07ec81b3506d841b360829641b10120a6841cfd072f43a02d81c270a5f577bb5aa061b01e31006ccdb401b2372006c7b6ff2ac1006bfb7f2e681006b4dc401acedcfe8b0401aaedafe8b0401a8edafd8b0401a63bd00694e9001a406cd401a3edcfa8b0401a1edbfa8b04017f06cc8017eedfca8a04017c33d005efb6fe1ec1005e4e880178ed9f87b040176edcf76b040174edfc86a04017206d9c0171edfa95a04016fedbfc4b04016dedafc4b04016bedcfa4b040169edcf84b040167ed8fa3b04016536d00593b6be0ec10018baa65d43b040062c69d720ec10018b6a65c83b040062b59800062cd7c40062c81aad0018aa060c80062c018a00018af65a873a040135337004d0dd80133078e00132078e40131fedba6904012ffedca4904012dfedba4904012bfedc849040129fedb849040127feda849040125fedc749040123fed9749040121fedb6490400fffedca390400fdfedba390400fb2fe003e8ca400f92ed003e3fb71ce41003dbfb69ce41003d3fb698e41001863dc875390400618418f6001860fa875390400ed0e4003b3fb690e41003a82e000e9 (cond (Nat.blt j 40) 0x45c41cab7a10abb43b42e03b6a1a0103ea1cc6417a107f0a7ba1cf286c113c067b418ed0e97a90f042c10a217c0a7a21cf706c1002b660acf0f0b1d42aae0aeb02afe0fb246c42b2806eb01a390abf02ca90aee829f60a7d029f21c3a4838fd061317aea3712c1067e02af3843c10b07f210c2416bf177076068d4fc29cf706c1002ca40aad42b610abdc2b37068d029ef0e42802a1d4810dca7580470a78c19ff0b1b82aa70ae942af70f40ed9528046a42b203ec0a7a829ee0abc03c42c6b0aae81db0074d99fc03b71141168137badc76a042aea13d00c7403041a22066c43b02c418ee068b47841b73831c40b04186d004fc4b83982ae3072bc19ec281a2b2cc0aad42a00174068ac2aee0b1eea1d48641c8752190761d48641752840b041df2752810b042ba70a78429b70a6cc583f72042410b5138ba7d84b0418a0067929cf206c1068890c7202c1f843109042aaa07d002b230b0e829790a9bcf1780ab8c80c1f390f60ac181881b640a6c41b650a9071ec1e730f8fca4319041c360660a6b000adfc29b90ae061e820a6bc3a02e028c1ca10679c00a6d82b7e0a9b01f2e0a6743d4edee9f712c1070c419e5001f340f10a77429ac0a4071d83cff290c241070c418429a7002abe1710a9b02b6a0a9c82b6e0abf02c330a5d8296c97edc4a043b41bfb062f429ab0eb0a1101e6b 0x6e9b712c1068981cbc246fc6b0031cc0c1a31c30b041ea626b069c01be6841c30b0440a8e4282f064c439e18a8c6c10ed86280400b2c4282a0bd0a8e88c01ff062a841a040074f8dc82a280e20a0a82bfc0a8d10d42ec0242cac6650adf42cbc6a20a2e41ff9187842cae0b2d02c6c3e90a8cc2e831a33b4074f48b82a27071cf613b0ec1067f01cb8076e08b01bbd067fc1bbe002b7b0b2e9a8028b73e71c4076945c02c6006f942cb2079f41bea1e806a067ec1cb122b3a706ef41bbc262076dc293b001862631066752a31b0400ade02cb767d0abb82af00b2bc29f20a7a01ffc071e02a2807fe029620a1f828b422d281c200a888283a074e01bb906f941bba2350a8c82a3022b2316610b921080500aadcfd08c6a4b0c6c1232002ae50af8c2aeb0af9c2b750adfc2ce21e90acdc2b33069c81be50abcc2b3d3c29ef0a7941ec1c75064ddeec1a61141a71069981a70dc8731907f71042410a88c8b429e522c0a8b4192f7b4dca4109048c000ab9c29e1071c429ed07ebc29f10aba7710c42410f80f7077983b721a010eb65280721f50ec100eb764046a3f50c4241b96ed4b07adff52c10feb9280400b2802ab90aedc2b29126506f02b330b2d02ae506edc2b67069902abf0adc4c1c1a630c2aed06e902fbe90c42410abc83c03e418f4002c3276b0abfc4e81c73431ca0b07f10c4241)) (cond (Nat.blt j 42) 0x11210aad29cb202c10ab941ceb26a96dc32a0418b9005e00372548108184d06fb01f3c0a89969059401b112d06ce0296f002bb00aec82d3d581eb20b1902a7e173064fd7a81ca41750aada5d320ec10b3d0025508014370dc9428050070c0c0b1c92a2577192815590b206c1068805686ac49c0329ccc10a5a028f626a068e01f2c063a01a3aa64c73b069b1d0a8106dcc1a39001ea90b3b1bd81b35742c81b046c49941a2807ca018e4068da99320ec1421c80b041b6f068d41a37a6dc42a0429f74a54a112200807a902953d803b6a501071fcf072edae802e548810edb5280400a2d08da50f206c10f9302b630a000d9744043f000a89c2cea0ac8c2bdd6820a2f428b70a2cc28b10adf42a3f071e43dc6c01f88cca002a260ae7190b2fc2bb00b3bdad42b220aca02bba0b3a431c1aac06ff418770a1e028720fc063f01daa1775ba0a8f86d8282c075c83f83b594a0100297c0a5e029740a5c8010c41812300ade42a3b071d43cc01d085411bc07915d07202c1002a200a85930b2e42b200aea82ce10b38c40a8e01ca8072a82bf20e91711ba068a82be40a9c82830066844b803b6e5010b09c2a630a9851f41d84d81de30609c19220add41bea5ad06fac1aaf075e41a2c23223306c843be5771d281013402aff0ae9c2bb10b2f82c6a0a08c1db1075c41da517c16a072fcb0b1f8e (cond (Nat.blt j 43) 0x41f1cfc4a42be00aef81aa56367b292812590ac9e56e9ca81401efe002da2601c2f682ab9070c41ec1ef716a0a2c42ae50b1cc7c81a224ff074b42ae31b8069cc1d2923b22a1ba6c58428a1066070e429a70afdc2ca9066918bc2aa10cad81aa22b4781f7906cc41de10abccc074aedb71d281070a02bf007988007907bd42ab71680a2bc2ca70ab846d819a226d1f062d074ac1a710749c8e48a06e1913f0a1fc1901c2c0b6816070b4293f5341790dca948042ae20b1c0032e04c16fa942a81b0550afc82c360abd81882db20a6b1ccb202c10073103069c7202c11c2afd13800edb96045b01cbc073b83b2992010b2d81b370edb658049b6d974a059365ce810af900073965b71d2810ed9428042be394dc73a059371ce810aeac3b590a01b9dc74a0590a9c6c10edb958041a6b002aa206fe81901ee01330a1e82aae0b0f06ec19eb4e8073d82aac1a1068f01cf22241f31a3104a8286a3c1c220a5c02be00b1c8196d5f80b48c2a6a0a8f01f680a8c81a6b171207a73c80b044a01af907e942aed0aaeca073cc1ba2002aa006fe01881ebe1310a1e02aac0b0e86e419e94e6073d02aaa17f068e81cf02221f11a100dca900449c2867301bff0a5b42c6f065a97d41bf40aef42d680a99c1b6958031d094107ba01bf40699c1f640a8b9c87202c1ba7d83b045af29fe0ec106bcc2e9c8601 0x4ac002950c410a4e0b882b6e0b2a82c720b3fc1f380b5ec1aaa06ab860a3d828f20a6a81cf81af2e72620ad981c6a964da3b049c8a957a0193c07edc36fb07ff65b690a8106fe400a0ac1c756f6b5c872a04007ccc2d760b5e02b210abf428b70a4fc2a25ba8ed3b048bc192d07ea13f41fb20a0981c732a795a842a041c686633240a09c1c71a72d31b04193c002b290adbc1e63954c73b041be50edc658043b7256010658c1f2a0aaa01fa60a7b029f00a7a018fd074f01d380abe82af60b68ed3258e810a5b429f1632b4c632a043b6a560123f1a607dbf1b69ce81012e12dc2b71069f19e4297b07c941fef0aa8c1f7f07dec29e70a7ac29e30a6f58bc18f807ffc2ae50abd42af3078df72a0424127a079d05a400ab9c2ca1074dc1d3b0a907c942d6817816f2202692380a2fc28af068c02af30abc41cf752d1e606a8492af078cc1e73069dc03719481065801f81a77092ad5a0ad41f220a7801f3016800ac829770a5b41fa5069f069c5f403b595010ed54280553718e8154dc73a041f2d2bc7e606ede98f206c1002abf1f80a107bf45c028b70b2bc2ae91be066a98d41d33069e4a0abac2c792302dc901a285251670a29c7801849849d41d2f0b5802da80b1842bfd06c07bd41c3f070d01a42ce2060781c353029670074213046814ee9cb206c10ed6508041b05d04071ec1fee))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x41ca71c1c2327427e5260da42180419b85bc0c9c02aed0acf4292d07ce5d847a829f50aafcc942ba1079ac1c3696d832a042b30221002db4062981ebb0acec19b42b800dc97104282006fb96e82ae2070cd5b08887ba5b68ca810adf4056807d815a41c31002db00aba42c7707fcc2ba3074b4292b0b3fc2b3b5381820b7c95a01c3007cf41f3f0ab8c50c19b2002daf0aba01eb8301bb90ab89bd29d360ec194a732a0419afca7d83b0400b6e42b7e0b2e82c720b4bc2a3a5c196267914aa4282c070ac1ebe181966060066b59ec7002aeb075ec2b7d0b2e42c710b4b81f670b6b028ed075f53e02cf34f70ad842b290b6a8bc42967061201fed09842180580b6dcbcc29fc07d901c7e065f6d5320ec16ee065f829f70aad41f2b0accc2b2f142a3750988193f676621830b04a954bc28280709c1ebaa74d32b0419616c19a8676ca7d32b04007ab5bac1bae6e9001f600b68c2cec075d82ae4075d02d2768ba93c42b3a0a6d081c032a54810aca54141c712ee07f8429ad0a6ac29a9075bc1d6b074bd7b5c964a0478ca949d01d361bb071cde54da63a055369ce8107e90197a06ff01bf407df0007a9c29212384c0075b02d2306fd4ac432e40adc02c7407ce82d7d0a3e018700a3d029ac073e86c4ba49902b68071b042752a85eb064fc1fba19bf82820141bfd001d6b0b4881bf4 (cond (Nat.blt j 46) 0x41ce5002e3e071dc2e3c0a8941de70af07edc2dfc0add4b8c282d2f40abd42bed0b5f82da00b7e83981ff70c19ba060a0287132b081c6d072c02aef07390182e002cb00b2c81cf7073d81fae071f432419be285207002caf0b2c42dfe07ea41fa707fe41caeca4d83b05fecb073d019bc328b6c942a0690b606c1c9eda4a06dbb692810af803fad9601c96d84b07aff72681001fac076f82ba60b4e14f01de253d0acc01de00b7c429320660b8dc2caa735602cf00b3982b6000edca6050382b751f72a82f22e11f9072b42935076941cbe06fd41cbd07bdc2ca5101f7b07fbdda02d8842012adb1d0a810a7cdca88985001cba07bd02ca207ea0d066ac02e589011657f81029f1742a80b0488edb69d281001fa4181d25070e81ce4b5ca92a041c6e92a831a071d360ec1fd831090400a6cc19ee1fc066bc007df82de10a6f029f0073fc1a7b07ff81a81cbe6ef071a71d368ec1002aba0aaf01cae0c1c3f0a0f020a9f029360a0b81c651f32ea0aea819800b6f82861065d42b690ad942a6d2e207b9c1c640a9cc19e91f8066ac00aae02dbf07db8a9040ada02b640a3f89dcb841f6607b913e3e10842410d974280418c2d690ae987d8007daca842dbc0b5e0293142e1ee0ae9418a5b610a8173a2a22e40acd01e6e002c7f0b6e01ffb401cad0b798c882af30abc4183c249dc037298c1 0x1842c31b0402e548c157e001ff60eba768043ae996010a5f01b740080b7b05dc1ff3075c42b7d077f47d81ee707dd42a6f005d81ff21c29a60b7ac2ba03bb3e40a6a82bb00a6c82bb607b982be03bf0ade0f80f842a6c5a207dd0017507fc460a68c1eef0a6942dea0b8d02d3d67900ec87105136806ef803fb2d01075ee1fb70e8132f0add02c2277e00da32304ee81fb10aeec1c770b7c029ad3e03bf005c01fec0b8c42d780aeb81e22077f82d680a6903a02be60ae802b7057c57d0788029720b6d42db30b4982c221210b4f82982e770b4c02cea775078061076b029aa0b5f82bba0aee16dc2970402e6f37b37c073f81cac3c54310ae0e4077f01e3a0798029780aba02a242f9301ca206ea41af80c1d2c072d761084241072b81fb7001fea072d4b32b07d881f60c9ed76a041cb0002bb40aed82d7a07fa02d85a8b871a042af700a831405cd1bb81d670a2c369d0c641073c81cfc001fe40a0906072f41cfb07498edd2c0207a002b390a9c40360c8c10748bb2bf62c1322072b01b7ec74ed3b04007efc1d20073b01c75060d82af7001fbe0a5f02d7007ca82902b0007ef42bf3075f4297b0b5bd6a02bab0b6902a2b0a89c2833da74219042b7a077b01de40a7a0be41a210b4073bc1d372be1ec1081c25141ced07c9c00aea01fba0b7f402a1c5810aba7729c42417ff0a2881b63)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x429f033e225313f007c6d4283106607dbcce82e2a076bc407d8c29e10b8d17d81bb10afeca898c430aab4df8dac1fb31e1b52c31b041e361280759c1bbe4828f61ac06efc01b306ebc282f0640a6fc2e320afe4a818bd7d0ef81ba20a9a42b2d0b8982e7407c8cd0afb41e3f07394cec49c1d6606ef56981cf8381bbe00ef46c8282e0630a6f8a802c3c0a9a01f2c07db029e20b9cc50b7d42d680b4e02c660b1901d600a3f828b4077a8cdcc941e72077c829ee0b7802bfc0afe029b227f1265f9114da59370ec1075900190c48106e001802e221af3782d7e58ad1006b8282a7c1f280a6f823210609c2ab20aeb82bf607fb81cb40b8b4ff401ad0a0a5e07c9c29b96050afdc2e2c0a7a421e00aab41a2507fb41ab6001aea1ac0a0a1d07d99733107ce81f260b9ac2aa43753626b11b8241fec4f20a2a01ab50b4d01d680689028ae2828ee2a00b4d83b61960186dc42a0403b44c1b781a90a095a0a8fc2b230a6d42dfc0b9a82baf3e6276202e9946016240a2a8407be299370ec10af841cb932f0758d5e81ceca6d842a041bb100f1a50a085607cfcca82e6436e33b0a2ae1cf0c6c10a2801d600a3810870c2c106eb85ec01a207ff930a6b8c0a4c82db227aebf22c10ae9cef89b8de803f2a1410b98429a00a4b01f3a3250b7cd96a10a8106dec1e651b2b9eda6a04cd03fae5601 0x10a3a0e001f02e601eb0a19c707794fa01e6d0770ec7518041d01fa436f07de029f60a7e82e3d0baa42eab0c2a242b706b0b0d04f829ea10ecce807d819c28e6081bc1b04d99981bf40680a4b01bf51e20051e90a1941e829f50a7e40372a00106908ec42ea90a8882c320a7a0fa430b8ec28ea0ff0b6a98c9ba800830711e70a18c1e029f3547e800879828620ba941dc2b240a1801f6e07d8029f20afb02ab207fa01d7a0aaf82bba0aec81f360a0a01e720b0c02c2c5e97632b3076904e801e50a1841d81f3f0a7d42be542a077f41c02bff0b1dc0372a1c10aba01ee20a0902e65073a90cc01e30a0fc1d01f3d0a7bccd8f087d82ae3068ec282306bb001e20a0f8e0a79819fe06c07307cf0cd41f7c3670b8dc1dbc441b82e350ba8cfa82aba3ab37807f813fdb9cf079902d640a0881aeb00eca75041a390c28e30b68c2d696e352762b0eca868057fc29fc0a7802c2a001c02e341bf07ffc1ae814283b07db47ac29eb0af95de042ac3650b094036e90c10a7e81afc077f8ac94905e946e786da42a041be70b59c28ff001b42e311bc07ff01ae500ca74705dd02e2e0600a0dc2e7c0eda428044b8206f9049829ba0b09029f40a7d88a41dfa5201760b5c84fc292c779006e41ff96200a0d41a81f671e50b9e970a3ee9f710a810b5881be317d3c6c1cd98d1a65a872a04036a1041) (cond (Nat.blt j 50) 0x42c652ef3b337b0a8bc18a66a70b1841eb307fb4de9cf03078802ab3643a81b04be41e640b5e8b9440b2b004135051cc0b8bc1b380b0d42c6b3f90a8d42c632ed0a8b42c3f37873a07ac4eb10a0ec418a43e233f6f533c065fdbb90edcc6e02c13202f70798819ac2e30afe02caa6b096db74a041ce50b5dc6e1936dce8100f4080b19ccec36e98e013ff08fd02a300b0f8ba02a280b0e8dcc1fa0065982e2a065e81f7c6f00bce0192a070902dac00d3860b8a42c65339065e4fcc2d6b07cacd882c39082cf737d0a6e42c3d2e700d3050b8a02c64338065e02d6a07ca8d842c380828760b6a82db40bb842b640729c1b67072981dec1003040b18ccddbb4cd0fc41ca4fc87319042c3a2e40092820b8942c61335065d41f2733e0b0d41ef76eb332063dc19e0061bc2d2f070a8be81fab2650062429a2102cfe0b3e0308cecadc8c82d340a5f8196e00fe42d6d0678418ef32f065b001c20b3f02da40baf42e730adc02aae0a8a829f82e72e52710b0d82a2807ec82c263695640a9a16a15a81df10ae98018286f0a8a4b902c3507ec54d8da000c2ca60033e50033300020b6d401ee0a1a81fc1f682820a2902aee3a42002482cfa01dc7b4286907e07d9cd801fa73720b9881de70bab0282d06bd80329d5c13e9079b820b0c82e6b0a8a01fba0a7c01a6406ca865323b53a20b5d01a428ee 0x1003142241cf20050b7d0015a27f210c6410040b4f401028bc0040b69401190a7f000d80a9a400c1bce940081b8c9c0082c7c002140090c005530b28402ea1901064142d3e0060c2a690a7dc1cb30a2c42d310b7941ce20800671ca8819fd3370b5b000663d03430bab02eb83a40a68c2deb4ff00a8653042aa2067f81e2f42a0aba829f40a2b82d2e0b7b01cbe0073019020aaec19e3682c7b2fd4290b1cc1cbc0020b4f80282f2c0adb42eee0032c032d91c10040babc0144066a40142e7d0040b9f801109c015a36800407ad000c29ed0023fe012556382e310b1b41b3a3fb3610b0ddbc1bdc19a1242a37))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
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
