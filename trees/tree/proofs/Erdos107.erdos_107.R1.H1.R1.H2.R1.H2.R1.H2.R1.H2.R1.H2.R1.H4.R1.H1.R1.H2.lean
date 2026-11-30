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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,true)],[(3021,true)],[(1385,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1001e80372e101001e00372d901001d80372d881004e002ea5981004d802ea5901004d002ea588101600c98600405002e6180101200a98600404c02e5d80101100a976004007b00d876004007900c876004007700b876004007500a876204007300a8760040095001c02840261d90100250006d07e0098762040500372d481003d802ea5581001e00261d501001fc02e594c1001f402e59441001ec02a594c1001e402a59441001dc02619481001d4025d94810000002bc100dcb440400e300ba9460400e100ba9440400b800e87450400b600c87450400b400c87430400b200b87450400b000a87450400ae00a87430400ac00a87410400880023c00a8000000f04021d910100900a95410400a300875410400a900b65430400a74c0259514100295100965430400a30076541040100261cd8100000007c1009873204007400874370400720087435040070008743304000000bf0402594941001ac021d09c1001a4021d08c1001bc019509c1001b40195094101600c4322040500310c8010120094322040400210c88100e00843200403001d0c88100a0074320040200190c8010060054324040100150c88100000027c1005432004030021d04c100f00a321304034028c844100b008321304024010c844100000023c100874030401000c841410000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x1007943f61da010078c3b61da01007843f21da01006fc3b21da01006f43721da01006ec3ae1da01006e436e1da01006dc3aa1da01006d436a1da01006cc32a1da01006c42ea1da01006bc7803e61da01006b46f83a61da01006ac6f03661da01006a46e83261da010069c6e02e61da01006946d82a61da01005b03f72d601005a83b72d601005a0372e560100598372e160100590372d9601008982ea58e01005dc6a0261d8e0100698261d4e01008802ea58a01005c4688261d8a01004e0372d4a01007e82ea54a01005f0261d4a01007d82ea50a01007d02ea4ca01005d8261cca01006f03710ca01006e83ad0ca01006e03690ca01006d83290ca01006d02e90ca01006c82e50ca01006c03610ca01006b83210ca01006b02e10ca01006a82a10ca01006a02610ca010069835d0ca010069031d0ca01006882dd0ca010068029d0ca01005f825d0ca01005f03590ca01005e82d90ca01005e02990ca01005d82d50ca01003ec4b0261d8601006982ea54601004a0261d4601006882ea50601006802ea4860100488261c86010028026188601005e82ea58201003ac3f0261d8201001e82618820100580250c8201004f8210c8201004f01d0c8201004e8150c8201001c0261842010029803b72d010029003b72c01002880372e5810059003aea5010058803aea401001f00372e181 0x100ea3b28c864100e9b728c864100e93fa0c864100e8bb60c864100e83f20c864100dfb720c864100df3aa0c864100de85aea60c864100de371cc864100ddb29cc864100dd0486a5cc864100dcbe1cc864100dc3a1cc864100dbb61cc864100db321cc864100daaa1cc8641002cf2ea10241004d72e610241004b7fa60c241004c72e60c241003b76a5cc241002a72e94c2410029f2e90c24100cd7e1d0c24100ccfa1d0c24100cc761d0c24100cbf21d0c24100cb6a1d0c24100caf21d0824100ca6a1d08241003ef2e604241001d72e904241001cf2e8c424100c861d0c424100bfe1d08424100c8bf8c8424100c83f4c8424100bfbb4c8424100bf3f0c8424100bebb0c8424100be370c8424100bdb2cc8424100bd3e8c8424100bcba8c8424100bc368c8424100bbb28c8424100bb3e0c8424100baba0c8424100ba360c8424100b9b20c8424100b92a0c8424100b8a1cc84241007f83fb72e01007f03f72e601007e83b72e60100af03faea60100ae83b6ea60100ae07d0372ea601007c83b72e201007c03f72da01007b83b72da01007b0372e5a0100ab83eea5a0100ab03aea5a0100aa836ea5a0100790372e1a0100788372dda01006ac3fa5da01006a43b65da010069c3725da01006943ee5da010068c3ae5da010068436e5da01005fc32e5da01005f49d82ea5da010079c3fa1da01)) (cond (Nat.blt j 4) 0x1012f4effb2195241012ecef772195241012e4eef2e195241012dcee7ea195241012d4edfaa195241012cced76a195241012c4ecf2a195241012bcec6ea195241012b4ecb29d95241009d7b7260e41008cfb6a5ce41008c7b2a5ce41008bf72a5ce41007af2ea1ce41007a7f2e90e410079fb2e90e41007972ea10e410099fae610e41009972e610e41006ff2e9d0e41007ffaa5d0e41007f76a5d0e41007ef2a5d0e410119ffa1d0e4101197b61d0e410118ff21d0e4101187b21d0e41010ff721d0e41010f7ae1d0e41010ef2e1d0e41010e7ea1d0e41010dfaa1d0e41010d76a1d0e41010cf2a1d0e4100ed7b2550e4100ecf6a550e4100ec72a550e4100e8ea1d50e41010c72d950e41010bceef65950e41010b4ee6e5950e41010acedea5950e41010a4caea1950e41005bf2ea10a4100ff72a1d0a410108cebea5950a41005a72ea10641007af2e610641007a72e60c64100697aa5cc6410068f6a5cc641006872a5cc641004f72e90c64100fafe1d0c64100fa7a1d0c64100f9f61d0c64100f9721d0c64100f8ea1d0c64100fa4bb9d950c64100effe1d0864100ef7a1d0864100eef61d0864100ee721d0864100edea1d0864100ef4b89d950864100ee3fb4c864100edbfb0c864100ed3f70c864100ecbb70c864100ec3fa8c864100ebbf68c864100eb3b68c864100eabf28c8641 (cond (Nat.blt j 5) 0x10179dd0a0c2c101795d060c2c10178dd0e042c101785d0a042c100fa5885d02c100f9d89d4c28100f9589d0c281010e585d0c28100f8589d4428100efd89d0428100ef589cc428100e8ffb72624100e8ffb6e624100cfffb2a5e4100cf7f72a5e4100cefb72a5e4100bdfb2ea124100dd7fb66124100dd7b726124100dd7b6e6124100dcfb2e6124100dcfb6a6124100dc7b2a6124100ba7b2e9d24100ca7b6a5d24100c9fb2a5d241015cffb61d241015c7fb21d241015bfb721d241015b7faa1d241015afb6a1d241015a7b2a1d2410159f72a1d24101594ad72ea1d2410139fb6a55241012e3b7215241012dbb6e15241012d0ab72ea15241012c8cbf6e615241012c0cb72e615241012bfb71d5241012b7b2dd5241012afb69d5241012a7b29d52410129f729d5241012949f72e9d52410128fb25d5241012872e5d5241011fcae7aa5d5241011f4adf6a5d5241011ecad72a5d5241011e7f61d5241011dfb61d5241011d7b21d5241011cf721d5241011c72e1d5241011bfea1d5241011b7aa1d5241011af6a1d5241011a72a1d5241013dfb7195241013d7b6d95241013cfb2d95241013c7b6995241013bfb2995241013b48d72e995241013ad1dfb2595241013a51d7ae5952410139d1cf6e595241013951c72e5952410138d1bf6a595241013851b72a595241012fcf87b6195241 0x61b10ca8101bb21710ca8101ba9d710ca8101bf5952e8ac10139e62d94a8101b925ad0ca8101b8a1ad0ca8101b813dddad0ca8101bcd952a0ac1019f65968cac1017c61968cac1017c9d968cac101b8e1d28cac101ba59528cac1011c65ea14a81011be5ea0ca8101ab91b65e90ca8101ab21e90ca8101aaa5a90ca8101aa21a90ca8101a992f5da90ca8101a921690ca8101a89d690ca8101ad598595260ac101acd8fd9525cac101ac58f595258ac1018c98ed9661ca81018e596610a81018dd965d0a81018d59660ca81018cd965cca81019c18c59650ca8101a8d6959520cac1019b1d610ca81019a96859610ca81019f5689951ccac10199968195d0ca81019917a551d0ca81019be1d34c6c100ef6e8b106c100eeee930c6c1019a61d30c6c100edee8b0c6c1019aa8cb0c6c100fd65cea06c10199a4caa06c101991ccaa06c100fbe5ce906c1018ee1d28c6c1019859528c6c101185d8a8c6c1012d5da948681016d590e606c1016cd90a606c1018d18ca606c101785965c8681018add0e0c6c1018a5d0a0c6c1018b1cca0c6c1010bd89d4c681014c195d0c681010ad89d0c681014b195d0868101888c87282c101880c87202c1017e61d30c2c100ea65d2a02c100e9e5cea02c1017e0c86a02c1017c61d28c2c1011fdda904281011f5da884281017cd3d59520c2c1017a5d0e0c2c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x65971d2c1015eeeb2a128100183165ca74a040060bd9725d28101df65d6e92c100182b7b7965ba4b040060a5cae196e92c100182772c765ba4b04006095ec6596e12c10018220608d96ea528100182165ba84a0407ff65ba74a0407fd65b974a04076b5a5975a84b0407f97a5965a84b0407f77a3965a74b0407ed874f83b0405b798fed3a0405bdb98ed3b0405b7d98ec3b0405b9b98ec3b0407e3874ec3b0407e1874e83b0405b3b98dc3b04056fa97dc3b04076f965dc3b0407b9874dc3b0405abb98da3b040567a97d83b040565a97d43b0405a5b98ca3b0407af874ca3b0407b5654ca3b04053da97c83b04073d965c83b0404f7ba4c83b040739965c73b040577b98c43b0404f1ba7c43b040531a97c43b0404edba5c43b0404ebba4c43b040779874c43b04077f654ba3b04077d654a93b040525974a83b040771874a83b040777654a83b040721965a43b04076b874a43b0407716fd654983b04076f6fb654973b0406f06f9659873a040763874e32b0404f3a97d32b04073f874d32b040730a9d432a04072eb6d432a0404eba97c82b0404a7ba8c42b0404a5ba8c32b040527b98c32b0404e3a97c32b04047fba5c32b04047dba4c32b04072b874c32b0406fc479bac432a0406fab9c432a0406f8a9c432a0406f687c432a0406f4b6c432a0406f2a6c432a0406f096c432a0406ee (cond (Nat.blt j 8) 0x10018abc75ed4b040721d98ec4b0406e1a97ec4b040064b6a1fb12c10018a3d75ec4b040062865d7b12c100192fd65ec4b0406f398edc4a0400648e1fb292810018a396eca4a0400649d97b2928100192565ec84a0406efb98dc4b0406aba97dc4b040063dee1f712c10018f5a87dc4b040061dea57712c10018686e1985dc4b0400619edd7712c1001865875dc4b040063ced97712c10018f1061f6597712c10018ef7f1865dc4b040063b5fc9d97712c100183b975db4b0406b5b98da4b040062fea1f692c1001835975da4b0400638ed97692c10018e1061b6597692c1019a6a5f612c1001839b95d84b040060dea57612c1001829b75d84b040062ded97612c10018b5a65d84b040062cc183f965d84b040060b6a575d2c10018afb65d74b040062b41839965d74b0407e667398dcb4a0407e4062a59772d2810018a765dca4a04006295976e92810018a365dc94a04006285976e528100187f65dc84a040061f59771d28100187b65da74a0405e1ba8ca4b040663b98ca4b0407f1b95ca4b0407e3b75ca4b0407e1975ca4b0407bf875ca4b040061b6d97292c100186b7f7965ca4b040061a5dae197292c1017c6a5f212c101f86e57212c101efea57212c101ec65d7212c100183fb65c84b040060f6997212c100183b7e7965c84b0405a1ba8c74b040060ded971d2c10018357e1 0x43f6a1a010720fda968055fd5ec3ee58a01241d0dc3b7290e415078c07b6064bdda803b729410feda88043fb6a6010fdca68043f729e010fdca8805590032a5c4106094026188811df98032a1c415ff5e91274ad0679418b33a90fdc868041830320a87dc3b050edc431907b70c824140077073e53a0639aebfb2281bafdc8a0558018f60fdc7680460fdc968051c3b725ce41dc9e87b04183c065f466a61bc3720ba65280404b84a07f6061f07886f0bc82aa5b1d428100dc74507b7210e41edc430905d610c281016d93e2a1f0cac17f7061c549d0c681217430a041948420101ed7727fa2c101edf6a7fa2c101ebfb67f22c101eb7b67ea2c101ebee7fb628101eb6e7fb228101eaee7f6a28101ea76e7b22c101e97727aa2c101e976e7aa2c101e8f2e7aa2c101e86e7b7228101def67b2e28101df6e7b6a28101ddf67b2a28101de6e7b2a28101de72a76a2c101dd6e772a28101cc76a7e1ec101cbf6a7a1ec101cb72a7a1ec101caf2a761ec10018f1edf876a040063bf73a1da810018eddbe876a040063af2fa1da810018e96bfbac876a040064865b6e96810018ff96da75a040063f65b2a16810018fb96ca75a040063e65b21d6810018f796ba75a040061ae1ae9d6810018f396b875a040063c65aa1d68101c9e63fb128100196165fba4a040064fd97f2128101ca6e63b52c1)) (cond (Nat.blt j 10) 0x450669419a106d06e00ca860042d42d02b54903d0185e063c803faa1410bbfea843905d26e2b24d1380067edfad5ac3069cc5063dc45e72b3077061aca26113d13b181fc73f53ed062cc82539c0067e93e9fa95a979818401d50cc1063d41a71edca749042614ca014419e828abc1cc1867188f44e44dfb729024107a853a40b04fbcf9c18ad0b96208061d690ec14bf010a1fb819700a90a14f80e852c0639969baa10c241062a6db21d681527430a0460109018ec068f9fa96715c02953d110638adb25d6810c9752804325cca010b6520804191a8149cc42810ace843109040062fc18e54e77e30608c03faa10100fec840403fb218100ea873056dc03f72081060c8196c781801e10062d09e371fa12c107807ffe8430907fa10c641edc9749048c1190325d46010b651080545d0c281012e850fea9680475f5cada96a041bc50ec0710fdc658048e4027048029d0cc10609596271fb0ab06c0019eb6f267472a7b0060d0193a06190032a588100ca760041a41a16e3b71d0e412f122b062dc9b5c974a049068629731a04ee402d94901202d884201215430a0404bd0b7073062a57b407a6253a1ff1fe867ac31f5b24f04bc4b60b62ec0618018a8061f819e166a0686e80543108047ececfa1cc42410b65218054a5cc681015d48f43f72a601edca84904006081dc95b8036a6141 (cond (Nat.blt j 11) 0x5ce43c83c40063d819f4061e01928067e819fe06ac55e1907b69b8018be136203803fa9da010fea86805ac9ba018e669b075dcafe8b0419dadced5806d065ec1c5b70b9de7e9d3a0ec10ec77efe8310904186db20ca8147a0620ec0e60e7001aaa067cd5c520744dae418b712f0bf4019eb067dc02e9d801061e819ec061c0192006a9c1a818a040e00eca810418bb16900ca84605fa9cd142b22b25fa8ec176b4334730a40e00e70c182e5f28ec103b728c241edca319054852dd8a5d06810bc529740a042f037254a016be01ea4e9d1bc2f42e02fea1cc42410b90b60b80018e15630b10fec96807b25d0e41069e819e300ca9640418c3fb21a016a7062943f419bb060fc18ef06357b6a1062bf72ba1ec1edca80907b72a06416ce37c065f819625180fecb6806d729d2812ac00a743505d0ea02c1743a81b05ccaa02c10ae731a80b0460ee5f20ec143e0a60a70ae0a80a900dcf720c4241762629831a050e42902ac2942980062b802a60cc136f065c42e5d0a010b9732805d2a0ca81c97e83b07fa0c8241005872e7a1ec1062c0af0062d0fd0ed367563669064b418770e018032e5c4133c2ba077062b83fb2d60113d01fc818a40a907b00fdca40548c1e4a0c1b81c42e98a43e4d8c753f064a599418730bcedca839041ccce00062b5485ff401d90c41063f818f843606493b7299241 0x42d86d14dd0c6a02c1128001900372a181a8dca7a041a7b0142019ea066e8d88032a10c1b97c84b042a4193a099f83e819a20fc0019e71bf2418f9c97ea4b04ce3fa90c2410b97528043e00065841afe06bf0f76b6b537f37d0feca98044c1be3b29d0e41064d4183f7a973513b1b9063ccb00cb985046f1cc0192c182a1ca819281a0dcfea8a04cdcccc28037258a0107c0747befea3109051fe58a8c6c11311381321330056a907f1ad325063bc586e7729e810fdb968076ffb22810018b90fecb9804cf9ba8006bc01a39068cc18b9062dc180a2dcb5bdc192916b6ff063f45d4c8cc941a71065b4900ba65004d90ca0da8ca81f1e0afeca943904182b77537d4e1529431a045e48650c281061dc19e3a9c832a072a78cac1dc8fe3b04183c0018e906ba018b1068c580dca86805c9019201626f6063d05b0372a5a016ed068cc3729da01138068a018ac062c81a2606b8d34ae4b208fb8fb1f98ea9ad9fe1d813804514b1e98c80c424187528012b4c841a81b211cea5ad7f720c24100dc83507b720c64141e894a0bf108080ba651805c860c2c15220019e706bed2c40261cc414ae4ac061c1f89cca042c1dc832090415084201062f46bc4e818234f9078276ffb2a810ba642807253a0ec10fdb6580699320ec1b6dc94a04197d00ba0193006ac44d03d0bb83fb29a016a31a73bb0f4)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x55f9f066b81b3b40032a1c0134800db985049b82a87a9bcb21fa8ec137f069c419fd068e7b210c241ec84319046a57a48986a08a0e9c18ff227129069d48f61f28ca81068dcafe3b0418ed001b60066f02a1cb01fc5a01bb8576068f819760a606f6e034eca4ec3b0425d4ca010c88c88419f66eeec875390419a70a40019b800ca8770428c1e87fc18ef069b4d066941fd1c87e32b04f063980068dd9b4029d0c0156e068d3f729ce4100ca74505abb29fb0ec10a9eca430907b290c641623621505825a9d4a811f51f71f6063981a6496a721a061d70cac1b87c32b0729f8cac10db8758049e418b966dca4fe3b048d36ff2a281071001981a2863e00edca7041c5bd41b790679cb07d00dca8405b68f83b2a1ce4100da845059fbb6a10e41271eda430907b690c641758431a057ca5a9d46810b961080400676eb06a8c19296c1b6f066f54d419f9067f468cce4e067ccd36333d0e51f93092c2dd482011c196e3802a1cd4112dea8431904182e1bf1e11e0068b87a87e32b0418a700fe835041ac7825f20ca81064a4000e8435054b41a370f60a31381390ee1ba4e31bc0b97218046e804419ef75b841a79063fc5e433390bbcb7e84b04cb819e81b2067c8324ea843c2804984d406c5dccb419e71b13c1b63067c6e5f292c10e66be069d818fc528067b04a45b073a8b7ca84a04c0b5 (cond (Nat.blt j 14) 0x192c851a0451eb23e068c2db2a1681875a41b06146902c16af001bbc069d07901c34070b01a7a0ee0dca62805ccc29d4ca010ba752805d4e106c14e00653108058a9cc681731840b0405a20097520041a69069adae419e30698d4fc5c9cc41d8785d4e102c1068888c0499b82a5710ec1139629530a054e98001c2c2e9269069d5d4a106c1521740b04bc511be2210ee1351e417d57f6e1527410a04483729042411b6229067ec32a0ca01873a41b060c6902c11e0001aa5069d4fc4032a104113900cb843050f50ed0c43e419a5dcae84b042ec2fc2b4006e8dbac1aa11ab2622341f862b2660962108047d95d01afe06688326000a8433042e10dc2f00069d076aab6c852a045940065b05ec2e96d0399da81af62385c91260bb28fc9c908067929b21d6816e523b00dc845056b08ec8b425d48601669528431a042e988201a6c852a04006ddc1965174403fb28e0100ca431042c41a7300feca4042c5d906f0bb803b10d410bb73f065e43d02e45ec1beb6f95819755a906bac8b43ecf9c3fb2a2010feca480432361eb188c0cbcbfc3fb6da0106990990d001a6d0c8fc88c19a1067846ca87539047fc1a2623101be41a252302c7f81a612fb01cf0196e5a2069a81bf823006483290c4241069f538c8b01d819bdb97dc4b047fb713f8ec14018f50019e40b07340a70a406ee01a26 0x4db8cd03d8006ef81a2b7351f100c8735041aba2b714aed6e14c16c87b09fbb21cc6411f923b20c4241072260b65c43b048f80068b063b417a16c7341a7001a2d37306bac1c7506b8ded72e1cc641b87c43b041b2f06aec01d4c4412e538acc1b0037291413b353d1750fdb868041a2672e1a1017d41b7b7eb06f845a1f8dcbc6c0d941a295f961dcc1ab700b875304006ff42801f57cc19eb1fa139225071d41c6d06aed8cc5181b317e15f11ae00ba860041a260689037e854597b2e1ce410019e81f7136630006521204299486017bc0ba621804af01ca327106bacd941e87067dd37677215e92c6f419fd067e57bd900dca85045a9df1c901f05f85dd8996804f0293b10c42416fd3a3066a4298ad02b6db61d6812b82b5066801b260699b61f8cac1bafed8a04006fc41a6b5bf06adc4b47e41c6962706d8dcadce5fa4900c9853041b7c067e81a8abbb7210641fdc8409041c3a06b881ae01c1cc19ee15be0acc9a0261486011b31fe0087527057f1c86102c10710f676b001bea1f2071881b3c72400cb87305f841b75067cc21019c07b433213173c6ea0b75328041a391f5001be66ec071b41c635fc7203202a072e06ab07b81c3e070d81aa406b9019e65684ec6f01ac56e601a7e4ded96e148848c7cc2e5886011260b6532805e99ae1ab9eabb29042410b92108043fb24a01)) (cond (Nat.blt j 16) 0x4d06b88e067d8196012d2f12f4629431a0582ef2ee5e9690e403710dc161600cf8bcc399486010fe0818c501f4234e900fec85041bec062e049f6eba1ec101c06988cc8506ae86165125068a90c8e001a6b52b069d41b3b742893c4032ea1c1069e01bee52806d901c6100a9433059f41b37652068fc3accbffb210e416c1ab607bdbaec8b0478c03fb6d010fedb98043f83fae5a013023312e60f242a13d181a2201fd41b6906ccc1c3a071bc02950cc1638c87521904692e5f612c10ff3cc00dc43504af01d0c42016eeedc31090425c842012b8872c31b06db61ca8100c06cfc1cb12403fb718106be06323c84310907fb10c641ed8431906e5fb12c1436230273063d89d003202b54353f9068ed84309043c8bf819e606db01a000689c8d85d41b3766f0bc06c8589c1a41a7f070b0500ca842041b2a4f000ba8440418803210cc106ec81a3c068e06a8ba9da9f883cc3d06dc1aee17c2f92fb2fa06da05843f43b419e20ee001c3506abc1be80688c8c82e01941a7b070a05c48f41cad06cc42d41b2965706ed41a35441a7f1df8403b261411f632417b1f3069983ee582012b61795bf7b3009860205890f80bc43d61a90c281068cc032a18810e2001aa9068bc1977072d9f069d40372614106bd05a81c7e06bb19901b3a06b98bc58a028847fe62037a16b0db9628045b9db402a1ccc1 (cond (Nat.blt j 17) 0x436ea1a0142a06088006e941cac06d6e93a206dd5add4072e8ca41d2d06dec4f41bb16b30a52c3ee9da0142206af0916d7e4edba84907b6e90241dbaec4b041aef06cae1ce902c16a806fa8df0d63ab97c43b0436e48601219730a040071c03a1ab01aa206df01ca30646e00c186e32e3792c1cb132007c0754c3851c8b943d877ee219901dc9285b0de01a66069801be63750e206c9838c06a906dec1ca20636bf0bc061dc9901abd06a8431948601061b01c6e0e632c3770ba241caf2fe07a07300cba7107b6e9d241ba7dc4b04ae018c58003b710c13b6061e0d0bb0ea2bf6a07e806ac2db72168163d070fec430907713f0ec116336f068f41a3706ef4db02e41afd0ba001b72071e5a6b607206df15881d01ab006ab02e582f6063b851023244c2dd413b6dc00306dc572f5115841c2506aa41c76141aab0730b8063b41aad06abc1c78641cf306d95ad41c41a773861d4063ac9b151fd13a4f70b606cfcb807d94a50c281068c1db8a2cc001b6f54bcc02e9d10153e070881aa6071cee729d28106aa41aab06f53b06ddc1c74541cef06d85ac41b41a7334abadc84a06ebb212813818e53b72663c7dc4d13c40372d80106ce13d0025d48811ee2b8068a5d4a042c1529310a07b7204241a93c81b040534069f81b640660ab2818e006a881b2c06db81c6b31aa01ca04d9a81901a6a33a 0x106efdbdc3a41aef06ee418cf91906dcc3d8500dcba10436e9da01062274627063fd33b04214bf0fed968040541b6f074073e8da41bb57cf81bdc1d6d06eec021d4d8106ba85f01bf006089ba9be81d761418ea6ee6383a423d139060e90f8c9421ad060901b43c1188006ba418b74b9b6da85a042b8eaea1710ec142101006da81bc1cf536406ec1a3bb6f2075a01bb617806fb01be00e006b981c7406be01a60075fc5b0536c082b06a52981c6e3a96a0001c7306bdc1c797ff15f06cb45bc2e8184dc890db9528049b9ca75a049001c7006bd01ba4301b6606b073c4d801bac58edc1d6406ec85d01be806ef02f031a57fcedba41905b06ca45ac2d9d365001c6e06bc81ba2071d01a45c81d3e282ea0ca0106d8c1cee33d06ea533b46eb075841baf06f941bb907380285bf41bb70b906afc036e5901071991f8e857daa1f10ec12bf0eca86807fb29d241feca40907fb290641b6ca75a0458c588c84c88006b841801ce633506e84b3ac074e41ba706ec41cb8079074cc1ba56f56b76e70758c2c41ab700cba8304182c068b81978366434075bc1d6523c071901b7806bb81aec06ba84f2ea3712c1fdba84904cba8ec4b043d0dd88ac5d97bc1c3b66d339337ed87319044c03c6e761d6812fa0b95328044dc4cbfb10424106ddea4f106c1062001ba7072b81bdbac39c1bf36b30c1ae5))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x16a70dca928046d24a9cc6811b5001b6000cba850418f706ec419f706ab5cd479dddc6d41bfd074ac192b07590ecc1db7070941c2f00ba841041d35075a83f5d901de073c0acdb8ec4b041b6b0670dba62805cd9a8018e01ab0a7521804029d48811b11ab0dba528046ac6b421e07e91ac12466900ed42d5b819b036e8860121a530a04073372b0b41bd75db46ac1bf30748419212ee06d9c1d3a3a9076b41bfb070c41c25074b01d610f473b076dc1c2312506cac196b72d063ccdac1c6f3e42200c753280435d4ca0100752120418fa062b00369d8010dc7328043fb5da0100cb737052d1118d8481c6b9072a24a06380500ba86204032d0c4106cf03dc2a418e47bc3a91b33a896b872a043c81b331e4062cc183b06da4049c802a46c9d886801be8073d818e83b9063c8d801b2006fe0d33d730076b01bfa074841d36edca549043294ca01074b4df01da006fbbb72906411a725c8c036a18010fed8680418b71f06fd070fc02a1d54107081b981b34062f01b7610ce214e906c1217530a05eb86a4df9b883a41b2a1bb062a8183206d8003330b85328041876061c82f00071841c3b7fd7ab1806fc1802a1d4c1062847333062f41f01d22371075d41be36f3723075fc1bed073d01d2942d2780b96f9edba549041ad2070f81c380ba5328045edfe5e9d4c6902c1001af9078073f8db41d71 (cond (Nat.blt j 20) 0x1ba8dc3b04cfda431907f690c24106ab85a0183c06291ca0197e1f02b596a821a065aa14a81218430a048e11d80076c05e16feca439041b7d4332900789c7d8192b27200a5430041cf00075437052d52bc1be316100fed94041bba0af630edba439041bb75714e70699c2b54af6d3b0ec106be85941832fec320907fb0c42417227e67fc061881a43a018642277e496dba2a04007698c1c1dfe26963c00a8437046fc1c3306dcdd8402e90c4100ba433041bad00ba835058997801bf406ee1098193a4aa001c2d0768401d50d41077e001d94c410d65328056986e003290cc100cb433056e9ce01ba60058c1b690718dda5de41df50f2075e07ecf9c1c6f077ac18a1070e41edeadf06fb41beb0639c1ae1068acfe470a85328041df74c4b44b81b6e00dcb900419630b5101821244f01afda4b961a04186c009621104e90976923a2c18fd01a06fa03b44f81d8f12906da82c889c1cec12a065801be6feca849041abb7631f57a51e3070ac1c3d075901d7912c773077bc6c5d9c1b772469018fb063fc8e07ec79031380ea3ea1323e9728431a044cc06fb6f71e33e70728c8654c281001df8077841c2f73f76f077adfe4183b1346f31b00c8d1fd418f7063c54c6102c12e43647627bc37d0619807652e473d1bd070946e29d710ec11b6676101bfe0eca968058a54c6811bc00193b 0x1070f41981869074b650ea06c1073f043622891fa0b8076a0198b8ffa90c641db9ea4b040843a81b0402a105c1073ec0290c541fedc849042c40fedca890529c2bdafd2b4ce8d919b5185180007498fecfc8fd52811e8fd0007294fe4183d060c4182f73d06cc41a365fa0ec1001ca300a981304187c742a81b0436d90a01b6ca74a040b94c83b04db45a8fb9ca32a041be0ecaf83b04006fd07901bea3d00626a206ff18d81cf063e071892e81d3e078c58e0c801b60066c13c81c2c66c393d01c320db950804498025d408117a875a30b061d6882c1008752506a1d4864138eb7b72882414ceaae5f28ac1dc8ea3b05ff52e01bbda87210906e720ca810097212044ec006f9c1ca106ef5567506fbd8a41ce3631070d52b419a34e506ffd8fd8d4cc06dc03b728c100feca5052070c45e3fa1d4e4152000dc960043b81e200fedb58049ec1d6062e341b6606ac1188e986875a32b0401d948410d97528049ed9743904637f328060d00073ac1d27dca320907fa8c8241974ca3b0765fa8ec1b5d974a040432439433434001bb6119901bbe072f1fd0bb4fd4be6a1d48241001dbc06ed1d078d07d8300cba43057e59941be5001dba6c1e3222127d064f9188193006067058193606580e7f0071a06885ec1ba843e32e2c19ba065c81d6a070b02f03f69da0106496ea3692c1067b002ea1141)) (cond (Nat.blt j 22) 0x10b4527066cc180189c072dd1d5aec18e7075d5b4cf26916b2620b500ed7450403f721412d3f51f918dcddcd41b4193500da96204ee4685584e9d3e003b61041d97e84b059d8cb76e7a12c1db7e84b041d64943a80b054f4365c86010db7218041863b7ca32a041c3807a001e75075cd641abc1d69072ac1ee5074cc18ab075bd1f41ce53a51052c1e81a0656d074b54e4c994e3f610c24166e4ee005352077941a6b077fc1c7d075c5439ab41d67075b41ac1801ce33a30ca821804b00a8715054d4021c8401009381de10699c1dfb071e41d6d40a6a90758c1ca56b5074d428819a907afc1d2d062941d69edca8290402a085c1072f4df41eec843a21b051ecc94283faa1ce41561563071edaace9828d4b93951f01de12fcfedca3905797ca32a07ea10c24137352c001ca107adc1d6518843b062b41db9068fc1df3071c4032e5d016a000a974504187d3e53e50aa06c12c026109812404e6fedca490439c0070e0298dbdb981c60001c79072e402a5cd410629818a407ab81cfc074e08d403260cc10728c0260c981076b826084201068cc02a08541077981c6400cb745043426070e5b95afc032e104173a382f80076a41a2f0778c1c61074c422453673fb001c6c061b13ec18be4f94aa073b8dc5bb12d01ca6b6ca82a0419e90679c1dab52dedcfa8b04b940071a41da5068ac1dbf (cond (Nat.blt j 23) 0x4ce93dcce54e41da12bfb50c241a93d41b05ee43535075e4cbc9940069981d7a26232b341d78074a2a5750ec10b7176072fd4d41869001ebf07b813a01f383a3076c87e81c2600854030418f55a40659d6885b14cc1d773be09751080401504001fed410906ea3506c1101cb95b7b6c872a07721d4e41009fedc439041cfd875c43b040063ad5e81f25075cc1db1076cc1ea807494032a11c136e074989f04e87a3fb21ce411370c1ae776b769078bc1cb9072d459c994b8899c998d909a09cc9ac1a3d3ee0097524049acda49bc9d89b09b4193a26e526270271004dc18e7576067f41da30fb06db41939574338525330075a4480187b072dc1cb326e1f72e013e362068ec9c00063981dac0788819ea067e0f3a93e210032a14c137a07484727713527013332956d334081da1560574064dccd948ccb83f8cc41cb5078947d4d800076a8de46067a0032a1cc1073fc7ca8210904032a08c17ff07cb80320c901071810880077ec1fc03fb70c1322001ea707ccc1cf90768cdc81aab1c03b720c1077e018bc4ae26e12c2671ba12a33c320064b803210dc156332aec8fe3b041d76563070c019744f95680e60f4076d8ac821ea238335069b8ac4e9418b40f232a138068a80072a46957bc19ff062cc5840072f01df4069e81e2e072b003b72141069cc1e29075fdd062dc1d77075ec1ef1 0x47c01dee06b981da0301d2c270641d2806c881f7607ea01df4071f01fbd06ce01ee6069e81da40600eda768041b6907db81be507ec81b230eda92805106120dc002e58901560067f419bb3720689c1bef06a078061bc03710cc1081aae060e8de47a8decdf8df000ba732804de29cf506c1a75d43b041a24066c86fc007cb01d2506cbc1ebd549985ddd94ea1e941bb7581fa7069e46d002ea10c11e6077901abc075dbfb6e124107484994e073f41af7201afb341b3f079a41f6407de45ea5aa0ca81063f2ea3b4ec1dca4319077290c2417ceb819f7ba8d32b041d484201426175173001e700eba768043ae58a01069f8fc40073e48eaebb7228132b074903b72a60106bbc0076d8c0f60f434e0680dc7528041d63060ac18a300c87570419c1e2e853c41b0614f102c13bd1f1065f81aa037946e063b00073c41ef806e8c1f3907dac1db70085423041f7206cb0192a078d81f3107d981ba807dd5dc01c3e068f01d66feda84905cbcdc88c01927663079cc1da7073f41cfb0eda968041cf6230feba84906ea3b52c12a923fb71d2410eb0e9fedc40907fb7106416d1941d37873c40b061cf106c106285fe41873a9dc75a041dfe076908e95a56cc0073ad7a47c87d43b0403b50d4123fb50c641fed3209056b321f4cac15ad077e96b0007dbae721d6814f7225061f13f55814e40260c801))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1060ec1da7078cc1eff079d41fb8282b9ce5de41bfd7c1897ec03b711410778b61cc4241075fc2841b2906ddc1b2febafd8b041f2a07790cd6e5fb52c1079f41cf75f40d4e17c419b9b97ed3b05e001e2f1b61bf5f17efb6c752a04cb5bc83fb1da01001d72078b01f7a077e018818305c1ff443d2fa078c0183207bd06cd8d001d509c107fad2d01e3107bd41d7ffedba89043b6e5a0123106dbc1f230edb768041e26079a01fab06ae81de42affeda80907fb6a0e4100eda8507b6bf22c1564062b11fc87539041e775e976932a076dc02dd4881079b8037210c10edb52805ef13885981d6c7e01831b0073894dc8b5da74a04053c5beed8310906e5f60ec103e1cc4241534edaf87b04369cca01001f6535fec01d5094107ef909cb901dfa0b33ea077f1ff01d6a077d01e366fa73a06ef9d9003610cc1fed8439056e81e01fc1da2fed3109056daea34c6c1875d31b04bf18a5d4681872d31b056c440a70a60bd00c843105d3720e81001d38682841ae8001d3107ce01a7d0769c1aa51f327206fa41be37711a33b406db4e063071fdec418802150cc107dc41fb21bf060077c01ae807688e074b89c9b074a81b240c1de8074f018c1901941abc2ed3fb3be0a73a7081d41bd6b4bd41e4006aecadc1ded1818a30770760799c798007cd41d2e26f1a076e3b17ae06f81f07ec01aa21bd78b (cond (Nat.blt j 26) 0x1060e9d0f202c1731c80b041ea06656af538069e01efaa9dc32a054e3b73e0ec1076a800af061fc1eb9643c96072ac1ca5078b5be58181875060e500779419f3fedc81907b73e1ec10ed652805d0f206c17f700187a0ed07ad01ca407888285ee01e7807281bb01ca6078a001d0c4c1071e41d6906ffc1ca907c8c2866072d41f3d077841ff6101aa753f067ad7e00150808133906aa090097422041e79001e6607583fb604241068cc037204c107af8032d9141b43c81b041e7c1690f606c107a841fa8da94319042822067901e745efa93d81b04ce40b6eda4a07aff692810feb65804007a061a840bd301db607cb81ea40a0881eb0067a1e91d881c0fd843109043a1240d981daf0b14f7210c6415a4060881c685e75e80090770619c1f2b076bc1ea106bcc1dfd6ca7bf210c64107e841df4101ffe07ab019e40ff4e5076b16881820067d179579be10c42414beedaf84b041e70001da3078a41aef077e461a8068841ead26506e8c1f370730618c1db1516575071a4194036e9c41b6da74a04183b0edb658040075fc1bc183f07c8c1dad41126106dfc1f3348183d06bac1df54e2327078f45071bc1ead0ddfddf4d8180b207a95afeda819055c01c646818000c1b4183b4e0060f41da907c841e77063369fd84319042ec1de4141c6633907a886001ac1839323078e52f90a41e3b 0x41e8c241f3f00b6522041eec07ec9bc81ee807ca84079e03dc182e0ea07bb818ac143b729a01b5ca94a05d980076b41a6f2775ee0065a1645a94d83b041a6d06bdc1e73fed8309040065c41cab075f418f107b9c1af30f1581cc1af507bad4a504281a94d31b0406a6666065c01ce6001a636f06a7001e6600da973041942943cc18e3078bc1fa707bf4807dac1f2906985bb9ff5eedbc003610d410e9077c05070806a81e28061f17dc8430904fd1bb41f3b162076e41db75c48403f60d415ea067d02a7b13f4ec15323bc3ec003b818be078a81ef812797dc84a045bcfc00062c9e0ec062f01e2807bd8283907188d079a8494fec1934075f85b9ee81eba1418f4a94dc3b041e63068bd5c1ba15c41deb07ccea760ca816bb63f0ec1076cc07b607ad81cfcfedc30907fb70c641065f01aae068f81a240974218054a5d06816e1219740a050870c2c107caaa7710a810018a6071884081df6071e0507ce80077bc2fc18af3301ef2d5aea5320ec1001ded070fc1c333c2f41ee70a0a818ad32e07cc41a211c6081df31ed6b3245569062c41d690ae0618c1eab6706ba563076dc1f25564001e3806e0bc07b9818666250a6c84ed3b042c84ac1e33875d32b040077a419fd72338283b07ab41c2f009743604a0943108042dc18a707b84ca079dab7fb720241fedc83904956106086a771ce81)) (cond (Nat.blt j 28) 0x1071b028200edc768041ef706a841ac192d07fc41e75079e41fef07d9c28aa5f2066dc1a7f069f428ed0a3ac1fb707dec1e61076d41db106bdd7cc1dab5f44b26e65f507ad7b67e1ec1fed8319041df50b7065dc1aeb0610edc968057d01f2c77727e1ec1942d81b05e81aebfdcaa057d02f41f71b6ed94a040079941ee70e70a7062061072acb069cc4d41925079cc3d83981f3f0a288e98995784a07acc2802a0287fb720a4100c9813048bc196900c98230419aa069d01a6607eb01e3607699ccb202c15e977b0a500c7435041ae00ed6428059371ce81b6dc74a041f67001da6067881a6e075801930002f41f585c1ca112b063ec1fbf0798c1e6707bcc28a7299e9af4b0a4593081ea9164065cc1dbd077846b4a94294190fa41efd061001e3a12a063e81fbe079882f01f17581ca06796bc24a0a29828d5481f68079a03acb0f507cd0dec423a06ce9c801d56dad7725281942c80b0418ae07be81ef606a5ad002e41e544c1ca907a8c49c18f707eec1e3f071f59d9ae461c28a30a048f0054212041fb86f807bb81f300a1cc40fe06c062c88081e7e074b01db60be6312a00e16b00049418f507ee41e3d0b7077491071ed9d1adc41428a107e40d07d8c607bc41f2f06dcc3f003b60d4176c060c8707bc8a5a90048c18f307edc1e3b0b507540f071e59c9ad43ad94a0100eb96404287d (cond (Nat.blt j 29) 0x107890bc8193e0bd07ab8aa02e8391892a5720ec107d957f1dd01e715fd5fe07efc0125162065805841dc007a941f2b06fc41efb17506594c1b813c0a0a41eb313613707dfc4ec5b036a146607eac1cf307bcc1f3d0a3884e439c4e99fc19ed7251656ff101fef072bc283d3e66762ef0ba07aaca9438588a9d320ec100206fbc1ef91730658ca1b612607df428e00a3ec1de706bd4595ef59cc18e10e8001ea207ca01bee07be05c81962246d7fb6a0a4100a9823041aa41232a536207280283407ab84c44cc1f7a0a2f41abe0c1ab2079d01de406bc98a0589ee99c01b200ff062064e99369ce8112007ea43fc0079f81f2416e064f81f3006fa81ef4146c4484a8c1b200065326044d04c99dc19e507f9c1aadfc832090419a4132076c01aba066e81faa3bd066897e09f01f264dbd725f60ec1002f03f05a8193a077076073801801aa8581f241a2073b01ee6341dbc065d8196e077c01ab600743030436210b5421804292c0c906b072b00075b41aff07afcd001eb81660730f80b8072072f1c485f89065c89841aa406a80193607cb80259484107fe41e7d07a841e6306a9402a60c41077a05d01b3e5f7075c819e4a95d32b06a534cac106bd81fa4519420a05af80076c81aac069e81ff4079e01f2807fc81885e8197647166606be01de45f8078b97ce9970cac1067bc1af35f1001eb0 0x41fc1efe062f0906bd0634e0b9751804e3c1df1842a30b0610a8c6c106acd45d0828106dd9cc40078941aff06bc41e6b06ac42d508201077b1cef25f68ec1001f22341f3a079901e2206bf150a2a01f6c6ff76273b129079a036bbb97da3b0461c1b7f06cd5a80ca5cec1d6553b07dfc02c1f3806893fb690e41074d5ec41ef3062c428fe073f428becb97439065d368ec15fefeda30907fb68c64100a7303041b2e521730b054d1cce1068c2c1629841a04007ad01f3a07bd8dd81c20072d01f2a0a1a069019740a0e01f6c07b881ebc1651671360f66c79c5a05a5413716b6ae5419fc06ae01fe27344cd241b7028f0c2c1bcc19f207489c0fd07c88bf9aa9d0aa02c12b4001eb22d11a207eb01bfe07ca01972647945a05e45a44d459c3d04d0283607b8058c590fcc18b400edb64043d8507edddf11c9df832b122a62d063ac19b7fc84309041de677c06a9178c007ad76bb72281064a05a0007ccc1ead07bbc5f4196d07aec4f8dbc1cad0a1845801bf907c8d41e01626a7067d41fbb30600a973307fb69ce411802a5d1c107fd05841cf80097431041ef70bb0be07abc007aa01f2e17807e8828e506fd01efe065a0f1bb13c0ea13d6a2067c1ca061681c282c07ad84e44e84f85bc18a40a4a0fbc1fb607fc84fcda81ca80a0f04ec1f603e96a472246907eb81cf607bd840c5a8196c))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x55bc1da6073a018fc069d81a6e06ee81feada8731907690c42417680028ef07ecc28ed07407e842928239662181dbd0a6a55b01a6b06b063fdc065a428230d5ac3b658a017fa075f8d06ed800a38828ed07ec41c81f7f0a4988dd9804076ec29a756a069a41a5a0659c2821065cc1a71079c495670a1f428eb0c2075f5e2fa7f91b707ebc2f01f3b06606bb418c1e2f06b001c41f7e0a4941b6261d8c1fe412073e28b31d91fe0d07ce8e0056ff0a0a4bb000a2fc1bc1f7c0a48c8d18f428e8181fba14293a069b029a2564567069b81e6e06cd1bf877617a477d43b102828b97da4b042541fe10028e807eb03f0e2c0069a4297f564069ac1ea3077b5b8c00a2ec1f6007ed81ac1f780a3fc8c18e428e607ea828e400b7651042937072078fc1b390a5fd4fd506cec36d94a0173b77e777435401fbc0f87362c19f6287063b01ff8a84310907ea10c641843a10b05ce5fb7fb68424107cba5cf686c10018c1f70622feda40907fb6906415755747340056eb07fbddbc1e6356f0a68800ee7c1f6c5fe65a6e1ce8c6c100a8313046008431304037211c107f880681f670729dc8df85107c8c037290c106380cdc006ca5d99db5ca828b307ddc39d572b767dc4310905b8819f801607d8c28ea1fb6247f773f07e8428610a2c41f750a2bc292a068bc1d61074a4dedbfa8b04af5ef05e81f72 (cond (Nat.blt j 32) 0x1fedca1907fb7282410a5c028750a1c58b9ac83060e81da10f286c13631c006eac286f071b41fa50ba07f9c296e060e87081f2f32d6a0060e4cb82f8d886002e41fe60a5b402a10d4100fa83507213e8ec133eb7dc84a04006e94183406fec3d94860107ec018e0060e210f282c107dec18310a1fd9e18b25f70ca8107c9bb73e8ec100297f0af07ef018fe0a58c1d6a077801d22a87c83b06a1f28ec1232a10c2410eda86804286406df01ffe0609d7f41829060ac182a07c981ef867100fc83507b6bf0ec1060ba5f68ca8107dc400a3dc29620a707ed0293b782920201fa80a4d440a6c9da8286006de029ba7c4a55f11cc4a8183e0c283652d2ac063d97e418627365c186a073eb2a10c64107fe44d401828fe081b76127128060f1d4710a6c01ffe0a4801fe40a507ec8197a063b8bfcaa818684720028f1141fa5181fe50a3f42901fb1069f41dad076bc1db5068e41fa907e9c1c07a418672f6060ec3b721a014f30669baff72281fdca4390400a3b41fb900b8651041fe00a3e01fc1fac0a2a8036ea1012c03b6e9411e21c3076981dac481fa07b8060e098c1f6c4ed120072ebfda8a043f81e3706bdc007f8850a3d0292f0a699cdc1b6c07fd028380fd76d63a1a20fe00da841041835060073ac5da87309041fec76c062da831090400a3c0296d07f881b3256e2317690a6b01832 0x107a8018a7062a41f7c062a028f64c60edba8807fb6d0e414a1f6d0a8107dcf2d08424106cf0180007edd006fd4197b0a1dc49028310a6e18fc19429f4fed87390451c1fe6069981e7a0628418a3065d81f307f00985208041ff30a2ecdf96f55b1cc01fb7065fc3b6186010610a6dd4bae9370ec107adc6f546000a090192400edb850498c007ec01db0065d028700a1e1e07fb890a2d8de4032e91c100cb437041bec0a6b41968cb84309072e10c6410edb868041876061e01f6b061dc28e56a587db32a041f64edbfc3b0405828fa0f50a08829a9630078814081ff0065b06301faa077f800f40a0841dff0a6a18bc9b83077f41ff90e000db843048e01a3a001fb5edfcb8a041a34076f000a4f83c01ffd07884d89bf8d06db41e71078cc1823065ac1dfb061dc3b65860100986120429a40778c1961069e4196507a946ac286100ca303068c70c2c10c1df507ebc18ef752a31b056e8186b0c007fbc18ef0b622f00282a07eb216e9ca81068adc868c2c106bf828b486a421a061f710a811a7003901ff1077d41ea306f8fb7f2a2811a107ef81a6e003881fef077b403290d41069d819e207f884acda40683801fed4818a357b066fc1f79332081deb069d4da01fe10194418a257a066f81f78071c81faa0bf07fb029af07af81bae0a7d01d640a3f81c74225064d16d0cc65d728ec1)) (cond (Nat.blt j 34) 0x10a3881a2806d070d0c096c4282a07677506aa81bbc0a1881f7407af818419be0a2e818e50639c1fba06398293407106207206307ed02881b7e00e0a8e82a710a2fc28f50669460a3fc19af0a0dcf891ccb60286b070cc19e10749403b6590123d0a3801a2606b0a3b01db00a2e04068b01f7207af018e3063941fb80639029326f207ec81c003f10d4106eed8fc4b04283e00a0a8d82a6d0a2ec28f10668403fb71410a3e819aa0a0c8ef51b864c28660a2f07070bbfb6e8e4153f290c641fca4309041efd062f21ee8ca81062f4292a062f000a6a828b7102a300a3d428eb06694282d3b800ca4370419b6073e81b41b8197a070a04ec2868066a819ae0a7c41fec2a0568069f01eb21dc13207bc87e003b6a1010b006e0a0d419b10a2b5c062e019a7629062e818c1c81ded004e42866066a029ed67407a0a0a819428f23b55f40797274028342b3edfba8a07b7f722810660be00fedc70518c307f9c9ec036e90c1069d80070942a241828390a7981d7f0a29c27018b2062d000a7b829e5681c247f61330a18029e766e241fa00618c03f28d41ba4fc3b04359486011019f7004bc283c0b2dbeca8a07b6ff2ac1fca87390400a6f5ae120a3e018aa001fbd0a2941ac1ffb5828e33a63d05e506fec4a828370a6f999429fa0669c806684a0a1f4c0a6f0e00b8433055cc1fec737069b01f36 (cond (Nat.blt j 35) 0x429bc078e81e38070b81c2c0a5d0296e12d2c1c340a3c81868074981cbe18282c0edca88041da907bac1db30618d4e1042810fca768054b7f2904241002a35070a4296917a0a29c2a30062842aa50a3cd8a81e330a6dc1c270a8b9ad42929074e44a06070bc28ed0618c1cb90a5bcc5ec0aab428fb0f40a8f520a7fc032d50413ac363364fedc5490428793650dc5328041d28531c40b04034196e17e064c0cbc1dfc065d8282206ce0de801740a2842a2a061ec2a7f0a3b43b83aea1a0128282c0a0801dfa075f8ae06075c15857fd9c03c41c260720c40a398183f070a0186036356536bca7ed4b0400a8b0807ff81d7c070919805c4287e0a895ab0292007dd02ab30a89c35e30aa90183606ff0293e0a3c1a8028e407788183a0e7523130060e000a8ac5c0287d0a898029d50415e10aa88607ff01d7a060d0282806fe828ee076e01de0060e0dc4394187e12f072b9480016e0a1ec2a24061d42a790a39c2a226a90a3f41bf90a4ec1c3f181931077854ec28e12f80c18ed063b818ecfdc431904cfc6e8197c5bd0042f6fdc430904d8c6e0197a5bb005a828770a88018710a9d428e30a3ac236f3e55377780029b71690679110a3e01d28066c83dc18b10c28ec06fe01bf65670a683fb6e92412ad0029b507fe8f0a8ec29200a3d819b00a0e0f8d88819e2074981e41e83d418af 0x10a298287e074079e05c59841893f803b2a1010a3bc2065c0196e0a58c1e3916f078ec28f300196e0a6f1df028f2eb8fd4b045b403f50d413e10a0d800a1fc03b2e84100287d5be00292000eb9850400a480032a61410028ba00ca9750400a2e0032a5cc100287400cba670400a1c8032e99410028f400b98430400a2c10c800a1b4032e8cc10028ed4370028f00619000a9c418790028ee1e90028ed46c0028ec00a98030404029b4441a44ac6c428be5387c29f82f734286a0a0f81ab0078e084f01a862612707b801ca21c29600c19e062100fecb4052f55f81dad0651fd06407d94192c006bc28bc3c19c4a54d829f638bd4b0a1a01aae186984941e200a4881ebe072813b989003690cc10a0ec1db93a63a037f061ec1f3f0ad00dc32306a174cac1064a1aa401ab0a2e0b0631255320a7c8a2f11c286406aa8037290411a1120077ec28fd07ae41c7b4e95ff0a8fb6a10c241da84319041926064a0192707fe4297506492a1f4cac157507fcb293b4ec10057469428b20a8e41d383aa36f0a1c1381391bb01b6e00ca406065d710ec10e206b90293c0a4e0283e3ff069e1de429326290ea0ef064850ac4f4009a0a68c1d37074d4e9c28734e16e93fe0e10a4ec01a10a490257f39a002a3b0a7b468028ad0a8d818a70aaac28f96300a8d1aec292f074fd25f20aacc1c310a48402a19541)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x100eca35040309282afe07d941ea306cdc1b290a89d9d94dc292907cac1fa90a0fc193d142a6107abc1b7106dac1eb306dfd9e7b6e10e4100ba435054e4196b07bf4292d0a1a57941f31074d419e15e606acc19ffda4ec3b054ed4e81c3c074d81937075f9d841d2453c0080abe82a616760a3a59d003fb6d8107cb8292a0f807cd8293207bd36ebf22c106ddc28e5003159fc01158c00da9000828a9002dc1fc3081db242413e7660020abc8306e07ae41f42a2107e1780a2dc28b30a2ac2841b2b06bf41f2707a945f8292166e17d06f07c8d9a828fd0020a3b01b41eb807d0b50a6d91e54f1088280ec8ec441c006c07ac419a30a3941eb507adc1f05d8b066dc036e5dc1066f87c81dc78c28b406be800c29a9073ac29b306a07acc1eb50790a7f41e82c87e829270aab828e94760717305393ff0a29c1f41ea117a3ae66a281ac2aac6660a3f428f917f179da4fd3b041e620a5b01977065e419780a18829e63ed0029b106807acc1e02c1c1828e74745373fd07b3ac3ad0880029b00a3991cc1ce806707ce829f407ac81dc2bc2afa0abe003710941fedc429059a80370c8410a2a428a107ea428653e7079ec197406f664065c850a59c28f3078fc1e3d0a3dc5cc006307aa0197a07ab01cc03b6e401066b41a751e9001ce20a6a81841eac0700a7d01c42a428e046d0685300643f6 (cond (Nat.blt j 38) 0x133667b001cc1d41d81d120a6dc1bbda942109043ae50a010a4b41e7d215fc1b6928026148816e10a6feba43904293f2680aa85ef003b6e4c10ad8c19e87c1dea521830b04913f6b22c1b356b367406eec187732fb94ca3b047feca309056076fc2979001b41b1aec2aa60a4b81f740a5b803fae14107d9c296f0a4e42925262202a7b7b60a6b42b3e53806513d07dac1f7b0a5ac29770678c183707ce41b7106ef43ae54a010a4a9ac1306ed82cc9e4187d642834529831a05d2a0c281074a818f70679cc98ca10860c2c10eb921806e7210a810019419029320a9b02b350acdda0aaf82abc0feb9580403ae55013fb2e46af00edb530403b6d8c12e10eb651804036d940100db950041d230fed658043fb656013c293b0a4dc19b3214a373b2a28107da8182a0a5981bac0a3e81868edba82907b6ea0e41edba8190428828028c1ced070c41cf90a8cc9b8bf01befd6ea94a041cfa0a7c028bcb64c83b04186f4ee0759c0502aae0a5c88ac1cf4073c0507192e5f0cac1073a41d690c18ba0619bb720c241075b01867061b00401942b221e5073d4293d0a2dc28270c186b1139c040f0640aaa8296e227073c02b2107f981fe2061881bac062dc1c2a1e4073d02b600a4f028b60a09bfaea0641061a7b2be1ec14e400c0a3ec2aa70a5ac8902aa52af2ae073b41be107cb41c651c1fbf 0x4b141d733af068c8184dc820a6fc2833076ec18ba2419800b30af0ab89ff429f40ae941fa0ebafc8b0428d40708c1fb10fa0a5c429b10696f7fdc8319041bfc56c064d018b7002b838c2abd082bad3c18e90a0cc283b0a20a6ec1be90a15670038829f006fd81d740c3d018418fd071e836e50a01075c42bbd0a2ac18e70a6e54901fc00ad0ab0aaf1fdc29ee0ed14286cfeca319041d2d0749418e50a5add0a8c6c16f006fd800aa782f429770a58ca81be01982ab97f40a7ac3a802e994810ade4292e141d68075b1969cca81063d8192efeba7390428660a4a01d260749196a0ca810a6c59841b800a30a20a40add4292a075c995b00a5c8293e27b20d88c845d01b680c29a4070e01cbc00dca350428390028c2842801fc289f0aac037194a016f00aaec296307ea429a35c1f7d596b42b720a49c1d6f14bf85c41b65063f81bbb0aac5fb1206dac296f0a4ec9e0cfd5bc03f720c10829ac0a2d81c720748029240a18828384d5a018a856a6c007e0af8c2cc4feba839041dee06484192d5392b5001ec1f41f81f02be30a2fc2937496a41b7351bb02c4d0a5ac9d1a0aab5fa0e0a6fc1be50adc0a2c50a5f419f5254e418a416d6e006d8db841be90c29a9feba809041dec063fd4dc00acb828b1a8421090418a2595001dc1e16942b28070b40329d1c131fb10868c2c1077a6e7290a81)) (cond (Nat.blt j 40) 0x1063003b43ac3101a6b076c9607db82afe0a8b81941c340abf018375429a60b40b50b6738075901ce00683c19260aba0c8d58d6a196e50a81003ac2afa060d42a2c4c286a0a19029f67300b4070d8196e003a839c3a130abe41834402a2b481f6b0a68c2bba242c2413b6e88641072d01d36067e819220829f407fd01ff8064fc1a7a06a9029b85f4781bbe064ddab419fd003a039870a8a42af7060c90edba319041cb2067e0028c4141070b4f07d9c297f0aee3b6ea02410ad0ae73000a8300041cb353a72e728fec8309041c3006fa01fbe1966a757e063a400e20e02c1f630abcc2a23681c290abc4182c28297b0aed01deb00542100650a8c6c11429eb0a872b128072bc1cb300fec8305ca5c8c1c2c067c01be407eeb6e7a1ec145a8818e4075579fc831090400b90ba1403b6e5c107cf0297407f981fea077881a6c069d829aa5e6eb97439041baf37867e0020ef07ef829bc0aeac297823a070a81fa6002e02d42d82dc2baa0740f60ab9c2ae500dca600418210feda680430abac1ff306fec1bf5070a42b02b428e10a0ac1fa15e507ea429b90679d9c41fbd0a3d41a6d077859c81b3f06cbc1aab0ae0a19d7a01ce9076b41de3078a419e4edc410905fb41e2a076a97a000b40b10b20700ab8dff819029a10ae902aed0a5b5c8829752aa07eec29b506907ebc1a039d6fc1ba906a (cond (Nat.blt j 41) 0x112a12e0b08028ab4640a29c78290f206c10a8b01be206bf0186b76907d0785fd070d01eac06bc8c0a9f1cfcfc4012b07507eb429e50a1e41caf0798de841a3d004ac4a42866074981d240a181b9c287e072982a7a63d764067f0012912a0b09c19fa4242e05f600ca64504032a514106da43b290a0106da81b66a6dca4a0418aa343f994a0107000a7422057d003fa590106ba01e7eb5da94a0429250ab841cfb003f84804f403298d4100ca93504032a4dc123c87eca3a041cea00a94300403250d4106fe01a6d0aae8ac4df4dd36fb29a81466003d83dc3e02bf60b0b01881f7a0aca81a6c0afac80a8901fe6071a82a620a888c0a6c81eaeecafe8b0588ffb2a0e41feca80907fb2a064106a064881ff006fc81ce800ca83704197006b85fa819e4068801ccfb81a21070b59729ce812f25a5003c43bc3c056c1f730a6ac2be407f842be20ae901ffd0a08428ef06a841aaf076fc29bb5fd064ac1bf106fbc287d063b0a9440678819fe067fcbbc2065f81964065801df9067003b83c03c43bc1ffc06a81a0a0801aae5fc06fc0037258816ac0a6e41be90ae897917a178c28c194bb01df77fe003b42be1601fbe076b01dae2bc5e7064003b83b1707dbc29a70af801fbd0aef82afd0a8bc1838504141a6c076ac20a7e41c3707fe41ffd0a3ac1a7f06aa41dbb076c429bd0649c193c2bb 0x4c1430b0f8197a0b1d02c330700a9b0282e072c82aaa0a9a81d02a81fe20a7e81a7211ab8196e06a66c06becafc8b041ac1b0283b070f46a01b2d066f01836069b02fc1a6d071e41b819e95f70a45f2004fc4f41b82a6a0720a70b0c418a92f57aa071a9ea4013a13b13d13e13c0b0b81c429c1fbf0adbc1ab10b0e42c6b2c1ef37818a307bd4900a4313041a6e0abf02c3a065d81b02a680b0bc282a072b829f806094283a0aa99c9c5068b41a69069a819af77c102a3c0a8e81ab47a1071a81c640a0e0037298810630aaac29d8b01b216d080d07a66e07ae6a530c6c13e5004e82c2c0a09c1cab0aa8c19ac0a7d418220b0a828e3301e33067992a0f004dc4e01ca0071901bb0ca9421905e89eac025d09810a8d1eb1eb41e307ae066a5ebc1a64004cc4d04d84d41fc1fb70ad9c2c310b18c306aa42c280650a98428230729c1a41f82c2679a8d6061ec408286f07185e802a337a10a2cc18a00699c1bad7ab7a9004c84cc4d04d42c2506807e07ed82b6606aa02c300b1882e98ca01702c260630a8fc282107295a85400ca3130418780ade83b29da01065b42c2f0b19429ed7fa0a0bc2a290a9ec1ca1060a0ba01a22068f9bf01a3f2480abc47066ec50698ddc5991e9c1cb1072e699770ec10a8981b206ed07c065e18841af6418acfd579403b20d41068ec2a2dc87310904012b12d))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x42c670be0a19026108601241ff50a8b41d250a0cc1cf10a8f430a6e4243107adcda920a98c2a3f0b098287f0a28c1b2506cd41afb062f97b019e4141c27071b4d801a7233f362005c45c85cc80bc073c003fb0d410a6dc29230a0c42a3b073a429bb07fcc2a2b0748c29eb0b1a42977066981ee91ba0ba0b1925d30cac1077c01eec075d01da80a9f02a7a0a9a82a700a0f84e41a29d84e32b041ae7dc8e32b041ce0062e4197c071d81d78070882b3207a901a6d56c3b007bb2a5320ac10097412042b34002d41fed0a8941eca2c1e2b0829390a2e41e3307a9419a5005a45a85ac71a51a707a24a078a81e300b30b407fb02a240b0ec2c3d075901e2c0b1e82b660aca819a40a3c028ee0a3d01abdec9f87b042a6906b842933071e41d2142e078b42abd06684293b0a695e981e7b942c81b041c303e212d639d6ec94a076fb25a817ac0ac817fd92e9ce810058c5905941d03101e240b0dc2a700a0c81cb60a9b81e1ac8197206e06f071feca82904283f1ac1ae067801d3d077e42b23065f57ed7e419e406ccc2bb5634005842c350a9b82830072d02a6c074c8283c06d6b0005842c3f065ec2ac1fe30adcc1ab50b0d01c42a6d0a0bc1cb30aaac1cb10a9ac1d429fb081d3b0a1ec1d350a59c28af068c81a6e067e81e7b069bc196f43d066d02877602ab507afc2ab120fb0013e13f160 (cond (Nat.blt j 44) 0x41fad06e079bd0c82afd06b8d2ac2b230b288287d074847942cf50a7c403210d41b54c83b04306af1bec29bb0b91a0068c0329d0a01001cb34700abec19b2006ac2c7b0600a8c01e780b1f43d0287a3e56109d75900aad82878073f02a66061cc7199eda9420a7c1c071881c3e76706af81e6e079b18fc2a28006a95467102a7f159e863c2ab50b1f02877073ec2a65061c828a70aa842c7a7c2a2f079dd098f92ea3f8ec1d84fe3b041c3f070edd901abb63b00695c074981da65829ec0069022c2ab10ee7f106dd5fa828a10069468c2c77282ab00a1c81cf60abb910b1d5a0a8a83b418ef0e11f107bd1886602c10db62180430ab90ce6db28ca81079941e630a88c29fd074e58fdbbc017e17f1a00e9182aac7ec7e50a1f1f9960bd07bc1ac02e9086011680af9cb43d0e90a0842a390739c1ced073ac02a509c10e2068b6486a02c10a7fc29fb7a23ac63a066b372ba0ec1005e85e45e05ec5f07439202c6e0e50a1ac90b1cc2c6c442a21079a4fe01ffd0a8d428a7075b428ab664077ec29ff06ce42cb40a7d429f30a7bc1e3d669fea2109041d2e00da435041aad0a9e41ce707087723e8ec1dc8ea2b06e5f20ac1063859819841b2877b005d85d420b198b0a7ec1e633f20bf07fdc2a2f36c0759540a99429f90a28428a506c9c1b37078dc18e05ee06aa42ba5071cc0173175174 0x40142b7d0040adf800c8bc0082cee0079078878c2cb612d0a1942a7d12c079682a2720192e18287f07f84480182f0b0b4289086a02c107ed0182d0609c1a6f0ab8828be060a0498309f9c5b45f98ec5f019f11b13f1007807887844a86064b040fe077602a25060b418260a2f418270ba7428041a63101d2816d07ef81fc1a6d12413407ec82ae01a922912a0a1882a7a067a08660c28167b1ae006fc6f86f41d15081d2616b0c19291280a1802a780b2c42aea074a029f40a3a828ee16506dc01b7c0aab84c84985982abe06cd85e9f8d1f819e607cc05c45c800940730b2c049c28ad374181e7b0aba45902c70006f06e86ed30720b2bc49828ac0b2b42bec102ae80b1bc29f20a3a028ec16306db01b7a079e9ba01cbc072e80372590106bbc4ec1aea075c428f316f0acb61ce8c2c13b6006e82be906f1220b2b028a7074ac1d290a9d418a20a19428b70afedcf420a3cc1ce5062801c75060f818200c18f906ba001b90b2ac28a6074a82a740628428640afe9cf01b8f0a7f01fb6077079e01aec0c47750a3d01c7606b9fb5d0c241007f88076c02b76006d41acc0a7e41fb3074079d41ae90d97428042ca70a2881d24074987a82cfa10206b8c29e807cb82ab41a3001daf0a3a7b65cc2410ac88eb9fb001b01af0bf0abedbfc19bf0bc165061d87e80290c0c1068e001ae0651829f3)) (cond (Nat.blt j 46) 0x1075942ae50b5a4193772f065cc1b7b06efc337706e801d736f7008807fc88488c2a2e075882abc073d9d80adc1831071f01c347bf0171ff607f88808881b350a8b4bc41ce736e070ac2b21629101d6b073b418a63752b6060c0e071f41c3d00d8612043fb58601007f07fc2a2a061a802ea11c10639819680ae9c187e072c40607ed21fc1fd1f94da07e981b2b06de82bfa06cc02be83c2afc062b41e3c624244a82a76101baa0659c1c74061c029b206de02b280828ea075b81d6c0aae0193c0639419a7061f001f8447e87ed25d91fc06de42be706ca81fa50afe41b2f3880abec1e3b623062b04a42a750c1ba9065981c73061bc29b106ddc2b27065b42a61dc4e32b041e260a1f819b5062fdc91c882ab6068a018e30a0e818e2064e818e107b9001fa0a2cc2c630619c20ac9418650aae58c41d6b0a39c01f81f71f94c18660aba028b20af901ff606dd1fd429ae0a6a8186cdbaec3b04193f071c65ee8ca817b3639d97ec4b0402ca1f41f51f31f20abd17f01b2800dca800403b2a00106ccc466b6fe067fc1bb406eba1a948681060fdeb81c7b00db962047a41d300a689c801e2406f980287c01ced66a0affc2abf064e81ba100c1ee247b47bd7e426676bb069b41cec6696bc0abe02bfe0aaf8193906e801fe400b1ed0668019b95fa0072310080ad8c0201eba0070ade40182b7c (cond (Nat.blt j 47) 0x163d26e06306406dd819dab9d841a6306fdc1bf10628dfc81cbf066067b48b81d75062a81f7706ec9da1d94196e066f9da4286b07cc5fc41fab00b23507006b081c88d18e82ce70b2b0fac1b257307ff06c801f760ae98eb81d3006fd9ab40230148cc8d0a2312320712522e80af841cad7f00c2b330b3818e42ce63a73ed06fbffb28424173e377074b81baf0ae90022f0c1b01b88b81ac1a48c01a88c81b48c41a01bc706180b981cab7ee74365cca01072b9ed02a3c075c82af2075d02af43c2bbe63b4e20659019b53419fc13d0ace819fa07199bbcfa81be00620ae8840abe81b2106eb453e806c88022d06a22e06c064181a08c01ac198506d22f0aea5db41df71f73b292816a9075c9bf02b2006af02af2074882bbc5ad6aa06ab42b38067e028246ed06ef81802ba00abe01aff06eac1afa3e63e806c83b7284241973ca1b040081881baa008a08a818c8ac1981a02d703c2a36075b82aee242bb81050ae91da018af00dca44040372110163306a9c2b32067c9b9cf802b7a06e94078c182bb506cec768022406106422706211a842af62c50aed02a320b5b0272a3be37a0acc81ba306fa02b786e50088dd22222678890180a2ba0728dea43d7eca4a041833071f9f8500a8c01d680aba01d74067b9be04c0193207dc002247888088888488c1848060c8ae01c7d7e03c20aec42a2f 0x400c22428b60031cf0030aed000c1e01f4f73d003581f81bbd00207d07e84023b23d40623f2f1062ec1cb8071c1fec010f23d07b4c8ec8f08f81e420a0c4197c66b06ea089019f006ee9da5bf02baf0020ada00108f01e526650030af880082be7008d41c81c08e08dc8e41d01bc60760c2c64dcfed8a059881baf0a38c196b0b1e419bc7bb0688d406ad9c942b610a0b5bd81a42ba906ca01b23008d88dcd074302b3663c0b3a4308ec028a806ecc2ba8001ac8d48d81ccb234233302b35))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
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
