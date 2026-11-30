import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,true)],[(893,true)],[(564,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4012e096432804012c0c5432804012a0b543280401280a5432804012609543280400ed09873180401300ba921804007d09862180400a609842180400a90e509874080400e3098730804007509863080400bf09872080400f405432080400bb09871080400fc00fedc40400fa00fedc20400f800edcb40400f600edcb20400f400edca40400f400eba940400f200dba940400f000dba920400ee00dba900400ec00cba940400ea00cba920400e800cba900400e300eda850400e100eda830400bf00dca870400bd00dba870400bb00dba820400b900da9810400b700da8750400b500da8730401803a1d80100400b8764040000000f041b00261d901002bc02ea5481001a00261d50100a00c87400402002a1d0010060620098744040101800261d08100000023c100875450400a1007654104007b00da833040380371ccc100c00dc73104028036dccc100800da733040180361ccc100400d763504000000bf04035d0d41001b801950dc1001b001950d41001a801950cc100000007c1009872404006500654270400630065423040480310c90101000b4324040380290c80100c0094324040280190c9010080064320040180150c901004005432204000000cf040150c80100800732150401801cc84c10040073211040000007f04010c84410000002bc1000009f040000005f04000013c1 (cond (Nat.blt j 2) 0x1009b83b72a601009b83faea601009b03f6ea601009a83b6ea601009a03f2ea601009983b2ea60100990372ea601009803fb71a01008f83b721a01008f03b71da01006b02ea1da01008e03fb71601008d83b72d601008d03b729601008c83b725601008c83aea5601008c036ea5601008b832ea5601008a83b721601008a03b71d601008983b719601008982ea59601005d06fc261d9601008803fb71201007f83b72d201007f03b729201007e83b725201007e83aea5201007e036ea5201007d832ea5201007c83b721201007c03b71d201005b07c02ea5d201005b43b61d201005ac36e1d201005a432e1d2010059c32a1d201005942ea1d2010058c5fc3261d201005845f42e61d201002125004f85e82a61d20100613100607800d7545040104d8025d5141002136002138004985c4261d9201006c83b715201006c82ea55201005883fb5ce0100213d003f45a0261d8e01006ac3aea4a01006a436ea4a010069c32ea4a01003d4580261d8a010068c2ea54a01003c026194a01005fc2ea50a01003f04e0261d0a01003a826190a01005e42ea4ca01004a43b5cca01004c0261cca01003882618ca010058c32d0ca01005843290ca01004fc2e90ca01004f43250ca01004ec2e50ca01004e43842610ca010020f6004d838c21d0ca01004d03190ca01004c82d90ca01004c02990ca01 0x100cf48661c281008e90c61c2c100de4c861c2c1007e1885cc2c1007f9085cc2c100de45d5951c42c100785909c42c1007a18c9c42c100db4c85c42c100dc551884281006b7fb6e624100da7fb6a1e4100daffa19524100da4597f9d9524100d8fb6a18e4100587edd94e41007f3fb610e4100d844f7dd950e4100cfc4ef9d950e4100cf44e71d950e4100cec4dedd950e4100cd7b6a1ca4100cdc4cf9d950a4100cd44c6dd950a4100cbffb6a064100cb7f6a1c64100cafb6a1c641005dfdd90c64100cac49dd950c64100c976a1c8641006abf9d08641005bfdd908641005b79d908641005af1d908641005a6dd90864100bf43e5d950864100bd7ae0c864100bcf6e0c864100bc7f9cc864100bbff1cc864100bb7edcc864100bafadcc864100ba7e1cc864100b9fa1cc864100b96e1cc864100b8ff58c864100b87718c864100aff698c864100af44dbdd8c864100aec4d39d8c864100ae42edd94c864100ae7fb6a024100adff6a1c24100ad7b6a1c241006b7fadd024100ad42c5d950c24100acc2bdd9508241004931d8c824100aaf6a1c4241002a5d94c42410029dd9484241004b39d084241003c5d9084241009ffdcc84241009f79cc84241009ef1cc84241009e6dcc84241009de1cc84241009d43b9d8c84241009d83fb72e01009d03fb72a01009c83fb72601009c03b72e601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1011a6e1b5cec10119d2caa1b5cec1011972975cec10118ee975cec1011872575cec1010fee575cec1010f6a575cec1010ef2175cec1010e6e175cec1010dd28aa175cec1010d69975cec1010ce1975cec1010c72d35cec1010bf2935cec1010b6e935cec1010af2535cec1010a6e535cec10109ea535cec101094cb72135cec10108ccaee135cec10052ba00a76450400cadc029d51410023e300ff0c9119ea135cec100feb1935cec100fe2d935cec100fda9935cec100fd21935cec100fcb1535cec100fc2d535cec100fba9535cec100fb21535cec100fa90e59535cec1010cea36dce8100bbae131cec1010cd9531cec1010c5952dcec1010bd952a0ec1010b59529cec100f959261ce8100f8d5261ce810109d9521cec100edadb5cca810108d9529cac100fca5690ca8100fc19690ca8100edd5261ca8100fed9521cac100fe47d5951ccac100fcea1f6c6c100fc6a0b5c6c100fb5ccae06c100aaa10edc6c100fa60cadc6c100f9d8cadc6c1007ee5cea06c100f8dccaa06c100f858caa06c100efccaa1c68100df58e61c68100ded4e61c68100de54a61c68100ddd0a61c68100dd4ed4ca61c68100ecdcca1c6c100ec58ca1c6c100ebdcca086c1006bd949cc6c1007ed909cc6c1009a210edc2c100e9cc86dc2c1006ee5cea02c1006e65c6a02c100e84c86a02c100cfd4a61c281 0x1bac876a04053ab9c876a0405380efa9c876a04042fedf875a040429baed75a04042bdbe875a040429c9e875a040423cbad75b040421cb9d75b040423cbd875a040421cad875a0403ffc9d875a0403fdb9d875a0403fbb9c875a04046cc9ed74a04046ac6ed74a040468b6ed74a040529dbe874a040464cbad74b040462cb9d74b040460cb6d74b04043eca6d74b04043cba6d74b04043ac96d74b040438b96d74b0404360a1a96d74b040434cb5d74b040432ca5d74b040430ba5d74b04042ec95d74b04042cb95d74b04042aa95d74b04042856db65d74b04042656ba65d74b040424569865d74b0404e5cbd874a0404e3c9d874a0404e1c5d874a0404bfb5d874a04053f865c74b0400f3b6ca84a0400f1b5ca84a0400ef95ca84a0404b5b5c874a040535a65b74b040533865b74b0400e796ba84a0400e595ba84a0400e352d65ba84a0400e095ba74a0404a7a6b874a0404a595b874a0404a352565b874a04052365ba64a04047f1e5aa1d281011f656a1d281011ed3f596a1d2810022f5011e12d13e99661d281013d36a3dcec100ebfa13dcec1013c36a39cec100eaf6139cec10128657b5ce81011ff2eb5cec1011f72a35cec1011eeea35cec1011e721f5cec1011dd38aa1f5cec1011d729b5cec1011cee9b5cec1011c725b5cec1011bee5b5cec1011b6a5b5cec1011af21b5cec1) (cond (Nat.blt j 6) 0x4aa2e761968124f9cc469461570d86e73b0404791230ba5328059b16b9add5ad7ebb61c86415c90fcb948043f2e560126616d6a35a92b745e54a873a042e950a01b9da54a04efb6979cec10942108050d801bd56246f1310fb0b556e4c2e590a0125796a873a0652a1ce81502e58ca013f3081ec0b5da94a072f6a56810fcb548040193a0e80fd82ea1960140acd90a1c6c10542108050a4cb46e02ea0ca0100d8c1cd4d8fa4063b3ea27e4305aa0fecb58043fb2e60112e0ea0a456e0b95328043ee5920136627e27c4b2f6196814f1ed864390656a1ce811f6dcba879043fb6a6010ba8648041a0067cedfba9a04067acbdba9a0404b7cb9fe8b040673edafb8b0404b1ec9fb8b0404b1b9fed8a0404afcb9ed8b04066cbaedc8a04066a4abb9edc8a040667da8fe7b040665da8fc7b040663da8fb7b040661da8eb7b04063fda8e87b040167da9f76b04063bda8f76b0405acdaf876a0405aabaf876a04013fda9e76b040633da8e76b040632baedc6a0404a5caed76a0404a3c9ed76a0404a1b9ed76a04057cdbe876a04057adae876a040578bae876a040576d9e876a040477cbad76b040475cb9d76b040473127ca9d76b040471ca8d76b04046fba8d76b0405f7a8db76a040568cbd876a040566cad876a040564bad876a040562c9d876a040560b9d876a04053e0f5a9d876a04053c 0x4fac00e06a25f307907a0fedb48053bd3cdbf10a4cbcca4d84cfd2a42ed6d584b546b55cb4bb820660e367b0e70e8009b5cb0bbc2f82e802a1948112d67f00b965404adc6c180a2b9da65a04a980254c881009532404032e51810cb9408041a80258c9810cb42180402550081095210804258842013e2ed86219041d652a18a815620fda948045e42e36bf9da8107752a871a050fc1f6d3694a81002e50820107b00b954605c06f00188bc8be0fc9099f0601e40614b80b954280540095422072e7596c106b4d40cb94280542b5436301ad562654a863a06e7550a810063101041bc32e48601ed86109072eb596c192a861a055f805675af5f24d41b85566644b00a6cbfedaa0581a963757c52d4f55e72ae1b56b66e95ef0cb954805190fe0f90b90bf0b996094310805f0cba548049e51d09be4a94c6812ca0680c921080508b27550a810cb542804032d9501cbfed5a072ff9da81d54e73b07f9cc4241011f11d168d500dcbfed8a04ae832e15201014d43fb6da011a50fedb98043fb6d6014774a70fcb658043a85a83d96b99e9a84b910c02614ca01268066341bc3fb696010feda68046843ee99601143fb61601079bafed8a04c0ba8548045dcab56cc01ec22b6725b46bd20326f2712559c4a8390189423b46c5342be2ea5e470dc8cabb61c4241015bd1f0499aa95ec4f881745b02be))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x432e9960153006153c3f6476dcba8190432d4ca010cb4208055bd3fd08ed769ce8147a1e4eda71090658a9c6c1b4d962a0400f50f70f60f872637556e5726366be6710e372007f7b46e46b26ae06827427626e2a606906700ed87104191a4b752d429093bcbc8c281e459906f900bad2d84f1d17a16c06f2686a837e1002ea190113669337fcbfda6a04016200ba873056cb2e3f9ec1161b2e128100cb866044c8d012b90814903b49b04d1590313d6f05ae1e56a192813fd13060700b844c95884b44b860cb52080594a1c2c14340b965280432e54a011b400af039039839439ed7650a81b5d642a045788dd9dcdb75939cec10cb6428072ffb5a81014dc8a72ffb6681665d94e73b04026c6e66375e62ac12c67062957e648906a32ebfa2c10ba642806d769928163c00fe875054892c99da4e73b042e98ca014320e23e842a871a042d484201b5da42a0405f52a96ddc14b19b08b03294ca0152d66d22f0c9532805ae82c99a09819e19f801cc8041ed87209054988982bc8b9da98a5ddc3d0015084810543108054893e82e5486010cb521804039d8d412a60e1b5d632a045803a0e0b94218047c432e596011fa63a0964218043a0927964a873a043d003699401b9da64a055903fb59601da6e73b045b3b58c42410ba63180404b50ee3ef53f95a832a04094a872a0652a0ca814b1 0x157e2b03263282a82626ff7300dba658057dbae87b0528252e9ce81303fae52010db5428041dc03b6e5c15684f423e0c421080658aa06c1c4d962a0406bb36636067a5e85ec62625bad1a1fb09b8a98aa8bf8a3c59432550a017252cc3614af631dcba809041cb2eb61ec13552e9ce8139cc6a02c101ad4d817897998817b9de81a403b6e9c13001d8c8416e34607e40653732662602642f633467233c3380c96328045a832d8ca010690c542180431508201062edba8190432590a01963a81b0429f6db9cec14a0224426310a042a04e406ea1a65e275db8ef56d81823688526edba87904c84680685b7eb4276f92ff4861068c2d9086015aa10039d0d41007a1ffd48819d3894911db6e74b045d1ba4ffc013b16c2a42266e81733fe016ed65af0c88f6eb9dac15f84e83286f200cb0c95ba5ee159cca56e5445d9403b6e1415ac5ae5b05ea00ba65405616433637019394ff4fec5a19c45a4329502011a25264aa17e0a30bf26cc9d865a04813d12c0fdb948050f05a652e8ca81019c4bf9b88a0ab0757ea6ea6e495ba64a043f6e5601082913e95e85c802fb1e3db9e76b07176a528100b964404595abc05ab00dba650442f4016a5cd7b6e1ce415282f01e80fdb6580402f857a57c0ac12412312135df8cb48907f0ac8888ab08e07f98b0bd8bc85d032994e010cb9648043d432d50201) (cond (Nat.blt j 10) 0x14b3643871b042af276e9a81eba64390403ae98c100a64220436e90a0100eda6706e939cec112492a431a05e1b700ee9ddddd4cd6e9b9d2c10c96528041a594a9c6c100ed893ea73a6610760660775775a12277b300fdcb6058d98e0922f28e888848889903fad96014a75b700edb6705de0df83293b994a1c6c10f60f52a900ec59c317650a81c5d642a043e83dc4cddb0de0063906e781bdf858bd8c58cd9b4e9ddac1a1d134516acc180372e8412fe2e82a200fdba505ce07ac3f07a968de8ddc5dace9cd8d47221705af1360ff1205311e11214e7c5da42a0431484201010dc18753a2766060d5bedab19d032e9d2011ee3a300eba7505db01896c15d95887951c131a01e60ea54280535f31a9ba5e73b0403b695c117f1a61a01a100e89680df1d804a47a1d7b66246286225f65fa5f852a0667210f30da642804aa6193dcec127600eda65046d5bc99ac3a24aa1c68137ac9d642a043f2486017626327e1968146f00dd1ce0a12155899b2dc5fc63a107a8180255086015f95f1c5da64a04dd048d9903b49b801d206198dc5cd418245b362360865ead7e57f59bc183d53d53b46b4690feb76805af96807c11803c4254c820112f2b9c9db65a041b86c36ff9da811785772c6d84cc6b0491be99dd3e4abc6a46b84e46d713694a8100dc4c36f6a55fd4803fb6c015f25f66306687f65ee 0x10ea0fb0ad46e67b7be3861bf064210804019084813b36af5b30c96218050f65aa0ca810096e00f50e50f60a8061d17d8182aeda7209051a1ee19d57fc186968a95ad5addae5cac18e92a01212ae16e7356fd1ca8c3ac9d94ad4cc18ed063cc58032a1960194a863a051815d478e5298ca81630ba6e73b07136e0e816325807b206185a948c96a59f50d06f123b51277f3521010b52f0280186c6b80ed0bd0ee5f8060984f9185ec59b818606b03266ae6b26e462a063d82594ca01459fda8da859f569d68d0861c2c17a943343100a83240402a108010ba84280727610a811b40f42a10ab06a501b1ec494b8643870b061939cec100ca646048690c281cafe86a0432e88601425bae842a040006543104195f8c325486013a400ff12ada9c2f02b02f41bd79d4e50c1e80ac5894183100eba87049b19f8bd1a80199b9900e813506090f5fe2aadb8fe7b0403f6a5010fd965804b21ed4dce5b6e12810fc965807ae10864100fca940432a10a01ca8fe7b04076f4e00b9864b73b07276e1a81017ad7948f01ec4b5ecc2a52dc1e8047c6780ad07d0600ae5b852a6032ea12010b96b773e5e942023d67118923a12b7b10a75bbc9dba5a0403ae94c1eba543904198029508811ea2c794d1e438077c0b66818266720a70770a85b27e00f866c67e7a277e38fc6dba4a0419484201076293800762)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x14b9060a576a80fc2640fb57e1f801e95c9c3e01912e0182806b33959a9d2a99bc187d5c19cbd418b772977b57757556f1b015a844ecb9819630735e72bc07417d22e0c954080713698a8162ba62b71b0407bc06706066b061e4cd530d6ac192e6bb2ad00b8535052cd5c19b9e81fbc182345a898c0189b80bc018b20dc91e13a2b70b5189b81b880fa278243f0a2a127a27c27b01ee9d9ddfdfb9e4b206088194ccd06a14a462f6a70616bf6692ef062c403fb6d0172222e2bf67a0659826150a012a920ba86ec186113766b854b73b05a0b1c9db85a04aca952dcec1db8e76b0419c3ce96e18e812700f4531870b049e09c49cc9c80060a91d55612a5fe5c32a1d9e11eddd8898add9c8193e73e2232347e51646b86b6660062a1be1be819387f37fbd86e74b053060e4fec7b83254820100c9524056ac9b830e10bb3ed0b1060bd0dc2c032994a011ef4a730e0018257ee7e06f30e44a47f45d032500feb75059c84f98e81868feb7109059ddabcafdcb488df985e870ac5e7060a5498c42810c531080769b9d2c1a63b71b0717698e8100192b7ee1e6526431a058c61c2c1a64b73b064a98c6810ca6428051e4053553313b0fd00800fedb604aef6ffb6a81061a004727e26b56bf6e367f4645b92ae1eb7b408043d4018f2096521805ed0295ee94bcedc8550c2817f85804396bf6e50fa 0x491fe43842017b42c1a726300db540045f436d5020195ba73a043fb552016e200db9500403b655013b609d819b05e85ec5f005b333b060a403d2f82a01959f06d46e050a27f4305ec19adfe8731907fa1c42412fd6600ba54080400a407e2dfc081324b6061e819696f8177066a419ab4ba07d063c0185d89ed0021c8541185119dd6b4be86c018231b333595a872a04bd4be88d5ae3276996811b327e2be6bd2791712fb27f1680074b2061d85cc19a50c8fc1e5ce9de01822065f8187e061e12d11c0584182f7a41ee5f442a3ae22b06195af08b098c8b5ce0ca04c08b84bc07f4192c4187517206690021cc54123d07e0787eadbafe8b044ac19626f12e307669dd402194dc15a86645f8061d018f8dbae86b048a04f08f89e1adc056207332407a0745c18ae00fecb605ccd3981879060d819a26a367d3670750646b52418eb17f53a00fdb83042a91f8bf4bf803fae1c10785a3fe84219057b01874061c36d7a12c147900db650048d83f44917a03f036e54a010db6528045ec006a06d6eb6752fb72f7731c1971065bc186f2f94311e92242f85e311795864a9826c7b00060ed2a41a41b1cb86061b90c19d035e460a95dc8be87a002190dc17f806f33d6eb6e972b0f14230e7061951b439982264be0630650019c1a84065b0bd81b99c818a033c69d981866c5dba4a0690adc6c176e) (cond (Nat.blt j 14) 0x5ff819e000c8733051cdfad19528c7a4e9253298a81282e5502012380ed540806e571cec1079a54b82b05f907e89a6e9b5cac10edba5807fb6e064155985536dce8100199ae5b87fb5c4241a62d71b0400635353f246000eda9405e0ed965804183e0dc9548043b25520100c954404aa82b87ad0dfb3f6a6816b06b877672c783250820153fb60424100db8130658b606c1a62d81b058c6d3258a8195db73a043fb2d201edbf87b072fb6a6817b42a942a42e94ba62a043b6e52010104354ff060d5afdef419b073d6e9edaf87b058c803729c4154da73a055329ce810ed54280418626fac5da73a04cf82d08420194c532a06d314ca817f67f243c43827322795da73a048a03b6552013743b61a8fedba8904036e9cc10edb548046c807ea7780ba0770b30614f01ad29ef06913b85065e1dc1c89c818d10d818203e20711ae67467c6f00087103046a7b6e04241070a62b81b0407467b84ea062d1ab9af9fc0183f4e8062b0197b72a1a94ec0af064882d9dd018e05e232d368335269066b8187d2e8432587a3276952810073101076badda812f000eda5504c801f4cb45b5bb9ba0b9cbb4ba006138c18a71a47fd0aa063f42c42addadea4183354e0818e1062bc18a94e54a17b5065bc7fcbfcefc9c08f19bc5c9bb48f89d004e85c68c2c01b5ff06c17e938818a6065d5c91db9f801832 0x128af2d8f5c6c126c27a0ba7328049b400bb5a25aa063808b0bd95f99808f870b8002e96a418bf6f56f322b2f536b63f72bfb87309056815f0523c0b6002e16a906ab068bd2d5d9c18650689c1a568c18bd954c73b05690186e067cc1872412c002e594010b37e52700edb658043b6e560167b4af32a15bbc2d5086013f45680619929860cb62180552e5ce817206f20018f65a10b076926426526b26a7bf6a30689dac42e5cca01cb9d87b041861b5c964a042d50820126923df87310904369cca0107c002a41a204a6062b9ce01836068a5ed9fe1e992b83576061903b6a56010a576107a6ab07b07c0a607d07e238062fdddc29c1fc280aa8288aa018734b90189c29de912b1ea018a6062a1ae9fd819fe736060d019f6612a8182247c4a4062915d81a277b40780eda748041943b699601067e828418d2e818741002594c413eb22132e332b9ca65a04e3357fc0693d2d01b19f153b7772079373748cc1c08c818242a147a0028819f94b7061c5e852b5e8c18a1008732305dd018a277e730060b819f049291ff11d83b2996014b37b795ca73a0657298e81ecaf87b0403fb25010fe9548055dc876a33809542080432950a0138298010c8001a54b83b05fc1cca042c1225dcb8109049cd9b95fc180d062001d01a34fed721905dd01872067a818706aafed821904036e08c176e4767e0720)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4032e1cc1151a01ae594c873a0652e1ce81064843b2e52012fc214004c0197a062841877061c419a8305fed870907b63dcec177ba5d832a0400ed8658072ebb62c14d1c3b2bf62c1004a02c1fdc197e063f4fd11819881ab9062a50f0186f061d41869edbf73b06976dce810ca521806976cca81fedb70905d88012206a88182f584cd1a54ec187b525061f5b9c19785f16b57ad7b306a9003299501639cad865a072b6dda8142bed8f76b05a9c1a713e46b9063cc18a3cadb65a065294ca81edbf76b04187c06898036e95416a725fa50b8186b06184197200d86330761bdcec1ed6f73b072bb596810feca98058a7b2ff62c10cb8648040064805a4f89a8f2fb6168101dfc187d069c1ff403721c41a5d873a053c4ce4186952100193366d0ed5bc77c061e81a3c069bc1f81a644f0061a1481388194a8419616e0241d59f162663aa07406b06198706806900eda54041a616730e2445f09edc9dd84ba82a17da98f5c6c1061b0aa0186e1cc42410b7063a4293fb6e0241731b80b040064b599c39c1a3e776061d01a360784ea061892f16d9f6ba40e9019418604ba06e0095424048fc9e83298ca01064e459ddc01a677f443aedaf76b04bfb873190418e45aa25ce01ff2e35c6c11436e9d201264a73b81b0698ee06c1589f02c550019240be064c9ccc1e89c92c49d16b418e30bb4b5 0x50e8706ac8037295c16e06ea06c06b7334b446e065cc19211019e8065e4bf10a82e4842014bbb9c542a04187500694d396b0187416117d32d3214a810019b11a306c8c18b00b71b442e434060b81832064c01af273c06598037218410a54e94b20669d2840372e941065b818fc063e8b4fe6e343aff72a8120186f4b40a42108041b30a4c852a043b94c73b04c8c066e17c424539b9ed85a044de14b5c6c10019a71f04aa72abaed85a040066941826064901ae60608819b7065a018f4a94c63b041b274aa061947b6a7150a810eb54280476ff064cfaff71681dc8f76b040065fc295cd819e7065d019760608018fe06b81ca819346a56a30eb8658040372a141064b93b07063aa1531cec1064fc18b51e5a94c73b04183c06bf92840a9c865a06eb219681063951d9a88067b00c86330539771bdcec106393aff72281001e51d4707606b9418721764ac72a066ec1968065a9000eca85044062d418ad5419bcc86e73b06e721968100584196400ca8570418ff0744700eda5480493297b2dc871090419f706c83721c86410e5060b0032e94c106af0186916d3e74a36ff065d5c8419616ef7e73ed4701343f33be94ba52a06d3294a810eda948041924a9d865a04fddb20f004dc1ac1a01ab7061905a0e8d1f9bf019a1467066b4193a064f1f895c163a20eca548042f818253c032ea141) (cond (Nat.blt j 18) 0x15e1ca8db7b04abc06bf1ee28186d06bfc1b637ad16a00dba6704196e06be8fe5506db418fa438a5db83a06976d8e81061e8197806ce9e9019ae00dcb6604036a584100db960072e76dac106ba81962066e81b6976e3bc6ed7ac068c41a3dfdb710904391f8df941a3e6fc2a66e64694fa064b419270609438038838c01e5061d0197206cd1df819a806d9418f2778061c01b67067a9ad03e41a3b43d7aa4f51f6068bd4b10c5306ae818f453a12200dca61072b69968100da656072b6992811fa13f169066c0193a062c0032a5001cbda65a053dc1b704f3064c01926064b01920060901a370da632807b6bdcec177842fb86f73b06d768ca810db86580441261b7fedb87904cf29ae1ce81006dc036e99810bc00dba53046d002e95081006cc39dde019fd4e3068a41b3306381d98183e075181ab4066a01938064b93ac1b641018a24e70649018fa064801a2b76e0c2dc2e4193406af9b9c2d032e196010bb0ba0bf0bc0be0bd00ff02a801b00c1ab1064ac19350e44e007277567f060ec18611380b00b10b20b306c8c2fddadcf42d0036e95c10b5064c00066f06b83892f81c01e01b2e062ec6fd0e4caddc419e70699c1b7077367d066cc183d064ec1afd767065c52b5d84183907a76506a0ae00cba5704032e99c1b54c73b040372d8410b00edb84805e202b190688418fa062b81820 0x5fc81a68352e93815d9fd15b818be066f01b7e52e56322706f802ccbc01a205acfeba87905dc0ed02ac2cc022d068ec1bad064e94b1dcc300ca8540418b7684c819ad06cdc1a1cc9fc41aa2062ec19b906dedf9419ef73e7600be067ad6a42f419a70bf067f4390a8c3801973063ec1bbd560008ac18b6644c419ac067062a83b41b3c06e81fa869dcc5fb81a647f006eac193800dca52051d43d46c8fd01b337640658c18f9061f43ae952014f506598d067d019a2b9ca54a053888567ba8ed7b072ea1c2417281e20c1a7e7380e556d7660ee4a92e8061cdcb87f8786d3298a8100181ca9f9c1a3d06e901931065d418391fc95a863a043a92ba94b5c6c14b300885d72706ae81be3063901ba5062801b3206dd9f805f5cdd7b81a79065c819280982108047e01badb4ca82a06d3298e817f55b71ba001a2b1fd64187c06cb81b727bc1797237e0068d9f881b7d064a93f1d8c18a85695e453c52200da86105cc96a5eb43fc1a74065b419235301f406eb41ba994ba63a05d9c7ac032e500100dcb970426285745601e57357391bd1bb0146fe7bb06de019254e20e895ba63a07b2ff6ac14620fec9480727b6168101b907ccf061c82d41b2406da1ec85bcb0628819a006d89eb019b61ca30d06c80197406bd8ffc196e101b66fedb71905eb402e1c4c10f506af05e4406380031bd9ed418a1)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x47e0c06898cc4d06cf018a63d1f418f0060803b694a0100a5433042dde8c19f00be7bf779cb8ed7b0432e90a0100a6322054a98c6812270cba32804bdee8f5c6c142a310a0407e8267063d819f406ed8ba54c73b0419fb0a276c060acc9b72a1c64106cc002a150010f70688d495dd81879764dca8709056891bc1d018e206dd01bb8060886fc18263bc54a832a055298ca81062b9da48e478b2a3b5ec11fc00db71304183ca6db83a0429819bf76843c062068a419b7683f47e47c40069ac8f41e5d8c182206acc18bc06ef4196a53c7a37f0063a03fc1ac58c19be06da02bdfa9348400dcba70589ddd04f58a55a04fd5ed4891a01a31067845845ac192b570066b419a306ad1dc05902ac59bfb2e1e41166167001a6823a7bb06ee819675397a040f0767607fd069cdffc18e90679c1ba97f3067f418e50678419b30ef0b913d15dc2ea31dac162606ac43aea120153d066cc19a90e00eb7e9a95c73b041926067d95f95ac3982f41be80b80bb3bd008d818e10639419e306e95fbc19f906ed8196307273c7fb7f9069bcc066f43ac2d44e419af0688418b50f806413c066dc2a1f8dfa418f7575cba8719041b20241aad06698193a1c19243600e20bd0eba428041b2b069d019b10beba4c73b07aff59681066b4da819350ab0eb92180715358ec10ab001a3d06a9c19a006ebc193c06b735 0x106fe03941bba7af064a01bfe06d88186c061a01c6b225065b03841c2ded9f76b04a901b018c1837068f46f42e41bfb32245ef99d58d41b20067e42a47edbfdab046b42d81bb40629aa0adc6c154db63a06576d8e8127a4f0065cceb16e01a7394ca82a04006ac0a8818230be064841bb306fdc18611fe2dee01afa066a4192d0a71a5064c41a2f06fc4199d068dd9bdea018650708819af5a17e80688d9c4ea48065c54fca067ec36695e854ba63a046c0006084a802f018ff06ec41bf5060fc7f097b606be019a7064bc1a2d06fbc191b068d59b47064ad8b4182fecaf76b07b3f6968154ca63a043b150a01001aa97fc1019fc66a3a2064a81a2806fa9f581a306680eca848042d9e80183d06fe819a75797e007e0699419f307ab9ca85a0418ec22c01fe49e01927068941be7713068b42a41beb544ac1a37281bfa0b4063dc1ba906fb418371f47ff77e060ec183d5b75394a47aa4819675351b3137067c57902529066f41ae83ac37b302fdfa038019f901fe09dc2cc18f66c18261ac44196626d77d060e87f81926068901be6481a2c060f0cddddd4e140a806fa8bbc806fe54aa0c681183b6e16010bc54db83a045c828cdde18edc6c1831b70b041ae242f01fc89c42b41ba206f981830777060d96c01920067f81be054e124068c14c9e8c18342c196052e130067a96f51bc19f6) (cond (Nat.blt j 22) 0x41ab07e25267fb065d0b06dac1a3c069887bc02dd0d4115eac9c29b6dce811f11419327a9b6cca810ca6218040061c0199f88bc0190196d06fb4806aadef4196f2af2b06317f606d981a3d230644e01bfd06984512a1edc2c10ad1ed7a296db73a041aa54a33f200186d7bf0630612ed151c01bfa00ba867058b41aa77b97f206d881a331e6065a41be9065acaacab01a3922c544d01bab068f41b64060893f4021909c153a3a2064e1635fac18a077e1e906a88192a3ef96db32a04e9802e900edba504b941967069dc075ee5b2e7294f58a01a687f11c306bb1ed06f81c232346e2070f86e41b3d064c01934068b96ac6eae760ca8101edd958b954ec1a3e068d81b3d7fb06fe1fad8c41b3b6247a2068b0182f23200cb95205fc83fb25601478c9ed86a046d06d4192f070bd89005decc1862554c0de18881a7e3e84bf7ae7e3dba87090596a0ca81064b0050183a48af81be1068e41a375ff068bc1b367f452d1fa00a63240548c032a19017256b100ba76405a881b680a64218041c31069dc1a3f06cc1e9d3ae5698ca81068801a2607700ba871041861008642504ee8eb41924621870b072b6e1a8100a621204182e0fc3a695cb84a041a34bad832a041e06946fb2bb61a810077a237700706d880181b6300506d900101b75003071880081c6301de8aa41c29064e01934066d81a36 0x442b5708beebb61a815a100ba646050240339070b89d8037298c100182806aa19c02e58860166d06694021cc141002a8cd01bbb0609818b50a50a80a606095867506a941bac061a81c6707194183a066cc1ca906ea81a7f069ed24c9fc6443f402ea110153c6720ba4218055e0187c7bf06af48a95c74b05eb81aac08197e673060c418257e411f89f801ae866a67606ef0183d2f5146002981bb7060882902881821519c4183606e981a7b38f27b0ecb658041c60072901aa006e9c1865069803b5f8ae72a1a817bf7bd06b9599d9cc1bb9060e8bca5929cec10ec96480400a17fc07d32b3d9b01a7c00a965704a8ca98183a77b66306ee5bcdcac18b106af6d7299281060c431fbfdc870904b1a92407f832706bd01a78060dd9801970065d01be2a4c832a046dc8f73b047e0698818006eac1e01e9fd4c901d95cc8665060a81b7a069bc031d0d41b95c74b055cc1a69066841c21069cc1b7a060919b818c1ab5065ac196f06ef56881abb27b67f0f5060c9dcea760ca81060cc3fae560163906ebc7ced7219281062a2e7b61a81001c01c41a76060241a7e7740609dd103b2e560100ba95005ee1fa199c0070181a7b741824698ed4fecba890449003b2e94106bf41a29feca87905ff419640ca8328041b6c7ea068f4006b06906df0bd41bf8069c187fd636069981b6d060ac1bb4341c22))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10ec64280403780f01019f70eda92804bc02fd0997a002e5490142e1f0003a418f337506ecd0061901860061881c24072c41bbd06cc81b302ee00da954042b01c79071a4037294c12e000ca750040329940106cc81b34063d05073a3fb61c64106f997a0197f065f41bbc6a806fc97abfb698e412ac501a78068d81ab65b55b7736b5c642a041b21003842fc183f36d0e220183a072a41b280a52ba068981a7c060e09fdda018225e36a306c8019a8068d1d80b81fc8196e2aa06f9cafc5065c819e4b4da63a0419af0edb428050ae5c68100183b0bd0be060e8da41a78732a80b04183506c8c2801ca42b32b46a14fe67fb6da73a041a64339001a82070dc1f9adc00bb0b9060dcd9418360696a606ad8400edcb007b2e5524172c2ae67c2af061cccc41a72067899e81cba06ac9cd8ad8192a2b52b20669019b2002d42d8d882d01ae37b93c1b67060c4182d060bc186400ba650041bf0071f41afa2ad4c18e62ae6be062e41ca106ce8408ae81c662332737347f606bd000b6060c4d802c9a841ab106ee0187206400da96504186f73c063999e08c5ca1d801af2617061063a018850605a51e00619c00b20b4060bc2c01b7c33e67f06abc1bb606d8c182b06bddaec1870071e818295b506fb418819a7066ac1bf93fb64a832a04772673e73806bc0186155f06ecc18e606a9003dd8d41 0x13b06f80b40668c1829071b401381333e1062cc4d41f01b41a603a03a1708060d0ce802ea544100cba50041b7472632a06395eb05ed7c06f5bfc19f411e9988427a83ad6f50b1066801826071a80062c18d038c182d071b41963065957e72fb69a810018ae072d41cbb6325f2060ac4901c6b06398196100cba64057d803ba12c13112f07512e066068e4ccc1cab06db4186b09c84c9c4075bc1af5068c41b6706bdc1d296fa1a45eb06cd5e9c012d070fc1caa06ce81b320b8061d80371d0c1580129062a44ac19380723b706da81868063068d8cc018bd060c8c891065e01826071883ae596015eb6ef735064baa57212c106cc161731710728019e4066f8b62695a842a051f0c5fcb5c942a045fda42190690b5c6c1ebfda9a04db13bdfbc0b9eda4a06dbb69281070bd3b018ffebfdc9a040066e10dc2e548201067d50c0063a5f1065d2d7290a81063d800fb3a7061e4189306898d98d9c036e59c1060841bfe062f01c7706c9c18ac06ff01c35064ac600c8730041cf6073d01a7c00dc835041b31ba8dc7b05c99c881a6e5ac0a415797aff69a81064a400f33a10f50f8703e41c306e8341a202fa06fe418b75b206cd0183206ca01c7416b06bf3f72a1e4113e13c46d6e04b06b60eb6428057bd0b08ba6c73b0418a65e006496e7b69a8107e00fecb407aff71a810a5063f803b29901) (cond (Nat.blt j 26) 0x41dbf06ccc1a3f3302287fb328239632b70b0590adc6c194db63a07276d9281072980425070d81bec1771790e039537213d46c06c061e1d06ef0f402c41aa437e071f4193b63676595a642a0425b9494d41871075dd2c81cb3005d419a4063d42f908cc073b933700af13b074c18bc9ac1aa237c46a07006a061d9b06ee8db8032d94013e13e2064a01c78074d4192e0ec9658056ec19e24fd072abee108641842b71b05ddbb6dc424100b7103043fb1960112f241af5842db1b07b63edec1c6ed84a040063a81c2906efc5a8fe05b4836513007495f061ad006ebc02e5d40100b7655042881a753b53b6063f01c6c06ccea1edc6c1067a81a6c224fedb10907276dda81732b10b0569c494016306388fc459819721691650ac601864241ba807d069c0da818f7072d01d24073a9007692a59086411c1b2ddba8719041aaa0a03f5069993d98fc1c6700643130419245ffd8642190437b63bb726732dc9631904ec03840062f59843c018f91f65a012912a004f04f8196b0a53ea241ab1293a81ce344183d00cb950041ba0075069a0d881cb4067e1ca402a190015f90eda648047b1dd1ed8ba93b840ec6a71f2064ec4941c67c9ed84a041821842d71b04e8403e41362c18370700698c18293b207199ca419363a80ec94280403e2062d01b81a613a13a274cb4933b063a01d771dea589057ab 0x1066f8ab06c81be522a062ec19b43703d4a90c6811b36f406bb14ad4ceeb610a81534011843f06d43b41ae03ba24206cb9e841832672006d019e11b1064c86d51803ec29d6dcb9549041d6206ee83ac9c54fc192000dba75041bbf0648c036e1d41062d8606af0ff0ff470658c1cb3075c01df2072b402a191414fc1a1066993b02717c57d85bc19fd53806cd41ac1ce57418c1a5ecc18818419001af1ac43b062d01d6e069062a01ae2073a9f8018819be067885e838c5e7b3f69a81010e46b4192b1ac1b1062c8032594010e406adcfdcfe0037259c1074881f8d063d1e8cec0c077b01ca7072bcb06ee018ae1c5e032e94a011418a30739419b95660be6a64e30818a10658131ec52c010d46a46983841f0b063c9e841ab463307b065f59c327b69a81066e45cbb3f6da81006981923064910c83b48063bc2fbf6ea1e41077981e1df418ac06ac0193700ca96105056b5ea36cecfdb9a0419f0064e54072e18b71bb69281061ac19fb3ea065f81f878801a142d0e8063fc19ae0768018a60c18f20b906ab0fb0fb4e98193327523c52f072f14a4187a3c1a2856807a4b9523006810b068439c2e01aab3eb068ec30818e93a506bcddb18f419627fb072901bad32a23b332105187072b0017d070f06881bf242b1a00e6072061f82dc1aaa3ea3a455dc818d606f89b378501a3a0ed9428046)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5fc81981c3d06306c94ffc1a01da9070841939061cdadd3c41abb501d33063bcf8850709cbb81d712b86196919492c206a840074a41d2b1f91601fd4a50ec075c01941c3c07b067076a01c20131064e0add761906c911908065a819627f10623fe061c9ad93c01aba4c1d32063b8f84407098bb4a0a76f51c02ea1801064f4193b073b8de90814c01b2da6d842a05cd06ccd007d41974063e419f2066b01b54a90c28167f0965208041a6d001d251f30748d1fc1971068804e84ac1afe43e0ed952804025949810e40737c1da006fe0b074a818e6075a1d070d019302af3d044197d06588b94decb92576e128100b84330402e10d4107cfedb439048a0653072a65a842a048590c281421b70b04fc869a9b6d0a81007b07954b16d5c993d8f066f0b011cc79c4b83fc1af23ec0ba069541d7606fb93070a8192606181a91ecca941de62315a3067f15815d820705233c0073e04b47991c879c19641ea0fe06bc4fac2e41a14075d41bed481c2906494183f6a35a26e27b26fa2a407796592dcec10096424048b94f4192d7bc341d3b00db74306572dd281dcb7109052ec3b690a01065b0193100a64330419f24f9066ec3b698a013e60edba6804ac4d9e936e0e81832b70b047d86a58aa0c6814fd6f84fe006e46e11944802b1b1c1d6806f803c418f822306489ec6572e928106fa419291b0 0x419fe060845e5ca9cb86dcb871904ed01c7a1bf067bc2060d47a41864067e4049398684e245df219086410f9071c07a3f721c6411e536500c073b052372d31c5f81d3b067dc032e61412303f00f80f60070769001cf0699c0201a39009071dc0201c7a0070749001c1e32007075a40248b419340080738c036e61c100722a064cc01818b20050649401019a40678c00c19a3174002076b80066888912c08941cee13c066d81b2f074991bd1c03dc2981c8196d076cc1c2b0c1bed0e20bc06a949b01b27070c42f419632bf0bf0719c02dd8d411e20bd664001d34074c85a48888852b819a013a0f50a4065adfe81c33070076c41c29065cc1b2d427075e41b81c65065841acb809b0187b0606bf0614f906206b8d3f01e3d265701d3b063dcfa83068a0bd87f01c2f2610649419fe066e11a81e5ab01a7b5652663c1b14a8c428106be00065f88812b03681d3b0f30a206e076bc1c2713806c0718c193f2be065a41b2b46b46c00dba850569c1c2c06ba0ea40065f01d301fe074b92a81a2b16513606ca508c3c42801b01dad070941a81c61064f418776bb4f506afd8074dc18f33e6074e41d752bc71d7819677f6067076cc1a22065bd1a51a89070acbc8ea00372e04100cb846056901d220aa06a8d00f50c192b073c94d1ce524c1d6586db42a040074b01d2a4a61fa07c065ac4c83b41963) (cond (Nat.blt j 30) 0x10030620649c00c2945d40081cef00ab419ec14200e0671f507d06aec288fb01d31062e418b723b6253bb842c71b07f71c4241001e0aa4d41b301fc1e8f0a200cb954072e79dac123722d06ab4f92d7210a81088d46e4ed4ad818ff0650170d90605331ee063c2e7b612814ee16e002254c50d001d90a1a9d863a040181fc18b9007072e801d677400764798186b007601b3f006070c80141c3300427c0718800c1c7700207ae8007052407429206506806706b386fc1d41d7c141bad3f6fed863906e761928106189d9018e9062e41cb506a946d5da97a81b6ba9d842a041dbc0018c18419ce1bb50186006aa5d887980101b00325910100306a6f1003075f00081d7d00206b069c00101d65004075a8015c06c900106c41b2500306c980081dbf01326826b6819024f906da9d8c506ec8187e013c9e5952647468c1c2ffd87109041cf6073d0fa0186e3b4063d019a60eca9580418353e801b4ef41d1aa5df4c60789847311a0060a1cd43123081ca2127062e049403c98019a31e62419f601b450548fc1d650688c1826060ecf90186a1f2067fc18b61ef072800613b103d326123e17d00ba8660418b2063a86c41868071f8eb81a7406d887b41d63067f40593a9323f38d448f05ec306d841d620688026f3062c46c01867071f41a73067f07b00553a57488f8a23b336e1c424106cfc1d60 0x10030888861a300356607352200306a5468000819818ff0031ca8400c1ae362d00350294db000900a44370020a7264)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v893 : CC8.value h 893 = h 3 7 13 := CC8.value_turn h 3 7 13
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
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
        exists_eq_left, v893]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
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
