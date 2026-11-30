import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,false)],[(1196,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e42cc84201004dc24c84201004d418c84201004cc14c84201004c410c84201001b003b72d01001a803b72c81001a00372e981001980372e4810038803ea1d410038003aa1d41002f803aa1c41002f0036a1d41002e8036a1c41002e0032a1cc1002d8032a1c41002d002ea1c41001bc2c802a61c0101200dcb620402c02a6180100b00b97640400b200d87600400b000b87640400ae00a87600400ac06100987640400aa7c0261d8810000001fc100dcb5204007d00a8755040600261d58101b00dca4204064032e90c101700ca84704054032a114101300ca747040440329d141001b402a1d1c1001ac02a1d141001a402a1d0c10040098746040000001f040261d10100400ca64504000000bf0403295141002a0031950410029802d9504100290025950c1002880259504100280021950c1001f801d9504101100a873304007a0065435040300329c94100a00ba72504007100c872304006f00b872304006d1402a1c9410021c006a00000af0402a1c8c100600c762104010029d8841002140062000000f04021d890101f008762104074021d490101b008742604064021d0901017008742104060019508c10160065417040500195054100f008721304028014c8501008005321204018010c85010040043212040000006f04010c840100000027c10087203040000005f04000013c1 0x46b03f72e601006a83b72e6010021b0009bc69c372ea601006943b72e2010068c3f72da01006843b72da01005fc372e5a01005f4372e1a01005ec372dda01005d83b65da01005d03725da01005c83ee5da01005c03ae5da01005b836e5da01007d43b61da01007cc3b21da01007c43721da01007bc3ae1da01007b436e1da01007ac6803661da01007a45f83261da010079c5f02e61da01004fc3f72d601004f43b72d601004ec372e5601004e4372e1601004dc372d9601007f42ea59601006e45b8261d9601004c43b72d201005bc3fb29201005b43f729201005ac3b729201004a4372e52010049c372e120100494372d920100216f006a04f4261d9201004803b72ce01003f8372e4e01003f0372d8e01006804d4261d8e01003e0372d4e01004c4261d4e01003bc26194e01003c8372d0e01004c037290e01004a4261d0e010039c26190e01004a837290a01005b848c261d860100484261d4601002fc261946010048837290601003ec261d0601002e426190601003dc261cc601002d42618c601005ec260c8601005e42dcc8601005dc25cc8601005d4358c8601005cc2d8c8601005c4258c8601005bc2d4c8601005b4254c8601005ac194c8601005a42d0c86010059c250c860100594210c86010058c1d0c860100584190c8601004fc150c8601004802d4261d8201001cc26194201) (cond (Nat.blt j 3) 0x100e88cebb2a1ca4100e80ce372a1ca4100df8cd84cb2ea1ca4100ccbb7298a4100ccbea1d0a4100cc3aa1d0a4100cbb6a1d0a41006b0cb2a1d50a4100dd76d950a4100dcfa9950a4100dc6a1950a4100dbc5d3dd950a4100db45ca9d950a410058b2e60ca41003eb2e9cca41009afaa5cca4100bebea1cca4100be3aa1cca4100bdb6a1cca4100bd32a1cca4100bcaa1d4ca41005829d94ca4100bbaa1d0ca41005b69d90ca4100cd44e9d950ca4100ba3ea1d064100b9aa1d0c64100cbc4d1d950c641002fbb2e886410048b2e60864100af7fa9c864100aeff29c864100ae7b29c864100adf729c864100ad42cb2e9c864100bf3fa1c864100bebb61c864100be3f21c864100bdbb21c864100bd3721c864100bcb2e1c864100bc0aa3ea1c864100bb8a9baa1c864100bb0a936a1c864100ba8a8b2a1c864100a82a1d08641003fe9d908641009f3ea1d0241002f32e608241009dffa9c8241009d7f29c8241009cfb29c8241009c7729c8241009bc1b32e9c824100adbfa1c824100ad3b61c824100acbb21c824100ac3721c824100abb2e1c824100ab0993ea1c824100aa898baa1c824100aa09836a1c824100a988fb2a1c8241008f2a1d08241002ee9d90824100a8c2a1d9508241008daa1cc8241008d2a1d04241008caa1cc424100ccba210904027622ea8721090401ae0fedcb8040 0x61ca906c1011aa1d6886c100ae1d96886c10119a1d2886c1011921ce886c100badd8e886c101295d28c86810128d960c86810129cab1951c86c100aa994dc86c100ae590dc86c100a9995d0c68100a9195d0868100aed8dd08681011d4a8195cc8681011ccabd91cc8681011d21cb282c1010a69cb082c1010ba18a902c1009d9d96882c1010921d2882c1011a908a1ca842c1009c194dd02c100a9d8c5d02c10119c9b1951c82c1009a994dc82c1009e590dc82c1009dd905c82c1009f58c5c82c1009cd90dc42c10098195d0c281008f995cc4281008f195c84281009cd8dc84281008a3fb7262410099bfa9d524100993fa1d52410098bb61d524100980f83ea1d5241008f8efbaa1d5241008f0ef36a1d524101097b61952410108fea19524101087aa19524100fff6a19524100ff488be9d9524100fec883a9d95241007c32e610e4100eb3ea1d0e4100eabaa1d0e4100ea36a1d0e410089b69d50e4100890e92a1d50e4100fb76d950e4100faea1950e4100fa47bbdd950e4100f9c7b29d950e4100de7fb69ca4100ddffb29ca4100dd7f729ca4100dcfb729ca4100dc7b6e9ca4100dbc5b3f2e9ca4100db45abb2e9ca4100ed3fb61ca4100ecbfb21ca4100ec3b721ca4100ebbf6e1ca4100eb3b6e1ca4100eabb2e1ca4100ea0d83faa1ca4100e98cfbf6a1ca4100e90cf3f2a1ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4037a3ff975ba4b0403785e8965ba4b0403765e6865ba4b04008e8403735e33e8765ba4b04026196ba84a04023f95ba84a04023d5bd65ba84a0405bb65ba74a0405b965b874a0405b73bc765a84b0405b5865a74b0405255b3659874a0403a6c98da3b0403a298dc43a0403a4b98ca3b0405ab654ca3b040520b9ca43a0404feb7ca43a0404fc97ca43a0404fab6ca43a0404f896ca43a0404f6b5ca43a0404f465ca43a04057b654ba3b04032995ba43a04032765ba43a040575654a73b040528875a43b040376765a43b04056f654983b0404bf659873a0404bd549873a040569654873b0404fbca7ed2b040562d87ea2b040560c87ea2b04053e4f6a87e42b04053c87ea42a04053ab87dc2b040330c98da2b040536c87da2b040537654da2b04053287dca2a04053087dba2a04052e87da52a04052c87dc42a040324b98ca2b040528b87ca2b040529654ca2b0405244bca87c72b040522b87c32b04047ab7ca42a04047897ca42a0404764fc87ca42a04047496ca42a04047295ca42a04047065ca42a0404f7654ba2b0402a593ba42a0402a363ba42a0404a6875a42b04032d763a42b0404a2874a32b0404eb654982b0402ee653742b0404e72ec654732b0402fb643732b0404e0872dc1b0404be872ca1b0404bc872c71b04043465ca41a0404b8872ba1b04026963ba41a0404b446c 0x404f3db9ec8b0404efdc9ea8b0404efdb9ea8b0404edcb9ea8b0404ebb9edc8a0404e5d9ecb8a0404e7b9eda8a0404e1d9eca8a0404e3b9eca8a0404e1b9dca8a0400f5dbec76a0400f3d9ec76a0406a1dce876a04067fdbe876a04067dcbe876a04067bd9e876a0400e9b9dc76a040677b9d876a040675b9c876a0404a998dca5a0404abb98c75b040667a87fe4b0400edcb7fa4b0400ebcb7ea4b040661a87ea4b0404bf875ea4b0406a8c65ea4b0406a6865ea4b0405fbd6eca4a0405f9d5eca4a0405f7b5eca4a04067eb65dc4b040631a87da4b0404afc75da4b0404ad975da4b0404ab875da4b040674b65da4b040672965da4b040670475765da4b0404a3975d84b0405e3b8dca4a0405e143d98dca4a0405bfb7dca4a0405bd87dca4a0405bbb6dca4a0405b9a6dca4a0405b796dca4a0405b586dca4a0405b347276dca4a0405b1b5dca4a0405afa5dca4a0405ad95dca4a0405ab85dca4a0405a963265dca4a0405a7427b98ca4b0405a5b97ca4b0405a3b87ca4b0405a15bfa87ca4b04057fb96ca4b04057db86ca4b04057bb95ca4b040579b85ca4b04057743576dd7292c1015d50ce5d7292c1015cd0c61d7292c1015c57ead97292c1015bd7e2597292c1015b57da197292c1015ad7d0fe5d97292c1017cad97212c1017c19729d281017b99721d28100df0f8e616e92c1) (cond (Nat.blt j 7) 0x1c73ea2b0610e886c1fea210907b7288641676953ca2b0401b97605b753806e5c1c06d50382b42a4fe83d5350cc8029cc841edca3290440fdc658047fc6f08b59951c4565c743a041f005b23e948c2c90a806b1b05330a43f50f034e3ccb465a0dcea76a04f811b08d99898cbfa90ca4146fb5c643a0771ba92c101383fa9cca4133d95ca73a049006b0a0631a806152b0640600e800dc72505cac0201846983f7256015a73be5286724f03a206200b9654041802e594e010b96518041d8cd4bfcf9c2e54c20143695c873a04056b63452256f00dc985041f0f8d3a5294db42f801d8804132eb9c875a042e5882010b9540807b7258a4124325946010c9653804bd0ba90b2d721ce812235f90b5310804a90fc96dad721d281431720b042d50c601013f45bd2f0d81ca401d480c10b65208056e13c84dc6d196610a816b03ebea8420907aa108641517420a04b902d944201005b55ace883f71da014eb0fdc918043f725a011660fb9658044d4296e729da816e83a923d375edc721907b71c82410fdc868057d058d0897e1690ba0c8bb7288241edc21090619328ac100c921104259082010964218043ee48601007420307a9084241b9c742a0771fa92c101487727fa2c1013f7b67ea2c1013fee7fb6281013f6e7fb2281013eee7f72281013d767faa281013dee7faa281013c767f2a281 0x13ee5b65723ac126539420a04ccf253a8ac10a40ac019b99dc9d92bc58003fb714100cba71042e9d0e016a06ee0730075433056283e82f01d44c020b15406314aa13f06f77f00a843304b8cad5afcdadfe96b7b21d0a41fea7429057f819bb7210a410730770b93ec536420a04182b964c82b07b7208241018c58a59d9b905d43c8cb88c4029d95414bf66d1829c03a90941fea421904ae41cc2594c60107a753a21b0405fd62316f00c87430402e615c16231f95f50650f8dbfec8a045a03f6e5601018fd6ad1dc4a03725960162947c6836e596010a50e40b96508042984a449c4d4e0f9643fb6d60143f303c446999cf8ed71d0e8171aa1e3347d4ca571d0e810630615a3377011c14125547adad938850b20984318042bfb210ca41466b5dc84a0406b24be46c404851109b5ca74a042add0e886c12b24fc0663be019fc94b94fb4eb1c85801ff4340b9543805ab4d292e7b1d0ca41b5dc74a0402d50d010a667a4b4113d939a5721d281c9ea76a04f00d9cda4280ba743109065b29d281007d58990f8032e58810f20fecb5804db03fb1da01007643104029d0c8162d3a93630dc7438042e590e0172ac87ea4b0725ba92c15ac0fec95807723a92c1259a4bd71d3a8ac14f211590e338342e54c60195c843a04043a210a04150842012a55328ac10002e54c81b5dc73a06d7210e81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x522354e006285c883a3a90c4241b9ca86a0401d484c106416406317b1af17906521080406b867e4ee5f28ec16c06b06ae0b66b82ae6aa12e53f636ffaa2811b900ec985043fb212010b506000c874104afbb71d0a411791f901dac4a1bf4600a432505abcfa9de831b36752a506f0974218045d868c2b003e87782a16fa7fb7687a6ea84329048912d5b1a117543113701db1aac9fdfe41f0310268cf85d05cc4d82c46bd8896f8db94d04ed1e10c04f468093b2282bc68c029fe03fa90e0100ea84105aa1bbcad83fb21a0124b1330f00fb9538046a97f56e5284da4186a6eb1633d4dc842810b9520807f908424117800fe84504eac5e818402e12fe72653e320dcfea9a059900528071dcfea8a059b80730271539842a0540632720fb9738042e5cc60117e13a13b317420a054dd0868106531080406ae060a99d89a81942a5b8df91cc52ed3bc6806918e83fb2da0127f0602a10fec9680437258e013ce0f20642f42f2659843a05bf54556639842a0402a1084106afea4209041a863bb2550a410bb315420a043882d8c42013bf3f3639741a0450138c5d18b8025d4c01537420a07b25d0a4134f3fc3ba1340bc3620b4012fc5c09c8037259016296b2c95ea4b0725fa92c10dc953805965d0e810097432042d94c2016f20b653180437194e010dc9438054e5d0281539742a054e5d0681 0x42e401d0c4017bd09cb83854e57fdecc400d97b21cca417b1517320a04037a2849c4a1e9dadc40e67cd90ce802e595810954208048857bc03777a42196dd0e8195b743a0402e1d0c17387e500cb874057f003b2e1410690b412500dc43f83fddf9de0cfc2acd6ae66a0b312312431bb5636decb7429044b1d00b743205de0717c0e360376e273066874ea2b0529468c063b421a058edd0681cb4ea2b051f45fc05e006073f72d0629d0dbb2d50a415ff76b47b53b741a040326272062986bc036532973d06391db0ccc1fc02e5d5810f10f27712001d908417c63232f906294255086010097424042e590a0126c42562b1640972108047d007366b1322007542305d90cac1ddce9ae43fb2e6013380f82480ba4218042dd086010a34a10054212049bdcf8258c42010b7521807b21d4a410aa6e60a80790002594d017a14dcec827226a93b742a058edd0a817b973100ecb65048d49b4ed82d7e9084241dcfe86a07a1fe92c10027b43fc0e80706bd2f55f87320690018a31e14213f13fd6bc72b06fcbea86a072fa9da81865a42b052f3fa9d024120029d4901521740b04072c7787be5f84e03a823d4e8062a5ca8cea7532906e729d68167f2ff0965308042f825948601741a86d9f3ec2330a5dcfa86a04072c060b5de94915804ddafcacc1a95440290c8c1fdca32904839c9061e15f04b8) (cond (Nat.blt j 11) 0x1701b1d061ac8bd8a4ae86d17fde81e7fd1f000edca505a4d1890f1ecd0c12062ab73a1d68100eda730492f9b9da76a05eb10dc183d4e77296e563375e2ee0db64380436d8c60112d9328ac12761ff78029c84c156d5270c010809531080405fe2af1a94285f47751e81aa10ac4306691be85f1617b1ac150a818344e07226be316420a04523c0018644260b96318057c5dc88c959c8d12a45f549d8a531a900dcb50050988e54814d908681065c85dbfb20864100183f55ba52e548c8b81869060bc9cd0a5295df88c0ba8021f881961259297d8a9c68418381fc420060a8b5ec7ea7e40bc1792272e9061c831612bd4dba0259482012390175ea76b24721fa1388b537410a059ac021d04c14ecfe87419049fec8419047b494722b928ea5ed92a05c45c87b07900064b5eec193a00edca305100feca5057b49f85e0182f1f33f75e376400fec8505f80196351fa87f8015040812befea41090418664be0b80b1245b4713547c16c1230fa064ed7e08165edcfa8b043fb6e6012b10db653804e81eb52e41dc4894c5c82c146800a7203048e405e42ab1bfa1d0a410a20f316501f80fc219690ec10dc65180773aa1a8101df4e9418201345aa1bd0a754c4a0060c1fd9bc002550d013ef4001d085813630b56ff06837fecb740904ae13ec8dc787a90c82414e6096510805edc014c400136d0a4 0x10019e642b46726e07900eda43042c83882cd9fccc01873065d018e11245615ab12d2f8062dc39cac4025944810d9651806e5b692c1d96ea4b04372546010ed9518049abea10ca41a843209042bc2c019e576dce810db75180545d0c2810e1843a20b06dcf28ac12e6010e0186b209061941966062cdcc54cc18e3062a5e8d40076211040210c94196c842a0656e10e810b9621805fcccfc04320ae66100cb87605f85d23800cb84305d060f761fa92c107d07b07c064f44b87ac9e43f036594e0133a338060ad5066c8183331c9c2246c8cb92cc4843fc042d1a6062d05a43ee4ee10a816fd6f1842a10b041f0cc7b728424107c0fed93806dcb286c1464f6dca8101dc6a108424112c65c842a044900065e81fd8c9ecc1c4183016c76066a07a0743230751a73250763ed0608820ec1770774be0782b000182f064c018b563b841a04553463ba21a0419fb6e88241841a20b0403fd06907906a2334b8b74ca2b048a436dd0e0176623014600ef81867061b599d6cccd1a841ac36dd4e0106bdb7ea4b04be81acf89fdc39dcd5bc45b0894385d8c863b721a0549b6dfa8ac122b01fd8ee41841c41898b8afc6e5891e9418c03b721c17783ba061bc8cd0dc1861159856b56ad1956a419401d94c410975318048f0bf0190bd0194ef1fc538c6b06b45907fc59889c2ed4858edd468101fc41967)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x48998e6086815be15eb818b433c069b90003e84a83edb9cde11e8037258810fed968052a01828460060c11c818b9066e87ec8b0b825d328ac1ed97429051817b4cdc365d4601060cc1c0dd41bc432c3f90018b55bb1246b731290182416343c0f40f56e13724741f6066d9bd568418bd7a753f0699ccd421f72282bc06f43e5eb06e060c8cacdd1bdc30018b45fc6f4062b10ec19b521bd83fb6da01372060c036e54e0143b0974308048b01ac7bae7210e81319740a0436e4c6010088888c02d94d010e60f31f40a2639841a040061f819f40f96ac060b43ac2a83a43a9ad8d9c18aa27d0af2610a9601bca90fc41b019976e40f40ee37d0fed7680437190e01066df717a92c114a9c1908420108abc2c96e1898a23f01fb0032e88c11d5909e8183b3a10af0e90ad3790018770609818a36bd0e77b30e20f20e36af36023a066909d9f856d472e127923b5b936223d0b610b2aa2ee2abb5d743a075d3a8ac10019ea96c843a04a902c4ba82bd7de59328ac10e62fe011c018710679c1820061f5adc385eb42f03b02f5aa4ce88d1907e0600612700648c193d37c37a060c0388dc82988063842adbdc18a51196e10e81060cedb210e810a50a85f30a60e32fb00187a065eea10c42410974318056ba5d2e8ac10eb06c411011a50b41876065dd60f506eedb742904bd49f8d3c9f0e5ab0e9 0x14e706f72a062ac187f4e1064a01a29065d8cc4526a27b5f60bd0e60be4b106698196a16c0f7062942e5d460132f06f63f3e67c92e1075b5d973a051a65cf20ac137b17e0018ef486ec5cdc9818a72fe1290b207b4f3061cc6c92ac58c591cc0f8538c9941ac187b4bd064901a25065a8e4ad062842e5d4a0124f8801d4c841508f07065f8197a322265fa84219045941a43fb6ce0106ed97ea4b0518acf65ca8127326a22d0e7972ca1b0439c04b50b975380418390b97218065f210a810e823523626f23443cfa84209041984f00064f4ed09c47f58e5d0a81268065065c819343b5060d03941ae57210a814382c18c01d48441138063f1a800062f83e0284589bd41a938818621a10f3063cc021d50414bd009865005a8c19b31301316fd3ae4b0232061d0186800743260418207bc72a13406838be65cf28ac1615e4025d0c012610b97438056e41933b97ca2b04bb069c182a2f40b95218058e5c8681dc8ea2b041a40254c841b93c82b0433a6550aadb5d0e8123c22e22d014118539721a0452211001326e50619818e36fd1277f32bd0e8071692c818321711221236ef067917a4f24542644e881860491b08dc1b08f836e50e012e91ff4d5319420a053b94ca2b058a0d8000689818bf5e500a821305fb92b4182d4650fd12d0fe6ea37b47d1ff060d51dc19bf2344c8948998e5d4681) (cond (Nat.blt j 15) 0x50115a89f8acca0702463fb0aa155c0197a27f2a044ba423653645ea33c014b819f51aa73d062f82c94a818aa4e217a17b7673f84fa27c066a5136d2aa20193b17c1e9068f099dcccaecaf002a5d1c100a94330559cd27b2b01c1b433f80a700dcb60055b0197627b2bf0634f50a407a00197d4be0a60aa26f33fa10824108ed8cfd9f98f02a0ac49cc05e306a335071061cc0081a02ad48c18a34bb1a3175066881934068d4a260209d8197a7361e2062dc5cc5d1d80fc4b1780697f86e076e060907a41aab2ae23a2223bc2a606a5f0002a948818a24ba1a2174066841933068d0923f1c9d45c85cdcfcfc018aa365565735062d84e12f018b026d3f21819ef0a1285dffb72124107b060e82e5c82016579c6feda429041d08420150016d17d16e73a3eb0629539c2953f4187d4b7512d45bc197c064b81a2f108ebfa10ca4126f33f4ec26e72f062c13a9584a8c196b2702b4fe84219049a1d981d45c0cd41e01b80069d45e9cb42893e8187a1b94b216a16b7373e84ea26c062b818a24e4064ac1a2c1300b93256446310d5212d0eaffb728a410629d01723e907e07846d00212e0b70a04f8061e12c05e1cac18ac1681697353e6062813881929068a8197726b57327c0be0bf3306314b216d63f2630629833e807746c37f0e21a20e36cea40584b42d81fd3dc18774af1671771687343e5 (cond (Nat.blt j 16) 0x434654a1360421b5d873a050d05a8033c1e90d200b874104192a17f62f13a46818096b842a045843658860100db952051c03fb6560100197d062063fa1d328ac1537065d01af3634186ec7ac6f01a7d06788197607b56d53d873ca2b0418ec066b549819223c9b4ca8ee0584b9cadc6d9ec86a04afc3067d0aa59c059191631bf16520036e4c811610019725397403b720c13b4b9dc86a0419765670639d48418fd063dd4c41aed32862e1e5069dc18b416523a270c87fa4b07b1fe92c1267106e76e3a92c146265b842a046e00065ad4c911fb7f21a811c3b594e0165dc42a040066cd2063b94a0196506b918946b06f06b5de4196d069b81aa053c062f13d1480f52a068a4b067a418ab2670a324713c2312a500fa845042ed0ac2e8cedcfa4b04fe1087282c195dc42a043b654e01013b819673018e8286986d869ddcc2610860126c1d3bc60638c2d109400042105049fca80a8401548019ff532062c93a86886c868ddbd081488a908063913f8193b0658c62a606e4ec063810882c7fb728641fedca09045842ca0b049f09ec9f4052e062b93985f86b85fddacff13f8a804063813e81937064fc0321d141068fcaccad02ccaa89e8197c2a1842ca1b0449849c052f067d81aa317b1ab17c7683f97342bc2bd0c193c068f419aa73e17d0b352b4fb062ac9f4aad38c7a9226836e 0x47a4abd5f88e4197a5b00a106794798006cf019ad0096536048e508c3067acb8ce816c8cf48add4e882c123707b37623337c2ac2356ee1019e22365ad001a337216bd061ad8bc7f7b69d0a413741f606695d988cd88b6fa9da811f7001a3a00965320440cff40067a81aeb3f11a47201a323e0189d8bc197c465001b321f43f34724e322d0c197b0db95180518c5d9bac05b906798994699893fb2dd2411e1073065b15c019364aa5b6068068ec19ef17c7656fbfdc2109050c6882c1b73c21b05d80006ccc298196257c067a419e10a406b2202302217ed068bc19872720656af06895619be51988d419eb3ff17017122c5705b25a23f3069a41974064c81a06855b05d419684257720e8106e0662252390a0fa43209060cb282c1432ca0b041cc19f35e5016bc19a7067881a2a066f0284193d07f843ca2b05f40181aa41a39063e45e0cf419ff22b067f4db4032dd1c15756720641f92291fa7e606aecda1086842c11a827d4631a306eecbfa4b04194e07806e46506f660064b43b65960100c4325043b61d60196dc42a065f710e81174067b52b9910196623295b873a052e58fbb7f2e28100193d00cb985055894e83b6e5601064d7b6fea2c1015ecbb818fb533001afd1019bd4401d8c8416e6067a819b43e896b843a055e95a94063e87b94d17064c0057bb73ca1b061cf286c1))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x4010c40817ab6a1065bc9f4196b0076311052d1058c8281265963ca2b04006dec1a371cf060a50f1fcc18af4ee06ac41aa306a84fa0196f06085d852b51bddb50f4ca2d5328ec1964ca3b042d5042010b96418041965007641104006bcc90098652058b97e41b2b7ec062a0021d0cc1065e01bb6069edf9dfc59c43901a31061d58cdcdfb728c241435fedca390610a8c2c16f00974208051eb2e5d0e4147a06685fb938c5c8042e00fdca5049841a70068881b23271262060b92fc39c19a36ba5bd0e5068a819fa0624a242b0f931da9ca081c1b355f15e1065c4d8d6d46fda432904407637416700c8433056a51d5ce3b710ca41065f11d54e12f85b4006da169499819fe06bfc5c95845b12f4197b16d5a71a737970cec006d9c1b305ec065b16c1690994e858ac1c85c56e81ab916b4bc065e85b05c1698de05bcce8006d98384197d6b471094029084c122747b2630f223a26a23b0609d2e019fb3b2111d90e10e4ed0ecd2a9cb5cc5ccd2ebb61d0a413b409dc9822c63001191ddc1d5c8405eb06d882f419795b30688184784213c19f86fe2242606b000a4203043b803728941067b8ea02808d49948d9fb8dd8ddc1a641fb2c6152813c48ec372820891472c0b843180419ff0a35e6065f019665a0001b3e23c065d56bc19ec06bd419ee2e63a35e55b522e23b065976fb21a81 0x41b32066c0196c062c9fd818cb993b1bc81af82e5729d281b6ca74a051f41a00190c841111e5eddd7fb2b5ec9632907aa58ca414383b5001a3946eea96429050d8ecc04674ec4e94eb001cc1ec18752e243706c941b6906d06fe034b94ba4bb15ee41b290669c1963063c5fb5ebd38dba41aefea74329050f91953a939d3a4006c8d2995e95d93dc1bbe061fc18818e5060dd3e049b73fa9e815d8ed1e81aa44a277e001be306f5364302be06c850cc1b6506917a077061c52d53d12d94c14a018c18fb43f3819b70649c193306bdc1af195d874a0418418f40fb0b543080767a9da81b3d962a04800a720704346a46251d0e842c123d76901fb10d88428100a71010658b286c1239001bb82b6743a20b05f850ed18c042606ce16063b81892a9ea139d3ed094ac41af4717cc1a8186477c7ec21f0984108050b52dd400a743504186e6bced87329050a51c41a7b42c84ca21a04150c42014e7731a20b0406cff9f94aa81aed3ff06cc5506f8001d084c13818e64bf4f34a1069c803fb6d011b106bfd8803fad96015e9060060e8a43096c874a04029d0cc1741a20b041ba24714bf3f51e2743ca2b0418600b6421806db71d281b6ec84a0771fa8ac10a04623f83fd010bcd76d7af4a7064e6d761d281001ba1068f5188d47577346332e47306f881ab706aa41aa7065d4825d9ca2c2e550601) (cond (Nat.blt j 20) 0x401d0c9410b7065e01c21cb74329041f41b7f5792ee843ba2b052d8182c4bb06be94815eb2dfa8ac12f557c5bc96db74a048f800ac00a2105042bd2dc2b800f10aab87ca3b05df81b245724fb0ad4b50ac001bb906af41a38070ec029d904106fbd3ec1b7632f063a0192800cba63043b4394a0730686c1c7c06dbc1b6106cfc1b3b06ce41a2d062fc18b77ff56b06bdc1aa257fa9d0e4121f00cba3307b6e8c2416c03728d414f77f70609c1af933f06bd5ed4d91af1583b70c8241068ec395df02e108601069c3b6e10e41001baf070c41ac18b70fb4f2326062fc3942f418158c1aac0098656042615060106dacddc3655060151ed0036595014ef06e3ba483fb65201854ba3b05bf6536d8e81069d41a77b64ca3b0436d90601060d1906882c10678d4f52b63ca2b0419f20aa001c256ae069b818ab2fb3f10fea868043fa9da01371068f018a506b8dfd5397b2dcca413af954b73b061d328ec1181ae410006d8419bf065ec18e1061dc187106095f94bd41ae35310985408041a790699cdb0665f83a9d0424106c97b6e8ca41095410806552e8ec101a8819b9061c41c2a536062ec197542f85ba74a0656e9d28167406988ca418b777d0648652e1ce810fb06bd8192e0954318053e0ae5ef42e994e01421063bb73fa9a81001a614e44e600b9652050fdf8c1a3e566063ec01d0c9c1 0x419e306c0ea18489a3a55fa0ad0ec5370fd96580419ae067914ae5b71d2813f506d942590c6015e752556b12192e8ac106ac9fb41ae8651813d80070a01aa7733072a84f81c01a019be0e456b06f98dfc1938065e01c84d81ec2e42b17fcdb01a7eedba219041bbd18206bc8ab96ec5d419bb01cc41a7c06ef16953ba2b041ca2067ffb2dc8641edb721905881d1f4001c2206a841a7806ed04e01a82fc19b8066f02f95941be0379064c8197206c1300750b30a65f90d954380402550c810954308041d49d8394c87b6e84241060b01832b9c874a05ccc1b2506bb2db21d28193b642a0440064213041a20185982f64f6d8a812fc014c025084201065e458c2e8ce01b82fe536d8a81b62ca1b04012a7019aa06ce82c53066b8183c0e908ef81f0df028819760ee4f953d5ac33a7ba060f928c006fcc1a721296d20e8066a42bd4d81bb136a0648c1963744841982901dd7a8796b874a0656e1d2815ae06af036e542011621aa6275a4009650204ad86a8182b0669c18a753052f06ca436590e0177a5a81ad01be01bab0a91235490745303fc0668c1b33070b001d0c8c13019a6481aeb069d5bd41b7a0629070e6402e818a284b731a0612e8c681fea3109076dfa8ec106995db74a0579068806f13819a05290fc743a32b04fd0b069b9bb81b73061f4032e1c41064803721960106b881c60)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1061ccf841b20001ae3071905c82dc5e819b40ae065d0eec1c225a71200f50e860406ae81bfc067f826150e012c2068a4eed2c5506bf81a39001b6506d99db419724fa59694ee45e05c03f83cc95f606cb43b8206ae01bfa067f01901881bf477606cc43dcd1ae40e8cd944a818ee06a063901b8d900071841ae00738c1b6576c065c53e555a43b817716f0fd0f2217d41b2c0ed77506cc03da5ae9d281281bfe066c02a82cc39018a81350b40e842a2018684461418ee0bbdbea86a046adde56b41b7195ba73a061929cec10629ce8d45e2001b3f06d81d9c1c3c06aec1cbe57f3b3065b01bfa066b02985c85a82bc3e03b438104f40d7c01b270e8062903902c043439c1b29184c509818640b177006cac3c473bc069e81a685f4246a0a2cdf42dc2cc18a80ea067d8c06ef81aaa0b51620b9001b3e06cfdd981c3b06ae81cbd57e3b2065ac1bf9066ac2945c45a42b83dc3b02fcf4f300a7645057b81b250e6062883882ba1729d281283901b26b8ca76a04029d090112c421060fc2b1dac1b2600a7545041b7e06dc036e192010638c18a1065d4ed41a610e35eddbea75a0468367a9d681067b436d506010a906ed152e1ce810aa069fc2b84dc03a847e0af0fec858041aea769069a41b418bd86ca74a041b76001c2d06ab1ca03a55c01beb3a4064f4197d07716313b0a00be0b1624075 0x10bb13c068c06b431642310b622d470134068998afb73ddac13eb534063bc05b23ee063c01934176001b2206d9137c6c4180193f5721b50ef27b2b21b9073f819bf126063ec1d28fedc729041d35064abfb718a411762888c3dcda403b6614166500edb94043655020100db9530418f1066d5ac002e59401068983b6d96017ffb6d873a06db61d28106fbc5d4680cd0f8d69c1929063945ac0071e019200eb063803b026ab5ec5ee5f6063b08d9ff01c2217306e4645a612e063905fc5a8f881928001d2a16c2220edb948042070801bf80ff0ee46006d8c187e060e88d048c006bd01d2816a32a068bc2a85c08cc1ad8c84ac206d06bf818390a51fc43f123060ed7e9490eec18bf001bae0dc86480418bf863ca2b045901bbe06488006bc1df01c7117f0e43418b90e53868c69c192d06c825d328ec1072b6dd328ec10bb27e324267065fcf996c848070f20639c1d2206ed45903070c7b6fe9ec16331fa1f006cb42c4183262b06db41b3b06bdc3981981bf806ea02bc18ba56400193f62106ce03fa7432904606fd83d03d4077652377f0f706ce83cd0d448018f9067ac39bb6fddac101dd16b0f80197917f1770fa1418b1181925538edcfeab0419ac0a506c8d9fcf901b33070a81aa8065801e01cfb06eb8581df83c04f41b37fa741090418f56240fc06ebc38bea190a41200088f01a61) (cond (Nat.blt j 24) 0x400608d69c1ba37bd001da57ea7b80074321044bcaa41c6a065b81924076b41c72071b802dd0d010d65108041d3100964340403594d0177d7a53e63be4a72a33e4001ac1c3906ad41dbc0819697c1c376419f9001a819fc481ce2068c11081b3a06a9019a2061e05f00069067ed1073841a2f401d28070dc7074ddcb059c372a1601854a73b041a77ca73209050445ec1bbd0c1ceccb87329041b2d061cc197d1770019019f6301d236f3481828072f01a2a12c070c802950481074c5c985845e01bba181aa7071bc2e49556e83f6e520146917894b863a0521734019791f1863dc2b041964fedc209040c864109072e19064116e305cb6ff2a2815b20019ec0dca768041cf80709c1c2b39dd01d250dca65804183c069a3f29cca41eca7329040329ccc186ba74a0476e30dca86805fdc3b6196010db865807b7f2a281dbeca8a050d800739c1afe069a09001ce87e9067fc1a21064b4192b062fc029904810eb65180402d944810b54218041cf5ebfca6a043fad4601720001a7006fe81834060d8031cc4c11370ed00c431004193c00c86470403190481001cab1e11b90fe068064067bc19c18f30ff241b664270668deb06066c7ea150e411b73aa168142e0dc54180418fc54c873a041a3101ec41886f018c406d85088197e074e45ec6d0196257517e6637a706b9838d62b5066d81c30 (cond (Nat.blt j 25) 0x4fadff45d14064a1cd55001c75061b01bec0a7865a21b041ae0060edffc03594c8100dca84041bfb064765071f0182362a06ffdf8c2066c1c8119d4f19bcc9cc916952f8ca4c95d9d2f4006d8d7f0bf3f21d0a410d542180568bfb2886413257a90fed538040071f819a206e7f145fdc1c76071f120635090618d34b4541be306a81606fd4182d077a41c7a071a95b080d6521804f0d65318040150c481101d727fc06e9dfe81d6c73c07b06fd83729d60106fac1ab47b95fe06ea825aa5203f82f37ef5e91c6727017fc1d6e071dc182e6f543c5316642fc2f957a24bf8be9cf12c807f1741c78065f01a1facb30d38f069e9006fbc1827071d145c84281071d4183c06ef01d7740182c0ed6518041de5071a8186e2276a83f92a02f52a4101d8186c06ac18b53f1fac5883f654e01063d5c8bf2884241001d60069e41a7706187b7f29a810db6518052ab6fb29a81001c6f065cdf7e200a5410040299448100da65505f943f59460100fda64041a6c00dca86041be0075a403299541341cae065b8014c40810c1d34074c81b69069b41a6b7e8060d41bfa070ec1bc1c01a3d1be072073b5ec84a040076e81c690718c194183b102070e4183d6263e90f87b0001c62064a865329041c7b076e01c67a86432905c8c1bb30dca84804182606e981ab37e006ef1e8023e43e526f7ac3f50f43bd 0x14f1001af81207af063999e81e3d27f0ee06b067c82d81c41cee0be077b9f8c7f81ce05740618d6067981a43a07a01dbf076f4f201ce400a643206e1b1d2c1060d43b803b6990168323300dba73041ab806ac148c0071c19c8cc0186c0ed76206ac7b2190a41670001db8074b419ef0064323042949d0422e66f32d081cee068c81be006ec01c610be004ec86329045b19b03a01aac001d6f06ecc1a2f073af2e18ca4116a95b864a041abb66a001db1074981c6922706ec01ab206ac03fb2e20177806a9ccd9f98c8c3590860100ed864048bc036190c1fed6329041cb100d86330419e2073889a01a260018a00eb078a09a94fc182e6ad062c41cad060a003b5d901066f02801cfe072e02a01db87ad1e87f96b706fa01ded141df1101c73071841bfd1b51ff66aea743190419bf074dc1cad16b7300608803b6590116776f73f1b46b200183e140077c41abe6a806f9002e989415390e5774062ad8fc1ca7401c2a07b073e41cb30a3076cdea1ac81c2e17f062945f8036ea10163b2f9070f5cac2a82d9f077952c42b07c81b265a5072a12bdab9ca018fa2b4001be10779819317bb288424100ca21305db0b80c9818fdedfca7a043b6e1601075fbb6ff2ac10dba748040072907070841839071d82a9dad0ec01948581060881c770d6530804186d06b8835ab06fb42077dc18a02392b252e)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1061e01a330748400f2075c01b6806df81dc1d20065e06f83b6e1a01001ca9063bc4e81a2c0f00ab06284b0fed658043b594201069e8eb08068c87063f81cfa00ed654043b550e010a1071ec1e3b13f00edc65041d691260b0078d953728a810fc06f06ac01e3b066881da03683667a3072a7f2dc824133f169001f41c77062bc1df706194de41df13600fa123067e02b4007c071d818ae0bf7e0075943841cf72f94e25b72b0079b0ea07e819e1061901d3733f5631223640ac07298de55c8d89fe8187e363001cf813007b071d418ad7bf071bc2f92bc1a220e60a10065211041d63061b01cf50660741c1df406dbc18626a3077b82f8cf43ddaa419f506db41d6f074d558418720d95218044068a1de12fd6d12b82060ecdb81c777f97f7061eded4d80dcc012d077c81dec0f506aa41d7995b842a041ca167f33f37b36d001c29077c01dea372874ba2b042941a41c7306b0fc531004a43dc1d1ee019fb0bf073dc39c1df77ec227079981ceb063bcaa1a8ca079a81b3506cc43c47c42067fc984186c458001de707906d067f019fa073d83981df67eb226073b020f8061ec3d5706f98186b53a2604f8737001aff073ac1de60721ef7b6076f0192e17692c13002e19401081ae10f717023b06efc6994ddcd13d40073906077c14ac4d3fb590a410a0060e03590c60106eea56d90e81730 0x1069bcac5ea4bd418bc064cc18b806accef81cee6f5075bdfdb2a18ca416f20ba8648072e58ca41c864329043658c6013bd001b6b3018e2064e41cee07ac0bc85cc1a651290769c48c1bad0759c1d35077a41b39078b8192f0dba8480419e406d901c62078ac5ec2d468818a72f82b2141a682aa2ee064b01aac3a7060bd59b2a58ca4124df658f70ac196dc73a044c510018a3073a418b5074b81d320700b643180403219141078e1dec3a4032a5941dbfca6a04efbb7f2a681068f4dd54e418a20697216e03b6005a01a3a0fe0b9075f03e01877062bdfdc2cc4d9940ef116a9068f01aaa601a625c1d2a064b9b88b068b82c44c08c01e27078941afe7f3374062846139070804c84074b07a5ddd4e15e8227e13506e138001b29077841b2500db87304de04d81a40068ec9f5b941b41cee37784ba73a041b22001a350f9075dc58c18aa50b3b7301aa54c2d01a3d4819296a4181a2912b06be5fb8dbc187c7aa2a3078882b84c42b08ac1ca8079a05b03f1fc83cc1d31121078c41826261062a03b614601131061f41d26068e09e8af81a81cb9277070801b72069f2169cc681074dc48a1b71ce81122731c20b040072a44f81a300f40af06294f18706a80ec8e068e0d064904b1fb41c3c079845169071fcda819a40668818770b9a21c20b05e902803fcdc82125077f0192127312c275) (cond (Nat.blt j 29) 0x16a36b80b6521805fe9bb3610842416e306f97f61d0a41874da2b04700fd98507fb688641feda209051cc1aa85ea0639d3d83f658e0100d065cc193706cc018e10eda86807fb69524146ffeda409041a23068c41a630b72108058e5486902c1008101d74079f4197c065f99cdedc01c1920008064d40281bab00d064e43b71da0100b072d00281cb7009072ec0201cbe007074840181d2c005074c40101d3b003077b80081def006a018ef241c34060dc3cc1ced0709855af081d643fc064acfec01a7201c33060d843bc5ae0f2073b01a610729c1de906fac5d41de706ffc1be513316f079981bf92bd178233073a05d81a3d0638bfb704241075a8031c40c106b840141ca4077981be81a4070c018330738c1933078dc7b01de406ff02075801be216c0798c1bf82b9176073ec1ced070a001a3101c2f0ee073a01920074f41a3b0708c5c41ca30778c18ea064d819260659c4bc1cb6672079883a81c270f8753a10b041cebfeca109045cc01a00639c1d60069c84d99078ec1e39077d81c7006dd018ef074841d62065981b64073ece068207075902881fd5079b1ebd6136fb2a681b9dca6a05be9df418bd069c8b8c0064e5bdd690193536d23a5a5d9eca6a041a703e156c95d643a04006dc81dae063a41eb72f9078cc1df006db81cfb06cf818e1062d6ec84a042a8ae4193f071a41e34 0x107995fb41cb94f87394d6d84185001d41d828c1d01e82801e41cc1eeb561078a9d85b941829067c019ab78607dc41d2a072d01cb006bb01c78079901b81879feda419041ab7075801930064a9fad8072ddcb93d81974453c6cf25ca81736972da1b056cbfb684241001c01bfd071075065f81d1b80182407ab41f2407785c75e53c73d6c1e7907598f06a381dbf0709c1b73061d01d3c100369490106406500a5213041ae76a206aad2d8fbc192a06491cb1272d529001dea07106d076f01b70061c41eb3076f81efbfed8549056816901820182e58c2013c1b64965da2b065b614a81a8521090580019c1d41981f2506b076d81b6a061ac1d3306ff8197d4019e2533077f1cd1c85c8bfb610a414ae06498325d4e01c97da4b04b4e64f2073adc8dc880076b81901a01c418c18819c1ea0381e6c0eda76805ac9fd819782c1ef6078ac19bd070dc1801eb852e00b7631041df072e72d077f801d4c9c1070c5b99ac65b61d6813c18285a56f206fc01ce6edfa86a041862467074a83b658e01152068d25d368ac16fa0c9743805beb25f68ac14e801906707bddd065bc3b725a01066cd491c953c81ab508e068ac1a2f4f46f66f7001ef8597541ead5f6522001be35db07bd01d36681ef75566a67ea066c5407ab01eea0769c02e1944100ba856042e950e017206ff00d874504a07c801da1)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41daa0d4061d4192a873da2b04186806d9800e0063b3aff722810feb958040075b1cadafc1fb300407dbc2d82cbfb690e414f5068f0029d0841079941af1002ac1c380b00af067d419b907cfc1dfc577501dc1e600780795c1ee006ee81bb6062bc6077e819bd064856063a429434f30a6601ab606ba1306d981b220a76bf06f0619c2a25b694a81001deb0a90ae0b70ad101df8066ec18ff060f419bf072077e9506ee125018e70075437041dff06ecc18ac075d01c6507af55d01e3d77506590193e065801b01901d7e06552a073ac1d2f7ff766074f5d9c18a58e886c107c002982d02ac1df7481c6306ed419be2ddc8c00965300460638c3ae58e010eb95380418f9066b41ab2073f81cba6766ac729062876908424107dd321f692c1002901df1301bab062906064078f41be9101834064f25b69d6814e7753a42b04007d0ab0a2076bc2841ec1ef1077b819b50edc86805da418f2061bc1a7177f0717a3001ec1e82a41fc1dec1c1ba6061fc1d67070e01baa07ac01e41ef1567078c01f2f07990476876715cd5ac831819f6066c418b9071c019138c19371694a409c85785cb81d2273906373a070529060062061001e42a01e82941f95981e2f181eaf963a42b041dea06ea03ad94e0100b96330403ae5901062d12f9ab419ac7c19f173006e84187a075881c3307407bb1d881d2b 0x565c006c0fa3f73f006f841b7f0618c1d31964da2b0418f94b6004548e81ced067074dc87329041e6a069b81e7c0608c206ba000f40f607ecc1a03e81c3b2039c3a19d5ac41b7b3ec060ac1be9375001df30ff062a8192b0ba281a27003c83d41e220f40f0070e460659819f60638c1a22063adfcc1ce7079bc1e690c3943981b6b751a20b0418bc003e03f0037288c106b8818e6072003b83c03d83c4d07f801c3500dca71058ac1ec037284c1081960067c018bd06cdc1d733fe06398007ea83b43a43c03c43ddf0f4281d70069901fbd569063b52a98a41e5e46a0bf075d01c326bb0eb9658041825064881abd32c060a418ab0edc95804182727400b5422041e7f62c00b6426041cb807ad02d884201c9da76a06cf258a81962da1b04007ea43a038039560e44dba01fb206c941f3807ef81e79069bd21c1b6f062f1cf418ad0679819e01fd061d41aa14ac075c5dc4307aa57b17b418e4076b019765316b0062b25cf68ac14600b5002f41e200be0ea0e2141b6d26a0edb5180418aa6eb26a4ef07ebc1f3506ff2d5368ec1078effb68c2410629d0b400e0077f02e900b90bc0be0e20bf06bfc1e73069a4c07ee82a9ba00150858107eac19bb076d41e7407ab81f31301fbf07ef50d97fdbd00150c541072d42b57b418a167f7ea060d019e200dc7450771fe92c100dc84107b63e92c1) (cond (Nat.blt j 33) 0x41e4016a235004f01872004ec2610c2010059c03fb2d01004e81b80137729001f753e8001f744a3004f803728cc1001e74060ac007fc818b4001ff16ef004c44d84dc4d04c04f44cc4e81c028819e3066a41c78065074a0cb0800a8545041fa606a96db2a1281b5ca84a06e72a168107ac01ea206a9818fe063c01868007431104183a5e572a12816018d2067076d019272b6064076a01bea43d065064b42e41dbe4ea07be01981a01a4013607e12c12806907b101aa3068f93d01cb9073f43c4192c7f2077d03b7725d0a41066f43f03f4325d4601062918dc1bb3636063cc012912d073f9a59206626b062e81835241cee064a53988141bfa06e903e83063a0e0b54208041ce5004941e6e12b079c74da2b041d65073dc186c061bce060d1ab418e4001e7e125074076c9881195aa8696d843a052d7e90c424106c0f5077d41b40126073dc18e306eac18e1073cc012507ef81cc484e060b418b2281cf6781c01ea6062f830f20f331a801e7406ea81ba6072b81bbc062fc192106f892c92f9a9a5b690e810048848c3fc1e66071308062f01eb4073badb21ce8107abc1cf36c3074f41cab073bc18fe061912ec1867963da2b0456a26a46a0062ec00f80ff1201260fc1236ea060d41c61079bccf01839062ec2d90820144fe018bc542075d81bb8063ec29d2e03061901ba2076b01ee63fe (cond (Nat.blt j 34) 0x10fe0eda84805ca93e01fb907b07a640101f3a0030a2c800828b300c24283a6c283407af0507d841c731019fe0f95950a1e81bef063a41d81c3b00c7321041fb407de81ec0328c9c15ba060071b44f5fe44f9712d00207cf81c7007ea81dfc075c81a6f076a81cb4068071b01f7613c06206fb00142075c41ceb069b819d007ec41f75065c41901c6b12e13b007101af307a1b4067e41c01901ead0f407ec04b55444ef721d0a41139060dc0082900101b332428300c1fa1076b76a10ca411c19f507aa40081b310a20a5073e41cf11af003d829c1f7e081b3006bac1b7406fd81cc1b32064002981f7d07eac1e69070ec1841f41cfb241f93d81b7707dcc1f7b065a41c670a4079841d7d063182855d655328ec15e59368ec10744fc4fd0f04f7071fd80a30ba06a0049cbd4012657c006cc19b3006bc19f0006b86c9ff401b1065fc01b00688401ab1af0a0006b9fc401aa0f3006b01aa7006b01aa8006a81aab006a81aac006a01aad006a01aae006a46881d801a8062e401a4b95ca3b0401a54e500690193d00692d3258e81006841b28003b9cec017d06de800ec06eec00eb06ff80178072f4017d073800176feda32904017adca7329040173cb953290400e22ad003841d3e005d01d75005b44fc0172076e4016bfed210904016fdca210904017112c005c039c01620eca86804016d 0x40083101dfa004501bef004077069a40101cbd004295ac0101c458400c1c019bc003201f8008b07a0020a1e02d43072dc00cb1028b537206f981e9594006b07e8c19b706dec1d80081a52d000c1ca70031c1d3c00307acc00c1a46f000c1ff3003075880081df30195c1881fe21c2820079f01e38da74329042914b13c81e01e4036a11410610bb0bc0728819bb437210a041f6f066e01fa90f486c10af06ef01a02d44bb6a190a41070067c007dc07ef01a3112c06906f3c19ef38607eb9ee81c43ae546011636f81019c1de9071b41f6b0ae12507cfda2109041eedebfda8a0406d8068b44a0194207ea9ed81b45802d81d68281ea407ee01acb067ad3907a028630a807d06da0810313e14607de81f68072f81c7a52001a5c907a8c1e81fb7068b049c1a8a067a938c19079c29028c18c29c1f070eb865804513e13c0b4075983b219601dc863290772190a4107dd41f63072e41c754fb00706707c4b676e066b40414443079f41fb1068984841904067912f4f9419c2ac1976e18ca4107d801f72071c81cb64f80123c1a240ff1bf07eec1f01edb07ecc1f41cbd011384141a23))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1196 : CC8.value h 1196 = h 4 10 12 := CC8.value_turn h 4 10 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1196]
      cases h 4 10 12 <;> decide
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
