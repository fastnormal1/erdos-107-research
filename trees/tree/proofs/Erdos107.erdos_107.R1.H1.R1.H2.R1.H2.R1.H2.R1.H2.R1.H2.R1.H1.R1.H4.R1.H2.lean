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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,false)],[(1196,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003bc2a40261d881004f002ea54810039402a1d5c10038c02a1d5410038402a1d4c1001fc0261d581001f40261d5010000001fc100dcb4604012800fca4504012600fca4304012400fca4104012200eca4504012000dca450400fe00dca430400fc00dca410400fa00cba470400f800ca8460400f600ca8440400f400ca8410400f200ca7440400f000ca74104007e00a874704007c00a874504007a00a8743040600261d1010039803295041003a802995041003a0025950c10039802595041003900219514100388021950c10038002195041002f801d950410019802a1cd410019002a1ccc100000007c100987340400af00ca4330400b300654370400b100654350400af00654330404c032a084101400da725040480329c94101000ca7210403802e9c8c100c00ba7210402802a5c9c1001a00321c8c10019802e1c8c100190500a87250400850018400002bc100a872304010029d88410021406c000003c1008762404060021d8841016008752604050021d4901012008752104006100ca4250407c032908c100c008742404028021d084101f006542504074019508c10040087324040000009f04021cc84101000ca41504038032904c1012006541504034014c850100b005321004024010c8501007004321204000000bf04032900c10000001bc10032102040000005f04000013c1 0x10021ba00898780261d920100594372e4e01009c436ea4e0100584372d8e01009b42ea58e01007f06d8261d8e01006d0261d4e01004a026194e01006c0261d0e010049026190e01007c86b0261d8601006a8261d4601003f82619460100698261d0601003e82619060100688261cc601003d82618c601008c42e4c8601008bc2e0c8601008b4260c8601008ac2dcc8601008a425cc86010089c2d8c860100894258c86010088c2d4c860100884254c8601007fc1d4c8601007f4194c8601007ec290c8601007e4250c8601007dc210c8601007d41d0c8601007cc190c8601007c4150c8601006884f0261d8201002c026194201002b82618c201004d8261c4201002a8261842010079424c842010078c1cc842010078418c84201006fc14c84201006f410c84201002bc03f72d01002b403b72d01002ac03b72c81002a40372e481006d4036ea481006cc032ea4010028c0372e18101700da98504054032a614101600ca97104013400ea87504013200ea87104013000da87504012e00da87104012c00ca87504012a00ca87304012800ca87104012600ba8710400e412400a9872040083e000e112100a987004006600dcb6204017200ba96604017000ba9620403c02e6180100d00a9860040340365d90100b00b97640402402e5d801003d40321d801003cc02a1d801003c42ac0261d901) (cond (Nat.blt j 3) 0x100dcccd3aa1c864100dc4ccb6a1c864100dbccc32a1c864100dfbf290864100df3b290864100deb72908641002ab2e90864100c9aa1d08641006a7b69d824100dcbfb29024100dc3f729024100dbbb7290241001fbf2e90241001f3b2e90241003a32e61024100db2a195024100da83c9d950c24100bc7b69c824100bbff29c824100bb7b29c824100baf729c824100ba41b32e9c824100c9cba36a1c824100c94b9b2a1c824100cd3f290824100ccbb290824100cc372908241001832e90824100cb3290c824100cabb290424100ca3290c4241018cba21090402b0ca821090402f12b2a872109040472d08424100bfb29084241007cc3fb72e01007c43f72e601007bc3b72e60100bec3faea60100be43f6ea60100bdc3b6ea6010021f700bd0798372ea601007903b72e201007883f72da01007803b72da01006f8372e5a01006f0372e1a01006e8372dda01006a43f65da010069c3b65da01006943b25da010068c3725da01006843ee5da01005fc3ae5da01005f436e5da01009a43f61da010099c3b61da01009943b21da010098c3721da01009843ae1da01008fc36e1da01008f47dc3a61da01008ec7d43661da01008e47cc3261da01008dc7c42e61da01005d83f72d601005d03b72d601005c8372e5601009f836ea5601005b8372e1601009e82ea59601008a478c261d9601 (cond (Nat.blt j 4) 0x1012f329950e41012eae5950e41012e2a5950e41012db21950e41012d2a1950e41012c88eb5d950e41012c08e31d950e41012b88da9d950e41010d7fb69ca41010cffb29ca41010c7b729ca41010bffae9ca41010b7b6e9ca41011affb61ca41011a7fb21ca410119ff721ca4101197b721ca410118fb6e1ca410118508bfaa1ca41010fd083f6a1ca41010f4ffbb6a1ca41010ecff3f2a1ca41010e4febb2a1ca41010dcfe372a1ca41010d4fd85e32ea1ca4100fcbb7298a410118bfb290a4101183f7290a41010fbb7290a41005bbf2e90a41005b3b2e90a41006e32e610a41005a32e9d0a4100f936a1d0a4100f8b2a1d0a4100780f82a1d50a41010d369950a41010cb29950a41010c2a5950a41010bb21950a41010b2a1950a41010a86ca9d950a41005fbb660ca41006832e60ca41004c32e9cca4100eb36a1cca4100eab2a1cca41006cff9d8ca41004a32e94ca410068b1d94ca41006829d94ca4100fc3f290ca4100fbbb290ca4100fb37290ca41003f32e90ca4100de2a1d0ca41005df1d90ca41005d69d90ca4100fa05c1d950ca4100f83fb29064100efbf729064100ef3b729064100f805a29d95064100da2a1d4c641005929d94c64100d92a1d0c64100d87b69c864100cfff29c864100cf7b29c864100cef729c864100ce42f32e9c864100ddfb61c864100dd72e1c8641 0x595cc8681017acde151cc86810179a90f082c1016ce1cb042c10178a90b042c1016bd5c21ca902c100e8dd86902c1011ae486902c10159a086902c100fb5da8c4281016f0d91951c82c100d8994dc82c100d8d90dc82c100cf9945c82c100cfd905c82c100d9d8c5c82c100ce195d0828100db585cc828100cd195cc428100cc995c8428100cf58dc8428101683fb72924100ac3fb2e924100bebfb26124100be3b726124100be3f6e6124100bdbb6e6124100bd3b2e6124100a93f2e9524100a8bb2e9524100bbb2e61524100bf3b71d524100bebb6dd524100be3b2dd524100bdbfa9d524100bd3b69d524100bcbf29d524100bc3b29d524100bbb729d524100bb09bb2e9d524100babb65d524100ba36e5d524100b9b2e5d524100b93b61d524100b8bb21d524100b83721d524100afbae1d524100af32e1d524100ae92ebea1d524100ae12e3aa1d524100ad92db6a1d524100ad12d32a1d5241014a3b71952410149bb6d9524101493b6995241014888bb2e995241014836e595241013fb2e595241013f32a595241013eb72195241013e32e195241013dbaa195241013d36a195241013cb2a195241013c09e32dd95241013b89dba9d95241013b09d369d95241013a89cb29d95241011cb2a1d4e4101383b7290e41008fb2e610e41011b36a1d0e41011ab2a1d0e41009a11a2a1d50e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x406eb6aca87ec2b040474984ec2b040472983ec2b0406a5da7e42b0406a3ca7e42b0406e1d87e42b0406bfc87e42b0406bd67ea87e42b04067bba7dc2b0406b9b87dc2b0406b7678a87dc2b0406ec654dc2b040673ca7d42b0406b1c87d42b0406af670a87d42b0406ad87dba2a0406ab87dc52a0406a987db52a0406a787dc42a0406a587db42a04066886db42a0406a187da42a04067f660a87c72b04042eb98c42b04063b3beba7c42b040679b87c42b040677638a87c42b04063ab86c42b0403b6ba5c42b0403b4ba3c42b04066f630a87c32b04066d87ca52a04063176ca52a040428765b42b04066787ba52a04066587ba42a04062886ba42a040622875a42b0403fe765a42b0404fe973a42b0405fc873a42b040425763a42b0403f6653742b04066c3f4654732b040633872dc1b040662ca4d21b0405f0a87c21b0403ec765c21b04036eba3c21b0403f5763c21b040638a43c21b040636a42c21b0403ef763a41b0406215e2872a41b0403be765a21b0405be873a21b0403e7763a21b0403ef76a531a0403ed76a431a0403eb76a521a0405b487a421a0403e776a421a04062396a321a0406213e376a321a04056c659871a0406203a8654721b0403a6653721b0403a7643721b0403a5642721b0403a0657431a0403ab637521a04037c657421a0403a7637421a0405ed378 (cond (Nat.blt j 7) 0x1016cb6e7aa2c1016c32e7aa2c1016bae7b72281016a367b2e281016aae7b6a2810169367b2a2810169ae7b2a28100efd68367aea28101be568ae772e28101682e772a28101ebaa3b71e8101ecae761da8101ec2e721da8101bbe5f72d68100ec65aea168101fd372bf92c101fcbb2bf52c101e82a1ff12c101fbb72bb52c1015b2e63b52c101deaa1fb52c101593663b12c10159ae63b12c101dd2a1fb12c101fa2597b12c101f8372ba92c1014fae63712c101db2a1f712c1014da617712c1015a2dd7712c10159a5d7712c1015921d7712c101ee2d97712c101eda997712c101ed2597712c101eca197712c1014aae63692c101eb94d9d97692c101eb1976e928101ea99771d28101ea29971d2c101e9a1971d2c1014ba5d6e92c1014b21d6e92c101e82596e92c101dfa196e92c101df1491d96e92c101dea596d52c100cb65aea128100cae56ea128101dd196e9d28101dca5969d2c101dc21969d2c101dba596952c101ad9db19661d28101bd2a1f70ec10138ae6350ec101bc2a1f50ec1012fae6310ec1011bae9f10ec101baaa1f10ec101399d9710ec100bc656ea0e8101b921d690ec101381d9690ec101cd995260ec1019f99661ce81019f19261ce81019e95261ce8101cb99521cec101ad6e9fb4ac101bcdad2a1fb4ac101c8b293b4ac101abee9fb0ac101bb761fb0ac1 0x16f9735753a42b05486902c1ed4210905ab025d48601875d42b04047f0af6343b57be7630fda968043f6a1a010fda85805cc97d910fdca980515b35692612393fd3f34253336ff683f69da0107236406607600dc425040371c9411fa6f8b96dc4b0419d3fda9f2a190a4109642080425908601007420107b10842410ba74080769fb12c1011dd78403b729410feda88043f72a2010fdca78056854dcecc7c5cfcc8deb19d518c18c3f721a01076061582ea192010ba8658050992b84d9ba32190ca412d7bafdc7a0490074213051fc1508420167c67216c4a9d3086c10fb965805d0f086c196ba74a042590c60100e999a0890186f0f01056c6174172219e8900fedaf44ac88cf00dc74507b7108641edc4209057537421a0619710ec116c0653108059ccc5d0828101ca50b43f7216011fa3b66b866a2fe2b8edc210904031084c12622b20fdc76807b71cca41edc7429061531cec1a86c73b06a1b1d2c166a63c2ee2a4054310804043237276b5602e20985408043eea16010fba86806a17712c1ca8543904e9da958c7b710ca412bea85c43b042614c201017abb67f22c1017a3b67ea2c1017aae7fb62810179367fb22810179ae7fb2281016fba7f722810178ae7f7228101782e7faa281016fae7f6a281016dba7f2a281016eae7f2a28100fcfb7eea281016db6e7b22c1016cb727aa2c1)) (cond (Nat.blt j 9) 0x113d7e16e60af4670b1012f94e9580240312001ca81c89ac2b1e8c0064a8184187c4bc7a412b53e7d8b8ef13e9a881f5cdcea76a043f71960109e801882a41a00965c43b04cc02e59420179eed971c82813a8dc7e42b07f9084241001921063f9e9c19206f053506d062bc1b9894ecd400a6421040190818100a84210534b04ee52c6766a56f106400ca760043fa9da0106f0f00b9640805085d239064a001d480c130037261413f1edc9649053d2db21d6810b652080596610a810c965180432594e0137b2fd007320304be02d4c8201b5c873a040063bddd57cce8401d880410b9620805484029d084147e4bc4fa0fdc958043f725a0100ca9600470ac0b96518042e594e010096526043d8db8bc00254c9014e12eb95c873a040965a43b065b29d681739ea753290406376edb9c753a050a0af9c883f24f1d4a810fdc9380406ba00a765505190b887e9ea1db9ca1cc83b2db294e81699c80294c9416e63f268ae1c0018b64bb77f62f63e0eb00fda8405d66f6753f07018285ba4ea4a646813a56c00a642605cbc18630b6edca54906e5f10ec16ff2b96f334ee4441e28b2f1b6c753a042d8c4201016bbb69cca41b9ca76a06db29ce810fb963805bea58e90ac1007215731a40b05d4e906c11e807600ab5b9c03729dc10fdc738041e43f69ce010fda75804e73ca52a046f1ce9086812a9 (cond (Nat.blt j 10) 0x6a371da81067fdc73290468c02ea15011a41a50ba541805fb5efe9531cec14704261a401cb1bf41a003f729c100fcba50403fb2d816fc5ba5aa4b4061b83f6a120112e12d1b90f01c4b018ea7bd7b319efd5a54acab418294d06296e5171865a43b0545d082811717fb2c5c801d4c8c185a731a043cc07237716f03f84ae00a87510418e4098541804196b0636ae00cb98504032e9dc16f242443e965a21b06196886c13fe0ec0985108044f03f619601066bc01d080c1eda7429061529cec15af31fe5e9f2dd0ca41283fb2a2011e55f700eca7505385a431a04c3edb85c74b06e5b1d2c17a30feb858043fbb6190a4100edb8704000a874105df2a171d2c1a85c21b072a10ca41ec74329044e02610c2014257790f486db74a043d76ffb1e811286e12e901ae1ff1ae9b803e159920fdb95805bf83fb6e60147c5340628ca065cd5d03e510fa67c6320e90e84ee3fc4e60fba768043a84edf9dde4192cca85429044b90b10803aaebf70a81eda210905ac256e886810954218043e54420195fdc4a040064ddfc470fdb968054e9ab81ac029d0981082a14943b866272ff0bd0e04bb0ea7bd76f4233b90e801ab1388ea0cf03bbb728ca417a3b96ca3b040730064c01ec03f7290163456453e1e207c062f81f5053000fea45045b4473d07132f00c7651050d11f8488186148c9003721941335 0x14a7235060fc3f6596011b996da74a046e807f90854218054ac3b82ad00668c18f10b527948372a16010dca96805d95ce42d090bc32d32b060dc183f0dc86580436e596014ab4e5282ac2bc18a76a70be0b30b5b95c74b051f86c83881836b86c74b07b2190a410db8658076ffb2281014bc1fc182b060d7b29d0a41eca7439051fc79c1e4187b0a306a67f13a061cc7a41e87abb29cca4107a01fa81f450c6e806ea6bc0a60188c18ab4e74e506284187f4198d10dca8680515fe63c600621062a418ab6ebeda421904289b995893906d01a2106088187e068a4ff801d484c1537210a049065e02594c20106521080436ea1a01ca84219055a03eb6ffb2a812b50b801ef41c1d898803729da01067f85d88061fc35ef6ab1734bb4b9061d41873ca86329058d81e06adb8005f5061f42a081a16b94b94b7061cf2e18ca4100ba866042e99420162a2a81a7fdc42190405f073a062f978019f70a37347387003b729c10feda68045e83fb6a60106f0feca58043fb29a016f952b3697edfdc210904fc1000ba864045e867ba2cd47f57f1a51c1861a9dc76a069b71d68127d19d4f086c12f409653180405247e62e442e5f856e26e0ba65180468c1837fdc432907f71082412eda65c43b05fd068868c07b0096510806a7721a81865c21b0405bb4fb063d1ba509c1b9c954cdfa50dd1c50ccf8d7)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x41aa20e66aa0c45f0062e8390197863046c16109a902dc6dd3c01ab75260eb3380f10ee1200018246ad6a90e32419250b30b50633439403b2e9410fecb98051a5dc5eec197544a0689c02550d0109543180459018af431720b05b88254c42010ba6538053d006a52360bd6353e30e36f152101a91fb9ab028403fb688107f7eb679065c59cc1aaa07113e07067f0b9602ec8d02063ed8ccf84385bbd3fc06a267e0a80aa603faa1a010677b107e065bdc947067f418d43a1541872a96c74b042e590a010b9643805e4eeca96329049ac2e58c601536016f418a7069f1f9419f306012906285abcbf53cc76e73a7007532107b10c824126e06532080545cc82810ba5e5659843a044d4bf806755b7061dc8d53b402ea18810fdb86805ef418a71071a03ab235236ca84209048c4261086012f9004944904bd9896fa56e1ce810ab062dd1b4066e074067a90061d0dbae76a1a810fc224589b4066c66800feca405dec1a179418794e74e36b7069d99fce9d9e418710638d03c02a195c10b30dba858043faa160100ba650041bc3f6d9601107a48cc2d9086010f4b6da74a04e001a3c062ec02190901061a80190c8414b1ea86329048b818764fa003d189e56e9d2810f2016dc186b4b56710618f29d0ca416380feca9804193a5ab60192900a8545043983a03a42610c60100ec875076bfb1e81 0x5d4e886c12bf00187306799be01c43882c8a072061b16067ed9d99b0192a215d01b2773072a0648866c4ca86439049f8ba019712a00620e0363baedc7a04c80accac406730649d5d5d95efd5941829064ac19215b1569103850d419710b71a70fea848040061b81aeb459c419250d5bc881bcc1b01b58e41a300609d69cb9def558c19e16791200740ac06c98255042012795ae064a00061b01ae906bb9eecf66f065c56dc18f96f10bb067d1994032a18c1066f99d82a87b419b806900fecb40418634b106cd4a9d594183bdc42109049e41afb00a7424053bc2c00290c941a86dc4b061fb71281c86ec4b06e9fb12c1064d019a82cbb036e9da011a10ff2a20f3bafec4a049cee769da8195ba43a045f00060f9b9deb58a41ae80e96e371d063a41f52949e03b419c3bc527b06bc01a613633690ee26e065c43a83b194e10ac10ea6341e61a536e0f600dc423045e3fb50864101b8dafc3e5f064ec1e418d0949d03ec2a5285b85ea5fcc19af5803fb714100fedc707b7f72a81edfdc2a04c9c3b6a1a0100dc4210403721c416a62c1ae506388ef001d0c841dc743290418ab72637e063b83a43e1557c528fed210906197486c1c73d21b06a7b61a810fea95806a571d2c1a95c73b04b34c017d018b46e633c32e52a272fed432907fb5082410ee00dc43304ed43c018e32712720018256ae) (cond (Nat.blt j 14) 0x132e5ec06388021084c13200a8fc42109040210c94106e803e5085b3ed06bf533a7b95dc4b042e54820110c34b42900b76310419b6273066c81a89d15b8af43e4a88dc18b9788e0b5310804e01ad01aab36c1190fd6ec066f82d511c3b654e0195da42a040503b6596013aa96da42a07b6bf12c1001b3c06cfc9d01b742620fedb58043fb6da013fd26800b6536049a0bfc9d4d9179361fb12c1561b5d873a04006cf81b3806ce41b3676500a8426049b41b6d6f0066e210e90ac1061cda941b6423e73d2380e506ba44881aef063898ec8e9413524a0ee6bd066bc5a54e610a812d10db953804995ba42a07657b12c10d9520804073d7373bd3bb3e50eb965804d00db96204026194010fed96805acfb6ff2ac113e001b2b06ca1cdc8b898019e1066fd4d4193b25ff5cd59e53d5ac57ec1b38064e7fb10864113c0eba8680541371382c4e8c3b565ba42a043fae5a01dbaec4b07aff72a810edb96804580ee00067b4dbc3b2a5a010eb9638049dc0063c41b2006bf41aff06c948843ac1ab86242231ec2351a4444a46b98c81a61064b8a1c19b6066d04bd4a98e610a813220b65308057f214e90ac10fecb6806db2a168100b1a8ca7ed4b051dc1a692ac1f827c4e11529c18e236bdbfca8a0478c0206951d44802e58c20126b5e632e1f5ca7fe4b04063aeb87329072e1d0a410648019322e1 (cond (Nat.blt j 15) 0x106990d081fd44cdc05bc6b18f05c0ee85c5a980063ed9ec1c175948dd7d49c1a632f86637ff067c49a42c0e8819bc067fd685fa4192f10dbc5b86ad8ecee5a945c258f70ac116e14d425b71ce81200067f15f9f981ab496da84a0548559431682c3b72a60124000c874704031d0d4114f9cfec7e8937b731c20b04190c4201001aaa1a50a5066c55d81b3226e00dc8450469c9bcfdd8bffb71ca41161141c46aa5b71d28177d743c20b07fb7082415393f701ed01aa63b2edfca9a0403f21d41139fc743290407b66f8066e01bb77b00688819ba2e413d7304b6060886f01b307ea067a81fcdd829cde10f8de4598594069bdc19b706bb81bb60ba573152d51b41b2f7e907d3750c1a2137713c0608419e9378164fec4209045901e004b306cb5cfc1a272610b84eb13e4bf431fec43290407b1069f418fb7a1582d9df418e1661063d57f4193006aa8da068cafcaf802e5948100b965404eacefd0dd7f58ad99589c02e995810b95408041904f41be07f97e11f77f34e9066cc1b2d06894037151411ed761d2814f33c47a30feda58046f8037294011eb1ef33a006b5da84a048d4000b5434042d50c601483f400a8062cc5ac3f0260c420142d76a0e81b5d843a06a0f086c1d84ec2b07fb0842410019a6065f018ac6be06df49dc1a680a176806ad418be53a0638001d884410b96218041bbc 0x41a3a1b817ea75d21b042d944201128b6ca75a0406a66a2624063d0038196d675066a0f807eccdccd83b81ed1bda942e550601070ec186e081872622464060c0a065c80467065ad9d51b50cd58c1a7f061f46159fd8941a6d09bb4ae908d1e4be95fd5ed0ec3882f80067bd0f8cad6a8df7f5084241c87ed4b051e1090006fdccb01835060ad0fc196d14006fd81b7200a8433051841c2a06dfc1a2732a1e900a743305590182806dd019e9065a81926feda4290459c5e10ec1f82b6a0f486c1b5ca83a04006580197b06ba01ae6064b1fe96e8485ab1fa0284f06d98c067b4ecc7b8ca8ca43841b90b19a99e19d01c01c2f061a01c2727a060c01862538060a81a22069d01dc7840369d10106b8c9fedc42904fbf73b21281dce874a04fd02bc03210cc100ed877041bc6fbb5d0ca417ed665229178a96d74b040069ace42b00dc877044e45ccdd85d46c99885d8f805ddab007f1733067cc1b2a0f65af7ef0b84f176b06dac18250bd3b1081a255293b33b41a0788c46843851c42fc07f04f006da9df01a6427e73206ca42ddda82f01bf10f57ee060f13f05dcf948bdf068f003b711810bf17a4690bd001cdcc01b270f3065b5a6427764760b206980781d5264fa001c99602060e59a4be93b45e01b6777927b069840071617063f19f1f981930524066f4be5e66406026a060814a019f2))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x6df614e8153a421a0761790ac1371001aa7071b81d55f41ec2892f41beb0678448c49019fc06e881b2d0679d2d43b6dda0116d141c305a007310dcc3207b002610d014f5001cbc06bb08a818220019e306fd41ec1ad2d41aed0608c006da81ba34b00678819f55780764b81c1c2277006fa002a611c106fec02a5504106f901ab25ac06bb818f0dc8432905606aa43064fd6e419a90776ef1bd4384b10f43b9078b6ca83a04006df81c645ab06afc1aa74ab066f419f006edc0261948106ff1da95c81bee066d8da4a071cc1a742743e70d7d8216e4ec0683721001ae1e2431434433001c61066d01c71272069c8d9d6a019ba067b55c0936e0b65218042d94c601965a42b04db50b41a6b065ad39cfd0f90021d00c16245f2531740b0529cebd0639821a05bd80069f528419b3067981b7c7a97a563d77f4a5463b6c873a04d381aaa1aa14842413bd639852a065b694a810ed96380403dae614a902c13a6317520a040070c41c3a00a8321051dc19a9066f14fc1bbb06fbd6458e401d8c841069f01aa03d1e803b69141feda40907fb695241feda329060ca902c1b7da53a0721f68ec100a532704eb026148601141b68567069fc4b50b2db214e8153a420a0721750ac11a3001a3d32f1bb180770536070c46806dd2a81a7c1bb001979066b15cc1963445dc010c80c146a06bd1db81878534 (cond (Nat.blt j 18) 0x1069e4399dc11c89fc182a1f006a9c1b3c4f6b6d853a041f0006c881c23063e01ab9069dd8801b347a4071883c17e01c7439df8eacca81c3c0a707289fc03f41a3c17e17f06fc5f901aa306f63006d909cc18605402614c010770ba853804f7e61ae2c03b6614100edc87041aa90fed868053bf73fb62811ba06aa403721881069f83ee5860100da96005ade1b29d6817fe96a421a0518d1891911941aef466001bf762406ce1de17b01c6800a740305dc41e81c757e3068bc2073b01aed2ed4604ab1cffd03d258006bf9af9ff1d06cb02a02911802965b294a81340772069e436e486011a77f7b9ca52a06e729d68143b43a43d06b9dae40072d57f01b3006be1ec0eec18bc0087530040214c9c11ba4370085213065b2a1681b9ca85a04036a14810dc9638042e5486010fed858040254c841150b94e108681b9ca73a051e81ad1eedb6a168147616f7a7069a05187010f4ea59bae4f10ac162562906c181ac1a2db69d68116c7a40699436e4c601b97c42b04c65c8281011c8fd14e608681b6d873a045b8599df8006b841cbe00ba73006dcf10ac13ff1ba001c7b068a56c81ae606c06ebc1c3a0a16a407206ba81ae897ca53a04fac1d01a3a068d8ffddddde52941d43f6dda0116006dfc7141af406bcad9728ec1975c43b041ec2e5d460122f001c7822b17c00a7524041bb4002614c601 0x17ad302e90860186a421a04bbc4ad2dc8acc00a852105ccbaebf92c1feba409041ca0063f9f00a5321041b671aafeca32905d690868112f06ad9ffd6c418800718c1ab73403b2e4c122526506b981867072844bd8dc3984f01a7b7a3070d01ab8074f81a7f064ec0150840100eca84055cc3b2a1a014ac06bac18ec06eb07064e81a6a066b8e941ba02bb141aefebfdc8a07721d0a41061a3721cca4106ccc1b654f14f44f300186a233cb87329041b3106d8d3bd3c93c400edca88055cc4d07cc7d4006ff81c3706bc41aab071d84902ec1cb6060918b01ca8131071f02d81cb00b706fa81c2906ab403ae614156b3d2e15c4ca80372a1012f90dca95804be403f710c106ae4f9c187e063801ae1071a81ba006680d9cde51a81b7406da06074b419f2068f0192ceca210904bfc3729d60122706b8cbf7b21d0a41ec8732904183806ce01b264e74e44e60036e586013e1071981bff06a8c1aa15a54e90ac14a86bd06afb6ffaa28100fea4704fc99c59d4bd819f3feca549057001b2706fbc1c28073b84894f41a7c0719c3d42b01ca77f5071b429c1ca10a85fd0698468c6903ec285f8ccbc1925067d55d50f818e10628cec0fd01b6b0fd56f33c62506ce42fff728ca4114ab0ff0a9cfbc1b6867466c1bb52e554c06d01bf3091c82b81a51c41afe1f66f01f40c04384d0ddf06cf47c40)) (cond (Nat.blt j 20) 0x147b06600a432704fd01bef27b081ce70a152a0738dcfca801b6001780c109a81b3f0ed842805cf7b7f2a281229072f8006b956f4926706cf018b973b075f88a3b63f12c1edbfc4b043b614e0185db42a040071b01ca517f073a84901c38071dc1afb06be41ce4172073f84941bc1901b2926864aa1a063141be6181b949d780de41c41c8da803b710c107226aa8eb96a05a06cc53fc1cba076734dbeca8a041b34001ca10759d1b43f4a9c495ab8f9ddc018c1bb6072e92e079400719c1ca0781af406a7c98ca8c1b24062941cbf16d124073fc5e81ce50ff073e44801ab9071c81af606f8512a47310e406cc0e3c9071d018ed00a86550402a59541ebfda8a041c803f69141305b5bcc2b53981b737654e912bb9c852a07fb21524106c99bcdd06997f72952414e40a9001c3f075841d3e065b41888ec5c81c6a06bb8927c72906ca3aff2a281072b003aea10100feba5041b01ae94d1843c40310c94167106e944ac1aad06be02e0025c84810eb9218044141bb3470449d41877072dc3c41cb113f073ac3c94064a41a3b5bb06a3858c289bb52f4aa92fc4adcec1b694bc0a313d0eb9538041ae3225060b01bc0070dc1c70074e41965074d9a00eb964043ad94e0106ebc1ae2310e83a91b03ae58601009861204b22f26f06bc01871072ac4e43c01ceb060e45981cb10eb073943b01aa5 (cond (Nat.blt j 21) 0x10752108040076ec1db8741c6f392f8c2b9069b5fec18ab2e62bd071b5efc1b66074acd2b20972108044d436e5ce01062d5f8419a73ef963c42b0418ae06db53b4025d09010eb9738058f04fdc9749043b725a01062989e01cb7071a9ef94d4f8c6d8adc000fedc6053a4bef25f50ac10120c29084201066dcb80a94006ebc19ba06ce4f00875410418b1074ccf071841c6307780506a941aa97b706ef42069fcaf8f801933061f4a90a94ae0abc9f58e4fa4a9caa4034406aa01aa406a981aa006a88e071817e17d97f8ab01b3f2a927e639742a049fe5f6e928127f00a074bcb06cd15a81d0842010842108040108408106780261042010679419e300a8413041c6e071b04067b0e803b6a5a01073dc19b7feda419041af800206784dfc9c97cc1cf51ab002070e01bb26ac56347c061b81a725b8069881a22074806b40072d81ca806cb01b2a06bbdfdc6c01cf9071a52073c47b57c4ea8dec1b6406cf09f11a8df49c4193f062ec4e9aac1c23201af30765231d7ad7a5500eb9620403b6598127106d98ab018210ed651804308fe41a24067f99a09c4006fcc1e0cb8006ae01abe26f6660019a906ae419fd3f606fc4cb01d81b6237c0a10a2062e41bb906e9d5a159559c0072bc1d751a92c1cea3a35ea376133063e828c1901c623747ea6a226a463275073c87981b3d07c373072841b25 0x57c1fb81befedb8549065ae14a81081c320758c1824068069001881e765f106af50ca5ae1d68143201faccc8be0036b063c90ac196e7ea070b8bdd0bdac10c00068ac1b79072fd0c41e635d381407e6b536e001dfe533072d01828070b81cb2060981cae06bc01ae6060f802e9d88133f0798587c7181c2b0ba753805ff03072f01c2006dda4edd4a814934bc1ac41ad4006fad947e56d065e8192a064b8192c0db86380473220f966b0af2cc4ba34e6b9001df85d4b41cae060881c284e19690ac1072ad90b0060dc1e39078edffc1abf33906ba41ca70075325055dc1e2586ba75a065ae9d68106e841ae006ef402e18c810965208053e614a842c100ca10304656306c881b2606c90be43c19882983f6d8e010fdb938052be4ed94a81fedc41905ab00072ac1bef06d964ee90a81edba41906e93706c14a9fedc10904014182606ae0fc6e72a1a81069e41b3d003073ac0081cf2001b6d064071d9551fa852e33f8074d8206ac81ab0060898901a782fc06ce0af01858a80076f81de106db018d44c42e2071dd3d9fad3901c75062c4bb0b8c18bf2e6081bef5623f01e32e4001be106dac1854063901881c742eb1a74c1c6a863a42b05f9d108b80fd41d33073f8192b7bf32e103069d5e06cd4006efc1801c7244f2bc06da5f4818e2069c1ff818ae2e91a5101bec073f5efa14a906c1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1fedb54907b7f2e2817fd07098072896dba3a04df81833001e61071e0285806ec8bd0600b96530419b30db621805ce0e06ee81c6e076841976066b81cb65ac077b8e885197896a4183a96ba53a041c28072bc3d58ee94a81065c01c664741d6ac0078f01c690798cb073f41c6b060f4c075f819733535a9077ace3c1cad06194dfca4feedba54904307095cc81836edba409056f40078e41e3f079801c66073808073e874fb28b072a81862071a01d7940183a24c22006ec81bb40669019a8075ed4ed0941df25a6077a03c16065b18ee14a8146f071841b3d5a6063ad6ed5b2db294a81060b036d8820106ff36fa9da81dcfea8a041961001e33078e81c6010507290183c0718818340c6081bae066881d75296801de20778019261d1a819640e106fd5bc9fa88240078c81c3f078e41c2407207184183300765210419a0075cc01d94c411d5f41dbf076f52d419ab065dc02594d010965218041bf8071fc18375a2064fc19610658c3944bda853c3fb7152410bb06fbdbb1f93fb710241521c40b040078ac1a95801ce1072fc18353818fb072d41b420669419d0ec197943a070e40078a41e2f078a81a01c60067068d81a41cbe3418fa072d01b0f8c1bb743c5a00d9630804aec258842012e80e96308041ba5ee90a8153b072f018300785273f1076f81e3b073981ba02074e7321190c41d78 0x13b1077b819e3062b56b91e01e655f9078ec180c502c4fbc1c3c072073066dc90818480a96f3071d819f3001cb806ae018ac064b81cee067d81deb0097631041cfb0963108041cf60ec062c118d0d81cea070dc9d819f0275fea5209041c720b85218076e3a96c1001eab072941ca707a943941cb406299962a070e5d881a9df81de7066f0d3e85cde81cfc5f2078d01ac2e948601177edba3290401d50d410749cdf81c42dd486010a6070c419ac4242fd066a889f6ebf92c100cb75504198029d9441067d41dbe3a30755a046a078dd306196db73a041e94ca902c11fd0719818a3b87c43b041966070a41d2a00ba860045a4962e57a14a1c0079e41e7f0b9072a0187a357f9e77206806fc81cf0076e4df819e207057b465078c818a2063a818e6073a8e076075801c63070fc19e0066e81c27081c2d7363b5061a0a0c06bf066c4196d070a9a8c00b7681c2b36c29cd1bc9e3b3064b2d4f10ac1a53c42b041d2496db53a065f72968186b521a05bc76d790ac157103fb6e924167697dba5a041c22001e6d079cc2b52766701be8073901c7c076b4dc81915bd0e41e263418e2061d81cbe96b853a041a41c36066cc50619d7bf2948424106dc01b7406dca1f72968196dca5a05ac01c2b33e180079a02a01bec7c1bb906384581d9d6d41df700cba5504196a065a0dcb5210905ab4433b) (cond (Nat.blt j 25) 0x15b177edbea86a04fa836d94e013e7001eed12c08e07cd59b9889ae438d6e43e9ec418b33e16a073b42e001eec12b62107c85e88388d6b8070f81c3c065981cfc07cd19b4a5b80c1cad062b018a6062a0e84eb45f10ec1c6c0f6ba7dc4b042f43e0007ba84a57fc1eff7a0078f0b07cc99adad880e05b672400eda840430bb0f6062bee9ff12c137d001ee70bd070dc1961073dc85fc6b307bf03c53c818b137c7693a8edfa86a0597690a810ed6538040102e41c3307cb401d48441007531504007afc1ee50ff0b65e14ab079e01cee077fc2b81da0070e829145a12ca2a6142d1e91df83b658a01072802f003b6e101b85dc4b04007aec3ec2198a01e6a079a02a81c36075f1057d0af066b81cea068a81dfd074c82c81f2c0b163e061c98941c7d07e169074b019ec063913c8007b801eba1589c1e690799c2a41c35075ecf57c0ae070ec1ce90689c2c56f12981e73ba5dc4b04036e94c10ad00da856042b47061b81c79001ebc07ad83d81ce5068942941c31075dcb578066a538803b6e501071a58881e64079882a41d2c077d4ee81df7067b018b65b74a1079b98e81938063772730073e0ba42a83e01801841d260edb538065ae9ce8106807600db8510418a1fed854905ce94868186a521a041c71073c01d3e062da1f714e81065e54cb102c1001eac07ac83b01c5e941d23072ec1dec (cond (Nat.blt j 26) 0x1079b81da32b742f001f2a07c9c1d2916706cd85a57a41ca05c1a18b58fd45720fc6ae064d0192a075f81d62189a819ae4e60096510041d6357806884372546011325a64e16f3072d418f2063c2572a0e81532163073c01ab9070ade941de7073f81da15e84e5064b52f4beff90c8241075b12001f2516463a495b4192f075e418c3dc1927071ec6e579373fb52810fa07dc81c7643f6a7124461063f018b6072ccd5a1074f819ac064a8a98206bd086775e5077900078e81f23074f419ab063a58e1056b064b41d770610f506494026195812ae0f85ee538774a73c42b0656e9ce8185ba73a04036e54815be073e46063a9da1480187c4275fd42a004f16f01c7306bb5ded9c17f01cf44bb07be018e5cb7e42b076df90ac176195db73a043fb65601001ef8073dc1b2413707d9960097651059ec18f7074bd8b0453f064841d6b5b6071b43b52c14887c04cd2dc1ca406feddd41cee5b8062fd7d81833073812d40390c941db8e43b0418fb2f8074ed590ba52ac007bd04cd2543a81c6462907cf0196e6e067507490542f062f818ba1201210728439439818bc0fe072f53fc4c01db4071b81c6c06fe019e606b91dc819a6066b16d57cd4c5c82c1061df6e390ac1069118ee08681101cf92f3001ef006bf04bc3981c60065a81d2045895af0e07c941e627a61440e20fa5224fb4b00f0 0x12fb07b855a91cc1de30779df849bd5e850b016563b6a46655ec077dc1da9068dc19f7067cc031080c10738108cf801eb81fb074bc192e064a90bc7f83b69da01073b5ca73dc2b042881b4007da81f701a807866c53607c8ca0608cbdc1ebd0ac1610dc4218041934064c019240edc428041fb75745647bb074a92d12988b51b47d98fc1de1076f55fd2adaa179a57710e8107cdc1b36071eaeb710a8107687f28842417b0068a10943b6546015ed96dc43a058aa16e88681076cd2074f86947e4192f16b001f6207cfc6841bc2804e19958b99dd5201b6c068d01ce7072f01abc7ba2f517e5aa13407ced1fc196c5bf065901db6077a81d7c6b5068a819ea0679818f04bf00c7321051f0da51a40310c9c1064b329ff52c17abb95c43b043ae196010feb958047f4007cec1f3817a17906d9ce06813163e670251d8db819bf0974218041cbf072d08e83b729a01075cc1ab906accbb32e5d0e4106a995c968169c1d705a2005310205693710c8241dc43109053ac01d0c481064e81d74004181801d018fd063e54f94b88d88cde941cf8143b6e560107bd61d710ec1627079d959caf50d41da9076956b92075ad1066e400c1c41dec06888d8ffb710e4147a063e418f507bc98955951c41afd0e01e5064ac1cf8005b05b41e756c1bc506a99ea81aec5ef076cbb6d0ca41975b43b06596d0ec1))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x11a2073f10f9b841fe167807a881afa065d92f41b6406cc81b3a077901e2c5be4e9206b1184183a4724a753896ba42a0418a397ba43a07a9ff12c10d96218057c01df4d9ea76a0419b1066b42bc1dfb95d873a04007e947901919c42edae89c81a292794a01b23fe5f4623001fa41e36b907ee418c183a07bd9591fd81b2a001fa306ebc789ae01fb8062060e42c1400cba80041ba806bc01b3a076e81e224bf101b2206ca16d13c55891dc1c43b6e1a01346817a419ab077d53994fd106fe418b9462068a7f10c82415ef536001f7f6b407ed1006cdc1dff4bc079d41b2d4b006e955785d59ac1db9076bc1a23066a41cf1434772077cd0bc9073fc2d43ae9da011138c9baedc4a0403b708c1001f7a07e801f7b075b06e999cc06e841e7106ca45c5ac01db5067fc1ced450c0507ec1a060c59f159802e615c1069252fae1b712c106d9769ff12c171f808cdd0089d1b019354b9102c1ec4007dd9aac1da6066801dea16c301db0067e90ac1ce8067f8197c07eac706cb81df64b3079b01b24559892ed4d2e1f712c10c89449819334b70ed8658042b5eb8007dc81f7807dcc5a496a8067dd0a019fb101e6906c842819d14f81f2b48182b2ff63f073cc3b6e16010a800dba43041cd0c8614007dc0f07b89a955ec24ad07ef81df4067d01b34076a8007dbc1f6e07dd01f19c14e81f27381827 (cond (Nat.blt j 29) 0x10ea1350db9548041dbe0db951805a9836e5420107780192d009651204025940810799c55ee5be060b61969cec106fc81cb8074881c66072999c56fd6ed7982e90c60107ff2169d0e81068f19ec1df45e05e15e25e300d1fe06fac3078bc1eb9073ec1cb14f006ab41bb746f074cc1a6306ffd9a41dfb7a17a476f21df18c367b21a81146068e81aa47b80092c7f01e61078b403b28941064c81826073e01cae06aa81d30069801bfc666077b96b5e85db05d9ea86a0436590e010d96318041a35069fdecc0072a81cf47675ef077b01dfa068d01a7e7b200307e880081fa700307f980081fe7001de907ee01fb31f26e867f07fa06a41d23465072061a5176b1c5077b41de3066d41a3b068dc19bd00a7321041e2623c0c197c1b246706181d9d3d99cc24f44ad066c084f75b42d9c82d4afc2e8a30007ec5b981fe60700619cf76967d141deb068d421b1766065ede9069d3891841de1066ec1e25068e41c250648c47ff0b9001faf07ed41fb06e5101de0066e81e24077a81a34068e002194901066c5ac15e81f6706e0619d2881fe406194d76707c846959ec18210ad67076207bfdd91fe49942dc1d7895da73a0419aa070892a53c0007eb01fb21ea0ba6ae57807d941b0186533907bfc3ac25b85a81b706dc52c45fc1e31078953a9bb0007eb01de206ee07ac7a8a259b41ac18722e60b9 0x1071a05062a8606298b10956507a91f952bc1f418217f1002841e22078809c818a136b076a41c6766907cb41c2f73b301d6b073ec1ca700dba73041c26066901aee07fc01f266f37003b61d4100dcb9006e7721a8106284a06e9c1977301a01eb3181e7f10307b941afdc865329041eb6001ec1c3953e076852f5ef81d99c5fa8e67e001e89ac1e41da207180187e6eb7bab96d74b05fd99d918dfe01e3d07acc1c6b06bcc007826926e5b10ec107af57d4182a075f5ee9edc0076077d499c2867071e0d801d7e070f18f802e9d90138187d061e4036e58c1073c3b61cca41065e54d8036595c1069f01e640d9541804196b0f6e58ca4116f07ad8d4b2002063101ea907ed4023f078e99a83f59460106e944156fc1c21008f418126390fd6508056f4036994c100fda64041bfd001a08e42839071a802614dc132f075bc1ef306fd41c2d6baedba4290418f04505ff061881d34073a94a41c7006ad01a72078e036550201a73c21b0729cc4241064f5fbc2fc1e79069c59901e292445c86306f67b29a81ca6532904196907aa528c02310605230739018ea0096434065ae90e817b507ecd7851ac1e22d96ec4b041c2f0d96508041a7206af01d6201b22c079c41cbf06dcc02a19141079d1a98e06ae802610c010096436041d3e7af069b96ec1c2a077f002285c89818e10096532041fa60e9)) (cond (Nat.blt j 31) 0x1072ebb6e88641060e9a90029c8441073901b6607c8000e52b607aa4280196f67e101cef72532d07980dd61cee8ac10788f6ebb0ac1065bd4941eaf06abc1af5003882b41de406bb81de807ad03bc1fc281adc4fa1d370ac16e206bdc00e02b10bf077a01ca66a80638818e45b6073a9f9049c1eb26aa061901f400bf2af2b01790779c1ca50a0bc5c86f81e6817407b8402594c010620638803b6e541076ac1d6100fedb4041b2a244cd3b87b9ec76a0419b595dc74a041cea066981ef007c88186d073e01de07fab97dc4b05ff018311320b4072ad8ac1e7d067d4182f060f40078e4aa5dc81de007d981da2074c81cbe067c01c3e0a0a1cac3fb6e20169b06f84288400edc7306e771da81070bc1ce5066841eeb07bf41868781cf3060e5fd43cc1a7f060b41e791be5ec00a941c720b406ef81fc1dbc071e818b857706af803b71dc13ee5b1cec1865c73b06e571cec107ac81eea7ff46706cc019aa076d81ee60ab5dfcc00af27e076dc1c7567707cec1c3d3cd07bdc1db106ae4c075bc1c290709fb6550e41070803fb5da0146457600d965404010c4001d9ec76a04407fe84f41e7c070c3b5cc42416fcb95d73b04066000ca7330418a2fec7329055a000788c293b654ca4107bac1da907ab4db41eb95b852309bd84e1e57a07fe01cb94b0061fd59800a20788c9cc1c6007ae1cf01daa (cond (Nat.blt j 32) 0x402f612606fc819ac7790e10049428bd2f6078b41ceb312981f2306cfc1f2707bc496ed07ec41fa3072cfb725ce4109ddc29c2a02b41c7807ce801232f42f306b841f67078a5df01b3d07bbc1b3f07c87b6e5ce410bd072a019ac066a03c5c8c70ef005410205a8b29d0424107bb8207cd81f32071d81c6a6bd00bbcbc03fc1b390ba066a5c801efd12800a4321041df6074d08b59981ee8071804366079e400fd2ee2ed101b3707ba41efb078941ce307f901c79070f41b23070d41f3315dc02e08b019a70668c499bf8025d4c81077d01d3266436407b981e77875ba3b0402ea2eb0fa078881ce0301c76070e81c3807cc18bc1fa2b9dca7a043fb69e0176b0b30669819a2078e438c1d2a0759819ea07d801d2eeda4329041dfd0feca780418f233edbeca7a0419711af079c2576dd2811ad06873395d743a043061fc5bc1abf6f453506ca75d3b0ac100197f078c81dedcb73109041b2207b881ebc3a0065f01e2f0028a10ef2e007ee03c01df7072d5adc1f7b071f41846a5845aa107621a40aa1fe065e46804954ba3b041dae074c01f38077c01af87235b7854ba3b0418c1e7a0ab07afc1cf737d335079a000a1f83b0af41df4072c9ad01f78071e9e54e35cfc29c19760b71a61a15e30ed1fb73d07c898859b59bc1eb02028f107cd02e8c420106a9e54ee8ac100a73170729d08641 0x172b075a41ff106cf428c6d9eca7a04ec08881ee300db862041c3f43307c9f63b29e81727079b01b7c7bf2a5761d281005905881dec3fc062dc01633340748403b6e941073e00372a18107ae03f019eb0096536041f62073981f6648e07c8818af081e2e07791ca41b6c07cd19e01bb8004fc28f107d941f2106bec1f790768426150e01073903e41fba1db85bd41f2206dc1b88e98d07ae41eeb874ba2b07b6e8824107607a00a720304029c84c106ea81bba063bd5f216e90e8106c94007be82e9d0e016b885ba74a059b01ee308df81dac077f01b6266d66e001eb06e9076ce1ae9d28106d881efa00c904cc19bd07ce419bf079c836f0067b496b66f507bdc206da41dbb078e4dec1eae076c41c2b6f407bcc06e95f337a07ab40075cc1f37077fc1db55f4072ec20628c1d2307bd5ad019e76b26677aa668074b59a4406cf47d80130070c01ef0076d01b6606bb01e366f26f100c804bc19b90a49c1efb730066ecf079b86101db3070bd7c81ef907bbc1cb9276fb21a81078d036d946010678dac01ef1073fc1ae9062adc9c012c2fb6e96b90679aa194ca41725101db3077f5b84012a2f9074982bdc9026e76b70c19e4076c81dfc6e0004a41dad070a41ef307ba43078bde8818a76aa073eca07bdc01286e5370067881ea36ab076981c2007bb01ef207ba17a545c84281062941e2d)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x107fb81faa0065321041a02972072cc1a310054320041d70079f1ae81d68066898b25b6e9681067ecbd41db30638de8802a14c41064a01b6c0984e206df8287b6780a1dc1c6c001d610dba8180402a0c44106fb56f99d428f3069a428f1001d3e0a4dc1fa67646f6ca85329041cb70086536045008632404017c36d07cb41ea4075881e01fa211fbc1fee066801ca6066981e20071f1d074a81f3c07df84803121063d81cb473e7760e86ee73d00c7655041ab7063fddd00074e01dfe079a01f3c063a41ba67636b207db81bf2005e4da8da41d41d0025d4d8107dd8286d07a801d3e13306889907de8a14197cdb9e76b076e7b1ec16390768803fb1d410029261752a3073e97c9207ef81faa07e881e760a3b402550d4106df41b7f009541205e9daa836e506010a594ba73a041efd72912e07d881d7a4203b807bac016f0a4844a81ac1f75079dc1d3507fddcdc1d6f076841f31067ec1eae096077b4c07ba8edc033f16e129067e01a81f74079d81d3473607681da01d6e076e0f15dbc1b83079801e68315420a041b3d27600cf45b049c19f60ddb41a01f72079d01d32734075f81f2e067e01eab10282b766075b10941ff414ed08981ee7181c6443807cd81f2c1dd46882c1065401e71063a5f90f1c033b16a12506607dc01e72074c1cc81d7c07cb019f607aa419f40d96538042828 0x106cc80470067d8046f96b874a04046b06cd0046bb97dc3b04046a378011a65ae1ce81009d81b78009d7693b0ac1009cee93b0ac1009bf2bb70a81009bee9370ac1009b41c3b010ee5a90c681009a81cac010e41d37010e41d72010e01d730098bfb720a410098599402626280098988802610788c026007890023f07894023efeba42904023c07890023b078940429a9653290402376e1008dc1ebd008d81ebe008d41ebf008d01ee0008cc1f23008c81f24008c41f25008c01f26008b49f0022c4e6008af72884241008ac1f31001de80feba88040077983b6ea201001de46b0001de37e9001de277a001de1065c80077801e00076fc3aea0e01001dbd07e001dbc472001dbb00dba84040076e4036ea081001db722a001f7b060b8007cb0182e00f98036e5c41001db27e0001db17e9001db073d00f8802e595410028b82a00028b700986540400a2d54e40076a402ea110100ee002a591c1001f7b00c764504007de4029d9141001fa1365001f7500754330401bc00ec8250401be00ba4250401b922e00296d1bc00297253b006e00310c841006d4032884c1006c8031c84c100296507a006c0032880c1006b4031c8141006ac031c80c1001d6a1ac079d81c2407e81dc036ea120107a841de5064b15a41d790a3961a9d0e810a399b85cc000759cde86a46a0e281faf0dba83805fe41eb0) (cond (Nat.blt j 36) 0x11833a606b90187e064e41a62064b5cb8200192b7ae00380916f201f2c7ff07fc82b03c06a8193b95dba3a041cb1062f9cae55370ac17ab5dff0016c141f2118293b062e41d41cc1ae795da43a04e800081cff0aad8416a0c1f277fa0e13d007bec1cb137f06b941ee706b84296d7a82ab72706fa40169081f260e3073d81a7007c802a20061a9a88193007bf81efa341ae037e002fc292d0a3e41fe5078e41ced0a2bcf073f402030ab80292c0054310041fe3073ac0185945842f0207ce81da8073b029b30a28828a007af81b7a101eae0ad068f80141f210054312044d849458c4fc28e40e20a0e41fe67b2181ebe07bc03074a820a41210ab0af07be01a3167d07ef028a2072d95b4f9c1ab676442e6b3072981a6200287f1620e10a0e1d1c1b6506da4187f07bcc287d07ff01ab907cecddc187e202cc1936005c01fb80ad1801331220a3845802fc28367f30d95318042abf07ef02c01ce41828f00c2802ac1ef41deb836e9d20107bac1cb3678062cc1ee70a1f44d55a1cfc1ab10036e90e0195dba4a041fb27ec002c81e3107885ea429ac07aec18ea063cc007ae84a42a240a29804a26b800ac8183d01280186701286e7b61a81011fee7b21a81011f5ff8047c1f7011ec1ab2011e91dc0479066b4047806ac4047706ad00476464011d50d404740678c047306398047206cac0471 (cond (Nat.blt j 37) 0x11028360a407ad0d076a8390be910a5c82b2f2af074d81f418620eb9508072e54ca410160e72850a5941da738296f0acb03a4388287e07ac440ee2ac074cc7f4bdcbb0bf0183f063903b654201073aa54f70ac14004c7007210204296128296b0c29ab0788c1e3b0739c28e30ff3818e4ca75329041c3a063901f80402fc38c44fa2018be06bf41eff0a1981a7406dbc3ac3b82d4025d490153f0a02c28730638a1d770ac10638028bf00d14296616c07e893ac1efc06ee01fbc1f41bb069c42a32503a03ac3a839d4f41f96c15902871063801b6e072f80150c0010a2f53a42d1d0f042c1537420a0428bf07ea402429620a4d028bc075e81f2c0818b57f70730a09802029610a2ec1f2b0a4cc1d7907dcdfb41f7d0a8941cb50ab885942afe0a58c1f3b06a942e7fb210a410eca76804286c07dbc1f6b5a906bed4d9dfbfb7086410a1a4cd4ddc8d81cb60a2e938b29d0c6410ac074d418760770954308041a360759a19370ac10a2e401770c28b4081ff407db0293a7e607c90008292b141d7100f175381f320609428a800a9531043ac1e27082bc1aeb3a9775681f29063f828f92ba07bf45ac017330d0ea101f246018fd0b42b9060882a000e31722cc0ef0f10a1e01ff50af0a2e428af062841d270748ca073ec28b3242cc1f2706efc18b57e107bcc1ebb682a3d95a743a042a3e72916c 0x49181b6b06dcdf80533806ac51e32e190a41863a21b04192195b863a056d0fb4007a0600aa94292f0ed0ea0c2af006b84406bbc287d0728c075f0790aa90292e16817f06aadea81aad06bb83b02e02aef07289eec58e5b6dd281fedb72904069c0aa84292b0a6d57e4287906bc81aa87a7dc74309041aa900dc8750439c182a071f44f0193aebfdc7a041b2496eb74a043fa596010135161d50a4b41d77075ec5d19fc197607bf448c4884c44d41b3f5eb0eca8580428770a1b01d340ec8658041a403729d41242826dca742904197b076c4cc02973065dc186207dd42f0197f069fc1d6b061d02923061d418efdc864290418713b25e8063b4ecc0083ec03c1a4e7fd060dc1c02a685ec0a6a828660ea0e512912d0a98018260b2061803e41cfc00dc213055a090759480a5cc2925076cc1d73074b41cff0ac882c83b71da010fec768041f23dca7329041ffe063b55902aa60a9c01dac0a4a029240a3e82926060fbb1d04241864a73b042cc1aac069d8186bda86429041b2d061acea8a90006109fd4182f0a0f82a97901ea806584296807da80181804060b8283d0eb1637f40a90671241200a3cc192b4b457c07cbc1beb1e543a0a1074a42a800c25b9003074e400c490008282f01b4c27ef060a418828380f70a4069fc1f2a00e1428370e50818ed063b028eb07bfc1e2b069f96f43dc0))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x42f5d0f70ac186dba4a042e81ce406bbc9e4192f0a8d3b7f29e8106dce5bb5d281069002e01f7b2e95e80a3f0007b07c06e0b706f07d0a6f81db40680a5d01dbe0a7886f41c7a0b21b22429fe0a7e829310a2d03b2a56011c1b33062fc1e2558187e075f45b018f7edfcb9a05fdc20bb07dd0eed0e44d0d8dfa000790b407816a076cc296b07fd419e410f901f2d4f300db873065b61d281064dc1ae65800760b10771e50aca41db00a5a04fc19f11db06be028b406c984d000a6dc70aaec2abd0a5943062dc1927070d5cfc00730a6d8180296c076d82b6907db0a182aba0a5902372064986d9cf800730ae076b418b6c7431090429640a1b07bc28626305bdfedc70904ef21b71d281001b82a82967076c418fefca742904293e076b01f6c62c5b91380a3b4ee4ae9df87b50c7082c1077c61b710e810a5b0006a1a01a10a88c29ad5c2963076b429b106c8c18af077d42063e8293b07da4183826606decfe060639c1d6d001a9c0690a5881dac0acfc1f6217407690293c33d7340679002a190c11ad00a9433041dae0ad941f787b11a90aab82938066cc438b06dc01b787e50ca181ab7a8642090400670a11640a1c06d418690bc3f37f90019419180660aaac2935075fc29371710dca838041afb06ac41ae606acdec83c81c740018d5075f429350a4ec1da90ad801f737ac17816d1a4 (cond (Nat.blt j 40) 0x41a65078881a252360a3a81b70074c8190187346d3fe95b874a041d25002f81df60a6d87a01e240aa34267c0c00bb0ad9028b707fcc18ad0738c29b9062c81e3f002e82b83dc1f621a513e0a6d01e2222dfedc329041f630f10a0a429f51332260ad888b47e819fc0a8068941fedfca732904186d6254670edb948042938424874dc3b0619370ec10a6c429b316e8f70ac1873dc2b04bd652e1ce81421073e800ee0b10ea7e306ccc8c81960078d418a8002c81dea07e1bc0a6a829f45c1ff22828ba063d01df007fe82afa0659026700c00a2ac1a29078d44f829b106cd419a61c00a20eb1790a6a01dee077d87bc7c41f41be05fb06e90fec1ec30e77e022622f076c01e30078d039819f60a6c0193f86dc73a05ee019ed07f8418af064f0186243c002803a41ff60abd81960843dc2b065bb6128106cc01ff800643230438618f70ac1064e429aa078b828a0062a81937060f50dc00a80a907c0aa0a7ac1fe907fbc29a1077bc2ba6077ac6cc1b610778c1da100a643005fd802a18dc1072fdfc020a5dc1fa52d994fa800a60a50a70797f41f30a49c297e077a02b7b072f06c01de00a5e0de41c600a3cc79c19f10d9903b729e01067f42f419ff06b002902942fc28c1c3e0a3c419ef0a0801dbe0a5d87941b34097bcfbc2f8306bcc1964133073a800a3076f429750a8dc1982ec00a1 0x428f3220078c41e3b07fdc29e90c18b347c18193a064ec193d064f000eb20293017e07eb9b06fe85dc1f34003a43e0700edca60450648c1d3e0a4b85f1907eb819f70edc868041a24003cc39836ab078d81ff20a79040a4b17658421a041feb07eed1e419390a8d419b02c1924002541f3607dd01a2d6b00a8d02836004b1423b1bb1c29fb078dc025d4c41081f3407dc81a2b0a8c828360a0c028f417c63b067f4296f065901c6c0a79800ee0e112a076e41a74078d429f90afa86f42ae222a2291f76a612500ba760041efa075f8be029e451cf50b01cba1a0225b87dc3b0418fa47a1761b83c19fa97da43a041f62065802a2a0a3c000eb1261b41b5381e231c28e507ebc1f2f0a0847cc1cf3061f82a2d182b330a6ec24780c192c064b4192f064b801251b31b416c17416b2300a0d01b6e074c81b6c121002f03a84902a7d065e07fc1f2f07eb47c4187c7381f0072a41976069841cf900dba7104197a060d81f7206da818f5a8dc74a040121247e81f2407ea81f2a1ee061e50901fe4070e90c01dae1670a7e11cc1962002dc39038c48081af071a46cd9f01bf507d9c1fef072acb9c1a200a89c1a6a0a7dc282b0a0945c41c7d6300a59003b619010718029ba14efc19f16273bd2f0071b818774220c282c42e517430a04193f078b4f7f30029bc10bbee3729e81002fc3843ec1fea)) (cond (Nat.blt j 42) 0x4293562452d01c0600a68c1f7e27906694297822606999bf9398d902864005e9022d229105302a3d0880abcc1a337240a1ace0177991790a4074a88a01a641b10aeb07a81ce0fed95490428a322c4501fe0a5ec7ed2ac186d2280f15335429bc005ddc0a4c81f3007fb02b3b3c2a280a5e94a14c01a621ed005d9559b2290dca738048901cb01ee0dba73804c8c5068fc20020a4c81f645240a89001294c4d9bb82861073f4bdc6ca74209057e41be0007e81cb753e7bc01416f1fe2223fe2c2ae8068a1be4abc2860061903068e878088c7c803fb6dc10a5bc016d2f2a753109048ac29fd67c072b429b0004c4b290345ac2b294271353731b71bc1e10a5a0293a2210a1d87fc7ea54e886c10b600fedb5041ca4072c01bba0a5b1de03b6586011eb47b521ea85329047b4183c1f74eb00eda8604a982fc29aa731a20b061f710e810a89c00c9f000c2b7b0050a9a001429f30040a8e800c2ba60020ae9c00f31200644429640a4e4c07cfc79c8e906b8064b81fe907cb529c29f70659c2a632893fc068b81a291c282506a984068b01ce10a7ff6a10ca410a0d8021d0d81065cc1c734a8003c0e35ad41fe64a40610a5841f3c237181a263ea0a8c29971cec10a3dc1e790a4d478c1a2a00531000453f70eb9518042aee1312223e5dc73109052e418eb003e43ac3e0221ac0907f851fc193f (cond (Nat.blt j 43) 0x1205076c828320a1f018f00750afa01d680a7802a722bc42f070902e990e010a0ac1d2da6dc74a0403b6990157a001f41e85c05f41f86e52267641c3606f0cb981d64374068ad0d9cd41b230678c28620a28bb7f29a815780779c1d291b406ffc007b1b7266081c341890a9b0007b17a1b60709c1c2507afc2a675b007e8c1cf73680a7e889c1c7307126a00fba45049941a003f6d08100dba410401691781b20721760aedc1a26061881bf90acac6b428b70709c28a3071ac3e43dc1afc0fe95380657b5d281006bc5988f82872071f029e5073b8ca425cc420108017308ba09c01c220f6001b458c6b0286f72823b073d48fc1e730c491af03d43b618e011a71304395a5224001bc5846a81bfb1a5734079cc193d5a40a8ec8901d2307dc41ceb23eedfeb8a0429ed001b01b45b05b84fc80709429a52335fc5a207ac45082a3d3630a1adcac9b44f41e711a3005b44f81a030a0d09b1c8dd0e886c1074c4006606a0651690a6b41fa82a3066bd3c0398286e067e41aef067dc00691a416a06513b0a6b01fa72a2066b82ae34a70ac8c193a075cc2863db8742904197a074b82a626ffc74d21b04282f073d53b401630662029a90a5f88b08a81a6c06ea03102b200a4f32e1d4a415310a8c400641360a5f08a81a6a17a0e00a1c0980c9000631610a5ec8a41a69315410a04014c40c1081f33 0x400c20ba0758800c7e0a9c00c82390031c1cbd0031f50a1b800c2d41ff500323b003108d801080658000c773a0031a70a1a800c2cd2a800c8e000cbb40082a650023800aa1af0ae2bd2b507fc828b80c29f10a799db01fec2742aa2ae0eb8638041ab363c16d36d5e2006a42a429c6ac2b079c1cb80a7f4aec2a31276074981bee067f44082c7f1c1ab2238074b89f4aa428f20a0070e5bc09b42aaa6260a8ac3e029018bc1600029c2ac29879832752b2075c428b507fbcae82a300a2943ae9ce010d3ac1e41ab0075d08d8197727b0a3c18901eb20a8a4fd818ba32513e0a10a20aaa000a51e40a80a92732b0075bcae02a2e070d41c611c3ae9d6010c20a9e01d72491fc01a80a31e2065d0ddc29f20a6c41d3f065d49e02a736210748c2a260068c6947841cb20a7dc1d2006fa0ad42a2b070c14ac2a720e97538065fae9281074801809d42a235fe006881f770a1f42ba2070b42a6f002886f42801f868c5d42841cdd070e9626c26b))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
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
