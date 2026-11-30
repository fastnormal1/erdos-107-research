import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,true)],[(583,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113e00ba97604012400ca87004012200ba8700407c0372d881004d802ea5981004d002ea5901004c802ea588100f00ba7640403402e9d88100f00b97640400b400d87620400b200c87620400b000c87600400ae00b87600400ac0ea00a87620400aa100261d901002a0000007c10098762040000007f040372d481003e002ea548100280021d9581002b803e1d141002b003a1d141002a80361d141002a00361d0c1002980321d141002900321d0c10028802e1d1410028002a1d041001f80261d0410019402a190410019c029d904101300a754104044025d5141002ec031950c1002e402d95041002dc02995041002d402595141002cc025950c1002c402595041002bd100865410400ad4c01d95041002a802ea4c8100188021d0cc10029c01950d4101f00c8725040740321c8c100900c7621040106008642404011d0041c00d70026004c000003c1008762404040021d884100e008752604030021d490100a008752104006800c742204006600974240400640097422040062000009f04021d090101f00764260407401d9084100184019508c101900743270405c01d0c9410000002bc100a87160404801d0850101000742120404401cc840100f006321204034014c850100b005321204024010c8481007004321004000000bf0401d080810000001bc10032102040000005f04000013c1 (cond (Nat.blt j 2) 0x402760ba94380402740fba9280402720dba9280402700ba962804026e0ba95280402340a8752804026a0ba94280402630da74280402610ca742804023f0ba742804023d0b974280401e80ba64280401e60b964280401e40a9642804023a0fba9180402380ba96180401e013a09876180402340ba95180401360987518040131098651804022e0ba93180401f40a8731804012e09873180402280ba92180402210c742180401ff0b742180401fd0a742180401fb09742180401a60c642180401a40a642180401a2096421804017d09542180401f40b932180401f20a832180401f009832180401ee0b732180401ec0a732180401ea09732180401e80e632180401e60c632180401e40b632180401e20a632180401e009632180401be0c532180401bc0b532180401ba0a532180401b809532180401b608532180401b406532180401b208432180401b007432180401ae06432180401ac05432180401360b009876080401aa0ba95080400a909865080401a60ba930804017f0a7420804017d0974208040125054210804017c0b3210804017a093210804017807321080401760632108040174053210804007b00fdcb404007900edcb404007700edcb204007500edcb004007300dcb9604007100dcb9204016800eba9404016600dba9404016400dba9204016200dba9004016000cba90040 0x59cba7109040363f872109040361e87210904033fd87210904033dc8721090402a70fedcb80402a50fdcb980402a30edcb9804037a0feba980403780fdba980403760edba980400c294032ea14100dc89e4372ea601009dc3f72de01009d43f72da01009cc3b72da01009c4372e5a0100da03eea5a0100d983aea5a0100d9036ea5a01009a4372dda01008fc3fa9da01008f43f69da01008ec3b69da01008e43b29da01008dc3729da01008d43ee9da01008cc3ae9da01008c436e9da01008cc3725da01008c43ee5da01008bc36e5da01008b4ca82ea5da0100ac83fa1da0100ac03f61da0100ab83b61da0100ab03b21da0100aa83721da0100aa03ee1da0100a983ae1da0100a9036e1da0100a88b803ea1da0100a80af83aa1da01009f8af036a1da01009f0ae832a1da01009e8ae02ea1da01009e07c83661da01009d87c03261da01009d07b82e61da01009c87b02a61da01007b43f72d601007ac3b72d601007a4372e560100b803eea560100af83aea560100af036ea560100784372d960100ae02ea59601009806e8261d9601006ec3f72ce01006e43b72ce01006dc372e4e0100ab83eea4e0100ab03aea4e0100aa836ea4e01006bc372d8e0100a982ea58e01008b86a0261d8e01006a4372d4e0100a802ea54e01009982a1d4e0100680261d4e01005ec26194e01005fc372d0e01)) (cond (Nat.blt j 4) 0x1007b7b72a0e41007b7b6ea0e41007ac5a7b2ea0e410059fb2e9ce41006b7b6a5ce410079458f2ea10e41005872e9d0e410069f6a5d0e41006972a5d0e410119bb61d0e4100fff29d50e4100ff721d50e410129f29950e4101296a5950e410128c7b71d950e41006bffb2a0a41006bfb6ea0a41005cffaa5ca41010d7fb61ca41010cffb21ca41010c7f721ca41010bfb721ca41010b7b6e1ca4100fdbb7218a41003f72e9d4a41005f43ef2ea10a41005ec3e72ea0ca41003df2e9cca41004f7aa5cca41004ef6a5cca41004e72a5cca41003b72e1cca41004d6a5d4ca410069f1d94ca41003a72e90ca41003972e10ca410058ffb6a06410058fb72a06410058fb6ea0641005842ff2ea10641005972e610641002ef2e9d0641004ec2e72ea08641002df2e9c8641003f7aa5c8641003ef6a5c8641003e72a5c864100eefb61c864100ee7f21c864100edfb21c864100ed7721c864100ecc2972e1c8641002972e908641002872e108641003fffb6a0241003fffb2a0241003f7b72a0241003f7b6ea0241003ec1e72ea10241003ffee610241003f72e610241001cf2e9d0241002e7aa5d024100debb21d0241003bc1b72ea08241002cfaa5c824100dd7fa1c824100dcfb61c824100dc7f21c824100dbfb21c824100db7721c824100daddcb87209040772e908241019cb84209040 (cond (Nat.blt j 5) 0x4033b651740b04036b631740b040575621740b0405e5335657420a0405e3365637420a0405e1537420a0405bf3af617420a0405bd517420a0405bb317420a0403a9617320a040339637410a040337637210a0403a3617210a04053b315420a0402e3fedca890402e3fedba890402a7edca97904023dfecba490402b9feda8490402b9feca8490402b7edca8490402b7feba8490402b5edba8490402b3231ecba8490402b5edc98490402b7eda98490402b5dca9849040229ecba74904026ffea974904026dfda974904026beda9749040269eca9749040267dca97490401fdecba6490404bffed85490404bdfec85490404bbedc85490400c9fc02a614c1012dc9d47cf2ea15241012dffb1d5241012d7f71d5241012cfb71d5241012c7b2dd5241012bff69d5241012b7b69d5241012afb29d5241012a7729d52410129c7872e9d5241012972e5d52410128c8976a5d52410128488f2a5d5241011fffa1d5241011f7f61d5241011efb61d5241011e7f21d5241011dfb21d5241011d7721d5241011cc6af2e1d5241013f7b6995241013efb2995241013e469f2e995241013df6e595241013d72e595241013cf6a595241013c72a595241013bfb2195241013b772195241013ac5df2e195241013a48cfb5d952410139c8c7b1d95241013948bf71d95241007bffb6a0e41007bffb2a0e41 0x101bb256a1ce8101ba996a1ce81006f4fde5ea14e81006ee5aa14e8100fce5ea10e81017f99661ce8101acf61fb0ac101ac761f90ac101abf21f90ac101ab61fb10a8101086ea350ac100f96a5f50ac101a9f21f50ac101b965b5d0a8100fe4ddeea310ac100dd6e9f10ac100eeea5f10ac1019f4dbee1f10ac100dbee9710ac1010a5d9710ac100daee9310ac100d9ee1310ac100d9ee8f10ac100d8ee0f10ac1010c5d8f10ac101ab6a71d0a8101aad9ae1f1d0a8101aa69b1d0a8101a9d8f1d0a81018bd9961f150a8101a8e4edd0a8101a854edd0a8100dee5cea0ac100de65d690ac100dde5ce90ac1004ecdd65ea14a81004e65aa14a81004de4ea14a8100dbe5ea10a81019c65a9d0a81019be569d0a81019b5969d0a81019ae4e9d0a81019a58e9d0a810199d965d0a81019958e5d0a810198d4e5d0a8101984ec594dd0ac1017fe1cb506c100bc6e8b206c100dc4bbeea3106c100ea5d97106c100baee8b106c1017d61cb106c10108ddb108681018d2a70c868100cae5caa06c1003be5aa14681003b5cea1468100c965e9c8681018a9d60c8681018a10a0c868100e958dd4868101884dc595d08681017fce858dd08681017f54dd08681017f8dad95cc8681016994d908681017e90d8c8681016d61cb102c100bbe5d2a02c100bb65c6a02c1016bdc86102c1015e1886102c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101f92a721da810139eeb21d68101ffa5aa1d681015876a3f92c10158eea3f92c101faba1ff92c101fa361ff92c101f9b21ff92c101f9321ff52c101f8ba1ff12c101f8361ff12c101efb21ff12c101ef2e1ff12c1014a6a3fb1281014beea3b52c101edb21fb52c101dbf1d7b52c1014976a3b12c10149eea3b12c10149f663b12c101eb361fb12c101eaae1fb12c101d8e1d7b12c101fb6d97b12c101fae197b12c1012fea5fa12c101f9f197a12c101f9597b71281013ceea3712c1013dee63712c1012d6a5f712c101ddb21f712c101cbe9d7712c101cb61d7712c101eded97712c101ed6997712c101ece597712c101ec6197712c101ebd3e5d97712c10128ea5f612c101eaed97612c101ea6997612c101e9e597612c101cfb21f5d2c1010c6e9f2d2c101e86597292c1010b6e9f212c1011cea5f212c101bbedd7212c101bb69d7212c101dded97212c101dd6997212c101dce597212c101284ffeea31d2c100ff6e9f1d2c1011f4feeea3152c101dae596e12c101da52cdd96e12c101aed0f65d6a12c101d96596a12c101d8e5969d2c1011c6ea350ec1010d6a5f50ec1011b4faeea310ec1011c6e6310ec100f9ee9f10ec1010b6a5f10ec100f86e1f10ec100f86e9710ec1011edd9710ec101cb996ea4e810108e5d6a0ec1010865d2a0ec101ca5952a0ec101bba5aa1ce81 (cond (Nat.blt j 8) 0x1753842b05df0073196c421a07b725d2410fdc9680404b90ef0680697ab3693631b10ba6108042e994201edc8429069b1d4681a6c875a05d61086810150fdc4280418b80169003b729410fdca98043fb6a6017ad5a96e76ad6736615eb5b92eb26f0e142f14946e9f712c139ca0ac03fb61a017a312dec421090400e34a90fdc868043f721601061e4f386062b1ce4031d49012663bc2c00bf4d455b9ea71d46812f44703ba76a27b710ca411e7a96c43b042594c601096310804cf8000dc7450458aa57712c10fdc768059d91b92d002550d01735000310c9c1a93c42b06a5710ec176f731c85210904a902594860166f865c42b040edc420907b71086413232bf09651080405f1ecafe8b0405efdcafe8b0405efdbafe8b0405ebecafd8b0405e7edafc8b0405e9ebafc8b0405e7dbafc8b0405e1dafed8a0405e3bafed8a0405e7b9fed8a0405bbdafec8a0405bdbafec8a0405e1b9fec8a0405b5dafdc8a0405b7bafdc8a0405bbb9fdc8a0405b1dcaed8b0405b1dbaec8b0405afbaedc8a040573da9fc7b040571da9ec7b040527cbae87b04006083b7e1da8101dcf6fa9da8101ff373a1da8101feb6fa1da8101fe32fa1da8101fdb6ba1da8101fd367a1da8101d9ee769da8101fc32b61da8101fbaeb61da8101fb2e761da8101faaa761da8101fa13b6eb21da8101f9ae721da81 0x1060d801c84001b3c972a057d806e9353cca9dffcc129561062ac3898cd4f45d50a49ace6636eb7ab3ab09842180771fa12c106300c8423049a8d2387760fea96804d0b9753804d07c3aa0b6531804d9596610e817ece84320906d725ce81517320a0558406be0fe536062802dc28403f729013fd23f00a9843058998d82fc3801822098420804df41eae5f212c122c0b97518042d9442013be01aac03b6a14166000eda75052d470790780ae00dc76604187600dc8650403f721010f667466c57a1a8b97dc4b04192e7790972108041ec0639082c9fd5fcd08c311624183b501d929c1fc063815dd9dd108bb69d0e410fda918046a9c421a0418370724006a05f4065a419675c19362387a01018ee4fe00c8321040372a1410ea06f6e26b06284a0074019958c57c5aa44cc400a974304fe8d13406d3e62c8a880b9651804c9cdb5ebc42405ee13072e062f18b9a98025d0d0177feda7329048eda9649044bc3f6a56010673e02240b9653804c85eb5ea6569d0e81b5ca73a07b729d24101aac3f6a5a0123b6a552417ab6e12f9018d9781e0feda6805f6270fdca6805d00ca97105a0ab0b74ed4e9060dc3fc48c1b9c95adda94ffd844d064d01932edc431904192018bc0bc9965d0e810ba652805f89dd9e906c93d842109069b1d4e811c01ab27b6108641265b21d68196c753a0659710ec1)) (cond (Nat.blt j 10) 0x109706632c0bc060f0b9019de881a01a418620028d5a4b2fd17f5b7064844e1aa56cc7ad1fdd8422e30e10bb3e142106301cf9cc02891f8b81aa0a0a10790a507b6b82b0652b803faa1415672fb061cc5f56d418ff1360a276ddcea96a043f718e010fdc65804407965c743a07fa10ca41072004601839439373fe84209041c000781755ad063dc4b99fd6a47841e51d5abdcddff419f206784307064a9cedc02d94d010b6060d8ae0ec9dd807e50771735a71bd7bb06597b729524167c1be4725e66ac218dcae87b0452b596a842a042c82e5886013b100762110418a067001dbdcf4eacea419e400652160407f3067a00210c9415c29996a10e812ad060eddad4ea10a813a6b6ca53a04182901b901a85995e86c1ebbb729924166f1b14655b967d0a00aa10032e5c4106b0be0e30bf28032a580107f2a701b81a06607d0a752c2e06aa06516257a063903ed9b15d86b9188a916d99f1c91cd9f348749d063a4ea753290428c2d94c2012a5b29d6816c2e87fc2e51061a54dc84281557800061bc18273ed71d0e815806fb3e30606756fd73a842a041fadb29ce810608dfecded8e610a8107a73a965a81b040690d89e02e5d4a0174d5ef3e563f1355691a117f42d66f7290ba6518041c09e1000ca962047cc2b82b6db25d6816c01d440c119485d02c1e842109042d94860165a842a040 (cond (Nat.blt j 11) 0x10075211043cc7842e03d656a10e81063063b91880069d08721eda7319048e08b9ffa5ae9ce8163ba72a0418e200192d0649d0f50cc1d54a42e9d4e0193ba72a042f3b29c864101cb5ebc1869064f44f84e1dcc03f729c100fcba50403fb2d8172200eba850403f729416d6988f819b00680fec7680403b1d14161519df8180e919f070a31a7dc7fe4b07f710864126e5b10ac109621080403b10641760019ee5706be6b237e67606885fd801d480c1096520805736c36a062d90a9fd81885f16882ad4c5d02c1172fe4210907b208424117a3a5b65c42b049818ea086810db65380437298e01dbfc86a0699710ac16ef0ba653806eb71da81001a39063a81878167b97c43b040310c941008955b4032e5941061990eb2e590e410096512045ec18ae0db9518046763154ec182b7e143b1693f70628ee5710ec195b873a04bec87329042d001b921b840432060a15b85d57994e8036e190106095eec36d94601434162cb6532906d9710ec1061e843300ae5f4016c55b418a52c6cdaef6ffb228173853437026206081ed8313542c43016f13e5f6322061e3b10c824132d0ab5f1014c9ed18e018ba06b3ea09653080400a8421804ed44c02d806ac062e1ab9ad03b450b60ae1270fedb98043f6e5a0113b1aa1ee56400ec8750407606fe6aa6ba0a41a05f456a4a05b40a51ec302ecbf83941876 0x12a14e552b5251e4dcfda9a0419b4065c01aec0dc965804791094d0a00f053953d173060a4bbc2e54420113296c842a07f7210241381994c82e6569c8681ca7e42b040069c58bc21e266d5af064dc7841ae5001832060b81830069b9f917a82a46e802a594c167d3bd6312eb3bf7d894197300ba84504032a10c100da84505bb9ac9eeda7409043f698e016e200eca850659690ec15f806591fe87a7723f92c150029d4c810b963080419350b963180402e58d010dca538054b18e9d4a814ef5250b9310807b6908241752841b064e948681965a42b0729790ac10652108041fc07ad5b3066a46a880db96180436e58e010db9658065a9d468196a753a04e88ac12e99e86d59f01930965a83b040770069a019a20fda938046885f02e5e956ac2e01a9eadd8c19419a3060cc18210fecb98043fb2a6014589d4fcdf5f6ce00542120418e80639018be4ba0b41f8954a83b055c565651fc124064c55793f7b2994a414bcec8420904021080c100dca640479e9f721281edc8209043719460147265c843a0418fd12f95ba73a044c29cf20ac101d81d89b77c00cba770403b2dd415ec17153036e00ecb85045a9dcc1aa6069d465f95372390638c5b25a9d0e81066f818f6063b83e91a98ea10a8106700cba67056d01a49c0ee8184ff803b211c1717001aa1574065f018680ba75180769fa12c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1061fc01c841410a6a6c721a044c371f90ac1c73e42b069b71ce810019ed6737e17796ed4a3063f4c659720a05865c8281220067942e98820126c26b0684e8a6c421a0699710ec1127066f83fbb1d4ca41a6dc75a0400679419337f1062e41982e594201330a96dc4b04afd695edcaa801d88041a96c42b042e58820101fe45803b83bc3c1fc572c19fd0aa7eb302ac584d67532932f069ec1ae96f760a525063c49dc02594c810096534059ec03219541063a019a62bc064b818ba060c840c9a4e98ee019e426aed8420905d9cdd44e8010a88006b940318c84166e4b0277481af562626b014fc7c49c09f96b407f05fc1370e50e60e77e83803b6e9c11377e1067cc280c95bb4e66b00edca70428003b6e80123f06cc819e906694261486012403b721c12ab0fec858041922062b8187c526a95dc3b049c49b80370c941fdc210904031084c1065809a36a550e412419a900197c06780be81a6c2f4660068a918050648818760f92aa53012e0e96700e0100061844a9ed46e01ac19ef067ad3241a292f32f962f77d73543f363069adb841ae4062e4396e7721a810e51d3b819be065e83064807b43dcae94b99b839ee771da810bd001a626a606683b610ca4142d0aaed8732904db81964fdc4329043b40062d04808e899c5a54b08c40061d42d1fd5fbc18ef0fb96580479802e595011bf1e3 (cond (Nat.blt j 14) 0x13b812e0b9610804006ad818ba063c99a8ba479806ab44d8d372306bac5e41ba417a00feda204187006ac1c81bf0196a062b0d00da96404b47376167d068f50dbfecaa0441e5217a036994601081a214f14b742b2f701bf01ab8061b01b7f175065988470197a0189cf81a3aec8432905afc781ea423260bd078068d52063adba46c8196f067857a58ac4010a89c88ec9848fc2e5cc60112d5e762906531080403232eaec84219050981a6e2270019e557b2e8069b4006ddd9c0da019e457a00fc74507f1084241069a80061bd9ec6d818611641651660619c2b4284288a8cb841a730feca6804481ac83fc1d81aaa070009865005bb419a7064e4187732d3336f106ae459c900edc430491692f9066f96e96e1cb91894223068b02c01ac1a281418bea6dc85a05aefb214ca41065802614c2015f500bd59c8ab8ac52068538420a0425d4c2010108cfe49f95ac04f21ab7930608818b6081baf10017027c1fa56f569659721a041a3e4385e00af00183366b1a872d42b505b50fc1a2506d0ae0bbedc841904291f067f0a8435be068e839d8e5d4a810e200197a0975318046e801c84101639721a042e9886010ba6318069b214a81a6c853a049c9486102c1538421a0425d48601139c75e42b04017906090d398e5c82810b97208049e09dc2e98c201a6d875a050b0ca63c42b059f44f01a27 0x10763a927073f277401cc016a7214a810a80e03300e20e3001972065d018fc06488298ee003f6a14106fd042f6065941c818b1571eca9549047d07dc1dce43623bb9d875a04006fbc8dc18e27ee13db9c875a042e82e54860100196d06aa57dc19bf067f41bad161067a95c84b053e93d01ac19b8063d0df97d2e57212c1069dc02e54c8100b64340498019b906e8d3941972e7a1ec1cb5e84b05cbc187f23c06fa07a656a10a810b952080406f00763a807876806cc06f818b606fa46fc506fac1ab4068d80325d00107137033800dc94504af437258e01060dd38419333806ec064a019600621720723a407476406cb06e81be51bb227062c8b9502d9a9836e3354a006ae83658c2011c0329d14100ca845052bc18f74e90a8420804e7fa36e942a81b07fa10864138f411007eca4219057963a42b040064d9806837a062a0d8c500ca847040372114100dca4504192549c8cfbc0063e8193200a97450531f80628c494032108814b04bc4be0fec96804e060ccd8650aa02c122300c94220725fa12c1dc9e84b043725d60101ad418f15f5067dcab8b75cc41af7062e41bae00cb74705a36c1ef061e98d8606388973c67233a00cb841053bd2cd2bc1a67062bc9e09e49b98dd7dc319442012794a20fecb68072dfa12c11f71604fa3ce636004d4ac9afc372a5a014b03be7a86726f22ee133)) (cond (Nat.blt j 16) 0x41ca526f57406af17e8afc02e10c01068dd79c02a10801478065a97b0d070f43b81a81b361c98403a9088100e84220403fa914147700fe845051f0bf8c9cfb018e83212a12f306bd01a01ad4e610a81072068a4006b881b300735e61c193e0e83fa064a16d019a81818be0638bb721024162f2fe0af326b6c843a041af053b842a04a0af0688c18ffcbe875a040065e438cfd56bcdbc28c19a306af41b2b06e5e196b875a04193846c06db81c2f0a027706489ab83ec50acb6c875a04a98bb0be002a610417206f8065c02b725f90ac172d0eb0e023901bf3b2e5d2416250b97218040735070881c70070fc0190c9410650bc7b006dd8193806fa02e8fb09bc18fa36033006b901aae632b73c42b0419f900b7430041a2068bacc062b818686f66f04641b70a27a40d18819f20a562ea95c42b041aff480730070bc193e0087403041c6a070e4cec1abf62906ee42dde9c1b6f1fd773364065d5cb4562b067bc680685e95a9c1a7f1b50dca9380468dcfa4e9d4a811f21a45ad1a893a721a059f8006be41aab224b6c753a06db214e810eb0085325043a439c072760b801c62070c4ccc1ab7625067b402a5944177406ee81c230688802a55041068a41ba706ebc2acef42b5df41b651f3260063ad49d400ba9600419e4276064818801af206a985768339065a9c885945c8866102811fc069842 (cond (Nat.blt j 17) 0x41a2706cd42b148403fb514100dc755042d5e8dfc71f6a5681067d1eb3fb61024100dc8510429802a5d4415af7bb769066e40069e8182a06fc019b206cc86b01b3e06cb81ce932314ba44d01e8b4667f23e306fb019f427c083f81bc41fc01dc5edd6b65add4e81367066a01d8006de4a91ea403fb71412e506ca81ac2882847ac28e14f90ac116b16807f0a7521805f896a08b9d9b29fa16c1066d407a6071cc19e2065e830b7624073841c83a8407312e060881be8066a84b10f8b84196c00a8425044998c569569d5bd5e56843e03ac19a1063f50ac3b1f843811e43b860f01c3bc8401b7306c9490b12cc070cc1a310f53c3d82cc1b35665069a4006781e91e9819780b5622072fc1c03a250ea0ac137c62712b7ff06f9419a712943b2be065a40261d40100a8750052c4198197d4c4895ad5d43d039c18f94270e80bc06fd53fc3ab72ba12c147433a0eb00cba43043a4032e50c1241b6c06bf9086a02c1f84210906db250e8100a432507a9fe12c1068943a72fa9d68165ba43a043a01a3b06c9d8dc006fa98f250a8163b942a043fb18e01068c53cd1ac37194e010fecb58059c6d7250e8106be00066ac3d4399d851fc39c1971068bc1ba10b30a0427064d46009632304bd5572c7300e10fedb58057bdd84fa03d2d76a4e8113406bd03698c20166b12f26c063f4ea80066f019e807b 0x436e54a01db9e87b041b303b677a3bb001cbf5f513443706bc41bbb729001bae0759ddd0b073801c7c072901d6506ea81bf8074fca065fbb6be1ec1edaf84b042b01b260af5f0b6da43a065b690e81068e8365886017b900dba43043b6d960196ba42a04a0ac5f262406ec819fc7b41755ec12b72006ba00068f41ba5074f9dac02590d01072d81a66071c81d3b074a81bee068a8519506ab8752c0d4a819ea45296dc43a053324001a3a074e41d2806e881aac2b5da7f84b041c73523071bc036a5c41ed9f87b043b65960106de81be8074bcda802e594813f30eb9658041aa473e674a73d82b07b5fe12c1ebfda9a04dec3fad9601ca7d84b06dbb5ce810edca9807b73e12c1fedc80905cf710a81421c80b0405ee0eda96806a57612c15a406ac0fd9ba01b7a0003fb2d01066d04e09b41bb6181b6806db1ba01ab41e63336c183a00fedc00419ad4af061841c270fec86804ad10f420ac6605302c0068841b6507480ce82981b616e500e6534041bb2004210505656500dc8410419a806098fdedb21ce810b852d3c638ae85071ac02a5d5415e030877a338c7eda5a0694f50ac1001b3d0b45292bfb5086410097534041b35873d42b0419fc7b428b0b00019e1073b8ca41b3906cf41ba72dfcdfc56e48fcef819352337e96216a333f532840b045de9cf50ac196a521a05cf84a80))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x15a896dc42a05fdcfb40070881c24070a01cf606ca96a16881db7076981a624e2dc5e83b042067cc1aa90d1f198cce01aaf1c19f5001b285a04e0069801c22070981cf45a6073b81db5076903f848480fb06aa0372a560147a661336ca7e84b041aac136eba12c1dbeca9a0452f506be968001293b1b5da73a055e0c991b9ee800699c1bfb06ffc1c230f53c3f656e90e8100dcb50041afd06bd4494757b5672f028199fac1b757bf001d3e06ab01aee0f542047e516066b01dab075e819e2065a99c01d2467263066c0a50664c1b6606cc01a6c1e3007632105dac895cc51a10d17b4c42976f65b973a043d81bf606be88068d03fb65a01067943bb65fa12c15c3c2db290a81b5d973a05886602c10db6218043f14e800768819bb0607f90eb00dca43041ae80edb5ca43a040072d84068f81a2a634534066e1d0ed65380439dec597690a813f13f3001a35072d54d419b90e20f00e57af0e365ca42a058ee90a813ee06bf4fc18bc0074ac1abc068c81938660075e41d68c8421090530eca968041cf0066b98e01a381660084213051a41cb1069f7b60842413ea072b82fc1e049d8e81bba06ee1116600c64340419ff0b40739f71ba12c1066bbb2be12c100a9803042e82e02f6db290e8100dcb60041ae00fedb68042f76d7a12c106f894ee90a8106bd6d7290a810db521805486602c1 (cond (Nat.blt j 20) 0x17e84b14a7061b11b464a1c97d84b07f610824100d8423055cc4b88bf25fb52c1001a297f90fd067dc006ae81a386e406ba81cf006cb3721086416b106bcc1e20077bc2ac1a21501cb17a70097430041bb4072d1f901cac072c819be6e4067d96a018761fe4f53ff074e95a87fc59459896e66a46e006e901e01ae07e0079b97ca4b04365d4e010db97580440fedb38042bacf65ca8167b7f143e460001d32072b9ef81cac5b4db9e84b04ee85a9ab41b7b001d3006c881cac7bc072992f036594e013f35bf5e55b73f706dc43fb64e0193ba42a05ddf6dfa12c10db7538064f6dca81060d90dd0aa04281b72c81b07b7204241001aa6078067b9fb819ac0764e0462137074b01d28074981af806bd01af0dc82109041e3fa08424100e83250418097af2ad4af070cd6cd6e41a795a313e0c1abd061841a271303eb1331310705a50710db6528041b6c67e001d212ab070c41d275b53ae67f4ad5b7069dc667506b841af367b1e40ba7528072908424108f9d68553a806d67b06da40073f15e82ec2f01a02f8d65dc42a050e149c006ea1e80fd8e980075d41d2106cd56cc1cfd5ad073e41de2076c41c33070bcc07e6658ea0ac110306e9129c1f83b6a5601001cfe66c0c006ac5d060d41aad06c942b5294006ba02c0cd329fe12c10b1332edfca9a042c42c81b240ed9638042ce9d3202c1 0x53a8ac9b5b35f75eb6e56b90edb9680571664feda7ec4b056ed3a81c03f438dd4ea0ac1b6da75a0765fb12c14ab06e4ad069c0069f07a073ec182b073d41a7d72906cbc1bb952b463181da56f76f906dc41b6f63563700edc85041d2606f814ec1de60768018206f206cf8fbcfc12ae9cb206c13f0fedc81904eb919003fb2141068ec9881b02c40075073d81826526541bf2073c12fca9d05a86bc11ff01de206f881be006ef97b16d17803b6e4e0118c629b9ed86a049067c00072073cc182306fbd24bc5a56b934a910ed48c1ced069d41da106dbc1da9316c4906bcee9b712c156942306cc9ad16f091d6b81b2cb9eda6a05ab43fae4e013e53e6062812869cb706c1842c10b07fb704241015910e19c188005e142906cbffb108641ba7ec4b0401d2c55ebf21086410660739dfdd0bdd073841a69075d41b6106d8c1b2906b8c192b53e00feb85041cf806b988c7b6ff22c1075a54ed7c4ec9c0da7538064f69ca81474068c4006107389fc81cbc069901d7006cf01ce606af01ae2113c97f01db4075b003210841356e41bab06c8c1abd7e7538ebfdc8a04f84006cac1ab50d3e5e072f41e2a077e419e96f106ebc1aef7eb5b74e82db8c39440b41729fb52c1184cc0701cbd7ed072d41cbb0679dbb41cf706be41b3324806e841ae706adc1ab36bd5f746c4ed6ef6e106eb43b725a01)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1538001bf506ecc19c1cbd2bb069c5de5d844f01a3d067f5ecc1d2b1f562106bb5ddc1dab06dcd4f14c818bb53d0b9750805da818b653906fe01b700ab76653253d061d94cd45d0c2810075101041cfcfd843090418e32240a90ec9718054c7b27e12c1060cfe10c8241530001e3906f8c1a697710768c1801b6f76f7cfd8cc01cb53bb06ecc4d01e31077a41a2707f0748cc241cff705072ac3218df72108241066d018f4070e0bb418b201d072cc1a6776d6f553b1a35285f9062c7f21082412eb063c8006daff21cca41dc87329057d58c45fffb710a416f0001be5077841a6176906d9d7072b54a9ecd49051b7210ca41fc8432904662d5f12ee17b6ed001be206ee14072a81a3e7663b0129067f01cf806ea01dbe075e1506d8818a476452706ca91fd7e07e04c8706191ec14841cec00c87350403210c41378c84320907fb10ca41720b97d84b05bec3cd49549944ff0f60698c0078a01e2006e068e1cf8e3e52ff062801ca4074901cee2c1a62281c282f64f9ed87529054af713b0ac1fdc420907fb084241063a82d8c4201097310806db61ce81873c21b040077fc1a2f73514ef0bd81ce50075321041878c875329053bcac9bbedb61d681332369062e01c6c001b6d068adcc41aa30f7069b42801d21073fc1cf9060c4194180773372d06fc41b3306cbc182d52a5342a46fb 0x41a637f5075b48dd180de8187b0608c2994801d690fd65b943a04006fcc1ab17b906ee44065ad3c829c1cfd0de84ca98f5edc1deb06ecd5f03dc1b312fb2fe5200b94218043e8006abdedc1bb708196967b56e5cb980070c829018f406ab9ed81de653f06ec81bb4063d81cfa075e9ed15dc1dac54c919b9322b67c3c9330c84ed2b050f4037210c156f7fcfed210907fb610a41074a81bf20c18f4065801c7a078079067d21cf486c11ef001d3e36656a32dd875329041933273073a52e80070a81f01cf206a99eb818ec076f94dcb1c1eb63488c1da42fc23c077801ba8073e9eb15bde815c5df03855c959d5cc02d94481063bc192f443b6d4601566435062a959c1b32074c82061b15a861c1afe1bf001cef07ae0c9d5a001d0c4010bed843109040074f81d3a7e4068f01a2a1bc001d41cf3069fc1eafd84320904d546e6d7690e8117c001bbe075e832f2069f1e901db606df81cb0072073a0b9818e27a206da12f4acd4ed6e559ddb1dc8ba15a0bd55a41afa628064993acba4bac325086012ec2eb001bfe069e9e881db406df01c018e0073901ce607ac5e8158d2fec8429041e5591da55954e89a8590bc818e3069941a25feca749041af400feca505ee41a67074c47064bd3805ad0b01dab76d53956453a65ca73a04014c40814e2731a80b047ecbe197290e81060ed0caa02c1) (cond (Nat.blt j 24) 0x56c06845f000e1064c585eb078ac1d375b606ee41bbb077b55074f560749c1a6d078cc1bf57bd153e81d2306baca063c41d7d4b0674074cc1d39069e41b696770668c182d52d076954e06e89c84e92801e436dcc6010db7518041e019735af47ab73c82b051f000bd064b544f6073fc1ae71818ed075e52b0182f670064d41cd79c1d3107bf019b61cc4241c87310907210c42416ee6f47b24f406ed11ef29cc424107006fdc1b61002e019283cc064a81d2c074d0f998e98ec192c065e01ba296db84a04a5a047107c0dab53d41de9fec420904800857e318dc2d419273e3638065d419255bf074c41bb50c1bab521666b96dc4b04007ab4a6350b306494f858d81973181e01d95f019230e96518041d2e06df25bae1281064941abb7e14683a2074959b41beb092998a01e829daa43c81bad001ab876c06fc81e5aa006a50eb06fcd89419f30b10ec001ea8158c02b819203bc631065b91a41922063f96e01df80d96518041cf3068e41dff06f841ab77bd46437e073fc1d210748c1d297a996dc84a05685e904981db806e981ba44a146aa75c82b041be9661065b54913dc49000aa063e81d2006ad1ee9ef01dee06ed8657f5a0575063f84064f9684233816d06580ce4007a8c1bf50a9063e41ab37b97bb077b41bb5073fc557e57f0c193d5a006eec6065b53d1e8ccb18fc3e4bf41aa1 0x1077853cc19356b346e530dbec86a05594006a95cf54e89b13ee5bfb12810feb86805ba54d15941b7b0628d49945c84281520529001b290ff075ec1d73065bc1d98a41cd4e1ac81d61068064bc1dbb4ee06358f1bb6e59241078c8406cf0ea83a83b81a1bd14f04e81c620ef67406988480369cc6010da7518041b2a5ec0020fb065ac1c94d01d3d075bc1d790778c1dbf4b306afc1ab5070fc0443e8196a0716ad06e624075b81d76181de2077801dbe532db964390659370ec106af01bf2564fedc30904df210b0c2c106b8819aa4e2003d4196506c52e074dc1aff781925076c5390c141901d7106ccc38019436ed96edc4a041bf043c135001ce50f30658c1a94b01d3506bf5c0648c1daf4e22a10f0cac10e20be06fc803210cc15401d94c416a35fa075901d6c6707599d4f0d6acfedc329041c29a75dc3b052e819a25be842c20b069cf70ac1fedc20904007ba0e0ea064e818548c1d2c06bd13063e81da64b95f4078d03259460167c741d3d074fc1d65796f9f841df506f8c6241c277e74b5065f529129d2ac6ad6e41d7d154d48affb720e41964c83b041dad0a8432c80b0489c7e000e5074e5ef450708df8d2c41935719e090ba73180580758195ee078b81d3a5b906ef8197847f4a24a65b496dca4a041c27071dd3f01d2506bb4c063cc1d7f4b2069f4182f0769e90f20ac1))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x152b078e9afc0071f41ec02e9d14107180032e9cc16aa061fc1a7307abcb80fdd4b10b41c7373f1af0dec54994954914a4f965a9086812f9001ae906fbd78c18f77b506c95ca019eb067955e9be95d5c9d5fae5f10ac1673001d41ea56e9071c41ca507a8c1ab75f800541020419f8069381db652206ba93fc1cee0949d6ddeb01ae6001cc6441db50728c5882f018b5078adad94881e25064cc5073961d710ac100c8753053cc1aa3069daec76a041aec3f8001e2100a751204c064881db006b83fb2102417a306563a751a053b80298c8c16ec752840b04192631a520a0436e8c601001e776bb0718c1e67071dc1cff079d41e7d079a588c1c3107e8574fa1360b00610628c18f5077b51072ec1cb977d33500dba6204036e990164037299815a37a27a05213380b657b4836e94601d9ecb6a0546a042810ed9518046d7fb2042411819bf31afc196d65c873a041df8732840b06576e8e8151a320a0418f7001e3251a210a064f6e8a81065a80075ec1c67073bc806cce1cf10ac1065c1dd018a6522077c1b8819646e36b6daec86a054e9c86813bc0dba53804029948c1063980075d41abb078cc4c875109041d2876e6385670f965180559159c82d58c007289d98bf18d9d46102c176b00c070f1ea369bb12c196a843a04ec81dbc06a993c036e98e01001b240f7071fec4109055801961 (cond (Nat.blt j 27) 0x1073d01b26062d818ba06b06e981ea666706ff96c54fc1c6e0699041b3301920064981d387fa079a82890cdd0a8077772065c9e7751780aa731840b04197f00a7312041ec00e1075941d796645ae00ba843041930072f81ef0060f36e3b12c173300eda94041d3806cd01bf2063f81e20068c9dbd7d5ab01ff2d0c8241fc4320906576d0e81edbfc4b0401a8063d61d710ec1078f81dfa0a372f121068981a6a769002dc1cb907dfc5072cc1eb70739c1d6f07b941ee706ffc01d504c1741bf007ae1e6e70719818bc062b01ab007da98e5ca8189c167301d280819e453107ad01e707670649968c1a2a06890284183272d001cff0b50749c1af75c25d44201edba749041ce3075f41ee3079c4406ca61d7106c16f506c881d2c1220fb0ac061004210104ecc1ea9002c01bf807d901da87ee7614bc5f607988d0c182c1e60a65760eba63804406cac0076a01d200f70a8064f2197106c10679c1e470da653804006bb403b21141781ba6fec8419043c81cfd7bf064dcfe036e996010a025ce5969c86810689c1ea507a8c1e7f066d51f54a47ed7b40194c581d9eca6a047e81b85075f5f854dd04281072edc4109054e884281066e800a16e45264fe141bc1935001cea0a0072c002a5d4c17bd52f078f5b890f14b93f0014c4041078c01b1bfd480193252363a521a04007c5295287ba52c 0x107aac1c330ae6dc07fdc1eef6ac00a84300437290e0100cba4704025d4d8107ab41d210748c1def07cd59b51b19064d43f01efd07adc010840c1cb42109057a58bc3ed7a81b7f060e41fab06ffc3066d419b1075f41d7900fdb8504f3419a47760750fc7b30b00ec001cf30760ea6538041dfa06ea92cc3060a0d774075d819fb7ee1a8106dd4bac282224e340077e1dd418a84b106ea018a43c2821dbfe86a0403fa19012d89dea018a400eba67041cf5234daeb86a05db803fb59c10600fd653805976d0a81001ce800fed87045181b3f072bd2a01ff8077b57e57e94f17f83c18800073981a5fe1ff17fdda044a7066997f41d6e0a65218048b401d484c106d881ff5001863061841d6b22b001972060f128c0073c43bc1de9073ac1eef073b41ef1073fc1da7076e40372e84107bf0dcd289ed01b74153e81ea0118da4ea10a815b307b943941b690608c188196ddafc86a057cc1834001eed37047f7b106af418ef060fc182b46957e0608d7fc1b3d0718c196b075078b43a97c80063e81b6a06af15f400e907a9d3d0025d4c8106099cac00e7073941cf7075fc1ef507bdc1efd067d41ea1064dc306b841b81ba9101ea9edfecba055e51e99a41c2073a7ac5b3561061895cdff97e98857dc0078ddbd0282e07ff40076d03901d7c067c81e7e064d01e7c07b8828290f3073881ee6)) (cond (Nat.blt j 29) 0x1071ac3981cc1d0282f07c9db91a6dc07bfc1f6900cb423052076c8187613840f20015080813ab0042107065ad0828106bbc25d482010a2b01f380dc9608042f258f10ac16a07bb0b70ba078c001390a0bc1dbd076ec1da306d9c1b7b07307bdc1f6f07d9c1d690bb071441ebb0718c2f81ad05af2c1dab24186f0f566407a074dc19eb076ccf07b0679c1c7d0086413041ce20086403041fe5071fc1b210a0941efd6ba4036e90e0106bf01f380a00ac07fd8365902010964108044a19e9ed04b81870428069a04883c83cc4854ea042812a806acc3d43e80076d81db4075f01b6006dd01b01ef007da01f60075882d01a8a07ad01c3c0b7064256a04076902073074c019e4076b0807f80282007be01eac0c1f00131075841e730e37745e0004c01a7e77e06b88186e7e1001d7906cf41db3181c01d2d067841da9141c41e31066f402a5c84107ef01c7607d901a01b7007cf01d3e0b0066181eb0070e02cc180a07ad81ffc07bd01df80f9079e0197c08307aa01a7e0787af06b88007c95ca90bc1a670bc12707894186b0aa673001dae076c01d7606ce81f6206606db81f3a074f02b8190407ab81c360b1781c2807cf0306d074a819be0769bfb6e124177f06d066e56841fb91c1eb307fe41ef120ddc4941f81dc2e43d40075d01b3812a074b01f6006406db01f38074e82b018802614d81 (cond (Nat.blt j 30) 0x17fd06bbc1e7506fcc1bf1077d4af00078801f3a5428a31e567924807ac9ea89ec2860101f780d7c418fa075881fa8076a83ae58e014e7001e2617a76b066a9cbc1e68005e53b03c01deb4828a0676181faf52c4418e9064ac192d775b95dc4b0419a846400b9534041e65079ac1ef506a85fec2ac1f253bbb6da93a041830372005d56c8286307cedbe01e6f4e81be0ec0779ce0a1f19cb6ebb1ec100dba73041fb5285a81f2563925498b268525064dca9bb6bf1ec10c3b698e016a0064c40079a8193400dba6504187f064b419eb062f43ad94e01baed86a07aff61a8107598016b0699c1f6376807f073841ce50a0d41e33275061841827061f5fe89e81cbf064bc9d8016a4bd0e1076f018fc063a14848fb710842410758c1d6106fa5abdab81de12a80738c1bbd6f8078fc0076c85a01b76075a81dec077a01baa0ea07df81f7807dd81ec1d7807598288283607c981f2e6eb0a006007ba81c720610ed0624c18c1e9f07fe82a56fc036990411c31b00638c2a5eec1de1074ac1bbd0a1a81e3f062959adf9d9b1ab01ab90654faed6fc4b042b4cc81c00076bc59439c206ad5607a9dea14ad7d01b237e600591cd81f66073889e5fd0ec25a9082810a50638c1dbd0ed960805a9c1924005841d63076ac1b6f0778c2839601fef072a41ca55b707ddc1ec1ba307dbc1d710e3079641ee3 0x1060cd094186d00dc423041db7076c7fb508241ba7ed4b0403ce07307ee01ae872014207ef83421076d001b952c061a10f8196b52856d720078b4187f074c40076c018ae063c01d32070b1d9c1eae001db9070065119e9acc83fe0a0955ac1db1070fd0f018ad006d81fb406b901eb02d4a428bd06f6b312d064a818c1e2806c001db700cba750428bb52f13c00ca747041b0184182a06b3376b000ecb4506ebfb1e81dafec7a04fdc3ee90a01563076a6ebb71281433006b5481eeded57d81abb06bec187707eac4901824001eea1ac4ff0651f5123077f8e06ae81faa075f9cac372a081f200a3d419028e4064f9f99ca41e68001df50640a2c87d1aa1808aa8d06ae41fa907f85ec8e7a71322e13c18c1d71076e44d001aa301ab807d901fa84fd1f3121077f018c28b16a75c1fec081efc1c4c41c6c62507db01ce4006a428f25e653c06172c27e063e4196f064ed9d82825078fc1e3d0edb958041864062e83fae56010a0b41a23b9ed76a041868ed7fc4b0401a4181ab207cf93dc7b43ec1df6741efe07bd81af2b96ec4b041c657f82b9060d1ae81f6553a277078e41d7d0eb9518041d7a067c9aef710c8241081df92e006fd499c1ee376f001bf6072d01ee276e005fd3c87a03d81df1601fb5101ef307bc6e5fb12c11257f32b4075914d49c81dac075e049c1d760eb9618041bfd))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x41df206c995919d81c7873d73e079c01ba633707bc01c6c009641fe7072e41fb90b0061b05941b650c1f3907bbc3a01ba906da41e250788dfb0cb4b981a3307df422be3f3062e428332f473863c5a407d841bab001dfe063b13a9cdcaf168c1f6006ea80078fc1b655c1fe5072dc1fb70ae061a81ba5070dc5dc1c6b079b44077b42577064b45071a58ec18eb334077bc0078f87d01df617c581fe418a94300edca6041de7077ec1861072d41fb5070d45d5a841e213296418e92e2241a2f391001df4078f07c81c3417406180e07cc81b62501fe2072d01fb40ab0619c5801ba217a2b9061c0182373c3ee068b81ffc095d1a801dfe573062d0187c071801fac060d56e01bb02e844ba92001929b96c43b044e418715b606eb800a39c1e390a8441fbf061904f41be9070c45c42c42d10d81de955008ad968c18af52e739063061f4192107cc4b840078e01b3c07ef81be8435077a1406de01fba61a855b01cb007ec029c186306df81f01c301700778803b71c810638ffb69d241fed4329041c73ba7d43b0403710cc143207dbc706cec213210192156b001f2a06de9ef5ca52f09a403721c41001e301e6168060a4183407e80025d448167307c950a6a5750ec10078c1b3307aed6a41c3706e84ae429cc4201430738421a040101870433076d005020a1b41f312c1fbb1819804c1dc1bb8 (cond (Nat.blt j 33) 0x4ac4186400ac1dd802af060d002ae0618c02ad57900ab018ef00aac18f900aa83a802a967700aa14610828100a98c610828100a903b210a01001cb00985318040072b9adc027f0c8421804027d7e5009f01ec027b5e2001efa061c4007bec187e001f2000dc985040079e038c0079dc7f4007af8036a5d41001ebc1f40028e70097656040079bc032e10c1001eef5b3001eee6e2001eef6e0001ef6060ec007acc1870001eb200a97330400a2e802618d81001f340097631040071c002614c81001f3026f001eeb00a982304007a9c02a5c9c1001ea500a97230400a4d401d94841008dc03610881008d56a0023400a84220402324f9008c40210c9c1008bdec800a4ec021d04c1002928007621304007da1ea400a490019084810028ff6bc0029335260028fb0ef001fec62b001e250a3ec1e6d22346f07ffd5a81d670bc07fcc5c41c651a50e50e80c84208041bae2c1aae4e91aa1b16a71c1e76064e09217d81fec5f8520101833fedc84905689dad5b6e7729a8167e0028f7079a47fc1fef071851ac1ffd061899f081a10e10e45660758da902948420106ac83ae94e01063758420a04025d408107f956e0254842016a306e901aa64e10b30a8077b818cf46d5ffa95d42b05a810f401f80b156b681fe806e914fc5fc186d28232d464075d818a86f716f065d81ff607fd01df0079a81e26 0x10a8984b02a6c060d81b3f0a2a4296507efc1f3107cbc19f95090a6b4bb81ef506bcc1bab06df48c95dbf50842410a3801a7a16800fd74505d4f10ac1067a02e3aebf5ec1ec7fd4b041c2a0feb96806e7b1d68107fc18c41bfc00c07ca6ebb71e8107ed81fe80a4e8293c07bb81ef207c881faa07fc931230a98c182d06cd828a00ec0a8c81ba80e01b31a862e5ee1c1c28064d018e506dd02a610a2c02c81ea82be62f12f160071e94f84fdaef1cf50ac1121063b818b2a65c73b042838519320a04aa93d42b041cfab5ca93a0400fd06e882e8292a062f8186d0fb65380428a100fb964041bfc065fb97409041e7d7f7071c4f9dae4007bf819e607eb01fbe0a4c01ee407ba01ef807ec81fe80f906df829260a3b828ec0a398a06ff85dc1bfa079a9ffc1cb80699b2e5d06415e3064f14cc187c0edca68049ac1cf2fed410906cf2a4a8106ff2a4b506c1a9d875a054e48428107ef400f106dd94d028e60a38029c8420106fd43941fbf071d4182d061d01a2507bd4207bbc19bd5bb07984017f0a2d88d03bc3710820106a0a2dc1c028fb061b81c4192b063d9998196e0a2ce4f10828100953020403254d41b6dc95a052f4387fb71064107cd01bfa00afd49402be53f00af55f402bcb9c842a0402baa7c842a0402b806ed002b7060d002b65f300ad5d6a10a8100acc187300ac87980)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x11374f6062f9da001680a3c41bff2c1e3f0aaa0187206dec28e532a0a0dc2a6206fc47e05071b4293d0a3e4187906ebc1ff3068b447a11b80fdb958076eba1ec1068c419f306a841bbd0619000a7982a2e735060e818630059028ed06fec2a2d1f40a3e5c101efb072d41ef9edc7209041a2e77c061a818a4061a7fb710241067cdcf01aeb1e90aa0019b80a0c81e380e016106f987c4183c44183d066e419e5779badc86a041866070e418652a5066b01863062841e18e9c8681071c000a0b44f81be707eb41be307cb53069cc40a4cc1bc1c63581963061ec3b71d601069b05f42a2607ab81f2efdc7219051c80401a7007c981f2a07f881ac2a7b0a9a84ec1be01eb1e0119981a6a069b0193a56906580293e0718028e878307b8859c5e01cba072d85dc18b077f07ca96d42b041ebb4bb072c5e8407f5070d1ec028ae00d069b44e03b710a0107c881f2607cd828260a8c42a77061841b6a0a2d029b82f907c800371d04106dec8f028bf066e41bedb63c42b043070e828e606df0186507f881fe0068881bb407bb95fcb12906a905c8c067d01c2a38f7351a6b9ec76a04007cc818330a6d029fa07bf81f2206ed82824064e019aa1bd066dc3b721a0106ec41eeb4a757c214c5c82c106a801a723fe571b9ec86a07aff21a81060c0943507c82e7298e81baec76a041832060cc007bdc1ffb 0x1002a2a07b908d41d6c06cb8293a079f04946941c2a00953230654f10ac10688c28e0082d01cb42f80bb2f75760649c2e800a4dc6884e214f10ac1231075a01b2a079e01c2613e07da82954e5c8681b6dc85a05c8d5c8c65c8281741cef0090a0c028620a6d029b60600a1b02b45f42abd0629c1bb00a3e82aac070884e88b44801fe8182a2212907bf81b26075901d6007af05d18d938dbd418bd5701dcd029b00a2d02868067859a003729881066a420a5c429310a4a41cf3066b41bed734075cccdc196863607d067f00072803981fc18ff075a029680aa2efb3da92a06a4b106c12ee0029b107de5a8c282b0a9c82ab81611261f6064e8296b0a4b42c838c2863a9c875a042e5585a8fb2be1ec127c07ce40602a6f0aad44f88943e01aaa341fe006a88606a90297607ff81f621029260096536041c790a3f4187a066e020b90bc061c01877061bc18e7067fc1f25003fc1d3a16a062d000a79656e10e81060d43e81d38168062c8007eed1b01aa1170061e81ba30a3b44e41bf50f37b1065bc1975071d429650a48428fd11eb01a7b0818342a307bc41ef70739c1ceb7b77b4013f019730638818b3fe873290419f9001a7eb5c873a041bb307fc53e7f729d241dcaf87b041c3f07cb418bf136001a7e305a42aa9061cc1b7c0a398cac1e6006eb83a02065b81c6e0a4f828fa07cc81bb0) (cond (Nat.blt j 37) 0x106fc4293b0719c282d077dc590e80d901e293652fe0075320054e5d4a810a29c306aa41fe107eb418624f20a5941de7071cc3b71da01001df31601ba3607a00087537049a41e2206a90d801c7a070f85d88f81de6142a3e06d881ef8101fa21c28fc0829620a4f81c2607ef0d30007ce41d3126806d841df113e77e1b8071bddcc1831062fc287d77896a752a04192c7f0063e0c075d81d88f8d1c01b6070ec9981def0a6a439c1c6d060bc1ce7062f5e84cac1d6500cf01de21b533b174265077f81aa00829a80a6901c6c2330fb1c2a767ee4b600cec1de1077b44e86d0ce9de85cc9901dfd069fc1dfb071d41c39171070f41f7d1a200972120428f6125ae1ce810a4ec1c69060ac18b97eb06791dc818f31c1a6323906da69b714a810701c00a2f42e594a010a9a81bb622d07ec82934084069817a86068a8506e001a675a1077cd1f40fedc549041ac6e1487102c15e6a9dc52a0400b91a90aba418b306ef029262390aa8c287806c5429e20a0f01fac34dac1ea006fe81a6e0a4f828421372270f40a5f038c287407dc81941e7c0eb2af069d1ad51fc30028771a850283b0aba018b206eec292530da81bf90a4f42801ac1e7f12772007eac1a6d0a1b429e10aa808e02a2d07ca41b31075bc1ee747e10287367d0ddb0191ad2e771d681006981c2b0a5d42dc1a26072dc296b2fb0bb2fa 0x4284f8029a30a5ec1cf713a063e04dc1a757b67b4063d41965069f41e330140a0e82a340690a9984847c41c741b70acc59f418fb1ba071d81e2a1770a7b01ff007f801fbc5c1b201c2b2b0a790297a0659840a69829a20648430618cefc19f05ff07dc81db0651840b0429f30759c183406cf4183722c5710b7001e281750674828380a7a81fee0a8c951420acb47bc2b2f063e41fbe0a68018ff6fb0a69019270a7881fba0ff1b80abf81c741ac27f2740a2881ff40688019b107dd05f81d661fb22c7a762a22b066ec7b8ee82926222002b2e1b70a5cdad029e113a1276eaec8fd4b04de01dee0e36eac75d42b05ba9ec9ec00381fba06be81fb607fa818c3ec7ac2b2b063d41bfe17b071c06a01c6e1b1078905c42dc90a580c1dcb84d4287e07fc05e41f2807dc01daa06ce018673796262270ed0a4a0025cc481104d8be828b51e9639521a04c65482814b5002b230a6f0297c0075310041d3d0708cec5df819b200807ed01af407f907942c430a4e8286c0a2a81af60898c4ac19ea0e8073a8297200707ecc1af32610a79c183a0a2a41dfd07ebc1fe31e40b000b963604293811b0f3071a01c660a9a01f6407bf81da206cc01f6a060fc7fc1d60875d42b04183c06bb446bc074e429b7061881ce7965a82b0419e6005985fddedae520a2948f81e39075fc3b6a4e010161be0abf818e8)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x1064bd6a81ab7079b400a2f9e8d89801eb1c03b61141002b6800dc432040350c94100edc4507b50842410130660ad8c29f60a7c8508a845a42d02ae406cc828be008881ca51e80a7d4476506506ccc29f107a0a1b524fe0799c2b622b2078ec1f3d077942c00372a5016f906ca9ce9be82ca59710ac1061f018a0001e381a50770a7d05accbc28ea0a7c8f1ff0a8e028e40a2c828207ba16927d07cf01de2061edddc7f5bd00381841b2b0a1a41d87f82b3e064a079c1ca31bb2ae075d41d3b3028b17b6066b8500965330419781a9077901de01f47755f0069fad9750ec10a4cc19e8009751004f9802029290aad428ad1fa071fc6dc1d710680a4f41c9d0a194a4f6078fc2a3b077f4286312a2aa078cc6805f429af16632a0a39432780a5fc4d13e41e3b0b5065b5dc9ca1bfc7c7b23f92c17bd0d7b018f77bf184001e3117e3280a38c7e01c7d1b5075bc60a2f5edc1ffb0660a4ec1c1b0a18c84f4078f42a39077ecaa06901dbf076ec2981b311ef770063d83fb5da015ea6ec6fc7bb7bd3a5d75e42b06e75d4e81b6d753a0429694e1069d0d0a4c40075a8794358283e06b1f30accc18fd070881c782a3078b01b2408187a06fe829a8076d82844fdbac1e68061e5bb41869061a81d70061b40541aff075adec81a8283d093b81e37077d42b321bb2a21750a306c841afb0a1ec1fbf0a0 (cond (Nat.blt j 40) 0x1001d64072c029f0065b41ca60a5d8023e4429a707bdc29f7065a01c710a6ec1da30a5e4bb860a2a50803865c43b041ca60fe067b403c1e751e222d060888f040a29cf88292b076946c829a51bf06990bb0e846dc1da30739429f106acc2f1c981b71062c94c9ed02e2e77216810b953180402393029a207bc829f20658c1c681b4075f81da02e9079c81f300e70a8e81b68068e018af081b6e0638018bf0a7b869402c89c1f2f2e81b30e60a8e41b67066b429a137d1b122f62b078ed4d06ec1a600a68c6e82a65066e01a7523807bc429f1065881c6b1e807ee41e711be2297fe075f41d7f072f47d41cbb1f10a5adec01a7400dc9640418eb1829bc5240096321041ab60a5cc1b42e4c66082811a307fa018e83ef0c688f8c9a01b8296ca95c82b040181d7a062a429fe0a48949c4dc00a9948c850a5ec1eeb0a7ac193c0719429af1ad07ecc1d77079ac6e2db724e8167672e93c421a04fac186c17f0a5b5fb41ab0094902e819fc0a59c4c4022f08297807ba029e8064e41e681b517c17b2620a780296606ac0022e1b10adb82b3d1f7064e04f82981c4287978c1d107ebdbcc6f030a3cc28e1105e019f000edca30419a016706ad81e6e01c06f0a1dca22c0adb0193614f6f106fe41fad0a4528079c41b391f52bc070ccfe82f429b506cec1b351740a2d41ff90bb0a6f41d31064c81c23 0x52ac40a1901aee078f019b10a2b1fc41cae0a7e1965cc681a73c42b041a6306bf41e2000a242929081f2d0a8b41be306ffc1d7b0a9ac36b1101ccac8a8c1dbb077fca941a62066b802231f0068dc2bb523e001efd078cc29eb22223b068d80307282aac078b15a52942bab0a4987dc1cf06e2763060ac29f20688ee5f50ec106d0aec93c829bd0060abf802028790080a29001c28a50060a29801429730040a9f000c2aa50020aa98007a847b89a1b0a6c41dad1e3075ec1f2107fa42a21065c81c77071ec7e029e52c28670a0dc28330ae0789c80a2c41b770699c2220076d41cb9063bc19a006c1b64230a5ec286d6a3068d01fca9429a527527a27c2780a5fca905a45a80681dae2828361c1b76062f428b21e20a0c81e260a19899c29b007c802a20065c41c7a0a7907dc8e06fc1ea01ed0a7f06106cc6d4182427c063b41f86d8286c6a20a690a92a7614e812a2fed852905ac428ac001e7d1ea5c6c49dc297b235060a86fc1fe53f2076ac70a0cc406dcc18ba0a0bc1e230a18c29ad0a695aa6e721ce81072a14c029b80a1a19f81dee2a027f1650a6801f09880541da9142831081b71062e028610a8b4293172d1660040a0b098540a6a81efa0a7e8196b071d029be079e879c8c818270769908cf9c29a20a4c01daa1b70c29f606ae1f943841b76077b03b7216010a1941cbf27d27c)) (cond (Nat.blt j 42) 0x1063c0c981d64001a81bc1a42a630a99c2aab2620a0dc1cb1070fc1c23079d41e2d3650b30a39590758dc944478074d41cfd06e8d8dffb71d241a9dc76a0400a3f81be42aa0a4e9ba01aba5000692c1941ac29eb1092660a8c41db70a98c02594dc10065317041a6007206ce01b28068ac1e390a0c41bfd079bcbb0f9428bf6ff4e2001a01988063062282ae20a58028ae65ba73a0596e10e8100ba652048d41a27070d41e7306fe41e6f06c859fc28bf072ec1e6b2b956a2a316b582a230a2ee9f720e81282a2a077d81a70072e01b336e6064c8008293d401cfb0040a7881bbe073b850032710020aed800af982a3d22107cf4061e641daa0a8c82a7a26e4732312300a0981c2e079b01bf2077f081c1e642b20a2d01cb02b40a7f019bd06bec5069c54801aa4078b9484ab6e5b50ec1065acb8028731326f3163b5dc83a041a68832c40b040077b01de65fc07e3307e46f04630a89828ec068b09e329f50ac16b50134580a9d09a11b42820077d82e9c860106edc1e650709c2a2b0a1a419bf73706bcc1b23079842a7f06bd028b12a600dca92041a7c06ba01de8077887065ed8bf69f90ac100f3829b4076802a700aedc292e1c1ffc07cc81c2406fa02b3e0a8c81aac0c1df21e93b007832a526c43d42b0419b2069981832074841cf76646b5078ec1e391b500d48292c141f300a8c01c22 (cond (Nat.blt j 43) 0x41df00ab80286c079881b81d66076c82a780acec1aaf0a9f861334ad0a4d82c292a30e6073d81d2a062c61d790ac10a2d41a2adc9e87b041eac0a3f01cd9ec1b81b3406bd81bf400dca90041d65a65d43b04297a061f8007a07807f077ac2a730a9dc2abb0a7fd8749e82a6f0a6ad60a994b2828b106dfc40a19c1c6f07ab41bff07aa41e3d06daddfc28f90690704f867808192223406fc419e406cc41ac0077079241dea0a7f97702a6e28307ab1df81bfe06df82a720aae829ed761ce81078a41d3906788007507c07a07706df01a230a2b89dc2a620a6a02a740aae08f88a88908a0edc1979069cc296c0c28ac17f2b1068e0206fb018fc063e41c3c077c12d0007633217c06eb41b77074e41c21067800681e81d82a722750a9808a019770a5a819a50a698888a9428ac2730a8e81fe23b1442a6c0aad81bf006fc829ee064e01a3666e0a8d8abc1e600a0f81b2a2270a298029d00c106b8f176a4e81672edca409040071581d81c170720a7d8f502a660065327049c02a3b0a6841de10a9a42a6d0aac41e752c1e211c88c7f419a0065c8296532c14296306ea41ae306990306fac1bed068c59a41e3bdca740904006c06d074e4287300dc875042d86bcab41f60070a01bfa062e41b7806db06ccca8698006d06c079c42a690aab5cd01e6f0a3ad9940329d0c106fa030a280a941a2c 0x10020aad400b30b807a2b768427827a26c072a019e00c28ea06dd01879a75c43b0400b00b607860226a066f89e01c6a2b507af0ca8292c4800ae0770af5c1e210abc4ad04072bfb61d4e41875d43b0428e13a906eccc9cba01a240719c3d90e829828e90a6b41c2923b069bc00aa0720ad074501dfe0abb8ac429600f00f40749040a9e02a74079901d26075a2df210e81072841ebf07f438074b420a38c1a3907aec1c21061c01af7065fc00a5881eb62ee7320a398197e070981af6002a01dfb0abac293d0ed0aaa5113e092e031819f4070bc00a90a80ae06e077e82aa60aba82c332b83a4071f8183b23c0a1066e4506f8819ab0a6a01b785138c8d9378006f0a50a80ad077e42c322ac0ef073fc1d33062e82aa73c4f02aa10aba419fe4b6b75c42b04293e14327f0a1d01eba079a9eb15bc1d81eb22ea00b75120429210a5e428f14bd76106be41a2a06af81801cc29a5061a818aa075e4006a077d82a7e0aa882c2f07d066d429a406dd12fc1c223c2a7a67e23907aa01bf60a5e2d7298e81001a02901df40a9f02aa00b0b4223607b066cda8429a206dc92f41bfa359c0bec00690670a7077cc2a7b0acfad7210e810aa8081354af0a4e019f70e80ab88a94286e079901c032e407ab028ec0a3f01a25a75d43b05cec19ad06bcda4b706d0a5fc186406ae018a4075cc006607f0a40a2))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x41c670a5c5a9028793280739c2b310acac18a1b3da72a0419b207bb01eee4b2a72c41b0400ee0b60ef0ed07c881a7c06fd050a8a81fa0071901ce40a4981bb0075a81efe072a0dcc1be107a881ee2062d022aa07bc01da66296282a91ae0018f70753108041f782ab062c65aa0c681003a83a43ad807bf9ca81bf00a48828b8329072901ce02a340236f481e7e0a9e06065cd8ac00ea61738a881efd7290ada4292107be59f01a770a1c4c801cbf0a2dc632e06cec1c6b062b81dbd0878018210a8841af706ae86dd2a81ead4ab0ac8c9946f8a846f41f230039c3a565c292007be0a841efc069d8532d06ce81c6a062b41dbc0a7e9ca01bee069d428702ff0a2d8c9c1cbe081e660a2812a98a52a41ab9003b5522c0a59c5181b28063cc32edb7296811ef1c1e7c240501aa206bcd7fc1a2f003943a90488a428fc07bd02964ca753290402e9d50127b301ef6722069bc286a2f9072e01b7300ca655041a33a53c42b042e94c2010ba5318051fc1e744a0078f10c41ab106b8479edb71d681002f42f02eca0e02001d4c8c12740a3cc1eeb06f841a68071f41cb106dcc1b350ac063d06b419640a1cc1b6c0a9a41ffd102a3b0a6ec3220076bc18fb0648803b71cc1002e82e48071cc1caf33e06eb01e6f07ac418aa0061c01d4c94142a270070e6a7721a8106e9819610040b9068a000c29f2 (cond (Nat.blt j 46) 0x41d44b4707ccc1fb17af07eccbe8bec29a30738428f52ff0c29637a907fac1fab063b429a507befb29082413af078f01eb61c19e9076e01de04a87e15a507c81f88012607312b2ea141f3107ebdeb4be029a1073ecbf81f293692316300a6969f721681447c614b102c107acc1dbb076f42aef06fa03e8c5d482815a1004884801bc49c1f350a3bc29390709c1aaf07cc429a1602a3d068e01fb3071dd438407eb51063981ee70c1ae30639c1e3d064c81eb106790018c4081076c81dba4a27bb57f07be83dc00a4dc1f2f081fab06390be52077eca4ec003fc4903f4293607cb8297e541a3544b06aac0329d4c107dd42a3907cc5cf428eb064c1ed42ae9102a2f064942b3d0abbc192e1bdb6dc73a054adcf214a810a6cc1f6b003e43ec1a4480d0a4c81f2a0a5e917b20ab983c41a311c025d4901422064b01f2d06a9c1bff0a8d41fab071bc1b6b6ac073bc28a10a39c1fe107efc183e06ec41f79b9da73a042aba078d81929528410a042b3106ce12e482400f50f70fc0640a4b81f260a5d8d068b40329d541216a75c42b041de407ca01aa206fe82a3007e981c6a734071e828e207e801f7e062e41bac101eba068fc1ab6078c0192507a91ec419b7da5e42b05b82db694e810ab9000f00f20f7201a2807dec1ba907dc4292907c841f7d062d8bac4077b41f25069fc1bf70a8b41fa3 0x41c783e0004f8937b065c1d074cccd99a0192406a004904f42a82ac4f0588837a065bd9ec1ef0074c81cf670ed8ee0292a37b3350a9e01ef2078064b4eac1f346670648d6ec4cc012313c0a913b1cde4196e67a07bbc1d31073d5b3b53b70a4a4de8ccccd460a59599822f407bc41dcea8013b13a0a818de0196d679681f6611f8828ae074c0cc85665071d029a60adc8cd2e93b4ac15fb0a58c29b50658ceec1f3ba73d21b059cc01370ff138074b5732f00ca4230598429723300a5801f2a07ba82073c0ec0ec91ac2abc4e73aa2f3063f01ebc004d43f44d82901cef54ebc1dad07d84cbc1fbf7bd141ac207ba548830a4fc1def2f42f10649800a232707f80341ed81fb80a6c81f6211407d801fbe7bc07da8cb828f62ba079a818e407b900258c501002804e04c9207cf81fbc7ba1e10a2b01fbe3250a6b828ba369073b0cb0dc0a0a3d1fa42b720adc02b6e0adb018e27ee079c032040a8e1ed0efc1fb6067d0507cb81f302aa1c007f137131441f3d07eec78028ab07ef4c9029ad0a3fcdc41ceb2cdbdfa090adbc2b6d0adadfb41e6f0ba73080401d4c081142a357b13bc07ecc18f5b3ca72a040190400107cb4a969cb506c1004b0b07cdc29a707484c90dbcac08852c41b04012a12f241f350a6941cff075d428f707bb43e4193a0798c186607ec429651eb235a7dc52a047ac0127)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x12f80a8ac1f3107bc42e9c820106ecc1ac8d401771710bf0e0741d2b0712c182807df429ed081aa8341e419a40aab428f93a807e9c293f0a9dc29bd0a6b41cab078f42c210a89c1ced2241f106f8c19790aa8c1a35068cc1cef0a0dc2b3307db5fcc8801eaf2e907fd419a20aeac1bb2064066002f85c02f02fc1d2a07028182707df028f83a70a4f8ebcca430a9d829bc0a6b01caa078f01c21062a01cec2e706d842b01be2531073c8ba02aa27f8639841a041e3907eac197b07ccc1ee30aea4ba8ba02aa72e92eb005bc5b82f02e82f41d280759083f32b30b4327078f81b8182507de8293c3ad076d8d9cec89e849cbcc2a26066d42ca207bb15f5188506ae037f6073c01e2006be01c3306d841abc821c40b040078daa771d6812390aa8c00b816a17016b0b906a3633ae0a8881d6027607ca01db2123074904060841f760a7982c018265e9323064ec1c2e731c40b041ceb7f1078cea771ce812380abc8016716816d0b60b54c19c1f730a78c29353a607de41d21074f4d80e942cea07bec197a13700a75210493efa75d42b04fb6e9750ac1069ecbf41efa0a0064d41c280a707399fe5fb0036a5541b6eda5a041e2c0aab03fad8601009532106db1086812ae0a6ac2ae93a326b22f0a7dc1efd002b05904f8a37c065c59f44079d832f72f8069d419684ef07d80bed9e41ee60829aa 0x4690ef0236d0a1a01aeb072c8d902a300679c9d41db2006d06d45e818147448420ab94da82bf307edc7d8fdc2a6b0a7a42a3316a16c0b0e41fb96f60acbc2cbb0b3e82aef526064b12809e81ca62f8005e180600fe078997b41ca20aea0d9ca081cb007ed81b22077d8fd82a6a0a5b028665250abf801205c6d43f45ddf1b75ec0ae9cd9890a1b41a6e06d8802e98c810ab801e24072801c22182a68074b028200aff82ab806cf82cbe3630afb053eb1a006b802b361018e2067869f214a81b6c852a042a2e7b9072981cf60a0f000fc338077bc2a2d06bf01ca5073d4283b003ec1f700a6f818be073d01dee06bec00fa1ac37606ff420a58c29670738c1b390748400f9413606c15346ac1c7a06ff01aba06fac1ab70acc01cfa0a1801b380738803c5bd7406986ac3d531a81af5e40adfccf81dfd071e46070fd1f4700dca52041af8076b00329d041077ac19a2071e81eab0c1cff1611780a0845801d2500ca751041cac0a3a81abd0a4f83bc03068931ab070ec3b694e01a5dca4a04032950410a7f88c41c3a3352643e62ae0aef82a3a07d80995107b0031a762000338cbc00cd3330030aad80142b690090ea3340090e732d0080e833000713f078d4018c94014d84010cf800c1de700236f005d05cc5e4db01dbf075a41d2d07307dfc29ef7cd060a8406aa8f066981ec32353b727f) (cond (Nat.blt j 50) 0x10a12cce4018c076c4018407f4f00060acbc0142d3900507a070c8014c07a479006281deb0052428a60042029ab0031c1eb80020b2e401c1e02075241d84e04e480aa801d66070f12d42bbc26a06e9c1922002249f00082c7a0021340a2cc0187981d200050a7f40102a200030a8bc0082c2a001b869c6a01981881b500b19c2b3d0abcc2a2f0b3a4de02c210aeccd0829f707e9429f30a9e418f3063d0890193d0b18429ab30193a0608418280acdc1bbd07e841be2001b44bc1841ac7841a84b8c3c2af237736700fedc1042bb106df02bff0b1942a2d082d260abed4c81938064dc28ff2e8073ddffc1de1123072c8c90006812d06b06906712c1e406c06a1bf279063ec6b8d0abc0dd42bfe4ff3650b1902a2c37706bd4db819f12168060c1cf614282c5b61c19efb9c852a04006912a1e206a0681bb71e37506bccdb019ef20b0abb8dcc2bae0aff1ff09f02c3c873c41b041bb30a9cc282b063b4d067b001bb073c818217260a1a0006606306412806217f274063d85202aeb3703600aeac2c3f0a89cde818ec3627250b0e436e486010a199fe1ffc00610620641261b8703182ae936e0aea41b7433e0accc2cbf0b0f42a25076e5fdc1cef0a3ddc8c2a6f0a194196a7fe064cc36e54e01001884905f048c6ec18c1846dc40ab9cdb02ba500c6534042cb20afd01fb81f73f80a9b029ea 0x10031023690044c88c19370051083680051fe073f801c28c1ced00607d065d401910cd880151076a00147e01d2500614598cf4018b56a006))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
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
