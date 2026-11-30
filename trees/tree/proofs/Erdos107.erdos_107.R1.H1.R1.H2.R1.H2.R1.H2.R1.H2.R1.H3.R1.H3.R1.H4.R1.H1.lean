import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,false)],[(2748,false)],[(376,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x112f098710804012a06541080400b000ecba50400ae00ecba10400ac00dcba30400aa00dcba10400e400fba940400e200eba940400e000dba940400be00dba920400bc00dba900400ba00cba900403c0372e14100d00dcb810403803f2a14100c00eca85040280372a14100800dca8104048036ea0c101006e00cba8504008400d06b00cba8304010032a60410021002028802ea610100600ba9810401002ea1d4100000033c100ba87304074032e99c101b00cba6504064032e98c1001cc02ea5981001c402ea5901001bc02ea588100b00b9764040280361d88100800c87600401802a1d8010040a40098764040000000f042840261d88100400cba5704000000df04032e954101700b97540405803a1d48101400e8750040480361d40101000c8754040380321d40100c00b87500402802a1d50100800a87520401802a1d4010040660098754040000007f0418c0261d4810000001bc100ba942040780261d10101900b65440405c0259510101500965420404c0219500101100765400401803a1cc81004400261cd010000002bc100874350402001950d010090098724040100195098100000017c100654240401c000007c1009871204010021d05410000003bc100872150403801cc844100c005321304028014c8441008004321504018010c84c10040043211040000009f0400c840c1 0x402220fdba980402200edba980401fe0fba9680401fc0eba9680401fa0dba9680401f80fba9480401f60eba9480401f40dba9480401f20ba96480401f00ba9548040087e801ea22c09875480402270fd65480402250ed65480402230dc65480402210eb65480401ff0db65480401fd0cb65480401fb0da65480401f90ca65480401f70ba65480401f50d965480401f30c965480401f10b965480401ef0a965480401ed16d09865480401eb16e08765480401ad0ba963804016a1ea09876380401a61e809875380401e60987438040161098643804017d09854380401bd0c654380401bb0b654380401b90a654380401b709654380401790ba96280401770ba95280401721b409875280401730ba94280401b0098742804012b098642804016709854280401a70a654280401a509654280401670ba93280401781a409873280400ff098632804013b098532804017b065432804017b13d0ba971804017f0dc871804017d0da871804017b1760d9871804013217409875180401330ba941804016d096541804010598011f0072107040085bc0085c4013d1690987318040122098531804016206543180401240ba921804013e06542180400bf13f09876080400fb13d098750804013b0987408040136096540804012b137098730804013206543080400f40ba920804012e0654208040134) (cond (Nat.blt j 3) 0x7b5d48641006f3f1d48641006ebb1d48641006e371d4864100a872e108641004f3dd508641004eb9d508641004e35d508641004db1d50864100dcffb4c864100dc7fb0c864100dbffa0c864100db7b20c864100daf720c864100da46cbf9cc864100d9c6c3f5cc864100d946bbb5cc864100d8c6b3f1cc864100d846abb1cc864100cfc6a371cc864100cf469b2dcc864100cef714c864100ce44fbdd4c864100cdc4f39d4c864100cd44eb5d4c864100ccc4e31d4c864100cc44c1d94c864100cbff90c864100cb7f50c864100caff10c864100ca7dd0c864100c9f9d0c864100c975d0c864100c8f1d0c864100c84385d90c864100bfc381d50c8641008c09bb2ea1c241006a7fb5d8241006a7fb5d42410069ffb1d424100697b71d4241002d3f9d50241002cbb5d50241002c3b1d502410068ffb5cc24100687fb1cc241005ffb71cc2410059ffb5c824100597fb1c82410058ff71c824100587b71c8241004a3f9cc82410038b9d4c8241003831d4c8241001e9d50c8241005d7fb5c4241005cffb1c4241005c7f71c4241005bfb71c4241005b48832e9c4241001b9d50c4241004bbf5c842410038b1d4842410019dd908424100199d508424100a8c3b3dcc8424100a843ab9cc84241009fc3a35cc84241009f439b1cc84241009ec1f9d8c84241009e41f9d4c84241008903faea601 0x404a04af32a871a0404ad32a651a04047c477649871a04047a475549871a040478473639871a040476471539871a04047446f439871a04047246d629871a04047046b529871a04046e469429871a04008b88046b46647a329871a040469275653871b040467543871b040465271652871b040463642871b040461542871b04043f46e632871b04043d46c532871b04043b46a432871b04046826d532741b04042f466326541a040464321c70b0402ab732c10b04042c649870a04042a219870a040239653870b040237651870b040438321870b04033dfedca89040367fedba890403653a3edcba89040336fedc98904027fedca979040333feca879040331edca87904033bfeba879040339edba879040337375fcba879040335373ecba879040333371dcba87904033136fdcba8590401f9fed86590401f7edc865904008cfc01f432a368cba8659040328366cba8749040326364cba8549040324362cba85390401ecfe865390401eafc865390401e8ec865390401e6dc865390401e42ebcb865390402f8336cba84390401a3fe76439040332cba54390401a0fe7543904017efd7543904017ced7543904017aec75439040178dc754390401b22b9cb86529040174fd754290402b5cb86419040170d7543190402e02fecba82190402afcb852190401e2fe752190401e0fd752190401be)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x568c5a6a761ce810059ea7714e8100596a7614e810058ea7710e8100586a7610e81004fea75d0e81013a94a2ea31cec10149ae9b1cec101492e971cec1012d6e171cec100eb21971cec1013fae931cec1012bee131cec1015a44bea721ce810159d9721ce81004aea7218e81013d2eb214e810049ea7214e81013c2eb194e810048ea7210e8100486a71d0e81014e596e1ce81014de56a1ce81014d596a1ce81014ce52a1ce81014c592a1ce81014bd52a1ce81005de52a18e81014ad4dd9661ce81014a54d59261ce810149d4cd5261ce8100f9f2f61ca8100f96db21ca81012caeb294a81012c2eb210a81012baeb20ca8100ef65aa1ca8100eee56a1ca8100ee596a1ca8100ede52a1ca8100ed592a1ca8100ecd0ea1ca81004e652a18a8100ebd3e59661ca8100eb53dd9261ca8100ead3d55261ca8100d81d4b706c101494db9ccb706c100e9b1cb5c6c100ce9d4b506c1013c2cb61c681010c11baea31c6c1011b2e971c6c100bda1971c6c1011a2e931c6c10119ae8f1c6c101192e8b1c6c1013c60cb1c6c1013bd8cb1c6c1013b54cb1c6c1013ad0cb1c6c1013a4cc9ccb106c10139d8ca9c6c1013950ca9c6c1012d256a1c681012c996a1c681012c152a1c681012b818e4ea1c681012b14ea1c681012a90ea1c681012a24aa1c681012998aa1c681012914aa1c681012890aa1c681 0x554ab4a51e10ef0942108054e4df80664cbfedaa0405f8dcafe8b040622ebafe8b040620dbafe8b0405fe63ccbafe8b0405f0ecafd8b0405faebafd8b0405f8ebafc8b04053aed9fc8b0405f4bafed8a0405f2bafec8a0405f0bafdc8a0405ee62ccbaed8b0405ecdbaec8b0405bbcbedc8a0405e8baedc8a0405beb9edc8a0405e4ba8fe7b0405e2ba8fc7b0405fecbaed7b0405beba8ed7b0404fada9ec7b0405baba8ec7b0405b8ba8dc7b0405f4cbae76b0405eddce876a0405f0cbad86b0405eecbad76b0405e7cbd876a0405e5bad876a0405e35e8bac876a0405e1b9c876a040470e86f75b04046ed86f75b04046cc86f75b04046ad86e75b040468c86e75b0405bacbad85b0405b8cbad75b040462c86d75b04046086dc75a0405ebcbd875a0405e9b9d875a0405e7c6d875a0405e5b6d875a0405aaba6c85b04043453bb86c85b0405685a6ba8c75b0405a4ba6c75b04042e535b86c75b0405b95a0bac875a0405b7b9c875a0405b5b6c875a0405b3a6c875a0405b196a875a040576cbad74b0405ecb9d654a040534572ba8c74b040570ba6c74b04056eba5c74b0404ffb85c74b04056abac864a040568bac854a0405be566bac654a0405bcb9c654a0405baa9c654a040175da9e73b040173ca9e73b0405abdbe873a04053acbad73b0404faba8d73b0403e2865d73b040) (cond (Nat.blt j 7) 0x166a32a5adb694a81636979d2c15bf9d04241360016a56ace9c2a85802ac4a95e48c9300e75350769b9d6c10075431052948d5d8802e951010ba4328076939cec1254f1d26617ac64d73b048bc258842015c032d9181b9da64a04ba028c32e50a01b4da62a04bf832d08601009ba5aa1d2810755ac2e72f7b6da42a042d88420101dd019d3f178c2e94ca01348976979cec116cb6da54a054b432d90e01228004d43d54f000fedb2804326f2290fcb21804057056e0fedb68043fb6e60136a2bb36c07307406d06e1a11230ed07153c1f52a94858dbf15f02e594e010965328042594420146806d00a5321053b52a4be82590ca0100fcb94043f2e4e010fcb9480652e94a810f464a853a06e7614e810fc9428041ab276192810ba642807b6144241642851b04053d53b2bf738339742f14ac889c27c00ba960053cc3f2e5a0122c1eecb9d73b072e75d6c100b9324042e4c42014580fcb62804b5e95a00b9543804010c4041000002f042e484201277b6da92a043065210805588ab401b4a95d74b046ed7410904b8401e147b4e500b9544042e50c6011af1b30b95328054fd2b0aa01908420101acd4c4b42401499490c889cc3fb2d6010fecb68043fb2e6010be20035d4d4100d7635044d32db5d6c1cb9d76b042e8c82016aa5284f20f34610b64328052d06c004793b300ed875043fb5d601 (cond (Nat.blt j 8) 0x16335ba37e2f42b6142b1b1e206f782b440f166d0c6432804abf1b695281003c5c3697405ff3fb36c4b62321220fe1b40b65a253e3b36c3e1fa1c36a637dafe75a071b690a81ed74219052bff9d086410771f206f07606d53e00a84aec7bdea18a02bd3dd5f54e4ea82c81e01c82dcd85fc4da62a05f0c4210804a84ddd8b805f75f53f34ae0f71765e527e36422a00ba3240460f90f51ab1c89d8583f6d8a0100ba62004cec30b996ba32a047a01c42a15d803743ee33f22500ba322043f6cca012210f30fdb9680460095321055c54b5880ada9e75b046c6da92a0402e549013300ba017a17a8f983a85a56e09c43a45fc1cc3194ca01101807db6e79d6c1c6da95a042fc9b005e65e43e20e61655b42ab3331f90e90e55615230b70c6210805236232ec6da52a043d57dbb694c2410a92680b95308042a805bf5e13bd4780e11605af26832e1f40e4db6e75b0574a54fd075346d43c429005b92665e90b6531804d0b84bb2ff4fd27126900e7655055574c9da64a046c43250ca0106f94ba53a076e79dac10fdb9480405b55b73b306a0fedb48041a019039c2fc18c2ec03b61cc10b40b500fe875044cd19d688b1e123b3050b5cbda96a042d94ca010ac2731a753523d401992cbda64a04be02cd3494330016c16b8eb02c04bd5f89d48dd18c2bc59580a12f9196f82e950e011a42ec5bf 0x1328531870b0402225e6a94c72b052c5cdfb71d02415f45b05bc62453c1b11f4642c71b058cdb88fa96c72b06a5b1d2c16e66b41245294325a3a62c71b06a721528113c0fba628077239d6c1864c73b06eb721a81019f59fd1a4a62677c2c7e8c53617f00dc76605694847000fdca4043f72a60110a9fb7194e410680f256052e1301e6a96c75b05894062a0fda9480478ca954ac066f67746100fdcb4057f5dcc03b6a1411f000ed877054ade0fdcb4804b060c002194d4153dc65d73b055b8c98ffc9e98a923342f62fa0c9532805a98fbc45eb0e7dc6e73b04c94c632a04d00254842010b4210804fced3194a8100fad00c1f0f980194c901139018fce43100dcb660506782eb38fd8852b00c9524052dc9e75b040321944166b26c0fdc9480653214e8153e0b943280403e16390fdc92804324842013a26f20093202055ec2801c37279dac112b62d0e22303b666b018e96f56d41c82c47003b8222e1785e4017d10883f72e6010fdcb68043ac1b84b8194c820122adc6e75b04037195412226635ea00e754507b721d2413ac3226330b812ae743209052cd9eadb150a81edc54390400fedc48043fb71a010fedc98043fb72a010fedcb805bac48c5a41c803b6e9410c4b43fb5da017640189588c18204213724234bc1241252381ba1a40fba3280449d7c8aacba4e00fdba704a0e8)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x172b1f85ac5feb9c542a05dc83ec00a938fb88bd3c42c9ab818240b30ab0ac181b8fa0bf0695d9d6a96b92ccad83f71d6010a36710a500fdc84041d83f618a01862c71b0407220a73750660a424fa48a81909d76a79d2c15bc00c7535043f71ce0166a078063807c11f1cc44cd689cfdcf4bd0ba1cbdaa91e88f82e9886010eea6c542a05bfd7c9d9cea83c02e950a01bafdc5a04043971dc1cc1aac0250c441478bafdc6a05dec7c5b98eb4fa4f84dfdac5abc032990812ec00dca65046ac1e96ec1fc4a80477541dd74bf0e03221dcac1f8036a51010094321041dc037290c14e000ca64006db2a528137b1f401bbdbb418ea28598f43c0710fdc62804f4b80796750b80b9377201cb72b9d6c1dcae76b0772b9cec100ca62206db28ca814301701b77330aa376b9ca54a0406e56e73ae3707e407313e2762f400e763505a90d2bb061d1bd178c29c5f8dc55604f99d64e73b05acc2994ca010fd6428076eb9dac16651751ea391b006e106300fdc64059f83f7192010fdc638052a01a5995eec1a96f53952c12d08d5dac1883f729a010621705f05e46285f854194faaa531cec14dc8921332e9d86e73b043f6a5a01a96c73b0418140b9632805b9ae7f71a815b40fb9428045bae7619281a64c73b0590f1c6c14c3f6992010943108043f721a0100eda650449ced65e73b042994c601 0x5cb5c853c539d19cad41e42e99060134595c0f4a6c832a05dd8fbe9b21528153700e7435054889ac1865b14ca814fd7f7179cec15220767ba0753fd01dbdd9c7989b94e43e9bd818fd7af77d66c2273fa183f7216010bf2ad12c6ff0fba648044e90d1e0af081bcee83b5ae02a9e9dbc03989d4000dc73305ba81989cd7c8076a063e9c8cfbdea818f81e13bd56cdc8e73b0500e83e03e44f91fe4ed3f0095310805cd98c61c2c1110b8dc83904d13cc2a49bc2590860152a64c832a0407ba6f594c631a041b03d407622614a152c0f06bd5f511ee1de1bcc1a9384a85f948ecfdd0cdbedbe5094cdc3d826271f73e90f273006b01cec694382ebf9da813bb72e4f03e71f501ae8ec9098da899cf12c0a10ccd018ed77f76d5e64eb63c0fec7580590bb1f65f96a90bd0b70af7780be01ae10909957c0ec0187576d7397336e84b842c3ee27a27cbafe75a05f22d00ec877044afb721c2410b94b75f573c3b50b7a6c952a053a53943d8789e0fdc968051e69531cec1065310805ee50c61c2c1e743109065b210e81dc8e74b0406ed4fb0bc6b81205b477176f326ba6d75b05d81aed2ac9bd312051cc9895de8ef448d55804f90f90fa0b106206f6daa963f623747a2418284fd69bec198fd11d88806d86b51e0fa2db2a4a81b6ca42a04fbadb294a810fc471dcae74b043f2a5a017b2bf71681) (cond (Nat.blt j 12) 0x5b8d6a005645657b77b9062c9300cb9650511802a50d01009432604facba1d8dcfdcec9d50b6d971cec15157a57addbfec6a044fdd9407b1063e418ac00cb975059ec5065c803adcc8166e22800feb7505cfc206585dbddacba4bdc88c836b5eb67f26f011883f8cb99d007b87b60629c8bc3ccf9cb00fecb405cf034600fc32c00ec733040064f1da9d9b6ffb2a812f11fd365b9dc86a0407a800ca9650509018a0064fdefdab89a4196176a7a50618003721d41077dc8fe7b05b89ba19897a1ae0e067cb9e76b044b43fb2d20142853d262a65c73b05de842b4160123c65e73b05cf2ebfb1a81015b559c6060b8052917c57200fdcb2044c803fb2d8172d72b078283fb69a0128d0e912a2c86a45ac2fc2f6060c9ae1ab1bc18f03f4712c1207e57b36a223d18372872056956323a060a8fcaa720ca810f570056d12e72a2fa6be064cdcf2a571cac1060c44c0aa84d83e5cccbb4b85aac4845bcff42ad4c9dc08de9975cec1013fd4b188ded8eac3f45b43fc3883c43e4481ee8077f56912a7262f66b25a67a167e062ddebddedcd9ca93e93c11c0ba8af8288b6325cc1f628e5630fe06806e278341b54ad4c428dfa45c81a429429004ff77e17207000edca504488fc03f728e0100ca931043fb6a6013b30be0fdca58049f83fb5ce0100ed8710561eedc9e73b044d5f20dac18ae7a6772 (cond (Nat.blt j 13) 0x1620018c57a56f8187500a43200437290a0110ae0837a3a83ee6f0a9c864a072939cec106a017911850f489cfacddc42377e11877a31b30178d6e0186f5a64e25a41fa462b9c864a04894fa4dd76ffb22812340fba42805ef6eb71ce81badc64a05df46b40060b49dc18f062d3ac4be57e57a06084bd002e9910100ba4220729b9d6c15ba0dcb4280437298a01cbe864a04ce0ed80060a81820066e829488039da14cd02e5086017ae7a62e016608ca5894e912c9fe407a50e23b14330f10a05ee0fec648043940066a8187c7e40608818a000754110419f0066dc02615181060d1c8c2610ca01fdc8439040321d00100c754504fa4181fd97b1311e95b9d6c86e099868565419a9b4c853a04372e520107407301fdc182d6fc41fcc18672b40086537056b020034e44a435fa4ca372ba1ac16290018fd5fd064ec3fb1da016b52418b900ca873057cd7ad7b41acbd8bdc96ac6ee531cec13b29b9cec17bd0feb948050f6e7729a813003b6e4815ea0079c1b110feca980418e9066802b418206ef0628418eb06180372a520129ab1bf90d8ee092f91a70094324052de52a0ca8100b4324051f652a14e815e767c57b57d2eab4dc83a065298ca812a0348d90c9ec5784036e99010018e0060dc03b21d416a342d06385dadd8c9f50d4037219017a97403b299417b20dca648051b192a0ca81 0x4197c2784220eb76a6f46670760a8243cc0067b01a680085435061531cec163a00864370598d984c882e98ca01b6dca5a06db7216811227630ba06f0a30ec64a532a04e0b96428042e58860156062a531a04190c42012200018aa1ab4714ef065cc36e592010db96280436e58e0157896a854a065aa0ca8196a843a065aa14e8166763563337c063b65a94ca8162eb54c73b053a836d50a0100dba54040061f819b84736780e837c0608ee5b1d6c13f217e7380019fe063d818760f5270666068b01a2a062f018aa061c01ddde41e0cd1acc1c5fcd7edc8d8a1bfdbf47062c8446713f18b81bacbe9cdc1a8de4de854234418b6387f0352752533d23db9c854a052907e89a07f07060882f8825cb80061d018f4067f09b8186e068a018a877733206f062e9c844f5cd59903cdbf5bedfc57e4025909812f7067376b64c73b041a280730746af46362400a854004260842016e53743fd2c7062c07d882ba062b19a1a1878ccdc50b01f70dc642805ff02e36ff9da81c64e73b05c9801f10e44771ef7252ed0a1600066941f42a0c9199c00db642804029908815b900ba643046e98fc2901e598cc8005eb5f600a86400436e1920149da58f0372952010a52c02a1080110fe43fb212014610b1c6c17ed7b13bd00187b0dc8648049342d81cc8942e5082016f6532979cec142a530a0652994e81))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x418b42f96ef0a80dcb968045f401d0c801065b509c021d09415b75af06ab018bb0fe5a728ed05715d403b21cc113a7bc0f6eb9d6c138de85b4deccc998cce41d8fd4073c28db0cc50b80065a10a42069b9cecdac00659d6a90848c403295101183290ca013f863ecb9e75b041c0fbc0062c16b0fcc1a2f66a1a5064a59d07f018a44365ea6e32c036e59014e9b6ca54a044c1ec8222b1110018f636d7bb733061c4fb85a0fbee7721681778062064c404316be193944b5cdc7060f56a418adca9e75b043fb29a010c192e1a027138d061b5e94faf73f9d6811c6010b5ae80372d8814e0128732b6dc75a0418377a969b67e7e9b14ca811b413f7a01a517e165b6dc54a04f9550b1c6c1c54e73b047beebfb16810018e82bc7e76ef6e26ba069c818ea1323e5061b50f5e8cb063e0187f061dc18730dca968059896e15e9af50910c8f84de5de9733e1762019310e33eb1b1c84e73b06db72128126417db6c854a044f0ef4dad9c2db550a811e8d54e73b06ebfb568101ef59c818e653fc85e74b046b900018be6e506381ae04a01863433779192e46fcee819e9060acac9ac1ef418c18419f456f1372650ed0ee55ad0dc057b96707b30ba643805aca6e74b0489437298e015f00019bc062e9b8418bc00c7435052d06e92801a637b80e1067bc18a70648c2d44063501c4c0fb96480402e59101 0x1061b8197777a06bc50fc197f66046206d9c186c065d5bec197d72306d9418403fb5d017e7541aaa96ba75a06e5b5d6c1563a96d75b0418ba420061b1dd07d1a91d8c196f3e50dba4380418650da6428055995a036a10e010e70dba6380436e98a01da8ec7b040258c98167b062b4f90258c82010d96328059a65b6e968156262a541a04c004310304ca90428109631080436e8ca0100a63130599006be060e419626ee060dcc21c9990b9643805ab06060e9d89cb4193d075060d14d82e002e58d012a30b9320805bbcc9904281541870b04006cc5ae1494600fedc4041832064f4c8908c196362442606cad4a98819f8196506f6b0068b89a4ef0c948a8196d00dcb6004ce8f988a8db6e7290e810db932804006cb0c95bec6a82d98802d0e06a06abd9f949819616ac34ffc182e4223b86ae0658c512e729d68106adcafe7b05f89e88995626742c001b29063a819ca060ac2cd7f4ff0ffdaac19600948c18b946b062f42c469d684e1677a910bf5fcde841823065d8dec6816bd0f4d80668825fec05b23f942595a874a05b801af501ab01b260b00ae064520062e97e873f93fc6a8064f5917833d6818b646857e1647a6063896f909402a58d811a32fe363b9dc75a04eec1a9ff8192ba6c743a041af12f8dc7fe4b05aed37f4065bf21790ec1001969066882a9e4fa062c118818bc5b85f6) (cond (Nat.blt j 17) 0x1531263065841dbae3f1ec196da85a0436a14a010fed968041829d9eb85a075bae16810d95428043fb59201060ed936a0a814ac001bad067982881f928018af06781a8528d748533900ec75304031d48c17bb7148641001ba94d1f018ab066f19f51fdcac19e007e07a064f4447a0a2a95c74b05ed1493b71d0e41066b8006e981967479066edc990c819364e6064e9cf5062a062a019b967a47c066c41ed60771419ad06280187e062936179d2c1279ec8f74b046a13b10f10ec2d42848063ca14b1c6c1001ba2069811d419b772242e064c93881936317e818a4066d59d91e01dc1cc1b70377fec874904873a4e9067b90e50e158c2c8a00fec45048061ca14b106c1d85e43b06db614a81001b7c064f41a3a46f061f819af6704726fe066cc1c41af306bc4dc018667f43ee061d819e93419a385ec73a041b697a76b30074102055d01cffb10424106ae0192d064a52b52e4ec361fb12c153a001b77064e11a81879066a99ad1b41b0708606bb0dadfbcfa418714a7065f82d9e8d5c4006dd91a41878066a59a91b1be019ad72d06b1819c02e595410db9528051941b41a626ec7a076b4f072f068982cff71d02412e15730f5001874065f5e801af706706376100fedc604600fec7504294306abc2bc1cb72bb1ec106500187006685c955a2a5b716c17791f9065d0c061ac956d001b6c6f3 (cond (Nat.blt j 18) 0x1068853a5f065a01962065e02f4df818e4061a8186e4c6066d019aa4e667e273067dc527f4e4dbec86a07fb21c241ec8f73b04a9806a02f42e52a50002594901067fc1afa07a0fb0f74a95333e14343a2b94c72b040310c901066f819badc4e73b0558d6dc900fedb4052e91c88c80372d001b4d862a04190c8ee7b21a8127200fec8504e88aed9fad320ca817b2062bd2df597a0ec12767819ef0158ccfc19ee2754b50638dec0567b001b83bc2a83addf9eac18a0068d4df3723dd6c162900ca94504d8bb23dd6c13e9ec6f75b0690b1c6c13bb181ae74ad2a153d3836e90a015e26680678c3690ca01daec86a076bb1928137636f068c00263b9dc64a04dd0db41a2e0019ed069b56e96f8031d9541061068f1a9c19ab0e20be00edc73048aaa771d681b9dc76a049d928b6bb1da81531066e16dc36e9920167833a0a7065b018a60da8548045ddde0183b4f4300067fc19e5068bc1a657730bb0b770031d494100c76510418f0063b818b206188193cfec521904031cc84117200ec655041871060d4a0689819b647b061b5fed3b8df0666d6ad066d0197b065df6ebb1ac1bafed6a050bf597b0ec1b4d652a04006bb94e14d81aac065989a0707bd9eb86a06536a0a810fed948040067c41a37064c05a0182c062981a257e80ad0a938f060d818e2301a2767266e5b206c0d65328041ae9 0x41872001a7b16b670063167061b5f32279b127064b819e276a56c37c6622ab0dca92804186a065e5cac3a41ae40e34c3060a8798ab87d43650ca013c0069e0de58fdcb41ae00065320044d1fb0a0d9642805ca47c5ff018221ec0e23eb0f67b2968133f0036950a0196a542a053f00365890192a531a043648420101fb4025908c1426531a04036591013e00d9420805098c4281001a6836962f138060e02dc1ab25615703fe73927900d9642049ec2d1fdc2b25294ca81d6eca5a05ab93bccbe94b1c6c1b4da52a0436e952014ad060e0006d8c1a6106aec7b018b03626282696f20b006aadbd84c44b41c49e83ec61c1d82a9fc46bb67b1d6810a5d6ec85a042ac2b1fac2b54e0006ae0612e12a633060c00372a4812e406da9bb9cb02b01aa76f2066f01970065b818f61e852e5b20f7062b01cc19e262496dc75a0428829036a14e010700a4062b1fac29428029f5bb1d6817e60a75330a8001a392a92427283e052a33a066e0006ac829c1aa26ed067c44a04901ab0068a025948601005421104187d0819b5065a41967063bc784fad4f818a56f9076001a357b70a406f8d3b41c270965318041a24068a01a7406d91a9c1a7e6e9067b4490480cd6a571cec16a027506100953260419f80be3e70639419ab18a8139431052aa00a841b616a40a0069ec4843f5ee419cee01bbf069c41a25))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x49825b6e128196db54a065b6e928122f542870b076e39cec1dbec85a0692e0ca8100a4202042c036e8820177b001abb068e16e85b909c8bc021909c1621870b040721562077b9da54a0418ad56a001e41f8698689aac18a807a33d2e67a512506c8169c1d819fd2458818f7065a418f37365b9d6c1283e01c990619435bd94da52a041bd4f8006acc1aab07b1a317f6a8062941dcce84881afd768069b1807607313f063c14ac6063d172b60618477a25a4067e99201c0186324df419663b467c6819b2141c65060e4183f060f41841894f403b695415301f10dd948a109c89c18c5ad68418a8b9d542a05590006ac03fc1afa765069a553b1679066bd5a088ca1636ff5633018a6001aaf062d01aa7060b81dc5fc5eda9018a10733360fe06be5d901a68501c81bc4ec18ec52700edc770418ef48ac4183c0da632805df15f819f44e5b729681069060f00294c801064f8036a18010fed868076179cec1372064fcea59c59bc19a773922356000a643105bd870c187d53a13ab94d73b047e4fbc991b7fb78fec07a40b90641680ad642a81b05bb5eac25908201190a8c42813f7001bac067b819a00f0462b9d854a054cc18760b47c2a190e9c6c16e83ef42a531a04fcc0069f43b01ae7732068d802a594417cdf599598c1905b05a19c4186e2ac1e82b01f743d5341e653912f0b052f 0x15bf06d9c18a6066b818b3542a71b0419a76ed13b1e0068dc1a6d1b2066e495b90db94280418fb06e0e40609854e312a12b0c02994cc16ed5b9138062d1784006bb44b528c182606cf50a99468147b12a12d77112b001b61066a1ba018ad072bd6e5c984a429018a55b6062c4cd56f9de8250c82011341e36e3061bcca94428106384006cf819a56e5062a8187d069d41af216d00dcb9004ca442a34be2bb00b942405eaccc17ac18ac116c4b8018a0371201aea3b676342a631a04006bc81b3a06685b84197d169072a16c81aee1ea1e64b84794e73681267674bb5af32e062a8006bc41b3900c865505bf55ce93214e81a4c863a0418a65ab061e8dad094c428106b8cebdcf24a98c681001af316206cf5ba019f20b6738781a70062dd7c89bcb069a81a68421870b041b2e23f543870b0430639d6906909949908590c2817a3001b3306db01aef063d1cd018b300a832404a9c4f41b387a306a9c1ccfbdadc7b07b41c782ea1be1791a70f600a862205cf1521a430a0480dba218065b7216817a72e7001b2d06d981ae9063b82c46e46d5af818bb0ad370501a6413806ccddf81aa206e0ac3ea6b2069a88e369b9cec17c1ce20679c1a6b06cc10f5cb4be018ac2fa26406985abc79879c1c722e473906dbc261086012bd54a832a049f81c2f2663cc579062f03e85fc8e08ece8436588601) (cond (Nat.blt j 22) 0x4d818876fa9928136d0db432804006d94e062a818b80739c1e41b3f1ba06ed4182006c908ec8dc19351f6301c6400edca3059d403fb2941257f81aec068b81a2c063e5a6204ff5ad4e847dea9f75b041cef47db4ca52a0773aa528136706cc8586e7214e81ea6f75b056bc36e4c601db9ea6b0407e8065b81b2d366001b3e0c1cbc06e1281af2301243703e70609d16683365f506afc1abb06ae5eb5f9d1ec1b2e06ca9b952c85a92cc4c84cdce4192421a870a05ff97c81d51f8006ee0196306c06cb81cec12622e22a064c04883940372a50136d3e45c506af01a70069b819f62e86650042102047d819ab09641080436a1920117a06694006ce41a3806de46a08a50e9df9c80b297b818f915984cbc1ab406ac818fd0740a2583694ca0121a530a041b21daec85a052a04a52a5fd5cbc1b17a4192c001b2d06df4ce018e35ea77a225064948841927068d01b2506ca41be41a41e03663670f036b063e5df9df01b233aa361d9eca6a0579c5dc192a94dc73a043ca536e8a81069ed52884281060e8006acc18e0638364361001b2f4306f6072f4fa87fc7ec192117e06de49f05907a41a76143073fc1ab21a863794a852a04077206dd578803214d413a1060dcda0da4006bd4306dcd783fb214e41777134001cf906ab018b163194a652a04006bfc1c32069d07dc7cc18f9068985d81cb5 0x14a54b42e02ba2bf1742be627009bc8a8a06cd8183267926b065a4ac5dc0bc0fc41a324661ee6a32bc06cb81b2a6ba7606a5068d9ed0187006fa41c2667806be01963173854f73b042e43b2a5a01ecaf85b04a98006f8c606cc8186c26b267065941cb527806ca87a81be5060c01b34065c5af81820060a01c99cddabb23f9ec116c066dc9ed6cd1fc467306bcc1938064f85b436e48601b9c832a040063d819230732fd001b701e526626213e0a406ed81b68641be63018f5067f419f90648819f7063841bac1a55ba7ff53c53714ff5488206ef98adff41b6406d806a41aa72227e3068a46803bc5ec3ddded8a45f92d4006dbc4f499498428c1b6706ed4b067e16e54ec43fc1e46018f406eadff94d819fc1a40648419250c1b6306cfc6a01aa606af024b462807907c2fb001b6e26413c2600a206d981bb42819f75b853a0cfec19fb1a306490206cf869c1abb06a941a3f067d570638478c1d2262c2377f17ed17a179072001b6d589062f8333713b26323f0a106d941bb3067d96dd4e40372a4013f91e1063c41ba87fb533067cc19f9074818a9ff5ced7a8698d857c97b58941f1ad45dc006dac78141c18f006e9dfe94c81fc1bb100542130418b9067cd6d018bb067c41cfe6287fb06ee9ff49808f0193a1fb071a4767b4a44a54ef210060ad2a41b3c62500ba420040372e4812c18fe)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1063c403150d417fc2f6badc54a05b918ec187367da4dc53a041b763840b007598fbc3b6a52010edb94805590506ec5da90ac0301c24063ac1a7fedcf75b041d31fedc879041aa37a11a0064e41bf03ee0bb06590dddd9c18bdedafc8b043b6992010eda428069b714e8142a851a042d21471c2c177d326510a04c88006fb19cd4c94cc02a1080070b41bf427c23b065e87fcab81bfa2af061941d3a3ac6c1cea06f801b6706cfc1b3b2ad064ac18a10618dbac190c8201141b3206bc01a74069c8193f6a86367762fb064b81be53e35706a533552e1b46f21a966266128a9ee7721281281af723a36906986db610a81d84e73b04006fbd606d88187c06eec192606cd87e81bf5061801b6427b27706fcc19b6458f98f4b00ca8500491c182f6a210031cc8c106ca01abc068d1a898c0a841a304ae2e72e9d54ec3b04006e9c7d81bf1060f01b6010182c67f358e47481ce11a10feb968041bee06cf418396aa06cc5b849d929cbcee7b1d6810c8c43f81a3800a636101bec1f33c1b3b060ddaa01b2f6bf06ccc1bee2742706fb6ef06adc1a372f10fdb6d854a040341b311f106fb09c89b91b0182f06ad5be40301b38060d19ec7c01beb27126d073e4ad01ab4091ac182e2f1065cc01ef2c1b37060cda909c09b0196a2b22bd08192c06fa88ad9e9dc4bc4fc819bd068cc1bb0063ec1b2b2aa 0x41c7906be9fe09801af406ed002614c011ff063941b2d5d808ae1c997c51901c666c19af72906485606f9c19d6dc1b01c24262001c7706be1fd8dec1b2c0657c1aec541c6908181dd96bc1bbc6e73aa001db0074c01c2607e06cac1c7606bddfd41bb1727066b41c644625ef06bc57b08d03b190a01515232063890a10a41a643793b706bd1f908c00372154106bb4606ec6ebb21a816ec6e86e33a60759429ae7b21281b9ed75a072135cec106cdc007084035d95411c1bb30eba54804e81ee9af57c2d9314ec10eb642807aff71a81ebfd76a059f81ab60019f473737aebdd6c1065ab23f5d6816780eca428041ab2678ca4d73b04006fcc1cfd0718c1abe00ca85707b2bdd6c11fe06b89f801ae0062b81bb206bd96dc18ea06ec0ddc77b01fc0ec8638043b2192010669419a15600e81f4075f81baa0eca948050872a75d6c1ebfdcaa0400064324041abb0edc758041aae7b87bc06ad03b721a0173757006e8c1b750eb864804383aff72281dc6f75b041b360edc648055940075b41be56c1c3306ab88241b7406ad1ec86c47e81ae806280f98f9c1a223373750758403fb7041446badc76a04b84bf2eb71d68106ed8c6e2662a6dc75a0402ea50016a33c9f02dce065c1dcce8c006efd5070b41aa82c19ab074ecc00f765507b6fddac106db01aac7aa1a906b801af6fedc709041b2b) (cond (Nat.blt j 26) 0x1065a9eb9dc83d01afe071001da57e9eb8fd7b041bfc001c70062ec1b27070b4fc9bd01d6d071a9cac18e30a0142845a5df81afb068801c47d068b720c424162a831a043b298a010768d780ff1cd01c41a41cc1bf8001c6c062fc1d614e24b14e74b4071801c36068070941bf716507277a06d06bdc0072d43841a210779c4070a034e2181ab600d7323041af9281d67591fc1aa35f7725002fd27b67b406fd12e400be441dfc3f109eddecc3a52e00073b02f41dfb063f81a78c85d73b0772150e41dc8531904035cc4c13e4534fed3109041bf3c85ed3b05e900077a01c600b606d8c18fb461462072b8ec81be906cbc1b2d06ca4182d0a30a406fbd624873f067941c7c47a62715bf9da81df43e10e43e9071d81bf306fc4e06785eb5e8de9dbb504b076306dd41bab0e17ee7b61281b6c842a0610b5c6c1001c3c0b2071f01caa06cad4941afd06c9da98182906c941b296ff5e20b17232067bb30a4ac06dc41be7864d73b06ebb61a81001c370af00fedc5041ca606c9c182506c841b2506f841cbf078c17f0192f06c06fd5fd4037214c1dc85219043fb21a0100da85007b63dd6c196a852a0723b5d681edaf75b05dddad01b7b4a04aa7340819b5067801c6c3ff46a5f7001afe7fc06bf01bb81265eb076f01e2d3218a8143f2e8862d71b041c27b9ed86a040074cc1de9066cc1c2b (cond (Nat.blt j 27) 0x15ad43e4f47847607ea06f2773f80eda628044c29b715281004bc1c38070d88594c281069d890b64218057829b70ca814f9125004ac1cf7071c81c68066b0196e06089efffb714e410f9070944e0fbc0321c0c1fed853904fb9991ec43b6a5a01070c01a75069bfb73dcec1074eea770ca81004901965723fedb659041c3c061d19fc1968071b01c3206dc01b6c069b4182a3e600fc87504a064dc18a77aa077b01c69070fc19a37f97e97ab504b41b39066a6e7b61681073b61535cec1001dae072b41ca90ff07894032e1dc106db402dd8d4100db764041cec76106b84036e19012018e2141932071e4406ae818f8edbfc8b041b6706d8c1c330e2060b4ae7b63f1ec106cc01a81c3c065c01c287b1018a49e41c31003ddcf01a2b071f41ce7078d41da0076d3fb6e1e41070bc18bb7fd06d8c18f35f76270b706fbc1c740e5066c53ec5e90891e55848901bfd1b2724831c70b052003d1ce41c2106ecc197b00edb75041c2c0dfe81b6000edc750418ef0b3003c41c7b7360738419260659019280953208058d41c6e068a188418ed06cf41a3a0b8fedc10904ab9f981b26070c9e9c5e000ee385d45cc1a2e06aa41933070dc1b7b077d13bc03721cc1493501b2e06ce81bfa06eb01b32072e418e2063a003f61d4195a832a043ae1520162f7c3063fddc823f5061bdcc85001db3070c01c26 0x1063e85b5ff41e3f072f01cb206f067d8186c060f0193e3367fe0a71a007d06eb019fc075075841d80073f85d01bbd0728c1d64073e1ee4036e594106ce01df000db860044075c819a916a073c0594036e9941067a01caa060a4406ea0533007387b7f1da81005bc1b2306ee01bbc061d8186c072a3b6ff1ec165db73a041cbd00ed86407b7ee9a81073a65b73b04036a1c410738c0369d901001e87b01aa7401cbd066b01cb00658919040deb14e4197a078a4036e1d41073901cc197d070001cf516506c81188ca81d310658036e15201064e57d41dce06a90d066a41cad06fc419a5279062f4036e980121a181978063a1fac1e2d072a81ca2067901abb0edb96804fa84c41c3d0dfac1a71428074a2e7715281065e9ac80160079998071a41aae06aa1bc85f73b041d746c4dd9004f81a7e6ba06be4c8c1d2a1e3077ec1bed281a44dce071dc186512d154ac20719c1aac071941aa6641d735a9691a580037e6001de5060cc9071e59cc013b069a81d21069edadc51e0484a81c36832c70b0484205b5a9dc54a041953076465767001ce8138065f41ca106f941e3e0a306bcc1a781bd00c8533041dc6f81dbe06a077801db83f964197826c73656db6a1681071bd35e7064ad0ccfe418af07488c461062ed9b5dfbfb6a1e4166a0f00edca98051b41c2d2c48e14f1c6c1067ba14f1c2c1)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x42188d41eeb073e46a01b2c006cd5076ac1c2c064a81c602c1ef17fb060801c2607c078d849c4a8036e15c112dedbf75b046a81cea00dba670401af078e15ec1e6f101ae9cb64219053d53ec3b6d9201063a82d001ac7fd4ee713941ce506fd5f75936dce810ed642804007aec6a4b076841c22064801c36067b94d14d41b704a54e306ff01cbc072073c8af8192206718192e079cc1cf0073a01a2a067b01b21060c86ac1a01ab8075bd5b5be8182f2a34311240a30c1b85fc5e01974532c70b04007ae469c9075fc1bfe067b01c340708018fe072e81cee068a0183006ad81d6d56b6f8060b41e7106fe928c1ce606bfc198ae03fc18780ecb96805ff81bc1d6606ac44073854c54c803b72141128195fc18721b00ff0f1071901c7a0f312e0f2006901d7c06ff418fb2fa06fdc1cb706cc01c05f5fc458dfb0182d4af06acc1e6e075901ce3073841f81d6a06abc18ab062941b28065c55a036d88601071881c781ae0fb6f400dc713043b81a610f084dc53a045dc187a0edcb68044a43b40078b81d2f077801de817f06807a942881bee00b7535041b3906af82f82c5800c7305041cac070f81bea06f98031c404107b0619492018a10628c1879072e41cb53d536dce8196db75a043b658a010ed96480419f94a3060841ab42b70ed5428041b62edfba5a040175066e81cbe075d419aa 0x41da80708c1c79071f4196f602ed9073c41ab76e9b710e8106ced3d0007dfc7d1c061077b81872076c81a73061d41b21076d81daa07be9ec85fd4b043c81c76071c81bfc076941f6c06ea80321d0c106cd91d81977077a81ebc282c42dd1e84001f7c1f1641d2a079f9e077ac186f076bc1a70061c81afe076cc1f3e079d87a50475065d81ebb074b81d2c6780eb062e019ba1fc381da30688819e407dabfb61d24106cd03c01de876c1bfb71d24185dc73a041ab106ce3fb7106410ff066f01a72071b85d7b5ff12c1001f7607ba58077941869076a41a6a061b01da106392e7b71e81c85d43b041bf6ed4320907f50c82411f3c85ed4b07b1ff52c1062c8006bd41d301e4441df706bb56d01d7a076881dbe0719c1c6b071b46573a9dc74a042a01cbe181aa4066c8007db4788a073ecf075e01df507da81afe078a41dbc061801da006984186300c8545041b78063a01da9075cc1beedc74219041c630719c196bc85d74b042906b81cbaedcf74b0610b1c2c1069fa1531c6c1066ac1e270b6841c70b04662a841a05fa001b9181db306bec1dec07d841d6f075dc1b31073e0193e079d81b700e4075ac36e10e01070ec1c6106f9f217dd2c106588196896a842a04187f96db85a05d001e63074f86d01eba0b70708c1c6107d581dac070b41c27373064bc192b301ef2074e1ff01881821) (cond (Nat.blt j 31) 0x15fe073d48f41841941aab44406dd41ba20095426041fb8078d5ea80194848132b06ee0cc15c0006c07bd41df106d26306efd7ec8e81881aa80dc954804d581ba20dc8628041be9073c01cae068d81d3c23006edc1e78201d6a06ed4ce41ba900f7635044ec36a0ca0132a56b12b0eda54804caa9770ca813240ba5218041f7a06286eb7216816a6075d0b22962d076c40064063641a7f0768da06de0e06de81a2f062eddfcd0638de8c5c01dbe281af563862c0db9548041daf95b632a06db720e81001ee80607d92365ee22d281b760dc852805006ef41ce407bc81ca2068a81d3006eac1bb106db41b62521870b0437254a01181e23076dc187806dbd8c418bc063ac3625076a652d94a8113822613d008c41ef1edfcb6a057f01da05fd65dc83a041aea018588b8d0dc8538041b6d201a22069b8bd0182c52e1d587b7f2e6810b40b596b532a054dc1aac06b9818b454dc83a06d7720e8106d942cd4ebb7f2d6815380089d1181a6c0dc854804187c00cb957054b01b7d0790e400b9642053801aa50b954280418ac06cfc02cc0dc8638041b3f077ec1dbf06d8cba14b91b80101f2a00807bbc020197300707ab0032e14c100507ab4032a14c100307c840081da02b1001fa21f7064077c41db5076cc1dad061d41a76061e1f074c01ea4107bc70e70a62108041b21076d8197b06eb418fd (cond (Nat.blt j 32) 0x1159c17f01a677ee65c832a06ebb71a81dc8f73b041de023a00aa81ded27d1fba9d832a07b63dcec100a9c2c41c330edcb98043b72d2011260edc858041f2f170074cc1a7906c8c1ae5393a2e5b216c1062885c09d8206fdcded6bd69c02a20a0a019237e8064ac193a26106c8cfb56ec3ae5920107be019a2070941d60075d83fad9201ca5d73b06dbb696812e8a52d71b04007d070c01f82802982909f000000fc106fc4372dd601441ce94c0371d901077acf27007406d07806ee4e07cd81d280708419a0076c8690036e15012c18bda96c85b04cf85076981ce000fca7507b7f1d681128edfca9a043e83f43f81af506ec018fd001ec9cc1ab807bb1b069a15371ce81101bae095e569819c3e83ed5f81af306f9818fb009c4032e554107dac194efc3e4cec1af106f9018f9009bd6803e55fc1a0007607126e07cac19750769c5e45d01de406fd819b712065dc73a058fc1dbd78007606e06006eb019c19f1078f018b106ea01aa3077a81f2e234181db1075ec1ae306490006ffc3729da0100ca87104197e069b819ee06ae81de7062b819ec075f17b0187706d80026806ef81cb50c19ed061f41e26073d418b006a8d8d01f28088fc197d067ac1de6001c41c099c1df5078dc189b06e8c1ba7062b01a7e639077941dbd778076b01da006af88d418ff201d70001ef8266070072cc1a3b 0x43b6a4a0100ba01b2d0e600eba5405df019e8071ac1da62f2a54d73b06e7b69681003a81bf60ee06fcc1eaa5f23306a853c0828265e006ff81ea20627bd5e7070a81be553e53d003b41e795f9075c0183400b883b01c6e75e1632c1d2f069b4286a0a1a0eb02610c601217ed6b97dd99c7067881c65076801d74076981899f02077d01c210609d9c5a9000ea2e0079a01ef706d8c1e29071b1c741f6b1ac075bc1eb867306ff852b3a96d73b0548ea575cac17b70648ee7b71a8106a90c7fd060841de6070ac1c3107bc9400398af01e6407ad19bc1bfa662641f671a806ce5a89606acc1e6006484b003842861077f899ccf10981ab400ae83901e6a0a1881eed07bc41c6655613b5c1f651a6075a430749c1ffc5b618ea96e0ec41bfa06fe05077f42281e2e6ac063fc18230646141a7065a590779c00e30e10a0fc1c65504e83b71d201074941aad07df81a65068ac1aaf5ec0a6432805e919f5aa4196f078ac1de42489c00e02b6078f8283e07ba56c81bf607bb41d653a60085425041b38077f81c61411136481f601a1074881aaa066d81d74075a01daa1b63c1b3e00d8655041e38063e5a981e2818196c43b0c1aab265698ca817f37f700ac81e3000eba640419b2070d41d7066c6e1b9eda6a0400b92af070eca301f3a17b074f81dbc076e01bfd0708c1f01ee442965a832a041e2c))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x4b9019a10edb428041c690c1a200ed86480419bc069a419f100cb41cbd2a5cbd864a06d3614e810cb4328040070ecca41f7a0728432e4ca010ecb94804bec19f8072dc1a3407a941b3e065b01d7a0719c9fc1975001eb01300ec8548041ee3076c81ea9068f018c03721c4106cf41eea070cc2078dc1d7b07190186a2af6e7066d9ad02800072dc1e6607a9c1a3a0a18c1e6c06dd81b3807bcc1f62065a019ab070dc1b3a76c07a841e7d00ba764041dc207e065e81dbd073ec1a2115c98032107b9c1c30079881e640c1ae8189cbfb61c241001f2e2ff267078b01d642680618fb23f5ec1c65ed3b05c90007aa8bf01ee2070ac1ae3060f01860078941c6a071c02f41f31edaf76b041c8007ca41ea21241202fa0a1901aa507f0630759c1dc1fa50a0d001d0c5c1076a01ca51e517a0edcb58041cd70709c1ebe55aac1c38201ee45e562e623581dff0eb94280599402e508813ab065d41f6d00b64260419f6071e41db40feb62806a535cec12c2079dc19380709c188ebc1aea73d3b0001e7a0fc6a5070c01b330707eb5f506fdd0dd0e9fdc0079e43ec1da039a901c2f069f02833070b41c2b07b841bdfa97d17f81b34070f41c3307bad8841c273b10eb5428057d9fd49069fc1ae942f96a531a043ae58a0100b9624057c42e58420107d8ceb401904001067b0196a065bd0b2a5b5d2c1 0x41e6b00edc1e7600ed81eab00ed7fb50424100eccbf0007a3bd001e48b000792aa001e0f8c0077678006dc4a801b60a8006d43b214a01001cbb0a2001841a3c001903ad8860100180182001d6aa0018019ba01e0688c06c1a2a0028327380019c03ae5901001ee900f754504007b9c035d5141001f2900f753504007c9c1a2601400b632404007de0035d4541001fa100d731104007ee568800a3e819ed005588b4029406080030500a643404034da81ce200c07fd80301bab00b06fa002c1ba700a06f900281c6f009071d40258c84100a071c97a00241e7b008079f001c1e7d00607a900141ee200407bec00c28220020a08c007ba02065841eea07bd81cef06af4013f0a2842871098bc1de007691b8cbdc1cfe0bc0058028a006b842ec2cc1fc1da3741abb065ac1f2607bd01de3065f81b71198c81c72071d8197b06db41eb407ac01ff8069adca1307aa85069942c4406eb5af019ee06bbc1e63078fc187600dca67042a88881e6a2e40abfdc870905cf0013c065e01b6a07ac41e7644ae40073981ee033213b065dc1b6907ac1107ce81bff067881de3078fc1a31067a81ba90780a1a4ae0c40013b07afc1ebb07bbc1dbe07c841ae6302b092fc06ea02065d81b6807abc1a6006784af01e3e0759819e900cc04d81eba13a07e841ca8064ec1da70768c1c703b12bb3ea070ac1a3f6b0) (cond (Nat.blt j 36) 0x1069201fef0a406cb82b41bbcfdc874904607c063843342ad95c43f8caed85a042b40443b02e0407a07b9cc6be066141fec0a106cac2a81bb90a6cc3ac2e4293e07397f61486410a55b21fb52c10a77c038d07b9096bb063081fe907e06ca029c1bb60e90b62b806b901aaf662078f1e36c0a650034c07b8c86ba075e01ebd07ae42f022b706ab82982b81b2706b06300a07ae02e41ebc0bb0e70b41c1d2e0b30e0075dc1ee2075b6c843a0418b9dc8f74b04037210c17c30a1352ca5d74b041a3300707af426b40e20af3b833007b1001460e10ad0ba0ae075c41de6076ec1d0d07507f84ac02801e41e81f81eb206706f07082a575cec1852d71b041d6d681ab532d0020a00020c2b01c01bc1f15001fec07dcc1d37071bc2a428240bc001b01f01801d69070b01b5206ac41d300a5070f8307fac2823074d82ec2a000f1360003841aac003a0f8c00e706b8800e606ba400e506c90042237d0038cecc042037800381b9c00e0baedc5a0400be226baec85a040224b9ec85a0400ab2226b400886a7721681002a01b6200fd3b63dd2c10029548c01fb6be007e8294182e00fbfb6bdcec100fb4598007fb9d843a0401f406fd401f3b6c853a04007ab9d852a040078b9da32a040076b9d832a0401ebb6c852a040073061cc03be074d003bd3b4001d0ef0aa0007d074fc03ba1eb00ee42e803b8 (cond (Nat.blt j 37) 0x44b46103b42e45077e41df30e30f66803b729010a306bf0037294c132473d001941901e070f142a0ec06dcce883c8e8c1afa0b2323003a50077bc28b60018c1cbd1bb0e51bc001d418840ee4270e919e0fd0ff081a210cc801cbc078ac0060074076b41eaf076e82b8bfc1af60ee06abc1b6f0ad07f00180286964df800727c2a03881e41cb93b107b845eb9f75b06e7b71681122641fa30f80fa07aac28665bf6150e41001bdb06e681b42901d4eb42f81cb5075841d75203dc0254840107e801f780a2b03ae486010fe0b20760a823b0e7141b670e6061c01bf506bbae728ca812f6ecaf73b05cb839b2975cac106e1601e9061ec007dec2e82981de61ea0140b7072b81b81f4206fb81bf0064983841b620b91c3c41fa407de88f81dbf0a1a45182ac04c1983c83a81f01b403f61cc106b00fe877041eb13a307acc2d01cab388142b8bbc1ae606ecc2f8192306cfc40ee07e841f77076f02866d85f73b0432e486010a6006079f01b00061343b03902c01ca70674872374260ea0bc1432950a011403b2954172f017a42bc186106ce00075d41da217007501b063e819e706ea0b98065a1c2a81ca10edca6805e0741302300e3075fc18f80a5066c54d73b0401185829c1c7e0a3a02d82dc1982cc18f63fd075f5c0e112e22e0030729400c2e00082838012503bc1eea0bb0bc3db841d36 0x10040d10a8c54ed3b0400ca381a6500318390008a06db800835078c01190e6004601c3d0041c197200412b00412b0083d42c2cc01c2d801c1ba900707a073d001c4d001c212300713100730fa001cb06da00182bc0181fbd00613e00607107aac0141c01e7c0040f5003135002137003140082d0006806b06cb419f8076c04902001a41f41a01f02801e320eb0a43270f70f00b60797a206cb81de6001ec19c2c4a0f442d0ef1c1fae))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v376 : CC8.value h 376 = h 1 7 8 := CC8.value_turn h 1 7 8
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219, v3021]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v376]
      cases h 1 7 8 <;> decide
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
