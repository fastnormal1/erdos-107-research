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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,false)],[(2748,false)],[(376,false)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400e20ba96380400b80f309876380400be0ba95380400b90ef09875380400ba0ba94380400eb09874380400b209854380400f00c654380400ee0b654380400ec09654380400a60e109876280400ac0ba95280400a70bd09875280400e409654280400a60ba93280400ef0b7098732804007e09853280400bc065432804007e0ba95180400790af09875080400b609654080400e30ab09873080400b206543080400a709872080400ae06542080400a009832080400aa06541080406403b2e8c101700dcba104006800dba92040180372a14100c44032ea14100210024e00cba8304010032a604100210011c00ba98404000000cf0402ea604100400cba6704000000df04032e994101200ba9640404002ea588100500b976004011f0098764040000000f05c00987620401c02ea55010000001fc15c0261d5010000001bc100ba942040480261d10101900c65440405c02d9510101500965440404c0259508101100765400407802a1cc0101c100261cd0101a000001f040261cc81017008743704054021d0d410130087430040000005f0401950d0101e00d8713040700321c54101a00c871304060021d058101600874140400c60021c04800002bc100873140403c021cc44100a007321104020014c84c1006005321104010010c84c100000027c1004321104000000ef04021c40c1 0x7b5cc8641009a45bbb1cc86410099f698c864100997618c86410098f218c8641009844ab1d8c8641008ff694c8641008f7614c8641008ef214c8641008e449b9d4c8641008dc4935d4c8641008d448b1d4c8641008cc482dd4c8641008c4391d94c8641008bf650c8641008b75d0c8641008af1d0c8641008a4299d50c8641005bfb72a0241005d7b6ea0241005cc5e3b2ea0241005c45db72ea0241005afb2e60241001ebb1d502410048371cc82410039b1d4c82410059c5b32ea04241002ebb6604241007dbfa1c4241007d3f61c4241007cbb61c4241007c3f21c4241007bbb21c4241007b3721c4241007a84b32e1c4241007943ab5cc842410078c3a31cc84241007842b9d4c842410059c3faea601005943f6ea6010058c3b6ea601005843eea5a01004fc3aea5a01004f436ea5a01004ec3eea5601004e436ea5601004dc3eea5201004d43aea5201004cc36ea5201004c42ea59201004bc2ea55201002139004a44fc261d5201005983b1952010059037195201005883ad952010058036d95201004f832d95201004f036995201004e82e995201004e032595201004d82e595201004d03b426195201004c83b821d95201003d03eea4e01004903c82ea5ce01004ec3b61ce01004e43b21ce01004dc3721ce01004d43ae1ce01004cc36e1ce01004c436a1ce01004bc3dc3661ce01) (cond (Nat.blt j 3) 0x40234974a81b04036c232972a81b040379932a81b040377632a81b040375532a81b040373432a81b040371632981b04036f532981b04036d432981b04036b329741a040369236532741b04036a871d80b040368871c40b040366871c30b040266732c10b040362871c10b0401f4972a80b0401f2971a80b0401b6543710b0401b4542710b0401fe632710b040220532710b040236327410a040277fedca8904027dfedba8904027b2a0edcba89040270fedc989040067feda849040275feba849040273edba849040271276dcba84904026becb98490401b4eca97490401b2dca974904067fb6a06410099fb6ea0641009949abb2ea06410098c9a372ea0641008f7b2e606410069bb6a5c64100693b2a5c64100bbbfb61c64100bb3fb21c64100babf721c64100ba3b721c64100b988a372e1c6410021a400b8c8c08d72ea1c641005bfb2194641005b772194641005c76a5d06410031a100a7635040089b002a522522acba8319040228cba6319040226cba5319040160d86531904013ec865319040128d754319040126c75431904027813eda97219040276fe87219040274ed87219040272ec87219040270dc8721904017cfe7521904012ec7652190400f6d7542190400f4c754219040275ca93219040273fd83219040271ec8321904026f1b4cb8321904026d172fe7321904026b170 0x1010beeb61da81010b72761da81010aee761da81010a4ffaeb21da810109ee721da8100cdb61b9d6c1010a36fa1d6810109b2fa1d6810109327a1d6810108b1ba1d68100fc32eb5d6c100cab21b5d6c100ff32f61d68100feae761d68100fe2a761d68100fdb1b61d68100fd2db61d68100fc8f8aeb21d68100fc2e721d68100fbaa721d68100fb2db21d68100faa9b21d68100fa25b21d68100f9a9ae1d68100f925ae1d68100f885fa5aa1d68100eaeea3b52c100bc2a5fb52c100bbaa5f712c100bb2a5f612c100baaa5f212c1005ca56a1d28100b8219770ec100aa5d9370ec100e832eb5cec100ff2e761ce8100feaa761ce8100fe31b61ce8100fdad761ce8100fd2d361ce8100ac21971cec100fc0dcaeb21ce8100fbae721ce8100fb2a721ce8100faad721ce8100fa29721ce8100f9ad321ce8100f9252e1ce8100f8992e1ce8100f8152e1ce8100ef84b25aa1ce8100ef04aa56a1ce8100ee84a196a1ce8100ee049a52a1ce8100ed849192a1ce8100ed048952a1ce8100ec8de99661ce8100ec0de19261ce8100eb8dd95261ce81003e996a1ca81003e252a1ca81003d98ea1ca81003d14ea1ca8100db18e61ca8100da94e61ca8100be6e63706c100df21cb706c100ea4ab9ccb706c1008faa5f506c100bd4beaea31c6c100bbee631c6c100e854cae06c100dfccadd0681)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x46e44ecfbc6ec422f22926535188190c820116636e0b954380404e14614a53a60620653108041b8ca41bc9cc02a610c10b9532804194194c82011a8539841a04180fa43f2d8e011b4477432710b054b90fadb610e81ed8741907b610424123a010c8a9c3f2e4e010fcb948043f2e5a0113e17612837806143f2fc33e0630943208042cc8ccfc02594ca0117e01a0fecb58043fb2da010fecb98043fb2d2010e954c07f077081cc026c0fca938043f2a52010fca958043f2a5a011e21761720fe0094326043ee4ca010fb9538050e32e75cec1cb9d75b04af4dc5801195084ff42f8988d98f007310104ba4f432d35cec1cb5d73b072db5d6c107e0b5310805098ee994ea06c13260b65328042d0c82011fa00fe0fd03fb72e010fedca8043fb29a010feca980467403b61d412bc00d753504035d8d41ca6d75b041c4eb803b737437036aca9d73b0772a50a41ca9d75b0438ccec250842013ff2a6011cb2ffb6a810118f72bfa2c1011a76ebfa2c10119d1b32ebfa2c1010f7b2bf62c10118faebf62c1008c7b6bf22c1010ffaebf22c1010d72bfb6281010eeebfb6281010d6e7fb6281010deebfb2281010d6ebf72281010cd0e32ebb62c1010bb2a7b62c1010bf6ebb22c1010b6ebb722810109ee7b72281010bb2eb61ec1010df73a1da81010d76fa1da81010a32eb5dac1010c72f61da81 0x14bd1ba4ef3ee2a079d001a9822b651b41b48e41b8280fb404e14bd0f116247f0f017a1ea322332203f853bc2ac2a0065481ec5f8dc9098b881994bd900dcb610535003f2d901508903f18ca0107c54fa41a41a804bd4b95210ed13e47b22a0ec32e0ad182846c86802ad0882ec2f02f82e4c420107f2272cc87b6a4c6410724f1013f889ca0aa0065324043194ca0107c1ad17b0073201043f6e5a013fb5c01c840415c1948420137b36b069db9e75b071b6a56810751fd00eb09f09c1500ba530043f6d4e011603f033e2b0513f470fdb638043f6d920163b872a047c4318c8201069c6da53a04ed55580db6e75b04f4b22273b3c4da63a04310c820101495285294b981843fb6d2010fedb58043fb6da010fedb9805a0be0b864cc8f9803b61cc10ae00fe87504da0d982b82bc039d4d411370ff43cda6e75b04a2681fe27e0074103053a8323f1fb476b4da63a045c828d29ce9800963208042d8c82011e1b6da53a0508bb69506411ed0ba54380533a0011d11c12e0c3b90750a233d0a40f54321e154c947bc28c4b4a9c0194c80106307a0ba532805616907653a841a07b694c6413fb0cb63280479802d90d01b6da54a047812a545614715565c9c00da9e73b04ac1284ca5c4281004b83b108c04c31791250fcb5380404e64664622a700a981304ea81cccb81d01d41932e75dac1426) (cond (Nat.blt j 7) 0x152163c3ae0665b5007510104cfc2594420112c2ac5f74e64e20dca948046a72a79d6c13b1dbfecaa06e7721a810fdb94804057b5fc4e42a20622a44f55be1e26343a640542226c193bc400dc86406eb721a81713a52b04d8b34c013e95e0a853c96ec3fb1d6013feb65c73b053a899c031d95411bc4ed27ca9dc75a040371d901badc76a043fb6a6014e14a4daec86a051d76ffb1a8112cec6531904254c420100e914a09d539802e9d9015ec4b427242a0095324054e95a0031d4d4143c3e24760fec76806ebfb1e810952108044e0eed29e52994a8100ca45207dd4d14b13890ac6b4dbd5d83f721a0116e0fdca980539928cef49b43e43b420ee23346f43713410eec0147d14a50a0c983f72e6014be1a936b16b4a126b0eb5f94372fd0fdc75807b71c424100c883f72da014a347326f1673671e55b95220b643280508800fedc48043fb71a010fedc98043f83f5594d903905901bce00db87004300edb7504ee805344f04ec4350f13a1538701c403b6e9413223300fe0ff1a81704ad23c3c4a89a81c5c0b03a6073114ac32f00b607e4f307f00d8745042dc2e0bc400b12b82ac2805304ec5f10ed0ad00754310401d0c5c1089851d47842e8aa4bac700b908f0fd029c3190c2012e9c6da54a041d81e0016d1a94a65a54ee1bd3f14710c64328048f0009a0c7cd4c90a41a4056307f2a6 0x56f474fc1f406fa9c874a04bd7b2a506413f05ef529741a04ca504281e87410904026854372d4a0152b971a04000edc9705b993c13b82c8ee9af54912b0dd8d916bc372d4e01076952a81b0418d2f07a0ea13c09908b098837254e015621a1dc9e87b04992db254a810fec628042d88420162c971a0402710cdccea44b45997d92cd6c859c9d45ecf9cfae552a06c136c5a5017a869c59dad09bc6b45a85a49ccbc45e56d94ccf94eed4a6106812fe5e116c6795a92c372a56011bd14ceffa1d06410b97438072e7a1ec100e8ffa104241cbe843a072dfa12c10dcb32804cc402b63e25b1132016f912714f51e75252f14f96262ef0a53e94e35f017b384ec190c4201316cc6804f7b214c6410dc854806eb721681b6dc85a044903d0e98494513c5b12eee854319054872a7a16c12be684d82fae7721681019955d437210e0117b21042413720052650793bd5e40dca9680559d3a06e9080bc12d93e0b913b17e51a0ce0bc8dbbb21d064156a5b812a0f526f490bd1dc4ad3b6dc83a042d83a82e4053007506b37362f62d57652c4f7475096432804ae931394684646453b82d6fee771da810e808da44dcadd8893c4d44e3c04b44b053b1bcdbfec8a052f404660dcb758051bc032e1c411ee1f02aa5210dcb948044d8372d52012302a41f40dca648044bc5e4d85284057f43a56b46a6244ec))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x41846c16c0a991f0be8be1646e46253c1f0107d47807e07858d430af00e8745050cc2c8067306d790e1f1ae6b63d03a034c996b91817b4df1aec1b8e2301f02a447a2f646c2f853a1ee086f86fcda1148fb1353e2c301ab87a8fe4fcc6cd8b19f02a006716ad2be1e93f462f22e1ee48f987c41847d060db9728042acf8d0be506a02c10ad53b941a076e7a12c1011ccd85fb97c81b04180d329810a0400b9710804b6c7a1d1bb01b998bc2ed4b807356a9060450ac372d920100ba64204dc4372d8e0100ba63205ccd4eceec0190c9815bb36a061345f0e5bf2f457c27252c00fec850519ffb2042413f453c2e4086f893661685a8060374637019e86d8f94efcec57e036e54e01401e1bacbf36fa1d2811b752356b0db4328041908420133742b971a04372d0a01019cd100fedc404fec0372d88117000cb965056c8b9d5bf6eba1ec12a026443a3282b84fe00a980304ffc6c19d56b0cec6c86c436d4ca0133832a5fd57a681a4d99bfec8419058a2e5f212c1db9e87b0504c36e50e010db932806e721d281b94c81b0506b8741a80b042e9d0e0101bd98ec3b8fb03901e8ce0ae99bd9b56f55b99c4372e5a015a03390dcb768041a16c4aa8ac8ac03fb25a011ec4196f5fdc8109053f8032e04c13a1006532604c1e41a11a02aa3281b05ed56a4ee4f23363b65f9000002f050ca602c1128 0x57e85bcfa8dc80250c9016ae0783eb0dba64804db18d76bb1da8100c76350459d7a14d0ab406a463c6ae242d02947d47d863bf36d63812f2ff00c7625045955a16e8031cc8415731fc0fed86807b70c8241262377019c431a776357c117f17b0fa0ae85ed6dadb61d281002799ed9e4d98cf17b97a96e0ae0b916d07b8cd00742b01f4643946f1f36bc115e59e99e19d0d94ced9a17b57a52f52e4adcb8fb61506411ec3320f94fe5663f0b6d853a047d400d1b15982a41e91d08a48e89ccf88ee97d9c957d17c0ed0d884a8ad07cd8b4be8be12e92d8b807a07aed3618e8113253b01ab49a980a7488b0584d4683024b42f43366272703b60170a607700edc830442bc5e633e237cb65319053b57fb6fb21a81019f878c7903cc33ad33b0b96328048cc4ad3a8067e5ed5bd3b92ab0ea16ced85319072150c641b6d854a0406a21c254c820143c23e135677301ec1b00190c8c156722369999980cccca7b721d241fec8749056e56d4abca8c6e4bfc39888c6853c41b050f07019f1ac88e470760673a35e55bb5b96fd3b12a13ad6746621f91fc3251ff4a74a363c00dc98504ab06d8bf2db7256811ffd87ec4b0654f106c1437fec410904007006143b6b9062486c533a340ca5af96c41c4a9d147d2fb099b87c0ead0cd6fc7d4df406756b85ef37e06f06043a4523a23cca1af41c102321f2) (cond (Nat.blt j 11) 0x458761d042417650018297760780653ed67336d6615d885c80f8dc5292b86294ef06098182b6332b24bd6f8942a81b050b12d802e90c010edb438051a1bb52d84dc4e0981980fa156bf3b036e3b23fe00fed8507fb6042410cb5438058c6d0b606c129f844b086da0cb95280432e50e010cb9328052c45a2e53606c12affed8419044d2e5f612c1125132004d859c8009741504fe12c9100eb9d874a06d761d2810ecb4280432e50a010edb528045844bc07606f83cedd8f4cdd8ad9ad0ddfd57f49f1ae928c3918b4ed43b6e5a01007432205be87a1ec10dd096db21d28166a0edb548043b72da014263a65ee0eca968052cc8377cbd874a04fa8de032d0ca010cb53280432e54e013e9629cb9d87b043b6d0a010bf0e00154fc5f63242f22a601462b5ff6e66be6740b05bd4233f70edb64804910cf920edcb98043b2992012674f85f23202ee2a3017eda81ead7e4c958d588cff7aff7228153f71c42410edc738043b71d6015fb5672e001a959bcb0a73fa6bd4ae16a29e997c11f91ebfb71c6412ebfedc10907fb70c2410eda64804eb0466317832a3c5d5df90b97d958bfb5c42412babaed76a050818a803efa6dc75a049c5680032b36f63e002f42002b41b510c03b721c10a24e85e25be36a6352fc347f4dd0c998fc06786623969cf5e90ba0ab66a779fec71090468862f06ef624 0x111eb8dac00c186d00721030400e96b473b115bbb6ff22c16e56ad43d42d7720dba548052e007e4060c5df018770e6061e5a84c802cd2e50edcf949c6a01a95a47e1a7300745018362429dd986a4ac487d0951c6a53606c17a177377906c7b10dccd4cb21d0424106052b43f0038c18332094621aa3dd07202c1edcf87b04371d0e01016ec182a775061c1ef42fc2b12c8187267a2f94347375201a134182f0a01a22aa009743005cf81895847c03729ce0137e6a272b426fedc80907fb721241fedc81905dd9da29c7202c1438a94c81b045fdf00a741505e8c369d0e01f87410907b6be1ec101ec42cd9f82810981cc73f04285d4d8794186666e2ed06d11db4bc13e10d1ccc5e2a761d2816770eda95804dc800b0101f509545331e26394a70b9432805ae91f0fe0fb83b6a520167336f01ead5f82b5cad107a4a0061819a0b9d089c953b85bdaa19e1080182457466e4f80a800eda850403b7214136a00dc8020403b71d410eda96805bd83fae5a0100c8101053cc1fbfb7102414ae332b9ed75a04472609cf91edabd1b47ccb9588404e862a723a9dc74a0406ff060c8ff1fc61d3706c1234097432804af058aa57712c126972c16501dec182e06a470060c18e0adcfc9bd52f84fd9e0dc99981f03b729a016c4fd89538499dc91bf0f9c50680613e5dca9419054c8581cddca402550441)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x5843513713800c8103056c06e187f301ef018a907613e39da4d84182a00954130418ad0a07bda94dc1b058d0bc018b018df9f992c5cddf915a44510c44cc4d16b61d3042c150ca5d02817ee0018321395f800ca81305e9928c1fc3f00062e818a27b506f1371dd89ecdf9418a72eb7e14ac07a7b700743120418e657f1a76f15ef0afda94219058b402550841539742a05fedd0a042c101ebc4c418a12e57bb4a6060edcb96d83c5cb0188c58db91b80361d0c111ab55e6e771d6811ffb5d06410a642301ced7f9eac4b4187d2e17b74a2060ddca96c83b5e21236a46a5f40a20a600975410418a74f572706280db80254c8817bf1425d04201dc87419042a8ff8480486a771ce8157901c7a51277bf061dcaedec51f018317245ac0e7600321d1412cd8d18d7b4fd4187a3651c28114e14f706c14f21fb52c1b9ec85a045a77214c64100c410304fe03e4055ee1ea91d5bec187433f3e35ad00fecb407f214c6411d79eebb2168132b32a0110fc4e57a647106099be56842f1bdc187033b00a954304a7b333cdb95419050ddf9978440743bd5a7feba54907f2104241325326003dee7b61681b95ed4b0614f506c1fed4109040283c94ec58cbd56adef81af6a550641003c084b977a46577843943b2225730b45af08cc4cb458400ef7f96ec5740af43642c0ecb968056d4ef4015eac8b80 0x1b6ea95a04ead1c83ad8ca01fd8410907721042414f9184fcfad0dc00ae7f71790b1063a4cb418ed0633bb317e81a418273b806494981f8c34f652400ed84504182c0a63ad5a30018390ac7f56681770639ccac18214ec7745fc7ff4ba0edb63805f806063a8180ee095f706606090ed4192223d33e062a4e8c18a01360639039886214375eb3a43be07f12c4f5b6c843a0432e5ca0126f5f7138cbda95a072e7612c113a1e70018bc7ef17166206384c9418e56cecc45f20610b47f1da9410904790383fb6a02410018b97ec0a663f16e79de418be3227f84e30b17ee7f6371060e92242f838d89d0bd8d568ff21d064126a7bb4b8084dc4c57c02d09fc2d8063d061a829018b76687ea16c062f0c81fd938418767695f112c00a7430042b9fadb00a954604db4183600a54130440b9feda41906e7690e816203a10bc7722c18bb44ea43e43e83ec7803d40062c5f901f8186416659dc4da418322818b62fa062e903a87f04bb061c1d8d7ac4982a5f99fb82898f898c93a01ded12c4512a09ec13bc4c03d03e46fc0062c01f5f8c59418b52f97ef4ba55dc0da01831242a1f9418783cdc865227b3103b7296010ea1297ec4af62bfd87419050c9080ed001625eb0a900dca90042a807be062ac1e0183e1600cde9076b363060b04062c028df8052f4062d0a3a27ea4b573b062ec18b9) (cond (Nat.blt j 15) 0x11660629ddd0b770061b45b1fa01865772061c5655da15b83f8036a55414290659dcfd1a478c6c1385bfdadf2175d2c15ec3f2b6ca53a06db214e8173ebaed85a043ccfc858b72950641ebfdcaa040781829743e4794e35d80035d9541761062b9c9c5e52cc0366100176c5ba3ff350c11a5fb96e003610d4100b8435056b9fa9c80036e1001063e1f94036a50815a653447e0ecb94804cb4f91ff8c803fae52014e83f8b9ed86a04193700dcb4205ca06cad3218e814af6b000fec7ec192d5a25b07e401aa513c3c100ed1b816d4a712d6373fd061c018720984328056b9f89680cb4fe0552c06385f81ec84c03a43a96b019322bd33f6e0fd8431904c951d46b44c12ac3876150c6416bc0b4b6c854a050c45e00306cca0e80e70eb2c3a4fe0186d5aa7be57c32963063216806194bd50858b80194c44157d6b5098420805fb418b6baed86a05abc7a5ed5e8e5298ca817e3463ebfd86a07f6108641002061e001438ceb8014182c0040639000c1925002064980060902ed9e06982f818f633a063e818303e54fb076062e418620095311041bcf9cec9862610d1460fe0c2cea4f506c15af060e0ee406751a3060842e01cc1831063cccdc18f73e2064bd626a060b53e018b606d3b053a741a04a00da87007fb69d2410f94fb66746f3313e2621006532205de81827063b53e13d803b71141 (cond (Nat.blt j 16) 0x16fc11be95c035a84a15fe738061beebb21a81008c4193b060b87c5ad800c22307214cc1653c42271a5211f969418391a962537f336739002066a801d1537160061a968d7e51f00348b5c16238a30640752212c00dc87305bddbcd3ec447a5a1064d8183513f6214a93323b41f0079b6ca54a041dc1904d90e06977294c6410650035f472c061941e800cb46900213c37d0025ef003060c000d7d40097e800c18bc004062e40104e01dd19400c4dd9f00084d99f4006185bb8a1fd30195de8dac57a643946a4a35f25ec5ea0609819350609018225e45726a2423060f43b6e52015233336e31714eb1f67dd9d49d0dc19771f34f10edcb48054d1b9ad3298e810617677c1ade060d954a900c0741f9201b8185dd818a3061f55b8036151410648818707f57f367d1b8095e44a50d419735350ea6bf1ef4e74448d3b44ad0885c9cadb8d1d535f95f737f48ffcf001b84bc7dc18a156c06485fd19f06ddfc818b177e061fc18bb061cc182263a5fa2685fc6b06240bf17072a7224ec1ef1ee872c10b045d50e5c8281061d4014182100d76450400c182000d75450400c1ac0361d0010019819dafc1944987b8c1a31634bd5d62818a8061e01876775771563061b818f87e916716d12108186a7f96315f123f5fd0b61e57214e300194191af81981a07b41886892f09061dd58818f7120162 0x400c25d33e1003069761004061b0015e27aff71a81005109cbb6ff1ac10070629001818a5006481a3f194c6410044019b7194c64100306438a8c00c1879006065ac01ca00ec8640401920eba638040101943298ca010056dd98014400a65310401117270040604ab00459cf4014713d0055af006583ae95201004060a800c18310020648c01c8d0d5ce2003fb7141)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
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
