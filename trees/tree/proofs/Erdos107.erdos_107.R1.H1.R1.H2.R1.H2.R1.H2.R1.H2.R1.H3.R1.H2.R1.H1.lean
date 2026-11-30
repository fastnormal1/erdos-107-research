import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,true)],[(3567,true)],[(1691,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4288032e588100280032e5801001f819402ea598100d00db8640402c036e188100900db8600401c032e190100500ba8630403c0366180100d07000b98600402c02a6180100500db760040240365d80100706800b97600401802a1d8010040fc0098764040000000f043e40261d88100600ba9560401002ea55010000001bc100ba952040440365d50100f00b97540403402a5d4010029803a1d481002900361d4810028802a1d4810028002a1d401001f83880261d501001f03800261d481002f80261d181002f00261d1010000002fc100b96420400a400c65440400a200b65440400a0009654004007e00765400400af00987340400ad00987320400780065436040076006543404007400654320400a900e87250400a700d87250400a500d87230400a300c87250400a100c872304007f00b872504007d00b872304007b00a872504007900a8723040077009872104030035d484100a00b752104020029d48c100600a752104010025d484100214006a000007f04021d49010019c021d484100194021d09810018c021d090100a0065424040200195088101d00873240406c021cc84100000017c1006541204058021c854101400872130404c01cc848101100732100403c014c848100d00432140402c010c84810090043210040000001f040261c1810040032102040000009f04000023c1 (cond (Nat.blt j 2) 0x4013e0ba64380401b90b9643804017409864380401ac09854380402380d654380402360c654380402340b654380401740ba95280401720ba9428040261098742804022c0c654280401a50fb96180401a30db961804016123909876180401660ba95180401f123509875180401620ba941804023109874180401770b9641804016c09854180401f80f654180401f60d654180401f40c654180401f20b65418040223098731804016009853180401ec065431804012c0ba92180401e806542180401fe0ba32180401fc0b932180401fa0a832180401f809832180401f60b732180401f40a732180401f209732180401f00b532180401ee09532180401ec06532180401ea0c432180401e80b432180401e609432180401e406432180401250fb96080401771bb09875080401b909874080400ff0b964080400f409854080401a00c6540804017e0b654080400ee098530804017a065430804017806542080401a9098710804017406541080401aa0c321080401a80b321080401a606321080401a405321080401a204321080403803fb710100c00fedb40402803fb690100290036ea50100288036ea40100280032ea5010000002bc100fed8404016c00e987004016a00d98700404c036e980101100cba640400ac00fb9640400aa00db9640400a800db9620400a600db9600400a400cb964040 0x43fb65a0100bb83fae5a0100bb03f6e5a0100ba83b6e5a0100ba03f2e5a0100b983b2e5a0100b90372e5a0100aa43eea5a0100a9c3aea5a0100a9436ea5a0100a8c32ea5a01008943fb61a01009a43fae1a010099c3f6e1a01009943b6e1a010098c3f2e1a0100984372e1a01007e43fb5da0100994372dda01009a83721da01009a032e1da01009982ea1da01009ac3eea5601009a43aea56010099c36ea56010099432ea56010079c3fb61601007943fb5d601009c43725d601009bc36e5d601009b432e5d601009ac8e42ea5d60100b903fa1d60100b883b21d60100b803721d60100af83ae1d60100af036e1d60100ae832e1d60100ae03aa1d60100ad836a1d60100ad032a1d60100ac82ea1d60100ac0bd03661d60100ab8bc83261d60100ab0bc02e61d60100aa8bb82a61d601005fc3fb71201005f43fb6d201005ec3fb59201008b83ee59201008b036e59201008a832e59201007bc2ea59201007b42ea5520100222c009dcaec261d520100a983f19520100a903ed9520100a8836d9520100a8032d95201009f85f02e995201009f07dc2e595201009e86c826195201009e06cc21d95201004f03fb70e01004e83fb6ce01004e03fb58e01007ac36e58e01007a432e58e01006b82ea58e01006949f4261d8e01006a82ea54e01008d49e4261d4e01006982ea50e01009d4261d0e01)) (cond (Nat.blt j 4) 0x401eded984290401edec984290401edcb98429040220ea754290401feba754290401e3ed983290401e5cb983290401a9ea973290401a7ca97329040236fe75329040234ed75329040232ec75329040230ea7532904022eda7532904022cca7532904022aba75329040177a9743290401e4e7543290401e2d7543290401e0c7543290401bea7543290401bca7543190401a1ed982190401a3db98219040167ea97219040165ca97219040470fe8721904046eed8721904046cec8721904046aeb87219040468db87219040466cb87219040464fa87219040462ea87219040460da8721904043eca8721904043cba87219040167edb9809040165db98409040178fe75409040161cb98209040125ca97209040430fe8720904042eed8720904042cec8720904042aeb87209040428db87209040426cb87209040424ea87209040422da87209040420ca872090403feba872090401a0a75320904013cc75410904013aa754109040125a9821090400e7a9721090403f2f8721090403f0e8721090403eed8721090403ecc8721090403eaa87210904012a75421090402750fedcb80402730fedca80402710fedc9804026f0feda9804026d0fedc8804026b0feda880402690feda780402670fedc680402650fedb680402630feda680402790feba680402770fcba680402750dcba6804023b (cond (Nat.blt j 5) 0x100cf9d52886c100df9d4e886c1017e21ca886c1017de1a8c8681017d4ef1d68c8681017b94e61c681017c5924c8681017bd524c868100cb590dc86c100cb150dc86c100ca9509c86c100da94dd0868101794c9591cc86810178cc9151cc8681017850d4c8681016fa1cae82c100abe5d2a02c100ab65caa02c1016e21ca902c1016da1ca8c2c1016d21ca842c1016c9c86102c10159d485d02c100bc150dc82c100bb9509c82c100cb94c9c82c100ba9505c82c100ca94c5c82c100b9950dc42c100b9151cc428100b8591c8428100b8151c8428100c814dc8428100a9fb72e6241009afb72a5e4100b9372a5964100a87b6e61241009ffb2e61241009f772e61241009e7b7260e41009e7b6e60e41009df72e60e41008efb6a5ce41008e772a5ce4100ac372994e4100ac36a594e4100ac3aa194e4100abb2a194e41009fbb5d50e41009f3a9d50e41009eb69d50e41009e329d50e41008ffb7260a41008ffb6e60a41008f7b2e60a41008ef72e60a41008efb2a60a41007f7b6a5ca41007efb2a5ca41007e772a5ca4101493fb21ca410148bb721ca4101483fae1ca41013fbb6e1ca41013f3faa1ca41013ebb6a1ca41013e3b2a1ca41013db72a1ca41013d3aea1ca41013cb6ea1ca41013c32ea1ca4101293b6e14a410128b2ea14a41008e3aa594a41008db6a594a41008db2a194a41 0x6e63292c10109ea5f212c1010f6632e9281010e7663b0ec101086a5fb0ec1010d7663acec1010cf663a8ec1010d6e6370ec100fe6a5f20ec1012a1d7290e81018b596ea4e81018ad92ea4e81011b2596a0ec100fbe5d2a0ec101bd91a19661ce8101bd19261ce8101bc95261ce8100ff7663b0ac101bcb61fb0ac101bc2a1fb0ac100fdf663acac101bb361facac101baaa1facac100fc7663a8ac101b9b61fa8ac101b9321fa8ac101b8ae1fa8ac101b8361f90ac101afb21f90ac101af2e1f90ac101aeaa1f90ac1010f1d4f90ac101ada1fb10a8101ad21f9d0a8100efee6370ac100e8ea5f70ac101abaa1f70ac100fea59770ac101aaae1f68ac101aa2e1f50ac101a9aa1f50ac1018eae1750ac100ebee6328ac101a82e1f28ac1019faa1f28ac101081d4f28ac100db6a5f20ac1019e2a1f1cac1019dae1f10ac1019d2a1f10ac100fd9d4f10ac1019c2a1f0cac1019ba1f2e8a81019b21f2d0a81019aa1f1d0a8100dd6612e8ac100fa9d4ee8ac101992a1edcac10198aa1ed0ac101982a1eccac1015a58eea4a81018f21ee90a81017c216e90a81018e21edd0a8100ca65d2a0ac100c9e5cea0ac100ed9d4e90ac1018c21e9d0a8101792169d0a8100de994e60ac100db150dccac1018a21cb286c10189e5b0c868101896570c86810188a1cae86c100bce5caa06c1017fa1ca906c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x40577dc9fe8b040577db9fe8b040575cb9fe8b040573cb9fd8b04056fec9fa8b0406f1cbfed8a0406efbafed8a0406ed56bb9fed8a040569b9fec8a040567b9fdc8a040563c9fea8a040563b9fea8a040561b9fda8a04053fb9fca8a04053dcb9ed8b04053dca9ed8b040539db9ec8b040535dc9eb8b040533dc9ea8b040533db9ea8b040531cb9ea8b04052bd9eca8a040529d9eba8a040529c9eba8a040529cb9db8b040527cb9da8b040525b9dca8a040521c9dba8a0406a3cafed7a0404e5ca9ed7b0404e3da9e87b0406f2dce876a0406f0dbe876a04072ecbdb96a0406bdcbdb86a0406eacbd876a04077ceaf875a04077ab6f875a04052ea96e85b04052ca96e75b04052ca86e75b040772dbe875a040770d9e875a04076ea9e875a04076ca8e875a04076ad6e875a040520a86dc5b0404fca96d85b0404f8ca6d75b0404f8a96d75b0404f696dc85a0404f496da85a0404f296dc75a0404f096da75a0404f086da75a040736c9d875a040734b9d875a040732c6d875a040730b6d875a04072e4e2a6d875a04072c4e296d875a0404e0a96c75b0404be96ca85a0404bc96ca75a040724b9c875a040722a9c875a040720b6c875a0406fe4b2a6c875a0406fc4b296c875a0406fa4b096a875a0405efbafed4a040467d98ec4b040465d98eb4b040467b98dc4b04047976dc74a040463 (cond (Nat.blt j 8) 0x1dcba8290772ea124141dc1bf82e950e0135a854e610a8114194c4201539821a04607c437210a0418bb6a32070018b14ed061d000c84001431720b07b608424167f008421307b61d0a416f7007542104000a954705000ca07f0190c420162f36b95a873a042e54c601019c45d818611f4b65d83b0401d50c41075ed8320907b61d0e413286b573f417320a0404383ac6fd060ec0dcb9539072e75d6c16f843501c952d801d480410b952080656a10a811c2e550e0195a874a06552a0ac100d874505cbbb6108241012b4cb6552a0ec100b9544042e5506010b9430804bd652a1ce817c04ef4f10ef0620d3d4eec5cf2f6a5a8101b4ed0ed00da8770480dc1287f96a96675f75ee2f076a0744a46cc906e82d90c201003a830608f72d94e413735f406076707101b8d090ff9f0ba070b6ca75a05d943ed94e010018616727ab4e74ed0fca96804f88da05a0481afc8912a11a8ed001d4c8413ff0075211043f2a16010fca868041d003f2a101da87329043f29d6010652108076a14ca416e05b71a90fc853804026180816bc3ff62edc8542905bbd9fc01d08041ed42109061a9d0281ca7ed4b0404b30b34b53733330a706b6a846bed87329045f9ab4fa32db5d6c1ca9d75b05b856d1525c8281003fb29a010feca88043fb2a60132d0e537b2fb6a63e15774f300ed87505001bf72ffb6a81 0x1d87ea4b0407be3b7a854329042c2db6152813f9ed8532905de407be6ab064cdfb01e1cb1de8183d6e600da98506db6a5681b6da85a055b02e1ebc1ddbd4ad04addec18429bb6150a41ea85429041f828c3faa1a0107a6fefea21090654e886c1ed743090614e886c1854a21b0432e54e01b95d74b06db614e81639541a04f019ec19236b667322b5f506ddcba8390402a610c177207e7a01038c9cc3d004784700cba868043ec0063f99d832d90e0177c0bf0f00f80a000ed87304a993e14e018bf66c2245ee0f8cbad75b072ebfa2c106300fe8750402a608c135ec5cfc18dd06b639821a0432d8c60119085c82c1fe4210904039d088100fe74504077c52d07977061cf026108601eda542905fb6da53a05b53a821a04036c54a873a04196db6952813aeeda5329042e94c6010018e70e2095adef108cf9cf844dc1ac38dce81f50dd9e87bc1919b5d98d0a92390ba0018e656a5ac5a04223e63e013673907c6790fecb68043f2d92011b612a0fe061c14802fd3801a0185d8c2982dc8d8a4342a856e0cd908e1e66c3a8da9532905f01db53f81a9d8490bd06295dedca41b4755526086817a01018e66f647b5d0424136a575d2c135aa80062f93a87ed4b0530ac72801bb418bc4b807f0a52c18e56ad49101bb1d9818bb73a07d0ae4f706300532030418294b607d061f58abaea0ca41)) (cond (Nat.blt j 10) 0x56e9e84c63db92a05c87b7208641153b92ca1b0402548441439210a04691406790518073c00a964504b851bd00074203051061cee5320ac1009542304063967f20fdf67a1d281258f650a812ae5328ac12c06af5b56f563500feb850403fb214166f6ef065e21d328ac13f0fec721905dfbb7284241743ca2b0650e842c1b9ec74a0436e50e0101bf5bcd8ec19e91212dfc8186642f10a2191eb6036a152014f2648c3fa150a4164695b0080618d0b03f98a19b818e472a2f65cc1e80dca86805aec930eedca21904da8f4190e60ac127f061a916214006f610183f4280fa7e76340d21e4453b3aa150e41235488ad3060c16cd50a717f00010c4081060f10943dd99d9edbfdad4bbea590ca41cb97329072e1cca41ca87329041862097310805afb6fb2a2815f7873a21b07b2884241873ca2b06e5f28ac1271549721a0436e5520101b99890036e61411b34bb4bdea873290592e1ce81dbfea9a043f6d9201017b86b3b7254a414b7b4c953a0773faa6810fdcb480400659418af061dc03b6e041061a1ea4fa02e418ee7af5607fb4321261372b42e85a0061b9ca5ba18a802618c812b506735cf1157ae150a4155e0cb8538041b07863a21b05501fa95ec39c18fc7be0a67f80a47a62e3ea853290614e90ac1101b82b42a95eda21090512fccbfea8a059840576066ea42109041960 (cond (Nat.blt j 11) 0x41a6c6287b87a012a0689dadbfa9c8641063f818f60b56237c52439472cc00193a6f2069a989819707286300649daf9be1ed9fdccf01a255a46b466263c069ec18fd063ec18f527e0b44721ae4ca90196030037259013232752a70678818300fc653805fbc3190c2016216c03f259014ec435210a042fc987fa9c82414e4d9ea75a07b6e84241c3d952a0654ae86c100cc5aa418ee47b6316bbdcbea8b05dc11c18a3b72e86416fdfeba10907fae886412d8f2e8a810dc630804032a6a2069a419286e0068e17d1e9018eb0a217c067cd8b89abb29c86410639818e8473063d1aad5c5b8df91bfdbad895d9ca7fc4cd00dca8605d8819e95fedbfec8a07fb288641feca109041c4fad8f728a81963a10b075bb1d6810ed63080405e8543982b06e729d6810a601ee0bf59d418ba6bf2d9e50329639842a051981cc97767018ad7ed00a854504506806a842a10b041ac18ad061a854219042508420101fa818a85f76b923567366f062d018b65f50689418f37a04317312f12ed484ac1fcb3254f20ac11f4d6ec95a05eb8f4524c6d819819f65d801e8cbd17d1ad88c99c1ebd9b018b1963a42b0418b2062d10f57dddb5300a9655041a20063b9dec18f06a87220dca85806db2a1681b9ca85a07b7290a410651220760db95380436e54601b97ca4b06a550ca41539742a04187a7bc475baa1681 0x1062ac8060801aa16bc4fc5662f812e439720a042bff7290641fdca219044983ac3f13639742a042f5d0e842c1a87421904187b001821065b8197076b7803f72d0172c77207577877a066b0183976c7e0061ad899c066068edba849041a296a56a100a981304699fa0ea0e932e7a1ec133d0b2fdc842904780372d8e011330bf06192e5f212c163ba72a043854e5d06810e2007410304193e203b29d6010a10c3dc390db92c81b04b003aee729d281549421a05d0aa06c100196b722eda7219041aad31bedee42e9d869d320ac1a72c81b04369d0e01edc8109050e604281743810b043aae721d2810046f373971cfc19af065d5cb41aa5661733078079edca719043f83b0db19e99b1efb6ebb22c101973c73e065c9ca81aa263e066a1d819a1cc1fb871802e9c50106506000a721105bf0028840c100a710304ce01931067dc18650e852e600065b419a373b66351ce72eb61ec14ae7ae0dfedcba89059b5db4045cd0196a06681ce198019687f57227267287e606085ef9bd8cd019f3061ac18613d9b1ed36ebfa2c1edba80907b6ea064163b2f3141aa1064a818e225ae47c4db93a04ba0793ba72a043ed906014b80019636fb069cd8bdefc19610bd0670db643804c7e415c86a02c16bd64ba72a04319086010018f928e952a81b040064f0197272a6326e8326060cc19e57f30c19766f4)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4187c7e47b677e67406199089fa8036ea1410ad0b7edba72907b6e9ce41edba749050dbafe7b0598402a5c8c1065ac02a5d0c172dfe873290518919019716aa154e5c868195b873a044c08f7fa1d0a41063809a0984193601ef9ec018b912a3ec63663400dca87076ffb2a810dca968072a79d6c101eadeb42d9ee41f9f9dbb4400ba876076eba1ec10a56e1001edda82cc1a267aa1940818367666f206cb419af16416313b0780f800315307c7fd07a7af51da42c9ed5edc19e9061d9e9dea598c1e428c2901a676e36bf00a8100042a818263e63e2060066b419a9072220174121341c0197d062fc19cdf039c18a512606812912a2ad13d06bb44cc4bc0060edfec1e1eb527a5702c1ecc1afb0679c18747a700a7325041ab3181832065841d8281c1db81af0788806090f90f80dc818091720fe062288b819a7065a5f2c184c12234e064b4f0018397f90767ab41e8da0ae7b106bd41afb0679418727a500a721504029cc54100a87130596e9ce81060b4193c07107b5d4ee9ca816ba6b61bc0dcb53805ff4ef4ee4dad90dcb648045a83d9a64ba73a04894197e065816543972b0570db5438043dd52e9ca81b5c874a04192087421090407eb06877dcb9721905dd0b07f067c819b877006ba1a901aec060d0187500a7311041a01a8028c40c1068065e41977065d44c13b88a87f41881969 (cond (Nat.blt j 14) 0x1060e0193d06e84196b007421304bacba019e42e606b96a853a04b0dc9538045dcb2109041a65532cac14f51f67aa16810019ba743b21b0614ec86c195cb74a04d0d9543804006cf6ea0842416e306095794aeea1ec86c14e87c006488193806047357107249ff7b72dca4100ba87305afc18216b33a97b51a00a1069bc1827063acba17a51065f8c06c9019f02e3067a16a46a18b530dc95480419ad066aeea14ca4196a854a06e150ca41d9eb85a043654c60195cb73a0654f2cac1731b20b07b72c824101199ad1fd95a01a647fc063812c2592a0ec11d79419fc2bfba8320907facc8241066b91e400649dac1fc95881a2d7e46aa072069801a76060b818bc28ae56eaea1d0e4106b8c2610c601197803ba87329052a40066f5aba84329071b6a1281001972065b04ba85439040067a8192e064a90871b6a16814ae275ba8542907fac84241065e402d084c10018687ee4c03f72c417ef00edcb1041881a30069b8182a2ad06999ff819fd7b4062b018ed7fc0fda968049c89cf72e9ca410e322e0e4dcba739072eba1ec122d4c29c8420106ba1d852bdedc197c639721a049dc01cc80c1491cd1d452375e727d0c631080568b1b694e8126c233da5fe4b04196b22d0019a6065f81a25068edfcc19f27a926c23853a842a048d89b819650c643180550ea0ac1c6da54a040060d927bc7be 0x46941aed062941a7a0689819e40dc653805ac8c989d47c118900699c1960d97e82b071365ce810018ff062941afd06cada506841a625c18a71c3ec824a06ba41b270638c18a1065953064f418751003b61c414744b2c4d953a041b70066f81a626612610e5001be0068fce8818a206be81b285d117e0f806b981afc062d019620ef5320c1c276ae33a0c65308058fd2bc1a783240018fa06ef81960068f4e8018a006be01b2654f17c0ed530066c41a657f867e06dfc18a2edba829043d42e9c860100a97270402a6084106ed7b6e94a41133dbafd8b041abe06bd018ac06aac1862065effa08424164a821a04b80406ef5e0688424a60b867a2ea3300b56360b63212e8001b64067d0319042016760019a023a1d0ca414a2331066bc0061d41aeb06be480dba7680459002ea1d414b7063ec32e9da0116a0e1061e0006ca5d94ad4006eb14d8c8761ff92c13212b8067d80066ec1a3506ea81ae40e236d06ac018680b107f4b27200627f65b206188cc9bd01c4183c3eaedcb42905f06d981a2876d42a1ee92c100a87430402a1d141a87cb4b06ea1d0a412222fa06eb41a3f067bcdb7fad08241ba8420906e9084241fb4210906a1fad2c14addcaeb4b04ba89c88ea7fb4b0657290a811700d95208040401973067841a3306cdc1bd289680284184182c4526f0060c9b90ee9f982c81aa0)) (cond (Nat.blt j 16) 0x106ddc29828078c18f11ed6c1aa02d5fc1bec3ae1d9065c41b3506dcc192f06e009653305c0721660730740750a106bb41a6d4fe063807a9b063e1d79064c82817c18de001aa56b406bac1a6b3ae4fcec832090418bdb97c83b0479818f4004e003a1cd41fe8743905abffa0c8241068ec1ae53a8001961065f41c25063a41b3f06db41f01d85fcc941a44f41a81ac1b018e71e306a90f9c18cdc5f066b4306f98183f13457906af81a6c081bcdccde4dc81a7037737b067d84dc0068d41c243e73ed373070b419f537a13600193f065ec1aa20639c1b3d06dac1e81d019c185d185f4c8cdbc4ec1a01a41a86dc1d81b27066d0193b06bd8d06595495c3818b51bfedc84290418ec17e1a133e2620aa069b462c1a6913fb208641589ad0e5c8681279001a7e0095325044d8193617d23e0a6069a40255084136b439821a04da49d4998d431820b04c6608281b9c843a05000193406bf019a9062f01b3206d801bc1a46b003b21cc14f906a06ba81a766d5450c6da95a0418a81b213d06383b6ea0e41069981937edc832904197c12c65a6c6cc7f802550c41069eae5320ec153c0db9418044234edc820904cc10660828106ab80069b40254c8c112506496e5f20ac1b93c82b043ec36e4c601337931a80b040064901be80699c18ac06c881b307d9306953a82b04196f3a95fd0ff30d3818a9 (cond (Nat.blt j 17) 0x119ef018b4dcbfeab05cc43f725a010c95318077279d6c1001b6f0649c192d262066c5ed5bd5cb41aae127853ba2b043d436e15201332021cee8ac12f8066b48f80066801a3117c06da019f506da81922064981928067981b7e06eb02ec2a42dc2d42a87e08881c088c2a02ac1ab5060070856d1a886a0f8dc4f606e21119311925c86812f20b02f3c6d954a0558018f4064b07f80065f4192506dec1ba90b80b20a5159dc5e429829c2a1d67f06ca07d47ec821090419221fe0aa067881bfb2e006b842cc1b66063f8197807507c064a81f47f019ba00192306de41ba70b60b01fe06d8c19f06c68c3301a7c45976e4e81001a2a065e4192106ddc1ba50b40ae06906ab82845d428828c291967b06c9018ff1fb0c29c03a0c94106d881ba0064f16b01bf93bb501ed6a87c02bc18fa065d01ab54440c0068a01b6106dfc193b063f41b7506e8c2c82b07e418ff06706ab175ab06fe0ee9307a5a906cfc19ec5a307f1ef0ae063e41973141c8406ad1b8d034365d06015765fa0ec1001a25065d01a6906cf019e95168018fc06dc81ba00af0a907c93a821a041b85bc1f01f41f819b9649821a047a818f81f406206a9d6981bf33b5381805e99d07d42a41b2906383b69cca41732a80b046007541105054c828137274a821a041f8b871b69d28152e0638818fa1ec00196b0679819fc063cc1b69 0x106cb4d32220582a1fa92c13425d086013ac3f195ba42a0769ff92c10c95208072769d681001f01a2f06495e841af800ea875041caf066a06dc7d81ce506bcc59ba9d0424106ca256e9d28106b0c9541804006ce41dc1a2a064807c87a8be909faa1d0a4142b06aa800690e6001aa406006687b72e8e4106c8fb72e924106706806f847b4906eec1973068dcab93dc19fd06a07289d85b8c1a41cac777201aee0cb5418046433543ba2b061d2e8ec106ce41ae762406e06cad0d365fa8ec1fea320904006b801caf2a8067dc1c7c0729bb72d4a4116573a4f01e660365c860106a067f51c01bb3065ac1c6a06bd01b2c46f06806bc06104dc6f4fe8ffc1a7e54bb4c5d08281d97ea4b04d00032e54010c01352000d95218044e2552e8ac106d801af01d086e82c1dcbea4b06572d0a81001c3e06c81a9419e9d9eb75a04706cec1aeb46efea420907e908424106cac32dd0201b87ea4b07adfe92c1065c40071e81ae1070dc19e23f0221d2e8ac1136339069a9884facdb8f98dc4006588a06e906c025c842015019e706df41935067e40108404106cd41b316fe325326457997a01af5953ba2b046069b849c32550e01854ba2b044c0226c4b5120066ec836c5fb1cda00064f01b7e06d9418fc3c19e27e27e03651b276a168118006bdc193aedcba2907b72e824106de8b066f8699bb8fa01836))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10ff001d2e26723f0b9070d41c6b0688d7fc196b0097204041d720c1ceb06dd41bad47b794ca602c106de11f4d001af95fc06ffc19b60e9069f0187c1fd264063073fc1c32071a01a20067a81aae4ab7ac4ad075b81b6106ddc567e4ff06e95ed325f68ec106fa81b644ad854a32b07b68c8241001ce306ebc8b01ba73320e7ed9532904006bcc1d260749419e8701ae923e2230b006fe419b00e3069d81876070b01c62067e81aa8009653104025d4c4106e84d801b7d501b6f47a10f1f55f4065813dd9d81bab21f901a437a43ef22847ec6d854a05f9cfc01b68001d21070a019e000854210418a7070f419f506fd019ab06da01afa0ae4713f385ba74a07276e16811fe3e1c6d853a04006e901c23070e419f15ed47206bb9a841ae02351fa0a706fc019a7066fc19e1eda742904f062e8196a063a81bb506d8c9c91b1d0e886c12f01fa3f0743ba1b0403190d01dbfea7a071b6dd281001b270b3069988b81a78072941af300c6534043194c6017741f30075311047dea1cc4241664008a41bf7070b419e5065cc01d0844106bdc2e9d06015bf6793b63fc7273b1b69d681001b78066bc19b700dcba30403f6e94106fdc88c1d4325c86010a7068e81a6c07c581cd4060e0d064c19e81f91c9065c828107e0f9edc973907b725d24106d802898dd8e41b6606db818a5943ba2b04f (cond (Nat.blt j 20) 0x50b9d028106fb803b1d1c1ec4210904006c89bc81c2706f8cef01bfd13d06bc01d71075ec1a641e8281ca6068f81a62776063c819ea2b53f2741be706de53ad0374d9eca5a04e00ca54505c281c3906fa4f9da2d17baa85ec4b051ea7fc4b05eb36ffaa2810db853804013606ba41d6a00ca725041afa6ea06ffc1bbb3b467600dcb9304abc4841c7d068d59062f7fb29ca415be76c06781306ef41b6f198a05ca85429041c3006f80efbf1084241075efa1ff12c100b1c006e88aa54d01a350ec223b95ca4b072e550a41070a81bba2f29084241dbaec4b042ac01290ba8538041abb071c41a29287e214f086c16e4fec210904012506ae019b273e071b81a265c8992e87d41b39ca8742906a1fb12c10bbfec420904012106ad019ae06f841c37067b818b427c071a81a22071a1f90ef8182806ea488b2a14ca41d9ec85a042ea15201c8543290400678c18a706ef01c6306c889dc8f036d8c6010e8070c419e80fb06ab818ae06bbc1a2000fec84049c91e5ba459c197b062bcfa4ddadb2a128111ef109cedadb2152817ffec85329041b7f001d3906e801b32843a21b0437210e0100ec8430403fa114146206e812afb2150a41266b6c853a041b2442b4a50953108040074903b81aa1074889a419f3067ec19f722a0660670650678c19b9309843073801b70785f9ee5a85dbea1cc8241 0x1feca329041deb00a542107fb290a4100feca5041d6f065ec4c8197d26156538183d078801cae070c01c2e070a01c26355b819bd854ca3b061d328ec1071d2db7216816ae07085cf81aa006aa9d06882c100c8735058b98d0b06c891dd6b01c6356c071a6e5f28ec113aeba3209041ab2728dcbea3b05972e8e81179070e4032e0c01832ba0b04006ec01b6e060cc029d514100a7535041d7e070a14b839c1bb2434feca209050c6882c1731a20b061f290e8107080006cf9cb81c633f8070e4bd05985e41b2c076b41ce2069e81a7e3e71403a9d481065cc19a376d22f201bb47188cfd4e3c1876ff2a2814ad071d41c254234e77f6ca7fe4b04017506ca01da93f43e3061062068f3b729ca4106ce5ca41c3e06fe9ad41c34072ec1b7a2ef2b407a161072f41a75069e72e79d6c17975fe3f04340613003b29cc12894616634f121b3b700fea7504606fec1bad102891e12b0032908410a2414944a01ba4ec87429040c85e74b041f52fc1bfb4bd001ca2068e45b01aff063fcb9c1cb3060bd1e90a41d4187307606fd0006c901dae16b06bf81d7f5c1cb4069b17d90ebb29c824100eca750729f90ac13e73e5070a0032e6141501c7d068d018fa2e2072b81af077e1c1c65520eca7429043060a51d108c58c186dcb85329041bed001bee06e832e150a4136169d0e8147d4f7074001862572)) (cond (Nat.blt j 22) 0x44068e41a37074073b9d6d6949e48f6506882c1b93ca2b042a0037e06df81c2962d07295607494d072b4800a421707b29042414a2113c01d29007210404010840013b74ab001dfe073801ca837906de53bd3b8989cfd2e97b11f52c0fc92852b2a1d08241073ec0078f81b774e506c84600a4213053a449c1ca906a13e27526623d06e81546006b001ba700a873307ae9cca416222e1ce90ac1078ac029cc8414321f406e847afae1cca410cba758041b2dfeba32907fae90a41feba209050c01bd932e8e810cba4380418a257f072e41d01a20071e4006b8c1ab57216a162406bdc1b25639075941b79db87329040675b94ca3b055a9d001cb406ddc3f8150c82014b4062881d64edcb64904872d4b20fb21cca4106dc01aee06bb10b12d19001bb406fd81b73064f4032a1d41064e81ab8067d81caf073c569c187e06766a66c67a06e901abc00edca107b728ca4100dcb6206d9328ec11431d2c3b7288241061c41ce2071919725070e17001ca5072a41ceb774b4d873a041c3806e841e3262d635061bde953d800788178818a8071fc1c61b65ca3b04006da01ce7069f81ca106cd12ae5cf28ac106cfdc8dbfed365ce811b100dc9620437259201070ef73faa28106adc1a6b0619c2d9042014ed1b6d97ea2b040073e88b51c0025cc481124001b7f06f841df406cd01cbf00edc83041869 (cond (Nat.blt j 23) 0x16a2062063f54b94f14f5eb54f94fc006cc81b7806fe01cd9d41b3c27a53607577606db1bd9c353a43073d41cad381b626f206f994d13b01b94b42b14e42e94dcb943c2e7290e81001c79074dc1b306ee06fd81c54d19cc1b3a27877406da9bd1a7a80b32c1b764b777606e819fd8aca07ba81936064b2a1d0c64107b84f8c1b2b069f5bbc1d6e52b4b5063a41c6a06cfc3ee552013632adb61d2816bd0b6530805988a0075301051e51ee1ce842c1b3d952a053ea54b286c1001b276e506fb41a14ad9a81b3126f76b06d85bad177f0aa0dca758041bb807ac41b6c068d05cc1e713db981bfe06cdadb69d681078c81ce2070c02d90c60107689ad3fa9cca414731c18670a34ff075a01d2206bfed3654e810a31029c196026ded972090418bb3ad0b653180402392660a500a8213055bc0072e81d2e078a802a1cd41079a53dc1d948c029c80c1064fc1939831a20b041fd9260c681001b3e06ef994fc63b06c88981cf01b326bceca7329051f9ae45901e646c1d7706ead48c1c244ed4f90095433058c06841f41916b9525cc6812a1074c0995065cc2812a1ce882c10b0001cad079fdcf83719060106edccddd8c1b2b6b7441b6b4f406ecc1cae73f06c85ac41ba506cdd3cdacd3d5ad5263406bec8e41deb00da75604369506010db641805a074a44ec1e3b481dec0779002a151c15e1 0x173d42b6b5075b0197b075c81db207ac0197307cd41d3e669142f65f2e8e81eba7429044a8329d0601672001eef072f1ac41d6e07ab19b81977076b8a8c8e8a888f81d2467112c26007588182f001e38073e452ab074ec19622395f0001b01ec0329cd411c00718c1eeb078d41c350744d4541bb506e9c1b6f069951781f236ad075901973075a81daa074b01d2407aa0196b07cb41d36661401cf60708c1bad00986120448880691418e4067d81a3c1a40dba86804ff81cfe66bca8320907fb0c8241074e81821001cb307b981efe6a8075941ea3065981f28074c5994196e073fc1da572e4fe564eca7439046f21a9d068141998007b8c1d3c06fec3ec1efb6a5075881ea00658c1f25074b98e4196b076881eb412d0beedca3090403728d41874a32b041974073d5d068c2c1661465edc320904bbae5f0cac11f5001b60070981ead72006dc16b42e0767a72e126001c2d07aec1b3f3026ff0b306dbc1e78074e99f41cba7ad6ae001c2c070c81eba0729c1930078f01ba472006ee003aa614100eda960403b6a0c1201bef06de494b806fe47679074c0193f074d83bc1d76073c01e74ca85439058d5bfbb28c82410e463700fecb4041ce906eabae1d0e41ec87439041bf84b4001c2300ed985041bfa5386a35370a753d6f806306fd92c92cc18fe00f9c1be7064941b3306de42a839c1d28))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1073b0777d078fc1e7506fdc1c2d7a372c0ec0669c2071fc488bd41c2f53500707289bfdea01bfe079881ceb19df01e3e079d01c2c72b0eb06699781088036ea101edb873907b6e88641071f4bc0032ea181500070b41be7124060941c7b72673b001c7c0f72ddd81dff06f9803b72d4106fa41dfc66c00fecb205dd81e3a0738c2c00369cd4109bd8bec1bbd001f2e07385bc019b6066d01dad0759c32d9060107ba36d90c64107db81d77101dfb06ee83faa1601da8542904007ca41cf66eb076a01ee66a8066c41d62077a01c73073197e8e8c8801d3e2216ab001f28073d41c7207be41dfb06fb01bea2e51b206ec81c9206ee81bb077c4310f221ba819b0066b81da70779c1d67075847e01ee5c65da3b048e8fe31b6e568107c8da9403b68cc1eda7439049a48948d802550901c6db85a05a907e46a09cc0071ec1df406eac1ade841e2f078941cb20789c1bbf439070e41ca3071ac1f301f20f106ac41eb0076d01d60073f81cae067b419a14f2733225cee8ac1100190c40136c22a2ee653ba2b0402bb649731a048ad69c310c42015f0338125001dad0a307baf2e884241dcba2090568c28819e03640a30a4001e61071842f01dfd06ed41d22381bbb3ee2b476100ecba70403b2a0c125dd41e2307b99cdd3b81c2b2aa070f402e1cd4113e082e8abc2f8a98007bcc6077e41bb12b0 (cond (Nat.blt j 26) 0x101edcd072fc1f661bf061c5ccc5f05ec1f26075d01d240639c1c3372f063a41e770f6068c50b9ea419f5068ad5a01bf55ea569078e159c3c83c4007585ee01c2817006fe0c063901df3072f86d05b01b36066b01d73075b45b418767e607cf41abc1a92819e45f3854ca2b041961281e2e076fadb71d681078a403b71cc1dc7e42b07b71c8241edc7219041a3c1eb63600c74260771fa92c10018bb077a81dae076c1ae214f28ac11ad168001cb31c1bed07f7ab0709c1e6f16f061bc0321ccc10c4bd7c02ed7d7b71cca417b913f5e6165060b56881f24076b819b7062b5ad06a4007d98407c070901bea7a816c061b01aae060a01e6c072c1ca019ee077941da7075fc1f2300c8543044f7b7150e410a97fe06ad18e01e33001d3007d8d207b9419b92dc941dbc067ac1de2078881da4075f01f2011b881bf17b3071f41c290c1e300709c1bf7070e6e5f68ec1060d08e9b901d770b06e3072a9da8007d85025c8c1de007bf81b3107e8c1dac6b707b8c19e9075eb6a150e4106fb90bc1d7f076841dff066d9e93b6d94e41079941e7506ff41c337a908a0729d4e01bf1060bd96b4237075d1b84007cf819e6075fdc801dbd6fa079b01efb075dc1d7b075f41ca465db83a043854ba3b045ddb06fb9df81b8bc400678c1dfa126174070c5af7ae1d0a41075bc0201ca37204237a90798c1bff 0x1064ac1e3a07ea81889cc03b10941064c018e672872672772e72c078941dab730274001f2307ee41c47305076c81e200748c1c2306cac19af077903c01c7b071d41b330728c192956a1f086c1a86c21b041e22079d03bdcb401c840014eb2700769dca0989c8c9ac1a2e2665f2001d370649c1e3c071fc1925078d01929272665cb95329040074ac1c377f5073f43edfdc1d720719c6bc181f06095348407a881c61070f5f9cb065bc0372a401076edaa96c21b0407f40719103c1cfa06fe81bbc074b01a0192007d9c3e82076bc4d54068c01a7464538d001d270f900eca81041cf806fe01b200668019a406ee819818fe078b41f6507dfc3d84b99ff69fb0ac126b077c81a710983108047509900371c9417a500feca405ee190fea968041d29ca96439041e2f06dd01da12340798c1df35f12280679369fb12c100031084c1a83c21b041defb4da83a048bcc075f01a23001db3073b01bae7656818f207fa41a7076b6ef078e43ec1b2667a676673079c41af2001db2073ac1bad764065b5f941c356418f1078801f7200ca21304412000da725042069b5da01e3606c8c8f59cd9c01e6e06bbc01998c193a070b00076b81ce706ea5d801be77e1073e55063b41f6c078c81d7c00b6534044842d9486010699c19fb068ff2a084241edc2109042d0c42010b6310804192f064d5a86d3658e81)) (cond (Nat.blt j 28) 0x41bc1ef4072ac5ac1ca5073ac1d6b07fc0806d9c1d63063fd889ac58f4400ca8210772bb0ac124adc006c073a018fc63a0b6b9c873a050d14d41d35065b41e7c0759daac032909c13fd52c63a67576963c5ad66b1bd319420a040079841d6407fac1a01f20072e1506188a954c81d32073902c8196a079e41d3a07f8506aa63610ac8185300eca4505a9d8dcfe94a58e59c9d999b15fe9d0c4241077a4007fdc1e3e065074bc1ce107300c821306e5f086c107981dad9832e5d0a410819bc6633f966d001e3a07ab01d3d07f901841ef9072c4e060ec9f81cbd0ab0658d9fc8d05760069ad5d21c6882c1874a21b050e5c4281077859a4bd95d80074e41fe0179741cb90a7078c88c9d86e729ce81076fd0961d2882c1319740a040074ac1fb4077901ef1072a57d89ecaa822a3067078d87e01e41b0000ec7250403b28941d9ec75a0419b501407ba81f81d68064e16ac1d30072881b6007bb01ca4060c13f81ca8072c01936079941fb71bf066f01b38641ba8481e7f076fce2c8622149fae9fb0ac10dba758048a49d365fb0ac107ce404f7ebfecaa0578c5072dc9fc9b49a01e2cb85ec4b04980007d8c1d29353dc1dd22c1e78107078981b3107b941c7d072841c7b06ce4192f078f802614c81109f13cc36ea1601001ded07ef1dfde95cac1fe5076b5cc89d8007eec1d250709419b1073 (cond (Nat.blt j 29) 0x42c41f67077d01d2d062a4c77f065941bab07e67c1b0074e41f690748418ab0fb0779419b562807ba81d250749c1dad073fc1bbd0758419b307b88283407aa81e3c1c4b4ba59955b003b21d41067b81ca0067a1cdc306082db29d281069e4d9c8901e3207ab0ac1edc00f8066c01ebf07a8c1daa0a0c4ba4ab0ab4ac037214e017237372ad7ac2bc7b13b40ba743804ad80076d4283d07d841dee00ca98506db2a568107d841cf90628c1eba076841a2f068941c7f067a5b9c27f92b02ae2b873107bd9ea1ec5eb43078b0007794283a279069c8d807f41e2b07a972e1d0a417af002981f3e073d81cc18a0076881cf406ec81d22074d81d3a0f0066a01eb70a0a4b8c032e9c4114600dcba1041cc4800372a101069b41d7b075dc99819ffb87ca4b05b80283b272001db5066941eba0669c1c216e363e001d7c0a08c2801f38073c01b4187a2bd56a075a81cb6061d01cfc0ea066881eb148e143724860100c94210422612c1a681af001e605670759cb00972120436e4860106895fc01f33073aee7290a8166a159a0192ab95c42b041ff43a600c7421042f8190d9fb1fe92c13ac0002550d016676724af079c80073c01d01d3eb97c42b041f2b0738c180186d07ca42f41da7065dd7a94f41ca9065d41ea4075bffb29024163f06ad81a3c269438534b93c42b05dc10e8c65c8281001e68 0x4940f201aa67f80a2a41ab407cf41eed4fda84210904426b06ae49b509019b94277ed42252b0d9542806572e9281001df4730076d818ec3ea4313b297ba42a04fe8ffe5f2d0a813fa001df131cb50e01fad07e8c1d39063941d712003fae9410778028654c18e8077901cfa079cc1ee1132067a94881ee5428422537dceb85a041e6a52b0dc543804fd1532e8a8177142a06c8e086e82c17e87e37e406bb819f887ba21a05da80076f82865feba72904c12b0678c1eb6eba2109050908fc8f032e9ce012b406b85ef80077981ea10a1c01e69079b41f29243141fa407e89c881d6407de16a10b5ed41d2e060cdefc1960062e81839079841d220a1e5f981af21373f8281d6642207cbd9b032ea1601768001e6b07c9c7076e01db6076c999c1d20064f949803aea10107ce1ec81d61061d41fa37a8001e7d0a1b01c6e060bdeec1835078f42875db8742905f84007dd3b72d96417ff062e40079e42868076c81d66074c818ae0b607db81f6c07cec1da0074a96801d26077e41cf2060ac6c828c18b01428af3f2060c5b89bd8287106ba1ef81aea07c841d4010840817b60974108041e37076cb87419059a01dab7a16670659cad000b207da81d2207f062b01f680fc0779819b662907bac1df5074981d2e062a819b407b8c1dae0a0d4d7a067d0819b849bd0ae02c4ad8add99800a18c1ce7))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1007643104007aec186d001e657f6001e285320028ea3eb001e7500754230400a3a0183e0028e600853210400a39418a700282e1fb001ef0007621104007bc818a4001e3800a980304047b070d81faf001bc032ea10107891df01cfe07207ab5ed0182e060a400789428ac00ba721041fa507307ae41c41fe80fec96804f07ad81d6b066a4036e1dc1069074e05c01a2807cdd5809ec1af200b7424041aef00ba42404036dd141db42109041abc17e0648040628ee9fb52c1066f43ee9d601001a81dfb0a28b2eb50ac1ba7d42b049e40070a81a74db85429041f7a07be01da3061f2e17b52c1001e210a2adc07a901ea807bc858c19fb07ca81df50a1f01fbf07ef5cf41da50768c1d7f07ecd1a01d69063d42074f41d33065ec6a818ff5b43e13ac3bb07bd8182143906081a079f0ec4007aec28aa077c028770a2841fbc07ec81d68063064b01fb800dcb83041df3681d29061b01ea207bc058419f90a1e828a4063ad580ff10f88068c41ce90dffcae5da05c0cc01e7a7fb7f6090ed0f10f5089df9081553306c840077f9ce91941fba07ec01d66063c9a7a077d5cac01aa4076b000739c1a3506007d881ef26f07b40a2bb72ff92c142bb87eb4b0403fa9141eb4210904aac1aa10769c0077e028a2063901db873443f07ed01faa0758018ec077a136c4e819f207c841dec0a1cc1d78 (cond (Nat.blt j 32) 0x419a10a0a81df10f6068bc187b066941e252c4247064ecaa58c0607e91ffc1baf0659c347206ba42470061b11c51f801f606ab81fbd07cec19a0077c01a2e0a0a43dc1f3d0f5061e819a4078901f370ef0b40b128818193a2a862f15ff81966075e81bfe07e8c1bae471cbfda8a041b41837060d81ea70a4b802e9c94107c841fa706f80e4b8fda7429041def060e10e8197f0032e88601064d41fa007ee018317fda8532090418a52fb07e8c1c41b81b3a062a09065801d7a078f800a0883c01f360ee061cc197d077f41f34077a41a2707cc03a02b42a87bc1aa707ed82079fdfdc1af77fc0a0981de522d0648407fc064f8182b06ae800ab079fc1e07fc3983dba210904007ff83b01f320ea061bc1979077e41ef80a1841ec1f30077941a2307cb03902a42981f7a079f41d87ac1aa30a4901e41f7e06c069072ec1dc192f23c27d2bd624761060b01ff2841a20b058e610681081f767f106fd419396300608d0d0007ddc18287f2061f41938062881e7807c843980077d5fbdfac1937001ea200dc985040079f8036e61c1001ea07bc001e7f3a0001e7c00ca987040079f83ac007984032a5cc1001e3f00ca97104007af0029d9541001e7500b9843040079d5ff400a1980261908100287e00985460400a1f002615081001ea10097541040078c002a5cd4100283c7b0002875134001eb9 0x5a8bae54ca41061ffaa10ca41071814c19a54c94c41e2e533008cc4d1c06bbd4066f41e2d0c1aed149c4286a2e5067ad9b060a4aae76a168167e6b206fe8013207bf41ef9067a419a500eda81040308bd806bac4c01ee10a5a01ffe075941862101bf76af076841e250679dc8432e55201b9da75a0401150a707fec1d3e07aa3b5d0ca413019b507894283e12c22b06b8c1ff22f4677cb6d74b051c018ae066e01e38065b8197a14183f07edc0481ff8074fc4a81ebb0a5899a8a066cc1e232290a5f81eb9079b4c065b4306fc59d440a4801fb64a485ba73a054f006a7075c419003c1ff5074f07066c01e2007ae0293f063a19c81c320a3f7b69c82414a0005066b8283707ad82bc19e0348901abc07fac293d0a1b028610b10a1e81ef00b406af819b807fcc1d3a060dccd87eba7219059d36e9c824106fa81e64063936e14ca41070b41fae00907ac82ac4848802939077c077610a1b81eea6a0078981aba06fa019b207fbc18e2074d840fa332060cfae9c82410cb8548041c2a101fab007f43f8407b9c1ab7181ab97f500dcb95041dec06ad01fe34f54f64f0007ec3f00372e5c107b901ab40d9e81be2062f029a907ab029428680788019ac077a81ab207f853efae14ca410ee078dc00f90b6081de873923007aa01cac001f380f00b50b207aa41dbf07cf01f3e0f81f706abc2930)) (cond (Nat.blt j 34) 0x4006207e841ea20eb2c30ff1c90a28418bdea8632904007a801ea207a9029750a0e43d01faf0a1841f2a06b881eac07aa01923064903776063843b82f81e6c62e0819419207e406aa81fb7001ea107ca41ae107aaf2ebb62c1575079f81ea207df428e206a9b6e79d6c1062d41e6b01c141e7c0a5c4283507eb4283d0f9074981b7a00dba8004036ea081066c018b51660f90698aa1bb52c1061d81d7b06688187307eb01ffe1270180a5b4283107bf940a1ac1fab40306294d0fda858040581efc0a5fcc4f3075b81db80ee06d801df60f3079d829bb0a1ac1ffb006421605fe01923062f029b606fa418f34eb631065f8187712d0c2981b7107bdc1cf2e3f92c14ed0b06818fa062a00079dc28b9079bc60cba42804ddb6ebf92c1ba7fe4b0419fe53fdcfba8a044901eeb06e9c0079b81ee2cbafe4b051dc4ac0301ef20a5d4283f13aa08424107df81fa207fb03a08073cc4b01e650a0913a01d63079bc28b10bb061e04dd9d94e41e3753a072ec5114c8187feb95429040241dab0e3063c8196c07dd029ac4eb0ba008077a018f0063d818ef07fb418f40bb07dcd3a801c1eed06cc41de700eda80041a6c5304e10639418730a0ec1feb7e9062b41bba4bf00507bac38803aea081073b04941e3e0a4e41ffd0ba060c41de4076981e680a2a8282506bc81d6606ff82949068b199c18f8 (cond (Nat.blt j 35) 0x41ea006c8019ad7270b95428041ea3079e41ea106ca41e7b06ad49e41aa706c85cdc1e7d06bdc1ebf06acc1f717390a3c828f607ad5f99f81cef6fa952817e643ba72a05f9836d086017e65bd07ac1eeb72ba1ec10dcb43806d329ca8101f0a3bc28a10a98428bf065d1e07da81f6806c896dc1eea07b981a24441de6077881c7a0a8c01df6077b8182407e884066d1fa80190c0810a6a829a806bac1ae907ab436d8c20107aa81a367b87b4077d81c6206be01afa4dcb91515077c8007b8c1a21077cc1aed07ad56d01ae50a8ac28ec381ee50a2e028ba0a2f01cbd7e9008710307aea042417bf3c507ed01ea937106b9c8bc1aa707ea01def069e40372cc811c1ae00c29bd077c81868bafec8a04006be01af25a77283c006b9c1eaf0a8941a2f077bc1af706bc5c9c5db6e75b041a6e07e8c1dea069d0d079d03f72ce015a45a6b3c952a04007df83f6d8e0106bb819ec76afe87109041cbb069f41fa87e1001eb6067d01eba5a70a2bc28a307fa41fe7064bc1abc06ae01aba079f81e7c068a01d2262e7aa7a6098210804a0779c1c3307cac1aed06bac182c7670fdcb68041bf463b952a058ee5ca81db9e87b041dbfdcafe8b0418366fa066f3b2a486410095213041828066ac1fb10a7aea5320ac15e5004815a8192f066a7b6e5ca410a7a02e5d0e010f706fc8006307795b070f42876 0x107e8c293c065a931a506c0aa0a4e82a200a39068428ec06a8c1d7d074ec18246a906bd42859bc186f066c41c7b7af70d07e9c28ac0a1881cf506cd41ef706085991277b06928025d0c010a70a0cc1c7817d0a3fc28affe842090650aa02c1421a80b076e7a12c1dcae84b054ee50a81b5ca42a05e8c00e200ea873041b6307cac1fab7fa06225dd5a805c2486a02c15f70760b97218041ce967d075c41f770a38029f4743a82b0419aab5ca74a0419a477d066954ee486816a0db9e82b040070901b6a061dc1dc19a20669819a101a0780a4a029ee0a2c828ba0a9a5dac1eb307ac41eaf07ab41ceb07a9c292407e8c1b3b07dd41e65dc821090440a0cc1ffd07ee8197e060f0032109410a0c0282e06c8c1b2107b941ee307985fc1dac1ae17ed521980b05fd9dd5de9dd8777b77c18287b51df5d98187006d9800b5074581ead06cb41eaf06cdc1f7f7670a4802a650ab07aa41eab0a49029ea0a2b828b666906cbc02e54c817641802550d41066e819b90a0b0282a0a1e01aff06bf5de81ee107afc01d0c9417eb06af01a1fa107f206f772b5ca72a041cb90db5218041ce401007aa41b3107a9c1b2973f07a8c1abd07a941aff07b9c1abb06e06c9c1f77241eab201afbb6d954a041fbb0b64218041aab07aaf73aa5a812bb72a02410dc6438059329ca817e9002a028a9242a3807e067)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x5ee81c7b07dd4b901b7d101e61004a828eb142a3f0a48dd481e621a418032a1c41070cc1ee90aa068b818bf06b841af500ec877041de8071e01df44ff069f0293dca954290401260a8ec28ff64e078f86803729da010a9c14a01bf907b942986bf2a54ca41953a42b0419604eb062d41def069dd4d4be4b9828e8073d46d819ea5e5067bc286e00488287906db01f2e0a38c2a370a3ed5281e3a5c3846101fb463907fb02a6d077a93992b818a7068e819b8062e3b2e5d241ecb97290578400ff0be0a1d81b6907cac1d691828720a38019c6e42802a340a3e01db1075bc1b674c1a2409acc19e50f56bd0f807e8400fe0bd075a0500edca30520c28e2065a81a246bbedca829041fe6062bc1b70077902bd2a0c1be003ec2e81d6500dcba6042a2f0a3ccd00ea877041e31381841e9691bec28a8070a6569d0a8100e87450403a9d1c1edca74907a1084241064d81a2c067e029dfa01fbe06ff8197be87fe4b0772bf92c1069a9bc5bd80ea9542907b2550a410648dbcc00ee0d61a806f0ad0a4f42a230a39c1fa638293f07ee01b70065b58941f3806cd82e54860106ce41efb06a9418266ab7e106bdc28c367178f6a106d9c19f1073dc19e369df41d2b067841ce70a19019f206cdc19f407be429220a2c818231477ad24b0140a7dc28653e70739800eb07fb428302c1b6d07cd41fb5622 (cond (Nat.blt j 38) 0x10a9e87e07d589c4f828b0077e41df7068c41fa1068b01d37086e81dfd3286d5dc00fea9580403b2a4812a24ee067e004428a61200a2e01bab07db41dab07dbc29220740a9f01d83882a760a4e8282b0a0a59e01df3076c41a27081dad2a10f40f807bd5c941a2f068a42926068a07d01a2d7ed0a2b000a2942a750a4e41f6e677076c01a26077c81fe8061b82a2b068941fe60a2ec29b807dc029210750a80e10dca95804e1f2067adaf40372958126100c54230453e20c19f31c1bb900c8427041ef45256770a29c1a24068a01a23001b82a760bc077ec19276ff7e76baa9c874a0428a3001df5eca942905acc28a1001f6566e077a418650b80a9b029301ed3bc7e606aa43fb29601067b03941bb4a54c82b06db210e8107bb12959bc021d0c01067ec19ff067e8007a0a99c292b0a59c28f711cd01be2063b0007cfc1e47ad0101ffb06ecd9a01f7b7e106ba41b796ef060941941a36068e01a35a95c84b042965ec8420904012e0a98c2927061581e661a807cf0d2829b007d98186d0a28428ef0af0ed1e41eb07088193b1828eb2450a8801b760a2cc1f6a1e5081af0101c7e077b9580c90bc828f33e0065ed4e14dc012d0a98829261e3064e81c3707bb47a818150799469c90ae0ec0a4b803b29dc1077e018be4f9065e4dc029614eb5232a2004ac7a04a1e0ac0a9802924069f81a7f 0x41e39bafdc8a0418241c18265bd0a6ac293b064e419fda9c742a0771ff92c1005cc2aa80a4d01fa10a88c1fe1383d02ab006980b2829eb07e8c28e60a5b02981ec1eab0bb22d1320aaf81e3d06cf41f71081b3f537063e029c1a780760029ea07e881e3c0a507e801b2a06b242a2207f80d071d81f280a3943cc1e60073880372a041068568b9dc85a0429a55b7005bc60aa9029682250a7fc1fbd281abc0a4b03c02aac068f01c610a7c41fa7062b828e20a4c02881dc1ea712e0a3d0282107eada995cc89818620a0e42aba0c192506f9c18f4fdca729041881b30064072f81e2e5a03643320a4cd08019bb578577005b5a902837078d44b15c41f6b0ba8218041fa8060fc2842aa10a5947d81a32067066a45941c3f72a0a41077fd3dc18fe06884016a0a7e81fb80eb142aa7068dc1f780a4ac1fc4a42a7f0a58c28af0c26a10a0d01e321870a4bc1dbc068e01a3000296207bfc1da3077ec1db9068c41a2f068c01a33001fee0a8d430a7e01fb607dd849c29b70a9f429611fc1bd08283267f241dfa076e01db4068a01f660059c29f707ed4207bf41f750e80c1cb70a5f0292c561064a95f028e6005981f7407b0e71250a9ec293f5828ab182aaf078b81f2613c08297b0a4ac1929068d02ae7068b15ec1db85600c1cb61b9005943982aae13b070e41f25078b428aa0a2e0292607a124)) (cond (Nat.blt j 40) 0x10fb1720a9f01ab8069e01ab90a3e019fd060f41da5069ec1ce7079b7b61c4241079a018ae07ec029eb3b400edca506953086c1b6dca5a0401ae670069f42878070c01b3207fd001ad0e206fe43d44b98e0293c0d69d78b61fb12c10a1d81c2e06cc01ff2006acb0ab8029a412c0e006fdc3cd8d8293a06acc5069c42f82cc1ee34a50a8a45a840abd81cb577f073ec1a69068c81b7706bd199329f50ac1073a01b3a064bc3ee54e01002f42abd0a6841cfa3b10bb072d8812906fd03c18cc293706ac361084241069b428ec0a7edea41cb700e974707a50842410a48859029f42390a1bc1c27cba832906ea310ac107fac1fe906c9c1ca7772068a81b211803fb1141068dc1aa306fe81e64073f0d3c01a10a7fc2ab60a5e82d02a41eb90b61221600aa947fc1ea5077d41c2b00a8741048c01f7e4f60a6d4296506ff01ab8edc4209042ae20ab073c41b6b3a8073bcea82869070841a2607f96ea3f92c1003f84f07bc2a2d0a7fc1feb07ed580c1fb93c2aa107a841c2376c22d00fdb850429610a0f15d81cea0120fc0a7f41fb35829f10aae80365c9c1ed9210904293c0a8a41fe70aad81a66071f41f2f0aab8297222f06b982a3507fcc1a7607e9c28ec0a4e82b04e029e406cc41e2b0726f807abc28e21c28630a0fc1bfb00a873405cd8186c07ef81a7906fc01a78b9dc75a041f75 (cond (Nat.blt j 41) 0x401e31a2070ec29e4181f2706b8c1fe107a942af80a6f03d83ac1efb065a04ac1dbd06adc1f2506fac1f292790acb8a801eab07e8c19f05a71e02e40788429a0066ec1ffd0a6881eafb9ec75a0419ffec73109057ee1531cec1b9ec85a041c01e7f07fec2d401be0f313f17d0a5fc2931062070a920a68c9c41a2b068a510a4a49073d04065c8807ab01abb07ef8283800edc7504efc1c69743c21b0401bb17a0c1b6f06d842af00a5f03c1f0709cf0a6809b8e0a498607dec1aa706a88292e068a01a2607a941fbf13c0ac906c41cf107a8db069981ae04f6a550a411b3076b01dc1e7022f07ee0df4ef001b90abb8297a0ee741c2534297e26c302924101f7906a941aa00a4b01a26068901ea307ef41cef07a842af80aca0035508410eb139177101a2406ad41bee3aa081abd069c43a41e6e0a3f41fb652e076a8ee8196b37b006dc2aec0a5e03b1b0708cb0a5f09a8a0a488207ddc1aa3069f8292a068909d179c1a22073b44e05d81c2f06adc1fb5079e4ee55997a000eb681c2228297b2692429210a4a429770e91371750abac28a0070e028f707ff01b3a00ed877041f6b0729c1a2106ac81aa1069f03070b41ab55e107ecc1e775645fc13d5e75e6854c21b041a2a068acee000aba029740e85c1bff1c29782661828fe0a1f41c3507fe41b3707da41a7f069e82af013406a802962 0x429b4061991c01a76201ab000928b1fa6b707a901ffc2b706fa3aa1d0e410ad901ff70828f50a0dd7f41a2307394187c068994f41dfb6b50a8c801f807fe8ad41be61f507fd82a3d141aad4630c1be206eb01aac00da8730401c7d81f78077b82bb20a6ec28f41fb2750738baa190e41068881a70077dc7d829a8069880147d02a6c0a088282407af81bbe0a3c828a807383b6e5ce410688029e600327d0020aca801f00ac9429f10a7a4a906bc2a3f1381254c9f41f34077a81f30061b82af20abe418331ef3430a8d41ffc07fc01fee060dc1c3a06d841ea606cf803b2e84106a941ba306a8c1aaf0a99c1eb907ffc01ee2c4d91077a01ae21210f61231ad0ac8c29e72a4078e060ace41eb607eb819fb078b029ab072f029ad06b93a9cc42410a3bc19f7068a81aa50eaea95329041ff007ad81a3707feb6fb2a68107adc1bb7065f96bc5fa5729ce81067f9ff40303f829ea0a2cdc8040a3ac196dc954329041e7a079e01ff6b6dc95a0400a2c01c680a0b01b6a6fd0a2b86941e300c4b89077801aba0f90fb0abec29bf081abc078901f7c07de81c3207fd01b7e07df81c6216f17906cf800719c28ad7790e20ea061d4012c1c1dbe4bf06ae029e507c981f2a07ca068c2af90a6f41c3c06b902b2707f881ea60828ae07199bec282a06e1a807506da0fc01ff25ff078881a2a0a68c1a2b))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x106d81bcc2bed0ac8fb7254e410a7ddba44201c7a1829428be00edc850429e000dc852041b2c1d3b407de22f077a42be90a7d01e310a7881a2b2e50a8a01eb30a9a02a220aabc286b7660a19c28f906aad38765fb0ec159cdc29bd067881b2a076881efa4e2062f4075c141de70af9c29f2078bc29e00a998b8c2a2400dcb9006e5770ec1071cc1ca306c981eed0a6e82f01b27854c32b0539c00a9b828273828f30a3bc1cab76006ce428750a1bc293606a881bad0a7d060cafc1e2b0a8882a2006cd81b20edb9539042836018102929301ca90a49c28f10a094287306ba8ad41a210a888286d06eac1cf30a9b028ed06cdc293473e0a0cc28fb06dd01db7071dc1c71071bc283f0a4b88b0906e8f2e761ec1062bd96e5ce81070c429fe7bf7b9015241ca60a49028ee0a088287006b9cac819fe0aef829e90a7fc2a67dcba80904af8286906e9c1cef0a9a028e906ccc29300a0bc28f706ca80255094116d181b6f076c81c72071b019377b90a0e82b2b0a6ec29290c65218041abb541980b0403f2d90165ba72a05f941a7f064f9cd9f89ed0007fec20a39c1c7f0a1a41a760a7a0286306e842a620a38c1b2d0a4a828292b30a7c01dff0a7d829b606bd1e882a75079e4282d00c347f01ffa07ff828280a984ae41ee41f906fa8bf428360c2b2927feb95439041ce927a067dc1a281c1dfd (cond (Nat.blt j 44) 0x1079a81d3c074f82b780a9ec29720a5c17cc1eb6073a81ebc07c889a06981933073b91c95c41f6c07ac01b3a47506a8c02710a10a279a2be0a4b4e0a4ec2bbc72e1b1069f81efb0bd0ae902ba2074ec1d3d06db82a6a0a5c4296d0a5ad7c81cab06fec1ce70a1d44901f3b070f41f3d082967070a429c5a81ce307e9c00a12700add82a690a4e81ff2079a0283000db64404247207ab42a2e56e06ab01aba001f89b8293807ce8296806ff81ff00a9dc1eb20a5b82a6772b07be01d620a0b97b6d3594e81465101cab072bda942a2c07aac243c67f464001be0dafec7a041cbd07e84026a0a4d01f360a7ec2bf507fb02a7307ab8296a0fd964804036590810a580306ef367fb1e81072e41f7d009982930074e8282607c999e35bb2168143c0b243467f07a8d9f42a24001d4292044d0a599decc842aaf0a4b01ce600dca850429630a2a418f3074bc1f7306ec16d11db21cc8241072c81caa065c07a8287a06dbc2e5502010a4dc286ffec7329041cac0adac75e34bfc873109061cf086c1116f430aa841ea41bb65c864100283466e7743f4001b02a3843e0c1e3307eb40481ac1cbc0a4e81e760a091e8c1fec3ee076643972b054d82a36008e1006906ef803b6a1c12321c29310a0ec0372a0010748b6a590e41068dc287b0a3fc1bb900190c2b92ea078d81dee0a8ac2a6d0a79c36550601 0x41aa7078f41d2b074a42af0065b898192e5ce81075c09a098819355428a0069e098c1ab506ff85b82ae5eca943907b2a4ca410a8ddfe00082b6b0032a80b90b40052a70b706a8c014c940142d56b80102d01d720033260020aebc00b20790a68c1b81a9107d8c1cfb40296b0a5a41d237b80a68428ed064c41d6d066dc6981bee078c4c0bd0a9e82073b41cfd07d0a2bc8d08dc8e0192a002c41e0f0a5a81d220a3b019b67b706d0690a6801d6c06fb41ce81870a5a029a2401f62073e819301a5078c0b0bc0a9d480b0d86d0cb81a7a0a9f42ae306eb41cf00a2e07d82bab0a6acd142938dc9e87b047f41c77062ca5729ca81b4ca73a042973066f5f917f1f99881f89ed41861060cc00ad0742c2966073f828e8066c9ecc1a4194297c075a01be90739002e550810dcb5480429620a5f0a07cf01cf4064a85fc1e2a142d82a6fb5c973a04c9c1a730aaf01ba60648ba1cc82410a1b0885f87b725ca415fa7af001b829c5073e029760a4f82978181f38073c0192617b324069c02a730637c1d6206f8c1ce60a2b829607ad072f828e2066b192e54e81064d81cf10a680206aa01cbb1fe063f81ca1071b55c8296b002941b030a4f81cf60a38019aa0a5d01d600a5d8407cd81cee06490293c06100dcb42041aa80a5a48a81c6b063f000a306a272081f34073c9f0aeec1ff40a0c81a7f32c)) (cond (Nat.blt j 46) 0x428bd4d80a68419c1870b4dc93a06a4f20ac11a52392610688e4f29ca8100b85e0600f20611c90a5e530a6dd50a9f02af00aa070b81d310a3e41aee0758c292d0a6ac28b107ae4406aed5260828106de82abdcba82090418a3079bc187563e00af83b9c0b675b7840a7070ac1d2c0a3b86072c900a6d120a9e42aed0afa41aeb0a6a02c6707580292a13b06fa419f40a489fd429a636c0a1b81df01e3541820b052fc5fd9801fed53c731820b0484bf2ca00aed865a0ec3c2aea06ba029a57f20abf95208428106ad028280190e958ae43a98342ae806b9829a30b1881d3b0a4944d81be4065883177082afc07bfc284282900ae03a03a580b054c0ab9c2a7306b9429a20b1841d3a0a4904d41be30658403faa14117507f95787a1cc4241549310a061cfb0ac1067a860a6a81881eaa07d070841d220a39028fa0a2a01eac06af52dc1f6eb4da93a0467431752aa4f086c16e423a0709188c1d30002a41d330a5e41efd26800ca96205efc02af0bf30e0e03c29c30a6e82a6a06af029790b0e01d310a3ec4b01bba0679428f97e60a5dc1ca70719c1f61061b4193862006aa41e3f069ec1d2f074b42af20aab01c210a28c1ab807dac5c4999ef81ae466d325ce8100294ab42f4c0be28d241aba0a5dc2c36074bc28f912a06ee019e30a3ddf90297507606fe81cf90a2ec1c6507cfc186b5fe (cond (Nat.blt j 47) 0x11c1ffa4f043e0a5b97bd79997f70e8106780183f24297506b8d7a400623300ad06b1280aa00db435051fea820904eea83209042afa07e8cb0a7dd0e53aea1fb0ec120296800db9440445e85bf00dcb370419b90a5bbb2a1ce415e106aec0542a1316e530cac10fdc95804296a060d000fd5520a507dec1f7d0778429335e213f954c32b040060eb6ea082410adb404560779d96ea0e810a5b0188007f30f0f7442c680709829e90a79c29a9068d46107850ffb72a0e416740aba4292c061cf6d3a0ec100907c0f454c442c650a7981c230a6801ca00a690dc81dba7af082ae906fcc186c0a4a81a2a00807b0f32c2c640a7941832070882aa407dcc1db70a4a56e04d41ebb00707a0720f24ca0b18c29e4060c41c210aa8c41f61bc372076e1eb4300c8323041eb90ab984cc1f710a49c02f8141e110f006ffc21ba076d81886d81dae0b18429e2060bc297c5b55ac076d0a802ae5061a00101dc3bc70b18029e106ff829a1068b429bf07d8cab90dcaa800c1d81abb0023a80020aae40242cad0090aa9c0202aac0070aca401c3f802dd0c410063740060ab940183ec1ea500507bb00102ab80030aaec008df402e60630f60f70650660be0b1bc2bc1af3070cc29b00a6b81d68074d029320a3d819fc16306fc5a0abd42aa107af180a6f01d0e072e8c182c330097325042b41aee182ae2 0x400c248f061f000c29b100318187b0034058c299462300316207f8001038c1afb0040acd4010f07c9400cb07ae800cd94764008d4c0081d01f81c3f0020abc40185c0d845a4014d8028280050781a5eea0e810030b74690020a89801018720030a7b00082abe001cc1a4ce01a01c41902ba30c1c340ab9dfe86ac2a22076902966166063d82e5d060107b94033606606b06a0ae8520ac8ca0083203056546702a2b062a81a6edb9e83b064caa02c10abf003320610670af0ac06d12a061a429fc))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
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
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 13 14 15 <;> cases h 6 9 11 <;> decide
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
