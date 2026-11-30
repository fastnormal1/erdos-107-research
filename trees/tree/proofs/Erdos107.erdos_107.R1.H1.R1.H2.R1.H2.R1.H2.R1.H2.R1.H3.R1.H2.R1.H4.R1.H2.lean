import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,true)],[(3567,false),(1691,false)],[(3567,false)],[(1932,false)],[(2765,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42e8032e1c81002e0032a1c81002d8032a1c01001d42d003261c81001cc2c803261c01001f00372994101800ba9640405802ea588100700c98600401402e6180100300a98600400b4065009876404006e00dca550400e800a87540400e600a87500400e4740261d50100389b0098752040000006f0402ea5081001d40321d0c101400987440400ea00b65440400e800965440400e600965420400e400865400400e2007654004006700c8735040180261cd810040098734040000001f040261cc8100298021d4d81002d401950d81002cc01950d01002c401950c8100000037c100dca250403c032e088100d00ca8220402c032a080100c00cb727040280329c9c100800ca7200400ac00d87230400aa140321c9410020630029c000033c100c87230400a400b87230400a200b87210400a000a872504007e00a872304007c00a87210400c02e18941002140077000000f04021d8901001d0021d884101300b85230404402e1484100f00a85250403402a148c100b00a852104028035d484100800c75210401802dd484100400a752304008501f000007f04021d490101c008752104068021d098101800874240402801950981008006542404048021cc9010100087321040000005f040195048100b008721304028010c8501008004321204018010c84010040032102040000009f04000023c1 0x43b195201009a83ad95201009a036d952010099832d952010099032995201009882e9952010098032595201008f82e595201008f058026195201008e87c421d95201005a436ea4e010059c2ea58e01007ac5f0261d8e010058c2ea54e01007fc5e0261d4e01004fc2ea50e01005d0261d0e01004b826190e01004d026150e01008982d950e010089025950e010088825950a01004c42ea58601007b4598261d4601004b42ea5060100588261d06010049026150601007d839950601007d02d950601007c825950601004e0261cc601003e82614c601007b01950c601007a819508601007d4328c8601007cc260c8601007c429cc8601007bc25cc8601007b4254c8601007ac194c8601007a4250c86010079c190c8601005bc480261d8201006943f8261d4201003f0261d0201002f826150201006c025950201003d8261cc201002e02614c201006a81950c201006a019508201003b8261c42010069019504201006bc1cc84201006b418c84201006ac14c84201006a410c8420100a00fedc70402003fb714100600fedb70401003fb6d410000002fc100feda50400e200dcba60400e000dcba40400be00dcba10400bc00dca870400ba00dca850400b800dca830405c03b2614101500dc9850404c032e61c1002c003729d41002b803729cc100f00cb9720400be00dc8750400bc00dc873040) (cond (Nat.blt j 3) 0x402f2dca871904012edb7541904022bfedb219040229feda2190402eafdca2190402e8dca721904037f2faec8721904037d2f8dc8721904037bcb872190402e0dca5219040338dc852190400faa7542190402ba1f7fedca090401f5feda5090402eadc874090400f2da75409040130da753090400eea7543090401ebfedb2090401e9feda2090402aafdca2090401e5fed72090402a6dca720904033d2b8ec8720904033b2b6dc872090402e2dc862090401bbfed42090401b9fed320904027adca32090401b5fedb109040276fdca1090402a8ec871090400b0a7541090401adfed210904026edca210904027cdc8210904032327ec8721090402e2c8521090402e0a8521090402220feba980402200fdba980401fe0edba980401fc0fcba980401fa0ecba980401f80fba9680401f60eba9680401f40dba9680401f20cba9680402760eb87680402740ba87680401ec0fba9580401ea0dba9580401e50fb97580401e30eb97580401e11e40ba97580402a00fe875804027e0ed875804027c0eb875804027a0db87580402780da87580402760ba87580402741ed0e987580402721eb0d987580402701e90b9875804026e1e70a987580401ae0fba9480401ac0eba9480401aa0dba9480401a80cba9480401a60ba96480401a40ba9548040086c0023f1b8098754804026e0ed654804026c 0x5098d8ffb729241007fd09372a5d2410108b72a5524101080cf7fb728e41008af72e60e41007dcff372a5ce41009b372194e4100fe372a50e41010ab721d0e41008cb71d50e41008c369d50e4100fc0cb7fb728a4100caffb6e8a4100ca7fb6e0a41007df72e60a4100fecc97fb71ca4100c8ffb6dca4100c87fb69ca4100f8bf729ca4100f83b729ca41006e4efb72a5ca41011d4be7fb61ca41011ccfbbfb21ca41011c4fb3f721ca41011bffae1ca41011b7b2e1ca41011af72e1ca41011a7faa1ca410119ff6a1ca4101197b6a1ca410118ceab72a1ca4101187aea1ca41010ff6ea1ca4100ff8e9372a14a4100e8b72994a41007cbb2194a41007c372194a41007bb6a194a4100adffb6d0a4100ad7fb690a4100ddbf7290a4100dd372a50a41005ff2e610a4100dc3729d0a4100e8bb21d0a4100e83721d0a4100dab72950a410069b71d50a4100693e9d50a410068b69d50a4100682e9d50a41009f7fb6cca41009effb68ca4100cf3f728ca410059f2e60ca41009d7fb5cca4100cdb729cca4100da3b21cca4100d9b721cca41009b7fb54ca4100cbb7294ca41006abf1d4ca41006a371d4ca410069b6dd4ca4100693e9d4ca410068b69d4ca4100682e9d4ca41005cb6194ca41005c32194ca41005baa194ca41004e35d50ca41004dadd50ca41004d29d50ca4100bd08c7fb728641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40367b98ca2b0405f1b87ca2b0403a8865ca2b040568874ca2b040370754ca2b0404b1983ca2b040562873ca2b0403aa753ca2b0405e3b87c42b0405e153c87cba2a0405bf53a87cb42a0405bd53887ca42a040374865ba2b04033e754ba2b04037c753ba2b04037a753b42b0405b3a87b32b0405b187ba42a0405af87b742a04056e85b742a040330754a42b04036e753a42b0405a787a742a0405a5872db1b0404fec87d21b0404e8ca6d21b0404e6ca5d21b040374c75d21b040320754d21b0405794f4872cb1b040538852cb1b0405754f0872ca1b0402f8754c21b0404ec87ca21a0402f4754ba1b04056d872ba1b04052c852ba1b0402ee754b21b04032c753b21b04056633c75b321a0402e8754a21b040326753a21b04056096a321a04053e86a321a04053c33275a321a04053a74a321a040473649871a040471549871a04046f639871a04046d539871a04046b439871a0402b1643721b0402b0543721b0402ae542721b0405282ab647321a0405262aa547321a04052347e872ca0b0404aa862ca0b040476821ca0b0402e2753ba0b0402e0753b10b04033875b210a0402bc753a10b04033475a210a040277643720b040276543720b040274541720b0402b2531720b04026f647210a04026e547210a0402ac537210a040239369fedb98904042a367fedca79040428dca9659040 0x1017c727aea281011f59bb2a7722c1011e72e76a2c1017af276ea28101697b6fe9ec1019eb23f6de8101687b7ee9e81019db23b6de81019d323b69e81010e58fb2a761ec1019c3236e9e81018eb2a75dac1018e32b6dda81012a321b696c1018d32a7616c1018cb2a75d6c10128b21b5d6c101282a1b5d6c1011fa1b69d68101a9a5b61d681011eae1b1d6c1011e21b2e9681011da1b2e1681011d21b2a1681011ca1b2dd681011c21b29d681011ba1ae9d681019da5ae1d681019d25aa1d681014cfb73e92c1018a321fb52c1017cb2a7712c10189321f6d2c10188b21f692c100fe6e63292c1017fa1f2e928100fd6e63b4ec1017eb21fb4ec1017e321f6cec101081d536cec1017d321f68ec1010c21975cec1010ba1972cec100f9ee6328ec1010aa19728ec1017aa1d328ec1017a21f2e8e8101092196e8ec100fb9d52e8ec1010b1d6e90e8100ffa1969cec1015fd9661ce81015f59261ce81015ed5261ce81018f56e321fb4ac1018eee1fb4ac1018e6e1fb0ac1018dd6cb21facac1018d61fb70a81016ab23b6ca81016af1fb68a81018be1fb68a81017ba17ae8a81015cb29f70ac1015c329f6cac10189d68b21f6cac10179b2176cac10188d5fb21f68ac1015a329f50ac1017fd5eb21f50ac1017f55e321f4cac1017ee1f6e8a81017e61f6a0a81017de1f710a8100eba1972cac1) (cond (Nat.blt j 7) 0x4b02e5b296c13f297b4ac146f352fc06250750740666a44ac0654094be1aa0a60fec858043fb21a0100eca8505484eb4cc5cb819d7e9da10877214ca41ca7ed2b05a62a0fca75805b476b9eda7a0405b546200752110528deed8c001c840012f62f4065210804fc58a98918832e594a4112a178550c0194c42010ad1f6a14c64101de06d46e51f59d5400da213048e9784021508413ab44dcc03f2a1010fca858043f2a1a0128b908e2152886c10984108043a03a83f215201c84d21b043f2192010a100c8547047b96c54b050864a21b0405ac5a6b96c75b076a150a410feb968041e805e47671a700d4213056bc01d5084137f2214690075201051403f2a5a010fca948057f4c0f094a871a065aa1d2815a1096520804abcd9c259042010b9410806e721928164a871a06193486c10fca648072bb61a810003b72101320634001f4184bfc00feca68043fb2a2010feca98057f4cb4be50d4fcd2f425c842011eebfb22811314651ed118ed5882e984201619720a0405252aa07856d00d7655047bc04e04a24762b807e2a85a13b6539017afb6fea2c1012dd7a7b67ea2c1012dfae7ea2c1012d6e7fb2281012bfa7f7228101787b7f2e281012afa7f6a281012b6e7f6a2810129fa7eea281012a72e7b62c1012a72a7b62c101296e7b72281017df27b6a28101286e7b6a281011fee7b2a281 0x13a9098310806a0f486c110da41a8190c4201b4ca83a048c50bd7c478402ee3606335363a42720ed67b63f63ddc85429043a6db2a168142c1be62d0fea96804ceea7b616810b6310804186db214e8101891b983d56bdef81d4182200d5213043fb2e6016ea0690fecb48055a83d4185dd59a58dc259486015e73612eb33b7c1c83fb1d6012340af32200a765506e729da814742402594d0107039cef2bb5d681c53d21b053fcdcc1c56096310806e5314ec106312d4109e18f486c1b4c863a0406b70e60e91f60fea86804e00eca8704fd91b256a1ce8165a873a059ad7a51faebb61a81018ac3815e9ea418001d4c441063143fae4e0162e7294e8106253a721a041893c8d9005e80bb0ff123b9ed86a053d0fe803619541361b9ca86a0614f486c10b4310804032a15c1b4c853a0405fa62a23d2b576d3805fd7f2e594e4107e00fca5504a998ed18003f1d58100a75130403f29dc100fa7520405f667c0ab0ae69ab403b720010ee7690fca838041b003fb21010feb948041d9ec9e814fc79c7b4e06600dc2130454c1cc9f0031d454127d00a751105ac00329c481002894f1dac035c84c15f85e62f12b32a32eb583b71d6014264b600a8731046bd7e02594c601c73d21b04c96e531cec10943108040197c56fcba854e638f00a73210728fb4ac143eb94ca3b0589005bb62f66332243c46a))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x137e3f03b64aa4f616507e096430805b901f83bdde6e5b1cec1152a82cd1f02a192a1ce816f20838c2c14943b0fc42d028028c288073916816bb9ca64a04588598590076a6260af060f44c50f85846b838007361655ff1682d894b84183c061c0453d5d3bc25b13f151bf83c40624060edcd45917f8b80186f0cad89f003b689412c6ac4c801657331a6142f04c43b9bedae5a9cec860ea5ae0f60eb2200ec5286ef001bc591cc9ce02dc03f2e9814c60eda8280469c186a060e02e44b83adbe1ad9a90ebc39c40edc8680425aa0f20e71fc0e85246eb01ca8fa548d4c47ec053410fa09d16a006a613e73b5330f31432735a73e70a5210805bcc39806ec57312c13ccafec8a043a5fdd1d818631300e401cdc94e15717281375f100da877044e5df99843fae1a012676e04ed116849b49bc3984f402ea1d811f20ba72080439c067d061a14a83a818a43bc0ec0b9640804187226512351284ded9b9bc10dc8428100186519bd9ae95ecfc499c380006191c95bfda6390fd1721762a62a40ff6ad12047e67d0c980fc12e02fcdf8891bcd5b905cc828100186206184a883f5aac3f91f19a5599a0fecb6805a6fc12b12e12d6b60075321040214c8414b34ab242d94c6016a30e4b6ca95a042eb6a14ca41431720b04c6a24371e95f9348e4e6b40b64318076150ca41b6c854a04053b5bb7ea0a1 0x15605f02ba13f94b653a0518c58407ab1ba6740628c18e71bd0e90b00e807a00feca10403fae9810740e513815ee84bc7f01ec18777f01311321a700ca8620418b066f1262f772e6fc1250e713242742113833d00ca21304fa09d17b14f002a1ccc12e572e13813943d13a13b019e818ea7a51b466e061f44d003b661417e55ed3293253a51a47321a55237220666be1a23418aa4e5094f584231637240b9005c4183f72b2e41c2cc5b8f9840bc3f40ed9638065b69d6814a81f80b20b40fb3fa6f36f10b717e0002d94d01b6ca83a042bc51f57bb4a501b95cdd0d0295c9c2cc29c7d12916f003729c41731a20b06db29d68100a7535040062f5ac8bf45e1c985e53ddb91bd8de5785de069d98418701271aa1a97bf26b13900fca8505ae59e8fa0f90c00b964604182407f95a874a0402e55101b9ed85a0472b40e02b672d73111b8ee72152813ebfc853290428dbed0a00062d4bd45c1bf85c53bdaf16e7b2150a4107c6fb07a09531080429c39c2a002f45262723ec5bc76107000bcd6d4b4216f007595a871a04025504016e60e52a1ce8152226e06c5b8002e50c60100b9434041c42e4c420107e93a871a06db2a4e81002d90420116ab6ca94a045940721062919f5e80b904fdbb45812f9af71d3486c12bf12c5a716073e16d627060d83b42f2e5b1d2c17ef6e36b11646623bc3f2) (cond (Nat.blt j 11) 0x6e5f68ec11f25ba018841828475060a8182c5e53e90fe1daa4bc4bcd1b7f2e8ca41854ba3b05ea80771065b81c8182b1803f72c01060b1acc1826060a018ed7b47e212e423dba5329057803e72ff722812eb061ac9873ba2b04906274a4681f0001969060a018242336b107a3c03b72c012726f44019293cd06390a46c4892f4965ba3b054ec02e1ccc17bb5c49cff214ee8ac1dcb73290772e90a416d67e1ee90e814603381e87a9431a20b0407a176f47a43c5f03b87f767801dd08a49a470602e97a04401d50441066cbedc8a042b006a47f7226cbaed8b05b9c18fcdcba729049903f2e5a010fcb9480419651aaecba3290560fcb64804606285ee5dddd94cb120cb80032e18011c38949d8e444a30b5018990c18a979120b47ebeda21090592e1ce813c18ed01d99dd19e4af5232d063b1495e983f2e16010fcb868056c44dcba2190473b63b2286cb72dc86411af01cbde84f881bc029084c14274297747661b1854ba2b041af72e88241019c32e88424100a210504eb83f2dd601cb7da2b072fb69e815fd01c94192f2002e594c196ba75a04bf32dbb56c1cb6da5b04029d4cc177257300da5330406f27b61e5cbed86a059f818ad77d7291c617417500ecb8504032194410a6061fc032d95c162d0639b2d7b4ac1016d4bdd1ad8ac06ed72373513e3b84281eacb6d75b072fb5da81 0x10efc9ed86a048aded03fb25201064a252e1ce81b6ed85a044dd6e03fad920106691786532e0e8164ba21a0432ea1601b83d21b042dc2986a992e9ce810ff001878063e4206181ff9fb12e59b418746fd6f51b742d16a2383f90e926601efc3fc380187b722061dca9818818613b8060c58f81c4773a210a0421fc3213f767501fbc18752a40720622e4061dc1b818aa188d43fb25a0106580ce4032e5881065d42ad182596e8ac133d23b0ab23901de5ee457fd061d5bf02e9c3b2060ac1ad1b18e1fe4606e78187306a061c4a803cbfec8a048bc8c0193c48cd419720aa0a843d33b0b30b20a3007d4be8fc1788288db1d0e886c17ba01dd5ed583ae0609d8d1fd4029d5141061b09ec01d50c4166000743170418660c7c0bd4fac1f5aa52add06882c1060f40063adec0186c4b10f04dfc0029cc4c163c0618cf3a20edb7580418d3066e0eac026151816a009843080418642732b306088e9c32e592013340658c3fadd60115af6dcf486c10618da57a3a27fb6281c882132e8e811c032e14810a20a107907200e972dfb4ac1b73ed2b043fb2120184cb73a040060f5b91b82e8fb4ac1ba3d21b05ac8073e065ed1fc029d50c1060d4991200fecb004a8c1873060d8d060e1afcc52ddba54390481397e94b27ed7b565edb3a04444036e8c41dcba329056f4bd4aec7c00060cc3b6e5a0122c)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x403255101062a727b6168122822b07701fb81a2328beb6a10ca410ba8538042610c6012252e556d2730cb95380469c05ff7371ee769d2810af0cb95180418ea00954110400098540041873656a2e769d6812e65f9a84d21b04da007e1067d81e418f477b0cba7580590c40755895f6141f0d90eb0bb13e0186f01efc19f40ac1340fa0cba8380432ea12011a5b2e968100c96440432590e010c94318054fc00e1dba54290402a14c4100a854104186e060d15ed4f49e40060f41a280638cbc89a51a0b8c18712e4660061845dc186b4642b10639d0d0036c84c136b7292a90bf0af063902edda41972060d88854ed8b42590c6011802550c41275061e15dc9c9abdaac8bc4b1fd9fc88b994e9cac1653ba2b0588480ea0fb65ba73a0458c0065b018625712e4062f0bac2e42a4cac196e0cb954805fcdfd41a2d064062f42d018bf76655eb019e14cab891b700dba710439b6e9cca41ba7d21b057c56fc32ea1a01864a71b05894fd4c32b1f9268595b653218e811fb863b21b040062ddcf8d060ece883b6e1a01188a08ed394ba73a057aa9cf486c10cb854806e369d68101df819b336c2b95b40ba86480432e192015facbeda8a040062a4ae018ad7340a60760c40ba85480405ec0b213f7a800182e0658828c1cc18a807f72d062a818a62b5064ea152c86c1854d21b04ac03b6e1601131 0x10ed2c232b0ccb41ab401da81974235068c50c01a6b766001aa7363241938064f84fc4bc19667ed06588dc57f4192a064a1d11b85bec18ae26026296ba85a04192fa854329040064fcdb819637ea13c12c197e819276818306a05ba00421020419320649019382e40edc848043b72160114032a148107832e0760e70019bd7ff0e3064f04dc4cc193e7e57e136c36b7bb38196f0eb1202fa0fec81804be82e4032a10811b142500cb86204032a048106890032a5081424068f45876e9c8241ba7d42b06e9fb4ac13f77adba5d21b04cc418bf06c00a9541041b43b018b0062816bd7956a5b94c91700a9733051ba132946810ef067a018e86eb0f82075e523e001a727ae0b6064b4cf04a83e8df0192f126064c5ee0acddd11d0ed92c92b9ea0cb54b818bb32e6aa066e418ab061e47841a7f067a41ad1b818e721ff89068cd68818b9472073084e45cc3ac480cad1c1c1bb063ac8fd8d08e9790e9029818b723700192c33b064c1edc4a43e477fd068c82d5e0760cba818041802c41c81ce1529cec1631062a96fd4ccbf8f9cdfc2a82de532e8e817c3cc48c02a0c44184a531a048dd6f8066b1313f97bd0019253341220f23740cb94380418e0465062f82b419260fd064a1ebdfd41a2a5d19d513016a0b20f73220b1b94d21b06e7b612812cde460ba84380610f486c1062b08c994655b7) (cond (Nat.blt j 15) 0x1060854cb3b046ab2cfb4ac100dcb3304688182c73c476060f02840064a81af506d065066b86ac19b007517206b8802d4c8412b5301a7b06ac4ef8cd4cdcfd0a85373838dd9a060b15b159215328ac12ed063f83fa152017a2065ad3c03fa592011548d5e403fae941476fea2109072dfa8ac1036e884241fba210904f42d73196ed75a052b80063f818ec0616419a217f066909d81b87b4336b3d0065f98ccdb54cd5b471bc00ba21305e811a0182e17d0018ea1819a27cd397066801afb0608dea56b4180197e065f18c419c9d05f4032e05011ea77616300b82110418f01bc854cb2b046dc0372c8c146377b178060a4006b84197d6882523ac06198197b06bb402150901065b0192a06be5006984193619ff5e8d5eda62b36506126e17706af9d955dc1a68069f86d519d5a46d1186172e9281dba52190690ac42c10edba7805fac0063c4192506bd0b068f019310659c1ae7065dd400fecb40403b72c8128197333c2001d084c133d063c86649985bcf13656f56b1afba4210907690842417ef473cb7da4b04032e88c143b53d0018e9063f401d08441063b01abe33533706bac0150c941068c81927064f4a00fecb6053c519dee7f5084241db42109051854e54bc3ecca90d4032e1101cb7fd4b0402e1d04100de01966065dc8e01a34066b50cc1a6e5634e9ca7ed4b05ec80062f81964 0x538403b61901064ac2f82b02b72f69d68106984a95685ffc19a8061a41fc9f5bf403b6e14173ba21a0552e88681063a832d50e0106bf19d5585c843b65520100dcb7105976dce8195db73a0466af3aa0c95318065b29d681c9da75a043b725a010019313ccd019f34220b007e4623a832594cb73a054d43b7252011afc9da76a048d8192800197706aac193b065b419b32c19ef3fe0ac07a43e07b067b4029d0d4174a210a046806949cffac842410619ce84bf8bf29d2c86c152e0dba758052e46a0fc88c0f901922c9da86a043f72520100cb942045a1c805ac5ba0ee886811356e3001b2a063b41a4f985e9db055667640658c23a54707e4060918985f419b90019a6063b019201b006876d111cc3fddad8b4029d40c10a007806e00c8655051dd29cbddfd46e019322254fd4ad00193b62a363067841f81b01b41d819bf2b31bc0ab783065ed3e93c06c802e8c8c13d04a5060eddac2c0186b001b240649c18e706c8c18fb0633ae07c074066f46e81aab00b84210419be3ed36436606294ac02a028c6816dc5cc89cefc1a41a9eacf5ff621064f819683a90601fa008653704180a065a69d0c4241064a21add0e8187edc4a0772dd0a414a40818641b347e1bc1f64f61be01ca5fd40372d041431b20b061b2d0e8100192e157d41934071069066c86bc19b407917606b98644a997f4cd9f)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x11fa96cb75a054f8ac40372dcc106dc1eac9d802e9c8c100ca856045f9db432950e011a2063c80066c819f2743d21b042843b69d601068cb69d0c24106ca819b1066cc39c1a634724b8a86d74b050fc33bb165665529cac11000fd0eb069811bc32a14e011657a026a532063d800e2068f83ec3a43a8baa576dd28195ba74a06552dcac12677601a506399e800064bc1b7f0be43b7b9066e0bb968569c19a6067f96ec18a3069ec1d81a3a4692b7601839061e4192906d81d84afd3e4706c181a2e0678001d0404157a0643018b006606794194d903255060142395da74a05aa83b654e0100197306de82e50d9ed16895f019b32e9068d519135b6060d01874071064901b3b73c4f40ed8648041994064f81a752b9066f16c4187d3750b3068c8a6ad1c19fc065b0a941945cc1b453e994ca73a069cec86c10dba7480493806e72b63e265da73a0400648c1a2e43d2ab573502b5a9c19b606a2ae643b659201695c1933f6e42b35e5769ce81001b70069b0ac02bd0b1ea819770670aa068ac19f9065fccad606299862c5d9e832550e010019670654f8178068a43982d02d4dab2f69da81064eadb69d6810edb6480419ae06b890d51d41a24066c95ac5b04d47e49b25ae9d281067b4193d165276586b48e5e2ab73e3353ba1ac1a90018f9068910cc03b6a141063c81b2972a00dba7305e 0x12e32217fc0658818f47bc0bf54f9d1b0fa2532a0e81001bfa07c063f84e52d81834068ccda41c270073203058858c45c57d41a6e067781a3e47f4760032100043a0206ee43005bc4f41ab24e10668d6946b41967003b41b81a395f247cda73109041a3a06ac12fc5b44ed3fd7d47d81a6a13c1651803f2e8c12bb00feba704bd256e9ce817e823b0b723a522c9ea85a04ed8006681fb01903294c6015eb0065314051d01a330c65318041aa84b73255ed0ae069881a300e416566b1ba00ba72105200ba87105eec75e906990517db85432905222b2327eac9eb85a04192f0ae06385ea5cc6c82c10ac00496c854a04422e4fc00197506a812bcbf41d040688032a152016baba8532904f4f97a322b064a46d09e0017428032590810c96418043fb192010065410071bae16811f400196c06ef03d8a6f00fb4787f6067d4cac1b335be063802cc1a774a61341224e61232f472e3a742c3a95ba065e88d41ad5a8af41b7d7b82a3feba72904e1018f12e7069c9cbc1a3c0c96408044da5b2a168101ed018bc72a5f01b2c83d21b05abc032a0d8196db75a04328c4201774063e9ed08e53a859c7bc00658c1bb30f246f7ed067b0c896bd55b55bb066e818b70aa0ed069b91f44ac3e52f43e8bad2811fc1a3c067e819be36e3793a30a3063a50e5d0ec86c166e6aa6e0066cc5d58207e8032a5881) (cond (Nat.blt j 19) 0x4bf47803b72e601065ad29128c0081b240027ff001c32066c81aed06bad3fc6a85e06885e45c53b85b04a4d06bf86c4efc3b7206012e706ee8d946d56e46dc1bb81b606fd0186706fb96ec19314afca7eb2b04a2f706ddd6c09065984802069ac1a3b76a7a0726764062812fd6d87c86f58a8288ab01ba506a95fc019762b52e51e41e53fb7a2001c2f281afb06ee01bf212606ba8ef16dd98d3f12b48065951d069c5d45d85fc1ae82e51b45b92f65af1ae1b316e4eb061949069a01bb606fb19941b255b31af06dfa153086c1ba854290402a150c106aec8883b6ea2010648dfadd06c82c10ec86cb74a040070a0306bd01ae31a71ac1674e40ff3b55b0060f802a1d041068b96ac5841ab877d3e2061dc1aa806ac06e40068ec19fd0fd1604a81654f34f2081b361205ae57c060b81d8fd90812a96d01a6106f9dba9290193c001c251644e1060fc1a3e63d661064a44fc1ae04ef4a037406df029cc06dc81b7006aa01a66068d019f806794cc5dd5ba5ce52b93a064234727773f04754261418210c70ca863804fc109ca23e23f015ee18e886c153222923d005e459c1abc4eb066b4dd08d819bb003dc1e01a6322c06aed3a93b57e83b6a1a01090a109c19ee069c93a018a5017e01a6106dd41ab91761641654e806efdfe832a192014e40b83242370678819ea23865b873a047ec1bb7 0x41ca306f881c97071d41c6706c941aaf432067881abf507918a83066a1f8019a4dcb720904196f62b06f5b177f3019bb51bddbcc1991f54e8006f801c58a14067b01aad071cc1c6506c8d0c019be7b600431060515302630628ced41abc7bb3803219141258a018660619018418f05b467a864a73b041af43ff06be11b37210ca417f006b8c496b854a043ae15201535063032e14ca4185ba73a04188d800070c01ab37b200c7321041aa27730649c19af06bc00328c9c1864ca3b040071cc1bb20621c1c65070dc1af5069fd08819b206eb81aaf106d050c1b6a5fc062d1dc09066b15b9ba1b9048d1ba5b71d681001c7106006106ec0026151010098640057dbfb2dca41066e41a7a071801c3206bc0ff419ab7a30ec85480419ac06ea01c6106aa5ea06b8182c062b0e062f97d818b0062b9da8036a1d4100fa8750419a46bc466115a0f52360da4bebfda7a055be5badd68117a018066857bcb8edfb28a8100feca5045e435755795b7da5ea2b040508253f05d5196ec75a04d87b3f69e81fda21090400699107ff0618cdd41c32070901b7b3a437763b5e906a901ab6feca729055d03b2a12010eb964804400feb9404816d4ad7af4aa1f296eca5a0418b4001c2c06ff978dffc35e533c150d7aff72281061880070a81bfc06dccc801bc3b72e201060a16d83ae1920101fd0197847a261)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41bb5060adee5d9ee9f28ac128183c06191ef8b071ecc341868dbec86a0436e5520106adc642eb9ca75a059d4372d92010dcb96804372e1a013e9736070ccedd1a00073981ba90b50b6341e9c851d019b306da019797b1060f400000fc106c841bac00cba1305ed4372dd601071c6c87282c10edb2180418787fc073c41cb300a832106e8f28ac10ec8648041bf906ba87fc18ff065bc1d3b2fe9ec106cdd6da192e8ec1069943b2e1a0172a001cba06fe42a41cac071f81bf506bd9fd41b81ae606cf01ac7ed1a419f91876f1663063fc18fb7b706400ba875041bc19f206b5b472a1694b4636071b4035cc84100db72704036cc80112373d1ed1eb5bf1e7001826067a819b663e001ca6071e01b3606b8118c2112001aef7aa3bf6c84241067dc0069d41cb1072c81bf00a00a106af41ca3071d41b33460067b9f992062561274065067c018b43e606fb01aed7ec1f256e0087541041c6e071b0398490036dc901071d41c370eb874805cb4edc363706e941873063941c018ff066bc18ed5e3090450bc1b28166495a01d807c1b80072b01beb07b060067ac1ae87e706ae1d1ed063bc18ed7a9064f560615eb067941b247802e190817247206fc1622e84a60b6521806db71d6810ecb9480558018670fb9648041ad6b96d819db900072981ae21e7064f5cb4036e9d411bb00ba75205e840 0x106de81b2a0629d5a16942b652e14e81004843981b3e0065431053fc1ba7062916bc1b77003fc1b6c061ac1dc30639d2f819a506ed81d22073d03915063cc1881bb20610629c1f8f06cf01865060073071ac1cb8241cee063c41a77064c420b372b4fe06e9818a35ae06dd800ff1323351c19283c1d400fd0fc06006ec1f062941f01b3a0618c1d5e071074801cf2071a41b6a061a43880329c9417a606ecd3201b73062813ed5f9cb1c186dc2c02001bef0c1a01bf1badcb8a041943003e81cb2073a12e07d891fe063ac1923069c4192b33000ba86204906f003dc3e01cb0073981b640618c2f05252d8d1ff69cc241063a01a6e32b2f56b21c1b400f50f6301cae073901b6206185dfc1b6a06eb01d3677d06ea17061f42e803214d4134029cc1411d3c20f288681112c5d83236dd6810e20638c1a693262f06adecbfdab0419c006f8dc067b41be76ae9f282c16aa001be1ba73109044a9aa32369d681592a98001c3a0ea06cdc183677406cfc1b273018302c2bce42476a24186e06d8614f28ac185ca73a041b6f06db7e9cc42416f595b873a0723e9d68106bb03ee55201b9fc86a04006bb43853c1385591bc8cc03b25920106b1b94f006ba00067d8182e47f066f807bb26a0668c0070b81bb20be581ce1072cc1b2b060a828c1afb06dc40261508172972547c2819bb0668418a5) (cond (Nat.blt j 23) 0x1073dc1a60071e8025d0c0100984300401d0c9c10074203041c2556a066e0b065d8206ac818f053306ff58c40447b47076a81bba06ee032950601b96c85b055a002a151c10b964180610e886c177206eec1bed2f000b06da858188418e300a86550558d6941cbb06dfc1b674ed062986e80190c50107f76f004f84fc1c7206bf138d7b01ba706ca03b2a520100eba8504193677477263f419720a07fb08424106a881bfbb87c21b04182f061d5afc1b2b002072e400729c1b7e06d804dc1ec1ba406dd03f01b290628c707294ba81e41c35065957957ac187d069b419bd5d5c53add9c1bbc0eca648041b265e56f60086533041bac561062e4196f065ad6dc2e994e0194a653a06ebb21a8106bf00075881b26131070944c81b7e061f41b6e0b32a3071f42a42941d01c8c0669c19a50668c1a2d060fc19f30f70f806fe81bbc06ee98f42c01a7b7bb7b77610964218047c484ef07d068b8192000dcb22041f81fc3bc2901b36b9dc86a043062c188e192c86c10a47ad0036e1ce013796350edb94804012a069cdddda9419f50fa27066d7b9864ba2b05907f7a80ac376ebfda8a055f4012612507e06707a074a41cfb064e81b73061c83ac1b6306ee41a018ae061b0a063b9395c066b01b7b2118067360660819a8164364101941a6e0bd73c004944990fc2e43b2a1a010f7747f2e329d681 0x153406206fb819b5539721a0401b91ba077ac1da206eb86e01c6006c941b23060ac1aad06d667feca209041d73076b46aca0788018fe1da98031508410688c1881bf006c5af437066959bd0e54e6086810fe0ec9538042e550e0195ca74a0401b3071bc1c2d00a420304cd01865ecafd4b0401af1ae07906a8c18c1dfb070a01c2a7e1dc854390402150cc10ec954804198032e59c106020a95bdd2b37254ca416745a9b9ca85a04192d0b9531804006fb81c469c6a01a7b63b6ca06e803a01d26074901bfa06fa01bae5b3667062d41927063b6e7b21a815380eb9548052983803b2d9201070a45101d3f0640eca858041d781a117600dcb650438470649988401a1066bd8bd4d41b001a00c1b790e1072f019b6141b57fc1bc192406da98881b8017f068941a734c03b2190106ddc2fc182c06691317c441c2706ed5006ba09066b18b01b3c11cf81cfb06f841bbf00543210418fd0638d4bd7fd4c419210685fc072e77194ca41001945ec1d68076a01cbb06bec3b2a5a017c19be760065f0966506fd55f002550841b9ec85a0402e54881001da8060176201a6a581be906f9de915e402a1514132306fb940ec84380403721141dc42109041bed660574066f83b214e0106eaa14e886c1568628001a63071f41c36063dd4e819fd070918e0016e6003b720c1065cc5ac3b72da01067c81cf5))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1069d1fc9bd81ca33ab3a4063c018bc0660790089c1df10f1061d42ec1e6000c7421042fc1ce3082ec2c58a47ddbc048000ef078f82f81ce2070f81bb5771cb9da7b05bbb69d0ca4107bb9ca74a041f83ae50e01060cd0e5c8281072ec0078c41c340e91ff539061cc2cc1d2d5f2078f81ca207280196b065a41ca6076901ce0071c81c70076c52881c819e306786dbb21681071a43ad906015ed06ce7720c8241071edfb026e57ba1fa0688801fc06eac19b72c3ae58601066d2e5f28ec10ae06cdc1931064aedb29d28107ffeca7390401f653006ba81a7c07808197e5e1072aded00072881bad0619c4d8306cfc1bc18237b3071f0511d081827071b9b072c81c700ae3784fd6418bd07c4ded550688db81cec0072842f87d001d880417b10b96208043b2e5a017ff071e01ba906f8c60aa068f41cae070a97cc28427b1067fc1bc18c2897a5aa401f00ba06f801b7007706082ebb2168100ca95505dc81c79068f17a02e950e01001be1077f81db61ed0097541041cf9069e4183d073edae41e2400c74240425d086010b95428040361d14136a4ef00fd84507b1ff52c1062b6e7b1d6810eca75805ab83074a41b630e0ebafd8b0419f006da807a196a742a0419eeca7fd4b07aff2a281001971065cd4e5d0a8106fbc0077b42946ec1aaf6a95bd0689c1ac1bf45b367306c6419e977b 0x4c157231004d81c75078bc5c41da2078a41881e25078ecfe81b2c12d2e6366c9db75a07276a1681068f01a7606f885b41a7c009a49a04ce5bb216811a80e9641804ea65b2e16812e92bbe9fc85a052b81b2d7b71e5009901e2e26326512e06ce019aa07a8c8808841d216660f43c1dfd078cc3e08fc18ae062c839c1c3d1a500543170419e72e2662061cc68c25908201308987063c827223f03ad074ac1b2c3a906ee8012b00cba26041e23165075d81dfd592ccae81a72073d59c01bb867306da81b2a068b18f2c8681854b20b071b6e168114023d077fc5841d7216ddcba319041a650618caf81cf066b0678d9b88b18f2886810eb0edc638071b6a1681004801bb31ae3b5130001c7d073948d83fc4801b2a6ea0b9070bc5dd5c01bb2601abc061077e44ec18b617b141db5076cc1ceb071e41c77070f59882c001d50041066f419b5065ec2c01e7006cdd79c2c54d85c02c81cbab65ca2b0594f28ac1628066dc5c9ad41da112b6fd003f08c88c41bea077bc8077d44dc18a006c9818607f0072e41897f418b006df8b079ac1c6b0eb073bd8d038870bb141864065e029c29254f28ac106bf42e54c2010a9774da853090419b3075f45b8022d0729c1ed89a55328ac16e5079078017dc1de900ca825041dee13006eec88003ae59016f5b97ca2b041839070901cb40c0078e88a4187a) (cond (Nat.blt j 27) 0x106cd01ba6076d81d3106af05c04fc1cb5243f725a010c18e933e77300b753504c9401a3074b81e62075b9ce2152882c1079a17294acc8c1df40edc64805ad04dd932a0e81a83b21b0402b4070d84dc1cad1f50ec8618041821a86b21b045c96db5b040372594172fc65db3b0402ad2af072cc3b258201061b65a9c828106ae89fc6a402ab2aa12e07290b1ce8ce9457632f6931a20b07276dce810ec93180402a6953a21b0419b00f27002a516f128071f87981d3a7246b5068068a5ae01a58f29c68106c00a8ca901cf81e407af04f01d6006e078f01e72063b418f1126071f01e661a82499c565cb73a0418b065ca73a041bc1cf4075a0206fe5ff41b6b33d001cf507afd24b5066b8dc11fcff8016927f27e06a1e007ae04e01d3c141e621a46a100ec854044b81cb7063a018ec06dc84c91074e41cf70ec5438059a99d5cd45377243a419bd065ac197d06f94f00edb25041bf4005941bf70ecb85804fe168c0279163078b59ec1cba483a590e0106db01d33665073c65b29d2814ae9d0c2414f657f7f23bd001e2e00dc95504406fb01b3e0698214ec86c1c9db85a040071e81e341760769c1aa30d3c448b1769d281131069905cc02703b6260063fc680026e13826d26f073d46bc1ead2a8074ad9c190789c1e3d062e048818a00e378b6ed2b37260e9531804aa02073e0187d 0x11b50ec3fb2240b800eda83040079f01d606b1069fc0076b41d2f1e8072f01b2c23f7ed30d281db3075c41d257f2141bf20e907c06a981c687be00ba852055c0290032e89c1ecb210904e001dee1e42fa07ab8192c17517617d073cc8edae47b499c1bf806ef81ae2077c8032e80c1067d6152e82c1068f0372e1601631065dd7e08c85d01d7c0e40e50db653805bac8f01a7a1ed778564001d262f41bf23607cd0cbc1a730043200041db1064908d001d90c410087435041ea636cfa8542905ff4ec8306f43196dc85a0401b92ef47d076e01ab7070e5ab9ebc5881f320a80a9001d352ee1b8073dc6882e4ba4032e198107a981be17a100edc81045bc1ce522d079a41d3f074b5be01a6e7ac535069b01a327e11ad67e1830b53b7081afe1ef001e6822c074b01a6b67d079a81cbd077fdc945ac1d7016c00bac1e2600dcb67045a4ec41dfd53b06beffb2e8a4153b001ab106acd4e42ac032d90814001af2e5073c01d3a075f1b9c5d42c01e7e07ad0192f06b945e41df5168072f88981dbf073c81c71070f4193b061876fb2168106fb81bae06906ac01ab606ce88a73b20b041c2b066c41da2a71b20b058140214c4c1172067adb53400b7655071b6dd68114b060fc9362078f01d20068fd9c4a13f00af81cf3077b81934064a01c3606fa002e880c10a8079d81eac07bf002dcc841)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41f7d068b0192c4e8067dbb2ff52c1072fcae98f018ff001f7422c36236336112d079d01d2006dc0a8c183076406eb87c81d7b73a7fa1f30663bc5b50e906107b1ae87ba21a041aa1001da707dc81c347f47f672d07df41d79060b81bac001da607dc41c337f32640bd06eac4e0182d7f507df00077ac1e3233d33e228077e41de527f16c07989bf4aac1c3c06cb81b2606bd81e36067a92f0bf819f80d9620804ab1336e771d681953ba2b0469c4581db647b66412f0650d954380419bad9ec85a0418f76a52a31b11c1a40078b01f2107c881eff06ba819ec06bc01b202a51a2133301db300a84240514c18f90618c19b16a30ed87380442a0063d25add0a810678f2dfe92c1061a00078e6e5b28ec1066c97c88a0183c001de0078941ef8077b0706b8c1af927e076e018200dcb958042e54820117c066b418fb1c60dc95380403210841539842a040075c81f3d06fbc1a277bf06bcdf85be01f6807591fe419af001f3c06bc81c28141a7c07695fe03f419ae0758c0075c01bed06895ef41abb066f41af10709c3f43e6572a128107d941da37befa4210905087282c100fa8450418e7060c657710a813bc007b4c88c901df7264141eb3076a81dae073841b3107bd819354b106f945e12c0df4684994bd81a6972206a9c26e227006bac9b43cc9ac5f00074acc8878c1ce006cc003b2a001 0x41fbd17d00eca750721b692c14fe069ab21b712c123007dd01bafba7c42b04032a6141063943ae9d6016b1420061a7aebf52c11bd068f41d2300426532f0030769129c0081ebc001e6d37937a2c1e73079bc1cf1073d41a292e66b373807cc81c6d0678c1f680718ccf53902078b81dec076f01b2106b942d41bff001e6c378379377281e72073d1ac81f3107d9ccf01cf0079b8b95cdc19e2071881cfa064e04065b0376306bc25ac842813fa0eb00dd8ddc1e6a201e70068981cee079b0b8dcd419e0071813841cf26b007cbc1f6533a0fb067a01cbe0b20618c1df100dd41e691c1e6b2e2734067a41e6f068941ced0ec8608041bec00edb350402e8c841068c01cae86a320a0436ea1a01001da407e841e63201ef40dcb8af01c6d06cdc1b270799c19f9077b0b89d881abb077d81e30077881f2163b5f22b9065c4196d076e81dee73f832ca0b04036d07dfc1da223736e182ec28819e113806fcc196576006ae41df4078b81de007bfd7c01b2f076e1cf41ca900eda35044074a89bc1aa0fda3209076e8c8241065b98b89ec3c40154c41ce5001df72322a9060dc5dba8549041b7900dba83041eb407988aa04c4032ea141073a4192507698183906aac1ec03643652a5074881f3707cd41b7206707bd01deb066062077fc1dbd1c7e019b612f33f185072b83078841dbf1fd66c4e7) (cond (Nat.blt j 31) 0x400ea32e57f003ac1a63003a0cb215328ec10039a172d0e810039a1b290e8100c99c8003250ad5ff002a01aa2003841ab5002fa14f2cac1002f81ab8002ecbfd5d400bb963ca2b0400b836a002e618f10ac10028614e90ac1002cc1b27002c610b286c100bcc1ec18f1001ecbcc18e9001e8ae4007706ce400ae06dd800aa842ca0b0404243e7001c01bf8001bdbe80421fecb4290402e8cb854290403fdfecb32904006b072d8007f2e3c8543290402e10695a500fdffb2c864100fd7fb2c824100fcc8ec07c1d2300fc7fb2c424100fb403b2e5410018c0372e401001880372e14101b3af001b9988006e57d001dba66701600a8533040077dc021d4c41001de94f100d2e4001fa700ca52704028029d0841001fec062a0007fa80214c90100600a5213040077f01869001ea832100707ea00181fb9006610cc01986f60055c196500407b8800c1f68004063d800c1ea900207ab80272449cc1fbb3c1ef907dccea81cbf067ec1be306d9c525eac1ca37b5060fc1e30079981e2477c060e09894b14b48e01c2f0098532041fe11bf1e4068e81dbb1a1181981f69074901cf20c1ebc065a0032ea1c122e068d41b3d1b4001f7026f27038c3a7075b0d067e01ca006f80183c7a8078854a721b6d2c1529068dc18c1d21072f41eb306d8c1e2c070cdec41cbb079888f86f0784dd03a588201 (cond (Nat.blt j 32) 0x468c1fa50a81b51a846d070845c5c063001ff00e7443a01be22c28231c5241b2c201a81ac1e660f4074f81b7406ce039419b676c081daa071f01bfa17170007fbc3981b2b0798c1dc1f26781928065d83ae58e01701df71fe92c107db868c00e20bb07fb038c1c70077c8b381f6d079803ae18e016e3077075f4e0f35000e206ef050e00b907fa83843c01bb607bf42071b84301e3e6e206cd0d4c000ca325041cc1881f2b001efa0e406ee41c6b58196e541cff076c41841881f2a064ec1efc06daddd41ce5066001fe60bd0a2ec1eed07aec39c307a0797aa72207d8cd801efd07bedc9c1b82b01841db00b107cb41de0581ab2061c8196dcb873290530789c007ae428b70a2e41fe40bb101e380c1b01f3d07bedd0a842c107b074075f41de1491065a80071981d6c450065a40075cc1afd0779c1f66061a82941f38002d82bc1fe00b73be4c3a0283d070a82b01ecf00edcb60419662a26b7341d41e3306ca48334cb87429041f3707b941eb307d0eb85380420778c1f62061982841f34001c01c41f39136e1cca41b87ca3b041866076d000a50a2d01aa3073dc192d6c186d07bb800bb0a2b428b107bbee1f712c1064a4c8800e613b003a039c58400f80be060c000e74680039819ae0038c19b3003d01a20003cc1a23003c81a2400cc83c61b2e9281003bccc21b29d281003b41a61 0x400840c1e2f0041c1d40102bc0102e80141f2200407c8c00c1f3200207dcc0482001a7a0a2a43078e02e81c81be80e107807907d8c1f3506de02f4207ccc19740a507d0e95f4010069e428a8081e370b907106f9c3801dc1f62075ac9141e2506fac1be50727ee0a246843b078c40204078901ca23c212207cc41bea0717ed07f882e81d684b80668c01c1ca1383d824b706494196207d801d63006081e220b1341a760ef0b806d7eb06fb9dd9e901f41f3f065c1efc1f310aa7a607cb5ea1f89ea5ea8014c069d428a40a4941f7e0be065bc4078cc307dc03d02c01d610769419600fdcb98043b5eec1ade900281a730a2882078c43071f41c3f3f7076ac1bb9070bd2c05001f7b0b206a070b02fc1f01f4196a07db42a01c2a0e5008069c43d41f81b3306a06806fa4f07db01c2d192b84065a429c1bb900ba1030772e842410e2078b400f206706f98c0f806de01f01f2b06a62ca742109058a81b7106762c62d06506da400f006506f90a0f606ce81f670ed07a07dac1f290a3e0010c81c1083c019360e20fa076ac1c7d))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
    have v1932 : CC8.value h 1932 = h 7 8 12 := CC8.value_turn h 7 8 12
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v291, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v1691]
      cases h 13 14 15 <;> cases h 6 9 11 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1932]
      cases h 7 8 12 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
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
