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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,true)],[(3567,false),(1691,false)],[(3567,false)],[(1932,false)],[(2765,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10000002fc100fed870400bb00dca840404c032e61c101100ca98704048032e5dc101000ca9770400e500fc8750400e300dc8750400e100dc8730400bf00ca8770400bd00ca87204007e0bb00c9872040082bc007b0b800c987004006400ba96604006200ba96404006000ba9620403402e6180100b00a98600402c02a5d801002d40361d901002cc02a1d901002c402a1d801002bc19c0261d901002b41940261d88100900a9850040240325d401002bc0321d401002b402a1d481002adb00987540400a9640261d4810000001bc100ba94204007100c8745040480261d181002b402595101002ac02595081002a4025950010029c021950010029401d950010018c0321cd41001840321ccc100000007c1009873404007c006543604007a0065434040078006543204000000df040372890100f00dc823040340372084100b00ca8270403003b1c94100a00c972704007300d872504007100d872104006f140321c94100240006c00000cf040321c8c1001a402e1c8c10019c02a1c9410019402a1c8c100300a7621040061000000f04021d890100600c752104010029d48410021406400001fc1008752404058021d484101400874240402001950901010008732404038021cc84100000017c1006541204024021c84c100800a321204018010c84010040032102040000009f04000023c1 (cond (Nat.blt j 2) 0x1006dc2ea552010021e3008e47a4261d5201009903b595201009883b195201009803ad95201008f836d95201008f02e995201008e82e595201008e02a595201008d85cc26195201008d07fc21d95201006f8372a0e01006f03729ce01005f02ea58e01007dc6bc261d8e01005e02ea54e01007ec6ac261d4e01006c837290e01005c82ea50e0100694261d0e01004f426190e010059c26150e01007f02d950e01007e825950e01005982ea54a01007a45e4261d4601005882ea50601005d4261d0601004e426150601007b839950601007b035950601007a825950601004d82ea4c601005a4261cc601004842618c601004ac2614c601007801950c601005a837288601004a82ea48601006e8195086010078c2e8c8601007842a0c8601006fc260c8601006f429cc8601006ec25cc8601006e4254c8601006dc194c8601006d4250c8601006cc190c8601005e44a4261d42010049c261d0201003ac261502010068035950201005f825950201003a82ea4c201003f4261cc201003842614c201005d81950c201005d019508201005c819504201005ec24c84201005e41cc84201005dc18c84201005d414c84201005cc10c8420101600fedc70405003fb714101200fedb50404003fb6941003a803f72881003a003b729010039803b72881003900372e94100290032ea48100288032ea401 0x100e9ccf7721c864100e972e1c864100e8f2a1c864100cdf21d08641007c3fb1d42410098ffb71024100987fb70c241008fffb708241008f7fb688241008effb60824100ca3fb1c824100c9bf71c8241002d72a5c824100db4c8ff21c824100dacc87b21c824100da4bff721c824100d9fae1c824100d972e1c824100d8f2a1c824100ca37214824100c9b2a1482410088ffb4c824100bc721cc8241004a31d4c8241007f7fb70424100baf21cc42410048b1d4c4241007dffb48424100b87f208424100aff7208424100cacb8721c8424100aac3b72a601009ac3faea601009a43b6ea6010099c372ea60100a8c3b72a20100a843b729e01009fc3b729a01009f4372a5a01008f43eea5a01008ec3aea5a01008e436ea5a01008dc32ea5a01009cc372a1a01009c43729da0100ab83b61da0100ab036e1da0100aa82ea1da01009a43b729601008a43eea56010089c36ea56010098c372a1601009843729d601007f83b65d601007f07fc2ea5d60100a883fa1d60100a803b61d601009f83ae1d601009f036e1d601009e83aa1d601009e036a1d601009d82ea1d601009d08903a61d601009c88883661d601009c08802e61d601009b87f82a61d601008943b7292010088c372a52010078c3eea5201007843aea5201007f4372a1201007ec3729d201007e437299201006e42ea59201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100e8ffb6ea24100e87fb6e8e4100dfffb594e41009e372194e41009db2a194e41007e72a5d0e410119f721d0e4100dd7fb6e8a4100dcffb6a0a4101180dc7fb71ca4100dbffb6dca4100db7fb69ca41007aff2a5ca410128cda7fb61ca41012850dffb21ca41011fd0d7f721ca41011f50cfb721ca41011eff6e1ca41011e7faa1ca41011dfb6a1ca41011d7f2a1ca41011cf2ea1ca4100cdffb594a41008c3f2194a41008bb72194a41008b3ae194a41008ab2e194a41008a3ea194a410089b2a194a4100ca7fb710a4100c9ffb6d0a4100c97fb610a410068f2a5d0a4100fc7f21d0a4100fbf721d0a41007a3f1d50a410079b71d50a41007932dd50a410078be9d50a410078329d50a4100bcffb70ca4100bc7fb68ca4100bbffb60ca41005b72a5cca4100eeff21cca4100ee7b21cca4100edf721cca41007bbf1d4ca41007b3b1d4ca41007ab71d4ca41007a32dd4ca410079be9d4ca410079329d4ca41006d36194ca41006cb2194ca41006c2a194ca4100e8f21d0ca41005efdd90ca41005e71d90ca41005e35d50ca41005db1d50ca41005d29d50ca4100a9ffb710641004972a5d064100dcf721d0641005b329d50641009fffb708641009f7fb688641009effb608641009e7fb5c864100d9bfb1c864100d93f71c8641003cf2a5c864100eacd87f21c864100ea4cffb21c8641 0x100eca19770ac100ef9d4f70ac100ccea5f60ac1017ad68721f5cac1017a55ff21f50ac10179d5f721f4cac10159d7961f728a810178e1f6e8a81017861f6d0a810169a176d0a81016f6e1f28ac1015c61d328ac1015be1cf28ac100bf6a5f10ac1016d6e1f10ac1016cea1f10ac100e81d4f10ac100caea630cac100bcea5f0cac1016aea1f0cac1014fe1d30cac100da2196e8ac100dd1d4ee8ac10139d8eea4a8100dc1d4e90ac1015fe1e9d0a8100cb950dccac100da9d4f706c1015e61cb706c1014b721f486c100d91d4f486c1015cd4a61cb286c1015c549e1cb106c100ad6a5f086c10148e1d3086c100bf1d53086c1013fe1cf086c100cd9d4f086c101599d30c868100bd1d528c6c100bc9d52886c100cb9d4e886c1014f61ca886c1012d15261c681012c98e61c681012c14e61c681012b90e61c68100bd994dc86c100b8950dc86c100bf94dd08681014b8af591cc8681014b0af151cc8681014a52fe1cb102c10149d2f61cb0c2c1012ee1d3082c100ad1d53082c1012de1cf082c100bb9d4f082c1012ce1c7082c100ba9d4f042c1013e52be1cb042c1012b1cb08428100b91d4e882c100b89d4e842c100a8950dc82c100a81509c82c1009f9505c82c100ae94c5c82c1009e950dc42c1009e1509c42c1009d951cc4281009cd91c84281009c951c8428100aa98dc84281) (cond (Nat.blt j 6) 0x10128767aea28101aa5286e772a281017afb6ff1ec1017a7b7f2de810179fb7f29e8101ad723b71e81019fee3729e8101787b6fddac1016ffb7f29a81016f7b7f21a8101adaeba1da8101ad2e7a1da8101acaeb61da8101ac2e761da81012ba1badd68101ad2e7a1d681012ab21b5d6c1019a65b7296810199d29a1b729681012921b71d68101aaaeb61d68101aa2e761d68101a9aa761d68101a92db61d68101a8a5b61d681011e2e1b1d6c1011daa1b1d6c1011d21ae9d681019ea5ae1d681019e25aa1d681015cfb6ff12c1015c7b6bf12c1015bfb5ff12c1018f721ff12c100ffee63712c100fa6a5f712c10188e1f729281018861b729281017fe57729281017f617729281019bea719528100fc6e63b4ec100eeea5fb4ec1018a721fb4ec100faee6370ec100ed6a5f70ec1010ba19770ec100f96e6368ec1017ae1f728e81017a597728e810179d93728e8100eee636e8e810108a1971cec101082196e8ec100ffa1969cec100e865d29cec1016c99661ce81016c19261ce81016b95261ce81015c992614e8100eaee63b4ac100dd6a5fb4ac1018b578f21fb4ac1018aee1fb4ac1018a6a1fb4ac100e86e63b0ac1016eb71fb0ac10188ee1fb0ac101886a1fb0ac1017fe1fb70a81017f61fb68a8100dd6e6370ac100cfea5f70ac1017dee1f70ac1017d6a1f70ac1016eaa1770ac1 0x1437210a05ed96f0b3af007f89270853d21b05888ab772150a410a63108069b214e8101ea47e400c84001431720b052bd6d0035084c13a65fb007542104062b4344722acd85432904190c4201a6c854a04bbfb214ca415ed018a19a803b720816ac33446c0075201042dc6a50b59c803fb29014ac53272062d5e15b15730605622f42aa2a43684a43b45e5c73d21b06a571cec1a96c73b057e8958b9d30a4310804258c4201a94c73b0693218e810fea9480618f486c1a9ed86a04063c4a166a63a6625d84a34ad3b7ca6532906ebb61a81562018e51f999d8dd8fd4552814a13892b84b9338cd0f0f843e4206f05b35a3349f0ad89d8e9001cc80c109643080652a1ce8195a873a04254c820164a873a04250c42010fba64804ad2ebb71a810965318077194ca41012898b51c98ec70fba86804c9c3ad8a98c87211ceebb722810fec858043fb21a0143632a096520804062746c63562562d00fcba50403fb2d8146c4724742be0be5bd37837ebaedc7a043ee9d601018d7b6ff2ac101bbfaff72a81018c7b7f2a681018bfb6bf62c1018b7b6ff22c1018afb6bf22c1012ed8a7b67f22c10189fb6fea2c1012dd897b67ea2c10188fb7fb2281012c7a7f72281017ffb7f2e281017f7b7f2a281012afa7f2a281017e7b7eea281012aee7b72281012aea7b722810129ee7b6a28101296e7b2a281))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1001822509c93c81f4b919dc1f81dd089162f6275e832422607267107c018e92cc1c13c401c840010710042100041826371018dda952c0447a62b202526060d01c01f5adcc9806363d3b4da403b720c152c0075411051d5dec261042012bcc84d21b04bdea7b212815be6231cbf0c07766536600a249952a403b5c941220549721a0425c842015bafec210906a7b21681a9ed75a06153086c14626210023a70189dae5b8d4981cc2852282c02c55e9291d219c436fa13e3badc85329050ade63a1712b1293d47f4015add498666f43007f4fc6e56b56bd0b20b36e10710f60f4583fae5a01525ae9d681426bafec7a0406716b352007b3045744be06c0d5a08891f82adaf41b5da99e58b42b0d80cd0ef0b146287e094f001ac8b00fec84055988813f81e6ebfb22815714bb0a80e16ba06a4f57783693670750fea868042ea192010ed6a81f3353af2a594e41ca9643904037084c1625864c21b04cac2590420101791aa01808bdf11dc86f401d50c413f41a23642ea4b85f9679417320a0406635f37ba71a95d6e837046a252a1e0f41e66af7d3a93d98f401d4c8411cfdcfc6a5b1d6c16f35b957c0fea968046e42e990e010ea7b616815ba57b1b966e6243452b72774bd1877bc5e244ed405ed63d7b44a2618dc014c80c14630075211046f8f66b6215e328194c4201112e419484201 0x54a0d37a0f80018a76ae6706e000c754305fdc032551c132d00c7535043baa594ca410eb22d061dddc803b6a5817aa7a677d77bca96529053954df2a1cca417a600cb9470519460ee6e84bf00da871043bd0d153846c3b6a16012e153d4fd731c20b04db83b0047176a0eda75805cc43b614e010ba853804ed8ecaa17712c1715e54dc68dbb29cf706c1cb4210907f10842412ee2205a8243ae9ce010aa00feba5042a005716fe6a20ba854804e99390d530064320804ad49d45ed10ed9648047d82965b6dd681060f6e9f70ac13fc0edba880400fea758053fd4fcbc529c183d445c69fb70a81a8edc7a043faa16010a300fea84072a14ca410fe853805ac0ec4cd7f7084241199ccda83872a190e412670fe8648043ae592011ab076ebfdc7a044995c00ca854290617b712816b0dc4210904006b765795a420a30780a26bc477001a9d56876409aed1d830a1018f8aa5fb08dc1f11bcefdad8d959d07edbd14cc1f40068060d9eb5dc58a57e9b57276207e0e747446e2382aa7b1d68166c63a5fb0095321040261508148300edc26054e9549bbc04e352123ba93ed2b054e5c868167607f319720a040060b5d8dfe81801d51949f53f5fbd06ea66c35b00c9213059fcb534236419720a0599aa53b4ac119b959fc01d080c1fd4210904031d0901ec7fd4b0405c1e8025508414c02a54901) (cond (Nat.blt j 10) 0x15b22a272b6ec38f543972b05195ce189ca8d00edb63804ee80060856d403b72101758e16c018f65b8234224fca7219059ed194e061801c4372e1a011f25b466e004c92b569d6b5f882ea1ce010da873804a9c7c58fd8ec3b6a5a01ebafc8b0569ea771d6816ff6e0539210a054e5c82812fc43872b5fab6ec75a06a4b706c10feb63804eac027c963ba2b0569ff2e882411f200491fbc4ec9ec1ad884c6274b73c6dc18e539f801c17fcb7a873e07a42f42b5f75f35b13af14cddc887f4fe45c0bdc2cc291527996ed75a065bb69681062fc8940369d44152e1250a20a347e0a401fadbd1e9109d6b4021d4c417350753744e21deec1d803b6a1010732a985dcb4a0615370ac173eca42109041d01d4e80d881b89d07e97f1807d0ff003e9ac018b37e50f90639c1857dc00000fc15fc36e4bc00c5321053c5912f06312d26f00fea9405ecc03fb29c17003b2a00163a1f41e407e853a42b0598d984bf54873dc2b0614f70ac196ed85a043fa592012bf76453172c1a14e886c100a4213044adcc31d0c42411366e7874dc2b04000da213072e8842415be853ba2b04036e880100edb25043b6e16010edb96804bcc8e406b7340308414150e843fc06776b500c754504a56d52d37f37b0fd76a49d07082c16f56e987dc43a061d370ec1431c20b043b9be00062a1abc50f024195bc4c2ec568 0x1842c10b042e548201060dc5e407b4065ec18bc6e36b96bd6bf062e07a86a128c7b14bc1834066889947b47dc3adea15dd5ef2a1d0a410b9743805c96e5f70ac12395f801cadae4193f062c1da9db0183c060f819ad065a402a608c1653a82b042a084201720643982b0478d7dc1e47c9bd46a421e547b060b006b06b4060cc1837624797f97e10c88cd9d17c92c8ef02ccfb9ed75a04182a0b9530804dd32a54c64173501ce4182f060c41833060d41934064aa5cf60ac1653d82b0506ee963a82b041a81c0edcb9c5e1cc570670065302042d94c201060883b58c2012e600db63204ff45a9d874a05dc50e484281439720a041bd2919980060a019292bf768063fdb94188ebc5c10ad6ecbe54e5d0a81060a56b97e8025d0c01094210805daea5360ac100183c5f0741e59d0196e5e25ec060841823064c17d10e8036a084126f108bdb8d7c4372e160123cfcba2190429c066e0aa00dba230419c0060948abfae886416bd874ba2b0405e322b09adcad4f0c05e222a3f411cd43b658e012bd5e966b4e163596dc75a051c005e37f40d9a598579f2a58ca416bc6721f10018fc7b8060b4fbc01d4c0413f400c721305fb81a16b58bd98c1b8032840c146a47239a9819205e2a73c10b072e9c8641288f25ae9ce810dba738041e07c805b55b97ea7ee192f456b12b11fb66b6653003b6e941)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x5a81cc840628c9fd8f9982a190ca4133f7630ed8648043a0ba80066d018e5199f4be436e592011216fc066e82f59d0af05e4031c8541062a818ac0d8a43947f0b9dfe9d9d4d5294031c40c16e6012a5e8dcf456390b87f86e53634a30018e0062a58b83f5be19c0ae12a08065925aa1d2810ad066d59dc18780b82f31329d0ca4173a636061e5d0e842c10b46e147f76133f0a20ad01dfa5ae9d2810dba748042f04b0a980066a0187a061f0187e0628018fc063e1ef1ec9dfdc85bf5be5c8d7b4d067ac2bd9b59a429d9c599cac5d9dd943b65ca01653972b072ea086412792ac07006f6380bd963dc2b06a4f70ac100ed96404186800953020654f70ac1b6ed95a043ad8c20146700da9250418ca7bb0706807e8063a81876067947f949d494880183e0ba6408055d83b59020111322c643dc2b072990ca4162b6e701f8c19aa6e81f91fb066c489969801c841014f31ab1419bf061a96ec25cc420176c4784743aa7b52271fa4b0061840065cc19740669db94186e066f4526110031484c107a4e81f74ae066b4183f2224f01f85a21a87b30974108051c40066e8186b6e2ca94329048f418e46eb6e56e777a7a406380196b0619818682419b363563146b06f639629627005320705cb9cb1c936ebb62c10a72622754610f11b76215f90a66a33eb335a94dc2b06a77212813d8e610a81 0x61f72d2813f91ed17a4b94f9278ba7c42b058d87b6e9f712c13eb1f501fc1000cb98504372e5a01121772067c418bf061b45c8cf003b6e841fcba7290436e9d6014f15331a44ed854ba2b04372dd601063c818acfcb72090401d08041fa42109065add0281cb7fa4b04008186a2a000273e001a2f067ec192d061a018f20753c9f88f16a569ca8018e0068d8ee46bcaac03150841005420505cf48bc5a188c18ea7632332818e627f060e98ad3e6a1f712c10b3874a21b04c85aaccf5e9c5ce59770ac1974dc2b05eac3658c2010e97438044f5aa43b8be43c1eb65fae8a81cb87429043acc940060f41a8427327557c062d4691cd16c95e818eb068e94b19e0a8c3cea590ca410d96408040067063a1acc47397316b7063f1eb4eac19232e2060d9ad5ccd9d5e97aff722810edc75805aa40067ac1825067f83c819018e367e1898c182b060ccea03a9ad018b577613e0de812f8598ed9c809ea90b042c1062e000e8062cc188e99aa8bc96c82fcdf03a801ae0e9643804de84f56c000679818f77f413472f5a76a7541a297c18b806381840192b7a57a33a300cba8704184bb0182d7ed6ac66c543a82b05df4031d95410eda54804b9ee771da817280edb93806eb71d681badc76a064ee94a817e3a6dc75a043b699201643a82b04a890d48428153ca52dc1b0486ed009578062c419be) (cond (Nat.blt j 14) 0x12d54f3775002994e99891c25771d28114196e064a0031080c123f1eb77295da42a053d50fc3b6a1a01002841aaf06a872a08424132a084d5cb818bb06a013ae55370ac1539821a043b654e01001ed4bddfc1964063f81d48d81934a87fc4b0402ba069ec1a3c064a818bc3b910182d42f1f737fdbeca8a053feca72905b9dffc00668818340767fc1bf7ba66a069e018b5069d105285207782003b6614106095317118c125ae14e811e71ed22887082c14f776136b4e31f0001c8ec9fe03f6e5a011ef63d187907a854f536900197c0703b07e61b9064e418f306a6c8ac19291ee42a793d88a8006f4f95217f563337f00db87307f28842415751e07f50db85380403f29d41cb8542906e171d2c1063b003f1d1412230019730609c19819c6c1ead8ec1a69068a818f806299913a17668810dd5c3fb6b752d56f00fa875046fcdb94a1d29e063a5206196b741a041880065c0a94191ee9fa86b5ea188018a30629c18e17f40ed8618043b618e013418e557a646ed5a86d4a9c7e09ba7ec2b049289f4b001820065b019b90601a94931337b67e662a00dca8005e8d7ec187e0628818bc37d0ed9608043b65860113900986120402618c8131fac6062f95cd21b45631ae2a01f1cba7429061771d28117f86a743a05d0f086c16e500196255617f77a067e418e7061e401d08441062821a9d0681 0x41836274065bc1ab5370267064b44065ac196d0668d6a08f019350674a82bd260681838065d5cb1bd8df03f07ac88584125108018a22682730019fd06bfc1aeb064d12a41af306ad019a2065b81ab6368060bc8e9ab418351ee0d96438041840194c48136d065a819680d96318059061d10bbea14ca4123b3f50b15928c5064a2169d0e81507065bcdd83b55e36e1d0a410b26ef00edb84047c0187a2607b8389c0f26e065840a74310904dc04eb2e9c82410019f206bd0192947c22f060a81aa9065dc196300a874304d065a25ad0868136e6ea5700ee1bd0ab1f31ea2b290c424100cba47061ae90e81cb4310907f2e90a413ed061bc8d61f6d0e817ac064d4032880c1731a20b040063c92850c6882c1061a87dcfa000b97fd22022d0c8c86b08cc006b982e01a252361e73be061b1ee8d8018f30e2b87ca4b04d847f8193a001ae4067881931069e4cd07fdfe9aa99c8196732c063e419332656a84687ba56a2a1064b4833e6ba2ceb818f123400a8745045a91dcd317420a042e54c601ca84209054e610a810019bc063cd1a0c9dfb87e5fd1a919b10d06b41a730658586a20e74623ac4600dba868046ace9c3b6e1a01b8dc75a04322b96ba85a0592770019620ab063b918cc89fa599c6a10bd37af33d67d3a743d06aacc069e402a595410649ee771d68113c0b954380433654e886c1)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4aec1b2006d06324af019ee7a5069d5184afc19ba060ac2f56bc2d81a000610668c4ec196306013c1c1b6f00742130419be06bf81ac18472ba067b1e8c1a7343f065f93cc197a06c8018e1062851ec18292a100d8655045b838a5b61d28100db96205bf13b8bb96a0aae5b6e16812b012e01b065f44d81af90667001d4c4412b4065e13b46089f19b47a8187b0608caac1aa84e30bd019064ac19774ec07000a7541041fd906be0197000ca54504032a1141063d53e52c42e4006594dc54130065cd3a01b1c901801af306784031d4cc1fec532906a5bb16c126b775069950c578c1b2f06ce0290196c54032908815f25419af06b062d02c4c84b9cb983884bfa9ff12c1389e42061b43ecdc042a9010893904816c2e9ff12c1062e50f40063a0036e6141467b85dc4b04182e0eb8538046b9ea75a06e769d681367da7fc4b07aff6a281006cc3ae54e0107d4394bb002066d5bc818a407320ac018223f64ba3b027c07c246c40081861001a2826506884183a0688c0063c83ecb27d065e01abe379270064d81976066b1d8c1a33064e81a7c00c8545056c0193d4b206bf01b25071060f9bb8918029508415bf953a42b04998197b0628019836ea16012ec0ad0fa3efb9da85a049d000f506c8c1a622240c18a93f527343500ca847046a48ecdf81977001b216c3f4197637d001aec063a41b20 (cond (Nat.blt j 17) 0x1064e018018ee063c01b61068bffb10824137200c421306ea3b12c100dc84504ed94ea10a8146800edc23042e94c6012e74fdbaed85a05ce8006e8c5d5706b9018eb067c81b38061e58a423f33fd066c08a8ffc19f814da800783b5581abf063981ae3063a9d991b0bc98a1da018e006cdc1a252c03fb704172f7771cca830819a63c3b03ac1f8be9d8c017206dc83cda883d905be33f001d45c41b6907676514ca1306af018e306b8018e77634692ef53306dc43c9894187506cd01a22066d01a3a067d03dcddccb0021084c100fca81051dc1ba200c8424042f83cc1e85c41c4016d3c1ab8062fc1abc0638dcfd194bad884187106cc019fe06af818e57bf062e419ac06baaa17292c133f337324ca95329041a34067b83c43a8dc4ac8c991cc1a686330610f0064001b85a8c06ae418e05fe73e066a41a6b0e90cc876a150a41321067b0cf803a8168281ab7069a439d6e89ec18be5fc062d018b806acc1b2b067e474623ac47e3aab9ec85a043804065eaa57712c1ca9542904ce819e800e945901b640e56740e8a87c21b0568cdfc016272a32f0edc8580614f086c10019018c4f84fc1b22067c0197e066893dc1bdeac1a7906573363f281b721419e210cc82d03aea1601081a3f4742f03a25b043832b001934062066904f44f018419a04f5731201b700c19e0065f023300b272f067435 0x4193006cac19ff1ea77216812f456913811e8cd80bccc9508ee7b61681006f06f4197f141bf00a306981e9ce07f06ca0192f069065ddd9ccec1975067f12fdddc18f5fc85429049d6e772168113f134067ba56a1d28100197b1b91b7281ec1b24064ac1941973763337065c4192514bb12ec03b6a141772063c1f915e1df09c5bc15804f0dcc2e548601067aaa5710ac101dc4184196f077064941b2006de01a660819e82ea11ff4fe41aed2e9006cc507606480ed1991889ee018625786ae539741a040067e46c9db8307e06dd41a632e753c66833100d874305ed4187f06c62932712a6e926f36c56f001bbe06eac6bdc065a0196a072063f01920068b41b7342e2d0e8a47f76c18031c80c1062a418a7061f52c4025c8481439721a04b801a2e0679aa771d28123b3213b70679cee0c894d8006ee41ba50698861ac06d063ed7065941a2806db90a50d4547a7af063dded41af6063f5cd4ca41963068f1085fad0f50cc19e62797b7067912b4af82061e4c848e94cced88f806ec330319740a06a7710e81067f4006295ed50bc19e200694698f981a2106da50912065801a018f2063d818f8068dc1a29172067c41b32248636853c42b06ebb2168138ca53c42b06ea3712c100ca95504192106798186b37c6bfa93c42b04e8419f5005f8f805fc1a2216b067a81b2bc842109041a67067e4a)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x11802594d014f37a44f04e094b873a0652e98e81a63c21b059a51840464224069ed0dc196e06cf938e9971cec106ac92de56e1ce81064e18f80584987fd18449581d07fb00ec8640419fb4330edcb68041b39060c41b2d5b17e7063f53e419e90eba86805fc938938d3981aad77a4e94eacb6532907aff71a81067e40410ec480442e0edcb9804193806cd0182c7e2471b96c75b04196943d4f300d44f43842b064d81b32060a818f6191bc19ea098a98998a019ec06aa529447740b2069cd0e803deb41a6267706ec4183d73306b891ac1921dc83209057981a7f010d4a301b2f0609d0a0193346c0679c18f30b10b9541805cc0183a62262406a952842a9dc058801f1433067d825948601b9ec86a05fac0141bea1f100406ff00215084100206fed1dc0081a6f002070b400c7a5c8000819fe43c007987a02a81934181ae92fb1419fb0858520a30a44c1a6b3bd0109c79c2a41b32064dc1cc19a1152d9ebd3850ac197d068a8ef403faa141664063901a250a056246906abc1a693ec3ed06fe7a1ff52c1007902981b2f064d01c0197e092cdeb12f90a018fe55bd05a1ad17e818fa0078940a5064bc1a6006aa9dfcb067f872f60c19f66f33e3631061c418b16bb1ad72d439710a057067ec006eec1bbc1e00a314bd0906fd029c1a6400c742105f901ba3069c4ca9fe9df1ea81b0197a 0x49c0186407f06b8c1c20066d960edc868041871065cc186d4bb7e90654e06b34bf4ab001c6906006da41ae17aa381a711c1957996901832062a08668009ac2909b12b89b41a767c19ad06da01bfd381f01a707a10663080d2a5db4a98218190aa168c1829016066009a4288306fecc066ac6281b6607a069b9ac5abc19440625abb9ea86a04186c0099c1c642680a06c1e81a7206fe4a066a4477d06d901abc7a5241e01a6c0688d4b54e01bf20609418a3061b43b6e52017ca8d780a84182c3e9b9ed86a05af4007d07f4a7601af952e063a018e47e206580193abaec76a041a660819ff067f54b14d159ca9818212a5001f418e8067b018e6071981968fca72090419b9066a55ccaa5ffcaa979c0260079070f498459c9881cc599dd81b3d0669019a206ad5df8031cc84106fc42590c60106f00eba850403b6e1815003fae101067dc19ed00ba86204183a6fc06d9c1c3e0edcb8804ed1fdc1875060fdd8d7bf2e9cca413fd864a73b04ee83f6192015bc011dd1e08dc1b84ec1be006fd403b2e001060c99e819366e04727b200ca21304260c42014fc4ec94b863a053de18e886c10609819a894ba83a06a0f086c101506a89dac187506f842004cc18c8b11b81951bc8b970eb9548041a214dc0609c1b67060fc0372e1015bc43f065d8192a30196c0feb868043fae5201baec86a041a2a) (cond (Nat.blt j 21) 0x17b8068e802b146073f873a21b05eb899035e03ff068a802ad4f02af0e62ae3c1b227eb5018f106ea819f1067bc2f81ab2070fc1c320699d6c519067ad067853afb70842410043102061cfb0ac1113f58817f828c1aad1699770ac146e2ec20006bc4aa41c2d06bf5f98f063b01a625ac43f2819b606e9419ec0738c1c3a176575748a73dc2b04fe252e9ce81068e17f91ac18e606aa594e9cac1a65d83b05054c82812e64f664a721a0404e41a706ba81c7e06ab05bd5b81b62060941af67bf2018e5068ed6941cbc068f45063062f41c3f101c3d0678c1c33064c4197177f0f518af1ff5f4f406a907a65dc3b04b8c04e20b80b606ba06941c7c06bd1ef46070f7fb1cca41063881c3a067801cb9070c01841b335681818fe066c9c16c06a855ad4fc18f6063e01a705f0067d81a7942f241a3a065bb2ea0ca410f1831c20b05fe192a0c6814ee002cc2c41b81b77066f81af34159c606cbd5900150c841063c418f3badc86a04c067c01a7b060d996a1ce81538061ad79c1a72653dc2b048065990ac02750ae071c89dc5ecb562281c2006bb81b3a070d41b7206ba9ecd70709d80a607153b061ac19c8062c59c43681b4af9c7377cfc32e9cc24177c62a012d89d4183100edb8205ae16f9b9089d2c01962060e29cf086c100ed864059f01a6b067a19771ce8106242478026e1741750624b1 0x57a89941b65060b92841af506ec41974060d81ba506781d91d8ae76a1a810eb0aa00bb8bc020c3fc1b6306fc41a36320063c9fb09bd2f5d8802ed1261f30e10818e3641b62060ac1c7f0b00fe062ac1a350a1063c54ec3c845e95c02ec1f21250e0601c7e0af0fd070b8c9418ec381b65181ab85b25b61418aadc73109041fdbce1931cec15b70eb86480418672fa0678401ee12312152b071e82aca081ab45ae06df419665b22105b106ae87071f01abe5af06de46066f819b2327061981a2c5b56360ee06ba402e71200bb529071e42a895b006bba5aa1ce8106a8920f706bac2a8ff018e0b9dc86a042fc1ae80dba648041b818705b107f0a107b007a43f03f81c750a6156b01ab500cba67041c7606ae16a41b7354a873a041c232fa06ab495a706dd96ac196506584c801a25dbec76a041ae10e65ad060f819bc067917881a3e002cc794b84b801c212f8069ec1c642c1b347fd071f41923cb8732904fd01a74069c83ae9d6015bf2ee0a6068847183490b9289995529c86811007b97bb2fa54a731a043ae95201013e8ae81c767f6fdc73290403b721812e8069a1ed109d29400a906ca9fcc19f7702067f56991981a35001cb106bf4ad81b297f26c19e27640760719818f02119402a1ccc1068ac51a15a06af064b515260d7941a652fc424864a21b0419a226200acdfbc99ff29cca41))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x16610059ccb84fcd7a607389406a9819306380ed9548059bc36e5520107806e84186a061074c0029cc841feba329041cbc0ed2061255f70c394498385df03bc9fcdce192e8ec100584ca08bc4e4e06a80192a741d2c0743c1cba0eb06df58c01abe0c206389fa90e487b40f207800c9c8b4ca48b84e01b7c2ff430060c41dd289ecdfa50e0022c32863862006ae0bf9eb018304a1008b0197f72f73106ed90da576e8e811257b07760742795fe004f04e89069ec1cb50e606ee03802ad7c0197d004ec1cff565219901a7a06cbc1b97f955c1d2625606ddc1860072d03941ceb066c819f2060803c05d8182a061f81aac6b85752ae0710db864805900b864204aafaff2a281342e81c2db71d68100a873105ca41e02d94c6010b900bec4d088419d7dce401cff07484706bf92e818ebfeba72904e063c01b6f060e01cac0bd12b06bfc1cae070e818fe4ab063b89b82cc1b735f40f02c9d02d45066a82a81d656e9ce8164ba73a042d41ba9197976d94ca415b806bd87004bc4b4bd87f0b063a818ec127063e89a97c0a072a81afb0624b5063982bc3b17c891c9c02c4cbc18f626b070d8193006dac18344a7073e81cfcfeba629041af80729c2e1da5d9c9d992e1ce810f50f0062d83b6d920106e902c2db69d6815bf06bc56cfaff29a81007d8bc04ac484ca418f01418e40639818f4264 0x41bac1b07c700a6532041c276802e995415eb13c00ba865042381c29067d819f872606bf0da96e5ad038d9b13c8006cc41ba8277076841cec5b41656c1ce85e900a7325044e4029d4c4100a5325041b207f22fc07498026190813b606ef14c1bc42f7fb294a41125b69d68100ba752056c4192c53c6a86a26fe52a001b6236b4c029d50c1066f2953086c100ca875041ab06ae0bb67a7e04ba4a7001b25075d41d6106db85e05fcf26c00a8655041bf74b05bc06bd9fa0bcbea190e4153306aada941921065fc19694ea864dc3b041baf0f31819f2068c93944c0aa11842c54943b5906017737777654b65e1a31c20b042072bd3811c59a028c1abe0095a63b306195d06882c1070ac006bf41d6d2631c0294c8c1cba5329056cc1aed2e94ac76d4fe3a66bd96dba5a05bcbf294ca41633ba3dc2b05ea8ab5000cdc8f4ce41bac168061d41b0192d24406bac306ba4212007b06794183f6a34b27bd7f918ab0016f074cc8f0cd85a4206ba059c1ac192c204ec193a069f8193c06eac18740f8065c81a81ce80f976212037f6bc7ae4b9005b8cd48ec1a8192b1c03aea10106ba05944e41938073a19d08074e01ba9061c81ce60f7063e99983e403b6e04100edba304395d873a041be2066ad7f8b0fa3280fb661441931001941ba5061b9f801f8280006406e90186d54e09efc1f52801fc1ae1) (cond (Nat.blt j 25) 0x48fca3209072e8c8241964ba3b05536e8e815316ab0079c0328c841061b61528cac106cd800771e3065ac18eb071e81c3c06d9dd9c7e01afb4e27a7067a41a7b061b41869063bc1bfa5b3062c41bf82240079c78c1da92b20761a03ae06798400965330547bb06cf45b45d13f03f0e8c3bd7c9a954adbb54f01b6706d95d959f07d81af94e00679c1a7b120067b6a5770ec131213a06e801bf5515071dc006da41db907694abc5f46f01b3b337070f18853d45c95074881b2106c8c5303094e93e81b6567a0679419af52c006fcab97acea81c85f05c419e25ef07085ee84e15ad5e9799e6e0233122001b671be2ad076dd7a8ea41c45ec1b39070e97fd306bfc1d2006c845c032819e15ee335081b6353807081ee44dd5a95e5795299afdfac0076881bbd076d8ab05e81c01b38070e57f9206bf81cff06c805bc3ae9da01217481ad300ba860043d436e9da0167d2f84ef00dba810419786731ed00da87705cec193f066f43ec1bb206bbd2d92e01a31069c402590c41067881b7613022a5370ec1241bea071b0a006d4a917846dc1be70681721b900ca7330448059819b75e4070d18b01a21ca73109049a81bf5067814b53b7f61cca4106cdc1b3573567b4b166c06ba52c17841939069ac19bdb9ec75a052c69cf082c12e906dbc02550c41549731a050941c6406f89065cc281001da527b 0x41973071c802fa067a9ea01afa067a0da019726ee36457436e002f48b08b8182307298182706fa41d64075801be706d9c1b6106dac18252ab06be419e7072a9a89bb41a77065c55ccdb4d8c00bc22d08182606fa019b006eb1eb08f41be6527060914a41ca9069d8006dfc2ecfcc19af08e071f8d06e8c4fd5881bab7ab16623c526063c418ef07b52806f9c0077b48a8d071f46c81ba2081a2c1d5dc1c3d008a878c1e2c070fa1529cec10c1b2e2b0c854329041ca463d7ff06cfc4edaf81b6d002d8bc81be00b9641805e94d8819e1001de72230b4225072dc5801c390789c7071dc6b019a806899053d443a590601455371ce810c1c617fa57d071fc1ab8543dc2b04006dd02c019a40c1c7300a9733041b7713353606dfddfc1ab5230064b55a93e81c08f01c30002b81de11fe3e606dd8186871fd021a6535641bb406db81b2e068801ab456b32a374070c429c18ec072c402ea1b70ad1fa1f96c1921072c01c34070c8606cac1b231ec6fb2a565edc3a058c72e594e41627854c32b0489c1b326bc4f6fdc3209041b7b635476070b0006df8b907e07e42a018fc070b41cab06dc167ee7be07684186236c4819b400a873704e067e659770ec1563854dc3b055f81c2800ed854058c03b55060114196dfca8739072a150e41ca8320904ca8cb41c616b07ae536007b0aec7c01b3d6f7)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x41ba8073c5ba4192606ad81a7cb9d874a042e50c6014e60728c3070b8186c543982b041b6b062943841b2707490197f0e2004809bc7077e41ce96e57f00768c1bf206ea819e25b67e006e901bf02ee7e23a656b066d1ce81b3200526e0d84318040103f5f8c01019f0004265068ec00c19f600222353e003e0888b081bea7e86ff06e8003342212640f726626828bbdd9dd948d81b6d06dd41d3006a072e96f81b3307298606985a99f848dc1c2106dfda9ceb99cc183f067f5ca41ce46bc00fdc750418019aafd73109043aa152010729ea175cec1001c3f32f26342a1fc0f2065072d4506dc16e41838072ec1e2c00edcb4041b6b76173f609439541aab0649559c1cbe197e59b97b17d9cd7abf71e8157a96ea75a04006f901c3b07884ca88dc8ec8fc3b81841c3300cba77041a39072c0794506ed4ec419e1068a41a3f4c1833481e27443068d41aa75a6072e81877964a73b057942e179819e476673e06d997d179d9a40070e08ec1be123a0eb32723c4019f7078951060c41cb43af060d43d41c7a066fde060bc1db1098431804029d4d414fe5e2060c41cb66ae14466637633b24197d0ed8548041c7b57085dc73a041aed5b2008d5aac4240066e51e65771ce8106ba96bc0232320234075a14a9aa01cb006f9c1ba173bfa8432906a150ca415776ff06eb436e1520106beb2e14ca41 0x47941a20b043b650601175009543304594dba3a041c33fcba329046fdeb003d1f4ad8830e841b818af064ad8b1eb50c41b6d10036ea1010dba218041c2f5b81bc7a900b14c077fcacd9d818ac629070802881d2f7ba16e06adbea1cca41078b4036e8cc156e0e5873ba2b057d41c2b77d0020675ba00706400da87304014189890010dd81a66003079c40081e72004dde7ca991b81c270609c1c6150187f081ab17715a27f90718cf065b41ba106bf478c18bd074e9aa4013678182606ee819aa074e43072dc206aa01b3a064a019ae672004d4a9419a9074e0182506ee41a21081cb629b841cfa070fd2061f41e2706efc1c250709c18650d6801cf476f1002a46d1a8a844d1c1019a8074dc1cf9060901c3e44187c078981db7070981bbe067d97a9fd0ad99dc1bb8068801c24153ec1aa657f1aea370ec176d181cf2fc8320905af802a11316119c9f99066941d34073d81821076d01c2306eec19f35e77f12b367406ed419fd06cdc5072caa530cac106a887b97dc3b05aec2e5d0601009f55581e3106cdc1b33066841d30067e4025d0481419820a05adc18fb00c32030401294917f9070cc6061c402590cc106eb01bf8079e41aa006a881b6c069f8025cc4810e7761072d01d2a572a94d83b041ca7419320a043992d819a306cac01242742c9cc9d4c7f40769c1bf606eb819e65ba) (cond (Nat.blt j 29) 0x4f8c6982a01c723b8078ad49d7b47fc18ec063b81d6f075cc3932a10ca41001ac690bd42a10b8f9a596e8ec1075b03079c438c8a01d700d964180449c03bd06a0aa0680a52f03f0076d01d260e2066fd2bcfcd2b86f9f9dfdc38d9e81d34063b41a35766002a4ef12e019cbc029071a00a72ef2f10a20a506a3e2070a8fbc1db3071b1b00ba325046b048df958c1fd4a06ee59e14c46a41d22964a21b045d041f764d873a0418e31a3075a9d881d6606cdc2f41a310b896b854a041d2f0be0019ef727075f802e607b80184b9ced828cba8d007432105c9c19ed067ac1d66075881d7c074881a3f16f141c3559936e8e81954a32b041c63483edef5c8f2e1d0e41073e4007aec1f8b848067a41cfe723074f818ad075e0207184f91e941a65068e56981d32073e03e1c840078c41ec5d1c781f1aa10fc18620c1eec00a8321041d30074a81d34068dc3e98a41ae50628402e307ae01e45c956eb2be710f418601419e6073edc801d3b062a81d75062f002a1cd4106b97fb28ca41094f41a7a073cde81bf18983c418a4074c4007616f43a060f5f9d0c18940078ad76110772bf2be062e07c9a881e3a17a064d18d4e06b881c2c7e67b60ae1f41f5074ec1d71071d0a167073c433c3ce1d2e8ec1623070e5eac055607198af533a8075062d81ae67a863300ca985041c691ef064c5ecc7c41d6e 0x10020cce01ba10034890b0103ac3a048400c1db2003303ac7a800cb064ac00c1a47b0008395ae800851e00dff1fd01e3076f06d8000c2a41ae90040769c010d06f0040a60e11200031bb0648400c28dccd1f000c4002071e003240a11c306c9c1b251a84aa060bdfd59b4072f07f18280474207c071d91e01a19f41ae0068a9f98bed9b0fb00086d418a30040bb47f00307700dba860400ba07a0782fe420086f41d6e068941a75074d8fcc4e800b90761b02fd32107a0b43ff14036e9cc1069cc272c06bf41b6b4a2075f1fbc4d1aa000780b72fa3eb071e8ff43069f96fc1d317be06ae01cb2078cc95f507bf54b87ca3b044c000732fc3e9071e036ea120131f0639c1d2e075b04078c065f207be9100b8735072e0c824100f91380bd4be41c82b01c7407af8563900ba727052d41af506d8d1e81d747e712c6a0001c7e)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
