import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,false),(3567,false)],[(564,false)],[(291,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013c094210804013a08421080401380742108040136064210804013405421080401321330c321080401301310b3210804012e12f0a3210804012c12d093210804012a12b083210804012812907321080401261270632108040124125053210804006000fedc404006500fedb504008800189b00edcb40406403b729010018c03f6e501001840372e4c101f00dba950404403b7218100f00edc8404064036e610101700db98204018036a610100400ca984040000003f0402ea600100000013c100edc740400a700b98710401003b6d9410000001fc100edb6304010036e598100000023c100db964040440326184100f00b98650403402e6184100b00a98610406c02e5d941001d00361d941001c80361d841001c002a1d841001b81ac0261d94100f00b98550403402a6144100e00c975104006900d875504006700c875504006500c875304006300c87510400616c0261d541002380798009875304006300c765404006100c76500407c02dd948101d00b76500406c029d95010190097654040280261d14100e008754704030021d51410110076546040000001f040261ccc100000003c1008763704000000af04021d4dc100600765360401001d949810000000bc10076524040300148410100a00521020402001484001006004210204010010840010000002fc100000ef0400c84081 0x1006cc3fb71e01006c43b729e01006ec3f6e5e01006b43b721e01002c032ea1e01006a43b729a01006cc3f6e5a01006943b729601006bc3f6e5601006843b7216010029032ea1601005f43b7196010058032e59601008b83b5d9601005dc3b721201001e832ea1201005fc36e61201004d832e61201005b036a61201005a832a61201005ac3b71d201004b832e5d201004b032e59201001a832e95201004a032e55201007d831d95201007d029d95201004f43fb70e01004ec3b728e01004e43b720e0101c0cba8380400fa0cb98380401300da983804012e0ca983804012f0edc73804012d0edc6380400f00cb96380401290edc5380401bc0c765380401ba0a765380401230edc4380401b607654380400ff0edc828040000005f0432ea0a01003e83b71ca01002f432e58a01006ac31d94a01006a429d94a010069c1d950a01003c03b71c2010068c1d950201003b03b70c201005fc1d94c201005f41d948201005ec1d9442010069431cc42010068c1d8c4201006841d4c4201005fc350c4201005f4210c4201005ec1d0c4201005e836c84201005e032c84201005d832484201005d032084201005c831c84201005c021c84201005b82d884201005b025884201005a821884201005a01d88420100598254842010059021484201005881d4842010058019484201004f831084201) (cond (Nat.blt j 3) 0x101832998643290405bf950ca41014fb543290404bad50ca41010db543290403ae950ca4100cb95432904028cae6150ca41008f6543290401b9950ca41004b65432904000000df065950ca4100ae7fb6d8641003f3eea5864100ad7fb6d464100acfb6d94641003daea59464100b9ae619464100ab7fb6d064100aafb6d90641003baea590641003b2ea55064100cb0c9a61d5064100aea6195064100a87b6d8c64100392ea58c64100ad2e618c641009efb6d4c641002faea54c64100afae614c64100ab26194c641009cffb6c8641002dbeea48641002d2ea5c8641009b7b6d88641002c2ea58864100a82e618864100bacba261d8864100997b6d48641002a2ea54864100aa2e614864100b98b8261d48641009d261948641008efb6d08641001faea50864100ae261d08641009f261508641008cffb6d8241008c7fb6d424100ad8ac2e61d4241008b7fb6d0241008afb6d5024100ac0aaa61d50241008fa6194c24100897fb6c8241001a2ea54824100aa0a8a61d48241008da61948241007f7fb6c424100183eea44241007e7b6d8424101cba951090401f5edb41090401ec0fedca80401ea0fedc980401e80fedc880401e60edca880403c3f6ea201007883b726201007b03f6e6201006ec3faa6201006e43f6a6201006dc3b6a6201006d43f2a62010021a4006c82e832ea6201 0x404be438210a0404bc437210a0404ba546210a0404b8536210a0404b6436210a0404b4435210a0403f7fedb75904043fdca975904043d238eba97590404783f1edb8759040476dca875904047446edc9875904047246cfb9875904047046aeb987590403e7fedb65904022afba9659040228eba9659040462fb987490403bffedb649040222fba9649040220eba96490403b9fedb5490401fceba954904043c436b9875490403b3edb65490401f6ba965490403e6b9865490403adfedb6290401f0eba96290403f21eeba9762904042bdc87629040429ba87629040427424b9876290403a1fedb5290403e91e4ba97529040424dc87529040422da87529040420ba875290403fe3f8b987529040375edb6529040332dcb65290401b6ba965290403a6b98652904036dfedb4290403ecb987429040369edb64290401acba964290403e93e698764290401a8ba954290403e83e2987542904037698654290402e933dfedb3290402e9feda3290402e9feb93290402e9dca83290402e917aba973290402e7dc873290402e53b2d9873290402e33b0b9873290400c99400c998008ed002e23b13ab98753290402e0fb653290402bef9653290402bcb9653290402ba3399865329040066b984329040064b97432904006237d9874329040060fb643290407bad90ca4101cba643290406ae590ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1013b618ea4ac1013b614ea4ac1013960ea5ca810138e0ea58a810138dcea58a81012fe0ea54a81012fdcea54a81012ee0e994a81012edce994a81012de0ea50a81012d60e950a81016a168a1d658ac1016821d258ac1012c55fa1ce58ac10098610e58ac1008fdd0e58ac1008f550e58ac1015da1d254ac10129d5d21ce54ac1008de10e54ac1008d5d0e54ac1015c55ba1da50ac1015c95b21d650ac10148219650ac1011ed5a21ce50ac1011ed3f218e50ac1011ed94e50ac10158a1e594a81011c60e594a81011be0e5d0a81014f21e590a81011ae0e590a81014e21e550a810119e0e550a810119dce194a81014e1d6190a810118dce190a8101185ce150a81014e47c50dd94a8100bbaa52e46c1005f194ee46c100baaa56d86c1005e294ed86c100b9aa4ad86c1005ce58ed46c100b8aa4ad46c1005be58ed06c1005ba94ed06c100af2a4ad06c100aeaa56c86c100ae2a52c86c10059a54ec86c10059194ec86c1013d13ba1d6586c1013b21ce586c1013aa1ca586c1013a21ca546c1004e994e506c1013921ce486c1004d92a214e486c1013b509d9468100a8aa56d82c100a82a4ac42c1013d196c84281012e21ce442c1011f214e442c1011ea14a442c1012ca1e54c281013a92c21e484281013a1ce484281013998e484281013914e484281013890e484281013814e084281 0x1017e70f6a0a81017df0f65ca81017d70f61ca81017cf0f6d8a8100eb50f6d8a81017bf0f658a81017b70f618a81017af0f5d8a81017a70f694a810179f0f654a81017b60f654a810178f0f614a81017870f5d4a81016ff0f594a81016f70f6d0a810178e0f6d0a810178e9cf2cac1017861cf2cac100dc5d0f2cac10179ddb2e4a81017956d68f2e4a810178d6e5cf2e4a81016d60f2a4a81016d5cf2a4a81016cdcf2a0a81016ae8f25ca81016b60f25ca810169e8f21ca81016968f2d8a81016a5cf2d8a8100ce50f2d8a810168e0f298a81015f68f258a81015fe0f258a81015e68f218a81015f5cf218a81015d68f1d8a81015e5cf294a81015c68f254a81015ce0f254a81015b68f214a81015c5cf214a81015a68f1d4a8100bfd0f1d4a81015968f194a810159e0f194a810159dcf194a810158e0f250a81014f68f210a81014ee8f1d0a81014fdcf190a81014de8f150a8100fb2a5ed8ac1018b21d6d8ac100fa2a52d8ac1014e654ed8ac100b9610ed8ac100b8dd0ed8ac100f82a5ed4ac1017f61dad4ac100ef2a52d4ac101494eeaa4ed4ac101496a0ed4ac10148e60ed4ac10148e5ced4ac100ecaa5ed0ac1017b261ed0ac1017c21d6d0ac1013e660ed0ac1013e61ced0ac1013ee54ed0ac1013e594ed0ac1013c60ed94a81013be0ed90a810178a1d6a4ac1013b61cea4ac1) (cond (Nat.blt j 7) 0x1ba9f65b0407edb97f65b0407a1db6eb5b0405e4ba9e65b0407e7b97e65b0400608a1fb6968101f8ea5f6d6c101ffb21f6d6c101ff1fda61f6d6c101ef725f596c101fe321f596c101fdaa1f596c1016c71f6e9681016bdfca1f6e968101dbb236e568101db31f6e568101da9fb21f6e568101faa1f6a568101fa21f6d968101f9a1f69968101f921f65968101f8aa1f196c1018ddf821f2e968101bd69f2e568101bcdef21f2e568101eea1f2a568101ee21f2d968101eda1f25968101ddd5caa5ed96c101ecaa1ed96c101ec1eaa61ed96c101eba1ea5968101c976db952c101eaa1d76d2c101ea21d7652c101c921f6e528101c8b176e528101c81d76e528101bf9976e528101ad61f2e528101acddb2e528101ac5d72e528101abd972e5281014d2a5ae52c101dd21d6e52c1014c2a5ed92c1014baa56d92c101dba1d6d92c101d9a61ed52c1014a2a5ad52c10149aa6d9528101d8e1daa52c101d921d6a52c101d89cf21d6592c101bc2196552c101ce21e59528101aeb1f6e4e8101cd21e594e8101cca1e590e8101cc21e550e8101cc61db6cac101cca1d76cac1018e724f6cac1018dea4f6cac1018e71cf6cac1018de1cf6cac1018de98f6cac1018d658f6cac1018d694f6cac1018ce54f6cac1018c594f6cac100ef550f6cac1018a71cf58ac1019e17f70f6e4a81017ef0f6a4a81 0x590ca96280432a14e01da9eb6b06a176d2c16806b05606a6060bc185d0f80fd984805485fbee610864153c0fc873805c32362fc8fdb4a043210820113f00db6550723f6da810fed988043f6d52014ed7bd6ae060f91cd79c03f6e9016a06b56b967076a6fd1acb95420907ad508241ca7db6b043f655201d96eb5b07b65486410fd9648055a032190e01212cafdb8a0432a54a010ca8638076a7ad6c1a86db4b043fb6a201019d43f29ce01ca9db5b04c9c04ba7aa1285ec00b652304afce943f660e010c874380419c5a51ed88dce406664b67a612466263a63e0b60625e84b847a2bc2ba3a27386f5622105a03f2a0e010a87438050f00060bb2bf6e68101ff7b7ea628100182acadb98a0407fcc8edc7a0400609b2b6e5e81001824c8db97a0400608aa36e5e8100187f87fed6a0407f9db7eb6b0400618365fadac1001879d87eb6b0407eca8edc6a040061d61fb69a81001838c97db6b040060daa5f6dac100186fc87db6b040061b6a1f6dac100186b061a261f6dac1018a71f6e9a810189c186787dba6a0407e6c8db96a0407e4a8db96a0407e2c7db96a0407e0060fe1f6e5a8100183d87da96a040060eea1f2dac1001839060da61f2dac1001837a87c96b04076fa8cb96a04076da7cb96a04076b060c61f2e5a8100182f87ca96a040060b4182a987ba6b0407a7edbf65b0405ea))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x160ef94b000676fb6ff3d6ed5c559c6e45f45dc58448c3bc186706185aa418ea6a1ed6521905188021d0c010e24fd0ca84380437af063150b1f8fae5952410018bd5203783767b10becafeb9a04043c06099eadf42800b965105adb6fe5b07f950c641b97e54b042a5d0e014254ef4a32c1863a84b62b0405b6061f4193b6ed6ef7260c8740805a0b20fc87480401d50081250c882c032e5981569dc96529046c86b82a5952017620b54832a1d2011ae77b0feba8804e954b4efcef5da15eb97219052d805ac0075430057dd7d52d97e46b1cccd138eb9621905d90eec05a776b0cb6548043d47c8feb6a07ad94c641eb65219041960060a12d9f894e0c7371e12594e81eb96519040062c8b0c96548054f3ae594a410feb988040061a9b855e54c45fc182166707c7c1e04cd606274321482010625a71c192000c8744041e432150e010c8430804fe6d950c2416a40c865480406ba0618c1d41c44b01ccce95c981786dc7566722094fe7f44ec6f36ae6e753606091766665a553c862829d50a0118aca7db5b04a2c36e006dca9db6b04dbc06e0571060fdad81c41b44a194fa7f06e34e8174494c818204d5b9406f33666255646d95082410c7542805bb59b0321cc2010075300053513a832194e01b965309071f659681ed9621907ad94c241c8fdb5a0432150a016bc061b12857ed06af069 0x41f818019a36ee63c5f45aa5a22622a60639003eea54172900feba604cc1e90c6a36ab67f67d0608c18212b21f41f212300eb65506a5bad6c1d8feb5a044883f449c2d910fd8738043921f6552816b5128d9feb5a041876130ed95109041ef2bf662810ca9518044a44aaa1b6d6c112b0132355755a962f76b060d829d50e015aa066c03f83064bd8981d802a1cc0112a01062c76c232060cd6a05c03c9699b066996b179018b41b25720658dda9e841b003f2a10117107312606088a47b0c8652807725952415a700ca966071f6a5a810ca6528076bfae681eda65490723f69a8102e9948641b965219042871f699681227dafeb6a042fdda806226207dce5dc9fc049c291b5095828c40ca870805c42e27807852e293e8793ae54c6410088820026bd57d061ec1c568c07ff4264280628018aa0791fc7e907056c26c1c783ae5486413f956f1a7471e6542190405fa76a5dcc43fc1f1fa1331cd5f8019327a2167163123065bdfd8329d4e010c753080431d50e016fa52443e5e00ca865805ae418a716100c762205b9bae5086412af00c8626049829d6e52c10618dda83fae9e01eba821904009ddc4f18f5ec405fc060dc03ae594106e26063700654330550d886c15fd0623f83fe1aa1ed92c187a954a05c17400197e7f5433061944d49b96eb5b05e7e93f46250ca873806a1ed52c17b1) (cond (Nat.blt j 11) 0x418a30638948088802e594c101ac03b81cc4d9fb81823061e5bfc18752204819bb73c17723c0f966872a00b963305bb01a68064dd4c418ef2b7064bdddc1c402e590c10694667470628c1b53f0243406b46c1bc1be1621a75ae06853e36a00196d06288025cc9410ca972804025d0c012ec0ca9438053e50fd5dc1935014a9f8818715e00f41772a596414f54f300a98300418fe1a8729651a0443651807be5bc0f07e2061b4d87a962a051fc68c18fb1a51b1cafed9a065cad46c1d97e54b04d8006a27f26ee061907bd26e60bd065943fb2a2017b87ba7bc0619c790d8878078859c4c85885dd0072380372a44112d141923063fd6c58c51bfb6a54a41060b772a486410b657f12384a953a0449006e80ed7ec060f87a4c6e071ecc1862767078068c13ec18f91790b487a964a0772a54641ca9eb5b072a7f96c1009651305ac418b4d96e54b05533b962b51b04067467300763020401d4c0817e26be060d06fc02e595c16b545ea818370618c18270ca954804b192ecb8c3c3fad94a410f416c1a232c0dcd92a12a83d832a5d2015777290018f057e4760f4dc96219043a55e402c18316e4624eda96590418a70688018a53230639ffad8864172817c32e32613623fad482414f53f75650ca97380407b61b319b0ca963807b6a546411384ef639510a07fad44241018f9ebdde1df1ec41827 0x418a37241f1771643ac18f1ed953090402e54cc10f0a7d954a071f655281feb53190560feda78056da8eb5b058d71f6a1a817ee0ff06add5e819a0d86eb5b06ea1886413e8014df72a54a414f087a953a042857fc06fd0075435041aa30ad7e3066858b5ad41d90c2010ca964805cc006f706a89bb949818346f0060c0183237036c17916a1650ae418982b02a837aa01be1bd8c06a85bb549418336ef060bc186850dbc37b73d8942ac484aedcf02a5ea5d254c28116372536a065804b40061992061f8a36d006543105cac18bb3ac52200b962105bb46e9ce832a152010b31642f6165061adc84193c1291a90ab2e0c7d964a043fb61e010c743080763ad96816203e0ba85219040068fc19b006d060901828060f44a1b2ee2ec061fc18b96492f02b72a58641179ca9ed6b0772a58a410097613053c93e13f0196c062a449ca8b2a7596c11204e51e516d952b61b045b9fe10dd842810127332320629c0066adb90b841ddff58845197f4b8c036ea0011b97fe2e60d3d1bbdd2594e817a11ed5ef1730710019a82be7fa5fe00cb9860432e1ce017fa064a0577eeda9629043d3236a5e8187b654a046e402b8075060ac72bc066cc6841edfd818a1064d1390e813b8193e00ed965041ac3e1e849cce9c5ac6df67ad96810074302056d4cac1c150d842c17213787e8da9e65b054fcdbc02b6)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1001fcaf866019716e62b02652b2235062a8ab84bca062fc193530183e38dd90f85e41836009521304e22aeda921904dc14f9dcc5a48b888118862c054196e6e32af2320629caac4b073418bc064c81a7e7676ff6e172b1a722d067bc5d819f92adc7d865a04d261143fb60e0100d9832056f94b06210e0183024894db1dbc5947f10fb23fb5a811804019696be21d88688aa08f496bc1716fa067a81a792aa22d127feb65490418b6064b09ec03b619414245245b8feb421907597ad2c1d95eb4b050dd0bc4f81829365c7da95a047f407602419621b6120061dc192673367b26526073b6f36b53616bb6ff12f0678c4b9adc19ed060a41abd22b2ed950864143023700a8654042a194e0107542080490a8542805493fad08241d85eb4b040061bc667323d6eb339066ede90237d2385b76ed060943100063f4186e148f1af819b47f83fe3387a3063edca9cc8499ddddd47ec88b2a36dac122e0a86548072bfb62814c0733601aba779061a8186e0628c18419dcb1ca95a87e4871dfc18f52a00e37776dce4196c5d41a5062add8491c3066e1993b6594a416018dda01840062849f818f73e856800b952105ca47d83c1fec4b07fbfad4864106b8d69a1f654e811c19ab78a34b3f530e01cac186806172400ca876041863061f15778063b89e42f1dc147320659558d0345f9ce8329d0e01 0x57ad8d42f8a2744a5080083b4cb0ea86e40066891cd7fc19018a70a517c064b363ae5a811b72701e50c7520805e8d0a4c0a1b9642090761bad2c163300197d062881b6b4a0068d01b019a50a0066e5cb85dc1c91b819272f82ad60bb11d8f730304c8025884c1feb921904b87a952a048068874a92b056901a60341d4035d8dc1343fb58e01d7eb96a046b018019eb4a50054202041b41d8b5c1821ea50a81740076066bc025950c1725063f0684c06c066a0e1b65f33f9061f407a9060f190096533045fc19a6001c819ab7202ea27f061d01b3d06898196f47c1690642ec26f2bc46606390ba11a818e05f400b965004ead10619c8d49916d51b56cc8e40361cc81068d03fb5ce010685fb10186d473065063feb410904c5625f613fed964190503c006c163063cc18cd1ad56ad75eb4b05f001a818f10609818241ab06100186b06cd019fd54196e06906689bdcb8c9982c0bbc40054210041a2cb965419056a4dac8d000ad2ec36206bd84f4198197f60ab8036e1c016f32bd4c036a0c81271061981b2f067e019612be2612ae438062d8ae90f10c818b2757c0d00b64210402e5084156253647256053e5ea57e065d48a86175652b41b04dec18ad2257f91320ca95380549904281060f5ce54828101d065d818e4066bd6fdbb45a55b7b6a55241eda94190658ad06c156e529410a0418a5) (cond (Nat.blt j 15) 0x432d50e0100b954705f9c18e300b964105cd11f801e4067a92ec19747f50704796eb0698c00e40ec0689478c193e065cc2f9de8d98ba4d060addfb721952417ed067f8032a198106ac8db832994e012341598c18818f1a65d94b0470feda68043f36bae6281001b6c0e5067f802619441774065ac1823067dc7c0da1f981aac776067a51b02f06ec19e106e9c8d8bb8cf2ea195241865a94b04bbc19e5063ab6a7ad2c16396350b5069d53bc2940064c838019f976e3361b70b20b8064b9a069e9e898d988072322a87a65e62ed105e82ac6c42601aa8464063a007f51a40bf067e019667bf22006dac2d86c5ef418b5739540a05c8007f31a2009421305bc1bc81aa40da97380419ea2ae48fd401b1066dd2a0196109f89d4666b8068c007f062f1d7e42e419f27673332b606580b2519ca99bf47e457b90065423041d50c201ed9642905bf1198062b341a7dc75d94b04d01fa82ac7d42cc193a066c12c428036194e011f21f36f67b20e9069e81961062e90d80066b91fd89c1c02c419ea73f32b2ae1a8064e0300b965204ed09f03dc7c5ec10d81a780a4110662018942bc19e80648402595141103d4b7eb149e01a761ee5908641c86d94b058f80621331b9654290401d50901069c4fa7b6508641001fc7a429c19e07353212a417e066911d418a906dc81a3b206f87e419366b9 (cond (Nat.blt j 16) 0x44d41a6e22c0668c19a7066f01a32510bc1941b7406dc8923b5950a41fe6542905f4230a954380402550c812f91a11b32221bd521765064e5bc5ce508281065e1509842c10089419b535e06db403fad9411254c9fd09caa519c1b6a06ee4ec51941b3a4631a233a068c01b3c32a068c86c11841b271e4065fc1a2a6b9079597b41ae72a23fd2f5325235241beb1291dad402d90941fe642190528d8fc3b05f3f2a58641ca9e64b041971665429610a04006da46b82ec52890764108047dd3d8197273a6f0003f4b065dc19ac1a843d06cd0c881c41abf541b6227a3f52fd22d2ed38ffd7949dca850fc1b6706cc90ec5e8cc90e41a224abc75db4b042e3f2a59241187d03913cdcdc19216ed0e6065bc394006c810e81b2f0fa209d10e05dccbc197277617a17b066a469448819ff06dfc98d2a12991f0192a67800c7522041fc0325498106a98406d90036d9141062d468c3850e4196beda964905ba13b8067106ac419fa6735270c7d13d4ff47b02bb5fad96810ae00183243306ca8be03ec7c819f84e9066899d58fd2b42e84fcf201d03bc6108ec8f12850ef65bad2c116106cf036d94e01064cc19c1d81e41b5aac017b2019018ec06ac8019484c1003d8197d7f6b954219048d8fbc006bc819f14e26381380f44a606590197b06af01aba7f4dc9542905d23400cb95604fb31f6d9681 0x40372dd41069ec032dd0814e3281a2300dc975041aea00c9722041ab406ea818af00dca3304f901aad20884be80321cc814b34af3e54b732306ec00372d8c14e0069064b8183a060a1176466a66223e4a400ca530041b3f5e54fd0668c1ab63dd95cc5885600dca510545c1b6806d91bc198962307be001ba106b4bb06e90efc1c2f00cb9820419fa06a9c1baf00cb984052d48911ed1d71f6e16810b04242fc00b8651041bbc066b41927060cc18212e1fed65290402e584c100b9623041b2a06fc7fb6a1a416bf6bbfed621907fb69da410da8738047c41b325644ae4b21e9a52b61b041a7afeda96905aa9a908b836a5d2010bb4ed6bd7210da743804031d0c0106aa8a00c7302041ae0574562edaf65b05cc4025c84c10c1b3406cc1af18b821d0c2011fb7a9001afa007421307d950864100874240479c049c99df9ce544281729a51b60b07136a4a81c7da92a056901b2406bc01a67742a51b0550ad86c173c4340c8720804ddc01d080814ecf65420904fecff61f6d5281edfba8a043b61ce0100306cf00372ccc1003060fc0081b360018700678019ab1392e6069c8336d0f8743805ff10a0eb8df81af27e62ad1bb004bc4dc19a5066a419be06c46f46b06d91d2a946d1ac3640c1aff06bec1837dc87429059e09dcbf90c0ac91c06906c089c1e0046d06d884b5b2a746b1aa362469))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x106a84bd4ebd9d418bd06ae05260192aea136cac126d37f066945c90e188281061948241a6b001c240ee53e0a5069f9da8bc8eb0ed86a019fc7a0381aa6068c0972e0eda87806a36d96814a64302697b6068c05e16a801d509811ff06ef4019080c100852130658ac42c1a82db1b041a6300398ae2a4b6c6c175ca94a041881a6096542190418211f7009420304006fdc193006fe0192e0e1072954c41e01a7106fe90d41dc1c3106d8c1b2406ba01aba0ed7538058d01b1dc9d99cf08808f018b8062b00372d4c10720ff0db654804032d9401525067841ab206a880321d08100c870204cd41938060941b730ed74380492819e02019fa067f052aa76da94a05d76a5281631b6a528162f1199da9419bf06e8c19e5515741974139002d9cc9da0825bdbee508641069f14e4d0076426041ba0002cd89c02e484c1066e002e4854172d072fc1bb106ebc18e906394390bfeda91907fb6a4a41edafb9b0403b6a541864a91b05bb3fb648641069c8306dd4ac86d92b04fa401f8fb96219058e1180006e9c18bf06e8c1ba572327774da92a0419ae28819d3218a811019b30da96480432a5960124196012500c9c18201240321b6cac10c1b6a066b805673be062c7236a5a81001f6ea190a41101d83001ec7a81d43b619601864db2b0618b6c6c13b7067d190e442c100b910304006eac1bac075 0x41bf04ac068f8ec81942e6a1b6cac10eda858041a9de97c97c01a3e0b50076424051d02e40071a819a10668c4d0197a7b07e65a40eb06b90ce0025885411ed3f10613fb068dcd06dd81b3a39a9dadc1e0eb428c18ff4a77c1af46ef5040c1b2a4eb067c194e442c16e236f0bd065a96e01aae070c81f82ed20b9001c67065f81c68066804c429d4c2017ac1ea6a407f068d8c068d0ea92901af17e2227064f019ad0e80a9402dd5069c865ee5b61bc0a86428054d908281c86db4b0650ac42c16bc06aa02d4012b368061067801bfd0a752080432e152014a14ac42c1481aa40049c1ceb16f4e30679c38c0070f01c3d1265760bd06ad9e88ca8f90fb8780196c7b80be06da41b2d67a6aa06b075063c819a3068b1200dcb23072536cac16e03c032ea001477a86c94b053a81e81ae37ecedfb98a069f2d9681141a621ac5bea7c964a04cf153f90a742080419b306fc1509882c11961c1a79003f01bfc06fe01934a74cb2b04ce029d0c201066bc187a543620b043b6152014614b6c6c1069cc00658c1c2c0f606ce55982b41aa67722fa3b467a0638b236d96816b1541aad7a71af669064067eea536cac11eb06480190193a06bed90cb65380419f73bb068840372a10166c141bf206fc01bee06fb0192a09cc8b9d59019fa2ae066bd2a85d01b81e000709c3c59ac6ad99418019f75610a8) (cond (Nat.blt j 20) 0x5dc81c2e00dcb6504037194c15621335e232a62e116d2a31952814e40a8430805fd018ec06df4b001aff00ca83205ef8be818663746e8336743951b04186913b0638c01705e006dc41bad5bc60b0c1cec073941a30064f0432c12c12d060a9fb84ad5e3235952814bb4657ef0639c1b78061fc66ef7b506e981baa4e35bd3f90161b64fc06ec4480016d066f05b08556f41b6e5b9073a41ce2068b41939284a44a95d5fac3b21ce010fe4b846006ebd0c5fb11895f81a2306dd418e4eb9f65b05584187b972b61b07b3ee62816e97af0feca38041ba3caeb98a056d4fc40071f05996d83f8e2f70a60fd06bd81ba32fa00b8745048071575073841cba068941931063fffb595241120070a9ce0932356c123070d81c6006090035909412ec842b61b0443ec4b606de5be1b89cb3257592c1061c4182512c136533c8db54a040071d44fd6bc3dcbc0bcc1b7c5ad56906de867ab13a5ef0608c4d04b04e14c40071d04f96b83d8bbcbc81d3c0cb8538041f41b7a073d83bc1ba02f856f1a5072c819fd064a418f70f8731874b62b041c2e070e214ad86c12e46f506dc92bcf956a55941b7600eda8405e984d57a9ff84bc49c4cd4b00071c019a6066a04e41e41af1073f56a5fac197f181c250708c1bff6a9064943b05e46841f01941a3d062d41b60283214c20107d641870066d41af90a7 0x14380cdf45f658ad86c1063b8746a52c632061812f0f880068b86fc1bb600b9616041a7b063c81a31061d250ae46c1062b50d99e58ed0ec1ba40feba8f96b07b7ee9e81001a29073c46e98a8416d581ad0c87e8193600b621505cec1bf052d6eb071b43f17c453740096525041c32060d05d06cd1898998a86c81974676431301a6f43f5ac001ced068981b731b74c1a0031d4d0107190371d4e01370075c01d7262506ed85b58841d3100dba64041d2906be819a0065b8dc05c002e984c116e170372062fc18e1060ac18316710c7510804d8d2c81ca41ea00c752405dc5dbc1c6742a4b000c75420403214981071c41bfe06f9950e986c1543961b0403215181071b14801bb906eed288bc10da546d82c13345f9070820aa5468133206398eb0ecdd0e542c14f52ee874b61b045dc01d08401feda959041a00072ec6841cbc1a55f513c06cd41be213d5f106ef81ba006da8d38c5e95715ed7bf1383c1cfa069941971064fc5805881c6b77977f7e1416ac5901c77fed642905c88037188c132c73b0630619c915de44625874c62b0650ad86c1071f40070d84396f8017f071ddd9c5b05d3276d5281570013b002a1d1017fc241ba5063d13005dc1cb1072c85ec1b605bf5e312e068ed7ac4cc032e1c8106599db81c6c32306ecc4c41b2a00cb83005ecc1cee13457f6f706dd0032e1081)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x61976cac1001a6c076f0e1fd07689aec19e1076e81bee4752722a60a96538051d868c1aa1060d194ec42c1065dd5bc2a190e01068981b76070c43b868dea000885a300306ea00081d2d3a70035ba0045a7003074ac69c00c7cc19750031f2066900081dbb001a3d0749c1a3f1f066006c0a1076b5c4683c1ab062823013306bd0196c06c8802d8844106bd43acd1d58c1c2606ef01bb07617ad7a17a900ca751041b28061f16a8b9459c19fa0ee1e900ed874043b61d20117312d069a43c4015084410a7541805aa19a09d818b40bd0be0bf77806d985cc0068d81a381e9181941e9184806aa48a419651c1af706bb518d1cc306f8036a596012e716106ad04ec3f03f54b0d9418b2069f51841a206a6073a09d00068d079c1a36111c4187906307807688cad0f8606a9c89c1aeb46106eb84a8e8c1aa4068e81d6e5a1460303ec19ff0739c1b270c4cc4ebb7ee5e8112f127001a341e56634631262c01e4068cc1801d50f0306a908901960081af212763606a84187a43d067f1a801ce406c900068c878c206a8c4997edf0743cdf81d7e63306f918bcc060fc183b061846f9e841c7906fe94dd1b58c58d46f52fc197f06a94f95a84186343c52f5c1a7a46a5b7001cf9068bc1a31781ccd071c10e81d7d62e632305d48884941ae6064f8a76476806fe41c31536c4db62a04c950ec1cb7 0x1063901bfc060899901c7b466560001ab007406ac898c2bc1cb44bc069ec1a277210758d64058c306d9c187b06ad07a81a6f077b9ae7b5fedac123d1a3063d01ba26fe1ab1b51765fc5a62ee064b0006a2610724ba068941c7e069e41d616ff1418fb0660c965380402a59141c96db4b041b7e06ca818ec336074c0006e06ab08f41b12d9bec1a75074f42a41ca85f92e9072b802d9514100b9647059067fc813b501bab077e01c2c078841a2347f1ae181e6007395ff41d270054200041c715ae101ba606c9a50ad02c1338063ac18a14e30eda838057a006ad448c818fd008d9286596d0ac10749c1a61063f4f1295370019419f8071c41a6c074d1bc83071fc95f0067f1af88063b8683ed948641063841d25001a7f063708c81aa1069a81d3206cd81aa30cb86580403ee1941101c27063985f1af1abbb7ee1e81170001a7d069edf4a7067c81c7f4a607a076cc50c1b32069fc19aa4a800fb965041b3f5a15e907191efc0071dd15e8fb9654904006f9c1a7922a4a3069881d2a067b81c7b201de543a12a14db92915b12841aa1062f81981c75942b41b071fb61a8106bd21976d2c1001a75225226067a8498a00feb93041a3d07494031d4c81071b51f03b1d4e0106f077a55dc2f41c3a00eca7605f81f91fc818b067e942b21b041b2708197d52406ccd6f5ecc0071b4cce9fb61a81) (cond (Nat.blt j 24) 0x57d90844a01ced67852707ab08009864104556500a873204d43fb659641a7d964a04006c84197d62b4f20ca864804006c90398390ad41b3207306dc01ce8429690d41a3506fbc1873073b17bcfe81d6d0b30739981216714b406da01b3a24476996db54a04ab46d112affed952904193900ac82f81a32fb543190550ec42c1070b0f952db1b072bb66281064d14e003f5a6d954a043b69ce012418fdca6db5b04006be02e82e4aa4032dd4412e000cb526041d6306eb41eaa075cc1943cc1b62072e198d2981b3a0a55b04b23fd00ca96405299285e801b2b00da953041b69c7ed96a0432990e01ed9fb5b069b6d528106cb000b106bbca802bc1e6662c40032594c107d741b3a072c03ad8ec1cc7cb1fb69a8147d06cc58c802e995c13f100c7544041e31078dc1e21a96c95b06a5b6d6c106a88036a184107790fb01be1068e41d230659fb63edac1063fa94ad42c172d5e3272521874a52b0432590a0187db64a0431d08201642b50b0402700a206b809c41f41e81bcf06cb01ca2ec7fb6b0403fad8c11c1e2c06c90032151014e6078a41ccf0d9653805cbfb67edac15b80ed984804fe51b91b41ba5ca9eb6b041828123001ab807a06ad81c89a41e02d4706c901c7a5fd6250789002d94cc106ae4197206af6e994c64106d941b6d7295275360da65480725b6cac15b1edafb6b0418bc (cond (Nat.blt j 25) 0x1074a418b8074b58c00329d5811c03ed954106dfc1eaf06789981ea19a0507616007495ac13cc1ba70a17ea2ed06dcd5f81bb84d5ec19ee7aa00ca955053f8006d8448cbc83104f82c01bad0748dab91981dc383ee594a4107bec1de3069c41d7d06bcd1c521f106db81bf71267bf001b3f1210f9082a01ead0ae06e9428c1bab56807aac2c5ec98f019be0be077893cc1af2073bc012006cf8bbc3e029c4ec2b41baa07481a8c1eac06e9028959cf074b81cf20729c2b036994e01082bc19a84f1538003d81b3c0fe07abcbb42ac4e41ba8073f9aa53b01ba03436a552015304bcdc7fb6b042fc1ea643e06bcc1bb30097523041970066e01d7613a636071b01dac067f052e57f863c1ea00fdc3206a5bed6c177cb54fc3b04006cd43dcb981ea10a406e841cf7132194a81aee066d18c81eac068071f828d9e81a81b7787da54a061f699281edafb5b041b6606db832590e01778003c81b300f02e112d07f06df01cf267d0b5079f19b41c4362d066bd4b01eeb076cc1d6d06b8e596c86c11e006f983d5eb800f006cb83b8afc1819ac1bc2f41f41b7a073c04ad9ec2cc8c81881c12f81b72433064079d01b3c43f068fc1bf9375061f41cf61785c032a54c15650c1c26069fa54ad42c17710658d8c559c006cac3b43ac3a0af07c01b3907a06ddc1cef43006143c068f01bf6061e81cf3 0x13356a946f06bfd1a10e81ba60be018334766063a83234fb9542904481a3e307894016158cc858c1e756e0062c81b3406bf01960078910dc1b3e0bbc65db4b043fc18f3004f13505844e4cc1bb0f06eb41de8210fd6dccdd6e81dc1beb06ac1fc81c6ac96db5b041f32077ec20759818b92a822f7e306cf41fc18fb0ae478004fc4f4cb81be9075841bab077999a1a891cc3b29ce0106aedf84a801f028d1d4013613813d32c2d2f41bf006c901aec064b002d950c17bf077ddfb54981cc03725841062d01d6167e5b45b5301d65065c8013513832907af01e6c6b72072ea5b3079c8036a14c1ca8db5b0428fb63ed6c1074f41d018a6066a819e80788818f2fb54219071f6d5281004bc4c861cc8c4d01e666b100ed98404032a1cc16b12301e866917c0758959419e50d895f8c2dbed950a4100bfd9c41ae706acd8075c0be41baa5aa00207b88006db04b84b0bf41ee307ae05a42ec1bb8074c01d2e6b94fc06ec0f281ba838c07c881df1067ac18bf077a59a41d347b16376712421fd109d819a35a75a45a82cbdd8981ab1004b44ac1b6b2fc183e82e81bb7074bc1ee22c18be074cd8d803b29d0107ad819e9667077bcc167074b1add3e81bae0f42f60668419e1fb952190402e548c1070bc1af15a086da95a05d26b001b661281271262f707007af4600c6522041c01db206ff02d01bb1)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1071dc1bbb0754108041ea006098bb0006fb86c0dfc1fab078ac1e294f3070e81f75076c99ddda46881cbb075801aff6f34f4070983a83b619201ba8651906196a4ac137607290037b073bc1ca10cba81fa706b941e272e10bc767001f81f468cde9b06881eb0a7360a2241deb060f01c2d4ed56a0c1cee0728002d480c10ba07e941e25001f0de01ec19fe7aa0a006dc1cd01be206fd4b4aa576cac1079a41e635fe07e5e22772ea078841a3d2ab952b10b0721b6d6c1073c439d2f83b1d0e0116d2fd86d954a0419210bd076a8037207606efc1d41a24067e1e90b46906df9cb803721d8100dc765041bba0603c3b61c20106ae4af81c75c75db2b041862079801d46b965319056e03b194e01068c8ee859803b219011642230fec73804006c36906d067bddec02e549412b7071bb1db6cac1078cc183b2b70678d9ac182d962db1b04036588c1061941ce13242f0c7ed65a041aa60ec730804006516e3620666fe066f81bac061262fed9629044dd994016c06406336017106ef41f3e07cec361cc20133a00d8734053d9d07a8403720cc100c87300403218c0100c8530041d7d075fc1da376c6f63cbb95430907fb655241076a403725441101d6e0d7842075d08dc512412d12b3e7067c41e2912500595a64cd859db987f41b3806b901b20078a0aa50ec1d7557a0bf6049019f0005919166 0x41e30072d418674b032b00ef8cc7b6a44241852a91b054e41c71078b41cb2061912b4ca000663667eb06c8419770078cee96ab236a5681064c4197506bdc1d352e32e2071b81e2a072bd976a52814a9073e003b7075bcbac19f72f306bd41d33001c2507bb4ed82e9d077e41dc1e38064a81a3c4f670ac81922075eddb81966069a0bf01b200094217041f252f606ffc1c32079b41e3f1055c1e2620ad4306fbc1cf1541ea7fb9410905190183a001eea07088ecc1c200b61bc07406ff41c30079ac1a65681df607c8cbd01e350649c1a394f364abc18ff075e1dac1e3d0658c02194841c85db2b04bdc1afb4c42b1078881dbc079ac52f8076e1acc0321948147617f07697ee54c64107e950c57b1fc41d70723629279389d81cf1073bcbe8bf0be55fc1e7b065f41927335072dc006ff4eb9a8c1dff064f81db9064881e6800b92170463346af149f89da9f219681075b5c818989d83093eccd41d7f074a019f006ba8bac8001fa1079dcca89ddba8ccc03aa06f885e41eaa073a818662f32be2fd006e8ea46bc1b2507494cc803a8063f11fc1bb406ffc1be21a2073901e30077d41ea800ed864041e797710739c3b594e014360759c18622ef06099be8bc819202f92ba6b26b006ba81afa3312e007488007ded09c1d908201643920b04cadb88007ae46ac9f818ee0759c9b0bc09a400a5) (cond (Nat.blt j 29) 0x44d41ef707bd41d4e727008653204e9cbe03b214e0137606bb723b65a81c8eda6a04dde9976cac100dc923061e994e81332a85db2b05c9ddc41dbea75c92b043070d18e4029d510106decc8800065424041ef94a44a5001f2f0719cfe01c622f807ba8bd01aaa065b13bc1c241fb1fa07b0ea7538041c7ea75cb2b041db776a065c0306b88472272006daa14ec42c132f075c40070b01c2e07fa81e6556906dd003f307bcd28c1d33062bccf0c9cd98007ca488c1c3f3f20a6078fd7c4193e076dc1aa4065993a41bfe00dcb43041a7753106fa41c3b07fe41d69b965209041d66456301ff306ad81d6c2f007af01f019a03793c7c81a83b618e010ea7438041a5536132a601a30328065a1d881db7076bc1938a7c954a043fa9ce01071ffabee6281078f003aa1901a65cb4b043a994e01001efe1f83e706e079a42a01e2a064ec1a6d52706d2e3064cccb41b31076b01ea16c1c3177f065dd2074fc1fea07accd0758cdc0506ab5afcdb9ba594a442c107284b986d7ee5482416220609c1da673963f534862a91b04ef81d6200f8c1d3b07f981eaf77b065ccdb0021884c1069a03074e01fea070b01c39078bdeb01da3736064f0bf0c08197e7f2283a4cd401ea07fa41cfd0669c1c380699c025480c1074d81a7206c9835b0064e01ce809a1db00efc1a71070a4afcee55854f01c74 0x12ffa95d64b05dfc19f473a079d4026826c141afb101e7e079d9ce5fac1e74066f4026d26726b00b6423041a732601fc0c03260c81079ec1e77079cdcd81a687e8079c419ba009a89890e41af306be54c47f01d25010e0036d4901074f402d084c100b5213041a6507c9c04340818ae06b98192a234074e80072881ff226407da88f10cc1cb007bac3d01c7d06b941aaf0ba07e8c1e76078e8dd0de819a752a070fcc4a84bc063e418f5072901b3d073b87e089c1d3933332f1ef0e5065fc1b7d077e0607ccc1affc85db4b0419ee09e9830a90605660a0d4dc41efe07c07580e949ac023a07fc09890c41f680728018f706cec1d3732d065f41df64a6071ed2e81ca22253313b806ab47b41e68077c8732266e0a9063bc19bf4bd32506bec043007cc01ae20669149c1c3c6aa066a9dd01afa4bc063b85bd3812c990ec42c107c841dab367369001fed07d948fc8dd0b818f406ce01d3432a065e81df306aa87a928c02e1940112300b8547041ce706bf81c76071914f59a52b81f26a7c965a041dec77f6a506694e94de6a5b6cac1061f0cf8cedae41ba0843b10b04d8c1da5001c7707cfc1c752394282310e906ae82bc1e6b065f13fc1c3406ab95a01f7836907aa81c72072942b8c901ee2c95db2b04197307b077b0db41b7106107ea82ec02e195c107ab81e73541eb0070b99c65976cac1)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x5cb99f1fbe592d46c1075a802b44a50730c707e846232060ec1d75231642b51b041801d681e122b261078f002b24a3101c4186100db624041da800b6213047881f6d07cb428a60a2adbb002b14a006e065884072e16c428ae07df04861d36cac1654b21b041da400aac1cec2ae47d2ac1a1064fc5cc1c3d074e01ac18b922a060cd5c41f7d06a066065a4196b07da41f6f062072a418f36ba2018e700c96540432594a0123c07142d33077b00dc8700432550e012676e300dca74059d9b908b49f88d41df4078c04cc72c1ffd00ca9630475b1570721065d4182720912e001fad2a42a70738ca889fd1d8a945e81938074c419088d5a85b01c3607dd9f065901f686c1ca2063b1acc28625aa062c8037259c1165371062060ac282c231238381ce622f22adc9fb6b0418ae508c41b3806cd01e2cc95db4b06a576d2c1401dee37c19eb0507fdf6a7edac176d5ab56a062ddbec196f423326060871fb65681ecfda8a04498027a06ae018e01626f81e1001ea4078b81df90688c1a27066dc18ab1bfc8ed95a043aa1ce01a7ed95a04bfc1fc186ceafdc8a040279276468274271277587d54f0192a13e070a01f6844193607ce8d071d08ac18be57c06291ff89b402594c81006543704aba6421907ed908641642b10b0436990e011f7076f87fc3b660e010ed95380590b6c6c1077dc1b231b1 0x1066c01fb0066e8f8018a206517807cc4286d075841f7c2610a40ed9638043b658a01a7ed96a048076ec1bbf57b4ba0628402d040c1230078f11a48c8ff0307bdc1ea1079b01a76069b81a2a0629b727ed6c10be0f40753740770638402ed074ec1f760ac4b722e061f9c066d03061b9d941826da9fb5b0418ab068d4dc85d01bc00aa6819b27662231af001d282e74bb2ea0a96f16419a707e9c1879705bc1f28074e01f73223066d41ec24b422c22b078dc7e45d81e73069949881ef26e606c95fd418231af76222a012e82a18066981fa6066c01878075f81cb2071e9ad41ae2065c01a6406c881ef107bd4182e76576400b892e4b945c96d54b048801b7807800b98b812dcb8c2955641fb36099002d904c107688300dc9630469c9e07f41d79075481b75012d028818e849607ec13e1ba818725419a207e99bfc0195094107c90197f07dfc19a90a0f01d3007dac20c1eea078fc1a3d061e5ab81a41d77192b01e2f22316e208c84281d382ba00b842808fc1da2387c41d31012c41fc18e53d307eb53d5b9c1ce90a29c19a7061bc283a061c4a87d964a041d352d4f0025904c1075cc02d440c112b4a7078abed508241864db1b06a536c6c122a2b27ea0aaa8ed96a04cfc1821f2a52810c0073d4add2a0ad01d81866244f01ef57e218197e1f006689acc27321ef1fb17c0129c1d41865) (cond (Nat.blt j 33) 0x41fff76e301c559db07dd1ce41faf19bf3725946410779864fb101f3907ab81aac063a02e02a1cc2016b9272079f46f21976c6c107763300cc08893fc3b485c1fab00b6513041de24f7064c81f02801ffa56273407f6f7fed95190419e907fa4025945410096211041de3062ec1d330a3c419e907fb4015085c10054103054b018b776406707da81c81a89d81d7e66e26a701e75435001d653294f80e6062d81e41d819e607fa9d8c19ee1ac0649828a107de07b81ce02ee072e018b846b067a872002994c0100a9537041bf6067c819ee0778818f42f029fe03a194e010f53aa063dc193b07cbb72bee6c106ae3a3f71a811e3001d3f2fb4f20737340e0062c01c019e007f91cf419be07ef819e81a60a1ec1f29079f81ab4069f018b85f10a8076f8bb07898941878001d3e3204f10bf07207dc41cb9062c418af2e74645b506f066fc1fe373c066f41fbd0679c694287a21dec18a12ba06d841b3906d9d7c01dbd2eb0a0a65db4b072976d2c17f1061dc3bc3b294e010fe873804e8803fb2101064cbb2bee6c100be4183e624072d17f404e90b70629c1a819c19b707eedcd01ac1fe5063dc18fd075981fa107485752dba542190428be07ce5bf889019ea48019085410064315053e58ece0c9641804b0899078419794be07c88c001d3107fec79cbc01d304e42ed0b26fa062066c81fb6 (cond (Nat.blt j 34) 0x106fe42a594a0107dfc183a001dac6cd0a0bc1cbd068ac182210036507be5a34dad4f0db418a6074d179402ea59c12c1a2b6333297a50789ca0629c18aa0d8743804193c066b0197407dcc18362f700c9830041aaf065fc1ef1079bc3a01bfd19bf51982831099a81faa00da54e018a2074c2a76d5281077caa75952812a7652db1b041eb100d954d01ca6439520a051bce07abc007684d8c35323617f7077b5fc8bb4182e07980bbc1bb207ba9cd018be00286838f23523436208d814c50b56cd3ec1dec06ffc1a7f061ec1f38074a418ed063947907acd0a08c1ffd7f12ff77b078fc182d2ec06ec5cccbb8193107ba4033933d075fc28ef394c0d841ef107af07063c8187f7f506ff81deb07d8c18fa31695fc036195201081e35126101ba73640a084ae0bf40075f01d7d33b30cfc1eba063c0187d06ff01eef7f3077a41f61063e0a007643004ec81f6406abc2b41c3707fe41cab0748cee81f2e7f900cd4cd0ce4a075ecce0cf54b01eb8063b8187b7f10779c1bfa07bb41f3f063d887ec0d9654804ec01f6206a9c0372a581067e04841ffc06ea8be0afcb803b65d20106e9ced81ca1437520a065cb6c6c1652b10b041ea20035257702350a4bc1ff707ec41d27266425078acce819f30020a3e00075c0cd0cb148c1da00f10a2b01937063842906dc28419ef067c419f90a507fbc1ff5 0x4008539db801510d0e5442810040a55710046c1cac005681ca90053d673200510025d04c1005499e8010e7a200407d08741080400ceb01b818790050a6b0018e0a965080401429a30050cb429650a040156072004256dc0101c200030758c00829770050a0f4014f071e0010e801c7900337f072b800830ed00356c079c8008de83a8028de4dd4dc8dcd5a81a1a381ea42c296d0a0d81981c38062d818f807ef41fa300c9822041ae710193706afc1e7706bd48ec1e2d075841c65532072ec282d72d0087426041b6a009842104006436f375197155987062070d018b207f9018a000ca8770418f307df8fd01bb50e87438041fee201e7e0a59c2830734061801bac4bd73f4b7078a018ec2bb062b01aec06ec298b6c6c11ee07afc008dcdd8402647c192d063f52981f6800409688500db90))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
