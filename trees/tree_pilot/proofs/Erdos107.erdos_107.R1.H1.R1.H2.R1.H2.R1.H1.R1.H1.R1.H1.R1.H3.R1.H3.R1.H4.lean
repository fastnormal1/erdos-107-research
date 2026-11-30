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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,false),(3567,false)],[(564,false)],[(291,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002d403fb6c4100300fecb10400c60022400af000004f0403b72d01002b003b72c41002b403f6e501002ac0372e4c1002a4036ea5410029c036e618100294036e61010028c036e60810000000fc100ca9820400b100c98710400af00b98750400ad00b987104007500edb6504007300edb6304007400db96604007200db9640403c0326184100d00b98650402c02e6184101700b97650405402e5d841001f00321d941001e80321d841001e01d40261d94101d00edb550406c03b6d4c100700b98550402002a5d541001c402a1d4c1001bc1a40261d54100230006c066009875304006f00c765404006d00c765204006b00b765004006900a765404006700976540401003b6d1410000001fc100edb43040000008f04036e51010120098747040400261d141011008764504048021d51c101000875450404c01d951810110076544040100261cd4100000007c10098733040000000f04021d8d410000002bc100875350401001d94d810000000bc100765260400650094323040063007432304006100743210407c0190c8c101d00543230406c0150c84101100b43150403c0150c4c100d00543110403402d0854100c007321304028018c8541008005321304018014c844100424010c85410000003bc118010c84c1004004320504000000df04010c80c1004005210204000000bf0401484001 0x401620fedca80401600fedc9804013e0fedc8804013c0edca8804013a0edc9880401e80fdb9880401670fea9880401650fda9880401630eda9880401610dca988040084d8013e0620cba98804012b0fedc780401290edca780401b70fdb9780401250edc8780406032ea1e01004843fb71a01003fc3b729a01006b43f6e5a01003ec3b721a0100e0cba8680400f70fedc580400f50edca580402032ea1601003c43b71d601003bc3b71960100000017c10cba6580400e80cb96580401b60ed76580401b40ca76580401740fdb9480400e00cb98480400e00edc7480400bc0cb96480400ba0cb95480401a80c765480401a60a765480400b40cb98380400e50ca98380400b20edc7380400ae0cb97380400ac0cb96380400aa0cb95380401780d765380401760c765380401740b765380401720a765380400a00cb943804016e076543804007c0cb982804007a0cb97280401680c765280401660a7652804016407654280400a50a98328040160076532804013e0c7651804013c0a7651804013a076531804006a0edc70804013607654080401340765308040132076520804013007651080401790a821080401770c721080401750a7210804017308721080401710c6210804016f076210804016d0c5210804016b0a5210804016907521080403803fb7101002e403fb6d41002dc03fb6cc1) (cond (Nat.blt j 3) 0x100de8aee6190864100de0cc21d90864100ddbf950864100dd0b866150864100dcad950864100dc25950864100dbc4d2ea4c864100db6e60c864100daee9cc864100da4bf661cc864100d9ee58c864100d94a96618c864100d8fb54c864100d87ed4c864100cfee94c864100cf6e54c864100ceca9e614c864100ce7d94c864100cdf594c864100cd7194c864100cced94c864100cc6594c864100cbccd3f90c864100cb4ccbf50c864100caccc3b50c864100ca4cbb710c864100c9ccb3ed0c864100c94cabad0c864100c8cca36d0c864100c84c9ae90c864100bfcc93e50c864100bf4c8ba50c864100becc82e50c864100be4bfaa50c864100bdcbf2610c864100bd4beb1d0c864100bccbe25d0c864100bc4bdbd90c864100bbcbd3990c864100bb4bcad90c864100bacbc2590c864100ba4bba190c864100b9cbb3d50c864100b94bab950c864100b8cba3550c864100b84b9ad50c864100afcb92550c864100af4b89950c8641008e7fb6d8241008dffb6d4241009c49aee61d4241008cffb6d0241008c7b6d902410068772d90241001d2ea590241008afb6d0c241009948fe61d4824100abbad0c824100897fb6c4241001abeea4424100887b6d84241005c772d8424100192ea584241007efb6d44241005af72d4424101eba951090401b798651090401f3edb410904062ea504241 0x100fe372a5d64100fd89b3aea5d641010fd08fb6e1d641010f4dcf72e1d641010ef72a1d641010e50cf7261d641010dd0c7ee61d641010d50bfae61d64100fdffb6d964100fd7fb6d9241008ebeea59241008e3aea5924100efc8daea5d92410109908f261d924101091086e61d924100fa7fb6d5241008bbeea55241008b3aea5524100ed3ae5d524100ec88a2ea5d524100fef721d524100fe72a1d524100fdeea1d524100fd4fbee61d524100edfb6d95241007f2ea59524100dd6e619524100fb4f9ee61d4e4100fa0f96e61d8a4100fa4f8ee61d4a4100eaffb6d8641007c3eea58641007bbaea5864100e97fb6d4641007abeea5464100dc87a2ea5d464100eef721d464100ee4ecee61d464100defb6d9464100782ea59464100ce6e619464100dd7fb6d0641006ebeea50641006e2ea5d064100dbfb6d90641006d2ea59064100cb6e619064100e88dfe61d90641006baea55064100e84dee61d5064100c966195064100ddee61cc6410069aea58c64100692ea54c64100ddcdc661d4c64100ce7fb6c8641005faea5c864100daee61c864100ccfb6d8864100bcee618864100da0d9661d88641005d2ea54864100be6e614864100d94cfe61d4864100ba66194864100e9bfad0864100e90c8fb6d0864100e8bb650864100e83ae50864100df8592ea50864100df0cc661d08641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61e590e81015be1e550e81013e61a550e81015c5d6190e81015a661ed8ac1015b61d6d0ac1015a15961da50ac1015a558e1d650ac1015861e594a81014fe1e58ca81014f61e54ca8101585d61cca81015916a90dd94a810168d6a10cb6c6c100d9aa52d86c100d92a4ed86c1015f150ad86c1015ed4cad86c1015e55f90cad86c100cf2a52d46c100ceaa4ed46c1015cd5e10cad46c100cdaa56d06c1014a61d6d06c100ccaa4ed06c1015ad8cad06c1015a54cad06c10159dccaa46c1013fd3e61d6586c1013de1d2586c1013d61ca586c1012ae14a586c1014f1d0a586c1014ee0ca586c1014e5cca586c1014dd4ca586c1014d54e90ca586c1011ce192546c1013961ca546c1011be18a546c1014b60ca546c1014ad8ca546c1014a54b90ca546c10119e196506c1011c614e506c1012de1ca506c10118618a506c1011ae14a506c1013f60ca506c1013edcca506c1013e58ca506c1013dd4ca506c1013d4ca594681013ccca194681013c4ca190681013bcca150681013b53c90c9d86c1013ad3c10c9d46c1012a13a4c9d946810139cc9d9068101394c9d506810138d3a10c9946c1013854c9906c1012fd3910c9486c1013890cad82c1013810cad42c1012f90cac42c1012f10ca442c1011a61e5842810119e1e544281012d90c9842c1012d10c9442c1010affb6e1a41010a7fb6dda41 0x40672c7db95a0406706a987db95a0406a787da95a0406a587db65a0406a387da65a0406a187d965a04067fa87cb5b04067da87c65b04067b675987c65b0405aea7cb95a04067787ca95a04067587cb65a04067387ca65a04067187c965a04067462198c765a040622478a97b65b04066ba87b65b040669663987b65b04066787a965a040629edbf64b04046eba9f64b040625edbf54b04046aba9f54b040621db6eb4b0405ffdb6e54b04057075edc4a040631987db4b040635875db4b0405fac8db94a0405f8a8db94a0405f6c6db94a0405f486db94a0405f276db94a0405f0c5db94a0405ee85db94a0405ec65db94a0405fd987cb4b040621875cb4b04046b76cba4a04053287cb94a04053076cb94a0405f3987b94b0405f7875b94b0405ef987b64b0403fea95b64b0405a3985b64b0405ef875b64b0403f8a97b54b0405e5987b54b0403f4a96b54b0403f2a9b654a0405e2876a94b0405e3875a94b0405e15bb875964b0405bc5b9876954b0405b7879654a04057fdb6e43b0405b3987d53b0405b1987d43b0405af987c43b0403bea97b53b0403bca97b43b0405a9987b43b0403b8a96b43b0403b6a95b43b0403b4a9b653a0403b2a9b643a0403b0a9b543a0405a357d875963b04057e57b876943b04057f579875943b040523865943b040575879653a040573879743a040571) (cond (Nat.blt j 7) 0x120036a1c010fca878040369d941cafed6a069976d2c10ca65280405a757d1ef4bf00fdba4056817c13a03a21ea50e810feda88076a7ad2c1015e0f80bd15c81c0321d0e011ad4fd62f3710fdb648053c01d90c2013ad67d5e94e15b056d33d5ac00fc984043f250e01387947f54b52d403259041c65db4b0725b6d2c1c6feb4a043f194a010fc965806e594864100e859b4ffc3f218a013b22e61223765605643300a87438045fc5d53bd38c1d50c201620376060ca8db6b043f21ce010a86438046df21b6d2c14fe01aafb7ea628101ca32b6e628101a9f2b6a628101c932b6e5e8101c8b236e5e81019baa32e5e8101baf65fadac101ba725fadac1019a9cc21fb71a8101cba1fb69a8101cb21fb65a8101b8725f6dac101afea5f6dac101c9b21f6dac101c92a1f6dac101c89bfe61f6dac101c8321f65ac1014adbfa1f6e9a8101b9b2b6e5a8101b93236e5a8101b8aa36e5a8101b831f6e5a8101af9bd21f6e5a8101bca1f6a5a8101bc2a1f2dac101bb9bae61f2dac101bb2a1f25ac10188a9f2e5a8101881ba21f2e5a8101b9a1f2a5a8101b91b8661ee9ac101b8aa1ee5ac101a9fb6fd96c101b861fed9681019d2e5f996c101af61fb59681019c325f6d6c101ae721f6d6c101adf21f656c101ad6a1f656c1019a325f596c101ac721f596c1012e5abe1f6e9681019d3236e5681 (cond (Nat.blt j 8) 0x41897f1881dc91b90f90c90806f858002ea5dc13a17c3f42bc8ec8c56ad5fdaf41a329f6dac12001d4c8014ff3a55370fca73806e9950641eb65419072bfada810ca653804062862a4294653795f76570f50a72335a30c7543805ad10bb1f6196813f52275757de3e70feb9480559803fae5010fe9438043d1a00ed947054cc03aea54100feba4057dd0b5bf46b5dbde857ac321cca0126627e2a053600db43106a57ad2c106906ab65eb4b071f6a5681060c7feb6a042903f1cca010a86528071f590e81c7d953a042975bfad2814f40646b00650660670c1a01a41a81ae9976cec106c004d01b81bc1c003fd6e917f4313f5479db6fe5b04da8d91aa09e12d831ac6aa1005e53fb17d6e7110bcfcd1dcda4d8d9f49dd59c021cc8011aa6a898b643a0405e23fa6ea42a33e6fd63652e0fd9438045e4eecfd55c57f16ed7b803f6d90106b0bc0b853a0fed988041a41ac29d90e010c76438052847cf1ff6da815620fc7508059ccfb419327f6da810c9643804025908c12f23f6da810c864280432194a010c86538050b994ad06c10684e70764108056931f6596810753208043f6d0e011d5b405ae3f632a607914d1998025950413e36af4615be6fb36f00fdb84043f618a013e36b35e66e60610661fd5654edd95eb4b0765bad2c10fd965805d0fd652807597ad2c100ed865043fb61e01 0x58b81fdbe97d19e859036b106089fe9bf9bc86b05a01dd8816e83a1bd850a93265f25f05ee2e219ae47200458b5d07e6f95f36791630ca84380418d9e91a99f1abc84b05fc17a00ca876042b9bcccacd5b5186a418380e50c7532804294c897b97b17a8afa9dae52c16b40feba7806ea3a52c10002d951410722002e591c1b65e43b054fd6c4cc5e841c832594a01332c96fe4b043f21ca0112301c94bec5f7ae59524100d061f01b9466913366d6a073572b6f1062917dd7d45ec3fb55201b96e54b055d485a5081f8becbdcfd41a40061ec5a04db21f54ec14b923520021cc8813f20a974280432a0ca01a8b643a050ad101c897c9b997b07f802e594411cab6e5f952c10f212e00189eb02a5984f9464ad46d1b716513f12d3e33e900ed965052c3b59506411f997b654a042a5d0e01019b1fd98e1d1225600ca873804efc3fae62016e20fb00c87340403f2a10131ed0036e99014a75402e994c11f21f01f60feba88050bd1e49ec025d84c13663683b40c8320805b8432a5ce010e2327540a045e72a7f9ac187a654a07f9950241014c418322418723b166066a00dcb610436b00cb6548044e4824a2752f30bb014b8182f196e850cb6538071f6d96815643b44d9f3ae59064126d014a8182b007532204186a3a953f6bb13300eb96507ae594641eb65219049739652a04ea5abd0a40631)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100b954504187f679198de1ea54e811620a806d00c7324054c9842c106093b658424142f01a8018320feca88041d5cd05e02892f7fad84241852b61b0654ad86c1953b61b0432a14a01790ca9e64b05fee16a50e811a6728531a041ec02b677466e00874360418402e594c13606a63a25fa061844f9bc86f0ac01a8182c7290736d9a0df801d4c9810608d92710ee16b2bf6af57100db645041cc0365914163b47f63116a33fd96e43b04c6eaed941090654ad06c100953200443b3439d95e43b05fbb1f654a8101fc0c06e2ac2cd3832a4ca013673eb729531a05ca4c4281531640b040326410a054d90428195b632a042a58ca013a5dca964904321c82010ca97280432a54a01729530a04ce8000b9645058b8d9039c18c031d4d015614670c7320806e5904241325410a0407f227573362d6b317d71addba9bf8032e5901060c9cd9ca878032d94a010ad0ab0ae6375f15b10c86438059902fdb53a33c6286262f82b26ef0c541080403150901a86b94b06ea1042417ba0ca86580594a106c101ab43bc2b81d01b418512670a973280460f87328042f87c48845dc03f6d9c1b97e43b07597f92c15e600b6d8dc2a01b9a8c5b43a5ae8ce592832ed3370b2625223b95e64b04000b9643041fae5ba52c142f5f332b287fc1f36dbf92c15e0b95e43b042a54ca013644a60ca8728041ac8ec0092 0x106a3e852a5d4a05a81bcd8018eb77e26816833e06b22f0ec0ad362060a8cf1ed401d50c011ac2312fd17a6b15fd7170a95438057eda960905506582c14b04a816c327410a04020ce818e71e40f077c2f22ec2ea2a06b200d65330403b65541064a84ec19afd5e543a0403fad541d65e43b0403f951416b401d3bb32f0e9062b5dd45b481c03fad94115780ba89813d803b594c197b653a044d839c4d53ebf995064100192a0ba07b7818220e4062a05a32ffb5a810eb65380436d94e0154ecc025d90c132a062d5da08c9e132328547e4cb1fd0c985fd91344f24f45e81c36a54e01eda9619044dd1f13a84e07e8c9d8428187a954a041a6552d86c10019214ea37a1f72a54641ca9d65b04025d44c14a3ed6510904c9d4428112f004bc32a5d201473739542a05ae1cb07b8ea1bb9509842c1009543005ce5082810ca9438058a002f706289cd47fcb0ff2f500dba800479428818cbe0bc9ce16d81dc02a59141eda964904495893236a5e813f31680c873080418621384a61344e072e009653205499042810ca953805ce5482815ee001e5a2ed7ab6a50a306195cbdd8996333793bb6bf102b01cd8128c87d43b076dbf52c166d00ba9ea1a8960765cdd9af0ef8ee17f18c018771747281f2061d5cfcdc8ef001d50d010075426044d5aa9aa018382a6c7db85a044885fccf7657992c1) (cond (Nat.blt j 12) 0x4ac8aa46a9b63100b80ae98c82a194601001833063d01a6d7ba0688819200741a4060ac18e63261a576a16cfeb6549047d15edfcd8ac18e71fa0ca7328041a6900652150401950541005410204bd48ec5d46063cdaa54f5c123ba86549069f650e81783fb69e01daeb98a04006a6222f02361704aeed96549049c85e45e9cfc02e595c11607ff0e83b1f594a81c7d943a0658ad06c100ed945043e3fad04241729533264268c7d862a048889a09b5bd89a49bc18b226aa65d43b049ac00607e07f7067e5dd1dc9dc1db9db15c9bf818681796a62f26ee067b818ec6019f51f70c87428050c51bc19b43ff22b7392a91684818bf56d473128421d96e54b05cd31f6a5a8118906384031d0901c7d962a071f6d5281962b51b05eb40268a87d54b076a7952c12670158c18b57b97ec7f413b4f5728651a07b6544241c86d95b06a3655281122c7da86a06a1ad52c101d8818362e0067b598819baed9651906e594424156e0763208043d9ad71f658e8101f81cf418312bb067a18f419b553b25ea5ac54c401d8c8815fc6b2088f14b855f601cddce5cecf9cfd49c57f4025944c11700ca963804194188072247006a263ca9db6b042a59520101e84d8ccfc9ac3bc2c01dc19aa16b365286e01c868437357333ef0609c8d5ad549c1992b772a5864100193d3c1d419a8206d85fdae43fb59601 0x110196d4ed07a3672ad065d41863633068061e01a2e2e2069a7d953a047cddd1a064c0f4ee17427e3241e60775ae065900064a42fc28019211ef061d8dc47c1ed53a5d9c01d8c981065a9f893c93d13a9a6763642aa1b606c065c81860630065060fb69fadac13c1a2a0650631f02ed5c2c8b94b90c1a92420781715a727b3211e30745ab06584013c0c7310804193f0053103040194c5014e70d86528049db61bad2c12fb728641a046f001ad0b5063061b0d9c8d818396e3738641a041a8bec294aaa196a52c1001d504201c75db4b046ec5e85f45ec00658c182f0af070063c599c18f92360feca78046f9ec9389cd81a3133427a1a670186577a4aa4a82f81d2f8025948810d9652804a4f076a174ed9641907b6590241ca9eb6b043e05b44fc9905b85892a419c5c05a407740a8069063a86e06e5df92c8466032e2741a0060fc182e595064122596d06c1063d81905cc1f05c5cc01f40069c829419818e71b57a963d17d06094183c581925063dd6b41a7e069f1733723c7eb54010c41c1746d52e92e01a3277a064c0f44ad0ca0ad4d281884e418080680a96528061ea58e81eda954906596d0ec10096327043f818ef0095323040065c5694325cca01476063f01a73308cd8d9ef92b15e13804d40064bdff57b43fb26201060c725bad2c12ab1ac758cc01707fa060bdef3fad0c241)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x117f637733170001ab01237b4144a32a7ad2c10a70a36356bf4f1373273001aae1448418bf12806ac4aa1f9819623ba7b2062b18c1bf0ea83a4196a274220062a1630c9840c49829828828d8d0399af87d4193437227a2725fc4f0dca941904062e1222796fc2aa001a3d6b372d631004907f019be0629018a82bb087320804021cc9013f43a437206bd819aa6f66ba2e7066898c0196efe54209041875471972b51b065ed90e815230097320047dc6e19980068ec4d95a419671f57670fd066c4187f66f0a4061f418a1625627feb651905bc002d9454100b641104dc003ad918100eb64404de89fc2d8325d0e017f900b6423049881a42a590e013c1b5bac9a01923839652a05bc89983f00066c83cc2b0187566500cb9860432e1ce011e973b52f0668c1a7a068d81871061d76d94864100b65230402d9494132d2e637036c00b75270402d908410aa2a313d23800b7421049ac325d0a017a877e0a965380439c18f713d72b11bae0e590a81739642a048e48e83bdb9405f013966613b2390039429819271f5061f0ddc7d9eed3c59f4dacac5fa46f5db53e45d4197710c90af53d5e8c6b4b80afcb9db00feb4504289e984dc68c5dc01d480815291a70038828c19241f27e64f64f876a061e4dd19e81862101dcbccd9827ae6d2f9498cb07a000e11f11f27b7061859e4192b2680700754eb 0x5bf01af566667066e1f555bf880ed8628061976d2c186db53a05db57ec006cfdd432064bd080196a7fa4d488186857e222068915f1de019e236d5a0268368422652941b0402e504c176a18e810d818ee76c208bfb7eea28120e0ed8658061b6d0e81863db1b05a9018b6001b38061855d4192a0eda878045063a0010c40c12280763108047ba8631904044183c0da9438061aa50e81edafb9b043218ca01fb94109048800067fcb7e806bccd06ad4183a06a8c1aa1069b819a8065e8196847c064cc187406f2ef6f652a061988a0cb88c41a68064e1ee0182026b56c060e01836060c94993d12f138018ff00c6424041939067a7b7ee1e8177eb86f94b0432e196017a4067b2971d8a81064a0e94ea49901937ba8f94b0499bb7ee9e81003067b800819ef001921062d84d867be06ba4306aac1830083dc1c81978069dc1a64065f819707b42662e57f4060e9d81bb0984c9089ce815888fc182e060b13f12e018f522822922a22b067908b08b4015ef41ae800874340418b84261abc87d54b041a657f900ed5450401312290679418b36a30b8062c418b5063a01aba398e4ac567257ef3a73b73b3065bc196b2fd0f227d2b83e33a5065cc2903a9ebdf94a1350d9743804500ca97305af5cb4b064f58ee0e550a81b654109049fc4d4006ad4ab01af517d0cdac36594e0106332d1294f5) (cond (Nat.blt j 16) 0x4ac81fd7acd10000dcb41050c95d419a8002d4187227a069f1af133e5068e81b6b06499f90c445632b40b05762f443b61ca01653b41b053b4006a980372d8c100b6535061f2d8e81c8db65a04197f001ba8729631a058981a68002a818ad063ec02614c416aa256f862a4314a58c6810029dab81abe3b200c8654041ac3214ca014fe6a67360753108041ac3b614a0185da43a06176d8e8116176d0e815b3063c43258c601631b40b04007d06280187ca96db4b07b6bed2c10eda9780400797323f83c183606f53e062916e03c41a3a5ba23e57a65cd01b2b7b806d841ed07b40087641041b2c06cb9af419e53295bdfed764904595d9bee5952410ed752804183e2443ba12973e229060d372a5524117f46b0ca9628049d4196516406499e88fbcdfd2001c9ec4032a1c8106594196374191d76a5281c8da96a0436a58e0137a060b44d85e4727067306484006d060e0521df1362a676a8db53a04b80006b060a01854c018765aa0e3068b01afd7aa06ccc1b4021d504106bf8197743f064f10b4e060d4183f0ca853804dd46064f44c432a18a010ca8638059b01828345c9dd89a6a176d2c1063e5b0eda868056600064439064d909c1971060e4dc019ad694a4186f5a306bd9e8c1af83a943f0ca063dddd5dcc998b185bc3b618e010609000627ff6149c186d5a10ba0688d58c02e55041 (cond (Nat.blt j 17) 0x128ffc19eb4f0363064a18f8b8819b8007654004183b7e75a72c3a9d4a0100a752404029d4d0106ad029cc82012fa2f973d63d0a36819a9fb61a811770b9a86cb4b042a194e01003d01ae90ea06ea01ba6060bdeb5ead7d56e419b10b4063fdd7af6357a30654019e2066bdeec500dcb43069d72d2c1a76cb4b04806991cd8006b943c018ad063ed8c4ad41ab700dcb53041a687fe0b515cd1ab01a6263487db53a069f2d4e814e007800a732404e06a9da6ef003ac1b6b06399fe818ee064f01a700a75328041b66a7cb65a052f1b3f6605fccc419998b25b50ec106b00a8724060a58c681069f4006ae839418a20bb5aa063c1898aa81aac39dd165a6063a81bad0e706ddc1f1df8182006e46407b06d069a88075066e4c8019b70818e87f417b0ab63e6ec3f22a3645061003901d019b6066e018ef069a589cbbd894b56b3f4a86db4b04dc85db4b042b82b5e6e92a0a85b43b0418e000fb9450419bb7ee628179d001ab30be06f802d168c18e95ff1ddb4f0663ee0698dddd0f41d17f5dd4197b7f94231029019717ed0ab2b242e6c2b03258ca01b965319041821535002ec1ab006db5e902c568018e65fc11da8c0630e75328055841a3f5fd773439070061dc9fc1aa157b062fddbc1ba20bc063504062f42170533001aae0b9062f02bd5f802e590417672418018e35f976d1eb769 0x401720700a707106cb7b67ed2c11f187d943a042f8006d901b6316f6b807c471068f55881a2a064b01c3717107d62c068b12fc1c81c2507121081ad0c23d6646a0064a01938066d0196e06b99aea597ed2c11fd069060fc1a87cc1e836194e01a8c953a041a4db41dfb63e5ac10ea8328041fea3b65a8106c901a47a41a82dc0006543104193c0a75438069f259681001b3816406ce4588199ab41921070b05981c98841a214b4067068071466068c94dcea8196f06fb81973070b8fd5aa48c8192d36592d46c1364fb964190418611e70a40741f106ae419a7c9db54a061f2d5281518068c83a9d0a010a741080419f236d52810677b40ec8438055266feb510904d85d2194681c86eb5b04006cb41b2c1386a1063d41c2013a0665f5067d52a1b701950e81a2652b37e0708801d9098106be1195106b981aae005410104197b065d6e5bd52c1077181af0282a1c82010a20073202061f6d528187db43a05df0197e00029d0901a7c962a069f2d528122a066e0012c064dc6b1cbe506d42c1dc94109041977a7c943a061b6d5281192001afc12766c670510a419f54fa0678818e406fbc4a555e4067910e82ca5976d2c1c95db4b0419e9f254e810ea7328058a7ed96a04c06af7fb6552410e387d953a04c06e2c680006bd01af30ff062f19a01be7121356f019bc46f00cb9660432d90e01))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x401e85b15f95ff070dc1cb2066ec19b7066d419b9532640b04df419bc63a6226325ea5e462c62a068f01a6afed6109058fd0e41a31fed6409041aa206a81ad802e584c176f3a0ca7d65b05ed3276d4e812a606cde9f6d4e811ccd043616ba766068a8025d04c140f0874108051006f8633420be0a060d5caa54681951b60b0401bb260941b60b04700dca91072a7592c1feda96905caa506810eda7280403ae3af729541a05a800072d06c96bc36d50e0173a324a54b61b05506d82c12e90da5428045ecc93b6bd96c10c93108061f2a5281069c1ccaa53586c1379329410a0401a8071990f5f94197d06bdd0e402d944c10629821447e8061c98c83a46015ed5b40321cc8106ba801a4fb96519048c81afa067a19e01c83943b61ce01001b7606dd468419bc4f10a40a5068f15c81a790af141a6f064f82b934a306c995d0f9c19ac6e26e43660b806da02c1d4f5fb96539048bc1ec8d91cc50e2225065fc2ace84f07824a0774182cc7a3341b3b4ef38006dd01b7306fc85fc025d91c1066c41a394ee56f4f5066e42842881af5069d82b29972d2c1069ac1bb6061d01868060d9990186e06d91847f066a194f122c0781fb4700ea652805ef488429c2a1cca0137c6ac065e803ed9141ed8fb6b04807100dc94307727ed2c11cf0ea8728043faa1e0106393abf71a8106cbd38e9f194a81 0x549c9b819818be7ba070881d018076a4062074a5dd818f6069071841af86602f5140194c541066841c03254ca01064c84d59d1ce550681067069008dc1aa8068e8196676676c7f043106a427068531b40b040070a88d41d23074f06067b1dc01cfb063c002a50d0116667506bbf2a750ec1ca9db4b07fb50c241072c40230074801bb11c02a54dc100a65330402a595810c1c3c062e936a23a300cba80041ae7001c2017c33e5f806b98006ffc8a81cfa06ead7cd9841c790a954180598918c02e550c13bb0638c1a3313a66906b8f29f6d6c12eb18192033a6a016c0a82bd00965350468c7e41a29068941873b963109056d04801aa45665b67a86720b5ca6d43b04bb5ca98c68106f0088802e54d417ae3be2b717e67a06b334069b018b0931b60b0656d90e8172a931a041a3306a679a7db43a0401fc0a21851d3a08bddec1be323006ee55073b01b7d5a95e5633073c8aac867563f06adc40ccbc1c2b063d7fb5952413b83714350198cfa419713e5007e43a1cca015a507e0d87328042e1cca014e222977506ef48a81bb33c1ce606ddf7195064163a06ac96d12d18c8aec1ceb0738dcc018b000b54130436d4ca015f806488ab49063b18bad94c4241fb653190421cc4201edafb6b04025cc4c106acea4f6c6c1a9db43a041a6b060e401eb226778772626c9db43a05f068d54c6d82c1) (cond (Nat.blt j 21) 0x439cda29f594e81001c772a26f906f8d106fc43f4fbc197b0bf061b4021cc981070f8187206fd9bd01bf24818ba4fe070b01da196b653a0402594c0106fa90ec1cba063e036e1ce01064b5dbd2d00372e0c100cb980041b394602e906b9c1cab00dcb6705ec81bf2136006543004280037194c16a6143fcab129daf0f841b3406fd02ddca59068133cfed6419069f590e810bc3e90b94653f67fb0ee0e8103999cc027506fb01862062d81bbc4fd3e81cebcfac1b30a8c973a0483b10e6f6541090438d9c00071989c81c67074c0a527069941a3f0699dba5b959bc1b7f00cb984041bb2072c0ad8706af0196a0648002dd84c10ad7fd761062a4183f060ec183d062c53b41bbb06edd3e0f8d3b25d2d86c106ae02fcea41f03872a76d6c1065f4eac1b2917c0a8320806a32d0e81001c6026b074a43520069801b78068f9b8818b01bc6a60db654805ad43a41ab30e61ac06ebc4a53f1da54b802690749c1d337e80ef07307227d07453527c070c19e81c26063b02881d39074dc1bea06e541c6f6b266007006c9819e0064e1e91aa0192400ba547041d99b41a6d2b432248e1c02550d0177ca95db4b05ccc1a6506cac3b47b3b67edac195da43a043b654a01009883654ca0143143b770a97db4b041a3f06c9403ed51411e5ed9fb5b065f690e810ed972804023b26f06fe01cf90e1065064 0x5ca994681136169b6d5281ca6db5b0432990e0100b9c1b34067986f46957d402e606c95d941b2b0eaa7db54a04193006cc8006eb8b901b2906cade065c41cc1c3313f58308be16c0bdc1ca16bb064edeec1b713418e106bf4192746465a31b06ea43d80072e0b8c1c81c6e0778c1b2a0ca9548041a3906ea5c065bc8cdac41b7f67506c9c306cac1c3113d075f41dbc063fcfc01aa13f33f17b9067b4b0c96538041afa0c00678decc18fb2ff001ba9072d0afc1ba664196c2306ae06df01b81c2e13a441c6a076fcfc559cbbc21d0c201062aee9948641fb6521904a4c1b3b0ee652b10b041ba0439520a06a76d9281439001cad2b806dfc1afd4819652296a706dd59ac1d7300764300402590c811ba0096434056f0bd10d5ea01a3c4af53d009742305d14b9c18f106284c8cf8f25b6c6c10874208041b31642b10b04006de81ca52b006bbdcbc1af528193d22167f06db5f06ffc4ac02ea59c1064987a9db54a0725b6d6c106dc89ba6510907ed9442410da6538042f002a9076ac1af6066a1906d42c1063cc18372750bf1200fd477060e40071f0a9d606fd84881ce206480b06fe1bf9be8fd0846b301be8072d81af20668092f406d9180e406fc818e0061e018725241c187007190606bc01aee7a07aa5234270a87428041c2106fb41cf562d729651a04187206d83fb5946412b70e2)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106fdcfa9db53a05480007494cc01dee611a59e5de42fc02594d0106f0a90729802d950c1067a419bb27f6fd06fadb841c7f066a41cb3072e4036d450106eb0036dc50100b53110402cc40c100b51030402dc40c1654b10b044e0325c420100973110491cce019720d49cb062e818be329510a053cc006fb4c8cb071e81f42c81c7217e0755e2654b41b07ed950641068f81e01a30329540a044c93bc1be5135001cf42ff076ac1e419ac2706ee06ef1ac81dbd1d0e0cf81c76564064f8cbd906c42c1068c45800073c8bf42b01ca8077f41a78077141c7406ac001d5080106b56106c066a49b5bac1bb96af076e90d4cec1cad629062068ac02d040c10053201059a84f0cb4da41a2d5a200be41cc19a60a8072901df9069d01c6806d89618d99ff03bd9c002a1d10106ca41933064c41879070bc19ffc76db1b041c2c06dd81b26742a10c201437520a040073a4bd01b87064c45b819f306684995b8c1bb1444f01b3377306ce428c1c6316f3e2071fc1df40719c5b59a05c81ca7061d4b9d9adb841baf5b00a70ca743804f0eda7380418b173a952a072a76c6c1952b10b041b6e001ce32ee068065ec8fdaf41bab2c4d81b37076881b2d06cc41b3307d070f45a41c61076e05d03dcc88c85aec3901cab065941ba97675aaca9d54b04fdcec4329d0a01064bc7c0cb54c86e0afd9ec7138 0x16fe423070b819aa6280690e017b001d3d3680f7073b41cb71e30e243606cc53c42a01c01cbf6c1a234e6072f419f52b9737070941cf306ad43917c0206ee41a775ccb81925063f4f9019731a737b1bd065064854dc0070c41d3c079a4d9c1ab45ef0f6073b01cb61e20e143506cc01bd39539d3c01cbe06be819f42b8736070902e5adc186630cd0fb05e189819c1aa417a0be1794e3070b0de8206f9818419b406500517a1be535001d3a3650f406d072f01a343700a5073c01e6506b802fc1af806a073a81cb41e043306cb938c1e2347e067c8ad9cd01c226f8077d5af1ab8f13b7ae07489395608db819a63ff385069d0a6b5001c2e074e4d901df20be067c4ad5ccc1c216f7078881b11f4e8c1cbb0f3072cc6fc2d8215042011a56220631a40ba175a94db1b041c27001c2b3610f0073981cb01bc0b30bb00ba657041b27067b54e8186d6f506c941c2500fb65507b6bed6c10fa97da53a04488007098cf02d81901cb33655a10eb0e3072ac6dc2b86a83943dee9904241fb64109041bff0da6438045ac0070881d2d3380b206794aa5c9c1bf56eb3f236b0e70738c1e3806acc1801caf06badd0087424041cf4077d51c1ab84b5a81e801a260772819f257c072986c82a41cbc078a418f4063b002d904c1061954c02c82fe996d06c100a964305a902ac1ba5feda64905946d02c1) (cond (Nat.blt j 25) 0x11ab1aa5a276e76c070f0dd18f5cc119446e227c663732ca6db4b04a81ca9906813f51eb001d7337e12d073b47e42981cf514fad0b43066fc1cf10f8068acbbc891dac1c3963a46266a775071068e44c4ca46a1da4dc4ec5546c0748c1bef06ab54cad02c142d1bd074c87a431e1001d7137c0a4073cc4ac1ceb1f70cfa4c9d30f606f068dc1a292ed46a0749c1e7c06bdc1e3f074f41cef074841a672be1fb7670609cdbc1bed06aad1b4193942c32a074c419b9951b40b04885da01c3663712e43f1bf1bb1e700de83d01a277352851f91020609403790f306899cd09144a01d24079e41af40a1073c01a683c5bcb2663ec1ff066d86073a07d01db4067c83f01bea06aa01a194ad02c1064bd3c4ee84b00075b0ddc3c41a247321c03b661011f50ed9838044901d20079d41af007d073b01a642c5ac72623e800a8734047e900b42e5763070c419b537d081bf306e0ba5fd3b6128003861d36c6c1064f52bc49803710eb067f81e41ce80698071671f712037cfed9649044b0186f070066c4007590dbc3a419fc2e073e070b01dc1ce6068f851b70fe0af181b225b4072f87a81daa067a03c83bc1abe064d21cad06c1072bea5b6c6c1069f01bec6bd061b0eec1d5082010bc003e8dd820c4001e640749cdf80070cc1d3e3690710738038c19f62ba73807099bf03e01cb81e40bb563241a2c (cond (Nat.blt j 26) 0x13b25f818ecd7d870758818a0201bf43b5073dc93b40018c19c1de106b072d8fb0be81ebe301cbe07b90b076b418fd062a41ca9061d41dec07be094f6071ec1d257af0c865480436e19601070957c1bd49aa18ad06c13ae7687aa00b941104eb8e8448402ea44c1074f0187a5f0652a91b041bed3ae3ad073c2e9be52c101f076e4184f9018cbc81eb6101cb607af0307694ad018f5075b41a274a9064b5430ea819ed09e9d2d51e98075a4c98cc85595189d87763200060076e1e3e30622f107aeddb2d0a810768c1eb487cb43a041cb3064a893a70679819ea06fb112b1063c9bb10064901d66192c9532332f0ed8328052460f6d0681271a8db43a05cf432a0c60101b3bc063b41d257af067a41caa3b073b3a537537d3aea86b43b061aa54e813a1060ec1a7706fe419270180728ce3b907aac18ea5b700ba943041d2d00b941605ea9de81bbe066d002e5454107291b841cf173577706ff57d1be01d2da65b94b0418704380ed6528041cb2edfba6a04ebc006ef4de018f5067841d37001aa0062a01d2806fd803b087a962a0436a58a0137a3a1009e4ce01bec074900081bbb003078cc00c93ac0022018f0004079c000c1e7100537c00406d8800c1e3a002078ec0075dce884c41d27073d41cf11fd0fc068bd1c0bcc1b6b0aa073e44a5924fbcf8ccb50c4025950c11819e2426227 0x41da007bd41a6c06fa14cc1b342a74bd3bc06a80ff0cc8fd45062e01cf76677a8001fc1f829c2901f418eb073e818b5607626965b94b0402619041065bc1d7d701ef2069a41cb506f941b31069f52e8cbc1cfaa7c843a06ea194641073c832a192017a2001e01cec07d077422075dc19ff070a418e706b481d3b070f5c918a1fd41cf07a17e3660062c48076dc321946010ca65180430719c1d77062ed28c1b03b594601073f41b4fec03fe072ac1d392c36a55201fb9510904ee0fbc0074076070072077062f81ced062a1f881d21317801de2074d01c36621062b818e01033b900ed86404f881bbb06ddc1ca9525067069c418b5075c4007207406f06e3f92418be074c81c346fb7ec0739dde18ddee97fc01d90d81075b41bff1dc8dce81ca709884fd0ec81bb9523069bc1d6f062cc1901941980073841c8fdc18bc06e881d908201075ac19f37c1cf43bd479865a91b041af6075d81c7686a954a0550a442c10019c1a41b81a01b4fc81d2b070b418b76f47e507381ecc4ac02e61141770062d01ce3061f9ee01cf775c843a056d41db75f6075941bf706db5bf17ec1be55f97203b7068fcc071c41cfa2c0077901981a81b81cb93ef2fd062b01cac07b9c1ee10db41080418ff381ce00c1da32b947e075f41d277b57b126e070a4bec1cf45f476d7af6f075cb42a04498b076d01b6a)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x107d8c1cba065a8edc206dd06bc1a28572069f8d94f8c39c398c9c2e0d6e9001e690eb4740f30e9072e41f623a63350759909919c79dee4c99180c06b6b2001e680ea473082941ac43a1064c01d305a3201b7257d0c1a400619c18350759000ed0f0079983a11c428c1a402e505c100965150402e5844106d9c1de50096545041ca81c537b064a81d2a066e0da4da15f402e5444106daf7259464106dd81c76066b18c01e3200b965505ef8ba13e4501f880372a1417e37e4001e3c0be0e6076f8dd4192407490ba4b9c0078ec395198dd0e0086524041ca0071c01d20612008632005ae0b7a987a643a048c8390183a7a5074d5e90037219413f47b14350ec65280723b69a810ec8328043fb21e01c8db43a07b3f69a81070ef6a7ed2c1001e2f43a368865cb4b05cb0fa43b2a1e01074a8fa90ad090036a1941a8d943a041e5ddc1c357782e6caed96a0400b34340065320041bf206ff18d539e1f258e813e50ed9638058c81d23424fed951905eb0ff01a65a8d953a05a8c00ad42e0ab070e4196d065bdcf94e41bf706fb61f254e814e13e0073fd08323658e813f86b33e00698c00788028829d0ac2a8280cf41b360c1c36065a81c7006a8819202ec2eb536334073f4c8dfb8ef41cf92a906fa8ff9ea92fcfdd9a6a36d5281001fc2802a10a42941f99063b01cfb062d827ec6270c1972 0x41aeca7c863a041d373b106bfc01231264a7401fc1cb2067a19b01e6e077f819f26d19c1ce206106d89ab4e3427fb3255367b206ed050609801254a6077f4f681ce16ac341f819f146606d841801ebf077bc182514fa0206f9c400485294490e07381aacec81f41cb0067999a81e6c7b17b06b046d071e91a8f8ded420749077b3470074e1fa80342d81f15201af11d1b51e004a31203e5072b819e2067991941e2846143707190b5ae6a5001df959c07aec1821077ac807a081be31c00fd1204a10793e207280a075f55072f1a9c83e03ae072b019e2666079a02cd27ad7ac6ac071d9199ec4ff51d9ebeea190641076919801bb1467468469864db1b051cc1cfe632910b0402e440c1011f01ca7066ec1a7b066fd0f91c41e2167e5a7070f50e90d93fc1e41bad463003dd1ec3e83e01df210f072d9a84021950413a777c072067950e81b3537507ab540729419b94f2078ec1e2f07a56053a06dac19bd43c561077fd0b820ee3bb46f071e41a7f06aa42fc00f50f8479066e13c41e3a3bb43a069f81d2c7be46a46546c001e6d0ef0f44780f70700728c19b963d078fce981935074d4763c3dfb0606c941abb06785fa03a03b04077bc19e34a596d52c137253d7cdcd4dc1b3206aa926eb79ef099832a54601061b48c41d68428003c43b11d43c83d019be3a2101ca0066d13b41e36) (cond (Nat.blt j 30) 0x143c068981b2643d0bc3ee7ef077b9afc1cec06889a981ea8233065a81ee10db84380402e1904100ba647041ce306db41de2076c8867e064dc1d7146306b950e01da343c067b50f41cbd464004cc2e01bf4781936076c4013813b07cb402619441436068801b204370739819fc7eb6e66a007a88193485a963a052959e01ae1018f2a5bed2c1075ac1cb706afcfe19d804b7076ad1f8193006da0007aac4b41eaa1314b63e4065cd3e82b81ce1067d5f07bdcd401cff073f41cfb7650ec308077fc187d141e636bc00c8702042079a81b2c06ca0cbd7801bb4071d8eb91bd1cc2c83891f01bb6004c04a52d1d0ac072fc6077f436ba29bc8e073cc1cf9073ec19f352c079d420ab3ad0b706aac1aaf46d4754a85bb4a647b064d4012f4b3702ac1cbe141dfc009643105ae0c073e41ded073ec1df107d9802550c41067c14a41e72073f81bb0951b50b041a6306a9c1aa30f57be3a6004984904b92bc56ed241cf4066918073e03941f63073b81cf60a7101e6406bc819f86b50ff37b3f10d28c24703a847806eb81a62004a81cb9067b54981e6f06acc1aa51e80b10a5004b01c6e071b119d5856d01da1004ac2901cb7067ac1bb7074ec1b235b7071b41c6b4665600a907680007a801e7f12212a120127141cf0066814073d03841f793b9065a13bc032e1981061dc1829075e0cf002190c41 0x16ae066881af44ec4a14a34a60068c5e41ef907be01f7517b52406f0689c1d6d06a47f0c85438053729074f019f27684310678159c1e81d3e06888ef90ec1df1062881cb41c1eea078c002190d814f6073841a3f069b419ef0c86418041f38101bfa33e06ab832d8420106b9daf894bb00ca96304b6a84a006bb91ec01734fe73c072bc1d39067f401d5090107b901d36067b2176d9281a8db64a04706dc0019040c1060a95fc1ce54b20ed85380616a59281ba85419052f81bf20c96108040078883436fb96109041e6906b9404f343547106ae81d7a065b036a596014be4e5005985a01f6216716d1704f17170ec8658041f27067cc1d39068d41dfd065e41ef0443ac1d2d48ff5bb82a9fc81b7f073edeb01a316b507adcda8c965a04186e061c01b78065981c68068813881ce2073b871a037fcad965a043294ca0100a8522043b694a01a5d943a0401601685019ec074c828c1868067e81ce8065cb2bb662810ed9658055bf65bed2c1ecfd98a04016307cd44ec4e8f077c42fdb881cef0679c1d2d07e290fc1a296ef422201b294601030ca96580482b2072892d52dc0139137076b04f81f331381614e20bd3ef3486ed19fc01def6e0073b41a236a707aa48d0196b07b8831050739d19d994a0769c1d75060fc1ae96a0460422461073851a00138136076ac4f44dc5801f3213f4e1307)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1075cc19bb6949401b453d1bc0a8069801da6201e6a37a070d851c3068f01aa6009641405bad6006e94ec1aa04686be071c81ce2061a41ba006ac81dee0d85328041f2106d852e018b70a40a2006c01f2e4aa482901a3c076882075d03cc3c401b7076841a3706a84fcc1d7177d0689d1c018b70789801b61ae5370a2066c01a3a0768036150e01069ec1e634e6078a0037214c1081d20074a01b7a4ed7419ac791dcfd001a91b31b0341fc19ad4e40789818b0072077bcc8ddc81e6100b9615052bca075b1de41a7c06a881d3e6f80618c1efa0dbcd4a1906816f000698283353176f07c060066a81e3e3f07325244fe4fd4ae0085313045076bea136c6c1a83db1b05e88ca104281006a42c01b79832910b045b9dfc01a152a6419a3078dcd9c1c23068b41d737600db643804f068a13d5ae13f01839581b7e001efd07bf01f7917f17d528073068ac1d71078d41b90d819e556c07f4a31981dcb884fc0758c1d610739c1a2776d067dc1a653e3460077d818a77660cd941c2134e0819a15d14f44e04fb073cd5060e01b7d0149c1d62068981dae070881b7c3818375ac073c92fcf453b801a507bec1efa07ddc5f54983074941c41a29075bc1b1284459cb01d3f067d5dad0d019e356a07d075841a253e143e077d018a5072dca07bb41a71067cc1d3b07cf41af706bb5b90fa85b64b0476a5 0x146b1bb1be4e9079b419aec8da95a05973656d87a952a0559405781ef071c41dfd4ec87cb64a041e69007b47d55d8306afc1daf06d9c1ab7503841a79076fc02150d01075813d81e818a506ef81de0007cc1e3e1f057406d941ab573907cec1b3b31cc81e2f07ba402ea51c1075e110be06ae1506ee024ef4f47334f2075c8d893e42c41e384f8007bc7c47b81e3c07d9c7a55c82f52801a2f078bc18e2067841e64079fcb901b6306acdcdc1f397ba2b647f5018a007b9d2ec1c2106cf4a7e64e6c8d965a0723699681061f4ad4036590c13a127500fb965041e33077b53cd94b6c6c1067982ac4d94e7b2bee6c11af12f075af23b59681ed6fb4b0401e056906ce81ebe0620b4069b01db2081da44b212306fe0484007cf47906fd5a079c1b3906aa5cb41f2f182cd1d81a25078941a6b076c41ab346400c9650041e6f069981ab0422076801d7c7ac068c803d9514106397b63d96c1078cd1f419ac7f3070f81af2721435a7c952a052c81eff06ca401ba1bf5625631e20ae069981dac06ab819ec38706cd01aa472807ca81b2a4e11ee0cb07dd8183c1f4063892941a6206ab01e313fe075e019aab95f64b0401e01b81bd141b3206a89c981f2806ca12fc2b01a64076a8c06a981dfc6ff4fc00eda8404307e06932f009641505bfc1ba41801b51bd53e069841da72443a806a9d4bc1d77) (cond (Nat.blt j 34) 0x1c85db2b055a42942980214c8013390a62818680a707ae55e41a6d1321bd5e00a92370e91b7077cc1a4c0a80aa003b01e2c13e07c801dd0c01910078f1d1ad1ab06b136077e01d02c55bc3815d15c95e01df2281eb8009c53fc0270522009bd4f0026e53f009ad59405ed5e0017b16cc05eb3fd017a95c005e90a0017a01a630179c1a66008f41aa3008f01bc023b06b9c026206bb0026106bb4026087cb53a04023d06bb8023da87b43b04023b06bb4023a66f008e5db80238177008dc1afd008d81b20008d41b21008c81bbe016d01c63016cca8405b2263016c41c6c016c01ca9016bc1cbe016b81cf9016b41dfe016b01e2b001f7f33b001f7f4fb001e732fb001f7d4ba001f7c00dcb4704007de92cc0079b4036e9101007f11b001fd766001f741f707dd47f47fd6803ac1ead10ef41c794f1781aa3077a52b81a3d078f41aeb47c00cb9560432d50e01070e41ae3075c41be3067a41e704f207c068dc19828d4c81db706b9c1cb543d067dc2b55a95c401f41fa1f91fc57d0e806a801de606ba01b6e06da01abe76207d901b6455fc5ceca06b981db6076c9f881a6a0c1b6c07ba1cc5bb1c079c432a1c20156f07806fb55a01e851bf06ca4007dc07dc7e07c87e95ec6643981a7e201ae4076c165c1de406b981db4069a1f801b664dfbc1b6c06af1d801f624a9062ad3dc1bf0101b28 (cond (Nat.blt j 35) 0x17438c39c3998b41d3d632940b058b42d1dc19808b99899cc0081a0192500321ac8db53a0400c1f6d003063075a401120b90040e100406b0729800c1dc1c33002541cba00e06b0714db07706541906807d07fe43181f2f060c825f05b407da17b888dca86f81aed5f2061b01ba70a700d3c1d01941d9a141ff8865b43b057b42908841c2d0ea728a65b43b044082e41aea0b40bf06e906ec1aae06fb16fc0301c55620062ac1f6206fa5790197d0080677150601d407806ac019ee5a507cf40341a419557c188a077741f3307ca4182c101866a96d43b04036a58c1061997842ec1f4bdc006c4076fe06b901978637a8db65a0401438001438401550cb86280401c2c801c2d001d7071a001d6071a4021500964130401819d6a00181997f80201ffe0080a08c02c1ef800c0a400c0a400b07ebc02c28c02c1bab00a06eb00301fad00b0a900d07000d07000e06dc40381e6400e079b403955f300e5002e508c100d06c00c06e00c4002e500c100b0788402c1e2200b078a402c1e2e00b6c029b0090720080768001c1e210060710050a1f00101d400c1dc008287e0058c1f25541e610b607c43506906f08183d0fd503d81eea56c001e05881f2407b4340680e50f0501e6006f073481eb4078c0183d0610788860659c6c41b38076060fc1a661af0770649c1fb807ba41fbe00b621104ce81a44 0x4008307dcc00c2b41901841a82b1c07c06d0b400307b06888009b06b8c07c1ade301a8d1c8068281f3c63a063d58d8207dd59b5da419ad2306332f50b50028ca0680c1e470a106478b))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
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
