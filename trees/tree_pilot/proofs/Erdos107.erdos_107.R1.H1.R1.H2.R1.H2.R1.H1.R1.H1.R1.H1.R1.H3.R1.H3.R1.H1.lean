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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,true)],[(3567,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x419484201004f431084201004ec21084201004e41d084201004dc19084201004d415084201004cc4b810c8420100d00000df0403fb71010039c03fb6c4100500fecb10401403f72c4100318008b002fc000013c100edcb40400bc00edcb10400a900fdb940400a700edb900400a500dcb930400a300dba950400a100db9820400b300da9820400b100da9800400af00ca9840400ad00ba98004007700db97204007c00c987104007a00b987504007800b98710400a000edb6704007e00edb6504007c00edb6304006900db9660402402e6194101b00b976504006d00a876504006b00a8763040069066009876504006e00edb550406c036e558100d00b98550403802e5d541001b00321d4c1001a802e1d441001a002a1d4c10019802a1d4410019140098755040088001851009875304006400c765404006200a76540400600097654040000008f04036e508101300a9842040100261d14100000007c10098743040000000f04021d91c101100765460403c01d951010000001fc100edb33040000003f0402a60d810000002bc100875270401001d949810000000bc10076522040580310c90101400b4322040480250c8810100094320040380210c90100c0074324040280190c9010080064320040180150c901004005432204000000cf040150c801004005210204000000bf0401084081 (cond (Nat.blt j 2) 0x401721670fedc680401650feda680401630fed9680401f80fdb9680400660cba86804016813d0fedc5804013b0feda580401380feca580401ee0fdb9580401340fec7580401330fed6580401e80db96580401380cb96580402200ca765804013612b0fedc480401290fed9480401270fed8480403032ea1201004b032e61201007b036a61201007a832a61201003f43fb5d20100000017c10cba7480401210cb97480400f60fed6480400f40fed5480400fb0cb95480401e30c765480401b90ca98380400f50cb95380401bd0c765380401bb0a765380400e50fec8280400ed0cb98280401ad0ca98280400bf0fec7280400e70cb97280400e50cb95280401ad0c765280401ab0a765280401a907654280401a707653280401bc0cb43280401ba0ca43280401b80d943280401b60c943280401b40a943280401b20c843280401b00c743280401ae0a743280401ac08743280401aa0a643280401a807643280401a60c543280401a409543280401a207543280401a0065432804007d0cb96180401650c7651804016307653180401610c7650804013f076530804013d07652080401720c43208040170074320804013707651080401710c8210804016f0a8210804016d0c7210804016b087210804016907621080401670c5210804016509521080401630852108040161075210804013f 0x40124ba9531904036833898753190402f1986531904033eedb43190400fcba9431904033098743190400f8eba9219040336edb62190400f4ba96219040332edb52190400f0ba952190402f1b98521904033232298752190402bb98652190402fe98742190402b798642190402e79854219040237feb3219040235320edb3219040233ed93219040231eb9321904022f0baba9321904022db98321904022bba73219040229b9732190402272e89873219040225fe63219040223ed63219040221eb632190401ffdb632190401fdb9632190401fbfe532190401f9ed532190401f7eb532190401f5ba532190401f3b9532190401f1e6532190401efd6532190401edb6532190401eb96532190402ba2aab9875090402b2edb65090402b0edb5309040577290c241001b2ea50c24100a8261d0c241001a2ea54824100a9bb6cc824100a93b6d842410018aea58424100a83b6d44241009fbb6cc424101cba931090401bd1b20fedca80401bb1b00fedc980401b91ae0fedc880401ac0feda88040443f6ea201006a03fb66201006943fb26201008ec3f6e6201009b43faa6201009ac3f6a6201009a43b6a62010099c3f2a62010021af0099028032ea6201006885dc3fb71e01005d43fb69e01005c83fb29e01005c43fb65e01008983f6e5e01005b43fb61e01005a83fb21e01001c032ea1e01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1108a000ced4032e6181011e11a07ef7261d641011d919bae61d641007d772a59641008b3aea59641007c772a59241008a3aea59241010ac89aea5d9241010f47bf721d9241010ed0e2e61d92410079f72a55241007fbaea552410108bae5d5241010807eaea5d5241010f878f721d5241010f2ea1d5241010e90ab661d5241010e10a2e61d5241010c3b6d9524100eff6619524100ef6e6195241006c772a58e41007a3aea58e4100fac79aea5d8e41006af72a54e410078baea54e4100f9bae5d4e4100f906faea5d4e410108aea1d4e4101080fc2e61d4e4100fe3b6d94e41006daea594e4100e96e6194e41005e772a50e41006c3aea50e4100fbbb6dd0e41006b2ea5d0e4100f82e61d0e4100fa3b6d90e410069aea590e4100dd766190e4100dcee6190e4100ee4eda61d90e4100efbb6d50e41005f2ea550e4100df6e6150e4100ef8eba61d50e4100d9e61950e4100de7ae5d8a4100eacea2e61d8a41005c3aea54a4100dd3ae5d4a4100ec8e8ae61d4a4100eabb6d94a4100dfae61d0a4100eb0df261d50a4100cd661950a41004a772a5864100583aea58641004fbaea5464100d8bae5d464100e82ea1d464100de3b6d94641003f772994641004d2ea59464100c8ee6194641003df72a4c641004baea5cc64100db3b6d8c64100ab372d8c641004a2ea58c64100cfccf261d8c641 0x40369c7d542a040330c8db32a040365c7db32a04037dc5db32a0403adc4db32a040573987b62b04033ba94b52b040339a97b32b04056d987b32b0405b795b432a040579569875962b040567874962b040565874952b040566563876942b040571561875942b0404fa865942b04056053d876932b04056b53b875932b0404f4865932b040537874932b0404f0864932b040533879652a040531879642a04052f879542a04052d879632a04052b879532a040575529879432a0405734e2869432a0405714f5759432a04056f659432a04056d549432a04052f758642a04052d758632a04056752b758432a040565658432a0402e1a93b61b0402bfa92b61b040432932b61b0402bba96b51b0402b9a93b51b04042c632b51b04042a532b51b0402b3a93b41b0402b1a95b31b0402afa94b31b0402ada92b31b0404e1872961b0404ac852961b0403fc732961b0403fa532961b0404b9872951b040472862951b0403f4832951b0404e34b3875931b0404b1872931b04046a862931b0404ad879531a0404e0437651a0404be427651a0404bc3e6327651a0404a5879320a0404a3879610a0404f243c869210a0404f0659210a0404ee749210a0404b0437650a0404ae427650a0404e8546210a040465feb9759040463224dca975904046123beba975904047f479edb875904047d1fedca8759040) (cond (Nat.blt j 6) 0x101ace61ed52c1011eea6d9528101afe1d6a52c101af5ab61d6592c101ab9aae1da552c101aa61e59528101ac76dbacec101abf6d7acec101ab76d3acec1008df253acec1011a6ea798ec101a9f6db94ec1010b32a76cec1010ab2a36cec1010ab25b6cec1011871db6cec10109b2576cec101a861d76cec1010ef1d36cec1011a71936cec1011c71536cec100ffb21b64ec1010cf1db64ec1019d61d764ec100fd32a758ec100fdb21f54ec1018e1d76e4e81018d91d7136e4e81011cf136a4e81011c71369ce81011bf1361ce81011b7136d8e81011af13658e81011a7136d4e810119f13694e810119713654e8100fd6a56d8ec100fcea52d8ec100fc6a5ed4ec10189661ed4ec100fb6a5ad4ec100faea52d4ec100fa6a56d0ec100f9ea6d94e81018ae1d6a4ec1018a57e61d658ec1017de1d258ec10178a15258ec1017ce1d254ec1016b219254ec1017fd7be1d650ec1017b61e594e8101790fc7176e4a8101789087136e4a8100fff136a4a8100ff71365ca8100fef136d8a8100ddb23658a8100eaf1f658a8100fd713658a8100f8717618a8100fc713618a8100fbf136d4a8100dab23654a8100dff1f654a8100fa713654a8100f9f13614a8100f97135d4a8100ddf1f594a8100f8713594a8100dcf1f650a8100eaf17610a8100ce3235d0a8100cdb23590a8100daf1f590a81 0x101f9aa1f6dac101f91f8661f6dac1015c329f65ac101f815cb21f65ac10169169f1f6e9a8101ec96971f6e5a8101ec29f6e5a8101eb9ee21f6e5a81015ff1f6a5a81015f71f6a1a8101eca1f6a1a8101bbf2bfb568101deee5fb56c101ecf6dbb56c1015c6ea7996c101dd765f996c1014d32a76d6c1014cb2a36d6c101ebd4d321f6d6c101eb6a1f6d6c101eaddee61f6d6c101ea54bb21f656c101e9ea1f656c10149b2a7596c1014932a3596c10148b29f596c101cfd48b25f596c101df548b21f596c101deea1f596c101de5da661f596c101d814cf1f6e568101cf9dd61f6e5681014bf1f6a5681014b71f6d968101dbe1f6d9681014a71f699681013b32b659681013b3276596810148f1f65968101d961f65968101d8e1f25968101c853eea5ed96c101cfea1ed96c101cf5cb661ed96c101cee1ea59681012eb2a76d2c1013cf1db6d2c101cd61d76d2c101cce1d7652c1012cb2a7592c1012c32a7552c1012bb29f552c1012c321f552c101be661f552c1013812b3236e928101bb92ab236e528101bb12ff1f6e528101ba93df176e5281012ef1f6a5281013cf176a1281012832365d281012d71f6d9281011f323659281012c71f659281012bf1f6192810139f17619281012af1f6d5281012a71f6952810129f1f655281012971f61528101ade61ed92c1011fea5ed52c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x54a53cdefd70e41c1c83f2a1e010b91250a86428042a150a017418120fd9648047eb65bad6c1019a510be63f47976b4f1674060a50c803f6e1010fd854804036a15c14667624e60fd864804036a19c14fe7b41e94e84bc778498f82d45bd9f5fe83f2a5e010ca8728072bf6da81cafdb5a04cad7f29936cec1a54db3b0432990a010ca542804d42d95086412ea5bad6c11e9018e58bd1a5cec59076330fda87805898e17b6a59641da9eb6b04797ad950e41018d18a93b9e906e5191cd90d003f6e90162d66c6760ca96580432a5920126e59086416f4076420806e5508241eb54219044da9eb5b0406214e577b43b72d1b04af66466e0740e013887a954a06e5950e41b95421905bb0013246f060c9ae429d4ca015b0010d5c9d2eddb44c03881f12a54d56d46aa612d4ac100a8744042a1d0a010a8420804f800779cafed9a040060bb2bf6e68101dd72bfb628100182a5e2cadb98a040771cafed7a0405f65e2c8dba7a0405f4060ae636e9e810018225bacadb97a040060816f3236e5e8101ffaa36e5e81016e3236a5e8101d8f2ffb5a8101d872bfb5a8101cfea7fb5a8101cf723fb5a8101ff21ffada8101f9ae5fb5ac101f9365fadac101f88ea725fadac101f82a5fadac1016832a76dac1015fb2a36dac1015f329f6dac101ee15f325f6dac101edaa5f6dac101fa15eb21f6dac1 0x11ad6241bf135ed6521905da9c849652a0612a58a810feba8805398047e427531a056e16ebb594c64184a652a0652d94e810fc8428048b400f8062855e53a47d038c18297e51365b35635335f5311e89a9fddf859ecbf10452d036e74d2baa12d8ac15018364770139df8c3844d15849a1efc7c94c5eb46db6fe5b059895d818265f25b04b8cafeb9a072bfade8177c73fb74e53b05540183147201b89bb403f6e8810fdba7805ad9ac003fae98156f4bf1ea6b77ff7bb496a54e55dd4a57ac036d95417f446f23f00b652005face899fded59bdfee9cad46c1a74b53b04bba5d2d4ec10a87328052908111a018270b6a84b52b05ccc3f2a12010ba01ab02a5d0a0147a76d6b398b742a072bf6de8152701aa03f29ca010ca7428042cd0fdcadffa612d8ac101ab9a902a12b9ea94b9ae4186e47706706a1b963c07c6a86e7060d84944843fc3ec3f660e010fd9848057d9e0fc874804321d0a0100c874404321d0201c8fdb6a05de401d50001984b53b0524700fa00fca84043f6a12016710a684a973a0432a5d2015ef974b32b04321cca015e1c8fdb3a04320c820119d8e1976cec10c8654806e5950241eb654090469819006780666726bbb95320907ad4c824187a953a041a8067f060d10f402a1d0810ca8748043f29d201cafdb8a0400e666166546f76b4ef47f7714f717a6a87f71f4) (cond (Nat.blt j 10) 0x15390a30018bc061c0014c844167b066b9fd4790182b062c419b3062cc19bb062d419bd074984d53b0477366e83a90c40076320053d1af58368011063e14b45a43c14d03c81f80062bd3062b419af0609dfc46f878002e594c100ba65705b84da018af066dc02e595416e23a3066d018b0066e01f43b456ba0791b11b30e00b472c0ea0bbca9fe5b0436bd964b53b04912c06d53200513073500500db5330403ad4cc11f11f3dafeb5a042e5c95cc438c4b000b206126e5b94ec11660b7a87b53b061ea58e810645290058418fe06a7a9139757797985cc19321fd061e8181530606280187ae594641eb9653905385fda125cca816abb97e53b04013c065605b94cc182f134647e115e1061d5b1a01a85f356f063b53d976ff7a4192f01817dfb6594641ed6510905f2b2427510a05fe818190c84208049b001370604c5a54b8182a12f507ccc7ec1b53c98dff8d064a0bca7fe5b07f9508641b97e54b045e06f803ae5d417ba0097422041bd3a93a08a940ca9428055b1ac818307e84bf6b467e339060829430a06a2dd0a810ca820804012d58913f52406080494a1e9ed6543905f84032a1d01063b00329d9415af0618c916e1a853d6f90780654e0101869ed54219048d48cdfc1fabae5d0e412c1940127062e1385000db98005ba43fae62015a4060d83f4032a1d81170ed96219056a0183c 0x42b4182b1fdda7eb6b043e1d0a010fda74806e9d08641001f0e5e9062ec6c4187d1b25b9062d58e41e98c4cf8ce818ad63d1ad63332e33427600eb65504289ea803b655c116e73532a1a8088b06b9e941f4017f169173cafeb6a0699354ec1178001873232076202f978c18b51ab061dc6b17ec1d17fc02594cc1b965319057ed7fc8d83901d4c42012230a86528044987e8cd150acc6c1772a95db3b04691b1600e90019818fc063e81846061b02ec8ad7e01b41f48c57d82df6bfae6811fe6655f912106a13a0c86528047ff23f69a81777127eda6539042f407a87018f75dfc802ea59c12003aea5410b000feba4058e97b0abd8f9df018ec5ee72e063133ba652190491f80c7532804abc7a5dc09f45b76bfada810fda9780403dfa94063ac19ed37a063b418ef063cd9064a55c403ae58c100eb96505b8c69003b659c147947d063904afad9486410a92a82a42a22662687f00ac0f10f484a932a056d03dccce1258ca816ebca9fe6b043e14cda88fa76a7f9ac100fda84043f61d201268eb954290432a552015b3224749532a05be00062f419bf36c0639440feb968047bdad9fe99524cac103ae594a41101e018b56230018e2062e819e21818767fc207ac4849653a06e594864101fe47a0182f062d419b7062dc307810c6e76ed064f4dd089803b6554173a00197b065e5f89ef860b1)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x11051ec063946065947207e49064bd9b58e44f80068c17063c9d0098651042881f4b53030280967527e27627400c8724043f21ca011e80638432a54a010658323fada81eb65319060a54c68166513666bba87439044dc5ec0069b8e00753200418e84c02594881062fd4982a594a0107513f065fc32d94a0132a32623622612a0a97328046f4025d0c4132612e66f6373a643c43e063fc42e8185d02a54ca0112feb9531904006f0e90fe12e12d16b171a7b654a0489002e32bb16f178749652a0401c192606b0b00e5069e00194c941005320704019509410a93a20639418eb16b3342ac2661fe7a513900ca7440458c18bc5a1a4b653a05aec0062c09bc1942fc2c42ccb0740e0b96eb5b04383ae59524157d063f018b4068b018b213feb9530905db418e91e10b20818e51641331f8016f87cd0c418e0106ae1ea59281a87b54b057803ec032e784a13e13c2e5394ec1eb6421905d8ccd8488006298995b0a00f15f65e6063a018e21be666062a94063d018ac096c42947898f8dacd9dee018ba1ba66017d23133917a1b701f9803fae5012630a7643bd7d018e61bc062a06f43fa552012600a40a5ba5421905e7dee840b12818ba1710899d80dec08dc9f5ab1dd15c44a04cc0582c06a1abdd855c049c4c807e1062e03ad78018bc703fae9e010a00ae7b91a908873f0a41251af16f0fb013 0x1378070fe631090403ae5541dbfe65a049e0ff403ae2aa209896c86b81bc3e1cb50b819a13ea06300b943507ae50c64157805431080419e8eb9310905d652931b07ae590e41063980441841a3e3a71a70680f13a51ad386a8d9c21cc4274256766ee3a95b1001a7b3a62a20648c9c84a5eeb95219047c47c0e9dd2a54a811f6063e048ae9f996c1fe652190400eb21eb018848d50a586c13667370c7520804e86e5948241965421904bc418fc0019730600c7542805e36100015084c1066d801d509015a03f66bf011068b9808dd45f5bf8d066c0cdc5e80061b0d38f00b965604f068b0dd45d49c42fc7e48a4fe55e440096437055d083f47bd32c065ad95358ec1015d930bc00b963505d815098c6c156e6eb0659cfc1eac02a551416e056176a066b14990c681015c528d5b419367b83a7471eb942190458000618402ea54c100b96510402a595010feb6580419fe363202c5bf9bb99f1981c80bb419a0064f05a8bfc32a5ce01306ed6d9d0a546c11bc1b14a547f3e97e0e654319055981d0c4201065db994c4241729531a040174066d0199653a5418f328192d3e4063009542004858cfccec9ac8ec4fc7cccf45958b8efc1936eb95439044dc2a550a012fd2f52e30c87208044c032a5ca01e65430905a85ca50c281001a3178206494ef18063cc30a407f354c8e6772a0278276) (cond (Nat.blt j 14) 0x100feb6507fad84241061b59818f86895b36a798ec10136bc065ecca8bfeb963907fae58641feb964907fae596414a00c9b09b9d0a586c16af06980856300d067d5ad819af4a25340679d0e01b083e4622eb9f65b041a30f65431905ca50c681009060941b38068bc19f5064e8db80258844106bdc19ae065f81978feb9219058881c0187953cfeb943907fae4c64116a068dd0c93901e819e90d7542805dd000c1a640020699400b36c217a5fc17836606bc01e1dc419e542e066067181a01a2f06906a01b681b68066b002d94d410b177d338064c002e58dc10c1a2c0075420045a48e859c31ee06bb1bcc1d007785bf1ed060a0006b9418e2064b04f02dd506d8c19a70ad00654240557783337f6652b31b045944f71ffada811620fc7528047a0ee1bb5cd44f419bf062ddd96d950c6410c854280429003219501b65310904187d0b34a60fc8718043f150a0166212b47c00fc9540727fada8110032a58c127f00ca9540418f2278276001f8776a3290629018fdfb652190403ee594100feb96043fa596011331bc084d04c86e5af819b07362633733bb27d2611ea001e427653201220602737e5133064dc8cc29ccb088c5910f000781213b71b706129c084fdb32b064d803b61b606025b2b2409a96e88e84807a818f643ae6542190419bae58c6414ea065f4fb8031d510122e5398ec1 0x1ba8653906ea188641748652a057b489763ae5a810063f37f8067d8006dbcf88193d062841bb406aac1ab706aec58419b62418e5d96eb3b051b51ac36594a015e4065d87a03d818777b10065203051d4dbc19792f70ca865806ea188241748632a0579361bacec100ee81935061e41bac06a8c1aaf06ec41ab306eec1ab75a25a45681e2118009874007597acec12d8061cd7a90d818756cda0bc0006d901b263b32b81363052ef2ee3673ab7f633a0a86538042a19520100a8654041aa53aa0639cc8d5061c4bb41aa93625e658006d8c025d51c1068b41b213b2064b4e811a15061a419b42036a552016291f006a8818e4061b04e4325cca01060b4326c0a1060dd09cc42810c8c0006a941aa3849532a056f57001afb46043c33c0da974804b8ce001b41a7f6ac5bc06e854e15c8ab0aa81a2b3c4f5bb9d258ca81749630a05d25842812c1b2a974b63b04ac25d2d4ac10629bfad8c241061b4183d3a4063fc03b6594123a0c18b6062c367ad968153600e8418fc1a91b93252cfc56c4183c3ff10ae4ae0f84ae82a14ca0132ed85eb3b04043437c2f2063d40060130067f9d2594e81069c41ae306afccb0192e2b4432338063cc700b6525046a818ae00b632104bb86881d4c82011b1feb320904fdb657acec1060c969c0428065d0306b9763ad96813f7064ac05c1a6906dad3e01a6b)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1001b3a067dc0372584106aa41c65061fc1bff06afd6b80325918106ac10f41aec27e063e01c2b06c881a72202467627063c0ce58f5dc41b2e0019e206ad41ae9069bc02ea55c10095437057d818e5060bd5b06a01a7706aec622e241ae953200b531306e94c4241964a53b0419a0461a94db3b04006bc01c3f006521505afa0a5946811af06bc000f122606b97fad4c241065a0db51cc19a8013f836a50a0106aa0ac97e4182a32b3e9001b29070e09bc1afd06ba40194c5016b1865a93b0418f901df83a81b7e00ca86205a0ca86080432a18a010ca86480419e72b100cb86605d89af019f8146434060432066e01c2906aa41a6b06bfd3c93d818e36aa6ea12aba84219041aec00b9323058f018e9d84eb3b0400e10af0bb06ba57d00241c2406aa81afa7ba7bc06388197848da819bb066ac50ca652805a919f818e91e99364ec1a76d94b041a7f001c2006bd81c22069a01aa66b3a65d94b047ed9431907b65086411206741c1abf728001828060a81bba069881a280cb654804a069e4ff1ff5fed79002e595c120196e0648019b10698a99764ec1061f418bf67667e06aecdb5c91094c4281ed931090400a006ba01bf006bb01bf6874db3b04183106690df8600ca8640502c1822daeb98a0432995201066a69976cec1001ae206fa99cc18ba874a93b0419a20629c1bba06ac41e41abd 0x41b352e7065841c7406dacce01abb4aa2f06706fc06bfc1b7b57057a942b51b0590ad46c1643b51b042a590a016be7fb06cfcc9a0a50c68106600be818ef067dd1f0006de84f89cc1aea0729818e0071801b2006ad128c1b2e2e02bb06ad81ab21e706fb11fcc00965130418f1b96510907fad946414a60053103047099941af41e957344006bdcddc1af13ae474067b498fb6a546413aa74a953a0612a54e8137e069ec1a71065a018e45fb327510a041b2d0108519418ea26c001b6f13326806aad1c91d01a3006f841b232b5064bc1c6206ce41aa947806afc1b2f7aa37b218f8dc0321d06017a706d901c666735fd623962b51b041971ed951090419b87776775fd67500b532104d064d52a8e85d2a546813a33a443f3f90a86328042c0012c46d7a337406ee89841ab8071d018ae070b81aee63906a891c41afc06c801c6a06b981b62565009643506e590c6412b53e11b906689320e93facc4241b9631090528d0e61aa54e8164a953a04de0eacdfdca18c6813af06c9d091a93593acec1001b3f067f048c8e01aaf00b532304192a141af64c6071a818a4070901ae4069e119c1af22a427f06be01c680095435041b7d27500ca9660419a0098adae41aba06cd925393bb3b7067ecea8ea0006ced1801bad06bbca8418fb070b81b25069d4cf0dd1dd10e81b31066cd980ee818f346a) (cond (Nat.blt j 18) 0x41bb700b52150432a5460106c9c7070acfc42d88fc4ddae9f00b65130401cc808167ee653209041a3a3ec23dda9e65b048c82ddcc9a897c81cbf17c25950c42417b324006efc6841af72b822c06dcc1b2f06be4c941ceb073a53a0197f064941cb2072941ba906d941982cc02d50d4132d06406df9fe59070b81c2c3ab4f7067e0e8c1974068a819e60679002e588c100b95130403550d416988002e58cc1241c7a6a95e97355a35a15e706ce01afa46b06ed01a363e65a96c1cb81c53630ca93280428deb1dc81ba1233174729310a050c5942c100183457732e06cc0fff65394ec17be6f006dec00098721048b8ff0183127301fb41b347e92d1b519d8cce8e9d2d8ec13a3008732404182506de25cad46c10dfa0ea8cdce95ff81af1068dcce11899c35d394ec14dbb41b70001ba506e8c1cad6aa101bef984b63b06a12d4ec106ac0dfdfe90d88e03001be406aac1a26326d97e53b0407e306fb8ed0ea4eac3e9995f8598c1aa943906e80f84aeaa1f54ec12ff2fe067fc182577806a98ec4489fb04d4016a06af87ccd31f841b6607a27f06bd929d28c1a223b23e766310606a9c19acd96e53b0423a67be06df41b7b2b7071f5de98c8006e905a0b4a50688048c9f41af4072c018ea071a81b2a3e500feb550419a9d64e53b041d81aba1ef21ef51fceb98fc1ae206d8bfad44241 0x1068906905b45c81cfd43a06be44e5484613433b015883d019e706efd7d001fc06e895841e8e941a6606ea0192e4b24b3204f819f8074ac1c2224a3a3064b14e41ab45670096537058a50c6810c3c81aa416e06bd43cf6a7acec1101f41a23001d8e841a6206e90cb88fc190c42014b5064fc1ba14af164007d81d01b7c53b37f069801ba2064a0032a5901137067c41d2406fec32a58a01962b31b052a41c6f53e06fa4014c80811e06a9a95d93b06a5364ec100da933044ec03650d41076310804d85db2a528107006b9c3912ac1bae965eb3b041b75b96430905952a4ec107543080418be63775ca94a057884e41abe46c1f100c7524041ab953313dc7fe96a041be70d8652807fa4c82410bfd86e93b0404760c9652804325952015a6263261064848d98c00070e918c1d267f1106068a0182100b951605fa802e585415af52123106cb001bb067f403ad4c8107400186d0748550ad46c1073f832e1ca01061981a7b06cd44069bc1c313a74f44aa5a8622982b51b058dcf06dd01bb6060ac18aa35d0a813ec0644a4001c7e241b28541b267fd281be0073f0015085c10c1c6d06bfd536d4681001bb506bc81b2f3c19f5d54e53b0445614a75b300d653305d06db4cac9985c41b6757c5e22003b65d410bd0608dd06eb1ca40071ddf801c2943206ec402614cc106c80d06bf9fd40214c981)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4785a8d0a18c6811363741aa7600c74208052c41a3c008ec83e20b93e406a941be7065ad5e01af33c01d4c901075ac1a36066d9ff5fde596ccac12b25260699c1a630095422041a3e73b6f10096547041b2e06ca93b8a060d85d002a191410801b516c008d08073981ce457d57952906c9c1d23070981bba06ea81ba406d9c18b3060bc1aa62a957b1743792ab06bfc6b819a41a606fe19959859c49e41a36075d831d90a010c7632804197a067d027f5069805c1cd41a3806ca4516f001c3f2a42b5526310a06e50c4241001a2a060c41c3616d7a7001c67070fc19af075846072fc1cbd5765725224fa06c801cfc06ffc1b7d06d8031d50201062ac19b03a4654910b055c818b216b1ab068e41af61a56eeeda910905dbe18aa46c1001c620a638ebcec41a68b965429041a7106ecc193756406afc2070d419a37ea060a13d01a316bc47313e13b001c380a43af069c01bb23ad064d958c1abeed9653905d98cec1d396e6070e41c3b06884e881d3406fec6070ac19294c41637ae7ec06abccf019334f247a728064c419bd06d814a4c428184a952a040222070d0dfdddcea4280eac1a6c06eb8193253b068a81a281711a8074850f81b6c00d8642054911b0cf8022006e99594e9c1f8ea41a6a06eb01930539064c95ae596d0ec1071ed2d4b1610c4070dc1c31964b32b05dcc1a26 0x451b306dc060ba0d2e888dfc01c7f063a94894e9bb14f01c650709d4ec027c0690fa0a238617506842342506b981c28066b01881caa3f9070916bc1b6907d066801c225b507e2fd070281a341b20b9241b6f00ed865045cc1b2500eb435047f4881c8f2a7ad2c17ec427631a041c7a4b51744fd5356e7537071801c2253600191d07294fd03d50801ae10708cff819a75b406cbc1cceb41ac30065420054b478dab50d000626c1ca33f206fec3ccff81abf070841dc19a713507e079009d1a07288184fc41d41a2c0f207a2f500b9313041bf93fc06af41bff3fa0668d6c01b2b06f0753a90670c5acea9dd93a21f65928152907607b01e3f80ef3fa06aec1bfd066856b81b295aa0733a7065075dc8e1bb1bf99a91a81c394ae52f87d954a041bfa52f01b1d5071f5c3ec0700ed3f806ae41bfb3f6065fd6b01b2706b063842931b041a261a43c021949013c021908011548ca00d9642041ba406ed613594a811f00163f00e73f206acc1bf5065e5688dfdd0758c1ba64a6065dd18802680e654fc41ab206fd0fbc19785a506c80191c50e071d8f941a4196c52786a954a04021908814fd67f37c17c428651a06596cc6c113c37b1b1767252e41a640100e13ec06ab41bef3795d0a14c68138fa41972201c703bf06fa95d41b2f063068ca9eb3b048805dc0219488107d008542004021509c1) (cond (Nat.blt j 22) 0x172a071cc34ef4fa97b654a056cc02ba0769c196f5b8594c1aa81bf66ac06fe1aa01c292819b906985f80025d84c1842961b052c832e10a010d9a52ca12d94e814b3071bdb8005d3d01c6e4744324fb427610a052bc025cc8c106ce18f53f254ed86c152501367f4261364f806aa9ecca94e89d0a4c6c14f806cdc1b3d5a84f0749320a047532610b042810901a6d7a200f2ae723071b002595081241aa906acc75e65e25bc4ea4ec4eb06fb90841922071941aa517342900eb634041afc00b632304dc08e442b31a30c1a6b07c0bf749520a0419ac4f0001bea23e3f74ef4670698c8e00241be9071810911f4de11993b819b2069892848dcad80212c019b7068dc1a25070cc9a41ca3063f818fc061c81b2f0ea4b9064c801c1d22064dd5cd9dc35326fb0a96548055a96d018fa068d40115c4197a071b019f2675070b93fc197c22e5b500206da8f9000c1bb3002075accf400fe06d42742906ba81c2c066c01981cae3fd095b56c419b43b8009fc3f41941cad06c3fc0a00668c1dae072950a01ae9070ad09819af5bc06cdc1ed6e02841cd12440c5dc2b5c00b431305ef5eec18f3072801c7c4bb063ad48d4ed4f41c2853c0719819746ed06fe819b413f00206a0fb0a33c717606942442606b9c1c29066b418c1cab3fa070956c01b6a07e066841c235b607f0710768c474d726 0x12d6f01c731002594d81ed96319047f01b6d6ea73c4680e806ba49c000a1066d828cc881b2837b2f006526007d06407999140e916b81b260cb8548041de5f65421907adfd96c100eb7340402dcc8c133a6b206ed59d8365cca015096ef4419750065423056c802a59101072c15fc32a1520107785a981af9530069ec1dfb072ec2a58ca0174a963a041b41cb100b6435041adc85cbdce5cacb841b2e306063a41a01b7aed9610904c064c8186c073dc02f406bd3595086416a806ead5fdb81a90cc0dd41e370065435041a7406d06ac9fe41cec072b1bf4cc5aa5abd6c41d7e06ab9cd4af51c52fc3181ba66a55770638c1b2a2365798ec10639018c1b7706dd4192e201cf3061a00078d01ca606395bbc1cf43a61743a7007420204b99509842c116b06dc85cc18f500bb41d792b87f40729dbe01a1f89bf0c1695aa5720ca87080418bd064a4196706c901cee06dc365398ec10618a50ad86c1001a99e81bf63620640729d4f8ecdaf19f01aa906df5fb831f15a80095323059fd0b4006852406253c6ba06a9dfb1381ad81c225266b807091ad07097d94b58140067076c81c3452306153b6b906a99fad2fc1aa200cb6340432cc8201094a81a6a2cc3c02b606da7b6a58641509bd0dc1aa6001881bba714d9ad00372d8411802bf06006b94ab403ae4d011fc73369245aac8a036d95201))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x43901b6f33a0ac2a7064b01d77201e387207304403659141074a81d28068b81a2c068a81ce4275185c8fb0980193342f42ea65b31b05090ff41a252a9075947acff90980329914122700a943104197c06efdca5442811c00e41672aa063d81862064e10897a01a217360038cd883841b683330a52a0064957e41ea4701eaa0bd0789129cee45f41a70061c41ab2075901cbe00b9433049b820ef2393a82381650739c4c04c41b230038419ab066b431d442015e47327ae06a841bbb516430a040078a82f82f0cf4ba570b812906d8c1cf700c974105098800b9645040325914137f72517b278063f41d6833e295dc1d3c06ca0efbb6590e41069edc81cb0ec01c305be06aa6ea190e41728641a04dfa592cc6c122e002d8cd41cef3c2c1e981cfd3af075420804eac01d50881069ffb6550e4107581ba5be4031d09016ec6b6b954309041d3256d060dce00d963504327d227065f254acc6c15b33ed42a068b000739c1834426310a04010c40011eb063e031d04201eda9639056bb6a1d064106ef00066ec298c9c1b2d079ac1aa93a006cacbd4706a077ac9941a5654ea56ccd90835af095be06efca6a02cc7c1b2750e072f4322f5e6542931b05f6bd0b446b3651fe06bb03ac9cc0066e4c942902981b2b37e2f3068263079a419d44ce9d6c41b29141de91872093626ba06ef59f8a741b25 0x41a3852c3a112900ed81bbc181de8063ac02e4c841065d81dbb065e01926077ac197c063c1dd3fad8864100d8742075fad9681073d403b1132079f82ac1d3b488075dd19852419a042807f19dd91071a53f15edd89d81ce97b91b919c325d0a01074b81dae18376d3bb654b31b04a9d0f81aeb062d91982b4b340079ec4bceb82a0f463075d01d380e954280403a59501301c644f7576735074a8197b73d469076aa0a55068112663073e070fc5d15c01ee522f4610097543041e179c32550a0176e433078d4181dd918042a1226067889a9ca504281061f55058c2c136100e99ca550281075ac1e31370fe65439044070f08a5518c4281066a82841b3f0709c2dd50d842c143b01cd9af95ac1e2b003072dc1c38079d41a7472300b9541041d6706ba400ff37e07807b981d2a309f80254c8810d9532804196f46707593657ad2c100d9654041d7e069881a6a069a1fafb6590641ed96409047f10bd0b90a5ca54c281531640b054d9042811fafeb41090419a9001e6037306d073f43b8025d4dc159df4a7e37ab074e8fb1f3e932d0095433041abd060075fdca14eced9cb1bda552d8ec1b954319040321d08108998ff4187506c06322e064ec1997cc1c2272101ef81d350fb00b631305f42b062d418b7075a81d6e066e57c51a01a6a67b829631a076d950e4107399cec00e83690ea0e7) (cond (Nat.blt j 26) 0x1077fd780653906da5ae01c2566006299ee94e01d26005ac5a0fa8906fc1a077f018ff5819ad077e01e20066c41dfe07c981e66074ac1cae53e63f5bf1559a996ccac1078fccf01ca16e85bd77a77c628071f4362f7b6065e3fad94e4106485bc401683e706fb57077ee612ccac1078f01c7e077e018fb4819a9077d01bbe5bb0d96548045844d81a6613c0838c2f46d818fc2bd06880007ab8f905954077e81bea62b077d818f94019a7077c81bbc0098523041932077dc1eff53f066a818e85313a4139135062d94e003e2069d858d2077e01be8077d018f73819a92c1a710668c1de8077f01f26077d83c4a0627b37af071e81cff6af6377b57b106ed8c073f41923071d94be12a5ca8137c0097321056a9dc4b0c2f81b7c1d4b81eec077911d81bfa064bc025c84c1239061e8e9d4cd8944c418b2534001a7213f3be381f2b077d01be4077c018f32819a5077e01f22781c76065fc1de419ebdaad8cdec41bb2063fcde56a1dbd7f03210420106cfd7f001d50081141a6b7ab181c70073e5ea5a849631a04acc1ab90b3621063c81a3c067d80069b84ecee81be0281df4654b32b044079941def077ac18ee1419a007bf59071c4197a076fdea9a998b9eb01bad063e8dd168dda97e01ded7a8073d149832e1d2010699c036ea001071ade903982d41b73066a01bf1061c94ad7f418aa128 0x41e633a906ebcebc1e352223b006ad019703a501b1ad7018af1a0066d419b1066bc19b3078f81e2e076b01da6078d069c1c281f869ffd3cd76a16b16a50c1cff09bcdae10b86884d4ea5fccf47f4a31c1caa06fe8187d2110f62401ac681e736c6a819b4078f4699ff9ac01a20062a0f076e61f6cca81073f57d59fc1c2a661066bc1e2c0699d54f11f6066c41e320709819ad076901daa0eb3208045f5fe81e7f07387653acec145f951ecf00b6531045f4c984c15b0e901bed2b1d3acec1072901bf41eb526430a04a0ef08187647c4a73722fe0141a36bbb96410904019508410c86428043e11e321bacec106dc1d218c6814662f8001e663819f3061ec032e5181076ac1db7060a018360c7b4be6192a4ec137f060dc017a06ef4bd07a92a87fc017927d00b64370448c182e076cc0179205dc02e584c10a96538041ea4061b41c7a3730af96b631a04018c40c1166063e43f818655394a3076f1eac29800c1ab106de5c881864465061a81dbb46a0a47aa00207be003f106fdc1841e2b0789c1e2306499d066d019b8077fc19623bf12552ccac17a9d7eb95a05d074c803ec3ee16f781bf4345a856fd079e84074adefc197f06bf93f41b7e5ef077c81dbe075e818fffeb5319041a64729651a041c2e5fa061b41a7d27c00fac5b0a16709be81e7506ba5b078841bf1077f419205c19b2)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x143f12652a0f20f30f42ed0f5069f400771e80767fe065b056fc06390dbd39403255141441cb000b95330418b600ca956048ac18bd078b01e7206ec03d5ffd645bd4f801d697236ed6ef001af607300eca9105707de018bd060dc1df836a0ea5bacec106bfc1be77700659818b206a9018b8078a56983c9fe0006f1e1070541f76062ec1835077d8da0b0638c6d018332819654be169062c41e28954db3b04196854a963a041efa1dfd43bc1ca80f0071f01c7a225079b0ee86e5bf5b8daddba4021508817ae0ca842807553acec184a963a0419bb728431a041e3b00193d57d477072881df207bd8193f7256ad001986e06d819c182a074b93f802594c814b7071d8ae402e54c4118700eb6350418ad771073b0ec5ff5fec1d2757906d89c84881aa5ae480c1dee061b5bac2068cc89c7fcdc400620631b41b2071cc42b615dc01ceb3b07fa57806d85c807fdff01d2626e581e35001846cc1886c418254f9071c832b511dbc1cea3af7f957706d81bfda9c1c3206fe01d3d347dc20628d2a52d0dfccac04310601b21b00614f8071c40194c8412b300db63505db01ce73ac7f657406cf4ff818226fc5fa6a4070bd99a9d36cec1073e4e801d39243f81e3006ff1acc7e9fdc1d21062d5fe41d23074943d1b94d4a506df81df2475060fcc9cdacca8884f1fe393006b9d57206cedbe87e41e67 0x107b8988c18616eb0758819231e21294a532b00e61b289d01ebb4720095320041ca4952b61b057fc1c317ba329610a041d2e001f750b80b95cb50a1801d4c881078d0cb03ea4ca0106cc81c2d7b67a81ee063fad976cec142c061dc183b060dc182f0778ddcc1d3e6ee57146d063a41e60066b5b8dbeea1ed8ec1077817c81eb91f067e0052250b340f4860b426b07ac9d94187722052e124654db3b055b81d3b060c1f46a075c003ad4d41063941e3c066a46b1bddbe1dbc7f72a3ad6c176c071ec1eb343f067c118000819a5002b8722017c0649802590d812e008f068007f02b08242b47f85e81ce732006f7ba074d4fe818645e20718c0150c4c1060fc1da36018f50690648cb072a88f01a3f73107aa81c3c3f82bc005078f40141d613a10071fa00965460401418ea0040779000c1e3b00207d843ac01f20a20a31f445ca070096534041cb22f5065b418f9070caa5b6cec100a9635040194c8c10617018e82b007b9c1c7d0749c1a323ec079f418363eb5b44e22af065f89800250c4c1073e8007c1ee2dc881972156c81fb507ecc1bef009542504e549653a04dad4009532105fc41aad071e01cfe073c06a46f0192d0798801ea4691c1de707b941f380608018300c1fa1077ec1a3e069983e4bb41e6d07ec41e31077d41b3d06ce41b37062e81d215264ff520d96eb4b043c03c41e66) (cond (Nat.blt j 30) 0x10057eb006062b801418b1006063a001418eb0050640759401018c1d660030620a900206107598007b2760c2063981962078c81eab6716f107ab418fe00707a70c2752001950dc1065a01eb14b5078ec03994c0100b6530041a226fa072876d94864126a07bb01b6706aec1d786fe07bd0df81ba13a000426e36f0040fe0600050fd06590010d072f800c1f7700207de00509a89a440c1d39067e91c432a1ce017f9001d01a42062e018a47b452673c07a8419ee0019d107430e2670687ff062e418217f5075e81e2715c8dc901e7e662074d818b30628c18a572c00c7534042237223075ad1e4007af031cc8201066a81cf90098c606e341bc1937874a53b047c01e7b074c5480187e00207b980081fee006072e80201901d25007067074980181ef70053215040101ef50053213040081fff00398394191723727d5fb07b90a381939077dd8a81cae1dfcdfbc1873075b91982065841c7a12e6af7626f3064ac00e44b5233236583941e615fa1818720ee7ee24d064e01e3307ef8193a27c07f901ebb06aa1ce95c91d41eb3075dd5dee994c6414e2061d769bacec109bc1bc58a10f80233781927874a63b052f15800442fc3808c5279c108064cd8901df107ee41935357d41877078f01f3c07ce819272c03ad8dc143506688187c00e6535041863060fc1aa143f6f4565075981eb2733564 0x10020c906aac00c1f35003205269003341b6e004068076d000c199123b005064e40141e1927f00513c384940141f6100507b900101f2300406bf4011906af800c2a01a2d00321ea8008777900c2a46c50a52d70b106d063d818b6076dc20a1841ee107ce419782372300a0ec02a3344c429060672ca20e0b0068062d41db6063c41e3d063d419b1068a4373f76107ae8fb418ab37e768089801efa273067941d3000913030198a1c28c55cb341b01a28760063c01e3c066c00321d18107ae0fac18a976606e8418b3076d0df01f324ea0a0d09c819e3271074b80101db7)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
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
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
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
