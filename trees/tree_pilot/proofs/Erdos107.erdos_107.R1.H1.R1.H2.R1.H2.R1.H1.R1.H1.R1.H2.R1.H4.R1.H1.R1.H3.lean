import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,false),(837,false)],[(1400,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100584032ea1c1004fc032ea141004f4032ea0c1002bc036a6101004e4032e9dc1004dc032e9d41002e803661d41002e003661cc1002d803261d41002c402ea5941002bc02ea58c101300f98650404403a6194100f00d9865040340366184100b00c98610402402a61841002d402a1d941002cc02a1d841002a402a1d441003580097002941f00261d5410025800a207900987530400a500d96500400a300c96520400a100c965004007f00b965204007d00a965404007b00a965204007900a9650040077009865604007500986510407c025d950101200a984204006100987470407c0261d141001b8021d91c1001b0021d90c100188021d51c100180021d514100f0076546040000003f0402a60c8101000987350405c021d4dc101500875350404c021d4cc10000000bc10076536040000008f0402ea48c100000007c1009872704040021d89c100e008762304010021d49c100000033c10087525040100259498100000027c10096524040000000f04021d84c101a00c621204060025884810160096210040500218848101200862100404001d8848100e007621004030019484c100a006521104020019084c1006006421104010018c84c10000002bc1006321104030024840c100a004210504020010840c100600421010401000c840c10000001fc10032101040000005f04000013c1 (cond (Nat.blt j 2) 0x4022e0eb965804022c0ea965804022a0da965804017e0fd865804017c0ed865804017a0ec86580401780eb86580401760cb86580401740da86580401720ca86580401700ba86580401e40ed76580401e20eb76580401e00cb76580401be0ba765804023e0fedc4804023c0edcb4804023a0edc9480402380edc7480401e80d965480401e60c965480401e40a965480401380d865480401360a8654804022c0edc9380401bc0c965380401ba0a9653804012e0a865380401a207654380401b40a965280401280a8652804017c076542804017a07653280401fa0edc7180401aa0d965180401a80c965180401a60a965180400fa0d865180400f80a865180401be0cb62180401bc0ba62180401ba0d962180401b80c962180401b60b962180401b40a962180401b20d862180401b00b862180401ae0a862180401ac0e762180401aa0c762180401a80b762180401a60a762180401320765218040130076540804012e07653080401ae00fedc40401ac00edcb60401aa00edcb40401a800edcb20401a600edca40401a300ecba10401a100dcba504017f00dcba304017d00dcba104017c00edc9604017a00edc9404017800edc92040340372e54100b00dcb910402c03b2a54100900eca910401c0372a441003b4036ea441003ac5a4032ea541003a459c032ea4c10059803b721810059003b72101 0x100aee618c424100aee614c424100eb7fb48424100eaff708424100ea77288424100e9ffa48424100e97f648424100e8fb648424100e87f248424100dff7248424100df48df2e48424100decbfeea48424100de7b608424100ddf65c8424100dd725c8424100dccbea61c8424100dc7f548424100dbc9ee6148424100db7f908424100daff508424100da7b508424100d9ff108424100d977108424100d8fe508424100d87a508424100cff6508424100cf72508424100cee6108424100ce65d08424100cdfd508424100cd75508424100ccff8c8424100cc7f4c8424100cbfb4c8424100cb7f0c8424100caf70c8424100ca7e4c8424100c9fa4c8424100c9764c8424100c8f24c8424100c86e4c8424100bfe60c8424100bf65cc8424100befd4c8424100be594c8424100bdfd0c8424100bd790c8424100bcf50c8424100bc710c8424100bbe50c8424100bb550c8424100bb83fb72e0100bb03fb72a0100ba83fb7260100ba03b72e20100b983b72a20100b903b72620100b883fb71e0100b803b72de0100af83b729e0100af03b725e0100ae83b721e0100ae03fb71a0100ad83b72da0100ad03fb7160100ac83b72d60100ac03b72960100ab83b71d60100ab03b719601008f03fa59601008e83f659601008e03b659601008d83f259601008d03b259601008c837259601008c03ee59601)) (cond (Nat.blt j 4) 0x1011ad18b661d4e41011a5183261d4e41010fb661d0e41010f3261d0e4100ef766190e41011a50e261d90e4100eef66150e4100ee726150e41010ed0ca61d50e41010b7faea4a41010ad2a772ea4a410129f72e98a4100cf772e58a410109528f2ea58a41012872ea18a41010d5093261d8a41011f72ea14a41010a7721d4a410109cffbe61d4a4101094ff3a61d4a410108cfeb661d4a4101084fe3261d4a41011c72e994a4100fc51bf2ea50a4100c972e5d0a4100c8f2e590a4100ffcfba61d90a4100dc766150a4100dbf26150a4100fc4fa261d50a4100f8d1872ea4ca4100bdf2e5cca4100d976618ca4100d8f2618ca4100fbcefa61d8ca4100d876614ca4100cff2614ca4100f84ee261d4ca4100eda61d0ca4100cde6190ca4100cde6150ca4100eb50af72ea464100ead0a72ea5864100ed4eb3261d464100eeceaa61d9064100ec4ea261d5064100caf6614c64100eb4e9261d4c64100dfcff772ea424100df4fef2ea5824100decfe72ea5024100fdf2ea1024100eacdea61d9024100e84de261d5024100e9cdda61d8c24100df4dd261d4c24100a972e58824100bcfe618824100bc76618824100bbf2618824100decdaa61d8824100bb76614824100dbcd9a61d4824100b9e6190824100b96618c824100cf4eef2ea4424100cfa61d0424100afe6190424100afe61504241 (cond (Nat.blt j 5) 0x1016e90e588681016e0ca588681015aa1e508681015a21e4c8681015ddda150681015b5d610c681016b95add6188681016b1d2188681016a952188681016a1ce188681016994e188681016910e188681014fdd6108681016810dd88681015f950d886c101196a718c281014aea6d88281014a6a6d482810168e086a42c101685086a42c1015fcc86a42c1014b54921d6582c10148a1ca582c10129614a582c1015dd086582c1015d4c86502c1015cd0864c2c1014853e21d6482c1011e618a482c1011e6146482c1013ed3ca1d6442c1015a5085d82c10159cc85502c1015950854c2c10139ffb6ea6410139558ffb2ea64100feffb2a5a41013854ffb2ea5a41012fd4f772ea5a41014ef72ea1a41013bd4e72ea1da41013b52f37261da41012dd4d772ea5641014cf72ea1641014c772e9d641010f12c54bf2ea5d641012effb61d641012e54af2ea1d641012dd2bbf661d641012d52b3b661d641012cd2ab7261d641012c52a0eef2e61d6410128d48772ea5241013ff72ea1241011fd3f72ea59241013ef2ea19241013e72e9d9241012b72e1d9241012ad1eb661d9241012a51e3261d9241011fd1db661d5241011f51d3261d5241011bd3b7b2ea4e41011b53af72ea4e41011ad3a72ea58e410139f2e9d8e41011ef2e1d8e41011e51a3661d8e41011dd19b261d8e41012ff2e9d4e41 0x5acda8a1da50ec101aa5a821d650ec101ab19fa1e594e8101aaa12594e8101aa1d2594e81019e21e590e81019fdd6190e8101bc2a7b70a81019ee1d764ac101baf2eb50ac1019ba61f50ac101b9f2eb4cac1019aa61f4cac101b8eea324ac101b86e9b24ac101afee8f24ac1018fdaf6ea718ac1015cee5f10ac1018fa61f10ac1015bee5b10ac1015b6e5f0cac1018e261f0cac1015a6e5b0cac1016e66170cac1018ed8ca1d658ac1018c21d258ac1016ce15258ac1016be18e58ac1016be14e58ac1018e58a21da50ac1018bd89a1d650ac1016a614e50ac1018cd88a1da4cac1018a58821d64cac1017fa1d24cac1016861524cac1018a17ea1e594a8101899d2594a8101891ce594a81018890e594a81017ca1e590a81015ce1a590a81017ba1e58ca81015c61658ca81017aa1e50ca81015b61650ca81017bdd6190a81017b5d618ca81017add610ca81016e90dd94a81018ab2f588681018a323588681018d6eb21c68101891d6d8868101889d698868101881d2988681017f9ce988681016c21ce586c1014ce14e506c1016f56b21da486c1016cd6aa1d6486c1016a21d2486c1014ae152486c1016921ce486c10149e14e486c1016ba0e594681016b0ca594681017a15f21e5886810179a1258868101791d25886810178952588681017820e588681016f9ce588681016f14e588681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x407bba87d65b0407b97b0987d65b0407bccbd965a0407bac8d965a0407b8b8d965a0407b6a8d965a0407b4c7d965a0407b2b7d965a0407b0a7d965a0407ae7a987d965a040722c8d865a0407f7ba8c95b0407777f5ba9c65b0407f3ba8c65b0407f1ba7c65b04077db87c65b04077ba87c65b040779770987c65b04077c7e9bac965a04077a6a1a9c965a040778b8c965a040776a8c965a040774b7c965a040772a7c965a04077076b87c965a0406e47bbbac865a0406e2b7c865a04076aa8b965a040768a7b965a04076676187b965a0406baa7b865a04076273d87a965a04072fba9ed4b040730987ed4b0407aab9edc4a0407a876edc4a0407a5cbad94b040731875d94b0407a1ba8c94b04077fba7c94b04077dba6c94b04077bba5c94b040727875c94b040777ba6c84b0406f7775ba9c64b040773ba7c64b0406f3771ba9c54b04076fbac874a0406fb6f2875984b0406f96f0875964b0406fc6ee879654a0406e9ba9ed3b040766b9edc3a04076496edc3a0406e6987dc3b04073fcbad93b0406e2987d93b0406bdba9d53b0406be987d43b040661985d43b040735ba8c93b040733ba6c93b040731ba6c83b0406b172fba9c63b0406af72dba9c53b0406b0987c43b040729bac963a0406b56ac875983b0406aa874983b0406b16a8875963b0406a6874963b040629854963b040 (cond (Nat.blt j 8) 0x42ea086010ba7518072a350ac1161dca75490729f596c153b5950a41018c5dbc3fb28a015700feca78058b4ef5c9c18e116b6e97376313f5443ee886010fba878048c48b4f94ef41d42a14860173a4a24260ec53452edcb86290429d482011641360fba74807729d0e41252b02a150e01d654329041d0c8201074321804018c80c15bd00963240725bb4ec1017f8eb9ca1cf9888f983fb262010754208041d5086010064203055f002590901c96ed4b0400638f2ffb6a81001863dbafe9b0400618418bfcbafe9b040777ecafd9b040060f7aebf66c100183b062e72ebf66c1001839ebafc9b04076dcbfed9a04076dcafed9a040060ceebfb6681001831062bf2ebb66c10018aedaedc9a040062b0182dbaedc9a040060ac18a9cbada9b0400629f2eba62c10018a6baedc8a0400628f2eb662c10018a2baedc7a040061ff2ebb5ac101ffeea7b5ac101e9ee5fb5ac101feeea7b1ac1001878a9edc6a040061db63b71a81001874a8edc6a040061ca9fb71a81001870060961fb71a8101fbeea771ac10018217f0987dc6b040061a72eb65ac1001867ba8c96b04006196e9f25ac1001863ba7c86b0407ef7e6987f65b0407f2edf965a0407f0ecf965a040060f1fa61fb7168101fb363a5968101fa9f961fa59681001835cbad95b040060cf2eb596c101eff21f596c101ef6e1f596c1 0x10075434041d50c6010753108050c5882c1011ac7e52844942ea1d2017767e408b0a1298888f0e913011a47dc3f2dd601cbda87a051f4485cf5f853fc7c43f2e1e0117acb8d96b043f2d46017e200b751206a1b64ac137a5fa01eac196558bf5eec036589411465f820de0707001abd0fdea419631ed76b7b97ef074073063363173075403f2a1e010ca87480439c1d01d57d4dd4ddcb06b481b4be4622fed964290403659141516420a07b65082410002dd51010b75418042dd04201541620b0406a343373f77d7ad6a7681d018c6bf72dd5241c96d42b042900061e1f8146a043077a064d1ea8025d89c11bd73b76543706299a8c18803b2a1414418364f647a4641605f20a75218042dd486010b80a87218050dc69c3ee996010702a227e07400fba74077258824107b4be46643200a874005d29882810fb7408053ed2a41c6df215281d654319041c01d0c4201071d653109058b42a14c601c85ed3b04066e7ae484c93322503fb2de013fd73376777766f583fb662010b64d45b458cd18ca8d32b047ed6510907b594ca41d65ed3b048624dcb7539041d4c86010199dbaf72a18a41664cb7d65b072a3596c10b75108042ea14601518620a04063e77e0fecb58044843fb2c6012f000d962704fac5e5bddd958f4f341dd087b658824100ed965056872f6606810a2009821104bfc02ea1d01)) (cond (Nat.blt j 10) 0x1443e124a9da5e94b04c004bd3dc182d0ff22100ed9630403fa5941061bc2d9ab765b90ac112b060814c16a003b650c17403fa51410a94308042a50c6016be543620b042a5086010ba5438042d470b20692bffe64329042841f7697992c10b73108054ea48681b7da53a040314d90868130214c420101cd1390183e57c26e060b819e82727fa52007f0a61724fa17e07b07a2220a50fb67c742a42a9300875410772e15241060242a58c20160bec018c804107532080440b85308041a94d9082814c29403fc070316420a04de428c04ca0a04ba060d01ed9c93c05d1ec1fd819d2006532104406432180438fb650ca412f9014a196fc86a932a042190ca01060cb72e1924101c892c9fa01d0580bed964390401950c417ec07500654210765bb52c1060a01bd9993905a1fe019b24ea722124060075432804025084c167e07c2242a16a50a815cda42d819b76f10a963180765b90ec1012a08d92f858838df060881a5980f882e9d06010bf0be7f1066adecdef53e42a5906010a96438049dc19ad0fb0e6cb8d65b042e148601301d5042013be0b85438042ea1520143085a932a04024c84c1546321a04a74a963a0616a58e8107a0b85318054c5882c10019a00ee4787f2658c02bd2b84c9e914b01942e15060133d854a92b042ea14e013b518acfb658ca4100d963505058c8281ed93209040 (cond (Nat.blt j 11) 0x403b6e5415b623a061d81c5680cb82ea1ca017670cb72180570fdb758043f6dd201063981aa07f82b80c75218050dd0f418f56333250fdb87804ac819eb0fdb6580418a562d4b10fc0ee0c7510804d864a92b0480c7541804031d51010c75438052c03e149032e152010630c74318044b9d2e18e8100d8bfa590a4175b864a076e3a5ac10077bc56c062d82d908601132db6e94b07fa50824100a9b6dfa4ac119bed1fc07b6566062c01a6a5b85fa6780fedb58043fb6de010a11e81e21ec1be5781fe060e972a62a22780fed878044e1094ffd4060fc32dd46010cb7548053851e5aadbe5bd432d5020100d93250403650941d86e92b06ddb64ec1b76d94b06d7619281864a91b06192a4ec10cb7538054dd90681076432804ddc32d4c6017a0b5d863a041d8c8601863a92b040530062a97a0ae8af8f0ea0eceda86290418ad014b8af15887a03942ea1ce01168060e418690629d5fc3bb65b8cac16e446a4660a6282e42eb65bf8ec10737330a93218042b84d42e8db00250c9c110150c82010643208056dc1dc2982882d800064321041bc025908810ea0148c187d0e46bb13b13a5bb2ad060e56dc18c1e8cf42a01901a2f17206512b22d343a41fcbd41f0032e1d010cb73180432dd0601b7d943a07fa50ca41182e94c6010aeeda53290550ea4ac1b7da54a0404f906094182f5ad0a1 0x41863eda5429043b05e45dc5ec3f831cc4201c7da53a040060dc19ad07e064060cd78c193d0b8060d419a3208fc3b83bc2146a0ed44f98d42e818ef170171167173162172001aee7ea32e631a0403f98d41001833066a41e8180182f5fb5bf064e47d83b01831065fc423b0ea0eb0c3c82f04bc69421a0777063d44a04a5084ffc7a82b83e45b04d802351a60bb1a4001aee7ab0c4140060c019a607774182c5bc064d99d0d98e0e71f30e9305dc8e83a0506bb5ea80190804142e640a0403f9914100182c066881cd92838c18285b8064c99c0d8881732360e43665ee27216f7c18a8edb864904021d904117776e4ee0b5075edb86290418e10764218045e41944bc4c08abf9950a41db8e65b041804ed4d84c4006094197b06c4818215b1064ac317276966933b60cfd79c9ac5a018fb06ad418e75ed12a1200f81761770ef1283ebedb8549041abc1bb12e0f513c1371260eb12501ffc1823065e41a905e5269062941821065bcf5af064a599c1a20060acbac280622d0fcb6580459003f2dd010fc7518053912d9d932db64ac101fe96a8ce1ff819740652d780990c7727fc065a8a062801ecd063d01aae2be0cb52180418252e50648d984ccd0067e916e906234873d00e9625076d7a4ac1db6e92b05a0fdb518052bc19233a18aa42c151b620a04075fc9fd0196200edba505fd4196b)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10db7538056a9589cd1ef880ee28006294187963106a81a444f418cd942d819b96290668db84ecc0372dc4100cb870043fb21e0100db8700438c1879067bc3802998ecafc18fb6b90f506cbc1877067941a8a8418af3990ea4ac115cb91991c0314c8601126d86e94b0717618e81011061f01870628069dc813468cf02b496fa73a061c819e006527c6203ae061d019ea0bb0a16362ba0f4063d819367320c753080492917b318c5504281536410a0590e55a30c864380721ba4ac100186a5fa065901afe061d98881a712c02e9950112d4ccd41fd2d4299d6e992810c7531804031d4d016f020025085c13a3061a419bf0b007662b2af0e9063ac192b6a9735641a90b07b65042413ab75ba42a056b04b41f07738641a0453400ab0668818602e42ae180060fd7bc193906bcc186b5f7069980299518120ca81d12a8df01862066e02a41bd890aa0388192472e52c163284a4c5508281642a90b040060f419ab4099c183b5eb379060fc19b50a606c6212a51a222606b063dc19210659418671ac0f62220e00f87a30f75251653ca346c0ef49848b0bd494251701f6142e9506010fe1b757a0c74108047a31f6952811700ed0ec00183b066c42881a018375e7065842f018390669cc2630f20f318dd57f4a848885f86a1dfd484584516c2361fe0f42c91ac3b923d1630bb52506767b (cond (Nat.blt j 14) 0x418f13b1121120065adca459713618e810a5067983d1ed369ba4ac1137c4da63a057d17d98caa42c10a91f2415320a0614ea4ac10036fe062f818e2068e04a43bda90ca01964063801a2e0ee66e066e01b72065e819e87ae063a8afc2b0ea84fc3d03e44b94c07c818a462a46c75ba32a040062f1aa0f0a943280418bf068d44983b1a84c941961062f41a2b0eb66b066d41b6f6bd7ab0639c18f50a5432804150c86010c54328042881b726243aa3a41391260ee065914a95a1598187e061f3b6a18e4100d94350519361ba4ec1c5da84a05dae8ca81c5d864a0610ea42c1067944a81d90c201c76d94b040062b99981ab506f066062c019fe0a32ba062c81a280f90bf6742f8064d02f98f819a806d899e9bc9df818ba0639101720783a037a12f0fc0e4064e8f0ba6328054ec0190c8c100a6434061aa50e8100a86470418a51a3843a92b0449c318c86013efc6d843a05dae90e8100a4325050caa42c15ed516320a042ed5a96f9f9b613a4ac1003ac18a063806a9c1858085901a818a2067c02c018a4067e82c5998ba819261210752ac6303be0b27f80b30e914800187f62f3bd0628c19f90ea0b06652e91e673b064ec18ab0075433049ed6f83fb596010bc0630b936900187c62c06699b90ed880ea0628019f60e70ad6622e606489b803f01b36061f819ec0712a8062d836dd4601 0x56ec1bf53bb493510ec2a548601fed952904037254c106ae81ae0069a81a686365a0060c9d91bc15fedb969057dcb8d4a578c19f1583b69d2010edba1806e9f596c106fdad321c6814cbd836d042012a1550c0cc7fb614a416abb4d853a069f614e810b43108042e9cc601317520a0400683ab00ed86505bc9006ecc1be2456abfb594a4100dc653041be2481a6006e941aba06ba9506ac003721cc130321d0601417620a046068dd5b5ffffb6a5a41417520a0403b6a10167c00da87304c809c108c000a962504ac1194eb49b806df815b98fbfb658a410bf3f10196e4fed8619041ba406ecc361c860157a06ed0015084410c7421807fb618a41633068bffb618e41ed8f96b041aa706adc037261814a053e748632a04019505410065413049dbd9504241f96410905fdca83b63d96c187b964a04fe4dec36150e010dba548048918cd9ec4c8010c40810edb878052f7e58c424100db85307e58c8241006531104890e3c0065f018f8063c018ee063b01a66068f1ef1cc19f10a84dc3f43f1ac8cd819722330e12f80ad7d172c3c1ba62eb192e08a473be3b816d13a127128065e0e836dfa5ac11c4060bd6d56dc36dd06010b21fb74ba63a04b24a0019786cb06e88310c8601063a41a370bc2f30639d9dd09418eb069844c83e1ab4cc48b8b992cffa58ca412233b813437ac4d853a04a725)) (cond (Nat.blt j 16) 0x53b50e4321486010c854380436ea1e012f72e16f07386e20e0b85d92b047b4bec19bd4bb33c3347ccad8f55ed506a42c107c0e17c3bc3c000e207c06cd41b3776d06d9c0372604100ec984041b295bb0d6a4037188414800be76906ccc1b630ae06ca440a00a17ed066dc19c29c1c2a070e42a18841c3b42107807907a4a106806906a0ab06ff8187324352d6bb3223254b5b7c954a0418da9029000bc76706cc41b610ac06c9ffb6a4a4107d07e06c801bf3fedb9290429c1ab50630775232cbb002a1d0810edba48041a397eea365ac107e00bf81d54942a1d0601002d0fdc1b9cfc1f41c20070bc1f97dc1c31005421604a83fb590a4100dc643041f9ac01aaa06ab02801b2606cd8285a06e061995500321d0814ff6ad0a334be15058c2c10a30a4fed620907fb58c2410a362e00dc63304037214c10d852180428b1f6152815326b4069a00321c40166906f061ccbf12b51dcfe4284a91beca9428ca990eca9c6c4afc19a1b7c964a042dd0c60153d74c853a0428c2c82c400a472f06ca4d2eb00741020429d042012e70d871080539998a1ea4868100ba87004198546e476078065e1bc8ad81e86a10c8007e54a921a041a81a783e072806c886067f9613067a74a921a0430610634a500dc96104ab4fb0007a06706ee81aef7255c321d0e016a206bf81a403b6610106106f901bf3062 (cond (Nat.blt j 17) 0x1061f55c41aa906ca41ce706bac0372a18106ad03b6a1e010da8748041ba00abfeda90905d85be5a8dedc19770edb7480721b64ac14fb3b227d0b7543804dd9db01abe0bc063a073606ba778067baa1be4ec1edaf93b07b7ea1e810ed754805d768ca81001ce02a64ed3218e81004e54dbb6fe62c10edba5805f881bbc0e0fed9329041bab1262818eb00dba81051aaea364ec106106ac43b69960118029d500154a832a0402e9d0c10679c03ae9d0132e14012e52b06e8dee41bb30fe00dc9630418e245d0ccb019e4066e9eed8f93b040072c018aaa63d92b042d0c8601b4c763a06d3298e810d543e47cc76d92b041b29013813f82cc1a206aeca6d92b04006f8c48d806ba81ca206de0037218c14ff0ba521804019504414bf06aa41af706ecc036195017aa06e9003fb6141062cc192170d981c018ff0f60eba5480418f01f5fe862090402188141063a018e272606bf802a195010ba86480436a1920100a864406e9fa1ac10086301043bd0abb6be62c10ba754807fb60c241067ac3b6952014aca5d832a053bcda01f81acd95d2a14e815a274a863a0418f5066942dd4c601237061c818e80f9003b01b6177706dc42f01d42ec2d42e42e81c3806b9c1ae56eb0719c2d98bc1c692d9071d81c3f070f419250648c18ff063a402a58541fed96190402e5894100c9625041a6f4f1479 0x106cf8c341ae03801e4066afb5fe52c1ed8f94b06dbb5ce8173d842a048981a3b9843109042dd086010063100071d364ac10b76108053c81b34a76c93b05da90868106ad329364ac1006dc1c6e06eb128c1aea06e801d364276f40a206d88193eb74d93b0423b51e93fc063840071d41c741b506ba01bf40a95b006ad01b7e074d1095bc8280021d0cc1c84d93b04193a0098637041bad07106c8c1fd5bc18c2801b3d069a41a3f2403e58d410eda758069d364ec11419ae3a452406ec819a23f3062e82d50ca012819af0a764180418b20a64328057b41b7924e0610a1001c6b1ab06bf01abe06dd01d2a3fb6e807607875a832a041be907e5a506aa41ba50696e1fed942904037250c1065fd5959074e01d363ef0b74208057064f02d504201b5c864a04407a06ba91483ae996010a64218056f801a24fb0ed52080403720cc1a6d832a05d360ca81b5c832a041b6aba6d74b04036d48810eb52080429904201b5ed74a04192bed7f96b06d75d9281001aba2a19364ac106bb401d9080176a832a040070c41aa406ec01955b01a7006db1006ce81cf03e16ae062c15801c54b81ae206bf002a194810eb7548042dd50a013b407c00a7542055071baed87a04016b06fa003b6a54112a475feda869041d9fe81b3e06cb81aba062a04c01ce847e3b9741a62560005a01a7b06e9dc5630699c1b37))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x421cc8601739642a043ae5ce01b8c973a0725f50ac106ae81ab800ed6450403f591415a6eb9fd6b043faea2010018fd268071dc3b6e6201072d01b3806d801bb4077a01c7a0fe22757200dca83041c3b070ad9bee32a1e8122c077904e58f12d43add4e0177b7bb00eb874050cc1ab8b86e94b041a75070ec2001d21074809841de2008652404026188c100a86230419757ab86a642a0402190901076e419714780098647049f81d2b06df19901b6e06ad83d85dc1c7afeda93907fb6a52410f6062b2e9b64ac112c37c86a942a04186c32f00ba652042b81aa90edb65807b6be52c1a86f94b061b690a81b6da42a043d01b7606ff01ba40702c01d880812589c1b295bfcb6d94b04c882d90ca0175b643a06d7690a810edb538054ed90a813e74b04f506bc43618ca0126b001b7b76da42a041c280e2070e8036a1d0100dca7304032a1c0106c8c037210c14730edb75805d7690a81b7d842a04d843b5d4e010cb7208048e8d9419a36bb43323906b942d4c860106c92d7210e81002d5086010762ff3b00002dd0d010b732180402dd0c811710b7432804cfc8e82d8c86010a63218048ceddb20ec1c6d743a0402d90d81b6c743a059d88c01b003699141ebaf98b0690f64ac10feb65806db290e8114707fb6ed84a041b62843d92b05daa10e8101a8419ad068e7e50c424120928b4fc (cond (Nat.blt j 20) 0x55bf7250c2417a5000372594106fcc1dae00197a076a0a072a81e64072e94c81e684bb6ee071d81cf407f074901c6406f881bba5f206fe01b3e06c981a2a06789ac83aea1e0153553356a7e30699f7194ca4106cd01b32630b96dc4b0765bf12c106ff9b91b89bc03fae9e015a2ebfd98a0616e50a810eb8538040065c4af01d7f065941ceb076074a41bad078f41a79069ac197727c4123dca41827064a41e3752d4d4448065a5a95895e0670697a106c241b47071a57a64f190a8107300dc645041b2b7b706cebfdc9a07f7195241dc6f54b041c7206cd80075e4193f2b606994c078c42a5c8601065c08722069c8906488a078d81820319f8d5fe5c180189de8194025cc841068ac9c14941961181c69c65dc4b07fb595241717b60e590a813c02a60c01001d6e064e01d722af065a81e30009764305bec1a6b00976030418fa0a97428041a3b0097613041e267f60b87218059cc3a1c86015f22d459db9968026184c1077fd3e4193553f6250639c0150c941dc54329041b2706c95bb725f552c161183a942a043aea0e010eda838056f6a3590a81ed6f54b0400789863e646e00643130771950e41070e1bb018ee0874318077194c24173e001b6306cf41c2fc65d43b0771950241070d418e7001ae8774064c81d22077e0010c84810b83218040190c941b8c643a05ce003719041 0x1077f41ca707afc18ab12406ee44801a73073bc3fc1ebb079f01bfb06b8d75475ae06ed4f00d9845059c8007af418a9126641bb300ed925055f01c6e001dfa07aec3ed49c1eb70629c1ee806bc418f5063a41873dc94109041bb0395e81c32071b19b81b6c072a9600ce0186f5a773f072856a038c181fd56f818715b400a8532048075e99b019ea06799b901826653d21b041ba106cfc62725bb4ac172472c2355b4630ec9fd4b043b294e01a5c942a040301c9c8050c0070a41b1c9c19e357b06df41b7b624c96fd4b06ebb26281ebfc98a041b80077accb01ab10f206e9c1ead00c964505be9c888ad5ec6f81862062893ec1ba206df9676056c074901c3e06cf88071f01c787621e175a842a054ea10a810ba7538043b694e010eba5380697610a811ba164014f83900077981de23230ae07a981a13e43a41b7e008432504025d91c106df801d0c94107a842b41cb14ec71a06fc41bf90709c1d31004321004294c86015a412200a543405ee801d50d817e3b5c643a044837250ca410094325050e4c86812687c03721041736734b86c94b053981b6d06dac1b6906fd41cef06cb4036591c172ac86d94b044cc0324c941070981c3ab5c863a041c3706c97b23e52c1863d92b0403fb2d014390feba5806ddb24ec11a2073b81c6676a842a06ea3a52c1070f14942ac0101db42003255141)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x15af832a90b056a56e4075b863a052e18cd9dcee81b385a900eb01ca506aec1a3d6e1073f61aa48681068981da037273a06af81e77078b1ed0cb41a62069e01b66064f9394c0ecb658043b2d4e010ecb548056fd4ee18681076811fd5b85c4f5a52721ffcb6d93b045e06cd2dd3c52ad52e18e814b30b86438056c00079881cf4068e8b16506ae1eb01dba62b0eca878045b002ea1c81074c81cb46aa5e20ecb878057fd98d9eff6508241fd9643907f6590a41561533fd943290418393be5ab0b86318054f0006eb41bab6a36755f900de458c1d9e56906e88036484c1001e37078d8ddda901a2a13906ab01d2813807bd01ef813c063900261894107ad002194981077b81ab06a80682818ac5e55e420037251c106f941875b86c42b05dd84071b1aa01a2cfed9829041a35069d59ed2e5b541c350a8532805fc8007bc418bd76f767c86d42b0598c1bbc001e2d1344b25b652c16a2764071980078b01e2b36c67f0779c0372a04122100edba70403b6e801077880372e041069fc1ee9062d44b81be312d079a01ea606eac4a54d41ee553806f841bbf066addfcc0755a967dbaed98a041c6e07183fb64c24106de5d95b5b61650b753280418c18a27018227f607ba81bfc06fc86d81c2c1af0a7432806e9f652c1072f02e9c8601a76d94b069f60ca814a7235864d93b041ca4001dfe 0x1073981a687f6077881e26069801aa406bf01ba8079b01ce8074f802a189416744e4074067fc1ac607bd17e5af52d19c93c550690735f8628cb8d92b05de94ee086810cb5438046fed5364ac100f9c1ce0069f81de0074e06c4fe81d3206bd81d3e060d01948fcd20453200a8633054c109909ddae10e81428429001ea43e4072f41a7b076f46b88f01b069cfdd35bf07ba01b6b0cb7438041a3e7ec077f01a3606bc81d3a5c61e206fd94917f52ac9f93a3fb698a417edf69928143900f801db9072e41a77074c41a01d2b1aa060b5e238187068ec1d7106bbc1b7b07bd54954a93b9d6ea128152a4e41c1955d56817b803be074a41db7072dc1a39075bc1a7506bb41b79065c53e1206466428706a94182b4ec6f37002190dc1074b82ea10e011a60644e1234572cb8d94b057a82e10860157b842a90b040069841e781d6cc1db1072c41a6f06b9c1b73078dc1cb3065a41f3312407bcc1ee00c1d296604b00606a94a05be4bd0ca8538054065c978c0079d8ed81caf068c41d7b07cd455af076bc1e3706bc5bac1a6f06506c9dafda9c1e40068f8ed41cae068c01d3c065981f3012107bc036ea0647626be67d0ecb748059f92fc0079cc1cac068b81d3a066f81dac00b865405eec1d6306b841b6d065953b01d235e44aa0659d4b92f4562c5b45b5001a2c074e01ae006db13f002a18d41) (cond (Nat.blt j 24) 0x132c068d0036a194162e53ac7da85a04d076d2e0f64ac174cb83a040430fed9209041c62841920b0419e5628001b38074981aa8076d01a3812f6fe4ca581eae060d8ebc1df207eb1cf01eac074a01d607362e40ae6ac07a2e86f02c1e2806aa8e0ac25bbd8a402150841068ac1bb70639772a10a416256f5d963209042ea1060174ba83a05060c8281dca8329040079d01cfe06a80182e2c218c8601074dc1ea53a672d0a56a37332bb2bf07100ba74204c6e6077f81aa0102881daa07a881cfe00cb977041cff6ac7f76eadc9632905bad88400769c1a2b076c41df50799dbeffb258a41fd9620907f658ca417f0062c97f418b66a36775f9620da85329057f803fb101cf406ba15b41e34069b81e7c069d8182437d3f6dcb863906e1b64ec107a2e472200fe01cf106b955a81a73060841d7f06c9c1e77073cc1df10758ca0065433041b2221cb01d6867f53b0760b864180445610665f51a25f0cb8d93b057fcb83f64c82416fd6ef67300fcc1cec069b9ff01dec079c81cee11ca01d6467b07206eb93ac506bf94b81d7a067f81da4077a01e2c0699819d606f67907a0edb548058bad4f64ac17a07aa5392af5f44fc66b001eaf3f0081ce9069ac1de50c1d7707f06b95df5be54e9ae1d06dadae93ec007ab81eaf781ce8069a81de40098627057a4272306ba41ab56746403ed074e01de6 0x1079c518dfac18d2bc2941eb506bbc1efd06294ff91dc1b3306eac1b81ae1114813d0308643180589d418047a06c06afc32dd4201072b01d7206bd018a206ca9eb97a01fa607ac81aec07be8fed1d01e6e460060b0289ac1606ea10ea4868110193575ba43a07fb650e41062a40475072a01a300676fb6a4066b99831920b04bb1a640473201d6c070b81b247a8077901aee079a10e9f881e6000a8627041aa507b6a907ba41eab06b941ef3061ecfd11b418250cb8518041ba000842160440620728c1ab90688e12a4868157375ca84a04046d081d81d6606ba01e624346a406bf9e8944a007a981ae007bb818763ef46806df19301a682169d2c42bc007cb51b01d6507a941abf07bb41ae7061d4fb919c1e614337ff0756a3255d41e3107fad9941aef4c2a550e010098547059dc1d50c2016776ef06688b86e1b652c1538642a041fe87387034832e10e015c1a6b480465074f81e7e06ae01ee606b80186e3e7460078e90b1fe032e14e017b306dcee3659281b84d92b054071d590e482c1067f02e990e0166f64a920a04c6190281431920b0432e0c601b8d943a04043a0605c18c1d3306c9d6b01e7306ab41ebb06ad418633bc435078bc1bf506d955d4e06bad084c95dbdea5fb5fcd9c41dab66c5632f807ce01be5008543306152a4ec1722b84d93b050e832e106014611ee1b64ac1))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x1005321604283877a22013000b874205d841df506d942a41e01eb707d841dbd77bdca852905dac18b6dca854905ae7f594ca410e167800fd96505eec84ae3b25681dc9542905eb4283d0749ce3c007ca970e4076d01f3c06cd818e443d6df904f1df8283007ad81b387721f86a473a077b81b3e0a20710e1079b01eb007ce81db60ba076e146b20086430042190c2017c19a00fe1f073f6e8d9431090501377710ae35ed43fae1e012002590841dc964290765908241077ad6fec9429042ea0c601a8c943a0401c1aaa3190a81073e9ac7b1bf52c1b8ec65a04013000fd9450421908601073d4007bc1e902ac4b4187c0636ab001ef7076842c41f2906c8c18b142a21ec44a5dac1ea306c95c9c1dbb06f4bb079f429c1da5d9643290418f46b56b306ab1bec2a83b1e8aa3259281125001d7e0ae07c981b20062b909c57ae12676807a801b227b433c360724076e01b2806c6c1e7a07c901da06e60eb00d9545059e818f167bcb8d95b0428266b167e7740ea06aa36a150a410e76a907806a94485ab9df429404a10684b40aa075e81eba06bd01f2206bf018aa42347c079982820079d81fe806ce01bb0070f10b11a018247f0060d1ae19e9e58f06c181b41801a7c06a916ed8814953e446819687276b0008532105a06f530065318420a0405bc66353a942a04193a723011f11075d41af7 (cond (Nat.blt j 27) 0x432e08601b8da32a0428ac6f7374076f032e0ca0176306e9c1ff6076d41b65076c4197dfed940904f9530bc0e93f15e9077a99aa99364ec10ba64280569428a27f2001df9072ed906cdc1bed6e786ba32a041db0065e004fe077dc1b7907b8c287d07bcd077d0609d39418ad5f10649c32a1ca01075817ec1e6c072e1606cd028a407cd81b70070c01fe92e906ed01bea73407bd868db90b9c6941dae076a8dd4010c84c10043211041974a86d93b045800350c9013b4160ed4f93b04eea1368ca81b5da32a06db68ca81b7da32a0403b6100112207af8bcb2dba12c154ba32a042d90c6017e16345fe013bc1de806da818f816e078f81caa201b2607dc11c41bbc06d905c0507888183e72616407af01ee817607e6b672912506c881d7c3aa00b821204ec03b2c8601cbda32a040077901b6607ac0286a07db018f446d06d805b01ee016a07cc83b418be6e47e6078e81f661028726bd06ee365bd0ec16f3076a41d7b068fdb9dac7fb250e416e507b887d01a2a6b116c6bf064d8286c7ba001f69077841b63063c51a81ead0a19c1ebd7f70f10af068077edfc4dfc5a5d9ce8deadac41ee306d94190e06badbbc416707cbdf8c3a818bb6e16e3a85d42b0616a592816c007cd01dbe0ee07d981b60063b919c195fb8599ea01ee006d88b06ba1bb03901de21ff079db7194c64107aa42863 0x6a318ca81a8c932a05fa81e2c077b9ac003f64d41ec6fd3b04e061901e7e0b14a0dc963090772590e41075f00190c0c1066c4025909817330fb060d0b9c1aa40b773f765dca853904007ec028200a09028215612c1e3a06ef0196a07a0a3a1ccc025d8dc1077e42a1cca0107c9028be07cd05c81fbe078e84f81fe607f806b81f3807aa1ce0287d7e707f07ac018741ee070981bee068c81d34066f819ba061a01de4077981e22077c1ef9cb8183a0719802a150810eca548043079d08c325bf4ec127d23003b27f4ec10609e9724ca81064a02e948201014dc1e30073c81c01b6e0a2f81f7006ea81bb207cb01c6a0a08cc8c196006fb81c2407a981a5ed818604fe062981f240e606da8b76e681f301bda86d42b072e350ac16fc2ff1bd3f006807788eb5b0ed4218043b6c86013f43f5179edfa84a04036d084186da32a05c1771780cb4208041efacbd864a04c819c9f014b41e26073a01e7c06ea01f227deb018364f4061f01efa0bc06d801ef20a2b01f6606e801fae064d92bd4a018e072606606fe81e7863620e06ca199c6b8d932a041a6ded9f43b047981dea06a802dae3650a810e306db5fec2856b992a4ca81001fe7528078841ba307bf5a7a7060c53bc18b707d841b7b07ea419314aa523062ed8c41e77079cc906c9c32d5060106c899841ce206006cf8187607bd02d81b3a)) (cond (Nat.blt j 29) 0x403f58d41063a81e3636306ab8d883ae5d201001c3e06ff81fb6363071e003258cc107df41f6d066c418829277f97a1061a82066a41aaf341e330169c1c76066c01f2e0a4e4b9089c18b406290b87724c4241443c01e691c3e81af9b85ed4b04ca40250c4c108543180405a20a49c03fb4cc107ef85681eb806bc81c70066a8407bc8af888418ae061f819f2303addf9da01e64ed4fd3b05df01f7906b86e1bb52c17676ddd419ec0a4881870001c2706ae428f72ea2eb0a380606aec1de57ed07ad4292306bbc18cc07eec3b64ca01588dc4071981aa6068a81e280798ae5b70ec176b07ae4197f0729419ef2bd85b932a04af4c001c2306ad428f32e62e70a2f0021cc90106ad81de07e807ac028fe06ba9e1c1fb623307f801c68066887e01ff007db83b24ca01079b403724d41c96d43b041e21078e41a7d181eb3065e4adc9abae7f4ec107af8686b932a041ab507dbc1c3173c41da819e10a3dc1865001fba0a3e01ae407188197c1f207fa81f68070e819ea067c81dfe078d81a7c069eaa170cac1b85c32b05d801974071e1db43ae152012632642b1001fbe56f16e07fc01fee079a01e6c079a81bea2a907d901f3407bd819780a3b93c42a028f60a3d0014c8441760601fe539e941831dcb861905cd94d1dd828e207da00218c4010a1b81875077f41be90bb7eb2a90608f2a350ec1 (cond (Nat.blt j 30) 0x40072881cae071b828263b306cd029723650a0d81f3007cb163829a00a5f81e7eb97d32b04906d9dfa8186936f370072cc1c7333d0729419610964218041ee8c64d32b0419bfb87c64b071974cac106306ce41941ac19f25f4cac106480eacceff7194e41dc6f53b041fae07ab00071e41b2b0a5a4cf0cf41b2d072fc1fe507ed419f9b96d32b0725b4cac10a5b4183f0b007cac1ee3063ec183d06b841cb706bcc1a7b32b067c41e79079dc1eb3067bccbc1a61d96fc3b05ef018af07332f073d81f8006c9c1fef06f844096321805cd41cba067d02ea1c601246001c7206c9029623350a49070a83218040258c841281af83402a18d01001cbc072d8ae06001c6d5e4070e41ff106bfc293d3300a3fc0260c84106c8018cf73506ee01a3414287c07ef81fac07df002a1c48100863210429607a40eba71804182f061981cb9001bb4141cae00963230419e71bb0fa871806a1bf4ec1001c6406bd8293432732836b069e81bb072d069c002a58d01061800254c8c100a953404197b2f60648c18fd0edba88043aa1c6010718c0070f81c6a07fc9906e781eec070a81fe236f06bc0292e3210a4f0293a50d7a70b96318041b23071bc1c2f06094caccb01a2107a94be41c61065f418fd0629771950a410688821d08601749632a043b25d2010ed9748065f18ca8197d632a0419c03718d41 0x107be402e58d41069a1ef41ef60a7a01c220a78803258d41068e418b206eeee1b24ec10a0e81c32075d81a6a072881e2007bbaa1b4cac12e87a44fbb5e864a054851994901db4523002076d40073981cf263d06de029b63a90a5e133829e40a788b68182f06eb01cf8072e01cb63a2062b8ed0ed41aaa0a1b01f2e36f064b81cea0689819ba06698fdc29c18f43f500dc651042a828a9065a4197706aad7f01cef00fed65057dbfb594e4100ed655042a019286f306df8286207fdbfb54c241c97e32b05a07bc81ab427eed6f53b05ca8d632a043b6a1201003944241b6e0a6b01b70074881ff8068f029b20629018a3068a830648803fb250106cdc1f6107af41aa7001d200a0982872063f81901eb8001cb9630181b6b0a6a4df0df4283306db5e881c253e0073f41cfb06bbc283f07c84d881a0199de94d8c8681073f81d24074801d220053210042823068dcdbc02e1c481061f41903b6dc6012e6067957cc00a3b81b680728028384c30097633044774062002ec1cf8fec9639041fed067fc29a7061e00072c029ac0a6b81b620a680dccffec97290429610c96318041b74829631a05fdbfb25924100ec965041873379071f41c7936733fb190a41072b81ef23418b8067a81c003b19541fec6539041bc282807ef2e325d281fec5309041eb826406aa3b1bd4ec184a932a042c83b2a1201))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x1567071b829e606180ce41b3a07d901f2e341e740a0a81cbe062981fb017b4f6061ec1eb007cb0e067f81db206a98644c4d5e86f93b041fa37e357f0fe8748055864e93b041fbf072aedf219281072c12945a94ed4d138c6800704a99e029ff541f2d581a7d7f207cac29fd070dc29f75c1a6f063a01bf1602871071a41dad06a841f25078feddb18ec1072902878072b8307fa1853853253a53907fa9db68ca810029346449d9d429fc481f2a4c1a7a7ef07ca029fa070d029f4501a6c063941bee54286e07c893942922069c01f7432e53e474069914fc1c660a6f8183833106cc81f3c0a0881cb607c98187e07ea05cd3b95d4187307aa13901f2c068c82926076a8296506798036ea0c1561066a4bf94a948c1f7b17a56207fb41aad5290a74318055a12f92f56913a429795a35b1062e400a4c561246720a7e4f07c9d0069ddfb01f250a7dc1c310a7c51069a418e206fad20a1ac1a6107bfd38828ff069b41f7132b53b53c0718c29bb060d4cb81b2f07ce41f23c86d93b0429b507ad01e6807ff81cb2061e81fa416f4ea4e007ca01f2000e96350429d8ca010d76318042dd8c601ba7d96b053db2df65ac1cb7e96b06ddb252c132807dc003b2c9817afb5c632a0403ad4901071dc1c7d081fb707ecd4ccbc13f12f52dd5d0c9c1dbb53b46d07ead388ca00243dc86650a7b0ca58c681 (cond (Nat.blt j 33) 0x4bdd5b55c81fb70a08c1ce700dca3305a1b91a000da32206d728ca810a2baddb612c100ed860054c9fc819c00a5a41b84f1aa82a3106707cfc1a01aaf060901f3d0a8bc1c690a8a41a41aa1063e81c2306a0a28c1a7907cdd3e8293706a941fa93635735740a5d91d93e41f6107ce5b0a4e41f3b062cc1a670a4ec1ffb07fdd5dc19bf066ed5814841fb13bc4fb3bd3340c28ad0a08c1e7d594fc1cb957fb6d832a0400a59c4e81b1aa02a2f06507cec19c1a7707cd53e0293507cf41981aad060881aa307e9cd855c55c82a2d071e429f1061ac1a7f36406d941f6f07ce41c670a89c18f80708580a7b01eeb073a418b107eec6993dc1f3f74da0d9d6d9fbcda41dfd57d4af07fb5490da800a5981ada9c4e42a2e06407cf01941aac060841f3a0a8b01c660a8981981a7e063dc1c200670a2801f344f70a4d01aa207e98d815c12981a76571071e029f0061a8d8c1b6407db81f385c1e7e0a0d01ce8062c01fba1a55205a7062941eba4f607cf81a64076f01ab000c6324069718ca810a7d03fb296010fec2180428b81c1f2800d83220403f60d41ed8fd3b041fe30fd8748072fb61e81064b58072bc1cb516f5605391a507fbd3a0a4aa0a1fc658d81f94006112f67d0a891a07cc9b06a89fdc1f300a8881c3c0a7f1c069d018ed06fd9d0a1d81f2a4ed0a4a81a7807df0cd95991f01a6c 0x428e75f3063ec196807094237006ce418e3063e00070e018ac3e1dc942090400a6a57c019b00a68028be62207c80193d0a0e82962235066ec1b360638019b9063d72e150a410728d0b006e707fe81aa45bb57c06b881ab60eba508041fe500a7502056901d2a2b7005060b81dbb07ee41b7f7243eb062ecee800a68802618cc10a4ec1e3dcb86329041e3e37b0a0a81fb64232e13f406ac000a40a5fc5c9b802a670a9941cb1071fc1f7107dd41f7307db41f41df50a8fc18e907e07f53052f06ba4297106b941abb06abc1ab70a5b41f77060e81fbf5e0064c0de41eb7070e56a41c16a82827381a3b269720ca8107fa003b29401195e4794282f0a0b56ac19f3ecaf98b054d01fe40eca7580558329f65ac1562073b028be00eba5604198016b07d0a5e1ae42a6007652807dc01c780a8e01f6c07806ac0192907da81ab407ee02a3e070c81a4282007d987ec8f93b05d720ca8107f8829fb07be949c2964072a01dec06b801ff85e45745790a0901ceec7da32a055dc3b1c8601ecfa87a0400771656b30a8e81c01f6807106ae0182d07d981c81aae07ec8db01f64071c82a3206aa819230a8e01ca40a7f0187636f06dc01f7a070b89f41c2c0730a2b01f605230a5815f12c81eaa0a180fb41de806af01ff4073d01e72358a3b5be4ec126a1b24ec11b85723390dca878055ac18e5573)) (cond (Nat.blt j 35) 0x5aac1b296630c0077901c07841ee832c07690293c4e9281de20a3e02aae0a79829240a280292a066a5b959883b29d2010d084cc01b2906c941b27065f909c1e71baec87a041a620c28aa5f4001de10a1f429a50768429394e61d19828bf26906bd41ee50a3d42aab0a78c29210a49d8c0a06ca41afb06bcffb218a41fdc962904ca8d065e41be10ec8748043ae1d20107997aff722810029e60670a3bc2aa50a6f428650a3ec28b10a2e4292162d0a5a41ffb068cd1881e6b078fc1e23077bc1af307bdc19750a4a419ac067dd1901ea9079e41a6d0668819ed064a594f086c1074c0197f6370fea748043ae9d201eafdc9a041b2507cb6e5b70ac10029e06270679c29b70a3d58e41f37072ec28710a5e428b30a3ec286946460ebae17712c1062d41f7001f0a6d428f3065c828b106484286f0a5dd0e019a443c06b9d8dc1f350a39c2a7d0a2a43fae920143e06b90196c00a7534041c330a731080418eb072d018b1a4b873a04998290c420106d981d240a754380401a960282a0ba32180428670a5bc28f10a0b4282b06b941aed06e943b802e94d01d963109041e3753a321a04014c40813ac065f50941ca543407c9c283bb86c92b0400a6c08cc29a70a3958a41f27064ec28a35f7066dc5072ac3b214e01c85d64b07f590ca414a3063901f382390628c00a6b0d0a68c28e1065801972 (cond (Nat.blt j 36) 0x41c2675a863a041aa55745e00a1dd1ffb23e5ac162e0a788273607c37342907e4a2067e92c41d220a2e01fa407f01db828a10a83600ba7508041db2001e211fe76c0a86318041de00a5e149419828bc0a79029340aba82a220a58028fe07c90aa5a1d19019ba00a7532041cc1ead072841ebf06edc1a7f0a1c450a2841b3906af4ae1194296d43f42406a84192057173106c841eb90ec753806d71d9281fec76290403fa2b207ef418fc001dfa0a60a8941dba66c068b00150c48135ddc29710a2d429bd4fe7d1f828f72a106cb5cfc1efd077dc29fb0a4e4293f0a7f41b2b1829f93666d9f5ba8195a43707dec3ae9ce014a4073f8b437741d41d372150a4100fd9360528c1e2806f801a3200fd435042ae3432064d800a7fc7c429280aaf828ae0a2c029f85f006cd81b38066bc02dd4d010fb753804283807a801e7c063bc19b00a1bafd98a043b2996010eca7380402a1cc81073901cf263607da800a7e01ded1ea0a4842ab727607bc429654f24c28a90a6c429ef0a4b428eb0a4cd8fc193b531640b04010c40c107ca58f019aacb86209041ef807ce029380086401041b2b065e81aa707bd41ea942d3f77e375a864a05fec1f2c001de71e407bac1da70a4fd3b0d0a7a429270a28428bd0a3941e3d074f5953e4ec154a863a041aa707408193307c8c19a40a4cc1b2706a8c1975429 0x100fed93041efc06bb828bc0a3801ef86a25b8070f07c99a9a9c1d6c07581d69086810ad881fed07f9c1fe9ca6e92b05883fb644241072af20fa4ac175a821a0450763108042d8c420107cc57a57f01a7c5ba5e7b7eda4a0400ad9029210a5e42b2f068801ef306b9428b70a4b4293b0a58e98f646c1863d91b05aa2d7298e810a3c82d0c82017620b53108041fe8076d81961a64d82b059a832990e0107707cc8023a0e907cb56b01f610a2e41b7f06ddc2dc1a33074ec1fb91429216b6a76c94b043b41f6c07ac8186f0a2c02e9502017b9c64d92b04907cb92ac00a9908d839428b506dec1f3d0b3068bc1d3707ed428b907ee41f295a806dcd8d6e9f64ec106bd81bbc0a90a69829d08601b76c92b0428f62028ac06ae00329d4015fd4b36a406eefaff71e81a54c93b06972192815fbfdc642905ebdd7190e8107c9000bb0a4956fd9d6d71d0e81b5c763a041ef700763170419765e1075b82a7b002a36078ac2dc1deb0a68d4c01c52c01e290a39c29ef0a8b4296b0a4a4297167d37330b067c860a8acde01b4dd819ea06c469070ac19fc0669429d4c6014b3cb85329041cad0aa06cecb812d41be1065ac19a0070b48943b21520106ddc853290400789888c2c9dc461cdb81de60a5f94ac1b028e20a7a8293a0abc02a280a598296c0a2981b6c06d801b680a1c019e16a507ad01ef6)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x106fd829a00a6a9cbd3d02c819b106db93d93a41f6a143bc70f107f066a83b41e2600ab06f9fe829bd0ade41bf1069a81f3d0a5ac1b2f0a484297707cec1b2b0a7d41f3906fd4032e1d810a3e12c9b897e01be86e3074c02ae10a49829320a5f829a80a7a8186f52b52c4b30607e06e4671201bb600dc933059c455276bf07106e7ae4f10af066b81e2306dadab53c81f670669c29d90e017e4a5d864a0402190d4101fd01bef0a3cc2abc0a484292d00dc86105ac9f8029800ca753804329d460107ea41da306607ffd3fc1871002aaf0a8f8a85fbc2aa60a79029b80adb81be6068fc1f320a5801bbe07cc01b205215224a97b65970a7a91e43fadd60106c8c28f507cb42a6706fa428ed4a76b76b806190032e58c10aae42ab50a3e8292267e6bb0a5e029a00aa981be606ea028e806ab1dec50b5101f9c81c842c01a670668c197f077e01da6075e1ab41ffc07ff9707d8a99364ac1b5ca64a057c801ad0aaa82aab7ea0aa8429bf7b106e943b69ce010a4e81c6c0a83108042a4c4201399e1ad429b000865360402614cc10085317040254c5c1201a6e067f03c9458c42810095103041e2a00b5315041d7b2cec802dd4d8107fbaea364ac1065c01d6973a821a0473800a9f1ef03f49b82a750a9cc29b17a306dddda9c902aba0a4b429a50acec1a2c073cd8d2ea3652c106de003fb6541 (cond (Nat.blt j 39) 0x1002b213f7002afe17e002afe079002b2000976230401ff065e001fe066b400abf16bc01fc00932030400aa9c5dc18362e80a7e42bb5070b41aa6075b41f7f07dd41c310a4d54070fc29770a5ac2af106ea54bc1aee76407fbc1e31077a41fab07d842b12f828710a1ad8f41869078f4e11bb5d8c2869069af21364ac10a4f18ead72a1281061e001742e50aa901833441c3c0abb81ba606bac1e2e0a5a01de60a1a0b4b20a7d82bb2070a81aa3075a81f7c4bb078e9d841f3e05431080418650e6079f4282f0a1b54ac1feb0a8070b42afa6ed241a6c863a91b0428640a1892e8318c42015b306ce41b2b0a0e403190d010fec6580418a406af6a1bb4ac1c6ea84a07213b4ac1061bd8c000a9ec5ac182a0ab9c8070cdb94293f4271c2ae506df548c1ae20be072fc1e25076f41e6f06990283f4b33fc0a0eea1b24ac10a0c81b324a800ca87404032a1481963ed2b041b210fec85804293406ad14002a751652b60a79c2ba306fec1a74074ec1f6706ffcc0a4f4032a58c10a5d01b38102ba6005421307725086414ff4f6067dc00a9bcac829e30adfc1bf7069c01f630a5c41b350a49c29fb0863108041bfa0a3f930a4e82934182a803ee4dc1101fe707edc014c400107306aa14b01db06bc0a0c828300a0b849c3881cf600fba340402ad0a5a829be0ade81bf2069ac1f3a13f0a7d81bea 0x10abb02ca8441b79079801d9e881d240a8a03d02a767bf1200772b91320abe81cdde8286c0a9e81c3e0a8c02a780a1a02ed788a728073e1fcc2bf10a8dad4f24ac100b75320451a41a00aa80183526cb5ca73a05798287b0a0c49aa9cf64ac1067b5cb02d43e02af193a4ac17a00610a2b402646210098d8f803b32627290019207e900ec41b340018feedaf96b040063f018eb0018fbed6fd5b0403ab073c00063e1b940063ddcd403a82ae00e9eddb212c100e949ec03a4b7ca54a0403a2060d003a106d9c03a0cb7d93b04037eb7c863a04037cb7ca53a04037ab7c953a040378b7c853a040376b7c643a0402a6c93d92b040372b74c92b0401ff06af40062f4187d0018bcfeda64904036cdcb7649040062e1ff80062dc187e0018b6061840062d418700018b472c009dc18b377e009dbfb24ca410018b076d0018af4a10018ae060840062b7fb508241009bf724c82410018a9fed61090400629c28b0001f3b660001f3a0eb984804007cb02a5d0e01001f2a0ea971804007ca02a5cc601001f265e9006f4ad401bc6a5006ed8a801ba6a7006e59f001b806bf401b776e006d8210c8601006d01b3d006cc1a36006c818a40018700b700c841dc00aaf4032e59c1002abb0a0002abc00ca9670400aae819c00aca1dbc00619c03fb50c1001eee00a974404007bb002a5d081002b245b4)) (cond (Nat.blt j 41) 0x10c1be70fb7518049a85e819a506eb828f42201fe0aab01aaa06bb4507cf09ac1be35e35ba06bc41c360698019b10d6e04060852d41822076a018f17fb07d9800acac2a6d06dd978c2d0296b0a9bc296f0a5d43c81d630a9edfc5fd43bc2c260718d6c49074cc2a350abf42cb906206ea81e710a28c287d0b0a81d350aafc2ae907cd41ee1078c5edd7d02aab06f897896e41f61070d419b006fa43fb2d201c86ed2b044b83da8631905999ff86b418ed73d07d8828ac7f701e0aaec695518c4281b6c843a042dd502010a2a0283e73a0e3120065dc00abd42cb1681ba20a1cc28750ea0b0881d210a9a42b230fd0aa8c2a7f0718dfa04a440a9957b01b6e7af6650eba5180598c029d448107f07b8c1db50a5842e09b800fa0a9f1f944983c82aa0073f82af20b2b9706dfc286e074a83842a2e5e841fe41f5ff05a05b030a5882841ee207de029d44201002a660abc02cac541b7d079901e9e981d280a8b03e02a7a7e312407b2bd1360abf81dc2f828700a9f81c620a8d0286c0bf5e639cb01cfc7f70afd42a3a14218710b1aa0a4f01be507b8000f70a9e5f8848c3bc2aef0b2ad406df0286f0a9f41c610a8cc2aa90ac9c1d270be073ec2a650aac42abb0b51a20a2c57cc1ae20b18589478c287b071fd89989c2b2f0718c18270609479418e273307cde95364ac106ae800a98c037248c1 (cond (Nat.blt j 42) 0x1075942a69122075cc2aef0abe42b3b64d0b407494b1c2cf40a694297d0a59c406bf01f6b060a430aadd8801b17c82ae70a9c42a6d738421a044d54139678060c06fc18ff76f07dd028be060a40120075c570ace4b0b20748c9081afa07da41c050a5ec2aa10b6171075842a630acac2ce706ee028a70b0e1ff81ba21a00aadc5e81ef32ac061948b80281bc3fc1d70582b380b107488810297a0a9f0297c0aca82ce606edc28a60b0dc8a8293016b06fc81f6207bb81e3e7e4081ba10c2ab817a77b00906e0fe075bd50acdc2c01d211c30a5e41d610a9948a4292f16a06fc41f61060941ec2d01e428eb06407db44c82a690a9b42cf00a58c29a10aacd7f04d91003f42c35501d3e0a980806d075b82b360af0748060829782280a4b85a41bf007bb0186222b075802a6407d80182407a0aab02cc1e028ea0630a9f85b81d340aca02ce406ed428a40f75fe066060bc3e82c310b0b42a720a9e9fec1b7f17c001ef707bf41bef00b7514041af50073102045986914edc4281008a036a1ce011777f5002c26341d250ac842cbd06606eb828a10f60759c307bc41be90eb7518049b0182f0a3d97dc8801aac06bbc1ef6003d01d650a9f5fcdfdc2b2d0a9bc1b7807194b074d42a370b0901d230b3c02aff0b2ec1901bac079cc28a50a1fc1d370ee0a9c42ae10abac29770a5c4296d5e50b6 0x10ac9c2b310a6d43d01f350096203054b8025080c1070ac1ba374a831a041be1062cc1be30a3b81e3c0a2a89b558c4bc292807643180400b1941d641350b1b42942ab27fa061bc1841f3007c9029b2079d000acfc2cfb0a406fb028bd0abb41cad4c28bf1340b1b01d6b0aacce062c01e31184073bc20aabd8d8aa5fe5abcb6ae0a3ec3ac4901e210028cd062bc1e30482b3e0a6b83b41f2e164631920b041b490679028f9003ae9d601070c18c81f2b0a6ac00ace82cf607f06f9c28ba0aba01cac2418ab0a3f01d44802ae4060b5fa04bc2c67061942a7e0adc8e0759828b6075c84a42a76630078061841eae06ad418361bd6a60a8421804297b16277b0c2aef062918d828eb0a2841de1068f9df4499ee06adfc82990c6010a3f80075bc2a730758c2b370b3cc1f01be40a2cc4998b41d4183e0ab944e818610f9c83d92b041eaa06ac46e41e3e0aab02c82b6406ebc1ac4ac2c630ab8018290618428b6072a02a760a9e84b1dc84a02c3f0b0ec2aa0075902af8073998c429d8c6011f10a3c42cc2d42a5506010a85418044c42c740707ba0060abf8292806dc99a02962073882b720050acc42ced07606ef828b1126075dc1d3d0abf42c7f0b1f402a1cd0106af0e0628402a14c01072f41b6f6670ad9c293f07ecd8982b6f0be072fe9d764ac1664002b2d0b3a41c81bba07a8428b3))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x1da863290432e25ac748631a0419e006fec00ab981d680a7981baf07da800add42d310ba07088306fdc1bf816a0abcc2b370ae8c1868061a43f0490186b481bf60029360b3902b360b90a2f01bf70f4169076e86074881be3341e680add02d300708401d5098106fd42af10ae841bec10186b061a44841bf7062b829b3066f03b615201066e819ad85da63a042c400adf81be9081cfe06f9c1d6207eb01ba9002d02b6f0b4ac1bfc0a3ac1da713e0aaad9942b5eac1d7b061d828ef164076d42c7c0adf42ba70abf42af90738418620aca42ab3061e91419983d81d67064e818f42c186b1c18e00a4c48f440a2dc0150c8c10075431041bf006fbdfd029a50628019b606fc400600abd8183f382b7a0adb02d280b106fe428ec0abe8d6630f30759019371670b2941d780a3a01da413b0aaa19882a8187307b803d87bc4062f5d6a10e817ea2390a6b4767f174160076c418f07bc1bb13814292f070cc192375a431a047ddef000abcc183c2c2b770ada42d250ae06fd828e90abdca6600f0075841934076842aa5074dc28e7072dc4fdd0a6b418b80818e126326f002b42b2a0a2c01fb006fa81920004d01bb19843209049c419ed0a4b0292218cdc2bc00abbc18381c2b730ad942d210aa06fc828e50abcc663c0ec074f41930075c428e1075f44d02aa163b0a3061b03c0186f542caf641eb9 (cond (Nat.blt j 45) 0x106d1b000da960058136a190a4106eb0192a07aacc8c6981eb3d943209041abd0acb81c3732c120068fcea4297401c1a40fc062d01e61095b829690ab0aedc2d73071901f6b07aed584192806a8c00fb6c18b3079806ac1dfc068075901c251a30a5e82a82bb60b5c81c6307ca81dee0abc82b261602aa1b652c100da863041da606fe01c7d0a7e0192507ae169643209052065ac3d43f86071ec2d02839518320a06dfb61281160a83d92b04182653c008431204007f981f7e062a829fe002b230618d217a1a2077cdf074ec1bfc0a1077942ae90acac2cb20abdc3c82bad06295a803b04cc4ec2af138296f07a9c5cc3a002d50d011b6068b5fb9f9c0361d0412403729841c8da64a048e81a3e631a90b041eac06ba9bc81aad6f40f006cc0de440ef0ee0ace1db690e81431a90b041a2c07ef01a2d071b80285c81e43a82ba57fef943209041fba068ac1c6c004178077a4187b0e82018a0078b45c150e3125f9643290402a190c107a9401750abf81de6061e04b82fc3945061f41e2a0a4c81d02b6c063c5dd81b7327a069b2590c4241069b3e59082410da6438042f4017107788e074a81beb070076d02ab80e10ada15079c029601641018ed00653130429bf2e506efc1d69075b6d3214e810b90acd000acec2f828e106ff03e45b81dbf2c1d2706fa12079b41bfb06d0a4ec6141871 0x42a5082010a0d82c3807ac07fc1d34009742304025508c108742080402a5510107ab81e224ad076a01da00e87108046f9c65082810020b6f40061102de70964208041d9082010a3d0293e0a3f82bea1e80acb81bef37663907bb81c2b071a01bfa01e681f6d1ff07bd47881f710b6c418e6201b20382c2d0aff42be9079842a590a0196c642a042db50729c2a1d0a01302aa607cd994f10ac107ccc1e390aca41c7f1a80a9fc1e61074a1c982c7b00ec986041d226b23655a61cf070e9dc2a1710ac1074cc1c2b57c5a60165571f807bb86ec1f6a07d982c2e0b0c82c340b4cc7c428f600a76430428ef079845dc28eb0ac942b210b0942bf5078e41c7b0a3c42daf1a4c86ed4b0729bb52c13606ad00ca8570420a9f82a786ff24d001bba07ffc1e3746b46d0028a677001034032590c100cb64705bf80372514100dcb450449402c6fc1cf907cf001d484810a2c41c750b1f41c731eb07b846b81f3d07c941f23a53c42b041e2607891bd81ce56f3b85c42b05d9800adc9cfaa1b10ac1074842bf956a4a200506dddbd42a7833606b9c2af40a3900106c400c6cc0082cb1006cc2bbe0aea848c2d7a071ac1f320b20700631ab062ec1e68245070f1c0a9c88181bb1064bc1eb85641002a19141072976a10ca4107fc80182bc4802ba70aeec2d77071a01f2f060062e01e65070e42a6f)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x43b69c6014eb075b01d2613b077941dbd0a39c28770a1c47d81e31078dc1a3b7640edb418047d29f654e81a7d954a06d3654e81068f42e9d0e01068f428ae068ec00697c293f07bc41d750a5cc1f3922e0a8cc9b02dff0a3fc2c210a6e41faf0a1949a02a610a2f5f893c81a6007d8c1ef32829310a874380402a1d1010a87108041cf20a87318044d028a90a843180401d4400107f84286907cfc860e1ea1fa068d81db9076ece981a342b7a4b973a04283a3a1b4c983a05f9028fd00180293607ba01d6c593a41eea4ea0b0c02ca20a5a81f302257b907ce81a370a3d82b6c0a6c02d2428286007cf81fe00a79821d042017ff0a78542879801504041431520b041db3dc651090421cc4201060b9fd0286183a651a0418270b8310805ef01827dc974290400a5841f271fc35ec01f311f90a69c1f7d2361f00a1ec1bfe0c1d7f20182a0b5b01f331fe281fbb33f7194a41068a5ee47cd3a029ea007b8293f07c947e8b7ae07cbc7dc1a2c0a7fc8e02deb1f40a3ac2bed101dab1bc1760b1d41fed07edc2ab51fbc97d52b06d325ce810029a22311eb0a1d8293c07c887dc87ab07cb07d028e80acf81f7800eba84043aea12010b594282e07cb03ae106011f60843108051b01fb2dc9732907719482411e9067fc00a3842c750a5ec28270b3f41db1076ad2c12c428e500b296c0025908c1 0x1073fc1eba6380a2b81a751c40b6e5efbf6550a4126c077bdef98f02d397e5636771073e41ceda85c64b0400a2ac1e7dbaed65a05ea41c7e073d81c3e66e0a2a01cea07286e3b596816380a7ecc07284d225002c82cc3cc1ef607ae82be263907ce82c740a3e0fd81eb4069bc2ce2068982b24075841ce4073e428a8076f82dbb6a3632073f42c2e0afe81a732370669019a83e400c962304037188c10b2888dc03b58941079dc991e9325b486c1073c01c380a96108054ea586816660a1d08fc1ce2071e47f888254f586c1b8ed95a06ebb6568162e071cfaff72a81dca54290400a607d0a8a82a7e0a9c029f60a6c0297c0a4f0aa428a207fb01f2e0b3c02c3e0aec82e3c076c88f01ff00b4b8895e07a901eaa060e03ae1c6010a08c2e3d074bd60a5b41eab0750aecc1dfb22c079ac1d7b060fd2b42dea0a2a48437521a0428ae0b87438061ea50e8107fa82e1cc60100b873404c5d08281067001f6e263537101f7087a954a0499950e58ac1002db00a1e49e82e1d060100b87440428790b84108042e10c601270069c610e58ac184a953a041a3e22323b532960b06d329ce81417320a069cf58ac1001c029e007ed82a3a2730b89829260adf01e74060881fee0b8a01cfa079c81e6e068d42cba2260b3e07bc296607be01d7c07ee8297a07d808d41fbe0b0a0286c26f0a9a13893a81e70) (cond (Nat.blt j 49) 0x428e03e6072e4988012c0ec07cbc80618c2d3b0b2b41ef30afed9c81cfc441fbb2e80b3ec2c3306ab09c01e2f068fc2b3d0a4c522c2074d460b28c7b829a33f8004ac3ac1f2e1c186207ba82d7e0b2b01ef20afe99c41cfb401fba2af073dc2cfa075e4ff02c320b2d81d28dc6310904ec01da0b85c63b041eea5b4421067d418640748c3add0e013fc2343b10049c39c1f2a0c183e0b5e81eea0b2a01eee0afd99b41cf7301fb60b3d81a3a0ace0fe02ce60ba801d7b42906adc1fb807484fe8ffc1ee8075c109909c28bab4c873a0509c2a3d4243fa004943942ca607bb02bf466b073d4a07ed0aa41f280b1802cf40b0b01aa5269066d819ba07db02d6406fec1a380acd81d733f60b2c02ded00edba204036ea1c1281d2b2552a58e81181ea907a95ed81cf8074b81cfd07eccaa81d76073fc2a54c601073f77254ca41069d48ac8a76550ca41556663071e17dca53290400bd0fd07b902bec66307d904074942c7e073b4207eb0a842cec0b0901a7d26107c802ca8076fca941fae074a41ebc7b17ea0a9e1f8c9c41d737e2002f03f19881f636f64b523926c073c01d20002ec3ed9841f6207eb828ac6f54b4073bc9ac1cff002e82e43e81ee10afa59801f61077941efd0b0d42ce90b0841a7a23e066ac19af073ac1a2d0acac1d683eb0b1ec2ca50b78828ff074937190c6413fc6a9 0x400c45401d080c10036029a600312f5b90032c18e00031060b1004301f30003502f00081f2800448384010b4150a582c100407e900184941e310060bae80184907dc64209040182c2d00607ea0018c8801c1e40183cc01429b20040a7c400c2ae40020abc401360b2e81f3c344062df1950ca41061b0a2e00b09c2d610a8ccab43aa1d20142c079d800f61360b2dca10b803061a99f37190ca410749800f4142cb5200319514107cd82c22078e82abe0a8a829f6061a801d4c4012b6074ec1d3a0ad0aabf190c42410769c1ff007cb02a78004b43bc407ccc2c690b2ec2cff667426061900372d9410aff81e360b4e029f206198a901dfa4240a9f01e6e077c03faa1e0107ca509d0a02b33003b44b43b02cfc069801f3007bd02bfc3fe075ec2b3e67307dd01cfe077e09061902da007bb02430074d41d33077b81eee074dc28e24603e5061a0186b3ef421))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
