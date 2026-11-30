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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,false),(837,false)],[(1400,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100ecba104013c00dcba504013a00dcba304013800dcba104013700edc9604013500edc940404403b2e44100f00dcb95040340372e44100d00eca950402c0372a54100900dca910406003aea54101600dba9104050488032ea54101212000cba930400fe00cba870400fc00cba850400fa00cba830400b500ca9800400f600cba770400f400cba750400f200cba73040000008f0402ea59410029002e1d8c10028802a1d8c10028002a1d841001f81ec0261d941001f01e40261d8c1003840321d481002fc02e1d501002f402e1d481002ec02e1d401002e402a1d501002dc02a1d481001c403259401001bc02a59481001b402a5940100e00c7650040302b4021d9401002ac021d5181002a4021d51010029c021d50810040076546040000002f0401d9508101f00a98320405c021d8d41001f0021d4d81001e8021d4d01001dc02150cc1001d401d50d41001cc01d50cc1001c401d50c41001bc01950cc1001b401950c4100000007c10098727040000000f04021d88c100000027c10096524040000003f0402a6048101800a621204058025884810140086212040480218840101000762120403801d8840100c0065213040280194844100800642130401801908441004006321304000000af04018c84410040092105040000007f0400c8414100000033c100000bf040000005f04000013c1 (cond (Nat.blt j 2) 0x40271983210904026ff53210904026dd53210904026b26d543210904026f0fedcb804026d0fedca804026b0fedc980402690fedc880402670edcb880402650edca880402630edc9880402610edcb7804023f0edca7804023d0edc97804023b0fedc580402390edcb580402370edca580402350edc9580402330edc8580402310edc75804022c0ed875804022a0ec87580402280fb87580402260eb87580402240db87580402220cb87580402200da87580401fe0ba87580401ff0edc6580401b60ed96580401b40ec96580401b20eb96580401b00da96580401660ba86580401f30fedc480401f10edcb480401ef0edc9480401ed0edc8480401eb0edc5480401a50a985480401e40e875480401e20d875480401e00c875480401be0b875480401bc0a875480401760d965480401740a965480401b60c875380401700a965380401b20b875280401b008754280401ae0875328040168096532804012907653280401a80b875180401620a965180401a408754180401a2087531804013f0a982180401760c962180401740b962180401720a962180401700a8621804016e0d7621804016c0b7621804016a0a76218040170087521804016e087520804016c087510804016d00fedc404016b00edcb604016900edcb404016700edcb204016500edca604016300edca404016000ecba304013e 0x772550e4100e8ca972e550e4100e876e150e4100dff2e150e4100df72a150e4100def26150e4100de72dd50e4100ddf29d50e4100dd725d50e4100aa3faea4a4100a98dd372ea4a4100c9b7261ca4100a88dc32ea58a4100dbb2ea18a4100db32e9d8a4100a9b725d8a4100bff721d8a4100bf72e1d8a4100bef6a1d8a4100be72a1d8a4100bdcbd3e61d8a4100bd4bcba61d8a4100bccbc3661d8a4100bc4bbb261d8a4100ce372e94a41009a0cdb2ea54a4100cd32e9d4a41008c72e5d4a4100988cc32ea50a41008b72e5d0a41008af72e4ca41008f0cab2ea4ca4100ca32e9cca41008972e5cca4100ae3261cca4100c8b2e98ca41007ff2e58ca41008e3e618ca41008db6618ca4100ac4aba61d8ca41008a8be372ea4641008a0bdb72ea424100898bd32ea5824100aa76a1d824100bc32e9d424100880bbb2ea4c2410089b6618c241007f0bab2ea482410088b66188241009f49ea61d88241009e261cc8241007f2618c824100af5950c424100ae7fb48424100adff648424100ad7b648424100acf7248424100ac47a2ea48424100abff548424100ab7b548424100aaf7148424100aa7d508424100a9f5508424100a971508424100a8d9508424100a87f8c84241009fff4c84241009f7b4c84241009ef70c84241009e768c84241009dfe4c84241009d764c84241009cf24c84241)) (cond (Nat.blt j 4) 0x403f0863921b04046e429651a0404a8759621a0404a6849621a0404a4749621a0404a2549621a0404a0839621a04047e739621a04047c539621a04047a439621a040478829621a040476547621a040474537621a040472437621a040470477543621b040473321a90b0403b0862930b04046f421930b0403ac863920b04046b321920b04046c469218750a040469543760b0403e7317650a040465543620b040461421530b040461431520b040374fedba99040372460fecba99040370feba96904036e43cdcba96904043adcba869040438dcba769040372fed9769040370366434cba97690403e9fed87690403e7feb87690403e5edb87690403e3dcb87690403e1eda87690403bfdca87690403bd426cba87690403bb3b8fd987690403b93b6ed987690403b73b4dc987690403b53b22fdcb9876904032e3fccba964904032cfeba93904032a3f8ecba9390403283f6dcba9390403f4dcba6390403243f2cba96390403f0cba763904032adc976390403a3eb876390403a1cb8763904037fda8763904037d37af98763904037b378d987639040379376c9876390402f23e0cba95390403becba75390402ee3bccba94390402b9cb9743904036cd98743904036ac9874390403b4cba64390402ecf9864390402ead98643904036536298764390403a9dcb54390403a73aacba54390403a5 (cond (Nat.blt j 5) 0x10179f15364ec1015f261f58ec10178e55358ec101792ea324ec10178ae9b24ec1015de1db24ec1016fae9324ec1016e6d5324ec1016de95324ec1016d615324ec1013a16daea718ec1016d2e9718ec1016bed5318ec1016b695318ec1016ae55318ec1016a6152e4ec10169dd52e4ec1006ad69552e60e810168d52e9ce810168552e98e81015fd52e18e81014de1daa4ec1015ee152a4ec1015e5d52a4ec1015de15298ec1014d55d552a60e810058e12a5ce8100585d2a5ce81004fd5bd52a5ce81015b552a1ce81015ad52a58e81015a552a18e810159d529d8e81013fd3f21da60ec1013ea1d258ec10158615258ec1014fdd5258ec1013ea12594e81013e1d2594e81012e54e551d94e81010ef2a7b4ac1011aaea7b4ac1011a2ea758ac1013a261f4cac1014cae9b24ac10139e1db24ac1011814baea718ac1010f94b2ea714ac1010a6e5f14ac1010e94a2ea70cac101096e5f0cac1012e261f0cac10148ae9b0cac101482eb194a81013faeb190a81012ce1daa4ac1012ba1ce58ac1012bd2b21da54ac1012b52aa1da4cac1012a21d24cac1010b21924cac1012aa12594a81012a1d2594a8101299ce594a81011fa1e58ca810139550dd8ac10118d0dd94a81012eaa3188681012e1d2d88681011de1daa46c1012d216988681012c9d6988681012c1d2988681011b21ce486c1 0x58b94b42e1c86010fcb758049ae1ea4ca81cb7d96b042e95060100d9625045e50b7b658ca410093213041d8c8601011d4a9d4edabd5c54a49a559cbb4dbd5dc3fb2d6010fecb78043fb2e2013340aadcb752904acc02dd51814fe4b40b743180454bd00fba84047821d2a4ec14c8efb65882411431004f927f6d4fcdf4c84fc48e42e1d0601417620a042d50420101ad32ffb6a81017936ebfa6c101789ac32ebfa6c1016bfb2bf66c1016fbaebf66c1016f1aab2ebf66c1016eaebfb6681016e1a9b2ebb66c101a956daebb7268101a8b2eba62c101a86ebb72281019fb2eb662c1019f6e3b71e81015ef2a7b5ac1016aaea7b5ac1018b721fb5ac1018aee1fb5ac1018a761fa5ac1019c6a7b71a81019bedfb71a81019b588e1fb71a81018861fb6da81017fd7f261f71ac10199b2eb65ac1017ef21f65ac1017e6e1f65ac1017dea1f65ac1018faea325ac1018f2e9f25ac1017c6e1f25ac1017bea1f25ac1017c32f659681017bb23659681017b2df659681017aa9f659681018baea3196c1018b2e9f196c1018aaeb261681018a2eb29d6810189aeb25d68101889892eb21d681016f188aeb259681016eae3259681016e29f259681017f32eb652c1014b17eaea7152c1013dee5f152c1017daeb25d2810149aea7b4ec1017cea7b70e810169261f70ec1017bb2eb64ec10168e1db64ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4c956e5cb57bc1fc2eccfc38d5b59e0ca51a5584a85ca41d01d50a4fb49957acdac785a896841d81cc3f6dd6012e00770b0db7e96b041e07c403a58d41fe9632907fa4c824107632080404ec3e60780b43380bc53a23e2fe5a46ea364566864a93b053c43fb6d60139a0a8243d04883d96815d94d1b90ae32ffb6281cb8d96b041f032d506010b8640806d761d281b5d964a04383fa59024100648299388bd16a1bf16f81b82a8cb82c94f199cbe10e14c09c1be018c190fe0ce86c0ef08d16d365b8cac10cabc1a07841ab65bf8ec106b4a8012fcbc55cd6c41ac29c1d0b94cac2bd4b55ddaf5287a964a041991c83fb6e201341dc3fb6d2015366612f23341aa5a26f65b83b65a451505882c153b69d4a4108741080418dd2a48681063cbda74a0418032d0c201461ea58e81b4da73a055f9cea486814021cc4201012c5d0792fd0a152b6362e73294ff17f2e35776eb5ad5652a55696af5a344bcc2f43f2e12010fcb858057ed964390418c02ea10813774610a9642804019080c108542080480ba754805d6a4ca814934612a58e8175a963a04210c420156f531620b0404a32b55696bd57f3c1acbbc1cd3f58a0ae4fe53c48c5ae4414ee4bec5c4df47d49c551d8ca8124b1a201284acd59daed5f4d0692ed0714fb6262b73f74ef22f6b70ba721804029d48413b53791f15772f716d571 (cond (Nat.blt j 8) 0x10ba531804047456c4640eba7380518498c29d8c2010eba548046a46977258c2412680074a1a73d92b043ae9d601fed920906ebb66281003a8c18d016c55a54ed4dd4d59ad2b52ad0bceb4d9d7eddbd8c438598c3f4e844956bd68dae8b8ca9cdaddac2d82dd1ac1a9a379643c5672d3232bb0610e90bc225235cbda85a04036a148106d0fed85805113c13a0c87418047ec9771063632a90b04310c860112bc5d874a071361ce810c54108061cea4ac1417320a0405290b50f13750f95774a147f2b773f52f204cc321c8601872a90b04dfc86ff0bb0c874080401d080410aa1f353964293b64c82410c542080469c05223345e873c5fe0ae0ea36e0f257c6a73384785702b07380a30a44383fc2740cbc02a4889499988600fdb9504de47bd7cc1842a81882b13a40542b18b855200e836c0f057a6a533637856e1ee3325e673a5fc5b42f45b85f23fa52657c5ac07812a0790670a80b54b40aa0ab0a907b06c5ea07d0c43108041bb1369ce8106c0120a962b00edba7053f0cb9789cd97e0390da03b15d9a84cc91c95a8aa9cc81f41f90c96c17b8dd0fd9488a33c0fdb848043f6e160106e00ba850047a5ae855e15a50711230600a10ae4ad7e12a486810600c84108041832369d281013d4fbc2842f4d8439558c99cc9d6b5bcd79d3ecb8c3215060112e0670a907206906a06b0084f3 0x133f52b2b907e7b000654130418240054214053dd5b459001d8c9810063203042a41e42918846c5db803721d4101da82b419d2fd8e53bffb6a4a4107033262c01da02ac18247a83ad3373bd546321a054c951d8c6813754f15e94e1754921b0489151cc86814ff2ad0610725c029d8d01520a73dc2b069cf68ac107f0a00dba75804f5403b64941a7d963a055941a4036884c100dc21304c547310a042e950201a54c21b0552a486812b15e74a9ba8d96b0585b65fcb8ca75a052dc2e1502010eda85806152886c101cc81d4f4a74bb5fb0735f72fb4a32bf5b15394b1a73d21b0658f486c10b87318043c8072e0714b95b14a900c975205d857d07b0a4a25fc4b676d37877c241948fed96290403b6a54106c0ed9758057ed7bdc98bcd2ad2b528d1ecadca5ab0ba7318056a14c3729d8a41973d21b04a2762c072606977500a743504025d88c147976436f00dc9610485f45e86ff2ec4a41b0feda769051cc3b6a12015a25f65a0ca7d96b06d329ce81b8ca74a0520b843180480ee01f7b832b4a14a54fb77673c3672a56e747316316100dca81049d17c11e3b6be62c13443829cc4201b4c873a04c9400eb631920b04da5d963a0405c3b69d60147c13a5a05e84f273333e27c40b138511c131b4a76d92b071db64ac126cb4c763a06d71d8e810eda548042d0c42010b532080438294f64ac1)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x107b57f32d0f256f66756b56d0e1060f81bc1824060dd3ec183353b22b2277616712d5859f4a95f78788cf50dc71250620b9063a74d93b04bb07cc5ba7d96b041882e9d0601417630a04006133a0635aa0019803ae95010660eb541807fb24ca412e401e8d4e59dc1955958f4e9d5a42a5506014f67e72700a8541804e9c60093203055c8c81fdc182a4ee66a1fc00c985004b8c3d4cdff724ca4152e217753c09e09dc96329058001a8e895b8bf03854f16c96b8df19e0300763240419819c3bc2fc3a999c7dded01a005ac37a67677a53066e3a056c2fa53c63471fc418244e857c194b8d98ad87dbf7248241dc93209043bbaff722815275904e94829504201003bd4d569cdd59c47cd8e54cc7bcdec87ec7ff4e30076424056a85e14d9eb59909b19806102d508201b5c764a04ac82e530e9483a9101ea03ad32691a65315a337166d1ef7250edba58054c998003b261015717eb63352d1e9375009320705c5602ee0b30a24fa7b56287e57f84bc54a632a04a0e5fed93290403724cc1a76d93b04aa82e9d92010a76418046bee9f64ec1416320a05529cca8157d003ae996010feba58049f003fb2d01fec93090400b97b620019505413ba060a8182636420c395c0cf98e865602f23d7917897816f89e89d89b88d952a0ca8162b0ba52180429bb63e4ec1a5d832a0403b51c956b339635 0x17ff6bd6eb733062b57e5c8c9a4e8ce9c1e50ec18e90e90682fb12931b9c8f01e8e94d6f12c4d03dbfb6a5a41feda909042e9e94ecc2ef25b64ec11303642e62bc26b0b874280401d084c1448bc18f0405886985ec2dcc86011a0f96320906df698e81edaf96b0407f96f900ca875057b82f9ac8df03f81bcde8032a1481061f4bbc8c1e7eb6b700cba71045c1b6ba6be726062808f0dd84fc3f8ad96441d803ae1501100258c88123100d9635059e401706204a60b823d004310004ac419d0a4186c477061ec18e30043210042d0c86010b54218044af69cc4241199a74d63b06a1f58ec1066548732a048d29cf58ac17002742702310f537a170d963209045c00164b5ca84a06d721d281328a84d63b041c01906a43fb21601389b0013f5b70a767b3650e760d8c3a44a887790edba8805aa0186a6e02263aa3a6622108ac6ead729d281a74d21b0404a97bd5b36bd33d6271f91fa5f30a33610e35018632b51f600ca97705a80329d46010eca7580418642204018a00a9721804186b203569009620304da88881808849f801354a334186100a9624050908f03a3fb58ca41225d358ec11fe0a974180401306b227206b0e200ed96506a1364ec1009862107fb5882410ba84180506188281001c4ed41f5684cbc36b76ab7e23af5675695370b366766532d0bf0b85418042c007e41273b348e) (cond (Nat.blt j 12) 0x15ea67e0f222d008855bde8cdad0c59e508ddac53e772b2e03f1169064b44ac03724d4112f46043400dc631043b4ca5362158215042010670690ee229015ac7f5cfd88d9d5dfcffc59508c02a5d5811215f80f44b6060a0182a064a0ba43f803ae550100eb75404cb9b76673836464196e0670a43218053439497ccb1c4d44d032b43eb42d00dc63304c8839801f700ba75406ebb65681ba7ed6b04ec038803bb3b724ab8029504810e800ba8560616e9068160053d303aea12010eba85807aff25681a84c93b04fdea325d681fc93209052502e47d007362e63bc1441800f100c963304b93f718ca410feba8807aff72681001c4a8403258d416eb01e6387623e20b87ee17e081bc9fc1c1ba0052d761539060dc49cab1d6fb7716370b7479063ac1933301ced32a0e81283295060127800a541404032a150133b00a851304390021504013f90af3353e5dc97439040325cd41dc973290429839478401b5062c92f4192906806a0ad46f084321804182c0fc2a10043102042d402e950c13e20b3102accd02f0fc8f9ae325d6812bbc97d63b041f801af3bf7315297bd16d2cecc3b2a1601138ca7ed6b076a0c424107a00d9633041ac18cefc284190021cc581638008741005cca582c1274418320a041f2a0f58ac100695f9458403729cc10149c18251a37bd6e55a90edb758043b6e6201 0x46b9af91b01874616c01c4c8418ae5a66bc43e0e52625ac061b1bc819727e832e061c8196356e0b42853625b21a11f82173203a22b459189190cc9cc6a42c126a1300cb7318049bc986dcf64ac1009891c99c0e3250fecb4804c88bed6df2d358ec1cbd975a05ee44b765cc42410f9016ac193a5650ab1a56b54630621623c18af637064a1f8568c4d4186b5a70682f8471239062e41ddf95acd0d418a37bf43f061a55fc03fb254120a88bd803b65841d9631090470f61001d8c48132d2641ee122dca7329040237255f45fdabd0f44bc18655a10622f246b061fd5ddab50bc2d8187d0658dee4bfc18633221345addca7439043fc40ecb75804be0bbcca7f658ca41008cc4ac183f064fccbf2dfb5ac116d0cb741806dd364ec1008bd5f5a9dec50c45dd0d541341274e9060f4193b061ac18697790f24cfd4ffdce41f172ee1c02e9508113f00ba5400583ad00ba84406e9358ec1210dc3e49601a05c44b82771064635297cda9c3ec8d80578064d84d11a850730750fa235008a55dda85ead0addccd3ef7332e83f90a7121060dc5c419354391418b3767769ca7dc6b044dd10f607c0feca88041e84a90adebca1314670ec9758041bc1c43d88c4057343567d7a742776f24fadcbcb90fd4183f0e816d42b284a83f41833064c4576b32362f22166e9f71ac162677718c8241183ae5d601)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10eb985804f3e80b70ac0ea17c0ec1f30feba48043fae16016a43ba1bda4b873a04ad9ca40065c46c061018f87f87ea00dc936051f5ab403718d4124f8806291b14e50ec985804ff869802a5067e4196c1ab3a300edba005898037258c11ad1e3b4c983a0538029cc86012cfe43b66160133b2324b2528005dc18ad098c4f942f80064e49f84b402618dc12019231e55f90659068d9f419621818b70fc7e77fd6f54a3175062a419e5066a49e4dec42e533c3301ac7a57a346300f9835044c498001d08441266178176009e98e2ddb64ec12771b4003063f9bc11f85c018a61e006690df17897817b98d828cd88ccd1c92b803660d416fd77f336009d9bb91f05b818a20629019be1be06689fe11e01a018be7225bc6ec5e05b646e0a10f53314aa1ccd4ca5df9df168019c498ee0cc032dc86010cb742806df68ca810f8edaf93b04215086011fb475009c01896d86e1ba11d85a0187e5ba07b32b4a4062e16c1b991a03bc9b1fc818b65ea67e6fc065f0ce11c9ff94a8187c065b55e019e4863a92b042f070bd4ca00975450437f43ba3283aa1a92bc46c7d1a89cde29d06482c1278289a8b009b16c9280187267a1fe0e265336813a36250cbc49f72e10e410feb8480402695af061bc18b15a933606c63f46946d43f0bc0edb8580421fa54d90cf0ca402b43a77e5009984f948019ba0fa (cond (Nat.blt j 15) 0x106594193b060cc182d060c5bddab5bc5bd4a84eb0e80ba65f58ca8107c0e900dc637041a3d7ed98c641a0559bf7190e410e812700ba18d87801a301b244025cc981288bc19e45ef067cc1a3b18817a1c18ed063a549d48d9c52cc19792421d086017664763f80e80e41221b43f01198848c3e88b13bbfb18ca410e800ec96504bbc2ec6d0489ce038c06312e3667300258c841063a01a360a93218052b40258c8c15200ea9758051bc3846b4fa4fc43ec2f59ac1829067ad3ec6dc1a271a900973210489819a50a8721804f00a874404788b9d3e8ea47b42a10420139ace124c86811ffb5c984a043ddba402b81b05720639888019e47304be063634060e0184186a06089a068b001d8c94116b1cacc388ed4dc83009632504780fe93b1cf1dd9ce8ad09e87c49a0a847c86c51f11f86cce8c18221b42e12745e62752b00188cad47f5cb52ec2e86e852b13b36af0668018390606310e03704e74bf2335c1a2979ffc19e14f14e91dd8db9cefd4f468c2faea358ec14a40a8321804e820ca582c12bd017fcac46a55ad306894595a7f37fb0618c18ed718b47e5ca52dc2d86d818bf13e3f712d207b020be2af0bb17f36c46b4e3017f98d0ac07e1ca12d82d46d5b62c6418ec06189fe921a856a0689059018be3f67f213d12c1c7ac2e01936065dc6d9ac019bc29ff9fc12919f1ad02a1d0601 0x519019600a8632805ca5c85fb4cef21bb4ac1b5c864a048cd088006d5ec6e4064e884326b607d301834c96ed3b05386ebb262813eb062d00150bc8a4193f47713e2403b58d41060c000d0b41e00324c881060c04bc067b066225069d47dc1d81c0193b275068a81a3d065bc19653019b36a9067d819f40710a8732804ca08c9791af91c9cb0facefc394806298273c7305aa065e82b4182e4be01aec1931061adadc962090725b4cac13b23b30609c29508201c96fd3b05bffaff2628126b02e1f0cac1b87dc3b041825019c01a2c1fa069a87b01adc51b9019f12666c4061f033e10a6321805ae5abc183d019b89a01a2a1f8069a07a81a5a49b8889516fa067ac18a46419ef06590193e201962064e078c4584d003aea10126318182152357f6ab5e3060ec3ae146016fe029b58ca81bad632a041a3b140668262068907c81a621e406350c6bc1ff2dbd019e5061f819e9064f819380eda658048f520649cf00da63705fe9ff15e01a380eba2180430a73aa754a32b05aa0bc8066323d067fc7b41a3d1bf78f1dadc7e866ef067815dc1a6106494193713223b067c81a25067908e5b8c1923068841a6507b75a642a055e0790bc3fb190e4113c4394372590e410ed759642a04063e067e87a01a381ba64a009753105ac448c02a614010eba818041a2a12a064bc19251b01818fb067a819fd)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x6d725d281974d32b0403a06f200fedb50403b6e0814be6e46f40669003b2e08132f47901ba819fe37c0b542f0e527406b909981ab0066a90cc1a474e200ca933050c16850d29f24ca81063f018fa2634be0668a1b24ca810cc0638d1f7fb660a416f647446c43901b94ddc9bc1abf42c06b06a8c9843802c4c069d01aa706ba43f4827476976737533b14d889c8919a9406e437626e06af90b418c2bd8b9c98197c4290682be06a809802fc2c02a1ce09ec1a91d1dc01a61063e81aa22c1a7306a9992b217f06642b61791700fed35041871241a3e063dc18f54773734b9479c87d32b07fb650e41fed930904197a062f018e8c86e32b04406b8d9fc2a190601a7d942a05cfcce8ccc00b7069ac1a7e7622888d7f9a01aecdb42989941ab5424625065941a2e42006146b0679c1a772370b60a707f72f068f01a79009743105cc81a69069f1d821ea50a81424a87d32b06a1f0cac17fd6f5feda93904bc818a60096303059d418b106f517630a041d9086011fa0b85108069934cac1627b5ca64a0729b4cac10140a94ee14fe4cf818e201ab4cfc1e17ddbbc19652a7069a48dc1aa72290a80790717212644d0f5ce41a2a0638c03258c41167389e8b063981a3b069b81a6a060f8183c00d321304e4eb00ed93507b27f4ec17ff5613f44373fc0fba7580418bcbafec8a06ea3b5ac1336 0x15317a1b8c652a05fa01983dd1ec1b34178238067e01b380f800391280192377300f982e01b612be067c81b2e59e91e89df01aa9065891f450b326516e0a70630819307724ea5e8065a0073332d06a98af8af41b2d47c066f5e8c2e41af12af12e0ff07a7ab0cf8c5981967854932b041e91f4187831bc8073106a80f8caec19ef06a99dfc193fedbf98b049845a8ca819f077400ba756051f01aa22ba009763305dc019e606ca11d51dc19ae066e18e82d12f81a3a06bb0aa84a43e81d5e981b8dc81bc66ee2001d508c1854a92b0552a4ca81b54c32b059a81d52a529cd992a13f9ba0193e0679148003bb75a942a041c01b0193a3a537e01c9cee42b52dc1a3306b8cac41b212a31220f30eb77b06aa019e706ad81ae97ad07526e06cb5c964a0590a4c2c114193947006e06f070361063d42ff729d8e4107427a07507667c67a3a1073a74d32b0545d08281012d53df21b4cac1066e806ff3b10a306cb02952bc1a2b0ea06aecaa41af927b0fa0eb0e37732f906ab81ae106af519164bfeb8743905c88b4934f04418fa063b02b43d0021c848172b0ba821804800dc97306e3b65e8133efed96390419b15eb22cb8d975a04a8d7a02f4cd2a3590a8106be48f83908749632a0406f53a706a901ab7fed6439041e92902fc9f81aee2700bb97d642a041d81af5fed3209048e42ff25f4cac1) (cond (Nat.blt j 19) 0x11693e11402dd50414f20b7421805ac93bd0bc2840370c8417c042277036a06cb0be81b6a2ec16b13c1347e43270f65207fc06bb419a63bd13b15384589eb8193e7ba067e81ae3069f02ec5fc196c06bfc1b327f672a2b50be6b2062d9ed81ac285924c868106b749321a042c53ace9dab819a206d7ba0bd3aa859321a044c803fe0f2137655065e019a0518812c4f064e81a6676473e0689021ae622346dcc53e4fa3b001dacff53623381aa1064ecbd41b65068ac19397674b22729f4cac12e506991cf002e9d48127a761068841b272e51641350b00689c1af806cac1b6d0a964180440a83ac4b41a6b7d932a06df650a810a772600197d4f3fd96439052e53a802ed0688c6064c5cfc1a79064cc4b83a503019772d7dd2a17ec4f81b3d06c840364c881063d018f20b9213c03b2e16014b600ba852053997d8aec6886f49dc2e9d0a0101cf84a4390b1c1972197c928cba01b381390e2065a8a06220ce01afa2ba12a1227b22f54ee7ea06aec197406bb41b20538b8c632a06e324ca810fd1f732a0c18ee063b02fc03f64d414f74e347616206cf5fb45f4073a065994d03813a8b901b342b606a0e4067c9df1cc18b05848f007393eb18b8c1b331340bd065942fc03aea141065b04703ae0860106d90cc41af32b31230fb7ab2ee4e77e306ad04881ae606be5dd5dc55dc192513e066 0x41a394cb981bfb062e41a6f7af069cc1a2d00d96230419ec3b017dfdc96290549616a58e81087321804214c8601063f062afbaed97a0403b58941d975329041963069f54c11c1192d325ce8143501d71906d0a9631805f9819b806ca81a647a4069a0ae4abd4a82e10c20152bb8c754a054af718c4241069dedd718ec1dc7532904debfdc7a040459061062065553501baf06f841aa50629c1a3d0ed9328046cc0258c98100d963104fa46a019746ec975c32b0419b72403258941167168064e93a81970065b93b05844f803f58d414ec06b943b29d20106bea9d70cac1b75c32b053e03add5201278eb7fd6b04a9c0252656bd6c53d419a54f67f5012459a818207f40669001950ba85480402d5ec02d191ed00301af800c7be00b06be003819fa00d06cc80219518100d7ab0a975480402c19f700a067e002419f9008067e801c19fb006068980141a3100406cac00c1b2c00206cb4077f43106cb81b6173906094de4ca41b792fb17a17416a12550b913c05c4258c86010ec7ee7bc5be7e0065b01a367e806bc41a2832918f890b86c520ba8518043b216a59281517320a065934cac10a901de50acc8c1b73068d4590e4eafed7639043b5c860137106cccbcc5c858c4edfaccb83f549c18231697b506595f841a21759321a040325d401065e40371c9c1065c16d01b2372e2b906bc419aa))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x419653f4001bb3061902e81afc060f01a32062992c01c3e071a8a16f2c933725d4e41068941ae7001bb1061e0186200b9842041af9060e41a2f4ad070ef729d4e41063ca7d65b041aef06b8c1b21d653109041c3c7327a40a9743806e325d2817aa33b00732110419fd0a973180725f54ec1002a82cc2d02e82d97981a70063f16981ab606ac81d9000dc962058bd8c58cd5d41a25556b01a2766d063dc90c1f16f7f6588241066b95e56981ae643f5772b5002cc2d01aaf7ef701ae106ed0f3772ae067bc0194c44143d06b90acce89d4ea4ac15b9415320a047560dca632905d298c681002801e82b95a41aa97e906eb95c4cbc1d8c420156e53cfd96319056cc3b299601071dca6319054e9e9612e98e8106699cb00060fc2a01d02941d42ac1e82912ec19c18ed06a8df8d006fd41c2706bac1aa75b706bcccec1b3946e2fa00c9623041ac1c2e314e97359068806c5606691fd1d2a58e814c3b69d2015640eba7480769d4ca4106ad159d59929d4e55914f83b2e1201060ac1a6760426cb8ec97a044a725bb4ac146a065dc0062fbaff72a81533dca7529051bc006e06b064c4ba41a39001ec1b41a01c81a81be806fe81abedc97529056acb80ba818bf069d5ed421d0c601063f01a78254e8b53c2f9c9753290725d0ca4106aa03ae5d20153a2e7fdc620904006007106106706b4a77f1 (cond (Nat.blt j 22) 0x1133123130521072bd0c49066e41b6d062b41aa3063dc19f500a974004183a7fa1bf5e2072c81cba06dd8025d4841752960b0419b0062882e5dc9d2a54e81060fc1b61753962b041fcd80eeee1f18ec10bf001bfb06ff418ae12d1240ff56027b0774fa072a10a8025d0841066c4f0728c1b3f06d9418ef642e108601241cb2759632a061258ca811b506db0a0ed984804c0729cdba6358ca8197d652a0598ffb594e41ed6f53b041b2d069940062e83bc3c818a40f50f653663206db8ed81bb44e907f06d06cf0fe57d4f070f01b340b41419a46acba7d65b041b67dc6520905f99fa802a61001068366061acd8050018b606fbc1bed0f1062814c83d81a4026188c1071d46901b374eb62d06da4ec41baf4e4690b81ec1837060958ed3c83b65d20114195cf01868493b7fb594241424a8d652a065d758ac1071e41b3d014b1f8a5cf58ac1fed652904ffe5f594e815ba014a03063b0fd81c98c80062ac38149d88c1b3f3a706e952e81c1e06cb525e60e9d758ec1063a8fd01c18c0006f883c43a4187371006cac186b0698539520698dfec3b65520100dc957052f41c2906c84287714c4241b84c53b04db8b583b65ce01317620a043073dc97429041b2e401c6a7ba002f13f42f50a8c973a04025d0d41974d62b043aea0e010ba743804fb4c94006bf4183d068cdeb4d881c63281b277eb 0x400718c18f417316a2e10bd06eb018ec06ce15801cee470061d81bba40c062a81cac6290628029c50dac02062b15dc4a43e8d381bb6069d8f005c818f35a50fa0b7062b41839181f00163160063c802a5cc813b65797af067c5be58cc1bb5062a41c02d41837005981c3f172063c16885854f0187206ed88062981ca8625061f01ba8063a01abe00a7544046062a418a70b30a4061d4183597d654a06e325ce810760b8310805aa20e9d06810a50018ea070e44ec5814d8186c06ec0014c4081061fc1ca15fe061d41ba1063841b2d0738d1958ad5b140fe6230efc97d52b0725f596c12c1ba9069a403b59541001c34063945904ed5dcac82b94c41cbf46106df41927458081ceb0a26c7c0906e9c1a01ce32ac7c1841801aa506dac0070cc58818e45760ad40186c073074530072f9180406e98014c8401073841a67061e418297ed071ec29c1983cc183174182b3e20aa84b973a0418ac181980070c04b05815cc4f04dc18e16320aa06de418b906abc1a2152d66f06ead00e7062c43a080640a60670edb848044460467b87d63b065d758ec10720ee06db8294194013313812e060fc1b7567967d3a20eb841806129d4681004944e44ac4c04e04a04d58ac1b72062c81aa8067e80261d001060fc1c5d0e58ac1060f029d042013b643f84a753a0470a53663e12039800709018b513412b)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x100db82205360183a16b5018f406ca2e3650e816401c926800610036e5cc1005071840141c64004071a40117b8193a003070e40081c3a001ca8064e46dc6d86bc6e17ac6a869c4881d2d5a506fc41bef074cc1a79064c52d41b2744025084c1065c001508441074e41ae106afc1abd06494025d0981074d9dc1d4e582c177100a9424041cec06f9002a4848100653150418280874328041af5161739642a0438c923eed6f54b05bacff83a4bafae7f5ac183a942a041863d6fd54a042e0c8601dc6f54b041aaa78fe818c0071e06a05e819291770f25750748d294bd81f41a2d581c336b906be4fe0fb862c3c1f9c4068bc18af061bc3ae5ce01007431004fdc18e1311001926074b10943a818be061d02a50c601667240071cc192417517a16f1726b42ea073ccfcc1af606da95c01cfe4a007806ef0196607a67522f94c632a041be532e0748c1ab798c651a04183012c3f2fdc65390771bd4ec106ea01ae0001c6e063fc5d45c01c2906bbdabcf9018a106f941af1062aca209981ac3ed5ac1cf947b0730688c1fc1d251c3006532704186c7f23fd005b85ac5cdab4b8c1c2706bb4186d3ec06bd41b63073ec1bbf067fc49cfb7f7194a413ea12794c653a065d718ec163d06ea80060fc1801cf7067e41bbb005dc18f81660ff0bc069b018e8060faa3195281076005a4e62bc985319041cab 0x42848bc4a97f5899ec5ecdbdc1ba71a7069e40081c2200f200325500100d2402a5500100d0727f100c07200b9742040281d41df2765d281008066b85c801c19ad00a97440401419ab00a97420400c7fc025d51c101a1f52212221f76392291ff1f222606f00974230418ecfed9429041da30719ce069a57a41bff5f2775064fddfc7bc1bed1ac06dcd5c81c7f06b8c1a657bd6f17eb065dc825dbde9c196129bd802e9d001743a92b0528856b16b2063d41afdcb6d92b06d8f64ac184cb63a0401f11fe487bc8847a98c419c7b47e87f485e35ec77906db41abd6eb0cb75480418e4075f01c601e856b7e475ba32a0419396ee76b069841bf7064dc6901c77065bddfc3b6dd20174ba63a058c9eb5d2e94e81068e9dc9ae11e85a54c6a42c1167070a400607c7d98a9c1e91ee1f32c7dc025d0941062f41d75070e4397fb654a4100dc953042f41c2d063f418fb063e41ab5066dc196d4a84fd0e42a006d8ea3655281075eae32552813c2e01d25b8eda7a05ca818fca7d954a071f6552814ff078177b8c743a04193f0a40021ed33b007ac7a87b87855065b57fd1506f86f078c7b17075c41d6f06be41af706bcc193b075b41d6b0076412040219050106f941be37a5ed9f54b0418ea074d93b01d6206aa8196247d00d964704037250c126d0ed821805306cd49c6e3250a8106fd83b6a0e01) (cond (Nat.blt j 26) 0x42803067d54c01beb1f816fa75d93b048b030099c38dab49b02f49a49ac9d81cb322a63f4e77677f506fa4027027c26c6ac0e20b9074278071f8025d4d417371c19f5ba7d63b056994981be663c1d99c6f419a452384a731a047982e1042010018c9dc99c2f02d01bc19f5075889ac2f4999a9c9842e90c601701dac07290c7320ca75480419ef06aedfad4841be1077b508c6e15bd8dffb658241576665076e05d019a4066804f4bdd98492221c5805841f6a3654e810ba831804c6188281318520a055d6a1758ac1009b88f82adca819e8070c01cae43a752a041de9531064cc880067c077c01baa10598023b0b0488dc2a018c2c48e81f419e9759ed1076844074ac19e57e106ba5fc41b2d4f706edcfe41cad00dc6510459c19ae1ad56c16c2ed13d066c8192c1af168064c18dc7e01dee06ea2a358ca8116301c678548d09848d8e0dba7480419b706a0d8c9f9defc32dd4e0106ec9cc0023f0ab0a76419e36752c1c731818fb076f5ca81d7b627567071ec19714f61be101ca5077869f594a81166066b06a4192a1f2077a01ba2a7d632a044f40067802a19c81dba53c12ea75d62b041a959861736260019be0a250722c2396700a600a9724041b27069f579018e50638d4c6482c106ea86dc1b6000dc623041aa97bf071f54fc4a41abb56206616fa7d953a05884023b23422b22766b 0x4008b0a9067b801023070f406176a6b8067849a80081dec00207b0082a831b903e81cb648025d4cc133fb654e41002071cc0081a260040739400c1d7b6780030f35af0026bc0f266e009dc227b2ab676060b4182176700207e223003ac3bdae41d89d4a88aa49dc1cf953a0748c1cbf067e59ac2b19d01829060842a81bf5773001f09e0aa03b9ae0884206fd019fe068881cbe76466a060a8027006894a803901fc3b02e5adc3b49ec1e49d81e2d0076314041e205a0077a81e2a7fe1e943417966832c17b077e019b617a1a4329073999cc025484c1a8d952a04026c26d26f06d0e90702a36b30e507727c07295dc88c8294c86015a0a85d63b052e8187d061fcfc436e952015eb067c028edd764ec1)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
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
