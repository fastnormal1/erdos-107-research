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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,true)],[(837,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40440365d94100f00c9765040340325d8410039c02e1d8410039402a1d9410038c02a1d8c10038402a1d841002fc2e80261d941002f42e00261d8c1004b4032e95410039002a61481002e803a1d501002e00321d481002d80321d401002d002e1d501002c802e1d481002c002e1d401002b802a1d501002b002a1d481002a802a1d401002a00261d401002a4036594810029c0325948100294032594010028c02e594810028402e59401001fc02a59481001f402a5940100900c86500401c02e1950100500b86500400c02a195010000000bc106f00876500400bc00cba430403802ea5141001840261d1c100190021d914100188021d90c10018c021d5181001900259518100000023c100ba93304006400a983204068021d4d81018008753404058021d4c8101700965360407403150d0101b00b54340406402950d010170085434040000001f040261c9c10040087627040000000f04021d88c10000002fc10087526040000009f04025949010070054322040000003f0402a6048100000033c10054312040600258848101600862120405001d8850101200762120404001d8840100e0065213040300194844100a006421604020019084c1006006421104010018c84c10000002bc10063211040200108414100600421030401000c840c10000001fc10032101040000005f04000013c1 0x49e83b724e01008a03a1d4e0100898321d4e01008902e1d4e01008882a1d4e010088c2a594e01009b83b710e01008902a610e01008943ad50e010088c32d50e01008842e950e01007fc2a550e01007f42e150e01007ec7c021d50e01007e46801d950e01008f03b724a01007b42a594a01008e03b710a010079821d4ca01007bc3150ca01007b42d50ca01007ac2150ca01006f8321d4601006f02e1d4601006e82a1d4601006ec32594601006e42a594601008903b710601006c821d4c601006ec3150c601006e42d50c601006dc2950c601006d42150c601007b02e988601007a832588601007a02e588601007982a5886010079036188601007882e188601007802a188601006f82dd88601006f029d88601005d821d48601005fc150c8601005f42d50c201005ec150c8201005b821d44201005dc150c4201006e803fb7101006e003fb7081006d803b72d01006d003b72c81006c403b2e8c1006bc03b2e841006b40372e941006ac0372e8c1006a40372e841006a003b7250100f00dcb95040340372e44100d00eca950402c0372a54100900dca910400ef00eba950400ed00dba910400eb17700cba950400e917500cba9304017400edc8404017100cba8704016f00cba8504016d00cba770400f400d98750400f200d98730400bb00ba9650405403e6194101300d98650404403261841) (cond (Nat.blt j 3) 0x403af325ba921090403adfc821090403abdc721090403a9c9721090403a733298721090403a5fe421090403a3fd421090403a1ed4210904037ffc4210904037dec4210904037bdc42109040379f942109040377e942109040375d942109040373c942109040371984210904036ffe3210904036dfd3210904036bdc32109040369f932109040367e932109040365d932109040363c932109040361983210904033f973210904033df43210904033be432109040339d432109040337943210904033564321090403360fedcb80403340fedca80403320fedc980403300fedc8804032e0edcb8804032c0edca8804032a0edc9880403280fedc780403260edcb780403240edca780403220edc9780403200fedc580402fe0edcb580402fc0edca580402fa0edc9580402f80edc8580402f60edc7580402a40fe87580402a20ed87580402a00fc875804027e0ec875804027c0dc875804027a0fb87580402780eb87580402760db87580402740cb87580402720ea87580402700da875804026e0ca875804026c0ba87580402ba0edc65804026b0fd96580402690ed96580402670ec96580402650dc96580402630eb96580402610db965804023f0ea965804023d0da96580401e90ed86580401e70ec86580401e50eb86580401e30ba86580401e20ec76580401e00ba765804027c0edc948040 (cond (Nat.blt j 4) 0x1010d53872ea58e41011b7721d8e41011af2e1d8e41011a76a1d8e41010b52e72ea50e41012df2e990e4100cff2e590e4100e8fe6190e4100e8766190e41010f50e261d90e4101087faea4a4100ffd2af72ea4a41010cb7261ca410129f72e98a4100cbf72e58a4100fdd28f2ea58a41012872ea18a4100dc7725d8a41010af721d8a41010a72e1d8a410109f6a1d8a4101095083e61d8a410108cffb661d8a4101084ff3261d8a41011c772e94a41011bf72e90a4100bdf72e50a4100efd1af2ea50a41011a72e9d0a4100bc72e5d0a4100fbbe61d0a4100fb3661d0a4100fab261d0a41010ff2e990a4100b9f2e590a4100cafe6190a4100ca766190a4100c9f26190a4100f8cefa61d90a41007d771d50a41007cf25d50a4100e8d0bf2ea4ca41010b72ea0ca4100ad72e5cca4100ecb661cca4100ec3261cca4100ecceba61d8ca4100eb261d0ca4100bc66190ca4100dccfff72ea464100eaf2e1d864100ea4e9261d8c64100ba66190c64100daffaea424100da4fd772ea424100d9cfcf2ea5824100fc772e9024100d8cfbf2ea5024100d84fb72ea4c24100cfcfaf2ea48241009cf2e58824100adf6618824100dccdba61d8824100f8f2e90824100daa61d0824100abe6190824100eeffb48424100ee7f708424100edffa48424100ed7f648424100ecfb648424100ec772484241 0x61658868101791d65886810178a0e58868101781ce588681016f94e588681016f10e588681016ea0a588681016e14e188681016d90e188681016d0e8551d88681016c94dd88681016c10dd88681016b8c9d88681016d5c86a42c1016cd086a42c1016c4c86a42c1014ea1d2582c100dc5d52582c1011f618a502c1016a4c86502c10169d0864c2c1011de192482c1011d6186482c101684c85d82c101390c5d94281015f485d08281015ed485882c1015e4c85502c1014d55dc8550c281015d4854c4281013a7fb6ea6410139ffaea5a41013955c7b2ea5a410138d5bf72ea5a41015b772ea1a41015af72e9da41010ed2f55a72ea5da41013d7fb61da41013cffae1da41013c7b6e1da41013bf72e1da41013b7b6a1da41013af72a1da41013a54ef2ea1da410139d38bf661da4101395383b661da410138d2fb7261da41013852f0ef72e61da41012954c772ea56410128ffaea5241012854b772ea5241014af72e99241011f54a72ea592410149f2ea19241014972e9d924100fd7725d9241012bf2e1d9241012b76a1d9241012af2a1d9241012a5293e61d92410129d28b661d924101295283261d924100dff72e552410119d3cf2ea5524100acf729d524100ac53bf2e9d524100abf725d524100ab4dd72e5d524100ab7fb59524100aaff7195241010e539772ea4e410138f72e98e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x404e775a964a0406b16ac876984b0406af6aa876954b0406a8987f43b0405ed986f43b04066fba9ed3b0406faa9edc3a0406f7cbad93b040669ba9d63b040667ba9d43b04067a987d43b04067d876c93b040676987c63b04063f6ebba9c43b040672987c43b0406e7ba6c43b0406e5ba5c43b0406e3bac643a04066f876a93b04066d668876943b040666879643a04062fba9ed2b040667876d92b04062bba9d42b04063e987d42b04063c987d32b0406b1ba8c92b0406afba7c92b0406adba6c92b040639876c92b0406a9ba7c82b040630987c62b0405f96a5ba9c42b0406a3ba7c42b04052bb97c42b040628987c42b04067dba6c42b040525b96c42b0405ed679ba9c32b040521b97c32b0405fe987c32b0404fdb96c32b0405ff876a92b040431754a92b0405f6874962b04042d754962b0405f2873962b0405f55f0876942b0405ee873942b040533863942b0405ef5ea876932b04052f864932b0405e6879642a0405e4879632a0405e2879432a040527869432a04062acbd621a040628b8c621a040626a8c621a04062493c621a04062275b621a04062073b621a0405b7876a91b0405fc85a621a0405fa75a621a0405f883a621a0405f673a621a0405f453a621a0404ed863941b0405a95a4876921b0405a2874921b0404e7864921b04057e873921b0404e3863921b0405e6 (cond (Nat.blt j 7) 0x40060e9eb6ebb72681001838baedc8a040060d72eb662c1001834baedc7a040060c72eb65ec101c8725ff5ac101e86ea7b5ac101bf6e5fb5ac101edee1fb5ac101ed5ec261fb5ac101ecf61fa5ac101ec6e1fa5ac1001822a9edc6a04006082e3b71a8101ffaa3b71a8101ff2dfb71a8101fea9fb71a8101fe1e961fb71a8101da6ea771ac101e86e1f71ac101dfddea61f71ac101fbf2eb65ac101def21f65ac101de6e1f65ac101ddea1f65ac101f9eea325ac101f96e9f25ac101dc6e1f25ac101dbea1f25ac101dcf6fa5968101cc6ea7596c101dbf2f65968101db72b65968101daf2365968101da6df65968101d9e9f65968101ec6eb26168101ebeeb25d68101cf9eb6eb21d68101cfdeaeeb25968101cf6e325968101ceedf25968101ce69f25968101bdeea7f52c101bd6ea7b52c101e82e7b7128101dfaa7b7128101c9261f712c101de72eb652c101c961db652c1014dedd7652c101b9eea7592c101bea61f592c1014c71d7592c1014be9d7592c1014b65d7592c101da6ea3252c101d9ee9f252c101d96e9b252c101bc61db252c101d86e9b212c101acdcfeea7192c101cf6ea3192c101ceee9f192c10178ee5f192c101b8261f192c101cd6e97192c1013d6dd7192c1013ce5d7192c1016eea7259281013bdd7259281013b5d6e99281013add6e5928101ad61daa52c1 0x137f6fd081a44e5c6c05b837e6e8062d9ca13b81882c0ed82e18c8b9018b266c7ba3a20ba721804029d484147a3be1e45cea84803f2e160100ba85005006ded9643904036591410764208041d90ca01ed9432907b650824185a943a05d6a50a81294dd90a81085320804214c86010063201056802a58c201d96e43b0405a53c1f4e8c2958e5e9cdbd0bd7fc9a4dadf1b585a964a042e9d4e01060f5afcbec214c4201431620b0405a042a281e0df82817e8991bb12d8ab0187a3a81ae3f01f43666e47b44c3f2dd6014d4cb7d96b04036589414fd4d4541d8c860157b658ca415a1ea58e815c2e1cc6012f3317620a05bc8077d57733d6bb009762704df8f99081bc83fb2c6010fecb58043fb2e2012730ed36700d9627052068370ed962090403b659414f00700097213057a42e1c860123217c87a942a061ea4ca81009421304024c84c1076421805aefb6590a410a96438061ea59281ed64329042e1d0e01cb5d64b050dd882816b6016b59acd95eb43ee9960100fba8404fb4c9df26f6a93ff192b45329014f9581ae83fb29e010feca8804e80cd16d8c91c6a63fc33a4aa0a762080513250fba758040061b72ffb6a8101effaebfa6c101ef76ebfa6c101eec1867cbafe9b0406f1ecafd9b0407b7ebafd9b0407b5061872ebf66c101eceebfb668101ec4183dcbaed9b040060f36bb72681)) (cond (Nat.blt j 9) 0x126b0f62670b7064fc2e9d46010b8543fadd6017c036a14810673b000eb871041a01c03fb6160100ed87704ceda742905d2a4868174a932a06d769ce81b5d741a0439dcea486817a147b5d0ca41db873290421d0c6010873108042ac062a34ff82d0488fc1db970ae5aa4b406542812a6a40700f242007106d0a641be115032e106010fda858042a590601064ac38821d08601d96e32b05ae418273ef2e90ba743806e369d28137d77d0ac0ba731807b69cca41da7fe3b0401d0c8415e3771002a03d97f8f91d88b0a257e0650613fc0fe6780640e63f4654d0ca818f842622c4a82e2060c1ca02c4d0b20b85108042ce16a486810b4cbda85a042d1ba42dad76a128100b8744042e1d060184a921a0505d882810b841080406d768389c3d7d11f81f83b0fc83d19b8ae1d81aa11905d05b84f81dc32dd46016e1665517620a06d76592812d60cb510805ce08fe9643906192a4ec10feb5d864a06d761c681d86e92b061ea48681566017a458d1cc1cc384f9c3a598cab501336ab3610cb531804fc13f8bd018e207b07c63a34ecbfed8a042d43fb6d6011f443623a67a5c2e190e01864a92b0545ffa508241b5d943a0761ba52c15bdb5d863a0419618ea4ac1016f81a02d8ef02f99c8e91c893fa18aa42c106d725127cb8d96b058b800fedb88043fb6de015b94630630b13b70b963327d725 (cond (Nat.blt j 10) 0x17e307b12f6a1060ac400fdba5045841824591f05f9cc818a04685286f83626b407bc5da74a04fddfdc4981f01f41f81fd985fbc067c12617447a17c6f613f0608944724627ac065e9fb16c8ea01976730061f919839839d581498d80fc9f814b1ac890761372a8066801ddaedb74290450ff12b5fb0f70e80fdb858051b028c288294315042010a5c5da84a04288067752112116f4751776f133b7e36ad0fac5d964a0432dd0e017ab3ef019d11e1d992d018bc0fdb658050e5e8c19717e35a90fd16b4711736ed37f065b5c9c187543d0bd0be5374fd3377bf47b2a1679284ac4b03d87c46eddedae47062a402e9d40137a00cb85305d6a48681db6e92b0403f2e1015ea13c003bcb13bdb7e96b07fa590a41004b5fc003b6e9c16694f30f31614671696e332d7b557f3750658d0bdde419677b94715a966f007421104fa070eb1b00cb741804321c86010fa624622222db7e94b05d6e90a810fdb758040065919883b04e9180589af10e1bd8186442c46a2704ec32642877206581ec9e99999fe83c860b00b15f00b30b46201c2dc03f6a5410bf0fda7580593b80b60b40bf0b80e96387f69f90ec1018f91983a04d90f04f9ae09b1091e882904c81af65b90ac10c3db65bf92c10f45ea01e0e513363b42177f0680bf5bb0a207e43913b6b50a11234310766ef060f5095394bfd3ad2ad50f5 0x45ebfa58824113322276001bbc8d419e590c42410ba643804010c414162c445d87913a87b1e815d94f1d98d81bc88d0f17112e26a3b07ac4640c8531804183716e6ed061dc2b81c06dc18695bb650c241fe9430907e50c42412a4a87e94b05d6e90e8185ba43a042b4186e1fa52c1736734129cbfea8a044999ea6f94b045ad8c6a42c10cb731806dfa98e8101af97d05a06d92f06f9ce0fa819b80794e65fe067b401cc8441431a90b04321cc60187a432a061ea50e816b501eb9ae05886c12d86e1cc93817b8f9019b207316c5f8872a90b05584dedddd0bcf060d41e9c00fdcb6051f1f9819b406099da818b84a012012157a7a62e4065a8031d504100ca54105fa9ed94064b50c5c82c10c87438061d2a4ac10c742180419b243066a12687ba42a0403e591410c5321805bff2e3e5ac1066d1aa02e18c60186a943a0406a95331331a14a71a972336d3ff46f7ed5396af6bf1642b5071107c544c321d060143add0424101a991b028019aa13017e4a41a67201610a1069169060b1e7b606691fd96f0ec819a073a062a11c03c03c55a94c0da9fa84a84d98984883cc3fae16010828873ff7bb01a914b84b85f1288691bf8da1ce018a646e46a2b41223fc07e066a04fc1fc4f93d1ae81c81cc1c42b44edfd8299d0ea4ac1eb87329041dc488314c4201077c5da73a041c8012917767f465)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x59c11981a345aa67a7607702a20f51ef0a30e320021d09010a800c87440401d908014b10c84318043b0f0eb062b018a8c5db74a0494b737374ba32a0407697331bd22b5312337ad0f61f6062e43ad4a5ce49ec1f02f168d9a50fc1a2d0ee1e82790ab735062fc2e07fd6f4fdc187f53b3617e7673761874a93b04c07643180431d0c601163162c7d864a0439055590ea4ac10629018a0ed93209052bcdae1ee8ca81016d4777d76f170061cc02e191011600b8431805a9610ea4ac11bf061e807275b11b11ff5252277a13eb72d26f7e747f07f729062cc3a82b07cc187357737b7bb73d06a061e46b05a560a71b17618e81182ec74c810036e1c0177776916a165061b45844ed90e486c16a001c8c6b47edca49ac1981875725062bc3982a07bd5cd48488ddf4ddc6a1ce56b4f9df8d1ed20a3c5d963a07fa58ca41061b42db176dce81345c8af3fa50ca410763108058d10a819f80b92645227f053e065983fad960100edb67046fc18a20b452432a63c87ba64a041b590ea46c1da6e94b051e717590e81c5da63a046bf593a4ac163a921a059c406f417e1ec4f21f476e4fc62a420067b9be88f02bc6a16f09c95f8ee1ed11b0a70400b8732041bc89406f217c1ea4f01f276c4fa6283fe067b1be08e82b46996e89c15f0ed9ec91a886f4061f82d41dc6f92e0183611a85b943a05706d (cond (Nat.blt j 13) 0x5bef69ba4ac1100190c5410a406a871f6992810ed01dec8949cd5e49edfd568dac529c1a757a150b8c4d88bc1848f8192126d29be403650941336758910f818e61fd0cb72180498dbd76dfa4ac1060b17a0fb02ec7f46e819b80fed65804af4e95addeb42ac20720a00a222f4f70e90737e97bb1bc1ad062fc077622026e5742767f062077c3caf90e93c03943982e418364ee57e3a46b600c7531043d43a431cc86011ea873a92b0450b92807721fc26a5702727ec5fc7782cae90d93b03843894e08b4bc018324ea0a857a6a847e069b04b4898ae18548d418f823c3a006099ac9ea08a10ea4868106e2290a51ae12700a64230590aa42c164a921a042e1906012e36331b20a97bf00db850061ee90e811360b127b317420a071761ce810e900e22b063b8d2327681f22605662687fc065a94c97c9f890b14b818ac77e1ec00ed963047ddb9c03fa594128880dd88847912f854e01e6fe6431904588021d0d010e4da7e64b044e43904d407621ec23a5602627bc528187f418a61f20a96408040190804108742080478dafc500fedb4056b97a018741330e012d0bc1f5062c000c88018e3ebfedaa05cf15907988d14e88f1ed8da87d43ec7d0073b5631e523353923b7b53691fe063843f83cc2cc21f40fa1f3002c9cf018e60fd0bf22673a1e423253823a7b41fd063803c94c1790ff818a6 0x14ec00a975005d8588ffb6a52413ae060891fed4209058b6e325d681fda764904037108c147427e0b853180694f10ac127d853942b0614ea4ac1060b15e83b6616011ea064effb65924133cdca8649041867001ad8a18a9ae0ff01a28061a01864bafd98a07b6be62c1fd94209043b69d601a76d94b040067b81af00b5321805b6e775895fcc025d90c1069957d819344b4dc9420904032591413b236e1c0060314e9c86817a477c0eda53807b63e52c1a5d842a0400ba531805153a742a052730018272271064b4299086010c64218054d9086810a74218042a1086016e8ba6d94b0403719141728fed84290429d0c60100dc8410610e486c1b5c843a069b610e810b53108042e98c601316420a040c96d42b050a4be6ebb6628100eba740400096433058ad8848f48e5d8c07ba7aa7a46e46ba62e5f45ac267064a88b89f1688a9018387fe4b04683b2069f818f006a26e06906757a74bb04fc8e46062e81d04bc4b46dc6d8313907a081dc18fa063d81e1498f881e407a3069266064a49b5c22d27b5a12a37fd5f36b94af069f5ea4bac4f88e1ee41a15e45062e44b018375ab3b10731b6c5d864a041958b119818ee12d1b41370780669369fa5ac11252e7062fc29f176992810f90c5b9bf0077f60b9418bd7a52e7065262064941909a58a48a49dd5f49fdfe518dad5eb53e43b83bce)) (cond (Nat.blt j 15) 0x1067a15b95a1137a062c81ae465d00edba006e9f652c1ba8d94b050d418bb0bd7f3379c76d94b04192c065c829d8c6017a50065321056009863704299082010a74208042f71d3a4ac1066b8406188183aa6d832a07b63e4ec10019bf0a777fb5c743a0400e829a9c19230dcd51e41aa50639580a20e40a3fed9429040069bc80a4675066b4bd1a9c187567b065e51f5aadda4025d0841536217f81b730a9420805459082812b066e066f92061b9d650868167b06e249a402a61401859421a040069a02fc1f59b818ee67c069077470062e000699c2f81b370076310041b382aa07b66c0a96318041aa90eda65804a63846c67467606ae5e91ae99983b6a16010619debd2cc1865067a59c41a6f0659c18ab2f02e500eba84054e21ce90ac13effed4329041891f0bbd790afd8ca502c1a63d42b0545cc828185a631a048e800b2063b59c41ab6069bc18af0eba758041ad9882b41b0197e0a8631807fb650241fed94390548d4bd29cad96ec1827a7d932a07b67d0ec1001a340ab0658802dd4cc10fb53180403edd5010eb53180403add5010db531804036dd50100b7531041e90e99a02a54c601663060c58dc1818c418b16616ab72506a981b2d07b7c2dcc8601dc95329041a67061ff718c424100c64300418e96818b900fba740402e9d58100dba74041e018914ec753942b054ea50a81 (cond (Nat.blt j 16) 0x5bf01afa066a99802ec3d114c187a0b1ca6d42b06d7298e81001aeb162741bed1125b75b3723063c5c844801b666bf3e56f313e3e3066a418fd068bc3d803b6514163c282dcb20f241876001ae91606c1beb006321405c8018ee6fe0fd06d8dbb12c818fa063a8037250c100dc94505bd01af206688eba6ed4b0403fb50c12d6b16c18d82c6d7218e811419376eb1363bb0689c3bb21b50ac100dc96304186bb5c963a045001abf0e5441e03d1b9539dbbdffc1f616a58e81631940b058e508681005310204186d2b956d5e3004c5bc1df81ad3884b4192e001ab906484b7ed0ee6bf065e5bc418bf7b30786ad06bb4281b8c1a2100a763405683f7250a410ed061c4032509411260f9060c8490294c42010a73108057ba96e1ce81b5c873a043fae9601763ebfdc8a04006abc391ad41af36e7062d5cbdf6b955ee53fc7144067ecedc943290402990d01477001aac0e16b206bc040eba65805b6b5453ec19f35796e3062c5cac18a1061cc9c94d93b051d0006aa448196b33d3e5ecc19f15715777f306a9419370be6af06bb41881992d5afdca41b222c3f0e85afed932905180b0639887f60ec06190183c0e300dc843069b610a810ba6208051cee9b64ec10a6432804298c8601061e00069fc1aa10f86b745aac1a7d064bc3d003fb654106be5de92b02d5a9819600ab3783f806ba018f6 0x106c8dad5adc6c42bc2a1d0e01281f021c182834c0b10af67c0018eb063cc03f651415f4b87c42b0696e58e81066982bbaff6628101f3ee1a0dc96429054bcfbf7190c641014865b250a8100a743404f9c2905ed9c7721d0a410a50181ac06f941c3706a85207547d0764d1fc1a79069f429d90e0106188700dc86104efed8629041976065c16d96a018ae4c8a5406a9801a806f841c33069f5c941b650edba78043dc68d0a0dba8d96b041a7316d721928106c060f19aad7190e810629f19364ac10372190a41140671843962b042a10c601005f41bb6009862105ecffb658a41064065b5c964a0721b64ac10a8643804187bfed9209047dd8c6482c1069cc006bf81b791337f873673452a724064901a28066f81bf60b7070060c8700a8643040299090100a7643042904f01a3f066a4029d8981069881bb33f45e206280192c130062c84c53992c91f81b22064e02e948601064cc4c41f8398b001af806a060b04b5bf81b3c0b10b5066e1cc018fe52452672e7f200da64504036990c1381a2e00a652604800da94104ea6d942a07257652c14aa4fa4be06cc01930a6d872a041b25065941af90659c18771223eb064ac037191c1122064881d419a2b5c763a042f04c849c18a157b001aee1236f406cc81901a2606006fc070a70ab556d84065893d9bf9c81bc11f02b018f20648018f0))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x115188006bb87c32b06e1f18ec1066886e50fc5f37258ca4100b290e00061a41c2113328b17c30e06ecc243447106bcd0dc9002fc1e8193822e0fc061a07cc288036590c1dc964390725b712c146b60a8d0901963065ad0a77250c64166c662068e0eddb0eb851804b850a41cb9066ac5cf25b50ec1008b1dec186106fe44ac3d42c929f72588241071d41caa06bf990697002ea19811720feba88043aea12010eba858041ba600ecb86041ae12a58e810f1067c03b210e01fec962905094183e00dc87504037211416fc0a9753807725d4a4100ec974043b1d4e010628959850a9642804ff0019080c108542080400a51f40718c1c7806bb06e41a0fb10d06e0192c064d003f59141635eb7fd6b041a200eb753807ae7f52c175b942a04007f0064313049e001d90d01007c01b7976d06eb4580ff97063d50951068dc1b390b90761eb00dc965041824772348060c9ba9bb0391752c06191d071d81922064a8db18b1ac96fd4b05a066ffaff262810e6001e13e53852fc39403ae9501066f029d906015c1a39fd96419041c0000ed9840419ae00dc877047883b661201067a0037259c143f76106d841b3bdc9631904032588c124031d89c10639818ec1b50a87218043b610e0100dc84704407089fe419a94e9fec8629042d803fb2d010003258941062fc6d5fbdcdc1b7712a43d065d41a21 (cond (Nat.blt j 19) 0x418b807e06ae01a6e0708818be06dd060e86828403aea141feba76907aff72a8106edc1a7d7fb0eca858041b58c92f11fd2801cbc06cf9de9289284027e1671244f9079069a418b906dbc1d018b337d0c1be7068a4b060a5fac26314bb47e47f072ec1b3d7794a14a0004a41ce7073f01b70062c88f43b01b51c0bc11c48f01bd1d51d11f91d91e01d28067e87881c4027c12837b0feb848043fae0e010701631204f50750699418b50076202041b6a078069a89d01ce3073e01b6c062b8032e0cc100cb8430403720d41076202a1c82017f206d00ba8520442340e30630644672e74681ff23306600ed645056a91aae9fb5ac146a47346b46d073f419ef1b7066001d92b91c41cf6072b81b300854218051cc18f547219dac00fb0a1072d82e98066a819ba4aa06d902f92b37190ca41b85c64b041caa06cb00215090146f063c51bae31d4e81766001bf30f64780b1065bd1fd77e70ab06ecc995fb420b96d294197d066941f42d41f81a3b001bf22697ee7ec1320ef4e40ae06700ec984041a330628c186155f941c251b84760af065b51f42a41af706ec5ec96d32b04187c06c4a406d4c1b644730a8731807721cca41c87d63b0721f70ec12c1a3400eb984041dbfae58a41a7b964a045cc53e54e906cd43b25d601073a819a8759631a0725bf4ec103f58c424100fd635045fc19a3 0x41b360f0061b03c41f03c82f43cc3d1a894b13bc0329d481075cc4f81fc1c39673065cc3e7aff71e81001c75061bc1a8a07284183f06900fdc820403f2600100dc987041be60f71274f7130067b93f8b903ec18fe181c320619baebe62c100ba87704192412812f7e2b87c94b072e1d0a411ba1a81a913312e002071e41837072dc1c6306f841c510b200b8c183206f803c44846b05a54f84a03841bfa061063e018660818fc062b9f8039077be1bd4e50b81af141901941ae0060f802e206efc6ac5a14f449c3801bf91290679c18018650ec974805d0e486c1106e818330b506c941869baec98a04182ebb25e8106aecb060e4188180007198af41bf21a616300edb95043b6e1601536301bb80e90f94e9122067813c190ed063c01aac603ae14e01069ec1ced1a600ca85205d6a58e8100dca850582270b1060d03e03fc48ae1f712c1db874290419f012300ad0182306fbc5f44e803b6a541063a10c00190c4410f00a84ef4b5305f87e42dc1d3752dc96d62b04f06ab82ade4ef4bb063c03b2e160142e4297ad7ab0a97438053bca9b725d0a41060941a69b5c973a04328eb00372a1c13402abb8ed97a054e65cf486c100ed6250419a300a9c5c04b54883b819ac062f12a5e89d4e486c1063a418bf0685af0a40eb4b717f2322a206bf42ea14e014a500a905b44a93fc1ebf7258a41)) (cond (Nat.blt j 21) 0x45901967062d44c08562068b4035084c1215b01c261a04ae56ec64d21b054cdaac1bed06fac6cdaced7261281d9843290489cca80072d86e4cb4187c065881b76123531620b041be3594e85cc1a315611f51b25a70719c1e83981b29201beb06f9cdfcc0fc12ac96ed2b055a54ad4ec1a264a32720b800d321304196942906ffd4d8f2f6a1cca41dc97329054ced725d28107ed9743290401b132506cf01caa3c3f41b220fb3201ee0722e51740f40f74f850ac0b902b42cd8f02d1d6a50e8153b00ba7540429c2e1c82014f25b1421006b41870070e01afe06f80dd03c54fd4851e49a028c2b818fe065810814b42a5cc601194d94aea1f0cac1ca8732906a1f70ec10074323041a6706fc402fbb8ec97a056a725f58ec100fed63042f402f71e017d5720ed075064b04f03d41c2e2040e74fa06ed93dc1e4206bd03c41872078001c7f2f61bf17c57113b0f4070b430e6064ac3b074f906ed53d81e01c3d52413d067ed4ac1d04a01879061cd81370ad1f006b9c18f1064cd4882c43802f803718d41006803a8bbc6f41929061dd4c42dd90e012b34e51620e44e652e007642404ac41a25068b41e84f0495cbd59c4981afb06b8c3803f83b21ee50a81061b81f4006fb4e072942345070e5fb4192d00bbc183e341ca4061881ce2071b81bec1b817556a1340ed06d121074e41d6e06f881924 (cond (Nat.blt j 22) 0x43b2dd601b7da32a07b6be4ec12e1cbeda8a0699364ec106dba16e992816650be007964d93b041c6b06b9c039a881dbf077d01c68066a81d622740eba53804506eacaf01cf906d9599d9a4b901aff72763d0648419a5065a4182d75a632a041c2a077f1d6990e810719f6590ca41001cf71fc370259f46981bbf071dc9a46d41d3506dbc1b750098627041cb8063b01d2c2bf6620718079419b27e65f2fec9329041b291a3b5c764a047d01b7026f0c1dbf2e71e227cc76d93b05cd41b2f073f403eb068abe590c641069bc79bb23e5ac177606cd00065f418eb17a1af069b41c8e0719485a51b80c9845819bdbac18e50768c1baf23d0e2853921b040366065ec65a3301c6322f1ec063a430638c2a0d89c066a41a610618d90f486c11ad6ac0018b3364065e443a76f7281c6122d1ea06dec1801ce91655650f3baed97a07fb5902416af0018e61ed3611c1c3e16f17f06b0feb98804cec8a41daa076fc1c330638cc806bc4bd4cc1bc29d90a012ea2fe0edc96ed4b06e5bb52c1081fd9d03b1953553e008d44d06a018b923106e8c18370079c1944c4197006e9018be401bf23ca07d2341d4f95e14bc6a84b14d3710c424172d0a5320804294c86010063203041ab40096324044a801e116706fc8ea1ae04943a319370ec1a5b964a041c28778069f803321be19c1fb1b85ad12832d0ec 0x106394eb69db64ac153a821a04ea82e9d920106bc1fd803e6072cc1ce30728498b7218ca4126d33626f27000f901be7073d46d1b06dbdae41c716f306dfd90e4cac12e5065c81bf20096435041d656b96b106dbdb8729f65ac100ca750043b29d6011c1ae606ab3fb6a4a4143e643920b04ddcc901cba071e09a112329b64ec1da7432904ca545d0c28156100ee41b7c073a86a5ac01b6606ff81c66964320907e590ca41075f01bb67fe062c8a071c8bb5ca74a0403729841ecaf96b052d490fec7580401d0c4814262f9c7eda4a056f0f88bf94e14e61690c68106ace90f64ac100eb90b919018ab06ac49f4e94b994d41de73b6b5ca64a07b6be5ac1ca6d92b04bc8183c00ea81bad072ec5e9add2f01cff0748c1cb7066dd8c59cd8b418ed4205ab06e9cd7f1071e418a55b038206dfd9dc3c130779c1c695ac46000ea419b6073f98b01ba67f0071e16bd9e01be0672071a81a6c67e571401c74215c070cb7428052dd4b418a53b9072956cd6d0007080e9c19b47ee071d81a60060d81e24072d018ea065e8e981c38078a01c7a00a754505d6a4ca81753a92b04e66d5aa67307194ebc4071e55fd294fe81de14b3731347203aadf699281670feda629041b7724007390e841ba42a376266a072b818e4069901c32078881c7400ca963041d6d06bfc18a506bb41c2975ba32a043b6dd601))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x41cf663d664074a01a32070e01c3a070f01c3e078e4036a4cc106be41a21feda93905fb3fb6e4e4106f9c1bb73e606ddca2b22419a90edba88046071a1aa80325904122237aebfdc9a06e9f71ac1fdc6439040426066d41ced3c1cff073ec1c337e506dc4ab035f8067e41bb11f60b26fb7e363c190925934cac1010901c212650619c1bb30b04207e1060a44001dac4232af301cf863d061e81cf4066c81cea631638070c0a072a81cfc422070981d3437600ed935047c82bbfb4c82417306f66f4072b97ba9f650a8163963b061e590a4c2c127b0c1bfc6a06f0c86d32b041ceb01bd1bb01baa364756941a16929d34cac1517420a04006c84183963406d9402a4c9017b800fe019a70709c1de50a82c3551bb6990ca4168cf403f618406e85bac1ca306ec45476072c41cf30a625bb41ba306fe542f82c19a5070941de3554a81ae364a84cf1d698c68107ddca6329041a00091cc1e65072a828c60c1a81b40c9643290428446e806df85079d81bf406be01af4467060e0e07380183a1c306eb1ae81ad7dddf832dd4e0101bb018c1b7a0656e4062881c7c00fb89e80190c941079c97075801aa40064323041bef073f46f1be41c3f065ec1cb30782c1da9070cc1be906f9418d9b5af4e901ba76b7072e4e981bb5078b81afb1d1b12881af106bbdfcc9d09a01e250b5421804f8a95364ac1 (cond (Nat.blt j 25) 0x41c7c069b1d899fdac5291abc6b7d932a05d97fb64c2411bd06698481ac83001dff47632207f073fc1d6b068941d3d6a44756ab6b0063b41d67075941a0b071e41da73e92667a37695a81419b90f911ab9ab1d8ddac6f01c2173f67c0ff4a164a932a06df650a816af6ad001dfa473077f01a22074e9a85aa01f01d686ad063a81d64201c760769098dd9998036e9d6014713e53350fe071cc1de7075ac1f26528073e4026191c1071b81c6a2ec6f46f27e0074f81c2c2f40c1bba07408bb402fc470063a41a756ab4286a942a071011bc03f64d41984fd3b04f8509509c0077d51b01d41d616a60638c1d3d067ec1d3367a6a10ab0097637041be207bd81cf22f123a964dc3b0659360ec16e4fed6439041bb36f94c1c650718c2a1cca012a8062a81bf62370f3078b01c6c73a7384636b1634074d0ee0186c069baebfa628106ebc03f60d411c1c2ae86fd3b0440fec658059cc03b218412be03b2bf62c140288f001ce6074d21fa4ca81e87fd3b0403fa4d4106e8c400fec8504b071ba1b24ca81019a6ebfb22812b4c86e32b040076fd0d819e5073f4af1ac7f6590e411de074a99bc18ac0749998d9a819b266d66b0e8721805bd45224070e5ca5c9dcad9958841be16a7076ca7d32b069f24ca8106defb27f4ec1001a33070e41c6d6af1c8a0a200076e10bd8074919a418a60748019be 0x41cbb160735072b5f0bd074ed2cc1e29072ddcdd09c1bb7071bccf0cc0192d06ae5bbd1b11b90a02d5e0678c0078e8cfd2cc9072c1e901da007bd41be2069881d7a072e84fdcd02f01da807cf90901cac0f23e4070a01f3c074e84f41c22070901c20078a1ed321b64ec100f983505cd01e64469071b01c7446b16532d166864e93b0619364ec10a7632806e9fa1ac1072f99e8f8e9f60ca81012ac1a3a072e02d01da00b207cd01d320ea07b801cba079e01e2e078b018f207c981d7a301b3413506ff81bfc06fe1985de803254d412a593e4ec1079c1e801ca8070d83a43f29d6011c1c63070ccc91df4bfdafbb63e5ac187a632a041c6dca6f93b043e44b4faffb6a424112a066a61f68ca81003842ac1d7706fd403258d4112b4a06a74ac121012801a2f072b42a41d750a70639c1efb067f41e2306a8c1cab47f14fcc7941ca36fb07606c089c01ca57737770d9b41c2d6b16f30e206e06f06fa41c00067f01e226fe0703ef078001a2d072ac29c1d730a5063941ef900dc96205dc81e1acdad4047c328068ac1ca90a5075c428c18e3075ac1ef7077fc70748c1d2547b069ec1cab079a59b81c7f76b076b41b7f26c00d932005ea1db9dc96b4a5e5070a019be0bb0fe0c1c3607098399dc1ea9ac5acdac81b6606f066a8f850d4f89ada9934cac107f07c0ee0a00f0621064ac0479325)) (cond (Nat.blt j 27) 0x10dc9648041be006cb9bc129539129d2c12bd4ea18681a7d964a054e9d06811019a753a921a0419a806ed8cc419fc437610a04006fb01bea063c03fc1d22013981cf57247b572642d0678c4a4192d001e284e507898900cb9630418737f1074de97259281072801df20689859adf659281078dc1e3b16300a964204186a06e901aee7687aa764073f01da2072f8029d89c10649debc19e1076bdb993ac5917bc19bd075fc2a50c60185b964a044f88901db37ab136072cc04bd069b12f01eaa075c01cec073a81abc07cf81db00e607ca81db20759040e41c1e7c079e9ad41eb4064901f3814ab41ea27b4137072f01c6a071e01c687b2075a9bcd7c43073801be00ef081b66070b81c2a67316554ce508ccd1a1635c19e26c1ca4012f0da04e01881ba70b0067ad089bdc18c0141a6a075b81f3c076b83901f280075324041e7708aa84d01c6516474007b841a7e0d1883881dae069a01d6c07ce81dac077a81c70072f25d70cac106f0708c0079803801dac069981d7e6e5342170077a01c6e071981cba06f901b8be01c22063e804b6301cb1072cc1842fc1d3d076ac1a65075f41cbd072ede9c5881da307be01be510192d0769dea5c81a8c333c2a506e7314b206f062ec1abd76706ffc1c41c81d81bb507e00e93200403604b4281cb17a5076841ef606f8c2064ac1da57a76a10698c1d7b (cond (Nat.blt j 28) 0x1001eb10097623041b6c1e0072d80079a54981a869c1de9681d351b23ceb09d0206da54881d23065b41b6506ccd1b41cb1726060d41d7d001e68525079981a74069541fac062062d01de838eade806a4a2d91b11a6062e01d2a07e801df6067f9fe1bc86241d2207480d99fd94841df2079d01e72064a81b7a06fd82a1d060136c6b2068842d50420107880ea9cbdccc890af80365cd4106ec40361cd41226077d81c72071a82f438405200798c19068418b3077c5fcdc8419fb067e41de324e99dec1f3d076fc2e150601721067f0182e72267f7301a9f259281771160001e3e079813f41de03a377807de057f417e73b341fa46818ac1a1b7c964a042dd08601074a89a5c89bede46227d26c7f073b067e01df8076d8e89caddbbf658824106fedc99cd1c941def1f267f001e3a076f03585076881da070e809a81cb47ee06bb1cbdcc404f8078e5c5418a7060941d6b581cb50789c1a3b17b076ec02590981079b0036591010dde52073cc0250c841065b01d7e07dc01de407d001e374f460407dec187f072df1f6592815e7174062981cae071f8de9fa01822076b81d6a6f3381cec081de4067c1f98ced9cc1b66252ad2b40078d53c9ffc1d65583259060107de01cac378127172071f1f981dac060801d686f13152a1ca8106ffc1ced7e1073a41de707ca6976592810ed96480418a1 0x1381e3206ad01cf606606406390bfee1f192c1b8c642a041e2807fb81a3a069982a5086012f96e6b8c943a04ae419b42bafec942904ca0006ad06060781e7e073f01cf47e4073c8cf4cfc3aea060107bc419eb0e617192c1063a81fa007888d901a60068f8ad418e2684edd95b766001ab1073e4375b07ef442f5dc64309048b84ec1e3606a804e41cac078d019a20aa60006abc30789c1aa90798db641fbb0a97218041f7e3e4078b018227fa135074d81abc001ee506b8d95c1e2f0a21c1b731f7063c41e717bd079852b8d4c1d35301dfb104dc3b6e960122ba5b864a04720024352d077e01e38587d01cea501fb640df0197e7ba37a07f08bd9d9c1c2a4c1d64229133434001beb064948fc9981e2f07294007b801abe507c81ce8481fb438de8197c074c01e6c078f0807d06db818ec7b84a9078a8026190c1062d4be69ee19281fdb96290422e9223078ac1ca101fd1fb880749babf6e2817f9001ab8201d2a387b01e66078d83b6e620107606d9c18e57b14a207384807edcb0788c1ea9068bcde81ba9062cd3fce8990f086c12f200dc86505fbee5b70ac10fea758041c2beafdc8a040069ec1c01b61062fc71e57ab47c078fc1e2f0738c0259090107ec0da84077f01aa87693233251216a972b12407da01dea2bc068a01bb227d32c06df01a260eb975805cb0489cb7f7188241))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x156d5b57b57e152506706354773c351318420a04006d841b2b5bc0b70b50a0dc1f81ffb07f46106acc2ea10e0107a881b2407af86c4194186606ea818b60aa07be9c0085423041a27854962b04ee93e41ab45205b0a84d62b05eec1840079f81b2007588dad58cda01a24001b3b06c956d821cc86010b00ae06ac8c9c1e01aa6079f01afe07ae06adf061805b818fa06e07600dc643041af90700a307bcd5074fc1c792b572d008731205ef9ed82ea0c6010696dcc0037188c1973d62b0725358ac1742960b041a330680feb818042e0c8601b8eda7a04c8aa0f58ac1a74d62b052cd3c2169d0e81fe97429043b614e010cceae3a5d681336067c80077ed4ce15358ac1315420a04006c996841e6806ba81ea406bf85dc18e607007b83fb6a5a41074ac1d3b071941e3f078ec388cd09e8025d0dc1432960b051e9d0e58ac1069a9bd4ae2a1f592c1078a5e9d38c19eb07ca53a41a63723015ec1aea07fd9d3f25f58ac1c97d64b04bcbfb5882412ea071cc1a7526f079d41e6d7a427d279271001ae64d8681e3e06af81b6e07207007fc9907ed81a6a078f0dbd2fcdc43aea0e013bb0759c3ae0860107c881fa2068f01a603680eb831804a00c643504c993260fec6439041e6b0799c1ab100ec96507718c8241072ec1e63066c5d658ca81066331eb9fc6b0725f4cac1c64fd3b041cb5001aba (cond (Nat.blt j 31) 0x10c1aec12d7250e815f1007077d82e82f01ee006fc03d03c8287443a069d828a207bb8eb01974065c81b62076d01eb413b2eb47a001b675f807cf41b6900dc873041fa8076e81f6613b0f20f00a1c85438069c8287c077d02e02e81ebe06fb81a740a2801eec3aa065c97957a003661181072ec2e0283547b06b9c1af306bb71f650e8143d079898941a60842960b041a6362e3af001b785f30b607ae81b3c07bd83881f3207406dc043403b6a10106d8c036a1cc1001b7506cfd7c03ac3a42b02cc1eb707a061ec6a41d81b3907bcc79819350b174286b0b20a0bc1ae30ba8218042f81f2e070075e81daa07d801bf006f981cb407ba01ee4079e01e760a943280428a20a1dce88ba10c6582c1749632a041a690608828dd91da9d0e582c10a1c01b2aa8d642a042e14860153085a642a04006db179c1b360e20e006d9028c2a81eae071061c86801b41b3007ba86f4192c0a8502d81f26068075c81da2072b028620a90a0991b01d681fc1fbfed632904286b066a41981ab706b8dac4ce1106acc02a5cc01339b8c973a043b69ce0160192e341e3a20606ae01abe33f078a0f92a17592c107906aac3b6a0e0173f83a751a0530b8310805e001b6306cb56f82841fc1ea506cec1a018691772c2e42dc1e819080a0e42801ffd46306ad4406aeccc01aaf06c9c1ee11b40648c2b41efd7c1ca3 0x5d6590e81073ae169906811344302355e9336001be163c0a1881bb906e941f3f12b07dec2f41de706fac28b7066d4fc03cc1ea1078b4187206cdd6901ab75eb0639c1833fed642905688380007f8c1fe154d201f2106fa41a35073fc026188c107c984cc28b4078d81e3047a4a13f4063d01ab406a919cc28bedc642090419419b36260020a0980081bfb00407ab8025d50410020a0cc0141ba13a400c4bd33f00b4bc4a600a4bb43f0094ba00764320401d2e018200064b70764308040112d59f000d2d035d90e01001bab1210ff0a2843a41eed06ff439d40788d19c1aa30a2bc1efb3b9065fc19a118307b8c5a0e066a529c1c35069a41a370669c3ae61201062911b53f83b07f4f803f41831001b73624108077ac5a03fc3f4287f491941a7f0a2a41e210e50e707bac1bfb06a8428ad07be4edc197f5f2065f42f41fe1073a439828634a906bd41b2106bef590c424146b079c01a6e065a905f063d06680ef95ce1f650e815fe53c00f077f83901ee806fe03f03e8287c462069f828aa07bd85941a7c0a298388ed0197c5ef0084321041cab0799c1afb06da41dbb07bf57dc2a0c420106bf01aea467b5c983a04197f017f45843e03d828782d0f81a780a2881dfa0be0e007b901bf4069e828a607bc8ec019785eb079901af806d981db807d881b6e5ee07db0800dc98604037260414be)) (cond (Nat.blt j 33) 0x41c32069f83bc187e0f858187c0e04a4071b8007be6152582c10b853280402e14d0106ef03d000790a0954a81bed07367e0660a3d41941bfb0b007d941c2d069e42d4cf4337f443a82927077dc61400a0981c220a0901ef607552907267d07806fb01f6406f981fa006406fe89cc19600650a3d02bc5b01fbc0fe078a01c2c069e05dc28f813f075881fee06db81ba4281883a99b4d901a6e6818b82418fc064a0cf10acc5d90281076c4df725f50ac13839c292406ee01df407bfbb5bd0ec176a358ca810a97518058916fc01d484410af85a632a04007ff01eee52106d07ff81c01841be407cf01fe606ef81f78701bf226b064e05bc1b66699952062c01db006ac01aa80a3c04dc1aac074e81b7c0075403041dff0708c1a6f0097603041bba6c28ea0a3a11ad6ed1b43f92e03fc28207fb06ca216590e814650ff281f2907bd51cc1b6106ebdd6590a81b8c953a042f01f63fec954905ce590a810a3b43b25ce0136e0eb973806e3194a81070d81ba2fdc65090498800644f578c061885817d418640a3c81b7e077981de297c632a04025cc901dc6f43b0725f50ec123d001ebd07fb5991c06ecdf07cac1bad07d9cb06f848e819270043103044f41b3423719042410af06ab401d508c1077b01bf0068f01fb20a3981cbafdc642904918010c84410be679063a82ac1ef63604375a7439 (cond (Nat.blt j 34) 0x55a11002b41e68361063b818e3064c08002b42bc19b3079a50141d29066bc183cdca742904c2fd0c0381cef07c8c1bb53af076b400b10b43402590841073b418f50760798c1d7b07395d06a42c106bf8307ae81932fd964290418e7064a400a56b50ad254ed7bc18bb7f2b74d92b054f8025880c11818bfb7d943a05dd806b107a99088fdc192c065f94dc00a36b00a8101ce507afc19a5066fc18f063fda8742905e881d7c2f2431920b057d418a5001ec28360a0d02941c3206ff01e01f02a1ab6610c42411a607407dcc1b7d0a49c1d7106fd45b81faf078dc5ec1feb12d073070a4a883c8196f4070a4c4182a5e80ff073f41cf9192b468c1ba762b10ffd8e18ec18a34a65f3064dc1caa3590e810fa0ef318620a043cc4cc00a4079a0192895c643a052801a4a8000760a207db81d6c2c20a4b018250fa070d81af406a12607cf800a0b4282f5320a106fd41f6d06fbc1fa906d0708c9f01969078c41c3506a841d6b50680292116806e0a3f418e1091f97b92804c44c828330a2cc4f81b6d543676479077841abd781f294a7581baf07de41be30a4943c84719071ddb27e001bf40a0b81c2a6a507a0a007db01bee07ea05d01fe4126078c01d6a4c5fc2920167070d01924064c085ec0e50a0c828b2520e590a810c206ee41e21781818c01bad06706f841f27001f94bc1bf206fb01e2e 0x106b941e7b064999f81b73b7c963a059bb658c424101bec3c03b4aa87071e02976063a01bc1c7c077f969403b64941065f419330680094201041df407ad019253e94b4061ed78426b36b106ac81e7206485ad81b6e5e0003a83b5be01b15fa9f658e815a27f006db018ff079c01c2466c66b003a439c3c5689bd81a8ebc19e92a5061d8e88800dba830419e657e075d01d72077b9bc5ab5abc3061dc1e9cbc1c26a74d92b055f800e10eb6f3067718b41a29f650e81a7d843a05eb4191ad55ec1f22864d92b0400e00e76ef0ea067889f81c323720a2d01eee06307490192c07c981eec50d0679019fe07b819f8c07bc97e4182825eac189f941dbc579062bd5b418aeeb8f96b041839132e3a5ac100ecb7204007d9038c2ec399bac5781db87c1d20064a1e9df848066e829700ab3210ad07be818f107a995a2df190e810edb53805a999a59edbe98c018f426633e723b5da64a05bf400e26e71019b66d0074d01cfc064901ef67b2062f818f262e7212646fcf9642090436990e0133a002fc2f18341d31073e41921062d8311bf9ebc18ef002f82d1b8c2ed73019b627207098d981ee8073e01920141ee6064f818b5d9642090418f31b650c42416fb17c3230618e9f250e81002bc2e9afc2dc1e6a07689e9c1eb40a5902853215957e418e5066a019fe7766f86f412b6f97a3b73d92b04d)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x17264216990e81064fd4e82a01abbca6d94b0566250b707c88192f00585d984c17c84e02e8196d068d429b00a7942839075ec19a307dd41e2f073c5bc0025900c107bc1aadbfdab03a945d90281527640a041a38069c8036a1c41063a42e148201065b21f658e8106fc616a4ca8162c06da81c6c7370659c60029371281301330b2075cc1f6d2a1aa4ca8100a862304906d9cec875b35e407bf617298e8111a8698f64ac1065880218c90107ae01c66060cc1e2201ce1b88ad46070ec1e7586da42a048004b8490292f1281267360086526040214c9010a8064ecedc2a46064f0c063e41eef1c1df7072fc193a7f7070de1aa50a8173e3b785ba63a041e6fb7da42a04287b6be52c13b70049029ba07ab81c3c0c86318041df7060a001250fb0fe12272d0a13e60688029a8063e8af01c70065dcee42899067f819aebaedb8a041ff9341cad066bc1ee7256d2e1b64ac10c29b6070a81eaa07a90182406b99a81b8db959fc1c380ba732805967c003edca419316e66fe5f06fc06dfa18f64ac1079941f396ec010b1d0681079840371d141003c9c901e16a819ef07bbc286d079a767a10a812403b211c1b86c42b041e3a003ec3c43b83d43c81d0ee419f107fb4297b071f55841e65067cceb01d35064f41f23065edbf018f23a406c8c1df1079841e33064b2ea3f52c14ba06285cea10a81 (cond (Nat.blt j 37) 0x10fc07cfd1841a7b43400cb973041dbc06791cc04c16a002e5d48100c975204cd01f68073a10a03b02c02a28065e019e04b4065f801d904810a7fc1f8282500c4325041b7007706ed81fa0069e81f30440365884100d642404d6e700da64707690c4241141a7406ab819b5066dc4066d81e68074a81ab66c1f3a07ad1ca87d42b0419256e5081cab005bc19a573a6676e966a6eb0019b507af41e7f065b81f7f01dec5ccca81cbe0ef076c01f260eb074994a02065d8183a065c81aba0bb005bc2a25071e41ef707bcdafc1c729f50ec13bb0c1f7c067d365bd0ec1066a419eb005b1ddc1ef0079e9bb019b100d932404016616d16516a7750a7c01a680e9076a81fa44e36ff2f25fb079e17fc19ae0e30e8066b019a10618019ab063dc1a6a73a942a041eff1e0065e81eed071e5dfc83f9005b859058c5ac5a1dcc39d0b01f70069a81f2007ea829ee06998c881cb63f60a4e01f72076a019b007e884c4197a00dc923041a6154283d0a0ecd24bbc1c751c19a80699c1efd0e2065e13fddf418818c03b69141060b41eaefed41090419672fd00d941304196a32a941a041ee73f3edaf43b04076c0668c1ea906189d2e687da42a041f32004ec4d04fdda82f8197107db508c1a3d0a79419372f9072b5ac1c91ac42071a41ee907b8c1841e5afdaf1af81c77004ec5905842f41970065c41964 0x1009dd398027606de00062905d4027eb8d643a04027cb7d643a04027a071d002796fb009e296d90e81009da16d90e81009d04c80273527009c81c72009c48940265b76ed2b040263b76da2b040261b76d92b04026443a942a0406f9069980264c43d21b0406f6537641a040260064c0023f1ba001866076a4006194b98023506193fb69da41008cd7880232076b8006181fa8022b060fffb655241008a47bc0228feb9549040226077f40060e41e2800183847b0018376bd0018367700018351fb00183426f008a1cbc022afdc4319040228fd94319040060b8eac0060b5adc0224fc431090402224f1008845a40220c943109040060981f21007cc1f6a007e41f7d007e01fa2001da74e3001da62f0001da50eb9858040075b43aa5d60100799d8801e50eca6580401e36f8001d675f9007a81a37007a58f801f00cb64380401ee062a801ed068bc01ec066c001eb679001d3e4f0001d3d2b0019e41a28006f819f4019dc19be006f01d8c820101fa003fb6d4100292732300292600cb9570400a490032e5541001d6600b98520401aa6ff006a5d9c00a3f8032e50c1006a80325d14100296046b00293f1a00029600679400a4fcac006614e4006a52006a00290c941006980250c941006900210c941018e401d905010068c5b401a000943050401a30a3a45e45cc1cf77a817d1721a0634)) (cond (Nat.blt j 39) 0x428eb0adcd74838c2827081cb9073fc3a915e9008fd6902ab00a3a82b7244282613f0ada02b700ade4296e1260aad02b350ada829be07c803e828fa12006b980258c8410ac9c1f73487c81fb73c2aa906b88029d4d4106ff1d6990a810aafc282b0a0a4282500c9421045b0287c06ab01c3aa85d94b0429f50a10edb6580451a875ba63a05d6e18e811aa00db8610439c6ac00a7c01f08d41ef60f0066dd40a3c029ac0a6a85e530e60a2a02d1e07a07791cc6a42c187da43a043b5cc60132a73da42a0402305750aa8428bb0ad8c21300ace42b611280ada9806fa41ef10eb0689819ee1b00a2e45a81bb31610a1a41b81af316206bc81bb1002970062ac03190481002b3e1250ad9c293c22d5720a9f828b8541be6130009420505cc6502c15b4068e419e9466164072323060dd4e819a25c28b47711ab002b3d12a0accc2b3b1220ad904bc8a8286d56256f07bac28e30a3941f7f079841bf107706fb428710a1a428610bb07fac1be706eac1be50a58c1aec751940b041a3c081de21390a9d1ff06a44e028b2002b3b1280acc48a15b41e3f0a0fc1ba906ba81ee90a3841bef0ab07284286706f942b391200ad882afe0accc29a706bb14c028b11a800aadb8402a3062b00062c7b6bf66c10018af42900a9c18aeed7f96b04027ceb7f96b04027a06d9c027a06da002794a1009dc1aad (cond (Nat.blt j 40) 0x44905841cfcc96420905b9c1966009fd40aa997901baa40187b0a8f82a2e12b17112407d804e8c1c2976063eee5b712c10ff0a20a30a4cfae7f12c100ea75404fb03a94c601a5b943a040279382aa05be0a2d02a360fc10292e4fd141bec06f9818b80aad261710ec10e8531804007cdc4c41d3f07df4283d136009d4a0a9f16e828b00f8073c01ba076007cd84c0032590c13f93f82e106cb04d84c9aeff7108241079f25cf10ac13bb36a0adb42ba90fb98c631a04ae00270142a775b506dec5883d41f310a4a44fc1ee50feba78043975c43b057dc3c41c35009b420a9d16c9ce01f2e0a58829b00a4e97b81bba07fa0fc429224f1009b02b620addc29eb07cb449c29610a2bd6c41d08104b02b029af0a4f41af9531640b041bec406cc28a200a6403041fbf07ee41fbd06bb81df90a0dc1a3606ba149c1c00149a428ac5ae07ca8490293e23e07d8830829ac0a4e97a81bea2630a2801fe207ee01d3e374064a88d048c1bbe015c57c41fe10ae005b099c28aa5ac06f070801af4068965d4c42411fd0099428a85aa06ff82b3b0adc02974005321604412416606bac18ad081a221fb0098c8e01f3c12a0aae02ab40a3b81f240fe0aab81c225ec0ab9828a40e70a90a7f81ae107ef02a828f206abcb0e30ff76db64d92b041c41d028a923e06ad801660a5c0025d4d412600a28d6942ab1 0x40641be71700a6954fc28f7201b6a07fa41fe107f8c5e43c0297176256007b94ca4293f0708c0602a780a5a828fe1c18360a98a5d7086c10c5ea59370ac107f8028620a5b94f405428fb101ea50a8dc50ac942a770a99c59029a153b0a9d4296706d982ba1402bbf0a29c287f0a1ec19346e617712c1d96fc4b041c230a5adebd4bc1c7b0a4cd9c80341e3c0a6885a81c221c28f8073a019310c2a280a7d01802be20a5a82a34539975c42b04c84287b17400e40b078e85a050a3d81ce60aee85c82b703ab0097321041fe70a9310804297c0779828ec07ca8297e06ff81ab60adf01f7207bb01e2a2f25352fe07cb90d4bb663194a81079dc2a2f00c1c1e360a6881eb80adb01ab416407c9820a98979cf99e802a22078a81e280ada01ea42ef0789828e60ff37d2ec00b0adb429a107addad82b6b06acc297f0a9dc1e7f07b8c1baf07fec1f650f90ff0a88429ed1696be06cec2b250aeec1c31070bc2a2d0a39c28e506cc82a690f507614a94293d0b412556b071f43b6dce0100ba732041de506ab4283b06bcb6d92b0458c016c16a063bc2873078e41c75068b01a760ab761006801f7a07dd828e45e107d819b81d7c0a4c80105ac01028400c2be40020af9400c2017149d804ca8970aaa579c1bad0a2f41f6313d3c5e0283b72600feba4041eaa42013876e0a507e901d66063f42868))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1072cc1ab40addc29350a28c1b600aabdff86c04ec48c2f0293b0b306da0498bc0007006d0a999062b0a1801bf407ca18e06b9f07b802a7206e842a3606b0afe81ea21ed182b3c072c9ba04a01b770a4d0b0a2f02aae071b81a75ebaf94b044e43cc1a3d068f03adc86016e362026d071a83e8296e1a2ebfda8a0769be52c1001ac91be0a984b62606fbc1ef907c8d8cc3d9a06df01982bf5529135101bfd0a5dc21ea06ec41a2d06ec0ba81c6f001a82a60298941bee07be0306ff029766320f552813400ba752057ec2839079ec79869d806de81902bf31fd0a2e428b506dfc1cb70f20719c1a370668d7f0ba09a17fc3d40068065182a3e2188c2838079e87958c02b3c0a5d81bec5c196e0a9f029327bcb5ca43a043e4df418601e6fd963190428b2dc6f94b07b2be52c16f45b50ee0018c1802c220a8e435fe06f9c1ef107bed8ac3b81c7f481b74065a42a29782bed160dc941090418340a2d19b81b68078b1eed4801b610a2904b0b841c6606e9c1ba80a5b81c6206fc81bf40a8f8292c060e41838005fc2a370aa8c29ed0a6b41bef0a9cc0325884156616f246c818bf2068c20a5e01981b807db0a6ac28b10aa9c28fb06fb428fd0a9fce06dc1a56610193efdc63290519428a8a85c63b05bd01da57666f807ba4070b06db570af981c320e3063f83a9c8601067a7b942a044e01ca2 (cond (Nat.blt j 43) 0x403658cc11b267c00d9213041c3566f072aee3258e8106facfdc49030a6c8fd48e0024d0a50adb41aff12b06acc2c291ff1fd0a9ec2c2f0b0ac1f6307bf45c079c4f8296f0a4fc1b2d07a845061b841e8078bc28ef7f506fa81de707cc41c637ac3e617c762070cc28e933a7283f1066acfd81eaf83a921a046f0fccd8ea3594a810aa942c31002a780c5f41c3c0082450a10a9dc1ef90a5ac5b07e47ec2b6906bec49dbd82a273fd12e1333f20669c1e7b07aac1ea50a7dc1f2d72c0aef4fbcfc002028060a9d81f3e13906ca01e7c1fa062a1e9c3fae8e0107cac4c029f53fb07aa45e818a3070ee96e5ce810020abac00c6ac00c6a400878800790740b08c6ec1a0197f061dc1baa0aa8c407ef41f3707bc41eef07bb41e711321330a58dfb46ac1b211ea1a912b070fc1e757a26fc07c97fb25ca417e80ec9858041e2107ca4d9d5f8007607306506e9c2a6c1b4598f98c47801cb212106fe81fb00adb871b92f00a6a065341600e1081b7512b12d0b807ff828a8274068d000750720710a9ad563d12006463007ebc61b806fe46ccbbc553313f07c8c2b690a68c197b0700affc6dc2be36ea2f4071c42975102aa90a4fdfa449dff7fb190a413640a6e8187d06da01c6e061a8296e00ec865040070901b690a6e06c41b61001c429a31bb0ada42b650a5fc186f0a9ec1ba2065dc2b3f 0x173e0739429fb0adb4194da01e029b317bb5ca73a0418750a3e81b6c06ec401cc40810b871080400e50690e206fd819eb0a0846f429af1f9064ee98f486c117b062c4f001ac1a819dce09072fc7f02a370aeac1b3d16900dc961041cfe0a7d1e0a0988819d01eec1a817d1a117f1ec0a3d0794036884c107abc1eb1641920b048814dd04281072fc2e94c2010b853080429e9524853a21b041cba1b4064c800635c1fff1f90ae8c1b3506ba46d01c657b92ccd46d81c790a8bc72829e707384307b946845da593486c11e4002e42d82bad066fc1bea0c1c3b5a606fe05ac18b2c64ed2b0451e20029731ec768dca6429045b40742d42c81ae3441ff91f37b3146c01c730a8a42b7d06cbc4ec187e0e30aee41a6b4bd67d07afc1c63062e418bd6a9168963d21b06d93b4ac11bd0029e8072c99b47c819bd0a1800642b42c42b7906cac4dcd07fd47bdebc187a06ec86a81c3b06afc7d08b028fb0a4842c3b078d48071bc2a250a6bc1bf607aec1df9066dc296f67966c0a7944f01bad181f3d072c419bc12f0adf47c41f3f0a3cc28f5070a8306fc16a418a7c86ed4b040070c7b27f52c15ffa7c942a0400a80a6e01c2006fc81cf007d9828ee0a5da58f50ac106290044e0a6482a82b7206c904c0607fb87a1ea018731ed0a3d01dec2250b0d02e068dc9c036588c106efcca1d98695cc428ed)) (cond (Nat.blt j 45) 0x1070ad1a01d2f003d860fa0a7901f720aaf02caa0abf02af00aed01bf90af902836079c07a41fb40a3b01c302f00a8b068c1cf22f8237070ae99364ac107c8c8f18e41c2907cac1b68070801d671f30042670030aeec0082bf8001f02bbd76a6a70713746c1cf1248e09c02c7f070e850a8841cf30829bf0a39c1faf17e07c9c1c3b068bdaa029612f46ab1a1003d01f03c1a0aef01b6e17a4c40a8801cfa0a6c05f81cf2202ca61692370a4f81e360a8e81be84818f206ea819fa0a89818ea34187a0c2926088a0196a07ad19e4ba818e1001e81dc30a7fdda19073bc726e0b1f41c3823606f0a0dc8c478c7d4adc1f25001e41e83c820a7f82bba06db05e060b29059c8d4293c078d1d9d8073b81b7606eecc3400f10780790ef0ed148d07f09c82bb906dac5dc2ca31667665c1ced0a9946d0f067dd0074b53901b486ac0add4187b0728c1ca10abb429bb0c7edbc018e82f80639c03650841079d000760770ed541ac2bb706da45d466aa071fc1ce90a7a42b730728429b9381d2b4e2061e42aeb0c8c87e89c02ca1164764073ac2a631b20a884c9721bb4ac12f5001d43b4b067cc2bb506d9c5cd3305e040adc41a499030a7e42001cc3a41874071f829b6001cc90670aecc1b6517144037259816a5241cf0073a029a6081df6187d000700710e93c2bb106d8c5bc8073bc29a51731c19ef (cond (Nat.blt j 46) 0x4296827912f178271002e82f1f0b91320617b22200acac8b81ce16fd074e429ef074b4898036e54c10b0b85fc03b6e9011ff00dba7305dedfb88d06c48888a879c1c3833023206bc01da00a5901b201742af27507d9002c30a7ac2001d3c140644bd86c2dc90a1ec307ce41a35071807847a4792e1710ec1068b41fec2aa1f20ac90297823813c2710b0981f01ae40170b512d6428f70b2e49bc2c7b075ac2c6d0aa8c9941bb507ee41834072edbd428270ac8c1f2f07ca41feb0739d1b91e48911f81f270b1a51f02ac2cbb0acbcfb02ce10ac4a64a901612c0adb82b660a1a01fe607e908887ec1fb20ac882aee26a0b09802ea1c016f32240b2ec1c2c00cb654041ea0072d02b2c071a830b1a01c3b06ec81f34070e81d6c070c4297a26d3a4072b08fc3b29ce0107407bbc9982869012507dddc5f901fe21bd070b882a726b0a5e000af1274c8ec9d09c82be10a7c4032e15410b08029f4064b81c250a1881fe007df87d41abc0abf0991ee42a3a34b0a8e01cb00709c03b2d881071943b2d4e0100fec950402e94c810c1c331b7070a372d90a412a02640a5c400fe0053214055981ee7066d829330a4bc292dba6e92b04296e072808ec9848ce99324ac1003e48183f08c030a7981f740abc82bb606fec2be60a0e01e721eb1f50a4b81cf406ae8bea1ee98e81070b01ba307c941b7f 0x400c40e600feb840400c2a300030660748c0081d2a0022400bc0bd0621381360bf2247b5230228223073908e861c8a42b2e0abe8e15c808c42ce807ab82c32074f02b3a1a30a7c878440b1d81c6906f812cc1f620da7538059dc1c3e075a48c44b81da512f07bcdcee90a8106ee81f68))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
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
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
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
