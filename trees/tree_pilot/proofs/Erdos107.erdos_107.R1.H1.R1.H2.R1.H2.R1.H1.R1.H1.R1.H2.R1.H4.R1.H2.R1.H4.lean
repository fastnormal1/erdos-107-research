import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x436e59601004e436a59601001f82ea196010000000bc10ba76580401350edc9480401330edc83804012e0a9653804012c0a9652804012d00fedc404012b00fedc204012900edcb604012700edcb404012500edca404012200ecba304012000dcba30400fe00dcba10400fd00edc940401c0372e54100500dcb910401403b2a541001b43d0032ea541001ac3c8032ea4c1003c403b72101003b8032ea1c1003b0032ea141003a8032ea0c100e00f9865040300366194100e00b97650403002a5d941001b802a1d941001b002a1d8410024800690750098765040094002061001941c40261d8c1001bc0261d5c1001b40261d541002bc03259481002b402e59401002ac02a59401002a4026194c100000023c100ba945040060009874704006d00d964504006b00d964304006900c964504006700c964304006500c964104006300a9641040061009764704010021d914100000003c1008764304008401906e00965440405c0259504100600987350404c02590cc100000007c1009872504038025909c100180025884c101e006321204070018c84010130043212040100259014100000037c1009640304024010c8081009009410104034f00621030402c014840c1009100108414100700000cf04010840c10040032103040000007f0400c840410000002bc1000009f040000005f04000013c1 0x11f5221987610904023afd9410904023822cd96410904023622ac9641090402341a598641090402321eb87641090401a398431090402229643109040232fe92109040230d98210904022eda7210904022cc97210904022a1e9987210904022822afd62109040226228ed62109040224226dc62109040222224f962109040220222e9621090401fe220d9621090401fc1fec9621090401fa1fc16598621090401f81fa1ab87621090401f698521090401f4e6521090401f2d6521090401f0c6521090401ee1e9fe421090401ec1e7fd421090401ea1e5ed421090401e81e3fc421090401e61e1dc421090401e41bff9421090401e21bde9421090401e01bbd9421090401be1b912b98421090401bc1b712a97421090401ba1b51a896421090401b81b316e65421090401b6dc321090401b498321090401b296321090401b065321090401aef4321090401ace4321090401aad4321090401a8c4321090401a694321090401aa0fedcb80401a80fedca80401a60fedc980401a40fedc880401a20edcb880401a00edca8804017e0edc98804017c0fedc7804017a0edcb780401780edca780401760edc9780401740edc8780401720fedc580401700edcb5804016e0edca5804016c0edc85804016a0edc6580401650fd96580401630ed96580401610ec965804013f0dc965804013d0eb965804013b) (cond (Nat.blt j 3) 0x4dc48590c28100db48550c28100ba7fb6ea64100dbb72ea1a4100db372e9da4100be3b6e1da4100bdb72e1da4100bd372a1da4100bc8d932ea1da4100bc0bf3fa61da4100bb8bebb661da4100bb0be37261da4100ba8bd89a72e61da4100ffeda9490402b1338dcba949040336dcba6490402fdfed96490402fbfec96490402f9fdc96490402f723bdcb9649040147c80107f000c7f40089a002f12a1328cba9649040326cba864904026edc976490402b0dc876490402aecb876490402acda876490402aa2b6f9876490402a82b4d9876490402a62b2c9876490402a6223dcb9549040089a002a326c2f3cba95490402abf9875490402a9d9875490402662eddcba9390402642ebcba94390402a3c9874390402b0fd964390402aeed964390402acdc964390402aa1eecb96439040225f986439040223d98643904026927598764390402739875439040271fd9872904026f987532904022c2b3dcba90904026bdc9870904023d269f98760904023b267d987609040239265c9876090402222a9cba94090402a7cba640904026efe9640904026cfd9640904026aed96409040268dc964090402661aacb964090401e1d9864090401bfc98640904022523198764090401ee275cba9309040273cba430904022b9874309040238f964309040236d964309040234c9643090401af9864309040236 (cond (Nat.blt j 4) 0x404a8bac963a040434876a93b04017d87a963a04017b85a963a04042e43a876943b040438875943b04047ccbad62b04047acbad42b040432987d42b04016c653d42b040276a7d862a040274a5d862a0402b2cbd642a04046eba8c62b040426987c62b040424987c42b040422987c32b040466bac962a040266a7c862a0402a4a5c642a04026253b862a04013685a972a04013587a962a04013385a962a04013175a962a04012f83a962a04012d73a962a04012b53a962a04023273a862a04023053a862a04026a75a842a04026853a842a04026a87a642a04026875a642a04026683a642a0403bc875962b0403ba875942b0403b8873942b0403b6875932b0403b4879432a04023a758642a040238738642a040236538642a040234537642a0403aa875941b0400e5526431a04037a876a90b0403b9861a90b0403bd641a90b0403e1721a90b0403bf3e1621a90b0403bd521a90b0403bb3b6421a90b0403b921a640a040322863940b0403b5821940b0403b33b5621940b0402fc864930b0403af821930b0403ad721930b0403ab3ad621930b0403a93a4421930b0403a73a9621910b0403a5218640a0403a3218430a0403a1321760b04037f321740b04037d217640a04037b217630a040379217430a040072532640b040375071521640b040373321640b04037106d521630b04036f 0x1013b7b2bf66c1014d7aebf66c1014cd6eb2ebf66c1014c6ebfb6681014bd6db2ebb66c1016d54b6ebb72681016cb2eba62c1016c6ebb72281016bb2eb662c1014eae1fb5ac1014e2e1fa5ac1014daa1fa5ac10169ee7b71a8101696a3b71a810168e9fb71a81016854ba1fb71a81014b14e261f71ac1015f32eb65ac1014a321f65ac10149ae1f65ac101492a1f65ac1015d2ea325ac1015cae9f25ac1013fae1f25ac1013f2a1f25ac1015aaa3e59681015a36fa596810159ae3a596810159b2eb596c1013fa61f596c1015832f659681014fb23659681014f2e3659681014eaa3659681014e31f659681014dadf659681014d29f659681014ca1f659681014caea3196c1014c2e9f196c1013a261f196c1014b2eb25d681014a14aaeb2596810149ae325968101492a32596810148adf259681014829f259681013fa1f259681013f2a2e59681013ea9ee59681013e21ee59681013d87c61ea59681012ff65bf92c1012f725bf52c1010e261bf52c1012e765bf12c1012df65bb52c1012d725bb52c1012cf65ba52c1013a6e7b712810139ea3b71281012b6e5b712c1011c21db652c101382e9b252c1011b21daa52c1011da61fd0ec10108261bd0ec10128659370ec1011c261f50ec1012d2e9f18ec1012cae9718ec1010a52c2ea710ec100eeee5f10ec10119a61f10ec1012aae9710ec1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x72a365ac13c1843f2d4601cb7d96b072e365ac100b7512042dd90a010b86428046a832a1d601cbda87a049daa1b652c142000ce8cf0ba83fb6e2010fedb78043fb6d6014b8642acc842cd4a168cbd4ca4ccd7f0c5bd06837c1733d0d8bb51c83f2dd6010683c02e9d481b75d42b06df66168135d6a50e810875218045843f2e1e015d82200ba85380614e50ac1075321804afd298d380b5d962a043cc32d4860100ca4cad7b8ae52a8b07d2f30a54fa5752e72fb5af68db85950a0afd191bed9430905b0a9432805b00d4325048c07e1b0ba7538045c47ccab48f5b2e70fcb85806e1750ec1085321804ad11ec2a58ca01d96e43b0404682fd2ff4a03762654fd2d760d1b9cbda62a04398b80b4250b8742805188800eda950403b699412e53a43fa0772ab34ecb8d65b04e0b852180488c7a4eeda8749072f6a168100bd91dd3d0e0be0fecb28046bc036591c14393fb0fecb8804ad4c0feda78043fb6a20120aecde803b6594106c2a03ef00d6525072df596c10b75218047dc2ea1d6012f81ba2740b8721804032043546b4e80fecb58042c4fc0b0fecb78051b43fb6620164bdc3ee996010fba2180429d90a012b82a223000fba74043ee9ca0136d3b9b7c962a043edc8601012f5190aac3fb2620143f16e1a23f90fc0179b2ffb6a81014f7aebfa6c1014ef6ebfa6c1014e57832ebfa6c1 0x112f3a51373ad3b730321486010fc521804b8616e58a8100fcb54043b03f6e16011202222a43760780ec28cf90ec04785205385e12c03b6e9415350b612837e1305a542b2fa3a65634bb4b91621a4174da8e96b043f6d4a0100ba52004be431d4860175ba62a043f6dd601db7e96b0432dd860106e0711f8013d94b02b43fcdd449d5f17dd088bc4df41d41d01cc1983bc94b24b017d17313d139da7e96b04914ce82f82847b5da72a0769ba52c12ec4eb0be2b287a942a042f004f13fd13414ba05b8bb10e7b6990241067b5da62a0418c1ec51004ee06c06d5243fa145d44c41e02e990a013322e4435527641a0418c32dd4a017c037f3a16838c3a43bc1a01a54802843ccda43ed5c17accf4dc50a02c0f906fc6ec6cccbd1f8cd4f4ba4b60b10794350f90ac116207f0ba5218041f769790ac132e182c0b2a426ecb7e43b042c01dc2dcc86011e6327640a049bcc84ac42d4c820141148032763c064b75d43b041981a86a09b8c902ea1ce01b7da53a042dcc820127f00dd01d0398fed3ccd90d0bc3b73281b2fe94309041ac3846952a00390c9410710703223200b468ce83b15856f0cb8032dd5010a30cb7538049d828e1ea50e811b90873218054dd902812f32610cb5308042e9c8601b5da73a0769f90ac1001a02e8246d3ef3404b034e4e60670b932f0e15363374e852813713112d) (cond (Nat.blt j 8) 0x47cd4a04945dcfb45fd7d0da4ffd2d818018c38c307406a33585ba62a04a2c68800a115c188c478c7015ad68d8b16850d19ec3fad960107500edb67053f4e1661201723e817a5ef3fa4755a55ad286b07b87a06b81f4d8084b16d28de0be141f94a1906816032e14a0122c1be0feb87804006b0613220630cb8758043fae1601178015e03e45acf845ccfa4e9c1a0bfc4b098cb94dfc321c860100fd55e1884513d57a62700fdb95044981a81855d43d85a0ef85c1795980ec8f996b51f50e48d08a0e90ea82914ac3b8b1c4a0bf0b984a43c09802a0cb0df02a4314c86010ab2e90adc5da73a0403f15721231b527f0670f31653bb16d5e263d3af3e33ed74967747a4362313a13a70ea0eb21af3b658c6410c490be0b884943b08f0af8ca0de04983bcec216e58e8168056f1b20726b35715fa0646c3c0588ee05a96fd8e8eb0f80fa90895f470ba2198c2f42f88807f81e8be838831cc86010e02e50bfc7da53a04af01c43d148c3cc03fa51410bc13500fb11ccdf158c3a83ac05343e97d5a83ac4f4ecc5956e8f94ff51815c15e05dc6e45e41a0cacc00b975005d6e58a8163c60321d4a014f56e04f73761f60ba852806192a42c10fdb87806146a42c10b86418076e3996c10cb8518041fc05615ea50b53f43544336e3266402e948813005275631a656b1ac575c5d962a054f068d10bd (cond (Nat.blt j 9) 0x47890e07a98fd394d0ab1fc0ed5f167a0e40bb0ea5215fd23e3b46273a610773707c00a63250717698e81016e031d50a014bb37c758643a042e87421016c56cd7bc7e17a52fc7d839cea874fb327641a04321cca011681ba4301e26370a30a61260c8742804ead0dd2885e81b61d2a4ec10f81d78c1bca3f0643a90b0405ad5e91f222c5f12325e31f0505919a86a17959b82e02bc6d90b06f98cd2e4ea10d11fcfc81b02cc2a5ca559d5942d01854d48882c0036e14010fed85804a1750c8753804aacddcf9c1a82e61ee98a81483ae1d601eb8f96b043fc8241d90ca0110fb56e82e18ca0186a943a0405b94af13a1ac4221b46293785f1723066209015f96e12b84e46ad0846cd8a0ddc2ea10a014735ef2683603680fb2a192a4ec10e8d86e94b04fa92a4b8210ea42c1758432a056c5bf41800218c541c5d863a04057a5b263b0a507c5b01311a33f91ab6204636aa4a63755be45252e7c5dd06f65365345221bd1ff07d0ae34efc280284718984ce4021d49413600f300e9425055b94a2a1ba52c11c3faa1e011c8015d4b52f5ab5311b84a13705b11f420ee81c494c6a96e47e81ec1f03fadd6010a81b962943d6a42c1fcc5286403f72d8112a17c3f21a43fa13d409d06a83a8ec32ffaa2810e64832dc86010a0b7ea62a0559ba9be52c1015b96911e8452a1b10a23655aa1b31ed5b2 0x51fcfdc88cc8401d484810a8721805d9078154429d486014e22606ee0edb98804b9ceac1998a98a09dccc4c95ad8be4bdccb492216e50a81ebfd98a0490139d7bcf801d0ba1c99db92d0188037251c14e100ec984041858943b214e012bd2bf0a85218043fae9e01b85c42b043ae14e01ebfdc8a07aff26281c85d42b04bd17dc006c4b32315e423306b4a953036fbaec98a057dcbe8af0b885807d697258a812270eca5380400684f04b80a95218052b88b1cf97f56fdb00ba872042ea1c2011621a822c3d4bcf88e99013d1be00852120502b70ba8218052b8c142e803fb2d01221ebfdcaa052a8f6e65af5f2a358ac100fb8ed95a0441f22ed5ea1a54f50ac1b7c953a0407384a42ae3b256815e4c95d42b040612a11fc7f43b2e1e012aa7341fe00dc967077194ca416371bf1adfd6532904ce403f659415bd1f2ec6fd4b042a6e3b196810106f87275e676e009432504cb05d05cd69dda40258c9414751f32b1526143aea1e0112a1701f43aa5291252a2b7c963a043b2a1e011b51e800a47a5285a23736f27215e016e4715622a70a85308043aa14e01114918989d54ab7194c2410a86418047f405e127622c0eba538042a190a01baed98a0548801741e6095e468c1f95c404705f21731e543b1ed6624e85f8620261221402b8400c75340431d4ca0145790a8428c3ece8c05b95ef170)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x51a0ad01c5ad4188ad82e99841a9907507333a074282e4536219e7c3b95ee61750ec1d985439041d50ca016b8014f9f9979d68d3b93c88f01a81ad1b1adc053b0ea53a57253d06c7b26b00a953280402614dc16aa0ba8328054b8ab0da9a2ae0b263906263f460441b4cc802ea1c010b026b060e1bf8ce4cfccf48fdba89c0c4e92370c19dab9acb65bd0ec138a882ec00e453372652b23a3deed9eb650c4241fec9439044da86439055d52c89f81fc2dea3250a81013982190c601fd943090772a192412790b2019cc3dd8cd6fd6cc9e02c6a3258a81dca8439072a350ec10764ab6a45e60ef0149c2dd4994a19d4ce93f88b43b6a1e012403b6e80100dba87049ed667a27977c6384b56342ebb87d65b056dd6bc2c81f4c985802e150a010b85328076a150e41a85d43b052e19ed6f439804ff3317760a2118d12bd8b8becbdc02a148816ab0eba528056a0bf404fb32e07f623424359c401d4c8010a8732805dc48b8d3826a752c3bc37866967736c0e0014c13e4188026149c15ff0725f900c652504eccbbd410eecbf43ae886016a700a8212049c57a804f677e57f53b4a64aa1f4dc943090725b50ec1859432a059b0007f4ef4e62645f73f87766353227677bd07137c1e41e33e80704a0148903118501f0bc0267d06a241ad3a0ba9e38007e4bd4ee5f67756347bc07037b1e33e706f 0x1061e46881b0e4bfb6a12414fc3082ea3bc7673642762350cb842807fb699241b8da62a0432e08601528534fed930906e1364ec101bf01c1dd1ef4190ee5d98de432150a0106095af559836a14a01854a93b0405a913a6f6feda909059945a3b6be5ac10da64280401365a50dde0ee41d85cc287fb6a4e4101bc1bc84d0199da9ecda3a51d5b5fa4bf4c84cede9dcd84c883ab497d90061e49062a01950c4a2cc67408ae54f538599806ef6f113315ddc195da5ec993a4195b0bf1e9877e83207353aa3c806443024a3ae73b7e44115bd48ce84c52885dd2c83b69d60167e708ee9db652c1438168864d93b0406e96ed12f6eb2c18740628c185d95eb953a000fed950559cbdde843b6e96017e22fa72f3a4005432005d429fed943906ea3652c10a84328059a4eb02a1d0a01331ba7d94b04ad429d0c6015e663052d01b8db84495773b7a42ce81cb5ed80372a0417b92f172637b0b75428056b7b6be62c13291203733694875e846f00b7534043b694e010fd1f846b0eda73804d909b0ca2ebb61e812acfed8649058850993f87c806786b80fc39cc9dec037258c17e572d66d00c6420040310c9413e47ae2e66fb370242a4c8601fed9329041831008632504bf43d1c88dc5bf88ec2d4c86013f2b5c863a0403650d41c86d94b0405616b76e10b7532804fb400ef53f5606ad3727b7667536) (cond (Nat.blt j 13) 0x1060dc1b10d41b56fc1b9fd8fbd12c38c988c072343b218a015b426b4f485a942a05c99d99d90f8524c27976784ed51054a80cdcbe90a4faded000e37e7060c02dc7c43210ca0128cd7b23e52c1cb8e94b05094ce005fc7651ad72907a1e90605b4430743e01d47b02fdf8c182c0b34287b500dca8604036a50c1060b818d0b01916d8195fb4187323872b608b86d94b048e329b652c10670cb86280443541e80b8432804cb32e3652c13fd7a8017d06950a03c01c9f9c02a190c1062061b08c5c90b9c1b14ed4fc2d9ee818230aa3ff7ac0a1756bd9a8ba12fdcd83b6d4e01a86f94b07b6be52c126fedfa87a04ba03b5d4e013b875da42a05e80c8edf2a1681017ac5f0ffc39c1914cc18b61a10697befeda9190418b7863a91b0556e64d694afc299d6e18e81b5ca63a043b6dd6017a3b7da62a04ab078807655781ae1ad005d1cc0183c0612216f42b71c299ea9fcdfdcc3f53f7355fce2710628c1e8aa13dc517d4fb2f92b93eb764736776b8d943a04a9032e0ca010043f4789b818a07b30a33b02a82b40864328045e53dcad5d81ccaa3650e810a9017d5ca85b8fc5b2418a10a07a47ed074060d994f1143b6996010b83ac1fa6ed2f23e476f36c23da64d93b04d539533a8d942a044a405b972672216a553b49f81f1e81fa5fb4036e58c13ea3ec5836ea1e015730edb878042ea1ca01 (cond (Nat.blt j 14) 0x405a24fc36c1a66f35fc5e0019cc18887b67ec40762337108e99f42748680077d6721ff6223700076320058d4c3e517e119858fdfe03b6a1601428a87d43b0450064b801c1fa00a87500497e57e9064edbf5badc060bcef9cc489036302fe1870b873280473bf4236f401937d58ff896f3019a585f95ef36708df1517b3fd204b001f562c2e000ba852043aea160137a26f3ba3f417363a3fe3b80ecb85804076d1f17e14ec7bd7b9062b0b00a862404f00dc9860445f218193100a83200517b00ed98380407681ec0da8628046112b02e83a801ea5ed7ae064b1b992f4d0eba328047a0076463b1e80ba862804ce02a18ca010a7632804594fb83ae9d6011e362b1d69d68e9f658a815be2ec01ac129d6dc4e800ddfc21d50a01006fc18a74620f17f5060f818620e507743a4607e73fa0ac060841e01e97a818f207915dd7fb6502410b4539064816855fd4fd2ed6fee3658a8117b27536207da8d962a053f50cc49cbfdef97f4c80bb4c841a0062a62b0ed7f1060e83850d9f8cfd9106e3c806c11e85eac3214ca0185a943a0406271b877443b0a52b5154f41ac784bb0c0681230a05730ea7ee060dc183b0704390715e30723f50be4337e03f32fd2b0853a42b06df214e810cb853805edcb98062376c7301b4202847c019d6ed0dc1903fc1f07cd5ad5bc399fa818330ba42f7bc24a 0x1135063e1b88c0c07fe0a32ab6a37a401c99bb81839060ec3849fcfd04cc59d8e85ac5a48064e8ab54f0ad8ab802990cc12bb67bfeda4390436190a0142387da42a056e83b61d6017eeed8f96b0406ff0ba278060d04b0eb44ca8da6b045d89d5bd9cccab802760b8060f8186653537b1750da8758040066c068298f646c10fc001934060b82d09c00366114106499bc81a9fa4ffd7e82861f258a8147917c066a83b21d601378262c86ed4b05696d7258e810eca75804fd7b2be62c100294c8601175532b5c873a043fae96011fa1f94eec87d42b05fc00061ac18630d7b8267c241cc197f3b523853e00299a1e94f95757f400295ad43a1d4e010a97538050f0e7b301acd98c182c3b11e001b983ae9960173273a5b346707b01ac1ab818a4061dd090193c7b70eba828041a83faea20100a96240402a6080157a09efd8e8186b7372018753406aa07a7f4060d9ca18b42a5cca016ba061f81936060f4de03a14860100e8754050c1e9c4f25d718ac1189ac4f1ff14843ae5d6011ff7190241dc6f43b058d26318ca81001876064b9ba7f7190e41061abaff72681001b98b4ec83aa1d601090c9a8108819320bc77d6246e31b0060a54e807e622a00643200489c19090ff09b0c06a96e623f001a4183d77f00a8754046d0eb0fcc18322250ed98580468ed7258a814750eb52180403ae9501))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x43c8192101d804c8bc018be0818e0062d81850c0376f5ad06007c1bf1ef001929063b42cc18295be72607026701cf84c0bb818be062d1f42e101e961bd00da870047b01e0361cca017b86e10018a773b12d2eb062ec18b1710aca53c00ba750051e13cc36e9d6016f41730ba532804fec18b43ed4f52818e4063f88ca5d43b0418f700ca850044b88d94e418e07ae3f66756bb0cb732806df650e8112706899a9daf6df658a8132f01ef828c0731061ecb85cc0f9818a74e220bb8bb46a61d2a42c16b700afc18ab0629c18377f77260604a40e83450deed3b13a818bb43eca7d43b051ec1cc06b607e3e64e8a7c962a050ec1c51e4072e7b31f76be42c012fd3d42f848448800fb2b9061d519c18a9062950fc2a1d4a010b30f74a5064b4700edba204ad9289bf82e2e9f65ac1ba8d96b069f650e812b20ba732805fbcaf800ef0744bb07301c843cc18a1061dc21d4ca013f05ab061f1ed1ccdcc55b5acc18ae4360ec0714b71a00e9003c4abdfb500b83c0369914116c72d0db875807b6fe62c17b06ad00b875405091cb818a976b6b20cfd8722a0edba680559402a97696b072a72c7ad065ec036a50417387b022985a432a04032614810a20aa062d9bb52ac1ec00e72a57b9066a9d95ab1ebc29d0ca0172706289ea1a95c95584fbc02a1d48107d17917217317d0ba76180407282a1 (cond (Nat.blt j 17) 0x11e47261ee1fa005e85e11e42e9d4a017600c0336176178064c067e4062b9df5fa93ed2d53cc3ad9e5d52a4ec147673e00cd018ee065a91907d432dd0a01b74d93b040063b5fe4183f3605304210018ea11e3677ea062a9fa0186087b962a0419b00f3064a5d988a0ad32e1d0e4172b0018e76cd9128827e5060f419ac064ac19637bf5f072a063b52d1980006398cb05b818e86801d0c8011340ab07f342841a7d362061b52e448c19f557c534064f521418a3061fdbd81961066f87d07b028319364ec11bf1fe3fa67fba6d93b047e1230ff928998a1698ca81064d84b14b50f50d8c98183a1f972562f4310018e377a063845a4c9ddd8907d47c069e5533e061a544720ff478068f453f2212b8182d1f30094303040258c0c16ee72272ada87439051f44a19840776165062fcc8d2c54b199858110fb4740096327041a383390ae4a85294ed32019ef9bec3dc8850ac7c69f650a810018ba1620b87528041d51d0cb44527431a045b51dc013f062e52ad498b3344a30d490fb8bec18390018b647132a3e74a36f9060a878d4844800062d44f418b72fb0ba74280480a64a05212f80f17b6060b1afc3b650a011f81ba1e8a74d93b069f64ca816f44200047b60680a643280400819f57a47370689418ee32b76f0660018e114201d8510c5a1f91cd41a346b5063b1bcd5951ad8ce17258a81 0x1b8ed97a052b0ff729f58ac136201fcc5853bae9fb5ac1baed97a0418ef975d62b040064e419355c197f063d5b80b6bc0e87218055dc18eeb75c62b0419755225a67b23b70603b20a906ad4db92b86a43aea0e011601366736bf7e54ea0b8321805c883add4e01b8c753a07aff71e81eb7fd6b071d758ac1063880064bdec8dcc6d583aa0a106ab418eb3667ba067a0be8196d065fd4853e42a1d4e012f76fb12a27e12624dc46bc33a7b87c42b0418c192162801ebc18e800eb98404467e063855a15903a9c8601a7b962a04006a9818e433f2781200698c1922065a8cddedc18be1048d8cdba429cc8601006b159d9b418bc063d818f467900c632506e1f18ac15f75ef63137d2fe2fb12200d9c6a4192330df81d51e93d419e87767a421de80372e1410b87538053b02062f5eb1a91aa14a91e93ac6894c9dc8bed9a0d8c18f1063bd7d03d17b8006480698d9019bf76f77700b8752047b4182b6fa067e11cd5894c0ebc3b2dd6014324e81ed567220cbeda8a040063f0d806881a7a060a1bdcd9419bb76b4733b91158d1c14fc3b6e160142285ba63a051892b9b9c0063e4cf5fac9993addb1ea818b57a471a814892a85b1b98f812b40063e11bd3a80190c941069e4f3159959019354647e92c40818b3182800063d8ce818226f1066d5d941a6b065c11a94e48c0e990a8ff4792df650a81)) (cond (Nat.blt j 19) 0x122c25f941b2c57a5f75f5069e419e60f3327067a01a67062d0187a6e17f77a17e700ba722040258c0410edb728045060c018e15ae5685a60eca72807729d5241dca7439042c1f8c29c18f40f43fd0019a1066fc18ad093e13d57918a02c92d52ddf88298fd03ccff0006680898f913dc2a4fec3c905250e61031464ea2d8d57bc19be068fc18ac7ef77d1c808193c4f46274b600197f2253e33c394a5ee066f41a3e7ee0a83fa0f1524005321204021d4881008532504021d4d814e56300629dde1cee94a810edb73805ef93c15adc902062d53b43ed0a403bc00fed930445a0007f13edeec18b8067d83a1d4a015b41227f006ad818b51a85a01ad17f0178d7854dd3855d43f43b29ce0100ed81a357fd2bc5ef5e1066c00065c419313b51f707a3ec0e306bbcb8158c1bc1a2a0678419af2819eb068d0aec1a7f6265e05be0679caa41c54f0192773e00c962604b80b845a0037218413a60649de89dd84effb6442411f5139084fc5538130107bc0060e0ec4182026587da62a049e1d9c0065ac3ed5e8eb4af80a87c92b05c8019a92250019683ac0660669819b80713e30ba06b994e819247f36ef37f69bada8d4cd14b25b75a76f3063f819105737f731cd4ae13f2d729ce81b85c63b042063e818f857937842456901fec19655700a972180403590801c97d62b06d725ce81973d42b046 (cond (Nat.blt j 20) 0x402195b400a59df4028700dc64704025b1620082780f200727746a0062761aa00640ff80150c81879004066a400c1b290034c18aa0041400c1a27002068e002cf26d061b97e1ba16c401c8066989389b10a8d33067b4ff069801a7f068d81a242fe07567d1355a306d90cd441b65b032909fb49b5b8cc846c41ab532e33973333732b33677b00d18726b210a4cbc1a2367c5a20c6d4ca01a3f068d41d04d01b6367a4fe3fca5d962a046f0ca4cd1dc402d09db9018a4063e418687ea22b76800328187d0032675660050688801418240060628401418a20040628c00c192300206c940066e4197923f06290ff4186c5ab6819697f606cfc1b64301a3766e483fc2e43c402e1c8811be7a506cd8c00b732504c9cc98021cc94100b8736042846068bc8f01a05069b81a252ed3261b206b5fa57f06989898032a0c81067d1dbf29f65ac126f83ca72a0468deacaa8af80237066c4206aa84291b927ee062f54997894a41a374a300fd08d819b00c916a0e80b077d4d5b59953a4c801b2e45fb4196c060ec18ec3e73ab7355b91a8068895f41a205b10eca8580418285795e00608018f33f10019ae3dfac18f0068b81a3006aa56801aef065b038c18ee6401cc8481069c019f75b87340689c6bc193b22e063a5de8025cc94146e1a8a5b973a043f6e96011a8ba7dc6b047846f00066a019a63ec 0x100311b59d4e58ac10034c88400c18dadc0089738003064581a906d94851819c88099518cfe0991ebc18bfb5c872a043e800818418af0136030616b4260262261002249fc00818504600032a25e60040cd9c0118005067b40181b7a)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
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
