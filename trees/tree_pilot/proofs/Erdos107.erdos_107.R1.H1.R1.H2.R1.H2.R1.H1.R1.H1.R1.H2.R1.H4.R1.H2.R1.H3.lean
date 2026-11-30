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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,false)],[(1129,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43b659201003ac36a59201002b42ea19201004dc2a595201003a82a614e01004cc2a594e01003842a590e0101407654380401300edca2804012e0edc5280400be0a984280400b70a964280401250965428040201d950a01004842594ca01001d81d90ca010000000bc107654180400fd00edcb40400fb00edcb20400f800ecba10400f600dcba50400f400dcba30400f200dcba10400f100edc940402c03b2a54100900dca9504006300eba9504006100dba910407c398032ea54101d0e400cba930400e200cba870400e000cba850400be00cba730405402ea594101300ba9630402c02a6184100c00a976104007700b876304007500a87610400d10026000710640098765040097001b81840261d8c100000023c100ba953040700261d5c101a00987550400a000a965404007e0098653040500261d1c101200987450402002a59101006009864304010025d90c100000037c100965400401002a60c810000000fc100a9822040000001f040261c94101f00742130407401d0844100188018c848101900432120405c010c840100000003c100876030402c0258814100900762010402c010c808100b00431070403c01c8404100d3c0188414100b34018840c1009100108414100700000cf04010840c10040032103040000007f0400c840410000002bc1000009f040000005f04000013c1 0x1db8760904022ccb8760904022ada87609040228ca876090402261f9f9876090402241f7d9876090402221f5c98760904023dcba6409040176cb963090401fc1ef9876309040228fed6109040226ed96109040224dc96109040226231cba4109040224fd64109040222dc64109040220dc541090401fe985410904017a9863109040220d9721090401fe1b998721090401fc1fefd621090401fa1fced621090401f81fadc621090401f61f8d9621090401f41f6c9621090401f21f4a9621090401f01f216898621090401ee1f01b687621090401ec1e7dc421090401ea1e5da421090401e81e3ca421090401e61e198421090401e41bf97421090401e21bd87421090401e01bbf6421090401be1b9e6421090401bc1b7d6421090401ba1b5c6421090401b81b3f5421090401b61b1d5421090401b41afc5421090401b21ad65421090401b0f6321090401aed6321090401ac65321090401aaf4321090401a8d4321090401a664321090401a454321090401a80fedcb80401a60fedca80401a40fedc880401a20edcb880401a00edca8804017e0edc98804017c0fedc7804017a0edcb780401780edca780401760edc9780401740edc8780401720fedc580401700edcb5804016e0edca5804016c0edc95804016a0edc8580401680edc7580401660edc6580401640edca480401620edc6480400ed) (cond (Nat.blt j 3) 0x4032d875960b04032b873960b040329872960b040327871960b040364741960b040362541960b040366821960b040364721960b040362521960b04036033b421960b04036133e219650a0402ef2f7879640a0402f5879630a040338521860b040336331421860b040334321860b0402a8332218650a040330218740a0402a532e218640a04032c218540a04032a218630a040328218430a040320541760b040324521760b0403222fd421760b040320321760b0402fe2f9421730b0402762fc217640a0402fa217540a0402f8217630a0402f6217430a0402f42ef421650b0402f2521640b0402f0321640b0402ee2e9421630b0402ec321540b0402ea2e5421530b0402e8215430a040264fedba99040262feba9690402602e7ecba96904023e2e5dcba9690402e3dcba769040237fed9769040235fec97690402332362bdcba976904027efdc876904027cfeb876904027adcb8769040278eda87690402762b3cba8769040274267fd98769040272265ed98769040270263dc9876904026e2611e6cb987690402a9cba875904023ddc987490401fe2a5cba95490402a3cba75490401bccb975490401f8feba9390401f627dcba96390401b6cb974390401f2feba9090401f0277dcba9090401ee275cba9609040273cba8609040271cba76090401e5fd976090401e3dc9760904022e (cond (Nat.blt j 4) 0x1012a69f2596810129e1ea59681010f661fd92c1012972eb592c1010e661f592c1010bf2f659281010b6eb659281010aee3659281010a6a36592810109edf659281010969f6592810108ed7659281010869765928100fa91c6ea7192c1011beea3192c1011b6e9f192c100e9ae5f192c100ffe61f192c10119ee97192c100e82e5f152c100fc518eeb25928100fbe9f25928100fb6d725928100fae9725928100eb50eeeb219281010e6eb19528100f9616e5928100f8dd6e5928100f861ea5928100efe16a5928100ef5d6a5928100eecf8e1d6592c1010a4f861e595281010a6e9f18ec10109ee9718ec100d82e5f10ec10108eeb25ce8101086eb190e8100ed61d658ec100ece1d258ec100fe4ec61e594e8100fddd2594e8100e94eb61e590e8100e8e16590e8100e85d6590e8100da8fc6ea718ac100fbeea318ac100fb6e9f18ac100c9ae5f18ac100dfe61f18ac100f9eeb21ca8100f96eb250a8100f8eeb210a8100f86eb190a810048e16a5ca81007a54ea18a8100dc61ce58ac100eddce594a8100d94db61e590a8100d8e16590a8100d85d6590a8100cfe0e590a8100cf5ce590a8100bfd4e190a8100c814dd90a8100cde1659068100bf0c9d9068100ded09d8c68100d9a1daa42c100dd9506a42c100de8dd5086a42c100dc10aa5828100dd886a5828100dd0869d4281 0x10fcb87806e1758ec1b85d64b04cdae1f596c10854328049e021d50a013f30a97428045b8214c8601d97e64b042e9d4e01753962b06e365d68100fc0c807e0ac91b8ed83c980682a400ba422043f2d0a010f45cb981bb2f6612813a90ba84280612a58e8148dcd558ddd0e4035951413ba43e2bacb8d65b072e3592c1cb8d63b042e150a010b84328044ecf842ea14e010b83218060ea58a81203f2d4e01b53d62b06d76a0e810753218045982ea1d6012fd13123d0b874280403bb27d4393a10fed64804d88ba87882f03ee90a01449b7b658c2410a96328040358c9413622aecbd985a072d758ec1853962b042d4c8601014df2ffb6a81011cbb2bf66c1012b3aebf66c1012a94c72ebf66c1012a2ebfb6681012994b72ebb66c1014b1292ebb72681014aaebb722810149f2eb662c10149aebb71e8101492e3b71e81011eaea7b5ac10138ae1fb5ac1013fae7b71a81013f2a3b71a81013e92f21fb71a81011c2ea771ac1012e321f65ac1012dae1f65ac1013c6ea325ac1013bee9f25ac1012c2e1f25ac1012baa1f25ac1011fe61fd96c10139f2eb596c10138f2f65968101386e3659681012ff1f659681010e12feea7196c1012f6ea3196c1012eee9f196c1011be61f196c1012deeb261681012d6eb25d681012ceeb21d681012bd2c6eb259681012b6e3259681012aedf259681))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x50f53ad0cc2904b41bcdf49d45bc2d4394c842d81c10c51bd488800edba505a3640ec4e04781e616a1f4281911a08e02bc31cc8601771f694e81011a4de49c4cad39d0bc5ac2c4384d843a52dd0e42804a41ac9bd1b51d44bc3ec31d506011e20ac26c1bc2e80c874280404663763284b44364e442c07d12606826c0670c5e04a032d5060101190dd09b0c993890a85982b02f0cf03912c90d01ec490198be12e0fc02b419d13c30a81be1ec0754328042990fc046237226a3244e04281640aa0ba3b44b00791223ee3cd0ba5328054ea586812f40a985a963a05e0af0603370bf4ab5343234234b32631b387a963a04cc0afb2f6a16816432d4c60174a963a059087432806d769ce8143573a962a0421cc8601010d8d988f8be12d0ff04e01f82b8cb82d82914e41e88e86a8ad94e1d0a81010d0bd92890912c8fe81ac3d1636423c13607c0ac2e807d5ce98f80fe130a4da5e64b0530fedb78043fb6ce013290b147d5262f52374a506e1a70b8541805942c714ea58a81b7da53a072f694e810b732180432cc86011f7b3da52a042ea1ce0152a961a048b049821d486012a775a962a042e9d0a01b8da75a0769f992c100bb03fb6e2010fedb5805080cc08a0b891f8f984881a01e0be02811b13d4b911b8fc170e00ba54280510663a72b33e347348494eac1a01a552a58e810693c3f2e1601 (cond (Nat.blt j 7) 0x47d46ccedcbecbdd4ee90a810f40ba7528043fcdb43b6d4e01ca5d64b04db43f83b294e0108ed061c8802a801670ed9758043fb2e201d97f64b044f000783af067068cbd975a04ca832d48601b5d942a0400745334b51205634abc75d64b054c16e48f12b14a929ae325d6811bbb8ca75a065d7592c10f000dc9610530eeb8c753a055baed97a043f1c743f4c81d52582c10eda83804cc935003a506a52f4b707e0a55394a35214650064321040318c94122d5255ae47b47f5230e50a532180449c1e88e002ea14010dba858043aea16013711310edb85804eb8180cd02fc3e401d0c941c97d64b04599b35d2d3aad725ce8156d7260e81973d62b0403729c41009832706e3b65e81feda7690492992ed2e7a8d942a042ea086010170ed13c52646a36c3780a400ecb8204484518ba4720be490150eb13a524468feba7690428484bd3750ecb858043fbb67d92c1fed960904b91d2a58281b8d942a04bc832e0860101181192d729ce81b5c743a0729f592c1dc7f64b07aff72a8101080ff848003f659410feb858043a80109e4ed7fb6a42410eda8580404a84764744725273a233427a4f04e64e04384363264620a91741320ba0740ea27836a0f24be567336347282ecff8607c0b61ea2761e654bc81b98070672369d68146d0c8541805a1e6642b71769ce8168314c86010053f946d32f4bb 0x46d82ea1ca011690ba8748043b6e1e012e96aa4f367a514ad51a40eb7218072a3592c10eca8780500cf1cd4f81a522e254ee10a8112707c27d017dd5e003fb2d01b7ca42a07b2bd92c1016d14d8b80b6695e452c17d3fa5ba24684af068c6d070ff658c2411682ed1231a85610089b2e365ac10ff54b863a05d6e18e810ff1a453d003bc2f432e10a011b92690be003b48885d82f491b8003b16ad6ed3fca52d2b70b7542807adfd96c163e5211723ef5af6a6009630504df0db0dd84f4b883adcc2010f753517c12b1a7b7ca53a045d5598ab85cfae3d96c116f3c3b2e1e010b71b00b40168d6cd3dc03d95141dc8f65b0535159cdd61f250a8100fec48d68d49d4dd4fd6bd3e55dd2ed5fd4853cdf6003aea1010eba538043aea0e010eba8780402ea118127016b2a022a00b8744045a4020c84811344680eb821806dd7192c13a8b8c742a044c8a567753c62b042a5d4e010eb7538065d7192c1ebfdc7a054d3f7258241dc9f64b04d8ae3250a81013988e9381391b0a506012d0eb9758047bfaff7268106b002a92f53856b90ac7f4efcedcc8cbfc3ae90a0124a12837616e2cde04a514cf0b6488b003e30a85770600096325055b13d18950ea58a8100a9436042a4c86010b80bf0be6c9a43844c89ac48039d5857a89b558d2ec4b13952dc03fb6d410feba88045bc188f5b84f94fb423)) (cond (Nat.blt j 9) 0x15a81f96361e5086803d16f88946dc6d08c02ac7fd7c0ce07f47e8b16416016301af52ac5c104611ec3f963f5a30f84750a822b72c6e662f5b10a9542807657d92c14b5488ed69d8958cdbb19c17e5794ca44805a55948a8d00dc9430403725141c94d63b044e95c82a50ca010ed9858056d840691fe0feb87804d86e3b656811fb1f322632e1f5018d55fcbdd89569ccacad42e1d06011e012b32e0be1611e45f6120b85c64b05d4f10ac106001abd6ed78c025d80c14321ae1323f4a7c942a06a3250a810ba72080449cf8d085f323004f48a99ad7e9a8d7f18b15c01ed5fbaebd96c12211294bbebaf64b052d06b8ed036e90a01467217bd7944cc032950412f40aa0abdc5f64b04fac03250901622a5c942a04032548010ba521804f94046e5f25741a63aa6224385f0863a90b04ead9e15a57dc2d512f72a13a71ad4232fb1ae17f1e800ca7500402e9d48112746f5e10edb758043b29d6016380dba81985945885995ec2ac5a45a03942945ad6943ae14e010bd00bc478bfae582410d8a56894236fec96090404642ee1bf66d00874220469179d5a49dc68cbc45ed7dd0b460e60e32e909495507f1402a6cb7d96b0432dd0a01017a45e04dc5f86855c404645e256427217e2ec1765f242853a5e82285548100be17b07a17713617d1a0570017c54e42957854d41806a958d79c02ea1c01 (cond (Nat.blt j 10) 0x17790f507d47046843a4382784ae23948b4f22fa3a26b9283b6ea201185e43f43ae886013a21eebad942a048dd89d7fd7f41c47c88d3653d8ec128d0fd97580407217244f21b76746fd0774a82334606a65f030d88369d060117d72c6755f706846100c654504bc829d506014e962b6b000ba87404de12e03ac026180c146f23823946576e5e573027f0762a5ba7ed6b044a950681e9067974d63b05d0e582c112216347a0edb828045f45dc5d86b4dd48e88a08bdd5258ec101be539c6b01b11f48a10d59ed79598d69d2c439099c595da19ad7b59c47e478c83712fb0681e42275f93750eba758041f08a836e9d60106e0feb758052d848803b6dc8163927d00dcb77043cc68d7f8892e1718ec100695bed99179974306744aa0bd7615bc22d5be66a0a523a0ea1ee6f937037e2720693e21de3803fb64c126b1fa14cd47e06cd7c48e07a879c98c2e94c60123136a22f22cb8ed65a05c621563953d61b04900681bd98fd785266f5b726dc95d64b0489d29199092b0baed65a04a5fd577fed63090655358ec10a54328057a08bc78654f58ac1b7c953a0401780797244251610bd6ee6375b92908d0ad99d6ac2d8b1c2e9506010da541806ebb65681edaf65b0458c3b6a1e0113b005c9ba18c56cc46615a5141cdbf8ffc1c82dd62c36ea1e0147e07472d1ba3ae4760a922636a33c6e5424 0x10af6ec63414588ba81fc1ac998ac8fa029d50a013695fb439569f254e817d8d1ac9ae1d842ac3f58b081eb00ba872042f82cddb8a88ae4aa0f84a981e42d17cc28406b673f0d3a96b0e672dca76090405321f74c2ec5d5c6b66383662723bc6dad1cf5b998c1ab93f09cc6117d079c22ea0671ab17007b22f068007d9b958bdab5acdcf120ba1746c50d7cceecab0922a6b56373652713bf5f16bb27526322d22e66316f2316a72eb2301621f285ba73a049c801a6ba7d96b04ea898001f23b72a873614e0b61706b163336126d3bb6e162b6a95ed72c00ca75204329d0a010e16a12270e222816900c9623057b0be83a599801ee282c85b0aedab58bccf49a4edcecd26ab7346bd4f35ab30ec4becbdc38199c41685ebca7d96b0424be2a321cc406ab62d33b2673b56a74611e956d3b366327817c017c0be1991aa98b0ce8998ed0ec1ae93c16a9a9801d8c8010b76328042e9cca010d2f52e7729cc24143c1e45683ae63e273177007989f08ccbc4df58f42e43806d83ccac4aa45b405206a46263342603ae6a272b6b45fe67c4ea1641a26d3e95b0dc0bb98f12d8029d08815e3260125196877258c24100c9633043ae58a01fdc6309044d8067e6203a626b32e23a3a46ae5f86765ba6a427a1f217823c62c1f7239974c63b05216d01ca93e19e9c8dccd9f17f81bdab17d894e26a273b)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x54c94811d82a1d0a0172f0a83b343d3313f21f592c10eda75804e95312da5d942a043b694e012a11429d0ca010a8432804f9e10e582c1354e006a728bead7250e81008e0d7707276716f76790a43730a85428043d1680ca1ccc7d4036ea0416b573e6692250ea7ac0e81746ed53b6fb009754204ac1a16b7a73643723a0edaf98b047998cc1c889215258ec14e6854960b049840250c94152a67eb7c943a042e9c8601275a7d942a049a03b69ce01008b1bed995b8dbad9b54c5b9dbc5ba41c144cb842f04b9e80fdd4e5ea05884bd8e4ac821fc1be3a53a93a73613770ba13f2b86ab22a5fb33f4a50fb23913a3af1ac1ae013485c03bc391e85ba99b02f5be9988be02b4b80fd9dfc9d0acdbc1b90bd98a059d1a0323a0075434059dc9c0af8ba4ae0fc4ad8acc2a4391aa588c2c82c40229444ade958d8abdb9003b6a5410b600da845058c0bc9bd98f886a812c12d6e66682bc3f213d16c0eb77d0b92af52c63a142e82b0ba82ac7b7ed65a072bb592810feb728044b802ee6bc2c495dfd8c0aa5bc98e846a4128129285a039c2f1b89990ae0fb84e54a02bc2f49d8abc9dcfa84c2df2a16812e50fecb780402206bf66120ad4fac51226311652ed0b00646bd7666ef6396b75fb7760b25256e500ca75504db0c747bcae8fe06e032b366c66422ea54c63b0428c9c42a801fd7736bc63e 0x4f0087327043ae9ca013e00f046e0a875380451e558e4bd0eb532807aff72281b5c873a05f016e422fa76d6b56b70735e3750b5be48f9cd59e452362377636eb4dcdd9ed1bcf848e0bf8076211ba9fed273667a1f81f91fa0727b5060b1ab15b99c8663663462c1d8999c1be1020025cc9c16270feba38051c003c1bd6fdec9da5acc183a061ac812042b1c2a1d060160182a6a856a66e0ed9748058bd89c3ae1ca016202baff662810feba58040060d0186508a8d0f4a241a5d8d5e5aadab508cfa5bbcd9476fd0ea42d3ff0b2611bc021cc9ad1d89ab02fc1a0eb9d5b85786aa0d24223e815bb8d904ac3ad50a016fb06042b0b000672a7306b27606aa0bd0663ac6d5d98c15893918a3658c424112878011cb9ac1cf9aa02ec190ea995746a63fe3e46ea127baed98a05c00eba54042aced0026c20185e91ceda95cadab42e0e9d612957162b7235b533d7686f522a5d5435247f8eccdcd094afd934fb45060b02d50ca01060f1529d8e8154a863a058e8dc92f0ad8026875cdda85bfc51fa36f7276a93af2bb3ed7a00b43a3484956c4ce5d9089931152d28dbc5085cb5ad40150c94132700b5434040696a9cd19e17e8ed94d8401ec5eb899195a9350bc2a1d4a0142c77b73267c7226a40af37e344816b0cd1cfc884e6ec76b6762320f73ec56867a7286602332fd1230b24f64e0534) (cond (Nat.blt j 14) 0x17a400c7f600c0618c02618cc100a06190025d8cc10095a8008060f858c01c18601b300e3002ea184100e62100d62200c66900b67000a6ed0097ff00ca9650401dff4032a58c10050608c0101824003060940081826017f9ec9ea1e89bf1be9bd84bdde9af82e1fed8a0ff81e1df0eb9b801a89edcc08f89f019ccfc288183d472710e1bc1cf8ed01d9db1b478387b112818802a1d4810a0581944e16c41d83ae94a014b00eb52180429cc8601b5c842a053efb23d92c10ec8738041f1dadd00ca850048b08b46995b80141bddcdadc1848d42bdea5bc57fde07942f06d491bceadce45c9bcd1a5cd49c88d1dfdc9dfc9de5bec498fd42905dddc5ad538d2952cc2fcdb8fdcde43ae9ce015c6b4bcc02a1c8012feb7c853a0491f46007756f77a56ef1220ab3f10a006b6ed5fb681d50ac5b9a941a5fb8f0620feba780583f20b87538044851fc0060802a1fade89bb17e1707230a0b8721805185cb419ddadabd922d6e94270652919c5c888c186b061c11bc5a89a88b1dddbfcdf5dc5bcc3f8fb41f05bc6effb218241112a8d94dc06943b214e0147217592c1003ae1d6010ec875804ddc872090407f77796e307f5ef381a50e5c95f7636a744895b84ffdd0eba438050f85a47e8186262e66e7686ea0f53e407316167837a7327e1b87c64b05db5bd50c402a10d810a83218059edcaa58681 (cond (Nat.blt j 15) 0x100c98500400bb0a20ae07f0b10aa0a30a007c0a16ea00ecb86043b210a010ef00cb87104a8daa4037211416b67a04d8a0600eb854043ae14a015b06323340b86bc067136fec9749043bdebd6e43ae616010642eb6e6002b81e02881cdabd9adcbddbee1718ac1482a5d4a013216610a852180432e64fe6ee7aa73c66e5be5818681c0310c9413ed5635e12400a90aa06e6aa66672a44b95d98cbf725d0e4100d642705e91cd99a96ebf590c2410618e16990e8100d432504f9f25f50ec15ba0a973280400a506b6a27620bbb87c62b059d42a5c86014d5c9aa8c8a169c86810eb85180422b810ae400750770665671b63e2187fcef002150d017ae3be001901ecad4bbfae7f5ac1c97d62b05cd407765a25623a8dc643090599c007906c79d06773626466a67a3f10dcc15f15a8029c848177176d7b51a056f56d07e2ac0af0bb0fa001a9a981ddc06706d7d9e002e1d5010b87528058982e1486013ec66527867b00eb984048f82a1c82010a872180418f75e25ba2462a967e103cdda95d83b26160147366b0e6b5c972a041c80591d6d721ca810e3070001aff729da4166a7f653ea2c871a045c8039f296e98899a8f85ee82b21725ca81fdc640907f725d2414b77a3004065327feda9690401195ae004060d0015fc00158f4df80219b83b6e620100c5bc00c5ef00f77400e77b00d 0x1060bee31952815a6ec9f54b077194ca416d7c10a4186042c6300eb9738043b25ce01c97d54b0418fa3640619ff7194241dc6f54b06a3190a816ea003f9c943bccdcdfdcfdbc44c803ae9d0142400a973204cd98c4cc81821003983e83b84943cdbd88009754104a73900a975005ce802a1d4011232380edba780402ea1d414e33240a10a606c56985a942a0400bf0f40097544050e9d4e582c16e7003ec19290fa0f90e46ec23300765400482287f55fd12e9f71ac14b82200ea872805bfc07be6f42257b4dc65439040319494107b00765200419400f37220b90e36f00f26e4062d4aa08ac02a5d5810619debd6fc1e84a180618cf00b9852041841c8188d89a8900630085212053b4becbd8b3271c1b81b01cc298183f060ac57eb0aafdc6439057f818a85b442e7fa6b4dc6f43b065718ca81002c82b447a997c642a054e057e06b23a51ee060f88a07c0be45c50a9fe800ea0b60e90b00ab00c974305e99ae818ab27e2216a26a6741fc28c7b01824b8c642a054d6a3190e812241ec7bc16d3a17f6060e9098bd400a76e37a35b553506400c6427059f9407f003902a82b42cc2e9bcc295e84185ad4d9019100087520059802a5486010d8cc4009752504f2f85f253076e001c1f6e733f002fc2f02d429029418dde1ac19e18c16e8cf9b985803eae1f592c17b90785178cbdb25750ac1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x158183644294667a0c192e1dd937194c241019e94382891a00190c9416394730628dcff19750ec1064b0077117413a1714d884186f67730a0dd9441247a537a066f59f5b4418310f26633c19d40f83ac060b43e4077017313913463263449880186e6762c9feb875905d8c21227a3378066ed9ed93c182f0f0661341927063ed884187146c0628d1bd9f419523aa0670059059c5ac4c8186c67438900dc65504f2d7f4cedca5cadb87fb1902411803b25941064a419230ec972805ff0186c5e20620eb972804e9001302138c5f17e9c9b71950241005845a44bc4fc186466c18182663273a00ca6470418353a21d7d57a44061ac5e48bdae559c02a5c8011a7004b018616690c48046ffb87c65b045d8016416212d52752326b06d76b01a141860063d8016273f065c04e04a1ccde3cdc45c4c1a339d8d48dda4b368066aca06977b3b972b43f18183d66966b66d46f255b8c973a07725d5241064b8de0187bfdc6549043e6a3194a8172101ce84884cc4f44904ac48c4d03f9cb9928915600a753204d845adcf45f5d8c50669daacd9cdc4da4d88dad694da0db41d60ea50a8136b0628018300eb832804db8dc0db0012c0fd13912f1270ff0fa545a1ce9ca85e9d803aea0a010668da9cd8cdb43a1d4e014f87f40eb842804021d4d01087532804bfd1c421d50e010087544041835060cc1831 (cond (Nat.blt j 18) 0x53994dc553577043843e006f92a06b86b1f8c6886f01a3d346fed65490418e8341c2d7190e81455994d5bcdbc533f353443ca85d64b06a1f596c1413fd1b50e5dac0067bc6886bc5fc6986dc69c6945f528d6f03a01a27065d8196a6700b10e500954260418bd7ab22a5382c395f9c1f14a02b40254c94184a953a054b402e10d01063b94ba0ea54a81434a8d654a04577c73e2519801b2178405ed31ba47c1a017600ca64304b9c037194c1065b41961667062d5e8c888185efd9e4fe52c95c418e9fed650907b5bd52c1068addddce40190c9c1460b8c643a06a3590a8152442b83a642a0400c5b43b690a0100317d00a9420040099d800818690021a85680037b90feb9880401a816616d17616e1697790674019215f15f706194906285da432b607e0b400d654004193c064c18d9dc87c53fd07b8599a1998eb52841b418b806e4a46a807a0673bf07c00699e8c5f05d05b05ec5f45b47061ec187f777397bc83e0065661633066f189d69c18818a93a60638c9b4df8dfd6946c0799cea50a81302e1cca010eb732805bd19986d0da61ea50a81b7c942a04ea0ed55f88b4c808c51c818b04f75221ad3371b51e4005cc5b86805985d9df485e977100a942204ee4182800a941605d6e13696a16770ec642804a9402a484016bd6f3fec650905757a1ac1bb6ec00a972204061898187467c 0x14e11ed1bb1f415ed01996e1f064897e99a018265fc66a2a00a8732804aa9aedb87fb590e41064b18d0dd8a90a8c9c8a959abfb650e417bb2b02b127f0fa0fb068c1aa4ab13b401fb4bd5b41818220818f429bf9ed06ac01fa1bf1e01ea4bc1e214182127b2350615b36818fd5f72a65ab665069c56a49f18c48b89bc423b27a6217ab3a9092ac18ef0a57295d5f001e71e11b51bd069c0aacdbc9f4a8c9f95ed4ea10a81007b07b47b86f92e46cc795e660068b5a91ac8aa0af95b5ec97d95e08a0aac88dbe93fc18ec0734a82ad2ac007d86c81bc7ac7b07b46f47912e1d5f15af5818f936a062c569432bf56d0ba870804ee1480d94dc01a2b6b076e0698dbe1bd15ac4764063a93f55d8ce5281594cfd1fd333e4a6563371007b07d07892d86f06e9fc46c01a6d069e16b5b51000fed63058f1b0721018ecfed6409045a5eadde4f7c88d1f55d158c2b9c841850851a9be6a3594a814fe7b4007c01806f86b06c46d92c81a41998e41a672a21d3b41b0a996a41873069a690f586c142d42e58f2c18f2062a95f9ff11c4a06390500b873406e3250e810ad0a936347252a47e435a75d64b051d11892a94b45b400641a71b94ad1b11b31b0069889f61ea50e814e753b0feb838042bd1848a87d64b05495580247347247947043b46d43946b53656a1939d4e001af1ac1ad1bd73646e46b569)) (cond (Nat.blt j 20) 0x41f819613b20647f31b9060702f5a57b181b4189f94019500c10608819f697c643a0539c18250659c4a7b5bd0ec132a358ca816d3ec6c802312282272391fa1f51ff22f0a05f2079064f18d0eb5f6a26d70b8555d9ee82ea0ca015e70a04ba12a3590e814f81c6bc24a8212b84901820008b169172e77ff0089418322351fb1f622b1f122322a5e44b707c5ee075064e18c0ea5b67e5d30b4455c81ae67ea1b0731960b0401950dc106588193c120242e1cc60126d52c366113cc02a61401133095fc6f8b85ff801f60a64a11b1008bc7cc8947c07d07f53c4d8d5dd7a0036a1d410cdd0d361a74d63b05ee94f12e01ed2dd28c19224be007d9fcdedc1e92dc022b1ec220060a07c47ec7d07e53b479c7d56e92b41c97901ac192e62637f459d0d242a8756808d845f11f1ef12ac61b80c4b4dc53b1fc9ed81e52d802221f822a1f31f04ec1eb2201f41e60716255e306a064b4df906733080a9181c9598ea52a85265b87d63b04021d0d0136e33c7ef7b37f54b31b507685a642a053a001eb1f61e21f457e1b27dedd39c6cc4a001f51eb1ea1fa1fb7ba6b20e157d0a22366e26e87e4064d150e582c14f50079c6fc1f07e07e47c53955acbb15e8f3e652e37337e6b077e069c5c99b99b88da5dc818f8064c8192ca84d63b052b53cc02150c414ab3680b85328052c4df001ff1ef1e41bf1f5 (cond (Nat.blt j 21) 0x15c1879594f880f2649892f58ad8d419370ab0e70a0060d419791fa068bcab48841802e13b4395d8de8c4e041691818650098150f1062899e002a1d5012fb22a727729060d44c400f227951353b4ba00dba80058c429c38c18317ff065d4aa548c1a2d0b45b30a85a5060ec0543b48cc3c14277539488f4187406bc0f73a5747a23e74ef061f81ae04b87a06266305e8064c82984dc18301fc1f50020eb23c1e60099818a4271483b89d5053723100b86570402e6158100ba653041aa31418802ea14c17764b21fe62a0a00bc0757f8060d0196e7364fc0689802e14d016c2b17842820e994a814e70039c8a8b23352c52f08577b1d6f96f01875065c4bbdbf4023d061a898d4bc82322620e32c1afe060887a1a08182607c6285e571ca9cc0182c1f40061d4b89f47f0021c8481626061c93d81e81bc1830068912065d910038080bf1c8c838c9a94b050619c1ae306aff7190c6414e472c5667744e55eb6fc4ec2b75f8622064901e07b818221e7001865148f82777775477067ad6e1dbcbe4186f2e81f86f50608c011da80102f0037190c1002064fc00bc22822923822423a0aa192903fae8a012aa0feba4804abc9bc186873a6fa6e26b46606ae2e2064e8196432827c6fe6b26ee270007543304b98197d00a543404196e4e14bb6645a1008d88f88b8183b22c5201fa0a56396a70a65f7 0x100408b06194011526fcb854090400dcd000c933200324c9400c19a7003273060d0011cc4010c1f3004688c000c990c8000c40020629000f527c)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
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
