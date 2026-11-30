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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,false),(1930,false)],[(292,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40000008f0402ea58c100d00ba7630402c02e9d84100e00b97610400a200b87630400a000b876104007e12a00a876504007c12800a87630400818000790760098765040077074009876304012700cba5704012500cba5504006300a985404006100a98520400f900a8757040068009875704006600987550400f700d96520400f500c96520400f300b96520400f100b96500400ef00a96540400ed00a96520400eb00986530401802dd950100400b7650040000002f04029d940100390032e91c10000000fc100a98420400b900a8745040200261d1c100600987430400b300a8733040000001f040261cdc100000003c100876330400af00965220407c0399094101d00d64250406c0319094101900a64250405c0259094101500864250404c01d909410110064324040480190c501001e8025884c1001e001948481001d801948401001c802108481001c001d08481001b801d08401001b01b80190848100268006906b006421004006700542120400650054210040065006321204006300632100407c010c858101d00432130406c010c844100f009620504034025880c100b00962010402c019441c100900641070401c018c41c100a007210104020d006210504018b006210304010014840c10000001fc1003210304000000cf0400002fc10000002bc1000009f040000005f04000013c1 0x4026ff53210904026dd53210904026bc53210904026965321090402700fedcb804026e0fedca804026c0fedc8804026a0edcb880402680edca880402660edc9880402640edcb780402620edca780402600edc97804023e0fedc5804023c0edcb5804023a0edca580402380edc9580402360edc8580402340edc7580402320edc65804022d0ed965804022b0dc96580402290da96580400fe0cb86580402280fedc480402260edcb480402240edca480402220edc9480402200edc8480401fe0edc7480401fc0edc5480401390a985480401f50a965480401f60edc6380401f10a965380401310a985280401ed0a965280400e20b8652804012607653280401e40cb42180401e20ba42180401e00a942180401be0e842180401bc0c842180401ba0b842180401b80a842180401b609842180401b40b742180401b20a742180401b008742180401ae0d542180401ac0c542180401aa0b542180401a80a542180401a608542180401a407542180401a800fedc40401a600edcb40401a400edcb20401a200edca404017f00dcba504017d00dcba304017b00dcba104017a00edc94040340372e44100d00eca950402c0372a54100900dca9104050036ea4c101200dba91040405ac032ea54100e16900cba9304016700cba8704016500cba750402002ea5dc1004ec02ea1c410058003b71981) (cond (Nat.blt j 3) 0x100bbf2e1d8e4100bb4de76a1d8e4100bacba3661d8e4100def72e94e41008f8de72ea54e41008b72e5d4e4100dd772e90e41008e0dcf2ea50e4100dc72e9d4a41008972e550a4100ae261d50a41008c3faea4241008b8da772ea4241008b0d9f2ea58241008e3729d8241008d8d8f2e9d8241008e7725d824100ab7721d824100aaf6e1d824100aa72e1d824100a9cccf6a1d824100a94cc72a1d824100a8ca83661d824100b97b6590241007d8cc72ea4c241007972e58c241007c8cb72ea48241007c0caf2ea44241006ff2e5c424100bebfb58424100be3b658424100bdb7258424100bd079aea58424100bc89b49aa61d8424100bd7fa48424100bcfb648424100bc769c8424100bbcbd3f988424100bb4bcbf588424100bacbc3b588424100ba4bbb7188424100b9cbb32d88424100b94bab6988424100b8cba32988424100b84b9be588424100afcb93a588424100af4b8b6588424100aecb832588424100ae4afae588424100adcaf2a588424100223900ad0ae46ca6188424100223800ac4ad889e1d88424100abff548424100ab77148424100aaf2d48424100aa7d948424100a9f9948424100a975948424100a8f1948424100a87f4c84241009ff64c84241009f724c84241009ee5cc84241009e7d8c84241009df98c84241009d758c84241009cf18c84241009c658c84241 0x612a5c681012a21690868101299d690868101291ce90868100fca1d2586c1012814e1086810069550dd86c1011f14dd08681011c18b65828100fad1de1daa42c100db218ea42c1011ce1caa42c1011bdc86a42c1011b51c9886a42c1011ad486a42c1011a6086582c10119dc86582c101195486582c10118cc86582c100edced21da4c2c1010fdc864c2c1010f51898864c2c1010ed181886442c1010fd0e486594281010dcc86182c1010d4861d428100cc10cc86194281010c4861cc281010bc8618c281010b48614c281010ad485d82c1010a4c85d82c100da905d9428100da109485d942810108c85d8c2810108485d4c28100ffcc85942c100ff54858c2c100ba3fb6ea64100b9bfaea5a4100b93f6ea5a4100b88ff772ea5a4100bbbfb69da4100bb3fb29da4100babfae9da4100ba0fd772e9da4100baffb65da4100ba7f725da4100b9cad0fbf2ea5da4100ceffb61da4100ce7f721da4100cdffae1da4100cd7b6e1da4100ccff2e1da4100cc7b2e1da4100cbf72e1da4100cb4ee7faa1da4100cacedfb6a1da4100ca4ed772a1da4100c9ceccee72ea1da4100c94c8bfa61da4100c8cc83f661da4100c84bfbb661da4100bfcbf37261da4100bf4be89972e61da41009c8eb772ea524100eaf2e9d5241009b8ea772ea4e41008f772e58e41009a8e972ea58e41009d8e8f2e9d8e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1329b7d864a040327c5d864a0404a65e1ba9c64b0405bfba7c64b0405bdbac974a0405bbbac754a0401eb85a974a0405b187a964a0405af87a954a0404fe875964b0405af4fc879654a0405afcbad63b040472ba9d63b0405a5a87d63b04046e5a9ba9c63b0405a7ba7c63b04043bb97c63b04057da87c63b0405a1ba4c63b040435b97c53b040462a9b873a0404e9575876a93b040573874a93b040571874a63b0401a784a973a0401a554a973a04056b87a963a04056987a953a04056787a543a0404b6875963b0404b4874963b0405654b2879653a040563849653a0404f3c64d92b04053ba87d62b0404aa987d62b0404edc64d62b0402a0b5d862a0403fe539ba9c62b040537ba7c62b0403ebb97c62b040533ba5c62b0403e7b95c62b0403e5b94c62b0403e3b97c32b04052bbac732a04026e54b862a040521874a92b0404ff873a92b0404fd874a62b0404fb873a62b04013185a972a04012f84a972a04012d54a972a04012b83a972a04012953a972a04012743a972a0404ed87a962a0404eb87a952a0404e987a932a0404e787a432a040436875962b040434874962b040432873962b0404e3430879652a0404e1849652a0404bf749652a0404bd739652a0404bb639652a040426879632a040221543762b0403f2547652a0403f0437652a040466a64d91b0404ab874a91b0400e1 0x1682e14860100b874404b98cfbb658c24185a962a054c32f66168117d0ba8538042ea1520184a962a0615258ec10b873280614e58ac1b5ca84a0402d50d012b50b532180406e3cbfedaa0405a6dbafe9b0405a46bfcbafe9b040575ecafd9b0405a0ebafd9b04057ebafed9a04057c6b7cbaed9b0406b6daedc9a0406b4578baedc9a0405766b1cbada9b0406b0baedc7a0406aeb8edc7a04057eda7fe6b04056eba9fc6b04057ada7f96b0406a5cbaed6b040568ba9ed6b040574ba7ed6b040577c97ed6b0405ebc87ed6b0405e9b87ed6b04056cda7e96b0405e5d87e96b0405e3b87e96b040674a9edc6a040672b8edc6a040670b7edc6a04066e560a7edc6a04066c5b987edc6a04052eba9dc6b04053aba7dc6b040665cbad96b040528ba9d96b040534ca7d96b040532ba7d96b0405abc87d96b0405a9b87d96b0405a7633a87d96b04052a637ba7c96b0405a3b87c96b0405a162da87c96b04062fedf965a04062ddbe965a04062dcbad65b0404f0ba9d65b040623a87d65b040625cbd965a040623c8d965a040621b8d965a0405ffb7d965a0404e45ffba9c65b0405fdba7c65b0405f5a87c65b040564987c65b0405f7bac985a0405f5bac975a0405f15f3bac965a0405efb8c965a0404b4a9b875a0405eb5e787a965a0405ebcbad64b0404aeba9d64b0405e1a87d64b040) (cond (Nat.blt j 7) 0x4186e369d281cbda74a072e369ec15300cb8438056dc21cc8601438752a0402d0c90173a962a06d369ce8100f84eac3fb6e2010fedb58041fc3854a4dec6ad6956a4e8d4b4194edc4f403f2e1010fcb848043f2e16014b047046207200ba8420402ea14811bc4a084a961a0616a592815bc00d6525043f2106015e474a962a045872369d28154a962a042e9d0e010ba54380510a963280612a58e8100d63250480a975480504a9d758ec14021d4ca014b54f3d97e65b047b8d974a05d0e58ac100dc419c2a53c4fdcb8dd5258ac12a6b8d975a04210c860132c4be0a973280765f98ec10018428d74674eb33d16d56b3b11bf365963d62b041a951d8ca813330ba75480421d48601a75d62b04047a4e53371673ab1b93eb2bf00b8752043f2dd601384ac3e72df65ac10fcb528043f2d4e01383fb6a20100b76440552dd8e810b7632806d7658a81b5d963a055c11892c08982c0b0b8743806d769d281743a62b04036c4b632813840ef0aa112f250c06e37237c1aa4603f200ed965048c5616d431499519dcbe55955686cc2ea10e016cbc870fcb5480552e1ce81b5d984a04150c8601843962b04010198da92b90cb5d64b0615258ac156c00d852acbf44b4dc45fcec49f52b4cfd5cc3fb2d6010fecb88043c4cdd0cc3ee1d60100b8754042e1d4a0166e22200fba8404b844f42e1c8601 (cond (Nat.blt j 8) 0x4fdc02e191010cb5218059a4bb43fed7698a817aa56052a1b0d84e92b06d761ca8133600e93250761ba4ec1da6e93b042e18ca012c1a2d7659281b5d874a0610aa42c1009643504be8a996914dd0828107432180432d4c201843a62b06d7610e810177c02d5098133d07ab4d963a06d361ce8157b2f3547321a04007912f13307b0f913b5a33f52256234692773fd52d4bf703bc8edd4ff63d4fb0a5142e848c0398c8013ec3e60bc0ba7218041ab69f8cac10b90e90b8660010d41d44ac4bc3d44dd8653dd5fc3ad3edd8488d89f69398ac13f05fe07e1e0694a12e88d98e02813a10c01d41d994a43703f80a527c0a778195b0ba7538042d8ee5b71507c0f01203832d4ca01b5da83a06d7690e8183a962a050ea58a8114ed82e9cca01548732a0769f98ec16350be01520c86810e40cb541806d5358ec1011d8d88f894c9d82c153a962a042e94c60148cdc2d0c82010f1322b5da84a0432d50e0100ffcfa5f0f90bf12100ed9630403fa59414bf0f35673b95e70b34e30671a946d3393e10fedb4805d4f04b04a21fe62006800e652504c0ba752804e802e948601da5e62b041ec1a40398c9416250e50650e285a963a041981c4cb02f81cb65f98ac1074cbda54a041c832d0c60137bb4da53a04214c86012b300eb08e06f16d9d6a5868175a962a05d6a58e81da7e65b042e1d4601 0x162407d018bdc841b41a52fd8b53ccc851fd8fc6c80258c9410691646ea018ad1f4ab41b1fb4191aed2945a002e9d58106d62c6fe06a0664bc5303fc6723281b100b87340519c2e0c860114ef8310c8601c4d963a07136a0e815af0ad01899be01901812d98911d98d84a821a91280616e20188d4a4ff5fa58d5bac036588c15aa26a22cc5d963a042e01943fb14e0154ba62a041cb17a592816bc01d0954a51c04b25fc46e67c1721b4305a15e03f08f96994e0ad1ad83f97f9bc1c619d11d98803f6e1201483de16e9d28117f6be6a80fe0fd1201301211220c4b4ec39950ca411320e4017e9bb18517e13f8fa91c90d97a028829004ad5f716d1af1c58d5cdee49ed6851a54ccabdac43e402e9d0010fdb74804dc57ddba554529c9dd3ecf9c5bc5c05d10c5a945cd01766b3179cbda85a0552e1ca81168161376fa616811a24aa0115f14632734f73e33eb5f576723b2392231fb0fed65804321d4a0175ba62a055a90a83f6dd6017af0c8521805485ba62a043f6e160100edb85051c4a3f2e3592c16780da98cb83f6d520122712d56f015ed7a1ae8600edba5051dd7953acefd0dd7df176a128116956c1bcdb7e96b071761d28112532e678015cd78539ceede9d0cc98cecd29c1f02e42e02dc5c45b51cdf2291f51eb0cb8758044ec2e1d4e010b87548042e990e01cbfed8a072e365ac1)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4495521c8681543872b052d91c01c849b136e0e812406764e8445f5e67876a07a2240b60b21ec22e57c470060f1bd91a13c19e9aa1ca1c905f8d397c818381762fa2b86fe30183e32e55cc04bc5e04c05ec5e57b81fd6060d84c83e46a45850c9d82c10fe1ae0ba43180717690e81c8da43a050a10c5d82c10c83208045d9f83ba72a045cd0e43fae0e017320db853806e17992c1019b5cfc2ac29d9bd9ad5c519418316f9c8da64a0403b699415e54bb6fb1710680672b300854330403215101019992e0ba0e202995b1180182c66a52e7e03d05e21dbd0406527827000c8744061ee9928101995cdc19c7c428c1fc6e47ed98d4a4cdd2d52f599c182b2fbc8d964a05bf03ec7885903f12985956e838b69f98ac1002819814a1ee89296f12c8b8880db875805985ccc18c7b5afd2e440feb848048e179bfa58c2414529c5d85dc498056243684b962a0612e98a8164990063b72d7479c1e41d53ad8e54fd0cdffd2acaed9ac1c53841e85d81ec1f1efc3fad960100edb67056cdfe41c1b9cd2c1829596fd6a49fc9841f48bc284707b3ed0ee65bd41d3176592810750ad3a20b843180717610e81422964310904314c42010055b9229633725546fc18235a36314f732553742b6790dbbc5a536270e00ae2cdff1361ce81018c5c8c1bc1ad3858bd3d5984aec1b01ba12a4ca8132407a0a307b 0x48e81c81e46f958c1cc78878c9fc3918dd8cc7b86ec5dc4f8590bf46982e90c2010670681f3543760b041a46fc2a06f528ddf41b4380022e2706b85be4b2061f94a8ce95e9d89af018aa66262c2ea2e200d9425043767765cb8d94b041c83dc1cc063d0f52f56b563f2bf5bb4af6b92ff4a75273372e70e74f10ea0eb1462ad060ac3998c4187b0f91c321d4e012fc6b67a80b8262062998998e8d0f05666e607b0fe0d4ebae3e5ac10a90a346916a0b57710f00f207e12a3ff07f0a04a10a10a2018e83c8bc9ac98f0af16e12b1ad8bf1291490cd0b903913b839c3a0036e14010fed85804aa0321d52012f75753a36e16f700edb81043ae1d601c5db84a05da87902b80298c94116287ba63a05180321cca0107a0a34e701aa13e8ca96b92881c01a93098c98c0ac8a881bc1ac053d49a9d3e4188e946b8ca41bc1a5aa5dec2ac8d439c38d4e5bfdae5bbc8b068c7d0d0e406a0b82e97652a16231611b00a45fffe6542904d98b22a1670c5dc217a182801989013dcc9d3fc5dd0ec5b86f806a44f61ab3267206a86a20ad1b00c85328045b72369d68101a8ddd43842f5a8569d1cd3cd3edba42e8c860107a16600a7327071369ce81131169c4da53a044e84f12e44ec067c4ee6f467e7700bc0b852e1c885976a12812bd6ad0b873917f0ba54180550ab5f60773f63780625a046c4f46e2) (cond (Nat.blt j 12) 0x12b542e1f11730a93218048ac8708807d55ec88dd4e58ac120d8932686f06ec15de16a16f099da2e606606753075a960a06e3654a8153e0cb82180400655aa5e02345cb9b25f596c12250dba848055d03b6e120133b5e5b4ca73a06d3258e81b4c983a06d325ce81009832704a0d048d23b0e50ba8218053513fd501b61952200dc953040254c941b4c953a0401e51a05762ea2bc766678b4c753a071d758ac10365fd96c1973d62b04aad9cc2e8bac05ac1f22ae0ecb84804cbc3aea12012b0baed97a072bb65e81b8ed97a048a83b2a12010b3ca7d65b07aff72a81fdc960907727d96c14eea8c952a04017fb658241ed9f65b053aaa3654a81015f1cb9be1ba9ba1b99ee95814e1d99cf8da08f09f84984895e03a867c75763ca26b23306c12320ca1e907a87b01882607fcbe06bc6c48814c0998f9040e01b70691ba015edb94e537249a88c9cf5b9dee44944855dc1acc9dbdc489e8c7a47ac1841b17ad2ddcb401d509410b85201a20c20be0e006817716c1aa1721a5268015e5b8d4d4f85bd5b95edc48c3fd5d4c1c9a0481e857a52d54841805b869099c06e253473a6db91ed839803f6e8c100feba7055c091099597aa1281143fc3ec5fb6bf9968163601af54dc652f06294dd5ddc6fc02e9d1017641e16be7b00e000fdba5043ec3dd7852d418a173b4ad6bf6ed76d76b769 0x15eb0ec0d8752805521d4a8162f416a467b324f9d884d9fb6bd96c173848369d520184da52a049d03b610e012b527b7a72c00e342a06090187a6226365f42650b42780cb854804284cfc9e4fcffb658e41730209c1e90ac806250e063b4273d784021d48810ba85280470669838002e1d141060f1ff97b1d80186c7a807c3bc3b672e3272a42ef0af6c3b69d20127333d1c988aa0377f7732ad2ac248f82bc2e42e1d4e582c10a05ba001bc8017f98d02e42a5d4a013ff7f900a960405a8818667a20763b63b07280b43212e90a926e3386a0dc96309044f8dbc2affb58c241975d63b04a95ddc1a42d0c8601015a5aad9f4372e1201018d42c15065f01978065e8f7397377b33e56f34ab00c6325050e91a836e1d2012f200db984041822061d083f41b52ed754a92b047b96b401d484c14ba6a8562b4c873a05ddffb6a424167e6780eda75805ef5b8e1329ca810029818b1673feda96904025d80c156b5a560b903b6a12013ae017f4288d7e97e74f138b903ae1ca015a800eba8404d8ccc4037194c138007e5e36bf00fed6304014c848106406500dc955050992b87c63b06e3b69e8122fa73d62b04900fd65705be9bd00194c9414ebb4c653a05800dc6510725f54ac1fed6509042a5c86015780003f194c100fd65304e8ca84a952a0405b15e706c7f723b0628ca98ad5ec4ecc02a58d01)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x10fe13bb8c974a04cd03add0e01b8c743a04365aeb7fd6b04377c00fbcf85df71d358ac101afc196013a061fdf8c183d77d7e14a16418e90edb98804192000da96705e9c1b0e88de18e4029d80c1732feda609042d0067a6b048187a7be060e019e24b2062d199140608019fd062b018aa379b8c964a05cb58d44d81f4adae31d528119ce01f803258cc10eb962804ecbf718c2412faff7268101aa418737b7060c5dc51d4186f065c4d7ff2fb2fa3260a07f17e52ff0a9532806dd718ec1975c63b071d758ec10eb754805ff818603aec95d63b05d3254a810feba88057b7aff71e810fe0018697ad0609dd9c19b14a10628cbad8cdead1ac37ef43b2b20eba74804d8ce91089706e061e880048819ea068a818b9062ddbb59858e58cd6e578c18674696237ab7a96311243622a4060950a4021d5101064859d1d46a42c10f7763061fd474ba52a0418760edb74805076d2e51440defd9630904de8dd0ce80463060f4ba4aacbd0bb5efc00fb660062c018607a263a6e65b25fc27d0f20eca74804b91da508419e25bb00a54250402e951010619418418af62977b43ba52a043b6d0e012642ea183b690e010cdc83b65d2013310e236b003cc3c03c56ea93654a81003c58a8b2a4b4da52a04183b00bcd08832dd4601004b84c62b05eddadcfcd6b612e94a81003a90c5fcc182b5f976d066c99 0x100dc613044d056ed43179df59ddcfc1a787a16b11b225ba419a3061ec18bf069f8ea03f80318c541b84c63b04192323613101bc86b5ca02b0193c551e91804c403f718416e942d77d6ad061dc197f7efb87c62b04021d48010ed068cd3fc19274fd063e41a7247f61ddd9c53b87c64b05ce03c86ac036e9cc16e1062dc1831060bc182b6b74bdb87c65b045903cc03718cc12819c18fb22e13a3b812433da85d63b0441780f2376083cc4a006e90619da9e5f594e8137c01b9c689bf42841931291dd076f66906aa9dcda8c3add46582c1062c05fc5f4599a8039cdc859c5a43bea3654e81328751a042ea0ca01005f5be10c1ef8ff80261d00150026109c116e63e17916016217a3c3e418f012f01bfdbd5afc5e90b5eec1e419290edba880474647bc068893b818f606985d9998002550941060064fc3d0029d0c815028d7a9d0a582c139fe45a45d0292eb6552810ba42080406b81736ee7e2068801c8183e061901a3b062e12e93c002a591017fb7f97f5063c418e1061d4ce5ed55dedd318ac16018e674ed41a6376a6721730ba087543805e543c62b0550e58ac10629ee325528100dc951045a8512934d80cd928cc22a83a752a043aea0e013fd13d7ab974d62b0406e36ad061ec183d3e9943c62b065d318ac10610eb9438042a5d0e0159d0f18ac1dc7f65b04187901ee1af09b41963) (cond (Nat.blt j 16) 0x46f83dc3cc3c8077b7657f17233f9746843fc19af0a84f50ae7ed4ed0618d7ed559b8d706aa55cc7c81843ed5d4197d067ddc845a418eb00dc6570418a6061f99c99c1a065d03809065a00314c801fdc6539077194c241148eb9fd6b043b4183adc975390725f58ac17241a901cf57fded46a1c8c0062e018b6062d16b325f54ec10eb97480439ff7194241dc6f53b05c80301db47c8f1730f1066841e939c281efd2fc18355ed1c86b52419a30ed2c18bd0679c41a171bfc193bb8c632a0418aeec6f53b04073476a1ef06790c0ee065f81dd2f018325ec7e06f200a7320043ae8ca01062e13881edee9ad05b97a03aea0a0100a982005ab83ae08601b8c952a04197a0e400fecb405ba44c419bb4f116abad653a04186e3194a81062a4eddbd42e84cbfb18c2410be0bb062e80729067b5cfc791ed5b9438c18af066dc197306c4b10609da6c49c1a6d539065854dd2e41c9dcc02618cc17b00098603044adb6fb475467598d526b70652403725c410a2064d86818c802a6100113e16a3594a81a8d653a06e1f596c11a21683ae6ba1231296bc6407371bc16b19ba5ad419251a1061e6a358ca810c06ff1ba76b1449bb5bd4ec16e2061d85a4192297d652a07fb594e41006d9e9c48c4165ba7d65b0520a753280406f86e06ba97d632a0458801b172c0b00658194a660563047e4647be (cond (Nat.blt j 17) 0x1067a44881a211b55a10e847a53573b1b86f11b201ef9df88e41b250818e2064f0187c1ab063801b2706ce470c4dd2e840f6138067a04841a2006490196806c850c469c2b06a819ae1a853816d73a1a4060986d5db13a93908edc806f0b8407b37bd77d23806c90600a9742044d52e03ee9d2010f30689c02e5d101134067903f419fc0bd06480196406bf41ab8065e9ad1ac9ab041b15207684e64e042d1a3061e189069869c02e61001066b4af06dc07ae778132067882ed480187606af16981c08941d0d06bfc60f00dac80194c9c142a62101dd9eb04130067802e54982fdff9be0b1b61f9063f01b86c93f8187462c0660676f406806906089ccae31d4a81067844ac1a48881ab95a3065fd8d569419ad179062e418b7062cd597b27d96c120f4271ec0e801dcdea44b419bd0b65230bc7fb6f5206cc7d818f906b1af4fb061c58a418c191bc419419888039418ff06add68c19ab0be5a1065f58adffdcbc5dd4ac187f009742705a803a1bc818b6062d018b00648a0e9c868184a721a055803ae0c6010eb84180612a54e810e842001eb1db1e8849818f2066d82bd3f02d5fd1bb81906a13d0186a62271d6ea79f12206ac15f019a46247b67f8728170067e83bdca9a6d6214c06a6e5f596c1060c9ed65a043b594a0107e0639dcccfd43e030bf749632a0418f8062e83f00383b25d201 0x402d50941068ac5901a630659c02e151815beb8c654a05d00654370449c193c0619818281f51f676077a1226bc73e3fb5f84bb067e03cc1ddd2a54a81469064bc6f51a000c1b3f006542505ba57e419f5009d5ee818c5d019607c5cd3d9306d9d0061b95d1dd818e61be3f7172526062d8213623207d22422577c01fe5ee49d01b3c173064fcf061b5dd49d8025d5001061745c53d002a5d10106784fd1006d915c418e316f523062cf25358ac100c95400419a9063bc19ff138068dc7b06d403725941062c99a9dc8ef818220a974180419e322d1c4a7d653a04193043e43d1b977c776a7d652a04ec4026b1fa0b073e7701e984a921a042e104201003882b0031948c10ac6b81e50a801f85fadeac998406ce14405901abf165067d44b81a2d0ee4aa066ec2e10ca0109d99da12952c56b18c93d82bd5b878007e9069bc99058c19f312c068ac1b2c1e1060fdcbdbec18310619c6f16ad7f4788db10c518418ff01fa01a6e26306af0025d91c1161067c44a81a292c18eb063a55dca1129819b71bd5a90f04a236a4a153d7636bd6f90b85438046e50943b6a160101ee9e9081c3471063a15d0196206398d244f53804f8192a060e14f9d80037258411a70ec1fb060ac3fdc9419b31f20018e60658018a063813c064a00210c941843a92b042060d02d5cf0fc807bf23a0638d5bc18e1139))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x114192e5ec5ba0ecb54804faf2fb6a281b5da72a05fd40060d8aed0067a94854913d42060f0ae1489398fa00537283060e54c402b906ca419ea060c8a5ac5232b62af5367f40fecb48040060c8adc183a27922e27720dc53f49e14813c4032614810ec985807fb2582410fec858055a89063d0ac260f58ac10ed98580400648418ff5b15a3065f400c1bab00306d9c0081b680018312ac06dd06ac1a3b066ec1977174069cd8581935066bc18ef6a72876b91670668445f313a00dc963056996a97b92e07f13acecc7e5eb1c99d881ac88e152a4ac106b001ab41074c1932066b018ec06dd47ed8d09808b9506cc97f019f807d5be064b019300771a8066e01b71063f81876060e0899dc1db9ea9bb00254c9c144aa93a99b51c90f91f1cea54a8147f1f52630a0010064bc19a9063a41b2f5f9067d56ec1b6e0075423041a241a56245ec009542704187176b00d064b019a606398688196e1c19f80c3e440087420040060981b7315d067d8b064a96d819281a0068c05a41a681fc797a1e89384006094a80c06bdc1b7211c66f0658ca064a419a30638c19f5984c62b04196e5b47ae064981b45f81a2e16706998196a061e15f83e46cde807a91c0186c1fb421849632a05d9419351d1b878c0060889f41aa806dc41b322470649819a0063801b265f0067b01c56c81ac1b6517c065d818fe 0x55c365fd8ec15a900cc4298187232eed9f63b072f65d6817f843cb5d932a04032d06cb41a3262606ba028d8b98b019fa067e01ae6063e018b863a5fc531060f9fb1b99094fd03b6dd6012eb5294a83677a77bd84ba63a04210c4201522731a90b0419e40cb731806df658e81001ecc999b549401d508417660087421041bfc065d41973064ad88588d7f49e5b067bc1835063bd7ccb8df8cec00065e8c8c1bef06ff4192a27866a068b01af642956700b8742042e1d4201560617069d8b060c9688c22459d881972065c0196c06cf81a265fc06893fb64824124627878f7bf7bb46df698a8173233a0cb720806df298e810b732180402702740bca73d92b041c50f02e150601001b4196f739065a41b35067ec19675f30658c02e190010edb648054e41be206fc018fd26b067fc1b71008732604426e0b65a206ccbfda8a042d002e1500152676e62026106889d00bc97d49a907b17ad00dba6104037298413c01d480413b687ca62a04b1dda4ff08f032d482012645fa067f0006106bc8bb01be6063cc9841abf0eba758055b036e9d6017fb63152952d00ba75404fbc1bb5067c8ef14ac3b6d5201007321205bd8e90e9481c029d89c100a732504f2337604b00a54ae701934064c17817a02983b550e01edaf96b0553698a8100b85df818fc23923a0152e0067bc18ab77d203b29d601) (cond (Nat.blt j 21) 0x41a790f47e3063ec1d8cbd0d8b98183d009732704406f9c1aa606aa018f00eca858042f418f7062dd6f6d765ca814a200dd0cd8cdc38c6d039018b5003a018f8063b81b7e373064e8eb0bd0fe8b9c1b3a06789ae15a402a5d4012075f32419b576d7a142f063d55d01b6542e4f55b1064fc18a92ee6232ef06a8419b3061d50c045ac0e91337655b4060ddead4f43b6952017eca5d972a04af818b13320e00bf0039018ea5b25b812f7a4a85c62b05fa41833068ecaf12cccbb29f58ac100db1494ba17f4b9419ad2f50018f00e006398dac1b76064c8e90bb17b0037259c1066b5d956a56b4021508413f02bd06cc0036ea1015b40c1935063dcb917e4025d8cc1066a15914d5bb9bc0b944a0ffc2f8183006f4a90018e1366066d56b1ca56bca990816802d958c18fd002e8d95ab15901859066d14b93f94b13cc029d4d81081a2f341afb061d40062a018be0b86aa5627d7066c93f001d0c8410054324054dd4a14a9c008742504b064e418f336d53d3fa0c2e10c20172252c4f54af331067d96a178169475a21800628c18b94f7253fd6a002a1504106ab802e1510100e874405890197eb8c975a04ab1b9cb848e13c16ec19f1c97d63b040061f4029d0d81066994b402a5cc8106c8c1a210688c18e1063d418ef6ef00ba54004e854c81b91dc19ec067a329f58ec123b116c43b65d601 0x13e5065801bf80eba858041b7f06e9c1cba06fd41bfb07365a063d5b072c0196712f601ae70689ccd9dbcdeffb64ca415b25419ee1f64ec15780775f30688ee1f58ac133e542760b058641ae106c8c1e01afb0648403725cc107f32d004320604e06bb41ab737e3a03a1b54c62b0403729c41009732505cca582c1063cc187f17b427a84d62b042d5042010ba841804010c4001418320a060c6582c1a83d62b042ea0c60100192c3b112606f907063881aec06fa018f00a354ba73a052f43a5491c3fd061d40063d0490192a064d01bb73af071f41caf0096305041ca4071e819310f900c8650041ab0067c0bfdce0d9002e6148106efc36ea1601062f03b6e160100c9854041be000c9750041aa96e552b06a9d5dc1b6506dac036a58c16a200db963059f4183ba5d962a06e3658e8152a960a05f915b059152e58a810c8720804321c86010da5438050f418b80b872a960a0418637f90e320bb02c8b6ab06ab400f2063e019643b62fe5fe064815fc1b704395205bc5e00f9067b147e806781de137ac7342def959978d6fd5a1799fe16dc3a44062801eccd0bac50618819be1d6b98ca9725ca8133f0eca54804388006e94de8bdc19793770ea0018f43790ee067a019605b85bc1d6fd7896cd5ec1b6c4355625647f44204818aa7ba46c0b25bb3b22fa5fa4019bc7743dea10d9cc1d5318ac1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4196c4275f600b97530436dd520100db974041beb1c2069e4e8019376b5061b41a6552c3f06242f23ac4ac01da96c54ac1a74722001967177422065f4be85617c41bfc00cba710419606fe4deb9b985c81aec20fb718f58ac11e32ee3c1b75066bcd819a8fccfc80065905d0197a3ff2f70b75218057b41ba9071e4369cca010a73218055ac3a9cca0166756b064d01bf5064e8d6e26643c1ae6975d62b041a3d85a732a065d718ac10085212041aec3bc10f8cb941b6c84a732a04fa0dd0fa4fcccd818bf16a364ca8106aa03980064cc1abf6f167b1c8acfb7f7258e41062f1d658ca81b8c932a041aa4dc9f63b040065a81a30068b9a88accba80065a59ccba8ba4006bc81ba81636ea6ec06ae019b86bc5f1062b018a44e5063c0353c0e100584fb1bb41ab906e9418fd066e5ccd7ac1cb80c1bec6e56eb3ab06adc19b76f96bb5f0062ad3912cd09c32dd52015670e10619978c013f0739019f1066ddcc57a4399fdd3c83a00065b84f8192e065901bf13e906e90196c070881c2006ff1e1345e85b87dd0e5063e81aec060068b1f91fd82066d8f9839db880064b4196d06fc0fa0196306e8c196b133701aeb068add06fede063e5f06cac2801bff5b772506eac1cbe681b17e41a292040618d6cd6c41821063fcd9018ad06b846a4c402d50c6015f9438721a04006fc0192a06fb4196a 0x50cc1c3a4677bc3f17263f34247a00079c7a40319494107189eaadd718ac10a75218040066d47951c019eb63f06fec2982dd5060106107236706b063062009752505d071a01c6106e068fc19ad068c4036e9c4107f732fedb7690571bd06dec1b37066941aaf2f460b881d418696b506d841893068e419fb752960b04193007a63906cba7d63b041b0196d3d0d8ce01bbf34ee002e10d810054321040210c8413ff159e4f9428aa1758ac10b40b4310804c61482810b3001bb80ab84a753a043b6a0e014f2236431520b042e0c4201010a5084fd82957a5054c82812b91f53bb2330019b71ad6e1110b81b2916a1318ec12ee63300197f1af066d49070d0cc81b18a4c35d6ff069f418c1b2f401c2d1466a3070686adcdce6a006411afc1b403729d4106642b06706c9989aa32552816302eb001ab2066c86b01b465c6a01c2a00b875304021d508167e67b065d01b20070bccb419c1a2660d4215deb8c8c01d8c801064dc1ba94ee67e37b6665a2438521a0529401a7541a18c0206cf41afd070d019696365e006a840065d86990c4ca4a6b234036e9d0162e5ff00b9751042e5486010b754380502c706a8819fa066f1be019606be061d9c069b94d7fb58ca413725758ac16b27b24b375a932a04af89f418f32bd622005f8c84c7c862700eba7404206ccc1af3070a8193f62c5b6069dc017c) (cond (Nat.blt j 25) 0x10606b9060841a690628c1aa75819f106e941c693627a506bf41a0cd1bf0193342c0619418ff0668d77f306e9dfd41ba97ef1c1ac19d7fce881ca143607195aa41cf16f40620b016e062b41e8a183ae1d2011b8510ea94f58ac1067aedfb696810feb748040068e92d41a30228067e88a9b6b47fc06a88199d0749c1c606a4073b1bbc19ec06e801c6433d7a006be018ccbc1a6445bdc192e4270618018fa065f9fc01ba47ea0a95218042a8df01c7b4300629c1d04070a610a582c1063f8186e060c97b4d99ba89cca0eb84380418b31d9f46001a364b1068b019e806ea81c6033977c06bd03d4de41c7842d06df01a7e6f5176365324063f150a582c16a83630eb5438046062c19e803ae9501a54d62b0419e0b8eda5a043fae1e01007fceca0e948681061c02e1cc601565317420a041a40068ad2981a211f91fb6a57ed068d4186f069cc01d48481066f01b70070d0cb5dc01ae84cbfdb9c18fe3f7060c018ea065b81d4c86017bd06dc5ee4187f36c071ad0801bb36b10b87418050dd4868153326827b3f0532960b05186d3294e81ca5d62b05d294868184a521a04f888d509905cc828100c063903a1d520176306af47259e01b6b628066c40067d11e47b81cee63a43746b00b8740041c3d066a5be4dedeacd844bc1abf06aec46771edd758ac156f0ecb748041ab77250019f04751e7 (cond (Nat.blt j 26) 0x1155722401c7a06d981bfc06d901bfa06790a00dc933041b6906ff41d3926506afd1b01bed1ad729d281b54c93b041b39721728001b6b4f145cd41c666fe007643204b071d49841be306cfc1bf5066fc57eb06d941bf9074d41de45a1101abb46806fa43b69960146da64d93b05aec706ea451004ed35cc41c621ec201c7206d8818345f3066f01af0062988f81be006cf01bf2fed930905f9c1b37066ac19a3075dc19ef738062bc1ba76f6108a88c11a81de1298ca816efca6d93b041be30c04e9066e01aec06289bcc19a8075d04071b88e81bbc0728819fa06cf8183025bac6f97bc1b3a074981bec06ce07e87aed729928106f857cdbb17f032dc86010668019f000823b4e61819b506ba4187f06cdc182706cec1bef06cd41dbc0fb6e3076e0014c84c106e806942e94ca010629d52a58e81a5d963a05cb85c819e543a065e402364e123206ed01c7a067c81b36060a1b801b3006cc81db707385f81ee81bac13806ab1ec019a0075b216e99281071a43d43d00234071a81c01d28081db506cd01b3006cb818260f46be5e70f3008c48cc1a3906f071a4191af5a060941cb506aac1a6d067d41c6d06edc1ba93667a906c841b01ac489fccce0b720063841937430061a419230669c506bfc1afd76f0feba78050f8b8c50eb95480403ae5501061d8d5f536e0019ff068fd2e88b48bc1a35 0x1068b0ab81b640768818a4071881838441c81c3007d66366473f77c7a074196a072e019f011906f2a12fe066f906e348306fe01d21698ca81014ec1bb5078cc1b626c1968072d9d8c1baa06ec018a207b73d060d9985727f39cfc1c342fc77a662067b82e14c601070fc1a2b381d7f06c066ee16990e8106e8214e98ac1062d41a2706cec18f3076b5ba41def06dc4aa41c2b6722fe7a8964320906d729ce81b5c843a047a43d92b06d7290e81ca4d92b0419bd066e42ac2e1442010659145cc8281014bca801c2206de81ba4061d81bdcc41b7e060a98d4b2730ecb758041e2606cd4e064ec1ca9070cc19fffed9109041d727c19aeb7ca64a0772be5ac1564077881b64b7eda4a06e3b692810feb758041c7debfdc8a0721364ac1014941b7a061b01b7027606fe01cbe068d8195c9c7e81dfd06cb05064c81ca0061d3b63e5ac10ed87580419f406cb019a607791d941c2c47b2610678a1f698a8101485c072881ca606dd01d6027206fd01cba068c83b6d960106dc41d3d0708c1b6b401dec3019bf076ad4ec623e23023154da63a05873506fe10ee98a81cbda64a050a01c68b4da62a0402c1de71c19ba5366dca01c7a581ca0072901b70061898841b6a7f6077cc1b2226c06d988fcaf215298ec17301b9743a92b04192885ca74a04643d06fddcd1e95fbfb3f6a2810ec87380404f5)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x177c5c19ef1dfa09a96b81b7d061b41aa706f9ddf4543f00c973304347e1e0063f81d2c7a022c4f5070e81c3607290193226bdc7f63b04eb91d005a106b9818221c18342691b34ed3a906aa94c4006fdc190bd41afb5a04c19eb266061a41be3078a43690ca0174a432a040369d10106ad925a73397e11403658901541e395616a8075f9dd018f361efd71b933d00eba75041ab81ad0feb858050c95bd5dd2e81a633781a6070b49ac069c06af8bb9d06bd15e5d690ca8100a97560439019be301e2a2d0078d14f002190c41077d9db8933207998036549412c1dfc062f81d2407180ff6eb659281420062fc1ce35a34819312c1cf37b823a57e301b6d060f41aad069dc1bb706595db4238642f41eddee86c4cd559d5c52d01a3d7601a00709c994057306bb82d41dfa062f01c3efed9739050aaebb652814321ae063b01cfa76e954c62b041c27071b48e004cb901aea56f76706cf01a3806bf83a10ca010788402990c41078f419b40ba43280403658801077c818b4070d81cfa3f3241928231060d0193c06eb8029d0cc1bada74a041aa2573073a00210c901078954b6eb65d28142236506fe837aa85a432a0468cc9d4e45c88dc02429ee17192c122b073b5ce801821d0c60100743140418be07888182c7a3064c8ee4008ad5cfc00828418e0002077ac053d2b2078d41bb206eb01a2e 0x1070981e6c064e01d6043c06bf1bbc1de506906c8018c7d52901fd1ec1a96d82ecad29364ca81001b3c281bf406eb81b7006be01aaa075c11a418ac070902060941a6e07a881823068981a3a065b14cc0077ac1b6506ced7801b2506bdc1d6f468062ac1c23079a52a01da753c076dc8ec1bad53d06b8dee41b6f438074fc400ca970069d318ac14bc060fc186f2a606ffd4a8f981ae756e00cc81f81e66435074f0032e1cc106a951f41e0025d09413b97fe06a814b419661b274a932a0616a4ca812ef532147001f01afd0fa07b5b84a5064d5d6a59281074d9feee321d28127c2ec2ed77d06ebc187f060dc1ae75e0b8ca74a041ab837807489eb9c909c41d3e6a177922c7670c1abe5207a1071b0a889f41ce6a4c972a051d41a795b15ad156b1b001d8ca01af87f606eb01ab67227ac060d01b244a05636f81d1d0511a3ecfeca739048f41b2b5aa06bed6ac7801cb13b0071941a7b85c932a047880061a56941bf1468016bd6b13bc1a783ada7d932a041c6127f00182ec97d93b0725f4cac13b3070d81bec00fd9350418630608d1001ac1b2406c0eb071d1abc032e150106dcc1ae706afdda81a3f76c06aac1d316f7264001a81adc081c7206b981abe5b106491db81d260019ed0c1e6507495fa03a1c86013fd061b81e2e06fa0006fec1a01ae906bfc39993606b0076981e373c1e24) (cond (Nat.blt j 30) 0x402610c4106ecc1d6146b06cac18e706e8c1de5077b01a95901ca5065fd5e51941d671fd5e4570061cc1b2f07206dd59e82b818351fa060edd881d77b5c984a06d725d2814760615ed2e106acc1ab95b51fc001c6606cd01b6a5ef07a881e8eac2882a1f9c1e6f6fb07ab01df10690673c1be006cb81af2075f9fa11dc18e4062f01c32079e01964075b0506be04561072981ca2065f0197e066881d3c081d41bcd2214b006ae129d7b1788006ccc1b69363130079ddf9d3a55bc8ad0947dae31cca81060c02a82a41d764a82b52763f94bf073b81b0012e0af06d9d2e5fa46075d41b7b5377b0061b48a40071881b3012d5eb0ae06d981b2a075e91cc18b8070b81e74065801d68063801bbc06bb9f901dbe6f7077b55ec27e8141d7406de94adebc2a08a1f0715be4ac1fd4a3001b2f5ea33f06d941b29075e51c818b7070b41e73062fc1bbb06bb5f8d4f05065dc1ab3071e41c775e700c9735040365cd410a45bb060ac8947c00070f84a41b6206c981d7646f062d01c2a079c0193c07591bcc1de97e43e5075c12a01962067224001b2b06d84cec4a01b25075d51b818b3070a55d819e50678c029c8481079b8193a075881bb606ba1ef94dc1c7c071e01972065e01d320d3808883ae886011ec067b418270a10a0075b51fcab09b4fc12d81ce5063001c3a06cf978c1b22075c91ac18b0 (cond (Nat.blt j 31) 0x100ba846041d7a06bd81af2a4c932a05dc48f41f9891885ad0062b062b01dee06fe169c1b3e06bc1acddc01f16cc1f40066d419ed066ec1bf7061e01af36e200df83a81ca406db81e3416b165142847d81822181be448cfc18aa06eb022e3060981dae64eb01d7e075e81a400728c1b6d0e90ec0ea62837d164107d41821141be344cfc1ded0a006edc1a690c1bbd06eec19e10619c186a070affb6a4e41061a81af43e8068f000ea07284dec39c5a03a41b6b6261620075324047c9ff8025d4c4106efcd181bb3066841da37eb1c1a6533a062941f2e060841dad076a5bc0937a56f56406cb4bc96d01866078543b25d601974d31b0725bb4ec1fed31090400e31610e25ff06eb8197c075f9f982e9d0601068fccd41de3334061fc1d8025d51417f3076981da26e97e1b5c964a06d721d281129371070b15988a54ec03b6a5415733bb06ebc1b23417630a04183b0673b106a7bc6a10619d7c41b72004e82ec2e4a9c18889c1ba7001b3c13936c06dc82e81bc1be806ea01b3606e801afa07698285fc11fc18e4070e81ea015fd01da00b4060e8423400a985005eea1658ca8106e90006dbc4d97d01ba57f1075e41b330768d1f018e1070dc1e7d065a41d71063a41de7077b81b3107407b14fc81954d0006ce0da17cc1b6e06cc81da247b063801c36079f01968075c01be406bd9fb01e70 0x1062c0a9418a7062d8dd48a1505d82c15ea424462004bc6b41bb066b3e006f981f377251891b826163406fb88075b12f81a2c068a98b98f57a4ab41ba806eb1bcc300ba8560418ad6b62253418b302e1718ec125fcca00ef01bac12b66706f886a41b7e074c81f33721754963b043aa5d601064981ca85b7077d13b507fb754c63b041d654b7076e41d73257801c3100a9754046c0907cc4decde418e406dd818f42f806f99bac1ca4fed6319058888e18ac95e01b725cca412a3068881ba26ad1018aa2f34bdb8ed95a05fae54f58ac10048818787b12eb001ba217f1210da97580402a5d4813712f03225fe2ed62a061d4ca49cc0220069c41d2706bfcbb9dfc006ed03f41ac1eec0b1063441cf200c64350419e34ab066ac1dad0769c262a06289bc01c2506c8400fb06df0eb05e41bb20613c1cf0075d81c7a068c819e2073b81cf20af062e01dfa101dbc5ac060b4db83060c1e98bfcbf8187a0818a37a72f3062801c2407f06c8001785bd067e4ae81927018d41b38073981c3006bb019f45b35ad001b79062d42b1e301ced4a7076a41cef2c50c025d0d41060b01901b360709800f563270a073b41ceb0aa4a50769c90087437041db000874300418b154e981ce30739c1ce12f8061424061f25d358ec115ff0187d06ea0262c6286246276b7001ba90f1170101e01de15a7074fc18af))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x15ff065901d6e073981a7e2e71341f5076807d81934073912acda818e646333b3fa2eb464007901bfd166101afd07dd01863062d19d018b9008543204192230026151410708c19bd2b83f00b0061ac1a752ba061a41ab92bb071b41b650078458c1bfa0b106707dac18b55ed73968d06988186c1bd060d4186067107898183806480a1c63230ccd8037188c1001be21bf67d3f206fe19bc18fe6c7a8183e07890827306fc01dac66663d070801f695ef326075f867252e206ed97ec236b559b1406381ba48e018018e6019f05801bf706ef4ad2a365d681062d418e4004f81bf50ac06207d99cd080619d9b018fb5e83f00669d8ec1da9006ec4f41bf46790ab06107d95ccc706198183a062bd4075919a8dac18f606ee8006fcd9a81bb5060e43063e4197706f9c1beb00fecb6041da663706ec99b41bf066f06ee99c1b004e86e003658881072d81cb42f9064b803f659416fc063b4013706ee19cc6d41bee6c1f3f72d062a4e3d87ad068f81df25e10a5079a81c6006ea97bc19342ed079c41e22076881d64074f81cb64fb5e552306ea139ad5318ec173d077dcbd9d060a0c069bc5072cc1cb12a4064ac19251bd0eb8408051a598d1de129c828106bd43ae5d60107dc41c7a004c86c01be9067e58953841f3a728242068b44660063bc0079e0f884c41be81af5ea63c2f706190cec1b32 0x10fa0648418fc079cc1f710648c1db5079e55c81a35078e51e94062f83ed3c8cb01c2d06c841b29070ac1e3f06de5cf1cfc2d4c4201b5c943a046da50f58ac132e3b652816be16d001c601a9067501e6a071a03d418fc063dc18f2064a418b9078e83d81afc4ed0069db901a61068c5981294007ab81c68070f8699b8c69469cb481e6c079a01f6a063f01dae079c95ac1a2e078c91ccd0e847506ae96ac1eaa00ca967041d2b06407ed018a6a85c64b041a3c072b98f41bf4076b818b5168062af29f592c11818717e7063b41b2b078ec1b731b71a7a43d62b046a216a50e81064b90ca582c11a81abca4d62b041b6506d8cdc46b06b40533663078ea9d358ac1005f07ec1c3417b17d201e3e07d8018f2079a01daa561068901e28469b75c94b04eb41e610768ee17252c10bc46906ab996382f46f00eb8538041a3152e062a81e3585a743a06dd358ac100ba743055d4ab001761f406fddac81c2d501b2d07e9018a807807007bfce071dc02e5d40130187c0ea54380402e99501067b9dac03a9d50107aa81bed065d41e3d075e41cf15362f213fbad975a047fc1daa06fb803add50106fbcafa55358ac14b3baed95a05695587aff7168106b9315358ac1766b8c543a04006fac7a05a9a98fec5201b21061f01902a550e01071a81ee600cb654041ce9060069a54b62b04186c06af01bba) (cond (Nat.blt j 35) 0x41eeb00cb96704007badf001c7a0638401e0064f401e10a900781ed80071d86f81a81ea007a901fa2064d01eaa5a30c1ebc065f01de8338062fdb06798037190c1006f01c74070f9be41fa0068079f8193207aa16841a64079a01de40fe07a891bd2ad2a41af0063061301eec069b81c36079d868025b6145a9bd801bb071cc6f1be019c1e7f07dfc1e7d064c41ea75a0ba5d64b041ea0077881a620799929c1843f12a41aee281a6c115c01c30079d1f065f16f47064fc1e41c7a127064b819294b833f06e981870073a01fe9063ace128a8d974a053f81c3706ccc698196640f006e5bd46e01c3a071c01f7c064079f81e7a064b81de007a915f41a6007991295f0fa4a706bb08069aae9f58ac156d070b41e717019795ba10193c076071dc490192b064992d4cf01ba307f996c6d71d0e815b657e2dec4c6108281360361011986d06d41e6e064d01801e76064a81dbc079e81cc18b5a85d64b041a6b06c941cbd2b0063915ec1bb5716cd3946dcac8c5508281001c692301b159d079cc1f750649c1dbf079f55d81a39078f51f97079dc2062c8c0708479c0071c88bc1c681b16ed55c079c81f74064981e7c076f95d41a38078f11f563e2079d81db85cd916d41eb406f07c881935281e6c3ac3a225a0739002e9d1810c18b6062cd36680eda738040071946b9ba81e37481b19079bc1c6d (cond (Nat.blt j 36) 0x10a5410804ba019e0078f41c7306cb8d932a04034730b39769b413481dc287857c073ec19ea067b01cb1071b4183907184306b062cd38418bc54b863a042b019bd06da85cc19f300a309711402876067a81837067a01caf07d941881e81f290688c19e2067f53cdaa953258e8106da019bb067c45c401107ae0033c698008e065b0008c06a00307bfc028180025d00806300907bac0241b34009070c40241a80241cf100a067e80241cad008072d001c1cfb006073f80141d3d00407ca00101e6b00506b0040799c00c1f7a00207dec00ed0ba07bd01ef007106f076b01daa0f8101cee17b641982067f019e42932c1ee006d066bc7c81a24002e41eef2034fc076b41ff3070076a41ac1db307fd41ef30ec7c1a01843ae99201061241ae407d941ca0618b41e3a078d18ad7857e41ee8002dc1eed1819c1dad06e00db622041da800edb6505c07bbc1f270679c1e337460a6068c41fef076a402a73e900a990800226168008941abf0089019250088ca886a8073f43000888196900886d3658a81007fc1b7c007f819a0007f419a3007f018ff007ec1920007e818a4009dc7e4192b007e01ba1007dc196a007d81926009cc1bac01cc01c6101cbc1c7001cb99b8072d72a001ca7627001ca65b3001ca5367007add8801ea060b80072881970001ca1064e0047a060c804790659c0071f9a900 0x4010307c2612e9ce810032c19e60030757ac003073073bc00c93c19e2003076064e400c2ec00ce0730a5003069900103a40101ed4a00142d00143800141dc02e95081003075066ac0101a82980101a42a000c2a400c2d80081f640018de06006906106506d07a4651c1d2d067f01ce3071cc20a2b01cbd068981b7d0bf42d063b95063940062741b1c06406f181d2c067f41f2e0a10b4067ec1e51913cc2983068d93f019f5067b41a30067bc1d380a70ed98480406d906106a7c18c18828a30bc101d2a067e53dcb0a9141f220db890ee9ca81067b0bd01a2107cf4fb800a7079142a41c7a0018140677d17182018a042b0ad241aad068c42982a32f65d281066981efe065a051019e907e00ba4320418246bd3edb4d972a041c7601c4186c187c427141a2d082a41aa90a32ee067ec1f373e80166da0a806aa02881b72065ec28c1cb2079881c78063f81c5cea58281181ca976901664d54c48b458061e50901b50e0282407c5a1633182983b2e160106a941a290a007f071bdd06582c1071c019777667f8))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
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
