import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,false)],[(18,false),(3022,false)],[(18,false)],[(2493,false)],[(1931,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1a94210904013ef54210904013cd54210904013aa542109040138fd32109040136fa32109040134da32109040132a932109040130f53210904012ed53210904012ca53210904012af43210904012854321090400a00cba98804007e0cba97804007c0ba97480400f50ed65480400f30ec65480400f10eb65480400ef0cb65480400ed0ea65480400eb0ba65480400e90c965480400e70b965480400e50e865480400e30c865480400e10c765480400640cba9380400bd07654380400bb07654280400b906543280400b707654180400b507654080403403b72d4100600feda70401003fb69410000001fc100feda304018400dcba704006a000008f040372e5c100a06700dba9404020032ea50100600ba98604006100db975040000005f0402ea5d8101f00ba87204007100c987104006f00a987504058036e594100700ba8620401c032dd94100b00b976504059100b876504050f00b87630404802a1d8410107c0261d94100e740261d8c100400db95504000000bf04036e54c100000033c100b874304010021d91c100000003c1008764504054025950810130086542040440219500100f00765440403401d9508100b0076540040000001f040261c9c10060065426040100195090100000013c10065406040280148414100800521030401801484041004003210304000000af0400c84041 (cond (Nat.blt j 2) 0x40262a9875290401bcfed65290401bfdcb65290401badca65290401bddba65290401b8dc965290401ffdb965290401f6a98652904022323298765290401b1dcb74290401aedc974290401f5db974290401eca9864290401f922898764290401a2fed54290401a0feda3290401ebdb9732904017cfed53290401e7db943290401e01e5db976190401eb1faa987619040179dcba5190401f6a987419040170fed54190401bbdb9531904016cfeda60904016fdcba6090401b01b5db976090401bb1eaa987609040164feda509040167dcba509040160fed95090401abfdb9509040161dcb95090401bea987509040138fed650904013bdcb6509040136dca6509040139dba650904017ddb96509040174a9865090401a11b0987650904017f1ae9876409040128fed540904012ddba5409040171db95409040122feda309040120fed5309040125dba53090400fcfeda2090400fafed52090400ffdba52090400f6fed32090400f4fed51090400f9dba510904013ddb9510904013bdb931090401a20ecfed21090401a0fea210904017efda210904017ceda210904017a0ebdba2109040178a972109040176da62109040174a962109040172fd52109040170ed5210904016edb5210904016cfa5210904016ada52109040168ba52109040166a952109040164f652109040162a652109040160 0x13a4721950b0403a2321950b0403a0219540a04037e219530a04037c219430a04037a218750a040378218650a040376421760b040374321760b040372421750b040370217650a04036e217640a04036c217630a04036a217530a040368217310a040366421650b040364321650b040362321640b040335360216540a04033e321540b04033c421530b0402a92a4fedcb990402ef2a2fedb9690402e2fecb76904024a8f72e9da4100b90a8772e5da4100bbcba89ff72e1da4100bb4bf09f37261da410032ba0032a70022ae00227e00b9cbd8aff6e61da4100b94bd3ea61da4100b8cbcb6a61da4100ae49b3fb6e5641009abfb699641009b772e99641009af72e596410099b72a5964100a9099f72dd964100aa0ab76e5d964100a9b6a5d964100ac4ab36e1d964100abcafaa61d964100a948e3fb6e5241009f8a8f6e5d9241008e772e95241008df72e55241008d772e58e4100a8cacaa61d8e41008b3fb694e41008bf72e94e41008a3fb654e41008af72e54e41008a3725d4e41009bf6e5d4e4100a92a61d4e41007fbfb594e41007fb72994e41008876e994e41008faa6194e41009ac9ea61d94e41009e2a61d0e41007cbfb550e41007c3fb698a41007cf72e98a41007c772e58a41008fc9baa61d8a41007a3fb694a41007af72e94a41007a772e54a410079b725d4a41008b76e5d4a41)) (cond (Nat.blt j 4) 0x40429cb9da3b040426c97da3b04046db95da3b040423cbad53b040421cb9d53b0403fec97d53b040465b97d53b0403fdba6d53b040461b96d53b04043fb94d53b04043db9da53a04043bb9d543a04046143c876b93b04043a874b93b0403f843887ba93a0403f684ba93a0403f474ba93a04043287b963a04043087ba53a04042e87b953a04042c87b653a04042a87ba43a04043c987a53b04042b162876a53b040160874a53b04013e87a543a040425434876953b040432874953b040430879653a04042e879643a0403adcb6da2b0403f3b95da2b0403f1b94da2b0403efb93da2b0403a5cb9d52b0403a5ba7d52b0403e9b97d52b0403e7b96d52b04037fba5d52b0403e3b95d52b0403e1b94d52b0403bfb93d52b0403bdb9d542a0403bbb9da32a0403b9b9d632a0403b7b9d532a0403bd3b8876ba2b0403b687ba52a0403b487b952a0403b287ba32a0403b087b932a0403e2987a52b0403e0987a32b0400e687a532a0403ad3bc876952b0403ba874952b04037a864952b0403b6879652a0403b4879642a0403b2879542a0403b0879532a040377b96d51b04037887b521a0403aa987a21b0403a8873951b0403a6879521a0403a4879421a0403b4521a60b0403b2921a50b0403b0621a50b0403ae421a50b0403ac321a50b0403aa521a30b0403a8521a20b040365374876950b040 (cond (Nat.blt j 5) 0x65a9486814605e2014d94cbb73ea6c1015f54c3b6fea6c1014cf72fea6c101687a1fe9ac1015cb25fb5ac1015c2e5fb5ac1015ed5dae1fb5ac1015e4ac2a1fb5ac1015dd69a61fb5ac1015d721fa9ac1015cd5bae1fa9ac1015c61fb6da81015be1fb2da81015b61fb69a81015ae1fb29a81015a61fae9a810159e1fb65a81015961fb25a810158e1fae5a81013c72e769ac1014b13bf2df69ac1014c14d6e5f69ac1014ef21f69ac1014e54d2e1f69ac1014de1f2e9a81014d61f2e5a81013b94cd4ba1eea5a81014c61dbf56c1012ebb67e96c1014976e7e96c1012dbb6bd96c1014a61dbb56c1012df2e7696c101482e1f696c1012cf2db696c1013e6e5b696c1013fe1db696c1012b72e7596c1013ed3da1dae96c1013e53d21dae56c10149a61e996c101283b6bd52c1011fbb5bd52c1012872eb552c1011ff2e7552c1011fee9f552c1011eb25f552c101386e5f552c10138ae1f552c1011dee9b552c1011cb25b552c1012e6e5b552c1012dee7695281012f52e21dae52c1011d92da1eea5281012d21ee99281012ca1ee59281012c21ee95281012ba1ee552810139d2b21ed95281012fa61e952c1012b47921da952c10138662995281012fc7821e9952810129d2da1da552c1012ed2d21e595281010bbb67e8ec1011e76e7e8ec1010abb6bd4ec1010a3b5bd4ec10109bb57d0ec1 0x43b2e62010ecb838043b2e12010f8062790b802e60c8100b97420403b7198100a983505690035948c1243a1d06014e5d2886c1e8fcb6a043522cbfda9a04012a2c036949c1100368c941016cc2a869cfc41d81e07841e559c012662b5ea965da2b041ac4f42a17e0025d95c1009652304025d49c14fe0660096525054850bd69569e5968cac1a96520904db42bd8ec32dd52010ac46a244b9d0e0c8edb6a043fa1d20100fec8407a3f71a81ecbfa9b0719768ac100ecb64055b400f63640a43ea57022c74b621a0432dd0e01783b2dd2016add768ec1b75da2b072fb65a81241d4c8601a96532904014c80c11ef84b653a0421cc820152dcf68ac1317520a056014a949adf64ca811770039832e5920100cb96406592886c153d4bbb65da2b0405a51c3e4190dc403698d0147c00a630304aa4b9edf694a810cb72180405a000dba53043cde3af437621a05d2e54e810843108043b6dd201317620a054c6882c10cb731806df694e81014f9581513237c009542506a550ca414be0743218041d9486014f065b932a0405b10097653054b4e07d1332ff002a802a588c13a133d00a652105ce9486811af96a532a04014c84c107632180658e94ac10b96318045f8c5948281087310804007f2ef000003f050c02e58860174b962a04ac10caa5b552c10b96428043d8aa021d08601001e2a5b546c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4ff93a84f50a97b17a8029484c126100da5240441e00a5cbeda9a0404223fa66e4e6139242d18e0406323e00b984204a0a2cb9ed6b047a92d800b16354e31366a662f5e560029948c1306a06903b2e5e012002a5d141749521a04288706700fe96919992f84c52f1b90d39a8402a548c14a70780cb98480402a611412334056068432e5d20107e07d08741080418403f44b812b3f6136624fda6529046843b6e0e01074077166492d1af05198e08d02912c8257c1c42261a44a000fc46948cc29828d2d44a11bc89d2cdaec4158a58c4af43908943d3a3f6da810f52360f65e200fbc8c52bc2852cc4992c5ae42e61520100a98550589d8ccce6552886c10ec8718047fd4feb95290404ad1202254a500a6525052a9880fb13918a3a3f69a8100da653040369954157747b0076210044d04c84c003fa610100fea840403fae101fea652907aff6a68128321c86012f4110f07da95368ec1da54329056c0388047f0f247d5f50ec8748040321d101c8eb96a04321042014772d7ac01281660703c00ec3b743d5fb0fb12f00fa655050f94abe95042411bb00a620306506882c11e9417620a0432e506010c87418041a84801a00849621a06612886c153953353596cba2a0725ba8ac1ecbfdab0403fb2501004e8df8e996d18cd1a82f51a16f98b51998d7ea594a410e5697da965290402a59541 (cond (Nat.blt j 8) 0x11e51e30b60b70b80b90eb984804a1b221cf83ae55201083d03802b41ac3a14a41b0046a0fe52200eb974043ae5d2010780eb7418043e14dfa3f2de81014cc6994c5a9c40a90ab0d1cc2a94946ec2bc2c46f42b82c14adaa54bc2e003ae59010b567a0b95260e9008854c5ab4690abd3aca944882c42c99845cc06b808aa81e42b4046b6b752f1a252d6a546d1ad73b50c0742a763106e0790ac487d570762840b20be12307113e33767958032e598173296cb95a04046876152c17f0712a462e38690025d08c13350b90e61b91f987cb95a04481bbccc84e41b19d01cbb2fe9ac1419520a07e99482410186c7d0025d48c122732d7293004604385241774621a24646e77306ba43630567227c230615a0181890ed25d6982c10e034fb5d0cb8218047eae3694a81010f07c14805cd0f868056a817e7356227c1a81f4015084c100da525047a07887805d81a486700bc0ef0bf0e70e90e10ad2c6b31d368ac10f3243d48010e13f05bd3e9c881ac1b10e85e9afd9f9ca17881b5700ba9510432e552016b042c17a0b975480500ba521804c0621e21bc0edb8480530a91803b2dd010f40b50ba0b9783b1d06011771abe8fdc7a041f52e81fb1f695281005950c05b90c9bf8c0ea5a40e800a52030403b720811b80c87548041cc1f92fd05d4828107401ac18ec7e52b421d48601975a62b040426 0x15652710f21651680e656d2a30670e31ec1785a57ad0f60f72f9171013889d9eec19daa02a16987e5691eb03d43d958121be1fe0ee51d2e4ca8155add71a71a8013809d16907dc45324e22220650f956226e0ef1621650640e01e91755b21746740e356a2a02687304b65a27aa0f30f476716f66a63600a32130459c4b869451a607653080541c6dc8009c52f56847d12fc7fc1883d94fc9ac3b04fc5881842f47985c96bccadeb49945d05c59c438159c9f5cb52cda8d5fde9c3c03c5485d902d9d6e4ca816b21ed1c5ad9998c85904ac4fc2e5d0e011b917e08753080421d4c601953a20b046c612e54e81012d89a95e9e98f16d57616c1ed5787a00e90ea6fc00754110438432dd0601087510806a59442412401d0c54174b963a046b0010c4081a96320906a54c4241415320a041d94c601172015b87852b07b1de83a1d52011ff399bc288021d51016e800874340421d0c601431520b046e8362f17816973b651a047006e9294795ca9b8d50e886c1973a21b06df69528100b9730043b6dce01011d420b65611b447f1bf4a10fe06b07b22b4ff011f11d15806cd1f86f9281c8ddb1ab8ae09b01f02943f41a9bd91c81e96901a1e07442a6603f07c8e0180047b47353f1b247f4032b707b0a40fcb84804490047953d1b053b6b1382cd1f5da5dc98fd4d7699482410b4a65da2b042c9d52d)) (cond (Nat.blt j 10) 0x49076431806a590ca410743208048ec014c804172a728726077466b65da3b0719768ec1378ecfdb6a05cec05302e45f42670b6060802a43921fb696810fe8718051e9af093705ee2e00b316a5f0768c8eda6a043fb21e0133c1be1ab7f613f16076c0608ea550c641a96431904cf8fd9ad3b3f69a811a20ec643805932e8a81017a88f54a8180490236833c1a15be014953f57a48f14a5f123182a4495fd53ec3c42a84f82ad6b46f89fc4cdadc72a75e373b5ab56748806b248815cc522207531080612594e81da653190404f95e57f14f70ed2385256c3fc3fb2e2010a50a61b927a12eecfda9a04a856f5cd56944e1ac5584c749621a043b25d20156b5ad5f913a0b97218069974cac11370a40fe5b5277feca529047982e5cc60197ca53a04da3694c424106d346f5badb9e5f28ca81ecafd3b04007a1ad2765b207912d6a607d7ed6ba0ba2305b822b53877b73473a73c0b97418043fd6edd258ca81343b25ce01da6510905ce588681181ac1aa5d298ec1749653a07698c8241da653290418000763108047f80194c5c13ae0139c9ec1ac39df801b1ab42b43a84801b56ac7f93a48a5c9dcbdcdc7c15a55c45f45f09d49bca9d6e43d8cd45a45b0b5392141851a02230f306106223d00541010418951fb081919c005a91fc4e72271b8b74da2b0418419c02774e35a71fa4e52250680fc (cond (Nat.blt j 11) 0x448c491e2373cbe06e58d06b01e47f58e9eb061f71cb9881a96302b56261b77300c97438049e09b98f449869a5ed94e8107a0c97318049e099c057a57463e061a83fc481a2332cbd06d58c06a01d47e58d8032e99011f20fec98804b80325d52012686371200c325d06011a116d628003e83ed522e18bbd8e5ef42c02986c43f8186e73b13b2b10702ac5b97fc7b57bb63f2432e5ce01739651a042a83bc3ba5d294ec10a50a600da5350429dd94398a8829805706342a75722b20f6408a4b9818690f57361362ac06b1791731a97f77be5f25fa1b12fa0cb9728045e8025d0841974a32b058fcc26043b77b1bf0cb9438048f4cc818341374383be849521a045c50e548681749532a045d46f03909e4aeea5d0ca4107c084321806994c8241419320a050d43b21060184cb93a0405627439c5ed790bb05b45957b1ec8262627916b16c7e97a86ec6b81ea16e106c8da86d00718949e188dded58ca8de9c183862f3a33773796212f3184587e48d08c1adc1d904201541a20b04053e2f20d8889d5881de15809f993a05fe2f01051f31f05bc3741c78c6f4182817117277e00fecb5045bdba48c07e90a5d9c4a0980d2623a326372f014f0bc18809cd7f9dd94f89f1737e5fc2ee0edc8780403721941060cc2fdc804818e801d0840117c3690ed1751ee1ef5b736f0cb9838046f4182f62630d 0x4d8879c1d4cf87fd9e82fd01ef32e0feb98807fae94a4149a887eddd03a07f85ac7c07ac985a98be59a818b237223b06b32a06c0666746322bd15da0034c84c12a70f71370bfa53d21b04af65ee94e812ab065016f96e02e4a1e96a2062b858c5901f89dc1bcce07e59d07b08f59e8db88dc19cc981a18b8bd5ae87dddc07edc399f9fc803b259415838d6fcbfcccc03b4c941c65ed2b05d703db653290592a07ae016e56cd9f4bc19844f87c84fc1e49c81a8ccddac51f466f1e70b423867536923206232174ad079018a906366b259e4588789dfc4be1f194e810b600532110421cc86012b36aa2a27005b55af159d44e84ec1d49b8198cbc78c18ae77b17b2f10b023467167d303fb25e0100ec984048b003b21c8136200d94a13613707126a06232b1bf0ac6752e86737eb5b56ad3632a13350fc87480488c02a590c11f1007641006993486c1c8feb6a05ccad97b4ac100312f1e313006a2636cc91cf19b8b856b0bb0c81ef961b6102b6d97486c115cbc05a85a212d1e112e06826164c89ce86d828c89d991ed89e44fd066822144f1b415d25946810aaa65d21b0725bb4ac172b016915f99a0aeda804a46f44a81908f552fe7361e11bf63a1b207f2236607b2307f4d2ec0c97218041873342a46b97cc60b9a65da3b041d4c82012677756fd97ba32a072ebb4ec1015f95e1988186e)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5db8ab4df02f4063362d06e2d994da98a418818d8f48f0ce8ef49bdfc4185b71d061d41911acac880bc6252ac14dbdd2e94a812f37c3b0182a5f6da6f53b042e98ca010198418713b97f95f1da6f54b042e990a01018b019d8898f8ccced8d8db709a1fa840660097212047149397fc8d194d454186d7118c9998ccf3732003b595412de88d9892970e4060897b91d14c00629623064317f58ecd817fc8c8cc0ecd864995f9d74524c186b691858c402a609410cb981804a98b73733fb2e9641315f1df82bd6f832e4860136dc9eda7a06629c868110cfe9d354ac10ba743804e0bb7f95e546b52701fa9788fd29f590a81017f996303355f434e27d076520804472dcbaed5b04029940c17735b34f1079017e9562c3315f02233213a424a2367b8201d94ca0100a53250661294ec1060e4872197ba54a05807a0c97328050dd94a815a80ae00e5f35ed62532a060d4be8df57a432e60a0198a652a048b5ebc029509414281f9984a52b048a89b98ac18e166700a6533076994c241fda6539059816e0cd83a1086010c8421804800e8744048c4d9cde7fae94e4126197ba52a041c0cbc1c41958dd69405e66aa2fd062d85b05ac7fda883847bc2989fcd901dcd805bc885de19f166a67fa487c4cc0400feba5042061a86ec8b48e03a59e46f08bc8ec8e9db48f405e45be1696a016a0a427d (cond (Nat.blt j 14) 0x165cba3a045a0294e8c187900ca53b83061e0e884145d4616c01fc5db53b59254ca81061d8e8190e54ac10cb6438045c6d9368ac1167005ab23b65a817eb964da2b0400818f3019c82b5db1a919a0ff0ea4de4284288ab818305a67434220cba62804ad018232ae0018e867066a0ab5da88e9d9989e4ddcfe81fc280ab0182e07e07807907a062c82852a08060a8aacbbc18ac062c1ec140f93c4a81f425d0c60117f550c641060e8900fd65504ea4aec7fd6b04a0018e36650a666b67d3a26611342743723f507a07b2a7060a41e41cc1d01d4a12507898a743a05ea8e0f3062b01ed288036e95c10608cba11ad18e62990a8162a3a421ffae9bf56c1ecbfd5b07b3ee9e8174cb52a043b1d0e01019881f59d0de58e01c41c9e881c01a8183c6264be14063b66107c6372e06733780700717a1143a98cc9a8da0fac9f5ffc1bc1a41a81ac18bf00d532506dd354ac14bb32098a632a041ad8883e0007863d0d9bcdd18cd75f56c8061fcd90f9c1b01b49e5fec1b91d49e1994184e95a51e7b53795317032e9d2010020c2fc063a07566c371061f0d84f918c01a41a89d9fe01ad1c9c910e0dd81826018e41d19acdc18bc988d80f8c1a01a49d5fdc19c18418818dd064ec5a90dd946810653350f2317650a0418310bd4b1019a025ee10063507062f60efd99cdb18ac1901949c0ad3f6994241 0x10ec73b942a040254c9413be576284b418e2003f1ae418273f86e5065a0fa019210aeeda650904bf03d0af8187e0e81e10e91e257a16f1f0225ce94ac1062fc4a8006d0f906090fd419657ea6700b9742804b8818a5063fc18ab4f50e8742805aa05063b838818fc16946e0cb942805ff538dce594a817e84340ee5a01ee12508743280418b901ff818fa066a0fbcab9fc0366e06298321d0a014ef001943c5ab818e800a6505042edfecef0fb0193c06694a851061ddadcfddae419b07fd6062fd2fc0ec00ecb840432b27ba7e24624742a284b952a0400616b20ed302e0d7f83b93e9064e419a227e3818747f6063b0aecf0e4849652a04196e061bc186d7f32ed4693a17007c3adac019ab7f84c92818e20b62dfd818f23b73e7064dc19a027c3018723b47f4063a818f0063d9ec13c9399cb93a13905e1fc8025940c17eb00b650304029505410be00a54350419690659cbbd2f1f81f89ef802948441061a418655e132a2e758680c93fb2d4241060d1932d4a813805c38d0f001948101062e42b4029480417ec3ad3bd064b4197627200a97550418677e9062fc18e706681fb418ff43512d1370cb952804183406584193f2e7060f96e96e179002e9484100ba523041860060f89f9f9002e8c9410cba5480432e94e012bb43943736f061b41d908601178245ccb95bf03060a05d818a8177)) (cond (Nat.blt j 16) 0x11e2327650a05bad90f81802c2d45850b4d8818e443d72a72e0eda94805af48a84b65294ca8177a1394a0226feca5390489d40018fc063e95e83c889889000af720184f1c8419e4067b42ea152010679419f20ba754804029d944100a8651050d1ab44b44004dc2adbf01862433067b019a32e810183c97a652a044ad3ac6b42e608601065d1aa018222bc002a04d0183f064ed0810c019a0067a4b941d418bb3fd062094ed4b4183b06b4ab060bc00a71334c1850d033234aa749652a04183901bb84c42951432067c4183e079064a03f01bc1826060d0183c06798b890b5be81822065f4ff490e35ccc8e80bd018b427d1f784ba52a065d294ac164ba52a047d44a48e43f2d92011f612a0ff060b9d811bbfb29424197ca52a047d5ab84903e0ee43e46a87e5a902e5cca01001f52884a4942a064803d018343f5425065d419be2ba06a062c1bc10c1bc9fe91f11d91d0af01924965a30b05f0608dd2e54a8168fa8eb8eb4488ba83e4491fe8183c0cb2361a66a0063a032dcca013ed001e44951f819ba3a13ad3f1421065c4ad819818ac0f20b953280659768ec1151a1a99cc8f82df654a81004841d51e818f80ec060b0fb4ff4196d066d8ac818818a86e84287f2064981928062c99e018b46b2293f8bad388b062b894be191b91b118032dd0a01063edfcc99aa594c2414a4267 (cond (Nat.blt j 17) 0x4b777065a54c5fc59f5de5da4cc419bd52f7ef7af46d76f7730076420047ea59294ac1060dc2e590e01a96d53b042e58ca0184b963a05c847ddd0e54ac12b73fd436521a051c418f3a96d52b0404ed731739174783a019b365d8c94704606f106781cf418fb23e34196f207b02761375337063dc8e8ee99b4198ce5027f5059858858d21f34dbf41ac4a98005cdd46f73c6f043f4e008cd92c8fe8f06d66c4f8063d8071bbc24f715994e01b7360e517146d7384784e43243366ee4be42e23b068a819bd43d06191df018f498a532a044fc188ee09ed0cc5887bc192d6b157db7da32a04016e611a9cd51d5384c852ed0e93cc1a10c4fd109c5801a81c89f4c1ed34192f069435005b53983857191a5cd11d1200a9657050e018f3735066e1ba41971065cc19ab73b07546d076336063f418ff063edbf5bcc18f9529184951b04e54d41c12cc44b94ab06d429093c4ac97950b4ad01e41bc193117c001972063e948919c19b7335063e1cc91c81970060f9dd9aa97a86fedf690a810772b2064bc1b45e8072673612132c23022f005a1c95cb42f12464731066d10d0196d065bc19a735cdd2cdce5cd4da4cac18eb22e3ae32d0c1c51a418f9063ddbe5bbd4a40194c1411202605f20ff07422e064b08f05dc1b80166402e9b8d9ac3a1c860122f46172e506f49c04dc500653250489c210c8201 0x71fb69a8113f064a00069a82d95942c41a76068ac1e41952edf855fd5f5ef5edd5c5ff418e17f97ef67306461ee59313b5dcdcad3b259294ec1964a50b0401d90c01076432805d9cc9d29461f8125a950a81061f019765a257e73ba42a041f4cb804e273b962a05c84cb09014f019a876e96a543a041a80068fc4d54e87844d01b95d1599a64d38299eb9fc99a018bc728069ac1a78372060d0d99b81ef1eb0dd01a20572060c818b64b07b27b67b006573806606710c064f818fe06c4b10ba73180612e9ce814704a1014dc2a12ed2f1bed284032dd101b7da62a0432d08601478b4da62a05cec3b6d0e01963a50b050ee98a817c181d808d80068d14bd9b418d295e9c19f55670609d5a418296b569b714ecf383b6a620100eda5505f958edebddfcd9df8418a9062bdea4025d880100a962504192b962a50b05295be9bb0186c46e5ec14ad84e0024c84c12f84a673b921a05299890b952a4bbd0c5882c1011c10cd1b424a3065a9bb96e9f0149528c018c80c1518810e91b6dcf54ac146e470001a277665225800000bc147777b0eca9880419e653800cba53054e5fe5ddddeddfc19710c5c14a49b10b4fc82c3b2bf56c14a3370441920001a2206e4fd0678d15357f54737757794a60b9610804019440010639454a30a347da96d42b04d00d421304035485c10019fc06817e4f7))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106a9c1a24537060a81930061a089418363c1978065f8fb8ae1be1bf9da018f647267e32f7e425d0e58ac1743961b04ae212e98e816a900a6325058ca942c17732fe4272b736d6fb931a50b0432e4c60101fe069c1a0aa842ab06bd91dd5423066e049419fc1fd065c1bd8ab596f0064a03e018225cdcd2e50e58868174ba62a05db805a91a40fa4819b558194a883d43954c43e1d0a011397b6402a16a96c819f6066a81924060f018326ec00a95030402a54cc100a9543040259080113621ce550a810c01d0c8c1368239774109005f1d3f8068c44d4186d009743305bb99b07a0193e776000150c941067a19b98d819347b47726f21e6005e03b9eaca649d819b57b55ef064edce590a81668009743104d844bc8c819e776d66b0cb93280401740952723f04fc0689c1a25069b1ec449c193967f27423012d0679407e41731ff1543ef3ed5b04fb068993acfb82066896a83b948019b2066b17b04a801720e85af4fa069a81a230689532703ee00cb974043bc4913f83f9eb82dc7a87ad9f1d2e94e8122c1290678405741fb403802c01aa506ac95c832e58a014af3b54260c87408040321d081430127065c401d9008100764120401d90881964a20b052ac1e4196700ba52505b8969001d884810c76218052f4fe41978065d019726e45783f2570069cfb3f6e28156d0fec748071fb65a81 (cond (Nat.blt j 20) 0x15f807f06c2f1061b81974062899c81c81ac1d190a942c17e900a963505bb0c65502812ac2819ab07a667007bc5957d0bb41a0f381b621bd06789cf8187a00edb5404036d48c16e406d901b62148115ccaa5ce5086817ff076095bc673566336f0669c18250019fa066d99918a01a2a069f801ea1606e106d841d8c82012e70622487387a819fe8547d1deb1ff1df02067e019b4662626068a01a7c017b5d955addb432e58e01068e98f81876062e1be001e62e47a1415b001cc408187cb93a04321c4201009b81b312376215ff72f72d30e4d5a1af4026d0819ea066a94e43997f81a34062f90e922cd6bc5670055e54af00663c00566500466c00366f00206bb005bf060ac6e89984ac3ec1ed2a90d8ae01a0c5320bf068b418b7061a48c10cdb1c3c0e9435673f1749d8ca5486810600650018291b82645bd0791290f9066294c02f41a2b062d50c50d050ee3a42e02be2b6739521a04e894f529c8b4ae81aed06be801d508812ba063ddc94197f3a3319520a05aa8e0018252605b91b4075064430184943d41894b02e41a27062c50b50acdc90c4192300a951304025484011ff061adafd24a2228064cc182d0699c5ac18a361ac5d2e98e8172493a521a04f9c953d2b9531063dd4c9a8474733be2bd065e5c8405b4060806bc495d0617f007042b2b247f1200f006c801afe06780c2b312d 0x41ab106ab4187f7357370688c19ff6f500da54305ce1bb1b981ab406ad84a03250ca01062f419e32ae1246e1060bccf003259101a64d53b04dc9eda6a04183c6f82ac7b401f0a50a3341baf068b48b0567b6e106bd41af12b7a54d51b04afc02594cc100eda5404182a6fe067f000c20019f6063a01af206ab018e2001f01fc1e42e5b8db841aab062cc18f1066e5adc2e0922c0c1aed0054326042f800649c0150c8c10fa643a50b042067ddc95eb418312a100182e061c0a81e9802be4c1d81e56a8025484815b213666e27e7aa06a91bb818ac063a818e006a81ac1af01ae664a532a0419212247a346701022f2bb0736340763327a00097321047f0ba855a6133063ed9ac1aa1065321805de32e94ca410629c18bb5bc73b6ab73d0cb9618056889063f1d91a88006f06e07177b005321004014c8481065f5cedcf56a95fc0258c8c100b9634058f4036948c1a53d52b05c9dcbc1a77061fc18b36a3735643a52b0418f473c67a0019f706206ddddcc024c850100184ab11e41a3357812563d069cc18fd007fc180aac18aa48bf41e1f4c3068c802e548c157663d007f4190bec1d9d71db002e50d4100943120429c0254c80130c65082810c19e463667c06aaa950c4241009c4201d098cd9e41aa9278007d4bcc1b95501b680a106798306a901a6a069a24ca946c11a76ff2b0007cd7694)) (cond (Nat.blt j 22) 0x4362a06bd5afc193b065fc1a237b1060ae50e94ac1067a17e1d98186e0608800e20a12a032c0e50e724760df8407f64321cc60126d1158802550481067c5be48d41ab72721a372706095ea4bcdc0699dad41901c1bfc19e106badd849d80063b81f82fcca438839066f823406ad89c4e8c9ac02e551410095432061f2e528106e981ba856a1106225f2064bc196972306085ffc1aa52604e7061ac1aa96b16fb0b4081ae706afc9c9cf400bd0be0e007a6b06fa526060a17ed7c01cc9c9ee8d069d81a742751cefc988f88f8c0063a41e4c902fc2f49981ba406e995a0f00ed95504d5ff06cc01b2a5ef720068d8be41ab606a881aa66ae67a0b1081bb626b002e8c882ec2f47b19ec187f52a5ee5fe6ff06ca4be01aa56ad6f75230619c9941b2d23b23d0659418eb066cc025908c1964a32b05ecc9941a71069bf2fb6968194cb52a04526e3b853c3e50ec9548043b250e0195cba3a0419b8760060997981aba00be82cc2d59cd7997d9bdc1b212f0069f5a95bbc193d06be432190e01064e0ea402590c412e55e373d06adc01706a806af8b84026a2f60ae0ab0b13680cb9718041a0025cc44115a069c41a315e016d064d5a941abb71d4018e306595ddc3a5bcdb9d6fc1981d90c2013a243a520a0420669c19370e977732201ce9ab10c9db97ac0062d41942a19a42ac18af2325341c19ab (cond (Nat.blt j 23) 0x1942a50b04193a08193c1ab1a9068901afe72c7262722264b700498906484c284064ec6edafc700edc84043b61ca0100490499b907064f1d80306dc8791bf9bb86dc1970227da9640905dbc18e9004882f8491b88193a73e107b98c8cfddb9d98ac46d41afa6680048dbd61f69528106db8cf403660bb12106e9419b76f706db58c98bc1ae973f6eb003f84802e8d94193673a06e901838065a9ba9da8186e1b20819b606ba1bd98c406bd060f47a46c0ab198c1af5003f03f819200b86bc064d1ce03060d819686e8cb9ed5b05d9c186b1af27453d061dc1ae5060ec79c6b8aa99841af3008ac18fe5690ec87280418bd27206a0019240f633f0f70f80fa6b80b45a33333ed2a106f841bbf444fdeb06772dbb56c106863a06fc41b6b06da41b6506d8cc9d8a8bf16a1cec1af106af402a4c84106be09dc029501412753322a462727c27706afc1abd060fd4f5b9daedacdcc4fb0190ab0fdbb2fe96c12782a53f906aa8fe002ae0f00f20f30f10f56b30af27c00b953505e984e4498192406da01bbb3ab0af0ed7285703b32645120ec4002a50d410095430041ae43e2067f802a4c8c106bc49f9bed884183900edb840490ed864805fcd3b42900369484100dc86705ca54cdaf5aec1b319368ac126bfa5432905c95abdab4f809ed83ea2a0003a8394c3a923a281abc0074212054d86 0x400c25c00e912f061d4012e38266f06de9dc0da4012b6eb12c1419631eb7230ae08a1be1ac66d0049c4b04a84a5ba9c882b41962724065d9dd9d981bb0065f869c6a81a661a81af3019a27f86676687e63a10659818f062e1f62b9062c01d908201)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3022 : CC8.value h 3022 = h 11 12 14 := CC8.value_turn h 11 12 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v292]
      cases h 13 14 15 <;> cases h 1 2 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3022]
      cases h 0 1 2 <;> cases h 11 12 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
