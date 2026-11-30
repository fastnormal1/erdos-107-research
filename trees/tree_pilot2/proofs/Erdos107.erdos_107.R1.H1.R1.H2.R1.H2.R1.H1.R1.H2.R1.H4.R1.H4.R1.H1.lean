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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,false)],[(18,false),(3022,false)],[(18,false)],[(2493,false)],[(1931,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004cc2e1cc601004b81950c601004bc2e1c8601004a819508601004ac32e1c201001a42ea1c201001b82e9d8201002c82ea542010048c2e1cc201003f81950c201003f0195082010028c03fb71410028403fb694100500edca50403403b6e94100b680372e9c1001e403fb6541002a403b6e5410029c03b6e4c100295200dcb970400780a300dba94040380372e1c100c00dcb85040280372e0c101200cb984040401b802ea618100400dcb77040000008f040372dd4100b06700ba9760400b800eb8740400b600cb8740400b400cb8720400a90b200b98730400a70b000b98710400a500a98750400a300a98730402c0326184100900a98650400a000d876104007e00c876504007c00c876104007a07700987650400780750098763040000007f0403fb54c101100db9530401002ea558100000017c100ba95404007200b875204006a00876570400680087655040066008765304000000bf04036e51c10019c02e1d1010019402e1d08101a00987450406c021d90c101c00b654404068029950010180096540040580219508101400765440404801d9508101300b87360404402e1cc8100600987350403402e1c88100000007c10098725040000000f04021d894100000013c1006542604000000cf0402e1c48100800621010401801484141004005210304000000af0400c84141 (cond (Nat.blt j 2) 0x49da94c84241009d254c84241009cbd0c84241009c350c84241009ba90c84241009b250c84241009a950c84241007b032ea6201006b83f2e5e01008ec3b6e1e01008e43f2e1e01008dc3b2e1e01007882ea61601007802ea61201006f82ea5d201008bc3ee1d201008b43ae1d201008ac32e1d201005a42ea1d201006d02ea59201005942ea19201005a82e9d9201006b82ea55201004fc2ea15201005b02e615201005882e9d5201005a82e5d5201007dc2e1d5201007c832d95201007c02e995201007b832595201007b02e595201007a832195201007a02e195201007982dd95201005d02ea60e01007943ee1ce010078c32e1ce01004842ea1ce01005b02ea58e01003f42ea18e01004882e9d8e01005982ea54e01003dc2ea14e01003f02e9d4e01005802ea50e01003c42ea10e01003f82e610e01003d02e9d0e01006ac2e1d0e010069821950e01006901d950e01004c82ea60a010068c36e1ca010068432e1ca01002fc2ea1ca01004a82ea58a01002ec2ea18a01003802e9d8a01004902ea54a01002d42ea14a01002e82e9d4a01003f82ea50a01002bc2ea10a01005b42e1d0a01005a02d950a010059821950a01005901d950a01003c82ea4ca010028c2ea0ca01005842e1cca01004f01950ca01004f436e1c601004ec32e1c601001e42ea1c601004dc2e1d0601004c81d950601 0x40327feda909040379376a987609040323feda5090402e0dcba5090402fffed95090402a3dca950904036ca9875090402f9fed65090402f2a98650904036936698765090402f3feda4090402f1fed94090402effed540904033e98754090402ebfeda3090402e9fed93090402e7fed53090402e5feda2090402e3fed92090402e1fed52090402bffed42090402bdfed32090402bbfed910904032d32a987610904033a2b7fed2109040338fea2109040336fda2109040334eda210904033223fdba2109040330fe9210904032efd9210904032ced9210904032a235dc921090403282b7db92109040326fa92109040324da92109040322a9821090403202ee98721090402fed9621090402fc27498621090402fa2eb87621090402f8fd521090402f6ed521090402f4fa521090402f2da521090402f0f9521090402eed9521090402eca9521090402eaa8521090402e898521090402e687521090402e4d6521090402e2a6521090402e0fd421090402beda421090402bcf9421090402bad9421090402b8a9421090402b698421090402b4f5421090402b2d5421090402b0a5421090402ae95421090402acfd321090402aaed321090402a8fa321090402a6da321090402a4f9321090402a2d9321090402a0a93210904027e983210904027ca63210904027af532109040278d532109040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100f8772a59641010e7fb61964100fdb72e1964100eef72a19641010cffb5d964100fc372dd964100ed7729d9641010ab6a5d9641011ff721d9641011f76a1d9641011ed1e3e61d9641011e51dba61d9641011dd1d3661d9641010cd087fb6e524100ffffb69524100ff7fb65524100eeb72e5524100dff72a5524100df772a152410109cfd7fb6e4e410119d192a61d8e4100fc7fb694e4100ebb72e94e4100fb7fb654e4100eab72e54e4100dbf72a54e4100e9b72dd4e41010daa61d4e4100efaa6194e41010d50ca61d94e4100efffb690e4100df372dd0e41010b2a61d0e4100ed2a6190e41010ad0a261d90e410109a61d50e4100ecffb6a4a410109508aa61d8a4100ebffb694a4100db372e94a4100eaffb654a4100da372e54a4100cb772a54a4100e97fb614a4100d8b72e14a4100c9f72a14a4100fc2a61d4a4100df7fb594a4100ca772594a4100dd2a6194a4100facfa261d94a4100dd7fb690a4100dcffb650a4100bdf72a50a4100daaa6190a4100f84efa61d90a4100daffb550a4100ca372d50a4100bb772950a4100eda61d50a4100d8ffb68ca4100d87fb64ca4100ec2a61cca4100ce2a618ca4100ceffb54ca4100b9f7254ca4100da76e54ca4100e9a61d4ca4100e9261d0ca4100cb26190ca4100e82a61d464100e84dfa61d9464100caffb54c64100ba372d0c641 0x1016fa1e590a81016f21e550a81016ea1e58ca81016e21e54ca81016da1e50ca81016ddda150a81016d5da14ca81013fb2f548681013f32f4c868101588caea4681016aa61e886c1016ad6a21da486c1014c2192486c1016921ce486c1014b218e486c1016821e550681015fa1e58c681015f21e54c681015ea1e50c681015e21e588681015da1e548681015d21e508681015ca1e4c8681015cdda148681015c5da108681015bdda0c8681015f1486a42c1015e9086a42c1015e0c86a42c1015d9086942c1015d0c86942c1015c8c86902c1015c10868c2c1014f261e882c1015b2486882c1014ed4e21da542c1015a2086542c101599886542c101591086542c101588c86542c1014c54ba1da502c1014fa086502c1014b54aa1da4c2c1014ea0864c2c1014a549a1da482c1012ba192482c10149548a1da442c1014821e550281013fa1e54c281013f21e548281014b08610c281014a9085d82c1014a0c85d82c10149885d942810149085d4c28101489085942c101480c85942c1013c93f885950281013f08594c281013e8c85502c1013e10854c2c1010c91cffb72ea4101395388fff7261da410138d383ea61da41013852fbaa61da41012fd2f36a61da4100fe51a7fb6e9641011e519ffb6e564101197fb6a56410118ffb6996410108372e99641010fffb65964100ff372e59641) (cond (Nat.blt j 6) 0x101aa21aea568101a99daea568101bba61ea56c101bbe1daa56c101baa61e996c101badba21da616c1019d7b6be52c1019cfb63e52c1019c7b6fd52c1019bfb6bd52c1019b7b67d52c1018ab2e3652c1018a32df652c10189b2f65528101af18932f59528101aeae3595281019a216ea528101999d6ea528101aba61e952c101ac9d699528101ab5aaa1da552c101ab9aa21e59528101ab1aa5da195281018cfb67e8ec1018c7b6be4ec1018bfb63e4ec1018b7b6bd4ec1018afb67d4ec1018a7b5bd4ec10189fb6bd0ec101897b57d0ec10178b2df68ec1018cee5b68ec1018c6e5768ec1016f32d364ec1016eb2d354ec101881daea4e81017fa16ea4e81017f1d6ea4e810199261ea4ec1019961daa4ec10198261e98ec1018fa61e94ec10179a61a94ec1018f58ea1da54ec1018e21d254ec10178219254ec1018dd8d21da50ec1018ca1d650ec1018c21e590e81018ba1e550e81016da1a550e81018b5da150e81015db2f654a81016f216ea4a81016e9d6ea4a81016e1d2ea4a81016d952ea4a81016d20eea4a81016c9ceea4a81017f61daa4ac1017e261e94ac1017e61da94ac1017d261e8cac1017d57ca1da54ac1017c21d254ac1015e219254ac1017b21ce54ac1015d218e54ac1017ad7a21da50ac1015c218e50ac10179d7921da4cac10178a1d24cac1015aa1924cac1 0x13f8a65da2b041fc3fa612011c4d9e99ad96f905d48281342e104201a65ed2b06612886c14b800da21304039ec97c10f801d484016b71e939f84c5fb63f6b17a9a54d21b076950ca41a54da3b052c959a993b4ac1074321806e3fa9a813ab5b100667846000a54250661294ac11267766700b8421804aec0000002f051a4f9caf41d9486016aa4f01b800ca72bb6628163c4e40b76218046ecec42cc2bc2d9486016604f601be8ba43fb296010feca68043fb29e010feca88043fb2a60100ca9810400000fc132400ba76405a958cd7c56a56e49ac6fc6ec5a4dec3e42ad0d403654d4100d954505cd54c53e4190c860167cd95432904f9c2e950e0101aedcafb6ff6ac101addca7b73ea6c101ce5c9fb6fea6c101c97b73e62c101c8fb6fe62c101c87b6be62c101bffb7ea628101af32f6a628101aeb2f6a1e8101bdb25fb5ac101daf21fb5ac101da5d9a61fb5ac101d9e1fb65a8101ac32e369ac101abb2df69ac101d8721f69ac101cfdcf261f69ac101aa32df65ac101b9fb67e96c101b97b63e96c101b8fb5be96c101b87b6be56c101affb63e56c101cc61dbb56c1019eb2e7696c1019e32e3696c1019db2df696c101c9a61f696c101b96e5b696c1019c32eb656c1019bb2e3656c1018cf2a3656c1019ab2df656c1019a32db656c1018b729b656c101be61db656c10198b2e7596c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x52950ecfe4facfc4efc2fc18038932bd173b6ca85a04380036549c12a72a327900d9321040365084146f7fb39ae59c45f6db2a568100d95330439839c1c92957dd6fc03aa15416bc45d892eaa1bb56c1669142dd9060143c0e50e673c0e7943d21b06953b4ac153a0001950401648521a06553486c1a85ed2b054d400065212042bc9a4192a57b4ac100a9525054c559c034c84c100d421304194c8601732da95329076a550a411fa1aa4c2dd8c60138c5948281436521a042dcc42010b4310804aad100ec1898ff13a15e1b89a1036e028036a5541415b404e63fa60014c8481060ddfa1ce40254c8414d5b9263213e1304780eda87805fcdb9c6eea1b656c15ac758b02d9086014a54690b764380406b723300953250403aa54c10771e933700b763407fa5502410b73218045d88d051ad321ce8132f506488bd9f404b87343866b022c22e072332da95409045cc02dd91010b76428042dd0860132a001825da95209054f04b2a3b656810fea8780403270b76328046e96c82d94ca010f95376a5221da9530904198ca0037b00fe98405c98dc97a0ef92a99b97c03fa1d2011231f90e10ab535063743952b05488c919e92d868aa5b54ec10b43218042e58ca012fd01a32c7be62a117f02a84803094a87c956e41cbd8291280065ef57ec3fc036995415d898fe0ca803faa5016369948241 (cond (Nat.blt j 9) 0x4462b7630f80118818a109dd87e18a05e07a82f418ae7a26e86685620be0bf526018a439cbc4fdc4dc06ea2386280e70e82f20e93f200ffc8ad8bc4f818b572156b6f31a14ab1f70fa1306212e912c7bb00c984205ce8fb0fb83fb21201438652a055d141760765328040294c94127e7a40be3e60f1019698138062bdcf5bec4b1bb45ed3c55bd4ed3ad2947c43d1be43fded4b9cb52b27d00da535059981d4c86010bada6532906df194e81076531807694c4241a53d21b04f5ac53ac65ed2b041d0c42011d299ab003ef0ec0fec988047e9388599399bb83a4182b7b67a66f400753000401cc8441317520a06e3fb1a81da65309046b4c973a06d3194e81973a21b07197a8ac15a1002ec1e03b10dd486811f7723003fb2de010fecb48043fb2da010f70f1060f948d2e51bd0b4ffc6e50944cc60f60f30fec878043d152bc2b82ae102a41a16b8024c84c10094213041a5de81a81ac9907d01f41b01e41b41b81bc1c0be828000ed12f4b50f21a33fb4ff0065210043c0aa928003b6a5412b32b74696eb6a31af503e83edb8d9ec1cd2e58ad7cdbc4199ddf6a14ca41da854290470fb0ae0fa0e2b4c853a051c11a9565bd954109055bc2dd04201c85ed2b05d214868101dac2e150e01268d943109051f41c0189ce14868101fe86e58ed8fc2983b198c4843faa6201060ac025d94c14ef 0x106501cadc9c1a8e246ac18f65bd5735294e74e31ed0e07881b01af06137336957753f00da94305723e2607b026e0b75218043f2d82011ec00b7602047950c72fb69e81622a75d92b05ea5d8d6bd4bc481ffdbec07247201c24e05c6907983264454e001b00649c6911ddd955a4926977147f1f10056fe3bc0b9521804193823d0fcb718072dfb5ac14ad5611a001be9bf891ab06489db818ab062a51c9d81cf802a1d54100a9755072fb6a6812616736714771ef1eb1e9383f2dca01768064985e4192833222063a66800b8524047c402e084813200fcb218040062c419326f61760638c2e92c86e11f8947629ec884a42360fcb738051bc036a54c166a063f0b4b600ed955056cd3949e4bd57c4fbcba42e188601a86d52b05db5c94cdcbadc076432805ba00062a9bbc5bc6c42cd2af2fb6628146e00da96305ea48d599dec72faa62815b60fcb768045060a72fb6a2814a000da85305be585d2adeac88d8ef2fb61e811e8008bd985eac463d63922bea8f95b072faa1e8101e98c8bfaa542411673bf01b885a01c83fb2c60107006f0a35c18ff4458418ae5ab4bf46f2294751a30fd63b072363005321004398014c41c1008532504a1232a22a007700d5325056d40364c9c100d52130721bb56c15e2b4c863a0403b64941c8ed95a058ac390bf4ab41d8c86010119daf518d5fc26ed)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x16ec5b23f03e26e60063213048c1d95d8c4d401d8c9016bc37e37836837000b952505ddc02a54d4176e22f06588187ab7da95a042e94ca013fc2b2b7ed95a0419c3b2dda017c47b6a85d93b0468d8cd5a5186df694a8100af418336bb064f55dd8ac4b9a1fd3e53e15f75e50707ff1c18fc71d0cb761805d352890810e16819d1ad8e8832e14e010cb854804279f060171061c1db001f57e752d57306021b170233853a92b04b018944a07dceed6fc1a9fe4efc193750adc182d6b57a31f37e552b2a34d223162b57f5a32375832dd8e015d5e872485ac1488d7f8ab7da84a06df6152812c18aa061f210aa42c16f574aec073272cb7d832a04bf4056a064dce0615765f60619859dd8803b33b7b7da85a0521c7ed7d832dd0e01b7da54a0550ea4ac136d854a92b0418726ec42e2b085da42a04072242e2f285da32a0402720b8521805f9d7cc3d8794eb56fcea419250ba5218049e8a91fe9a894f81dd377e4432dd52010cb72180432dd82010cb764806dfb69681465563637a85d92b05ef1dd05b7ed85a0614f64ac1854d93b044c8183172d006d9cf1ea09f851e79854329047a295364ac106181b81aeadf610a8127f01bd9bc29760ca812e1009a89901a4b215aa9db616c12c186162b43901ed06b9cd14b018f95a85382ae060e818286ba6b47247f812900da843056dc9e432dd4e01 0x176cb84a06a550c241114c4027a060802fc4acce802190c4107ab84d93b05ee832e10a014677a306b00a8c19f8062a1ac15997c0cf1fb94c0ab849c18ee7f45fc3e23e83e60ed864805eddf85eec036e19c11685f0061881b818fe068890c11a9cd1ec1eb803698d41b65da3b04ec0b801836060f1fd032e0860106ab8d932a072fb65a8137b0019b5065bc2d803b6e1c100edb72041a419c18e418c81790bd022793323be26b7b8163060e8581ea01990a018f600196e26b6b567d5e95a75792ad52d2280b76208049b8f801a2417f5bc6f02260fd00b7612043b2d86010018818bf2032dd8a010cb732805a2656af5e35a1325b76ed5b06ddb656c1b76da5b054902724061f0187a5782a40f953c0003b2dc81063a828d0dadf58ca8128014c84c15267a87a67346ae374b76d54b06df550e817b40ed099f0dc12f13003b937e9964d53b04fe9fb10b002dd09011fdb7ed64a04736a67464da32a052940067d90badf54ca8100a953305699ab003b54d4136d5a10e62d3e5ad5e8c3b6a62010638018b046a062b2a574cac14e5a96d32b076a550e416ad7e1335423964d52b053e01d9086010019b62395a62f200a983504df4deddb5ddddc43fd69dfe45062d41b8f9d086df64ca817667643683367f4b7ed96a0659768ec101ba5394183f12d2750001d8c8014bf4e763f66f2320019b5) (cond (Nat.blt j 13) 0x418a9001878067e5d816e0bd818702b30b11d1c93893d0186c12b060e01836060d10f81970460da5f93b0448031d4ca01344fb1fb616813802f20e106390183606e061d019f5065a1cf16d0186c3ba0682760e7632804ed4ec51b49e42b0032dd88112500da855052ec28802ea1401064c8182c00a9321043fadda017e6da8f93b051dfae3e4ec10c7521807b2ff6ac1c7eb85a043fb1da01001821067a018fd7a71282e5063e41a323fd7393f3060d418234bf064e52c402a50c4100a95310402a4c0c100b7624059858bd5a4e85107152e3690a814b0532065b02d25528cac13e500183c2be062c018227285a00619018f2068ac036e8c413fd3f9067fc3806d0d38a0eda32806df68ca81b8da32a043b6dda0137976ba32a048f02e4be9fe942cc0684a877e56053c3402a4c14100a940105c8914dcb00290c8c130192f38eec5982a5d7e13df00ad018a67f8064a864fe0cbdaa5768ec16eb37723b01489fb13f1bf15d019ffb86da5b042e18ca012b006289fd0192600da8350418352c32e192010cb862805dccb7ef47947d0e7621804776eda5a04eddbdddbb6568195da43a05ff41923954da3b04eb84e41f107b4b84da3b05101fa0a9818787ea0cb83280460746f1b8da43a05fe018fe2c400292e36a4e813666ba22a00e9c18f546d48036a4cc10ed76280431d8860139db6a5681 0x403b54941431520b05fac1d8c4201963d21b0400688818be36012f065e14e018e2064d81a650658018ba065d1ea98898a018aa062a14d8bd0c9119938818f2062e07c52e849c2cee1b54ec10c863280435b85be0ee066c83bf6a7d4ec147107606626e007a418be06987f6a5424177b07406426c001a3d065c9ff05f4ce8192c061f82d81ae0066c0193000a87310418a75c4067ed8062dc1875400369cd4107b00eda74040062914336062c18881a3b0edc87804196d66d06a8819f33736a3c86da5b04e3f4135fea95390418752d7219f4daf6faa628186b932a06a57d0ec12436e192014ff0c187ffa954390419a8010cd4857dc4840061e9990da863ec12d061b93e0a67a1035d88601637068b819637ed16e32b063f4186f0a706ac418a900db835041981b406a7069d9fbd7bc1f7ea54c241078360062980068a9dc57a4c9c18a15f32e40e26128d3cd4943b71da01061f04ec186846e066811c04c53854a93b071f6a1681004983c01a670019c19e4061c01a25064e9f90594c88187c063d19c803694c4108f841a42f13b44d1030006788187e3200ef062881938065f81a2506b80187a67e069b4484afff6a54e41a95d43b046ac18605e45c187067053622f065e03c10913c97a03c93b81c460c8621806e1b4cac186ba32a041833cbaed3b0401e0c8ed96a04399de83a65934cac1)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x16a063a17018ee41a590e94ac106ac8da64a06e3699281069064ee12e94a816b2019f419236295b1a96f53b053b0fc8484193801bd5acc9b5ae49b1207a007069d080a53b7067b0f9493e8065c09fca0e172a76c7f85ec5f26327ec062a018a400872160403694cc1c86d52b056a43964a53b0419f0298c1ab898daf0d07503fb219641069b803b7208107e3b00679721b656c100d9645042e1fbd8a5c84eff21b652c106c988fc2e190e016b50668c4f54bc192518036a5181c8da96a045ea59294ac17e6357d818b80eba96f54b0419273e10019365203a14fe273066a12c002a59441068941aac67b6a12343b4064841a67c8eda6a041af36a407226d2c036a584106a0ae06784197f064ddb9dce58858e550a815be643952b042e988601776061b82e990e01c86d54b0699354ac108642180418ac5fc470a6d942a040065f08a41ab900fd951041a2962d7f3675068f418f966f3a87637e5064a53ccdd13c499928c1af1065c419b3067e59ecc4fd44192d56d4fb33f63b5ad5b728900d95230650f54ac1843952b0723b652810cb84380432108601b84d52b040060fdfc4bccbc89c8066637f73a065e16a2a5354ac12f1060f40324a95d54b04bb18cc03b55141068a1699fba58f50ac1a96d42b041966036590ca41f9543290403550d4146ea96d54b041d90c6010658258f54ac17e3 (cond (Nat.blt j 16) 0x51850fde8c19a70795c1aa70698419ff066dc19ab23462f5e557b00db8530418b831eb043204213b5953ba2b04615eec32e5520118ab0006ea419e71b0064fd1fc03e94d410019b106de5bcd0ec19a1a95432904a2c2b406ef581b6e42e06e9419e34e76fd47519bc50dc1c4f06abd9d4187b066bd4a45009653705db04a403b66101963da2b046a4ba406eb4949c1a6d06da90a803b261016ec43206c2819aa4fe064b87c01b72067c95b81aaa670068d10d0197a06e8019be4e2068b002550d415f35730659cfd0fc7e950ca41a98432904f882901d13d6e3655281061c91d11c2e1368ac11200a3964da2b0723b59281575643da2b04006d810801b77066d52e5b9c19e106ba5185bbcef09e47ecfda9a07f6994241fda652905ab021948201069e7f69482415a60098cb001b252032b36c1aa871d0b92623eb28fe5ca06067b0242e6f427f6e651e80182c2a3068a1c899a01a7c27b6a060186a03b2194e412b1641aa669b260202dcfa4fdc41419ea069a1306ce426e40630ab001a21067f5f1b87797290609418002a550c1253b96f19886f05e018f66344b84b612906598072373933127a7eb0ae362001aff009865304197700a9653041b62065f1306a8140b13e3065a819f83f123a00fecb207b2194241290906c419fa066e019706be7727fe5ba5b456253a00a95230402a540c1 0x13f9dc85329041a7f0747b106a0ec873804eb45a43b418ae3b16b632b060cb21b50ac106ef4af0a0ef0eec86da4b043069e81a3253e53a86ca95a04f4ab47d5598560619df841a7f3b70018300eca98807fb294a4186ca54a051ad7dcfc81b21065e4197786ca42a07b2bf52c1001a5e99f6ac06efdde91c92d14061f838dfc0183a0065430040190c8c13f04a2dc8632904db81a270b863180509cfb400642de84f37e06ee84e82f9facfa0183546d06e911991f979772190e41061c8fe418743b6fd953290419ffa86c95b04193e76cb95a04186decbfd9b051b403b69541067a48d8032e19c13e23af52aecafd9b043b2a1e0101cc5a47006f9debdccc1a2532e47b4797bd5290619419e100edc8604ce81b320ed8638047b8743a084321805f9019ee067b03b21d2014b128ce10f81a2d06d22e3b25a81849653a050e01821064b42194860101ca51a1cad1cc19b906cac1bbf067f5485fec1a6d06ab41bbd141bad069a419e9437652a04193a06080d981a02e10c6010ec984804180072746f066d41b274fd06da0e53f539065a50b5e22b4201244e3c87da5b0403e995410688cd983b21c6014a263a066d818e4ecbfa6b07b2fea6c10cb964806a590ca410cb643806d9368ac1062e859fb3f69a8164cba2a043b190e0101be0f7c1baa06ddc1a3a067990dc1bae6fe6fa00a98550419eb)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x43281c3913d081aec5ac4fb1fd068b0a89ae000e23003b7204121ff8180fec19347ac4ea241868070ddf9077f223bc86d53b0721b68ec1068c81a246e0060f929c1c9eb8ddf21b4cac186ca32a0419fcecafd3b0401ab1a5001c6726e06a94013800dc863041bf4093b81af55232b0070b8192b26506be46a06b9ae418fd12712227173b001bfb0b707e4e0070b41c2b424060f81a3a43b7ac063a81ae418506ed01b3c06bd81a3e06f941a621c1baa06ea01ba27b64f84f41ac3f157e00ecb9705ee44c06b01cd0fec9659044d01820061b910c96438044d04d578dac419eb2b1001bf707a0709c183a437063981ae000a7651052ec1a357f33ff070a02c81bab4f77ef12c1a83ec0600a8441bd0068f4032e18811f3fecba59055dc02e194c1fecb6590480669ca43ba52a058d82a03b6d0e0164ba52a043b05e83fda95490405b86a63c4d419e0730da9f54b041af901ba8bc7f6a54a41060fc9f80068d0197e066883c04dc4b05069803c7f6a596417a927c001be70600a306a7e00ec872804ef01bf81780fc4ab068c418f53ef4ed7b334197b065fc1aed1340ec84380495b067e1c3f82e190a0100b864404499da12981a3a84ca52a0721354ac17aa065c10ecafd5b040125dc86429049dc19b3002ed0d9fa1d98c331feca549061b294a8101d06fb1e9d1fd3841b754c032195417fc 0x13a82753b202dd364ac14a47613761fd069e579558c31d08601a84d92b071fb6128106daa10f64ac100c50dd6dd764ec106de41a213a246206ab4dc81ab5069f5d8c32dcc60126b0b853280403b61d0126a06ed83b6cca013a527e06bd59a4d8538c01cdd0e9db831fb6968137457737000506c57200a06ac40241abc00806c9c020186c007061bc01818b0005063e40101962003065e40094b806d9754e81b7f061e5ff57bd4b01975063cc18a95657e90765208054b50801aaa06edaa6148241068849edb8d2e002550941067e133f5064b0f070816c16b8e1d68adf654e816210edb748041c7c258a94841a3a43b852a0432d08601072b4d952a0404975184d4c548dfd14f01aa2274061c0d3ef06498906fe96a03b218e01063a5490196b7bf06eb5aec19f1061fcfdd79419f94b006bcd7a53b15cd6b41c3406dd41ca53b61370ecb74807b3f66281071d5d2e54e81d96fa5b058853e03b659201068c03bcbc85c818ee00b354a93f1fb54d41a7b26d061a463e8063fc32e18e01063893f419647b806e99ad019ea5be067c81aec5e24e556c33f5a60edb738043b2dce01b7d952a04eb15c4020b525061d0fb019607ba069906ed9b00181c320097657040141c2e00986550400c1c3c00306ae80101abd00306ffc0081c240020c006efc1bbd06fc81a6b1b95257b97bd0699c03438c1c23) (cond (Nat.blt j 20) 0x418819192651e10ea4ac13e90d0949c41b73da8f95b04073d1b6e150a4100cb854040069c81a703b61a31b300cb9540432d50e01001ec384280294291c06cfc19bd3e9b7d954a04db8ee5ee0efdcb0f94dadde16501b2652b3f4060c8183a060fae1b656c1322066f41be7069c4fc98f71fb65681071d01a32068a819fc069801a8406b8887f006b764341a6a00da921048e17b610f68ac106b001d82dddcc1c377a706adee17652c13343b40cb85280402e1518106a88f001d82e41e8036dd141b43d92b0418403b21d017ac76c28872006be93fdbe81c7e06ae1f98187213a4ac1b84d92b04032e118122c0cb43180610f646c1796ffea54ca41068e8e8019505b11772365fe0031d50e0130d17b06ac0df99068e9ca800a9065d59ec1c2706a94006500db75506dd764ac13e1b54d92b04abca941c2306a8c1a7d3e5663001802a81a5f06306406a62463000dcb81056dd8956c50881b7506cb58e58d41baf06c94a98ee4df8e90ee8af4cc0de81a372700608dffdfedfdddf5bc418fd761ecbf98b0509cedc19f8067c019ea067881a323a92af00da913055667b75d94b05346a5a3065f8ea8e10031d51010c7542804d06a9002dcdc50669c306fecc5b1f6952815a15ec226001a737b5637b7da42a0400777dccdcdd34f3a53d92b042e94c60112a17652c106eb01b6a0698a14f646c1 0x1dbfa98a041a2106ac42f01ce3b85da4b0615368ac1b54da2b05e36232f36f00dc75707b3f6d681c54da2b041dc00ff1601240a23a3068f8f06c5ab1354fb75fd80218c8c17f906c942d543c183d2ee0e76318056a94310904e9018819f9b8d943a04013e0fa13b13906ea41f4df81a392819d698032e19811fc12f075aa1d50ca4122872f2adb6552812310076434043b6d8e012b14f14d8ee54a810084323040210c4c106be52200072a8af4885ca000f506adc1ab53780ed9548043f9d8e011fee7fd95a0439d50e01003bc3c04a01fd8f2e0f64ac14034914254261519119c3b1d8e0107f328003b4ae07a95310905db2e16810085312076e14ca41004904801983e504bf7ba06ba871913fe2432852c31d8c601002f81aa8069b81820831920b04ac000fc1200bb0620f5312edee83b654e01066ec02614cc13f8065638542a04a0cb831805ec81ae2b85d92b058e1486812a90c9d4dbe610c42412a4007c419ea5508241318420a0400b10b906ca4ab0d86e3654e81002dc2c82b42b81b81b71067bcfec1b65072f4e871db656c13eb3f137d7ea73e7aa3f706ce14f522fd2fb101c6e7be06bb81aec06ba01aea641c2cb7da94a076a3e52c13ea069f8fdcfb400a906d84be1f9c1a79401cff06bcc1821181a7300fda9507b3f656811763bf54cb92a046ec3b150e01002903981b3c2f3))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1854b83b04017d1be1a11791a2177139077b9141db8e070b03a89bd4ed1f5afc4810841828629953a32b041aa94270cb8418058e41ba2068d2a54c82416a40098541042ad2d4607641080431d906011439dd32e0e810edc7480405f7062bc2ec1b3b005be106482c1418320a041afe0a8005b85cc6d01cfb070bdae5af4dd1e9d4c827f97fb67a3730658cf364005d05bcd9c48d7ec01734ae4e47f50689cd99ac0016b167172129070b01aaa4b6741d60066f1ad9ae88071f81c3673e3653af4a74ad4393790629818e27fa061981b3a4b3065124060c0182cc7db83a0431cc8601060c04fc01d0c4810dde41821061dfe550c6414b406eb9be04b44dc01a54a4c7db85a053903f401ab070941aa3076dd077d6b236552810076436041bed0054323054fc3dc386b953a0418393655eb201aa106cbc1c818a13313320069459058836e18e010c86318061ae552810c864380432190a01064b4be4306d8fea5482415ec5eb56b004d8bd212e54a810db843804017b13c0728099ccfa9540907ea550a41073fbea50c241064a41cff7e1369fa94209061ae50a81168060b54b8ca8192b060ec013117013513612b0ed06f802803b6dd6013a900edb7405c813b50bc1f16ec1a6a0ed7538055073dc36550e0100a954504e7b97e376b543a040250c941fa943290650e90ac1943a20b042f81b62678 0x41c600b75328071d764ec1008b48b08c48a47c07c5d07881cfd6a9f841d3706efc01d48441303b1d4601074f41bed06fd41d3f7ad2b87b573f5b377b5b432fecaf95b0557706a3074e01be06fe06388b06ee002a50941073fd0ac1be9072a41b250ec743805d3294a8113f650ca4106ff8ac9ab6df2a52810079d4077ddcd96841cac7a8077c1fab1d7652c16aa0b75428041c26007ec8848807fc7f4790794895ead1077d1ccd5f81d3306f8ded5cd41beb074d56a5dc56a8c944e81bed074dc025484c1281a782dd999e41d2e06ed9bd018b8062f01ca0072a01cf07a000d975504eecfd97a07b1fe56c106e840365094100d9325046929d7652c14f00b85428045e418e706ff46981c37a74d92b05be41cf406bd001f61ba1b41bb1fb1b71f31c1dea7295747ab72b725074a41de312600d965505cf01c7c00b7642050a76d95b054fcbe03b2d9201ecfda7a05de1b9c1bbc06ed01d2612b007c46c06d06c46c86d41e2116c064074ec18de855b81851fd2c01c3f1330fd43463c6f22a2060ed7559b81a6916406af41bb77210ab43b296509438c6ed95a0439d90601630631648321a06552886c106daee1768ac1b83da2b04395932e0e811481c01a91ad0c6521804706389406db9388389484031d90810ec7648071bb61681ecfdb7a043fb1920100698a2ea5504241382ec02150481) (cond (Nat.blt j 24) 0x41c81dc1e3a7eb7ad7795e47fb075c5dec1bf97756e0075d41bfd73b0648c1c41abf616bcd0c1db176806b856071ec1c77071d41cf55c1dada75d93b051b16c41d4da8023f2282292612692c1d41e387e5595d5ddd789fe5de41ce5073b5fa5fbc19c1b611402dd5101442dd0c60157f543921b041cec5ea57906bb01be65eb065366009849808808908fc8949947f01c41e347730f6a50ca4115aac1b3a074d0606b7a65bd7f47746b9075b81bf6734063e1fa81b2a5a3076f0d901c3c070d81c38075e819c5c41bc022222323f23e23d06a06f7a5078c9dc56f1fcddcdae01d6d06fd5ccc18f7074bdf8c02550c41074d0bda94209041b270779c01ff22023a06c7e0356901e2f76e5b97f0075981bee2c1ca23018aa007fc8e47e81ac1e2716a1320629c40ec7538043b1d520106ccc1ab36a40768c1c7f008e08dc7f07ec8d08d81a01e2b76a0789059c3b1d8601064bc1be54627bb215fc1841aaf06277d5b47eb76b6b0075941bed72b063bf1d764ac175ca92a041bb92e12e27b7072fc37365710b75438041afe481db0070b001f61f72332320637b7115ede77907899d956c1f9dd9dab01d6106fa5c9c18ef074f41be5077fc01cc84c10718801d4c9811001f31f423022f681aa86c181dd81e237625ad7e47646a9074f81be6724063b01d3a06f881d207b4077f0540611cc41c6e 0x1273077e95c818a663106ad81dba1d685bf1cfd26fb069991d36a4c82414a3065bc1d330ec864806a1b4cac1ecfa98a041cb2a95fd3b04026e26c2ad06ac01d2a076d018f2063d01972773074b81a3c07392a1b54ec143c00aa8ab09ac9989a89b018899c1df21f5301cfa3ac00ecb7405ee7fb1d9641276fd95439041d2d061eedf1d92810c76428042dd0ca01068c9ca45ecfda8a041aa70748418e9064fde81bb7f64c8241065320804027d2e04342e2064b01daa4f1067a802362612600d1081cfd073ec18317af6240699c023527b589fc8f89f003b71c81181a6b06ab41bab06af418710638d7f1d9120639419ebc7d964a043f803219101441a29649532a04fd01a6e072c089c187c84d932a04023423823a279078b97e41ce4075f8196010193e062f802550dc173e061ac1a272a2072b57d90a01877062fee1b68ec14b7008c48c88dcd2362735f6079983941823077841e2b073850a8df5591af819a1774c76ed5b0402a4c9416bd953da2b041ae80c76408054b81bb92f900a9203052b819ea4b1008c08a88ac8b08c4377b069cc1ced097c09e9ae1cd818b5079802fdae5ff4022f23026b189bc1a72073b01d7600da984041a3b069f41b7b06ab57bc1861064cc18b3075dd7b1cd031d0ca01066d818b4066e81ca2c7d864a050f61b64ca81061b0026622a22b22426726522326b)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x53a1de42e54ca0106ab002f70ad2b72b1078f4e3f7081b6b063a5fd01b253e94aa67600bd8ac0ad8ac42b0ad4bc8ab41acd4fd6381d3cc18a23f6673181b3407aa99d41d601ec4a973d3a373e0a3136953a92b0654e94ac11ec5af070e81c6e06dc01bbc0a3953a21b054bd4e54c84d19214c68113c13600bbcbc4ac4abcbc0ac019884f8633cbfec7a053b4187c0fec728040321c8810fec748040321d0813ec064c9f066c019307b1069e81d22074911ec252b7fa66f06ac80111e41aad074d402a02a82e9078c07381dee075901d382fefecba39044062ed9983064bc19ad064b54a1eb81a77074851e21ae94e8100a9ca881d3547a13472e3a206eeceb8007c2a62a53b852b5a44795a10ba3218041bad001e8a84a80b8c9fca909f99078a81df2076c01d68061d0187007291efdc6e57b52b07b44c197c073c1cadf841b380fb0eb764805bf03addb2a568107abc19b872036aebfd98a041c6536a0feb648041b6ab6ec85a041dad853c92b04027627c0732bc27b2b827427d7eb00da957048d41e2206a895e818ae63925cc05064884f0b060069a184342fa46e2fc849532a0419650778ff694ca4106889ea81ab42a507bea1d294ec177e073b41a25469077e402772732b77e6069f83b6a1a01062a41e7906bddbfd295d893c42e550a016fd481a6c072f85576864a32b04027426f2b3 0x1111c12d01aab6e3079ac02f8461ae94a81073e72ebb56c100bf83d4bf0beccf81a4bd57e82901eed076a41db9070dc1dad078841cff46b7e4a95d42b05cfc1bbc7a952e7297aa1bd86ba54a06e1b692c17fe066a9e941ee207ad01ca8074b32ebb52c186ba42a04078ce03bccd4197b6f007a8c1b216122403b6894100da624041c7d072ac029880c10c8620804206ed51841ee906ec41d7f571001a3a86b952a05b941af7b86d52b041d7c001eeb2e86ccc01df3065fc1dab070a41eab00dba230550f68ac1863ba2b0454a306ab92942075e01af2060c86b06a42c8032932c5ee1b552c156843c1abeda5209050e400e032606ea91f41ebe00da527041d7356500d3200be079c8196a1c1a24077a81976063e889d7f9afd59cbe4196e066e92bc1ce806ea1db10d00150844107aed79c1d710086423043071b04dcff10e14868147c00029480c1069952b419fd4ae00730bf82e0ae9ae41b307fe3ed4271b207ad81e7606cb81d6c53e2f3066d019b8766073d802a508c1079e41bb7954da2b041c660af0698819fa4ab431a20b047ed5a0880008be01bf40022b876400ae8ad062fb0b22bc06aa81d2c074f81d604ab077b8196c00a9541041b2907abc1d650c1dff4ae324563066fc1b27074cee3694e8100be032b72b92b806a9c1d3b06585e8818a54a8074f41969074dc1ebb0609c1b29) (cond (Nat.blt j 28) 0x6a1354ac1079c0033b33a337241e253ad4418a906a85f9c18207667e600dd81f8ce41fcde8ce0ce8de51e85065b01e243ac4018a821f8819bc73106db81b263be7fc06dd03b2dc6010ecb728041ffb07fc01a74068e01c81d74075c81d3a068a81e60362a86d54b043cd4a4ecc1ae107aac007a33633507b37533012c07880ea0c0629047be066e1cb4899efcec1fd81efc07bb81b26136566068b01e3e3603620f2d95fd4b06a1b50ac107588033307707d12933032d373077f4e94907e8c1ef307a841e3f077dc1923063fc1c7f074ccfd4186f061c41e376f277413c2e4061c91cd990186333f00cb75706df2a5681068941c2b3f9075941e633fa07ba5def2bf66281dc85429041c33070c6dfb216810eb5438055bbaff2968100cac1d44841f3a0c1eeb077bc18f700da952041c760619818685f163f66507bf819fe068f81db4074f81cf407b8819e62a0001ccc90d943fcca01b4406e9dec43da54e90ac107507bf188c1cae073881bfe06f901db20765ac5a40653108056981a41c61232001acc941c019a86fd3988425a5337066b019f8067f08c5ea9fac1cf006981d953c41ebe4f07af066d8006a3240fb2fc06f3643236200aa07bcc1daf0669dbf01db30789c1eafdb8632904cb878464b9069a92ec1d200d4d01af47e4066c81826091d481e40e806bc12f002f9068076c41c6d 0x1003096076d800d1181d000c5f1b07200314d16100237e30ec0010f88eb400c1eaa0032963fb0032c1a7600337f065ac00c38ddd400cc062b400c1a24006069bc0143909b0014ee52e4014ddc18e60063b65a7006101daa00608dbdcd00181a80181f2b00606d8801859c18ad00516606ef801c6065fc018ea01c740053a7073ac010e88025d50c1002b41e7a00da0e942b42b8d8ce904fcda41e333bb7c18b706df5706dbdfc419eb76009ca1cb01b7506edc1c2972306eadca41a3b07c941e27079c41b251c1ce53ed4c00ac3670ad3a813e3683a70b2078c8ee9e062d967f0067a9cfd2a13065e8f6681c6075a0f983072881e280f712406eab6a18ca4107bcc1e23224071fcd002a8d94d98e982c0e952991078c0ee1c07da01978359985101c280b954380418b34dfa41d2f060a8f8dfb419e722427052f530069fc1e6d36fda864290448000ad3a2068c53b488800a63610a73a237f3a137d33c1383623390ac252881e2c3b46018b041fa819e473907d901b700098641041dffb8c964a04ec03bcf836a58ca41061a4dac3ec2e58c60100fd955041b7f07ba41df9071d43074fc1d334f2)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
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
