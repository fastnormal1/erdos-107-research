import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,true)],[(2765,true)],[(3294,true)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40131fed51090404f2a544241004b7fb50424100fca94109040129fed31090402f2a4c424100497fb484241007ca921090400f598721090400f098621090400e21230edca980400fe0b90dcba980400b70ff0edcb880400bc0fd0edca880400fb0edc9880400b50eda9880400f40fba9880400f20eba9880400ab0f30edcb780400b00f10edca780400ef0edc8780400a90eda8780400aa0eb0edca680400a50eda7680400a60e70edca580400e20ba98580400a20e30edca480400be0ba98480400bc0ba96480400ba0ba954804007a0bb0edca380400b60ba98380400730eda6380400b20ba96380400b00ba95380400ae0ba943804006e0af0edca280400aa0ba98280400670eda6280400a60ba96280400a40ba95280400a20ba9428040501950ca01001f82ea58601001f02ea5460100e06543180403019508601001d82ea5420100806543080400720ba9208040101950820100000013c1065410804006e00fedc00400c03fb2d0100000023c106900edcb20401403fb290100406500edca4040000009f0418803b7288101a00fed950407803b7258101900ba9840405003fb594101500ba96404034400987650402c000007c100987630402c03fb54c100c00ba95404010021d954100000003c10087653040000007f0403fb514100000017c100ba94404000000af0403b70901 (cond (Nat.blt j 2) 0x100517201574051e0137c0481800441940401d003c2cc0383a80348c0025d94c100b23500a23600b16700a16800916900817800717b0061a20051ad0041fd003000003f04022c223133ca9876904022dfed96590401fedc97659040226131cb87659040224131ca876590402221f9e9876590402201f7c987659040221fed95490401fffed95390401fa1f198765390400ffca96439040123ca864390401f41eb98764390401f5fed54390400f7ca954390401e598754390401effed95290401ea1e198765290401ebfed94290401e9fed64290401e41bb98764290400e9ca954290401b798754290401e1fed93290400e9ca863290401ba1b198763290401bbfed53290400bdca953290401ab98753290401b5fed43290401a798743290400edca643290401affed95190401aa1a198765190400afca954190401a9fed53190400abca953190401a5fed92190401a3fed52190400a5ca95219040173987521904017198742190400b7ca6421904016d9873219040177fed95090401721699876509040173fed940904016e165987640904016ffed5409040071ca9540904016bfed9309040169fed530904006bca95309040165fed4309040067ca94309040161fed920904013ffed5209040061ca9520904013bfed4209040772a508241004dffb4c8241004a661cc8241004cffb644241 0x4da21ce54ac100d8e18e54ac1004f210e54ac100dacd8a1da50ac1003f4d821ce50ac100cee18e50ac100d94cf21da4cac100cde1924cac1003dcce21e590a81003d4cda1e550a81003cccd21e58ca81003c4cca1e54ca81003bccc21e50ca8100cddda150a8100cd5da14ca8100ccdda10ca81003bf24b646c1003b7257486c1003e2a57486c1009ca90b246c1009a298f146c10099a98b146c1009b290b146c1008f29f18c68100bd618a546c1003ba10a546c100bc618a506c100becbca1da4c6c100bb618a4c6c100bdcbba1da486c100ba618e486c1002acbaa1e550681002a4ba21e58c6810029cb9a1e54c68100294b921e5886810028cb8a1e54868100284b821e50868100aee1a508681001f4af21e4c868100b8dda108681002990c9946c1009e4c9950681002810994c681001fd0d948681001c4ac21c6542c1002a2086542c100ad4ab21da502c100accaaa1da4c2c100ac4aa21da482c100abca9a1da442c10019ca921e55028100194a8a1e54c2810018ca821e548281001849fa1e50828101f27c879510a040749ea1e4842810019d085942c100194c85942c1008dc8595028101e426530a040708594c28101b316520a0406909944281018326510a0403c1901a80406b403c1842ea1d20100d7c2ea1ce0100b742ea1ca010096c2ea1c601007642ea1c2010055c02ea1d01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x403bea7c964a0403e2a6c854a0404a776ba94a04047f476876954b0404a0ed8f93b04047eed9f53b040237dc9f53b040228a86d93b040260a95d93b040231c96d53b04023ca96d53b040220a86d53b04022bc95d43b040236a95d43b040376a85c93b0403a0a75c93b040372a84c93b04037ca74c93b0403a0a64c93b0403a2a54c93b040364a96c53b040368a86c53b040360a94c53b040364a84c53b040374a64c53b04033aa96c43b04033ea86c43b040368a7c953a040366a7c943a040364a7c843a040362a7c643a0401b93fe874963b0404253fc876953b0401b53fa874953b0403f5864953b0403ff3f6876943b0401b13f4879643a0401af3f2879543a0403f9768543a0403faedfc92a0401b3c96d52b0401bea96d52b0401a2a86d52b0401adc94d52b0401b8a94d52b0401b6a96d42b04017aa86d42b0401b2a95d42b0401b0a96d32b040174a86d32b040172a8d932a0402f8a76c92b0402eaa84c92b0402f4a74c92b0402fca54c92b0402faa53c92b0402e2a84c62b0402baa96c52b0402bea84c52b0402b6a96c42b0402baa86c42b0402b2a95c42b0402b6a86c32b0402aea95c32b0402f4a3c942a0402bca7c842a0402baa7c932a0402b8a7c832a0402b6a7c632a0403a163ba92a040168843962b04037736e876952b04012736c874952b040367864952b040125 0x5494bdc9542904917b01606317a42b00cd90c0ef83fd306532180764c842410764218048b805c1d90c6013d0708807d10d51bd0c5482c1279076310804032f329065210807725486411f31fb589a49c50f8444a0763208050c9442c100c90ca459a19324ec13e2dc9310904194c4201009f07f10854c2c13fe13d1613c1d90ca01543210904032232100a954504fd0ed8df0db894f60065420053cc01950c014ee3fa43400764240509401d90d010ef23d1f31c7fc620032a0ba8638042ea18a0106e0b80b63ed3af375367a95ed4b053b93b13a0fd10b9080fd83ac8e47bc7ac4dc7ec1d884201076321804c85502c1013e4bfbaff72a8100beeebf25a8100be6ebf21a81014d2e3b71a81014caa3b71a810149e1fb65a8100b8f727f56c10149bb63e56c100ba2a5bb56c100ba6e1bb56c100b9ea1bb56c100b96a1bb16c10148aa7b7168101480ba9dbb7168100ba1dbb6568100ff2e9b256c100ae0fe2a5b256c100b8909addb256c100b8109a9db256c100af93ae1db256c1013bcaf1daea5681013abb57f92c1013a3b63e52c10139bb67d52c1009ff727d52c100aaeebf25281009ef257712c1009e725b552c100a92a5b552c1009a2a1b552c100a82a57552c100eeaa57252c100efaa17252c100fa29d7252c100edae9b152c100ecaa5b152c100edaa1b152c100efadf259281) (cond (Nat.blt j 6) 0x42e83848807811f42f42f804302e10ad0e11ff0e000ee8ef0f882e9d920113100653200518cabb7254ca414e247e00a9525047e82c42b53ec2b8c982bc03bd0ca8c01d8c90147b1f40af0a600ee8300a9535051cc2902d038d3ccbf803b31f11f50ae0b60a70af0e2dc9510904bd003a73af064320804190c86014e00a10ba7328069fb64e8100ec8edce80eb0ea8294190842010632108051c51cf724c86410ba7528042e9d0a01a7ed95a069fb65281d95421907650c86410ba5428055ac69803aa3b54cced2a0bddafe6210904e2a4c54e62b04a946ec4dcd8ca8503612692f9487d6a3b65281539943d52b0403a03b337c3a257a5b700fdc5604b5a00fea988043fb26201107a725bb4ac12ea1b443b071452e4e2e8c54d21b046f44bc037b168a96ed3b047cd081290194c8201014d8ba4594cf51c0037237b3a600dc955054a0b8c9dc6b4cd41d0c860124c9919c3e86d860096527048e4ca42ea10e01475a8ed64a0590f54ac1007ec6ef714842414712f2336074310804000c954305180fa003f1514132c537fc4210904aec7e4007307321080658b506c12e6fe432190549099ea5b90ec100d94cfc1a54062158650888ae58f54ac106d6718b506c1c62d51b051c581a43f706a53747500306bd43210904913226200ce718f50ac1c63d52b0403b5494143d47700d42130658f486c1 0x12794213b50a256833d37723d0ba8428057e42d650b546c1011910c90d90b90c18d5d604f41845a85d81d8698fb01d908201244a04a53c8c84bf4a8f19354ac1442843b01d0842011b12675ba3af3b30ba4208077254c6414e836336926b1fd00dc9150403714441074320804cb94f4fe0043e42543b42942c62c50f134605b41b45f42b850096530052cea57b4ec10b30b2714d25934cac10108509cfd8fed0e90dd0958a102c4c05a42a8021d88414d8818f42a083b84f926a482a81a05e003b255413b94fe00dc5330425ad5c8982802bd8c803b74fc23d1a7964d52b0659354ec11310e85240ba6438054f5500fe5080fec1845c52d91f11b86ac6a44a57d97d17b048d7c1793725086411765254fb5331242f42761f20b73b43220b30e95215b112a0bd010c17f8280326108042c0fd4791261245f152327200fe4fecfd50a90acfa8ff4ff0fdc02618841705b003f261015fa0fea878057c900ba8648040219090100da865044dea3b65a81270262a86ed2b058a92c93d81d43a14c0034c84c10bf591e48b071772590a41964d21b044802e990601015dc3f25920106e00f98e13e00da6430699354ec14630bb0750bc0b30bd00fe50e0dec20f112b1714bc00f88fa8f910dcba0a13a24e00b6324042d8c82010b632180450ba0b90bb2b10b62108043d82e990a010803be3e33283204f5))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x404784ac4a64a46b26ab00fc9720403fa5d817548c9a0517d11b859a45f87e82e9d8a010ba763804a3a052b2e60f7012e128d29d2d45e82b84a069d4f13d06bd5999f19a9b94dccdb56e96f06c04f8f9c2c86b804b74a24a02640ad127106995e54853cc8c06b91999e59d59a54c4fd96af725082415a22772f73772e33a7636486c06a86bc2c258f50ac1011f51c52892a11ec9853b1ae8b0fe7618043f9d8a010fe763804f98de0dc8af922fe2e60fea768043a54b250c842410ba7438045a03cd498c8cb0ba7538043fa94e016660f0a54ed2b04928047a4784714731ed62c6386b02374e21e176ed94a076548424100d953504019484010b7621804db0d985836508424113e0bf63e0b5d954329047882e950e010ba761804bd0edb72484241011b11991a11b83c02b83f9d92011bd1b30d8d18b0dec587257b4ac113f5a7011f119d18d0f51e51942ac6ed9a81c83b198c1b41905c86ac5fc1d9a803ac1acfecda4ab54f160054203077254824156a33519d1363651651eb56038f00fc9640419b658842411240fc6218043f18ca01121011d51c918118c1ac5ac6914d41bc394218842010042104043e8553b4fb600150c04142313b076430804cf15dd29658b4c6c15fc010d81f86b8fc0d809d94d714f54ac1146fdb0fc9628043f258e01138962d51b043dd5a44bc4c00433467335 0x12210ff1e93fa33e0aa1f7014b13d9ac93dd3cda993e93d586fa122721070062791adb6a200d964304037191c16be00d961504036588c100dc62705c902e98860100ca62105a95bb83fae1e0117462e00d921104037084c11201b84370ba63180428403298c4123f3fd6b64a7248b403b549010b86318042e19060100d5213050f57b8e84df4030c84c1c42d21b046d1ad04ac014c80c11b03201bd32a2a61270138445f60d4d09c5ad9ac1aab7250c2411a6324012fd390037259c13e22a21a00e25bb56900d5317046fc6b8034c85411af0b9013c98f1391b80588032a584100a9655048ac7ec4f804b04b64ec4b85fd0076213057f91f551e422d1fd1ff0e8dc954090403f255410756646781631351646e7013ad2d92e98e52c93a03844ec6b4e1c7f95e5446e3a63a23a03b82fc2781271720a81e334c46c3bc2f4dc532190453a30e11f91ed0e45ba5b0dc6421907659086412eb63e07f4332a346d0aa3b73274a16f85e60a600dc51304fb806344e32ed37b00ca95104ec0999b899c59943c0af06c4e93550c8641160a8ed54a0420bd1b91b80ba0ef0f10fa0eb001e3658c86415bf1a51a6012ad2bd3812b92f44c031f31a256e37707d24eb7715086413741b70b50f55670a41a842e5e75e53aa3f22601b566b0b9070012b529d294681b919b18d86847f45183b4f3a55302eb5260fc) (cond (Nat.blt j 10) 0x10ba854804052f56b5395ee843d92b07e550ca4198543290438a9f615281a7ed84a049d805396fa7221bd73a0a208aad1a43c19d8052c53452853953f5327390a1679590b10c885a36e3771103ac2cc2f1280de06907fe92109043ad7982f003b648410bc2231ae5e13be0e60bd0be7231ad0bf0e70e8014cd4d14a54c54954d94f14bdcd84f9cf403fa61010ab07d675481e5126c16100fe87404676c6be2a90e242d4270d5f82f42d02d91ecdcc39cecc2dc5fe9fb64a815e10b71c2e07fd9bc6a96f4ee83882e42e9bfc6a42ec38c390052b53552d2a76bc1730b7640804a8801950001076015854f9abd4bd4a84e08d81dc6c41f4700ed92405dcd9a8036484c17833e43e006500c4213047e1be05bc7d4d94dbcbac8dc5b0053a13423223340fc8fd82e48c44bc7e50a8db8025084c1226014ed4994c54e14d4036a54c11312300701301aa30e00d954504694fc8b983c47d661084241014dd4853e13f9489af5a95c944b5cb01ec1b41a51d8199cd124dab5add9942e9c86016ff4c69862c5072292e4014840410cf91e2622640b86218046014c11d0fc06fc8a16fc98804ff5244fd4f94fb1dc804a1c9c1d81a01911c4185aa00365914100d965504685cd9af9aa09cc2d02b09bcfdcfc42c04fc2842b51955a05a5ba82c42b8e8c2bc052c1262240ba861806a57b4ac13e23e60a9 0x15fa3f14bb6a253f0ba821804510b88c86542c1f532109050c8de005b15bc5e34c2b4d158995a5ad9ed06f128c9e4aecba405ac5b75bb73f3179c036a58c17e1442ad9f1dc1886542c10be00ed95505889595ac94d42e9c42017375ef36e4ae5f13ea0e24ea73f0063211048e990e54ac11ada64d52b049e9086542c1f542109069b650a81324016e877a822a0f011584014840c10095214052dc2b1b8805b77255a273d7317a51ad07000fec96043b03a13d4395ecc2c42c9cb1cd830761b02e50f22266b40bf963d51b042d82d4057b5a557d7622f7103ec2dd882012f20065200044e405a757a5a056e5785aa5ae06e5f97297677b777f4784720666315ff5f500dc9530403724cc100da94304037250c12ec7310ba7608044b03d1be03f54a549d3857f9aa19e929cc26e1eb1ec63e1ef18de6550c86411f34a4985421907e550864137070584aca10b646c170057b56656e5a15a463d1e36371e97393ba984321907e50c8641320a7d843a04bac2ea14a013e14b646c1015895ed5f95bd5d55a1189be5e9dabc1b079542109041a7e50842411e7474a7d842a04b94dacbe5cc02ea14e010ef2375f50f12614f64ac1014f15bd5895d95e1aa419918985b36f36fd7a17354e45e73ee3ea0ba7548043e47d891b5983210907e4c842419532109069f60ca8132546da7ed85a04ce215364ac1)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x15274f15a722f1f752916f4274297ae0b86328045c019ae3b65a81fdc9519044c8cc006236326287a25fd5f15fb62d67214bd9b909d8029d944116f37437237036c060e5eac3c1de45e82a5bc59ed3e862722746e542027627b3fc0aa2790ab44ef002dd51014edfb6568132c5005ff624622626717b57dcbc9b809c8182763206d060b546e8fec9509043d8dc0db8db018357a70ec7750a417617777b6ed6775ac5a85a66a10ba6408049b5ca9bcbfb24c2416e9fec9409049b1afa9d7652c126ea74d93b0423f71c9c828805e85f06236266bf2651714367757bb43c0b754380428828c290e8c5e4a910a7aa3e52c1dc8f94b06dfaa16813202005fd40fc41e89b13f42dd0ca0107ac84d93b04eafb23e56c1dc8f95b06dfb212812fa0feb7680405ef5f376b5fa256e5699a9c036a48c17bc5fe65dc9df1fe5fcc025481c17b74b64b24b01372a21b82f31e4fec951907fb254e41fec95490481d48d5fd5e4ffd0a4e9492232eefec510907fb14c2414f93ed1ef2b62b428b30cfc05eb0620bc718d4c092a8bb405e65f45ea5f10610bb6d888e85f88990c9d367457b6f2624531c53d51b057d507f07696334aa286c190a546c11fd3e92b07724ad279632951b042e98ca0112a5716b64216a84fb4f52e677a3ada63d51b04218c4201431950b07d50c4241a6d943a04cd005e05e75c2c51 0x4ef8ef0ee91e9f8c7f479079449d6b95912a95d0d94ce04987bf21764ec1dc8f93b07b23e4ec1060b0dd5ae01f4486dfb2168143e0b75328040098f85880098dde90066466963466f67263c63e3377252b70661ab28182d0609c92b572b0043211043bcac0bc11d423b53b33b17ba1bb1bc5354a14a72640f03ef3f106f06e06d36f070077019898f58f19c072b35622129018250641a9335336fdc9549040325514124f81ffd498db01835dc4321907faa5524136716cdc941090519d657d60d911a4063c634636091f8cbdafc6d4eb0cc055285ba2f4018ed8cded99a58d58f98d9d1a232e2c9f1af80150c9c11b3005421704ea7725506412e232c27a7e15245205264722f022633e1a01ab3ec1dbf46179fea965904fa51dd6cd4ec8a90ed885da15d4883f725964143c3620b843280458ee3aa5281018ad8cd8b49d1ad86b0e8c9d51b418617e47ba2320740a67642265fd018a98b18b5ad46ace894b8a3e47e31a307338f16033e018c58ad8c18b18fd31783242a23caecc9772550e417ef4f84f65e052e3ee1fe3391a3294b0f884fea953907f7254e412757276e733a1ee32813c1ef7671d5c86335675017f58958ed8a0183b2696f427a52f46517532243532a17bf54321904c89cf55a10ca546c13327e043b3b1ea9f54b04e982e190a01b8ea96a04cd04d806356216222b1) (cond (Nat.blt j 14) 0x167bdc42109048d87a18a95b15a16c18b0186b3e006756a1b800330d90009ac08f00113c400d9a0008186800325ab8bd8009ab4cf401108800db80029d94c10036a722800406b66c0037300026ac2ed01aa9a8da95ad81a019903766233b54e94e335cc8bb418e23ff3fd3fb060888f17c48f430bf3b7088ed4bc18761a513e5650b701a91aa5ad0f3753b44e27313fe082f8ed85e1bccbd9c8c32ec1053f41b618ff01821060cc5b05b42f119006776a86a16a36b30660e66b738dd0ecd384bacfe48e97bc8edcc05ddbc8bd5cd88b54adc88018c84810a632180402994d013f01b200a642404182e101b059c5a04dd0fc2dd086015fe0b50b7524843c92b04cc006a767a67c6a16b06ad7dd0bf1cdb4eb12e9ca418b92e43f22335e82345280ba531805ca88992fc5bdba8bb77250ca4142e3f27f75f800943270538c8bc2a50ad48c4d0186adc85319045e04c57538ec8f94b04067767664f08ea06a84060fd2f8cf47851b0e9d5f806755983bf725424106d0e457c5360e543e01a9d467358c06a43706088adca84c8c00c84141578254d003724d41dc32109054b14a97a050c5d01c58e91e1dbf714c82415770113b2b8ec96a05cc0bed2ec00af3c50abec9f53b055cc2f0066a3430f257033c0ba00d9635050d5ce01ac1a8063e67a259a0b0ab67366612752c873210904ae800c840c1 0x400c21d6cc00dcd0ecc00c1cc388ed800c1b17d00099d4006e10806c06095f85ba1a90ed00102340142f5af001912330057802e19101003703d0009b40008401bf01a04d8187406206133fb259641448e52c0192616b2f701b0620650616fa7c2d1c9454357ee7624290a54794e1061f97cd4dd98dacce9d9ace8d99d6edaaf718842413a37f757e5640b8421806e3b2528101bb818dbf1d6f60626ed19b22100eb87404ffbfae996410eb7438042ec62ef4a616300e0657700163c190e6e96e874c4530ab77d52e4a0061ff7258ca410b8643804407a1fa3f8fdc9529041c908d8f4613f3b81611604670ec942804044a60731f38298499de14a51ec18a6479fec952907b27f56c10ea639fd52109044d44e87c8ecc0298c84113b13aec9f54b055f0009ac0bb4009bc0ba8008d5c511bbd1d4c80f9c01083b7150ca4100447c0034ff0025ba003e0a0786b56b61d16e93a307b0f522007c43b062b818a63e7))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 15 700 16 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2765]
      cases h 10 12 13 <;> cases h 12 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 10 12 13 <;> cases h 12 13 14 <;> decide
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
