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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,true)],[(2765,false),(3294,false)],[(2765,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401310d7654804012f0c7654804012d0b7654804018372e4e01004d0372a4e0100000023c10dcb83804012f0dca8380400ed0ba983804012b0dca7380400e90ba97380400e70ba96380400e50ba95380400e30ba94380400f607654380400ff0dca8280400bd0ba98280400bb0ba97280400b90ba96280400b70ba95280400b50ba94280400e80c654280400e60b654280400e407654280400ad0ba93280400e006543280400a90ba97180400a70ba96180400a50ba94180400b80b654180400b6076541804007f0ba93180400b2065431804007b0ba92180400ae06542180400770ba95080400750ba94080400a807654080400a606543080400a406542080400a206541080400aa1803fb7141002a0400fedc3040000007f0403fb6d41002900372a5010018802ea61010018002ea608101e00ba97404007600a987504007400a987304007700edc6504007600dca640403402a6194100b00a98630402c0365d94100900b976504006900d876304006700a87650400650620098765040063060009876304006400dca54040000005f0402ea5501019009875504068021d9541018008765304058021d914100c00b6544040280299508100800a654004018021950810040086540040000004f0401d950810040098735040000001f040261ccc100000003c1008763704000000af04000027c1 0x11e9fedc5190400b5cba6519040223a98651904026526298765190402651e1fedc41904026123e987641904023c987541904023f1bbfedc3190401b9feda31904023bedc9319040237234987631904023298753190402351b1fedc2190401affeda21904007bcba621904022d22a987621904022dedc5219040075cba52190402249875219040222987421904006fcba32190401fe98732190401bb98632190401ff17bfedc9090401fd179fedc6090401f91f6a9876090401f9175fedc509040061cba65090401f31f098765090401f316ffedc4090401ef1ec98764090401ef16bfedc3090401ededc53090401ebedc43090401e9165fedc209040163fed92090401e5edc42090401be98732090401e113dfedc10904017998641090401f2e884241005d661884241005e83b6ea601005e02a0372ea60100298372e6201006d0372a6201005c836ea620100280372e1e01006b8372a1e01006b0372a5601005a82ea61601001e0372e520100698372a5201001d0372e120100688372a1201005802ea61201004f82ea5d201005f037299201004e82ea59201005e037295201004d82ea55201005a43b5952010059c37195201005943ad952010058c36d952010058436995201004fc32995201004f42e995201004ec36595201004e42e595201004dc3a195201004d436195201004cc2e195201) (cond (Nat.blt j 3) 0x403792f5fedc8590402f3fedb7590403752f1fedc6590402effedb6590402edfeda6590401b9fcba6590402e9fed86590402e7fed7659040325ca97659040365db87659040363cb87659040361da8765904033fca8765904033d33af98765904033b338d987659040339336c9876590403392b5fedc9490402b3feda9490403352b1fedc74904033132ea9876490403312adfedc5490402abfeda5490402a9fed954904032b2a7fedc9390403292a5fedc6390402a3feda639040323320a98763904032327ffedc539040278feca53904027bfed95390402f8a987539040165cba65390402b3a9865390402f52f2987653904013fcba74390402eea98743904013bcba64390402a9a9864390402eb2e898764390402e698754390402e9265fedc9290402e7263fedc629040261feda6290402e12bea9876290402e123dfedc529040236feca5290402b8a987529040125cba6529040273a9865290402b52b298765290402b5231fedc4290402aea9874290400fbcba6429040269a9864290402ab2a898764290402a698754290402a9225fedc3290402a2a987329040221fed63290400edcba632904023ba98632904027d27a98763290400e7cba532904027698753290400e3cba4329040272987432904022f98643290402731effedc9190402711edfedc61904026d26aa98761904026d 0x100bd6e9f18ac10129261f18ac100bc6e9718ac100bbee9b14ac1012861db14ac10118a12ea4a810118152ea4a81010fa0eea4a81010f1ceea4a81010e98eea4a81011ca61e98ac1011c261e94ac1011ba61e8cac1011bd1b21da54ac1011aa1d254ac10109e19254ac10119a1ce54ac10108e18e54ac10119518a1da50ac1011821ce50ac100ff618e50ac1010fd0f21da4cac1010ea1d24cac100fde1924cac1010da1e590a81010d21e550a81010ca1e58ca81010c21e54ca8100fb61a54ca81010b21e50ca81010b5da150a81010adda14ca8100fb152ea468100fa94aea468100f8618a546c10108d0821da506c100ef618e506c100ff21ca506c100ee618a506c100fe21ca4c6c100ed618a4c6c100fd21d2486c100ec6192486c100ebe18e486c100fba1e55068100fb21e54c68100faa1e58868100fa21e54868100fa5da15068100f9dda14868100ef4c995068100f8cf821da482c100df618e482c100efcef21da442c100eea1e54c28100ee21e54828100ec48595028100ee4cd7fb71da4100ccffb6dda4100cc7fb69da4100dbccbffb65da4100ebccb7fb61da4100eb7f2a1da4100eac7df2ea1da4100ea4e9bb661da4100e9ce936e61da4100e94e8b2e61da4100e8ce83ea61da4100e84dfbaa61da4100dfcdf32a61da4100beffb6e964100df4be7fb72564100bdffb6a5641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014efb6ff16c1014e7b6bf16c1014dfb6fe96c1014c3b27e96c1014cfb63e96c1016c261fe96c1016cd4bfb73e56c1014b7b6be56c1016bd4afb73d96c100fdf2ebd96c10169a61f716c10169e1db716c1016a2e77296810169adf729681016921f7296810168adb729681016821b729681015f9db729681015da61f296c100f8ee9b296c1015d61db256c100efee9f196c1015ba61f196c1015be1db196c1015b61dae96c1015ae1dae56c1014b21eea5681014aa1aea5681014a1daea56810158e1daa56c1014fa61e996c1012f7b6bf12c1014fd2efb73e52c1014f52e7b73d52c100e96e9b152c1014de1db152c1014b6a7195281014aea3195281014a6631952810149e9f195281014aa61ee92c1013ba1eea5281013b1d6ea52810149261e952c1013f662995281013ee5e995281013e61e995281013fd3f21da552c1013d53ea1e595281011e7b6bf0ec1011dfb5be8ec1013e51d7b73e4ec1013dd1cfb73d8ec1013d51c7b73d4ec1013d197728e8100ceee9f18ec100ce6e9b14ec1013ae1db14ec1012b21eea4e81012aa12ea4e81012a1d2ea4e810129952ea4e81012fa61e98ec1012f261e94ec1012ea61e90ec1012ed2e21da54ec1012da1d254ec1011ce19254ec1012d52ca1da50ec1012c21e594e81012ba1e590e81012b21e550e81012b5da150e81012b993728a81 0x4b961b690e810763108046829531a06a5710ec14f9fc4310904a1a20eda97804052e00ca95504032950c13ae86dc53a07294c4241531c40b061b694e814e83aca95dc4b043b6a62010000000fc167b42c52e00ca855042ea1520176ba85a06615086410edb768042dd0860112c00b754404000ca655044bc2c55c400874328043b5d0e01432651b0420c84201421650b05887142c1087421805d3718a81017ffb6ff2ac1017f7b6bf26c1017efb6fea6c1017d3b2fea6c1017dfb7f2e681017d7b7f2a681019dd7cfb73e62c1017c7b6fe62c1017bfb6be62c1017a3b2be62c1017afb7f2e281017a7b7f2a2810179fb7f2628101797b7ea62810178fb7f2de8101787b7f29e81016ffb7f25e810198ae3729e81019818ea63729e81016e7b67f1ac1016dfb5ff1ac1016d7b6fe9ac1016cfb67e9ac1016c7b63e9ac1016bfb7f2da81016b7b7f29a81016afb7f25a81018ae1fb69a81018a61fb29a810189e1fb65a810178ee5f71ac10188ee1f71ac1018857fa61f71ac1013c97fe1f72da8101882e7729a81017fae3729a81017f16d663729a81017eadf729a81017e16ce5f729a81017d97ce1f729a81016be5f6e9a81017be1f6e9a81017b61f725a81017ae1f6e5a810169ee5f29ac10179ee1f29ac10179578a61f29ac10178d78261ee9ac1016917861eea5a81016fd6f261e9dac1) (cond (Nat.blt j 7) 0x51884a92a93a9d96df721681b6dc85a042dd502010edb63804c90b1d5d019484201943210904194c86014ff0ba7538043b5d4e01144cc00ba7528043b5d4a01a75c94b044bc00bd4340fc6f275dc84a06107242c10ba841806a13242c12018c84201f943219054ca106c1432c91b048b02dd4ca0175dc43a040f94210905087242c1521840b04899d7710a810b75218040377618540a042dd84201002a5c8d2d035d506013ff1d6c43b56adaf4a1e10a7d7eca5a043b5d8201dbeca5a04dd836d50601fca920904ae800a25a53ef63e3f71f307907a4271af15ca5506813640d8721804184bf43a7f2950a4101bbc1f96847bc1d41d908c6ade0663f36eb3eb009765305be5689ad190617ff2a552416a467a6a20af0e57c3b6e6201703b61ca01279b96dc5b0500edb87806e1b716c15b290842413710b8621805007632180618e90ac10ed8638061b714a8186da42a044533471521c40b06a5710ac1337021b710a81069fc4210904180780056d06a13d1b387b962a06a5b10ac1b95dc4b054e00218cb2a550241c43210904c85502c158b98056500a954704185864f985b83b61c601323ca95439059972a50c24123dca95429059972a5082412ab0ed873804ab189d8d59972a50424100ca94504e997cc1d884201073210804bbb290c86413250ed86280402e189010b86328042e084201 (cond (Nat.blt j 8) 0x5a813a9ad9f0604fe06173f63e7f7062063797c82dd50a01b7dc95a04a0b76428042dd8820100b762204cb4019480010edb628046009541305cd41f6a53706c1952c10b059a006752f14b317257165a4bf72072e2e16dcca95419058b96e94913d8c98180fbaa53142c1a94c51b05a96c542a05cb1e2c21c84201729641a05ca50c681641c50b06d93146c1643c51b042d90ca0136a1821cc820178ca50428172f012760598076432804d980150c94165a321940b05cac03af1606634ad6790dc9428040325d0414bf0dc7628040372dc0100cb76705bf4ae91f14e8019508010dc642805bfdb9dbd53b76dc5b06df725a815f44ea4bca94c53b05896c541a06df150a81a9c542a042cdce550a8172272e66a5b152c1219640a048650c281b64c50b0590f142c10b6431804cbc0150c541087321806a7150e81329541a05bc8062a7310ee3b8127576006541005e89cec2dd9060100b7612042dd8860100b762404adc3b6d86013b800a954104032550410ba8628041f528ea1b716c10ba8728043b6a1e013b047a0b7210806db6a56813f40b5017f44ac3f4032951410766206eb7210f74b64f65fa72c5ae53a4e44a2474a54c90b04032a48c1a54c93b04032a5041a86c94b05af9ad1a982ea18601066a85c94b042ea14a010ba8538044852c91b0614f24ac11c92005f00fe0eb5ee438724 0x13be065320805ee2610c8241f943209042ea10e0144025fc87a018625e71048d9d42bc186454533518ce5bc4183d1ccdddf1ea9eb9f99bad4d418216ed7fd1fb1ed0d267f62b0f11e92fd2f90fa0fb122518edd4a815b212b7b3004fc49801e55e40ac06185200a954504cc42e190a013346ec060e02e950a013317767a47e06e552f7fb5a1060f1be5fdc010840c11ca13120032551410ef232a1042410e26ba0bd4660085413043bc3c03137096a57e5ea83ec3e800fb0fc12022e01b85fc5bce610842410ba8428044ab2a3e52c11ec1bec94210904266f0e11202e912701d75dc94a042dd5060101de9ec9ef06d1add485fb54bc18306b97e9545f05e42d42d908d4e4b8547be13317b382ea1c6010ba873805aed08d032113716e1741e57b813b17513c3b12c69d4e4313d4ad184f91ec5b45944fc5a109403f251413261fc16216001acc5c9df04bdae5f945e45bc5e919c7f51fc2cc817efc4321906a1b10ec101ac05a4691f892a32948424113886da52a045984e0ff8813aa86c42b047dc582a57f12c1006a018246ab4f57e112700ba87005ab04b06e84c04c5481ef1388036a54c11a30ac52f5a70aa00ed984044e02a02ea18e0116313f3f113101a9841a34fa181f4036e1d811e301a91ea4598fc0032a50c14fd6a51a040c2effca94190436dd8a011b108076317d57c0643ec)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x42f45cc18e30ad3b906080182e72f77326fca8541907f2950641a54c31b06953246c1ca54109042e150a014ef738542a049e9af9aa8019040011640ee0e90eb7628048bc7b86f001d884410ee0ea68193254c8641b85dc3b05ca14c681fc95209043b89d42e94ca01734b8eda5a0694f706c1008f018b663b0781776e90a90793ab3ad7fc7fe06088183a061916ddcfdd8418717ff2508241942c10b04d2a572f26d00ed8740650b706c1952dc1b048f05e4036dd5c1b52dc1b0471670c4ec9a9d76a5281282800233062bc1868a86d95b06a17652c11344b8628541a044b8022f37e73473200fca95049848cd6a49e58b45a418a83797e273b6dd852dc1b06dbb61681241e2df6a5681b7ed85a06a4f706c10feb768043add8e01218f803ae150116f0eb54180443f67f100187e62313f6b17b857f5ef3af7f00eb752807250c864100eb874045abaff26281683fad8e01001ac1820060a0025040411fd061dd7f191386aa0e4061e5a36a6cdb9c98187270db1ec5f8d5d08f1c81cd0183212c12d589fca9109052a4412e3071340db75280419c1e97988f1f9c4d55164984321904591206203f2a152411f916dfca540904000fca85047d57d04c15b08d16d1be1c89cb0182a00b8523072a148641852931b07f2148641124fca93190449c7d436dd8e0123062600db854044dc5ae614c8641 0x1074320807f14c8641a86c53b06a1314ec10d8632804494c85942c1326510a041d084201ca951090610a546c10019292b862f23c7bb063b46f48e48fd8b58ac01cc848132000eda8407f2a54641fca953907f2a596415ee4ac0618ce998ca546c10db87280402e1c8810b7632804bc2df6a5a810edb7280402ac7af5f9060e9895aac19281732c36550a0146017a52810361cca012314af1265f31696610d864280459d29802a87ab5f5061907108a05061a9a9c5bd0f44bc32550a015e0060d45d8186b5e816f33c3b41367646f063a62c00db870044e05c4de44f05d84fc4ec5912a44f45945845f8588187000400954220418665212a47a75f1060c85cd0e5a8c5ac18685e516c2250b87218044dcec0dd9d818d98a04d05b85cc58002a25f92e1062dc3bc2fcfcc3c0406700dc87204eba1f150681625009fd9f82ec6e83b02f0fb818f40618418a75f62be063e418b46f41244802ea14011b00c6d6df6a16811b12e06e01448ddc82f8190027c5f377f7a12a10db760804ab8af15c02802b949836d50a01003982d818ee0b8a54dc1b0418ad2c6a89e018f26ed0fd6770b41b33e75ef2b75f377d00edba506dfb6968100eda52049e81b803aa14011ab00db7550469ed53706c16b50eb5428043dc03ae1581fc95419041c0026e063a1b8c3cc2a99b44d42ec2acef43d5cccefdddc18a3) (cond (Nat.blt j 12) 0x15eb10181fb8dc54a0650b146c17b301e060632c51b05ec400c1e819c694067f3660609c18690aa07e5e55270610649018a3964c53b04194ccccf8182200c950304c87142c14122ef00d89ae4e8437219201061a0032e19c1b64c53b0418625e422a0648419b90b476a0b7432804d9402dd944107b07a0ed8648041819d5ff4186100fca9105836e2e42c1fc1cd6eaa5bd4ec1c96f53b053e818f764c9ccc837f6a95c50b0400700dc93280403f24d41621950b04b83f0c8424186dc32a04006e060d018682fa077079fc94219043b610a01b8dc94a042e10ca0184dc63a0610e546c184dc53a041d0c42017e6631c50b050a58c681a96c53b0418e40618ff25886416051630019750609c863d3242a8072381861fc964390440695858436d90a016652abb8dc96a0406196818ea001970064d02ea1920106084032a54c12fd6782a1065e5998da0036a18c100d86440403f255410650d84328058d1466e362065fca95290419bf2a5424108fa800659dfe4bd89e819018330d86418053b99b07649321a042dcc860147f2a4ca414ed4e1b7da93a0436e1d20118cc4006581fd819dfc8bbc9cdd060b190a546c1061f9994e741811061b86c53b0436e1920132d0edb7480402e1d08153143d4c84241321950b072a7d4ec1062c402e67357a77e97fd063ec2ea1d2017ee4e00074324041d0c8601 (cond (Nat.blt j 13) 0x1ca9310904e778063a84c8fe0c8b2a54c2411390698019f973336e4d0854c2c1216530a041d9086012bf36d63a2aa0e40edb7180402e1c481102910b10a2a57f0ec1a86c32b042ac0062fea5728ec13bb77aca9532904bdf28c84241a95c53b05dadc94da21b68ca810ea5770ec10a53ab0a456f00187c7e2521c30b06a570cac167c0018b73e51273b27710679cdecae59b4ac4ad49ec3a1d2e18a810f7426531a047bb2a190e413f837b864dc3b061b7152810609150b0c6c1003d0488eac1a251207b67223ea00dc87604371d520100c765105ba419bf062a5fdc1a24062ac18ad5a16295a50076326042a43b61d2013670ed8708041a96819a99f0390014c8041203ac3c2a57146c1005210104014c40c10e63b47ea36a372620cb9631904932932a36e379863dc1b054cb042c1061cc0067b818a03740bbca53219042ec2e4184df0c8019f80628418b3066cd00619714c84241fc5320904d8c38003f295410e13ac06b2ff321103a023223231b73670ac375062d91c89377011accc32a5886410019e73762fa066b4bf0bf818796e3066bc19f00eb7a10ba754804029d9441067c019245f387b963a04032a5941a96dc5b07298c86412f93652fa6b500b86440613698e81062002ac2a925f2061c01c5a9818720629003150d41237064b93d4b13f37f2f51c2c82d1e1818a9067 0x69db256c12ea1706d2f81924062c0183a0ed764806a1724ac1345485e5487242c1b7dc53a040314c941014cb246c1063eddb714e811b7001a72464062cccfc1ae0069e403f724c147844da6553086c12203660638c9165a85dc2b0725484241648521a04043e06ae018bd1b37b9065ac1a73ca85319049c4dca14e486c1853c21b050f410c8420116806a062ee15370ac10654a4230010e01ab2062dc6b5ecdfdc18370065320042d94ca011f83a31a856b430a53c91b0418b2061e1098c4281b6dc95a042dd08201fc9542906553042c1291ec1925853dc1b04898042e06aa15e48b95fc19370698c5a95f4196f06a8de951b5ea5fb4187d0065310042d94c6010dc5318042e94c60107b0b76318054f8d84cc50bc18606a03b294c8241365748532a049fc93219064cb042c1932c30b048950e418f9063ac3fad9201329932dc1b06a1770ec146c1f6854d93b050880a85c93b0615324ec13ff01eed7777069d800c84001230416320a042dcc8201060d00314c8c1a53c92b042dd0420100b75340418226b2748531a0655370ec1009210507f2484241b7ed95a0418bf43b853d92b047980068fcab0fb9eb4dc818f1063cc1a2513706418813b5c94217a128dd1a9cdd8500edb8404dd81a13821ee59281ca96439040063b402a54d413e97a8407fb2a4c824163dca9531904194c4201))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x50233345d51b82e5886014b9b8da94a07298842410609cf84da62a04f454a8006cc538019a10064325053b9fe118c19e20679019f606bd01af6065f018b400c95230590f14ac1843952b0590e54ac1b7dc64a04bc819f7228a96c52b053b10fc3eae77192810b9421806a5314ac1069a98fe50f14ac143e0f71a877c0b8421805392a1314ac184dc62a053ec3b610e010001d0c8c10076436042dd90e0100b7634052e46e804ab060882f81b20069ac1a3d5fa70832a4ec0edb64804606bf4187f060f56b4032948c100ca533042e948601269f95210904a4700129419665f4515063d0e84e81300b764205154cad7d419ad06ae478019e5068d81af97fb4e306bf81b200669c1dc192306d0095323049fca8659049d46948d019797610ad141a46c02c82b9a00c932504ee0c9da0a5064e184a3748521a07f2a14a41011f97bc19a7068c019ab06acfe54c86412b1ca8f95b04ebc006bc019bc47b5ea06ac17b06dcc88824193c28b06406bd418fa066901a2d065f9fa01ab434187a06bdc713f00b6524042986a254c842412370b6210804b3018ff2f54e90ed762805db7256814018b9001aea066d91d57901aaa5e61b12fc0eb76480402dd9101064d02dd90201006540005a06380db4db036dd9201065e41a22068c019737bd06aa42e9d92017e64ae06bace9cddd23a230886a1b256c1 0x619294ac15a21794e879087142c16b14ed001ba806db92f41d90c601076430804aa94d52e41bb1068e01b6a4bd352f92fd3101d908201005420305e7a03cec0c001a3506d9ddec8edd00a9525050c5482c1ca9210905481fc0eb32a190a415774bd864dc2b0468419fa543c20b0402a0068b8fef2a590a41105a805fc1b7640771168c54210906a1b152c117a56f4b5001b76068a08a4183e27a5254a92f827322f06ad57e3f258ca414ad2240b8643805db058c824a06b940068954899c53e402dd94c1276061e01a26060e14d1588186466822a22b0db87080436d90e017f8fca52090592e94a8113df54210905086542c1ca9f54b041abc001b6a067f13e59a07f51f419fe68f88252c2222677c1a36001b6906cb419391fb067ec7f0183126d0054321044f93b93dc18f647b06cb91f44e11fcd220ca95209072a548641436521a047b0c59482810b96318072a58ca41068b97932590ca414791321f07b50b86318072a18ca415371b3863dc2b0539819ba531c20b04006cf044eb46f06c891c51cc19ac353e8192c067b81838061981b67068890441a2812017b47412d4e04757b417d360fc521090571f15e353584da52a059001b394e846c06bfd1b91c019a9293dc19eb060d41b2106d888f418f3174175067fc1afd00c542504a7ee77152812cc643a52b04f2fd068883e81a20) (cond (Nat.blt j 17) 0x15ac12d5aa03e4c8424106a85fed29005a506aa0be95a5bd81aae06ac81bba985432907e550ca415a51280168818f906a94bdd599bcc1aab5e76f106fdc1bfc066b41aa706db851130d6d418e14fa3373284fe061dc36d50e013a6060b0006db1106a8cbd55901bf50ba5438055fc1bf9066a82dd50e0106e91bbc1aa76ed063e41bb357d5a3a54c92b072950824132a372065a4010c804116a4211a3b7dc94a045a83bd7956bdde5e8528250f082c1dafc98a041a65b54dc2b044fe95370ac10eb543804db3aff6968136d00ba8ba15cc1932069d83006543005ddc3994d9b8402e857106facb98197c063a16c07a07a47a818b206ea01a72067801bed069d01a760e70e300743210438c361d0e010076426042fdaf49c8add2432521b07150c8641579543210907d50c864107676d533b96c54b050e47c81b2706be47066c83095f13c93cc19c6f419045b200ad01bca06bf00069a81b7c46a3e47f67b42ae0c4013d54c9ecdfd41d8c82012ac432510b0406bc563066c95c0187c069981a6806de0032544c1432c51b0658b146c1432951b04ab9fb81af34620665724e823f754b5a86dc43a0569d4a80069814f419ac0ae6ac261061d94d02bc2c0ac81b7252726b4ea00b743404191cfdb481afa06bb0662f067e419314e51f907f0b4963c52b048a1ea1723b4e73b866a1b14ac1 (cond (Nat.blt j 18) 0x402d909011a600b7632054e0d1ec066067ac0069c0dc97f41b20065a81c360ba7628053e801d8c9c11af0064210059ac3b5d8e011a476dc54a041a3b34036c06be81afc5f70a5071d41a2006781eb16edda1d981d81a58a97f1c954321904190c82014af071d57069c954219041b550a4c6c106a89bd8347c47eb6dc54a047807068d4007188d981c2606be81af66245f05f106bd0193e070a82e9d0a0106bf57d17c9bcc025d954100c9755041c68067e41863281877273141aa5068c41979532c90b0550b246c14cabc674dc53a058f04011c095f14f02ad6ef74da53a043b5d0a0163963ba74c93b07f24c8241001ae8ca9321905790193b6230dc8548041bf85e506bb0193e1e5068f86faa372568162d4e80ed8548057da176a4e81016fc1ae23345a373006ba01c3b72c72e06dc6550842410064212052ed5a4600197b070d93e4f2ea067dc4bb2550ca416479c281af9186df7152810669d50f24ac100182d06af57ad6f56e01abb064941bf1070c8cb419e3264064bd7dc1ae506fb45812c9321090418607741b90dc8528053b661484241522529a75c93b058943b5d520175dc93a05d770ca81069a0c87242c1016bc1ab232457372006ae1bf81c2b06ce41be412e4b22c190c8601181908420198321090460ba8328072a3e4ec1016a41aac2fe56d6fa06ac81ab606efbe5508641 0x41cbd071d829c1aa21f4364006ec8847947ac7d1ac47d40068a14ed8fc1b62066b01c781f1072ec1b6c071d01af6065e07c87cd588d881aa022606ce94f430ab1ba1f657176276dc52a0478c7cdabc0071c98f41cb9065d87c0d801a2a066d19f01a3c0b65218047f95d07c95c55bc006cf8ec17fc1cb063b072d41a660be0bd09db030bf068a00072bc2f18e819b17ab06d8d9fdea4ebc1b3d06cfd8fcf819b4192b5bc5b85b6061c42e8006cf0eb97f41cae0bb639072cc1a640bc7aa06d89ea01c39066d01cb5071b8f9dda90bd2fd8c42f91e88a403254141066f5a8d9b54f94f03852d43248060fd8e1082812c0072ac2e18d81cb03ab069842e41c30070f1e9419f5071ad5a58e04060d7250c4241943c10b042f09bc1b2906c848982f82fd0ac3810b438406337a206f94ea01aa242d22b42a2271fb953c21b041ab3032a150a4100a8547041836a84dc2b042dd8c20106be8192000c9201040071f18ac1b2e065e01c6407180e817bddf0d9d1e81afe5c1a6a0ba743805de45f81a3306af41b33072901a35068a5c06cbc1b3707c0a70700a863d62c75cb58bce06ac4b06d0b642180474af06863052f0b74318058b950e486c10f90c8dd9e98f18cdd36a4a8100474dc92a059d58c0062806ae819f006b1b906a498a548e9d324ac14ff673063bd8b86e5d3714a81015a46a41a37))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4736c6e057d20fc80073bd206e85a06efce8819b7060cc2a19f819eb06edc1c2c067d419f9069f588885b91aa0638c18e9743952b05998361cc20166212e739210a05b99b9018e23e73e9fca921904f801c3806edddb418b53ad3760db87380548158dae83b6dce01002841b7a4c1bb83ec1a12be061c092c182c0c7ac5d823a035b801a6c63d161061f0048182b1ea175281bb70a0063845c98f1afc0073989441bb607f6755f906de021a11bb063801bb263b3e36be00840182906ed41f99d01b77067841c22069cc1ae300652100468061018be739521a04361cc601001e81b73301bb13e517a2b7061a401d8c8810c1b7466f37815a89ae01a642ea53806ab85e001fc56c067062cc1aad3772e96b7009060881bae07766d068b01a6c073a41b7006dc81ca200cba800419e1066f52ecea018b706cfc1871375177178a95c52b052819f96981a602b25f40619018665f51270074322044d01aab436520a045c802e190810b74308054c002dd9181001bcee999419bc067801a24069901ab4072fc1b68071e98a402550941072e41bf67b57b37af4b306db41b3706bdd1e4a681a2d1f51f11e15604e346453f6a51bb18422b0c91be77956c2321bc234223068e5abd1941ae5221262577439853dc2b04066206d9419af071ec7d01b6f071dc2b8357400766106d90ed9895ec81b6a 0x41a6906185688e801c2122c06e86a5b142c13be3a0060a01a24068c01bfc071c41c7f06e90a2466ee516b81ca5421960b05bccc4265b9084321804025cc8c17018ad06fcc1a31650f9887dc62a05bbc011b77f6be7eb069c41a356fd43e0698c183b57c19ff403254cc10608819fe06de81be0068a81cf6074dd0c81ae836936a2018b8241a220743fb5b16bb0b8732804de818655a75ae072e0928187d3f401aec1bbe068a01c77068c9be9843b7fa7e806de0de1c86542c1069b419f37a1068fc183757837606fdced5dee99314ec17fe067e81cf2074cd0b81ae436536606fc81b7a30b3fd003210304dd9d258ca81064d8ec10d4687da64a061f719281060f819fa5a95a06b35a7072c6a770ca81a9c532a0418743eb01ac8f7bf069941bb5067fc1c60008743405b88025d0c413aa57b071c8031abc1a266ee42f7f4067c21f718e8106ec5eec1aa306985fb419e7775068cc182b56c36a06fac7d8187706dac19fb06f9d8ecfb0250c8601632c50b040318c941874c53b055d5ae81c7c749621a042e1d06010874108041872419320a06a4f14ac101a901a6306a8c1ba70ae06006f9581db0ceb46c1bb56fd9a8bfe1cc84241061f9780ba80073cc56a2067e5b85600dca8005d06f882ac1ba4067b81c2f6250639818ec6676ea3ec3ed3ef3ab066f1cca546c1070f9dcc99c02e1cc81) (cond (Nat.blt j 22) 0x56e5ce590a815b65f85b5321960b046d81cea5f8001d3607091bfc1c22069b01c38069d9cf81f11fc183e060b01af42622c28c2e1d0e01061941a356a47f1266069bc1ca308743180421d0c20106c0759c1a67728061841a3d06d941bb9072a81b6b06ef48f89810c5942c1264087310805ce58868172383b942a0419312632c1cac0094213050e484281727726728001c9bd41a6c734475060d01a2e7bc060881a7a061c8183a068d81aa806cf81bb206fe01a62070b81ca3072c56ccec41c323f048af0406887dc93a04eb4e781973072f96a1028fb420642c194f5bf072d800706f3069a9cc91cc1838068d02066060801bb006fd81a60072bc1aa6060c81a2c7ba069e018705b13af070c0fb902ba06cf0eb019725a724fb17063b9f3eb5ac01bc81bf5068fc1ca0069a5cc41bd1c818317ff06cec6c4f2b9073069dc186f5b0060dc1a3306a941cae0d75a609e061ed6ad6f56a006f106e074f01a3c06fd01a3e070a81a68730471060c1ff81b3a1b0381c7f2b8072581a62070901cbf008732405690025c8441a92c51b041923084210805d0a546c1125072a01a7f06895ecc1a71061a56a8ea01c293e7729631a041830068b01ba86f6087420805b74dc63a05d3724e815b33e1932c51b041ca9429310a041cb0a93c51b04006f9db90185fc41ab9069dc1a3b7234640608c19fd7ab 0x40201a72011071fc0401ca400f073d40381da4014069e40581cea015073ac0501cec013074880481d33011075800401d6d00f077c8040183c00f069dc0381a7800d069e40301ae600b06bcc0281b3400906e9c0201bfa007075e40181d7a005075fc0101da0003000002f04073806abdddd2b42d52e01865061dc187d06e841b2d06af41a7927b954c52b0418b406340306688193c1fb1f71ee87dc43a0418af001c387350b2061881b7e06106ca81aac7744b5061d01a6e3872a1073a579c187a069d82849e5ff0196806ae81bf27f606a881d6e076bd2a81b603e13e20738c1cf119431bf87d81cf3625066c155e962c5f05ea1f5a64c51b057ac031904c10da6438057b81ba3069dc1cfc730a9dc43a040070cdcc02b4183d06c95c06a9ddbd2c0186f069a4987dc94a049ec1ce327a061d01a7007b06ad018ac06fb01a7c072f4dbc010c84c1739421a0590b142c16234cc650828106c0748c29c072a070b41a77073981aa17690a74aa061a4183706f9cf9c1c4186f069ac3076581aaf06dcd1fc1cb8248bc7cc18a387dc42a0529dff17e419c9620286fc1cf362101ca01c2b069d41c61069fdd9c2952a01867060d41afd26b502b0186d069a41aad06dc41be5072d81ce4073d81e0b7fb5f80662837190e010096432041cba2715b8009742104025d0441008742405cd01f590b146c1)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1975dc2b041ce6071e8031880c1a65c21b050dd9468114c5d8828132a188010dd48681084310804c5d482810b97318065cf70ac197dc53a041cbb323002882d82d02a8c00ca651041b2d061fdd065e577b227e668437652a041828fca6529040073a01f42b0032e98c1062a418a70629418b900d8742049e53f5db40365d181a9743290402e5d00100db94304006f0a80760770720a70a00ab00a865706a150ca412cc35fa41cff063f418af06284187b061f52062c4372612017a55365818bc073818ec182a0618018be060f803615101074bc1a03b2592015d806f90aaaa610824110fc0594036e10c173b842a04006e066072074061e8361d5201062e4377e11fe5fbc58036e552010629167fe0018c1981e41d41b01fc1ec1d01aea550ca410dc954804af81e6306f8c19ab3260075323041bf0009743404488021d4d01065881968064f81938078a72950ca41fa5432906950c8241a543219041cae00c985105ed6e5b296c10639803e9954126677406b9c1bbfa5421090437218e013e806ebcfa964329049c836190e01543a21b05eb41c7e1e1ee5528187b643a0418b2cb9fa5b043b6e5a01085066a841c182401ecc1825146001c7807299ca1181ff0a86d9328ac1fca210905ec0182264dba2a043b590e0100a5419310dc964804eb836e59201c96fa5b05eb9f89c81c99dfc008f3ee 0x4f005884d84b84f02e02b81bba064a01d910ea0689839083f106ae8b064062a84062d9506d41907389dc0032944c132e972a51b05cac012c13f1bf29942410c18a306290dea62990a8120012813a13632a1818a01c824012f13b1271391350bd0b10e3067fc29c1bb3064841bca2c5dc5d8189a073ec9062bff2994641fca5219053e260e94ac13a6061f4c98c9d94681061ef29bd52c10b97328065e990e81004c44cc3fc2a42ec19f707f06eac18f90670b97438043a1d0e010b30087430045a818f80db8438045ac5a9634590e3c18f30ed972805911fb5ce594a8173b6ff2fa3216f829ca594681004944882842b44739973a52b04e074d9ad8182a061bcf83b962a0401220f40aaa97321904bcdbe65b7152812fa0b964380729944241061a001210fd0f70fa0765218041d948201a974219065d294ac1749652a04ce294b042c16a97bc061c41d297fd1680638658b706c184b962a0400e70e60ee0f44945699728ac100a652504198bf4c810d4842810708c186b16513536d062ec70ed9738065ce886c1134a21c20b041cf8965dc2b06e5b70ac1075f000bd974dc2b065f7152810729d50f086c1002e82f439c3843b43ac3902e5d520132dca65329041d94c601060581b62062d1d5cdcf29948241a65c62b0729948641a65c52b05406fc8183a0ed9748043b661201a984329047) (cond (Nat.blt j 26) 0x41e836e98e01063f0017d066a42063d8df4dfc1a6307c066b418fb005f419a83e13ec069881ec19ac063e8017b1a417c066dc2069841ceb37b526063d0f800077905e85e46b06b85dc3ec71240fa07098197806fd019b6070b019204c1d3007690c06f9080ad136069c8032e95c1071069063c418f2cb521090418f2063d043fa00fc6550419b9064f5d36d4a81063b402e01418ec064bc01741731a80fe0f407080197206fb819b00709818fa34c074a81d7e181bbe0db7438044bc1a6b1e3075ec1cb30718c1aef068e5006b063063adec818e8063b003b65d01064b018ec5edd314ac1097421804016f1a11a30f90ef06fec196d12b0699c1db70f20ee06efc03b660013803ae60c1066a403b6e58100dba6306e9b716c1075d01d20072c03b6606010ed9828043b660e0106fdc1d6f0729c1c3707b0e898a743a0694b142c106b841a2b1b506298a621a05c51e8c18b9a7dc64a0403b69d01005845cc5bc5885d45a83ac3f41a390e40e106fb43dc1832064ec2a41901946bc6c46c0193d0edb828043b6e0e0100b98220402e60c81078071070425f71928197da54a0491d8071062d018b73a03abc6421090428019fe481d62a64c50b04db485d9028197dc42a042e5c8601001b694b706c1075d0013316713c333335c643219041e019f698a643a041ce516933c327641a065f710e81 (cond (Nat.blt j 27) 0x47d47e47c02610c60177b434a8dc74a04260c42010eda838060e9c8681007dc89488089dc06bb401d0c941421760b04e17206abc6941c6125830d4ac3c1a63008907ac7d08887f019b2067b81c7c06b81906ba85f41d2a06da01da0077d01aae1a407180369d52010da743804369d0a01a75c60b069d718ac1069dc5b10c9d86c108752180500b984380528c1c6207ad07421750b05487182c1f652109042610860184dc52a041a350024c842017e093ba72a069cb186c1007c87947887b07069f01ab8079d01c34070b003b6a5810d9843804365d5201073dd0e1d4a81975a62b0401be1621380719019b606a064e830db9838041c41c31067cc193d071a401ea0860b3006d479c7a419c4fc5c45ac1cf7103a01cfd073ec1e77084d04dc19e5064cc00678363b29a81063900076a02b84064c001b11e51b206313b16d06aa4a2440054213041da60ac0dba54804192d007801cf00e84218048b03610860100e874405dac0361d101066802f41cf012c066e81928001df31a91bd1a81bb1b71a41a6008432105a06fc84c85901aa012840029948c10ba12854d077cc40648c8982f500dc974804032e5dc15509cf0679c196b4018fc006d86906a86e1606498a0db9828044b44fc1a7b1243a0066bc707b073006432104019084c10c18fa063ed0ac1e01dab0dba6280418fe011063dd5ec1d35 0x41bfa0e10a5210804014c84c1542548420107fdc1d6507bdc186c2ec06f9e9718ca8108753280661698ac106f0bc07798031d4d4100d9852042e61520107b9ee6358ec1732c61b041a271fa84a732a0429a56e9ca81ba7d63b040088f419ae0020a0cc0089cc1d710022670619c02712360a607bd41b370a00c6b802610d81068e96075d95009bc9b08dc8c48ec1f829170a0b019a806cd41ef30f5068e41deb075d543441c214842011787c2610c20107ae5a009b08cc9908c8a0c1bc1e02841b321e507b0f2068d81d7206ec01ce4077a019fa06bda4e9d4a8107e06b8c1c01d81cb107c8c026523226a23622c201e43c019f8068d01ce206c981de6078e81fc1b341ec13b2a63787b917406b881b22752c61b041f3807ca2629d4a8124260842010983208060a9d4681439751c60b04023e22622b22522f0720e9067c41a2d072ec1aff075a41e3307806cb47950c0718371d0e0113327d3707b106e901aba06be81f2183a742a060e9d4a8100c74250492d19d858023b23e22522b22322f22a22022642b0983218041b038da071d41c81ee10689c1d6300ca6230650e98ac147c753c62b041b201b306df81e2a067a002a194c107fd81972743c62b05269d4b182c100c75250418ab721c60b041b772610e98ac1438721a041e7f094310806a0f18ac1a85c62b04c61482810ba8318040)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1932a61b040260c9810bc068881e81c66063b44c15248a75c61b041b79328751a042e60ca01075941f6594ba72a05e30187c72784a653a05cafd94c864106ce802f32e02ec0ab0a72bd2e35f9532c61b054c9d86c160369d4a0194a753a04e84a753a041d2e0943208055061cc1f610eda848050a1d4681a85c61b04031d44c10ae079c4ca144281a8dc53a051f002b02b307a2b6341c001d4c801753c61b041c29d718ec10658e529d4a8106f98a101ba2a85c63b041867428531a0402b407ed81f3382a731a041bdcc7182c1098420805094c4281001c8b881bcabca90ac8a9d7801df2262073f90e48183fc1841d42508420106300853240419217660e8106aa41a6d078ec1de50768c38419da8a529cca8106ee8027f2b72ad075a975219041e380ee06a981cf616200ac8aacaecabc1deb23b06acd1401e3707cdc1aa5107d7f194864106e8003f299411f6068b402af2a80680652b82ac341e3406a88366152015b5a983219041de623606ab83a1d52012c19b5501a00194c9015c0214c981079bff2988641a62c31b0661698ec106ae01aac067e81a24078f99e0196d069d259770ec1859632a041f38b96dc3b04070a8c9f09e89c09e4ab1826e641dbc22c073a108c1aa4066b001d948010065217056a00318854100c651504032984c1a65c61b0698b186c1741f21954a61b04283d 0x137637c36c06ba89f19e90b65d28c6c1353984a52b066128cac10eb27d06cf6e3b65a8107e903fa1d2010e30eb8748068cb706c1e8fdb6a06e1f716c1b65da3b043b6e120184b652a04036933c008742604ee4193926f3bc0e87428042ac1b3106cb7298c42410be07bf0ee41ff6b96da3b04033e0fa33a06cd01abe2a706dc828e806d902f01ab4070e212594a81068981aab3b406cbe5d370ec127d0b97428065d770ec1427531a0403303643380f433e07f80031944c107b8c61d166100532150556fe2002950d41071b48f81ee322807095fbc19336f806da41ab506a8c1b3d37f974a53b041aaa27c067f41b2622c2aa973dc1b05be41f6b00cd4ce0cf0cc8cf83b8cb8cd81fba00ca657041b272c1f18ec1c401d8c8012362263dbe1c9262994e8123807af40299454122106d886a41aae06a909dc99419f7984a53b041aff0843208049b4c9d84281327510a065d7706c1a61c10b041f6000be8380ccc38cc9ccc4cb81c81d4842016300a3d8d06ce0607ab81fae06bf01f0a1b8a9852190460084322040214c80106a8c7e7194c8641075b07d5207de800bd2f432b201b330a3c58ac29c31c1fa906bdc29851f7008732204032607fb81ab900a8737043660ca01832a61b0402fe2ed0b72ee2f72ef0dc9838041d7e06e80a981d6206f802610ca0106cac032994c1077a01ef462207e) (cond (Nat.blt j 31) 0x13e800763120403f0181ee80a1b0f00ba6530440a08c1aac27298ba72a041fe207db81eb8a72c51b041ceb06dd4753d47943c00fb2629d0a8100cb657072d4c86410798c6061829d314ec1073981b7098a632a054df2d8c864174db63a0403ad23a06fc81b7674db53a054cc006fa81bbe069fc1b2c00ee0ed4efcf841ae1544e0b841d9442010a0f029018c1baa0ff0af2803194cc10065315040194c5c14c807a9c03294dc10053102041b2f065b8be08fddb41ca198a631a041eac06f881bb606c901a7706e81b0c1d0bd909d9468107042407edc184600ed8ee0e98ec8ae00194c9410053202059141fb4a31c30b068cb0c2c1681d2e465065fd5070c2c118b94a9801623b2071e01ea60a0f82862541af406b50a94200eacec56004210206a6108641062061065ea5ca8c6c100eace84eb42829071401b770ec07c06a24306c8419602ea73f071cc1f2f332994c64107ce8606ea01bb41c1af6069a403a63ab06dd42827077a43cff2994e4107fd83c41c7084a652a0436610a0100e94e9c190306dc43981d8b90b8c1c6d2e107ca49b9e004d8e98e90e80dd4de818c1d94ca010a08418c1f2507ca428310a0d41a4806b9c3901d00261d001071b25d298ec12bd2a007c969970c6c12690054101041f2f06bd76ff2a681a65dc3b056109c8037e36b07ae01c627fbca5421904012c37a36e (cond (Nat.blt j 32) 0x10138489804fb1e1013d61e994e81012f652994e8100a88b9c04b72bc013d01e6a013cc1e6b013c85e404f1079ac04ea975a32b0404e8974a32b0404e8964a32b0404ea2a3013a448c04e2974a21b0404e2963a21b0404e212c01295d4f182c1012e8c85d82c1012f4c9d94281012ec85d94281012c485d8c28101298182e01299054c8281012841eec012981eed012d01fa4012cc1fa7012c81fac009801fad012c01fe4012bc1fe9012b81ff4012a6a594ca410129c8eaa590c64101296a5908641011d3e9508641011c91a6a55086410128c7b8047c37c01196a54c8641011fea60c4241011e6a5884241010fea5484241010fea4c84241010f8fc0043d2bd010f10d00222061c00221062fc046227001184183401180a88043f3a4010f86e8043d3ed010f02e1d5201010c437258e01010bc37254e01010b437258a01010ac37254a01007c018f1010a57b8043e0bc007bc3650ca01007b44e401ec06df804230ba8218040437338010b5ebc042d06bec01e64e1007952b001e4062a40431076530804042f331007803e4042606cbc01be72c010808f403f300dc9820400a180032e99c100283e37800fac02a594410029ab00986530403f300875440401ad00a85330403e11a300ff001d94c81006ac02990d4100f982e803bb00c75270401a700843240401a50e60069018680068d3840 0x43b949ae5728ec1fca3219041d2c072e829ea65dba3a0402059c1d76075985841c2b0c212f0bc0a7f81d3e062e41c2e064803807c419eb076d03a94880075945981d750a6941d6f758b430ec067ec1bc1c2a075cc29f10ed064a419e4126076cc19ab181cef070b43e81cac006075904fc5941d740a6901d6e718b002e5cc810ea067e41b41c28074e429f5066e01d710a7bc29e71ad7fb12c076c43afe94c864174b953a061ee54e81175070a019e50729c3d449c1cea0e05290f40029e32352a623613a22b22a1ea12c1bb1a712806d0648c1a41ad78c1d2f241fa14c365d0a010d9732804192442d0a2066f16c01d0307ea4f00b9842047d000db97480436e61201b97c53b041d68072c81fbe004c88b42f429bb22317f120063ec184021cc98106ca48841b30067b078448c1881906c84d41d2847b3e30611685a907b1f8074905bc18fd2a6066d450a90db742805d2e94e81141faa074e01fba078e81ce20746acfc63219056a800a5b81bf70758a62dd0a8107edc1e373bcb74c53b041c0292c072f9791aa169c0529072940528072980529072a40528ebfca9a0405261b3013f01d25013dc1967014bc1db9014b81df2014b41df3014981df400ae9936d4e8100ae259328ec100acc8fc02b5a64c63b0402b3063f40523078b40522273013ee5d698ec1013fc1e2b013f879804f71be))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x6a370ca81f632109041ea600bb8c0ac9c297f0a4ac28730a09cab029028c2844e83331975c63b044fc1fe84eb074f0b84b90da03940282b250a094aa82884e0292917f3290ba06de25cb186c107e1610a01700a1c029c2b670a8889e82c8c98297c17f2b3065a0ac8ac41dea98dc53a048913a01fe5077ca7f65b042a6d074d9cca986c10650c1a212e5ca81072238001fe1138b97c65b065ee94e81073dc1de5005dc2a20075b9e17d0a8a01d7c076b029bc07699706e38c123068c8298b12427706581b13d141ebc532076d94e84531074e06f01e83564067ec20fc068843d81936067b01d22076a00066e480a0074f4055c075e85d45ec1daa0a6e81da406c284841a300a4259076d04884ec032e55c11b9077064f429fd27407ae54b836e54e01532a31b042ae60769419bdeb9fc5b041d200eb964804192f0f30ef0ec066b019fa0f50ed6428041d38074ebf28c4241073014075c85b45cc1da20a6c81d7c3419036e5ce010f80689c1ec4e839c2a2708810ecc29ef0a194013907588b06200db986051170075fc29af16a066fc19fe0e90a707cbc19f40a4fc3cd3e07201d330738429f12401370e40a891016f075f829ae0610a7e8ad49941d7a0a7805074bb63b2da81073cd48fe9948641fcb6539043b48916f8013314c16b075e829aa075a85941924070c03902881f2a067bc293a 0x13731b30aaacaf14f5ac04eae5b68ac10a6e800711e016d0aab469d20aea42a750aee82bb816f224074fc1d3e0789e98c842410add81df60a8d8ffa3210904028c84c1065ec03e98d4107bd41db30a9d419ad072e41db707bb41ee907ecc1fb15b65a8965ca3b0403658c41076df257e8ec11b517e1e018036e59010db9328042a76cb9fa3b06d9728ac1076b800bd00db933041cb287b932a0401a413d13e0a9f84807072bbe994c2410769c0060546bc4f02a7c061f828ba00ca5350428b7065b03f534038402994d4153800ca631042863284e022c1de3425072a407028bc0fa132217530a046c81ca1069f83a1c86010fd077808fc2d089c1dae47f094903ec1d3007ad819340729c0665f68ca8120326897dc32a041da5067a81eb50160a7882928065a29970cac11ab0141a30a2d05d8780d901dba239ca65309042b48804a41da7074a45cc3d03c93f4f949f029bf00c630304196412697dc52a051d801684fb077901ff80aa1b216f235fca5309042a3f0af08753080428a20bc00d0fb1b0076941d69077f429ab0a1fc283333d1c3e41e752f112316b16a3e407adc49cd902a272e80b520684a2cc07ac40303e85ec6e802994c4100a6533042b02a8ce82e0029d4c411680da7328041ff01224f30768029a60a1e8c87182c10f30fd218530a04ef45ea1294ca810a7fcb82a318ca81) (cond (Nat.blt j 36) 0x100eb964042aeb00f0be1bb0b0d44dccc17e41e72079904f088019fe077b882341f2fa52109057e41ea362c0788c8987bc361886010c7e1d2e18e81077841ab600b5f6078802af6b86ca5b061ae54a81077917f000b7078f5cb09d01e6b0779c6dbf2594a410abd02af21fb13547d0f017f066bfb288424112d07006d0ab8c00c8c000899000d41ae576fa65329046cc2aed078dc1df707cb419f10120b01321301f314b2a8208a428a40fe0fb1282ee078981dea0a8b8296416a16346043f462218750a051951902e608601079e82ce63714a81127578002b04b87f8584cf858c2aa61fc22500d9844045e41e2332e0a2c47e6a3194e8100b2310aafc4ac30aacc1e21fc65329055cc1de60090a76532109042aba006532304297d131071847f89f42a790afb02aa91251270a4e428ab13fa53c62b044de52e94e8107aa41f7794ba73a04029d48c1a73c62b050c81dbc43656b079b81da0001fc7b8f1f7085321804824294c8601245e08b428f5290bc8cc60af902ab10ff0aa84297506e12912a077d41db9070e4261486010a7e8293042c732c60b044d0fd46e45c82a7507dac2610420184a721a040078201d4c86011721b9077f46e0314c86010a3b8014c84810dc5218047bc5c47b019231e30758970a3d15b94ac9e5fca63209042879061dc3b4980a8c5a81de50779c1de16b2 (cond (Nat.blt j 37) 0x117007ae45fc5f4d8c1df3576621079ec7dca8c1b68063b478400a6075124079f1d509f9b1b406d801eaa1cab8417e57544861942810d982180400a307212160ad86889d06cc6c41b3d07a9c1a6c079e42b2b5345eb382079d4bb82aa507eb41b2a1e7002884801a6b57a5f83c2aa256500c6503047c400a00fe06f079d97389e152b317f2711b01ae06ce81ea4069a431f056fa65c50b0481770a9fc2c2b5e75f5577003f01f81e7454c2764cac45f49bc6b86b01b3807a8828f02b63ac27b0032101048ac021cc58106994021c840106c185cd78c21bf07e94b981e6d57353e2000f8079c11209c81b21c632109072e59424197dc63a042c2356f001d81943d01af1565ca6f53b041afc1b9001d03c81aef07de01a3d5ea0bc0a9d01a75001801cc3c5f2c688c209b01cad06c801ae41ee62606788707ba41ee7068c41d37081ae706bb44a41aec16901e7c3c18945a6e1f296c11c1dfb0c99488d387b952a058c801ecfcb6529042b28126001b580eb6a94c842412651e71461c1c241640a9f09801c2b1e9216981a2a0aca02b24079e01e3c32116732232332587b653a04a01706a543a01e600abc87a4a906d879498a12594e8117800a5325049fca53290694f082c106ff84f82a7623a0709478f2e594a4157f0688c2b210abf41e71078d4be85803fa1ce0100feb8404bf04f2d9770ac1 0x10020c1eced400c292f0020b0b800780a9079fc30abb41ebd0a4cc02e995410aaa81e260a8917c46dca94a807d86001d84941e7d0a3e4223d5f0173))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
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
        exists_eq_left, v2765, v3294]
      cases h 10 12 13 <;> cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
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
