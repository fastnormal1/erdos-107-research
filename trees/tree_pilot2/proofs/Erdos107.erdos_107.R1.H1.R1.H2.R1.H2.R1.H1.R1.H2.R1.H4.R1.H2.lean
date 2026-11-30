import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,false)],[(18,false),(3022,false)],[(18,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100588290842010058025084201004f821084201004f01d084201004e819084201004e024c84201004d820c84201004d01cc84201004c818c84201004c014c84201004b810c8420100e00fedc50403003fb6d41003f403b72d41003ec0372e9c1003e40372e8c100400fed95040000007f0403fb64c1003c80372e5c1003c00372e4c1002b0036ea401002a8032ea501002a0032ea481003a00372e1c10029002ea61810028802ea6101003880372ddc1003800372dcc1001f002ea5d81001f403661c41001ec03261c41001e402a61d41001dc02a61cc1001d402a61c41002c80372d8c1001b802ea5981001b002ea590101b00c98610406402e6184101700a98650405402a618c101300a98610404c0365d94101100b97610403c02a5d94100d00a9761040780321d94101c00b87650406802e1d8c101800b87610405930098765040511009876304006e00dcb530402802ea558100800ba95404030021d954100a0087653040000005f0402ea508100000007c10098745040000000f04021d914101800a65420405802995001014009654204048025950010100086542040380219500100c00765440402801d9508100800765400401801950d810040065424040000004f040195088100000023c100dcb13040280288408100800321040401800c84081004003210004000000af04000027c1 (cond (Nat.blt j 2) 0x45fbfb4c8241009bf72cc8241007f2618c8241005e3fb6c4241005dbfb6842410099f72e84241005cbfb644241005c3fb584241005bbfb544241005b3fb504241005abfb4c4241007e43b6ea601007dc3f2ea601007d43aea6201007cc36ea6201007c432ea6201007bc32ea5e01007b42ea61601007ac36ea5201007a432ea52010079c2ea61201007942ea5d2010078c2ea59201007842ea55201007f83b595201007f036d95201007e832d95201007e036995201007d832995201007d02e995201007c83a595201007c036595201007b832595201007b02e595201007a83a195201007a0361952010079832195201007902e1952010078835d952010078031d95201006f82dd95201005f432ea4e01005ec2ea60e01005e42ea58e01005dc2ea50e01006d029950e01006c81d950e01005c42ea60a01005bc2ea5ca01005b42ea58a01005ac2ea54a01005a42ea50a010069831950a010069029950a010068821950a01006801d950a01004fc2ea4ca01005f01950ca01005e829950601005e01d950601005d81950c601005d01d950201005c81950c201005c019508201005b819504201005e82e884201005e026084201005d831c84201005d02dc84201005c821c84201005c01d884201005b829484201005b025484201005a821484201005a01d48420100598194842010059031084201 0x40366a98742904036736498764290402aefed54290402acfeda32904033ea9873290402a8fed632904033d33a98763290402a4fed53290403369874329040322986432904037127efedcb1904027cfedba1904027afeda919040278fedb619040373fecb619040274feda619040365dcba619040327324a98761904026efedb51904026cfeda51904033ddcba519040268fed9519040339dcb9519040337dcb75190402f6a987519040260fed6519040331dcb65190402bea9865190402f12ee9876519040238feda419040236fed9419040234fed64190402e92e69876419040230fed541904022efedb31904022cfeda3190402fddcba319040228fed9319040226fed6319040224fed53190402a49864319040220fedb2190401fefeda2190402efdcba2190402eddcb72190402aca9872190401f6fed62190402e7dcb6219040274a9862190402a72a498762190401eefed52190402a0987521904027e987421904026a98642190401e6fed3219040278987321904026498632190402b31e0fedcb090401befedba090401bcfedb6090402addcba60904026f26ca9876090401b6feda5090402a7dcba5090401b2fed6509040232a9865090401aefed9409040260a98740904026123e98764090401a8fedb3090401a6fed93090401a4fed53090401a2fed43090401a0fed5209040)) (cond (Nat.blt j 4) 0x7fb65da41011992d772e5da41011dcf83fb61da41011d7fb21da41011cff6e1da41011c52b772e1da41011bf72a1da41011b76ea1da41011ad1a3b261da41011a519b7261da410119d1936e61da410119518bea61da410118d1836a61da41011850fb2a61da41011ecea3fb72d64100e9bfb72964100e93fb6e9641011fffb2e964100e83fb6a564100dfbfb6e164100df3fb69d64100debfb6d9641011d7fb2d9641011a7b72d964100dd3fb6996410119772e9964100dc3fb6596410118772e59641010ff72e19641010f772dd964100fb36e5d964100fab6a5d964100fef721d964100fe76e1d964100fdf6a1d964100fd4fcbe61d964100fccfc3661d964100cebfb6e924100ce3fb6a524100fb4faaa61d924100cd3fb6952410109772e9524100cc3fb6552410108772e5524100ffccb3fb72ce4100cabfb6e8e4100ca3fb6a4e4100c9bfb6d8e4100fdf72e98e4100ee4edaa61d8e4100c83fb6d4e4100bfbfb694e4100fbf72e94e4100bebfb654e4100eb2a61d4e4100bdbfb594e4100f9f72d94e4100dd2a6194e4100e9ce9261d94e4100bbbfb650e4100e82a61d0e4100db2a6190e4100ba3fb550e4100dea61d50e4100decde2a61d8a4100b8bfb694a4100ecf72e94a4100afbfb654a4100ebf72e54a4100dbaa61d4a4100ae3fb594a4100db4daa61d94a4100ad3fb690a41 (cond (Nat.blt j 5) 0x15ac876953b0405aa874953b040576864953b0405a95a6876943b0405a4879653a0405a2879643a0405a0879543a04056c869543a04057f768543a0405b9cbad52b04057576ba92a040576987a62b040574987a52b040572987a32b040573570876952b04056e874952b04053a864952b04056a873952b040536863952b040569566876942b040564873942b040530863942b040563560876932b04053e874932b04053c879652a04053a879642a040538879542a040524869542a040534879632a040532879532a040530879432a040531768542a04052f768532a04052d768432a040567cb9da1b040529526876951b0404f2863951b0404f0862951b040520872941b0404ec862941b0404ea864931b0404fa872931b0404e6862931b0404f6879541a0404f4879531a04052e326541a0404f0987a10b04053898a210a04053696a210a04053486a210a04053294a210a04053043a210a0404e74e4876940b0404e54e2876930b0404e34e0876910b0404be879530a0404bc879430a0404ba879510a040522439210a040520438210a0404fe435210a0404fc315210a0404fa324210a0404ed3fafedcba90404eb3f8fedcb690403f6fedba690404f1fecba690403f2fedb9690403f0fedb8690403eefedc7690403ecfedb7690404e7fecb7690403e8feda7690404b9dcba7690404683e4 0x40630ed6fd5b04062eedcfb5b04062cedafb5b04062aedbfa5b040628ed9fa5b040626ed8fa5b040624ed6fa5b040622edaf95b040620ed8f95b0405feedbf65b0405fcedaf65b0406f7cbaed5b0406f5cb9ed5b0406f3cb7ed5b0406f1cb6ed5b0406efcb7e95b0406edcbae65b0406e1cb9da5b0406bfcb8da5b0406bdcb7da5b0406bbcb6da5b0406b9cbad95b0406b7cb8d95b0406b5cbad65b0406b3cb7d65b040675876ba5b040673876b95b04066b76ba95a04066f876a95b04066a987a65b0405b4edbfa4b0405b2edaf94b0405b0ed8f94b0405aeedbf54b0405acedaf54b0405aaed9f54b0405a8ed6f54b0406a3cbaed4b0406a1cb9ed4b04067fcb7e94b040670b9e654a040635876da4b04066fcb8d94b04066dcb7d94b04066bcbad54b040669cb9d54b040667cbd954a040662bad654a040660b9d654a04063ec8d654a04063cb8d654a04063ab7d654a040638a7d654a0405f776ba94a0405f585ba94a0405f375ba94a040630a8b654a04062ea7b654a0405f0987a54b0405f1876a54b04062898a654a04062697a654a04062486a654a04062276a654a0405e75e4876954b0405fe5e2879654a0405ffcb9da3b0405fdcb8da3b0405fbcb6da3b0405f9cb7d63b0405f7cb9d53b0405b384ba93a0405b174ba93a0405af54ba93a0405b0987a63b0405ae987a53b0405af))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x12a30ba8708042ea1ce016756eb3332a72ef5b97270ba862806a1b54ec1632951b042e18ca01013e12820a99468198a652a05af00060c7b2ff6ac101ccbb73eeac101cc3b73ea6c101cbbb6fea6c1001829ecbfa9b0407bb72aedfba9a0407b9dcfba9a0400608f2fb6a68101c93b73ea2c101c8bb6fe62c101ff7b2fe62c101bfbb6be62c101bf3b7ee628101bebb7ea628101fd72fb6a28101fcf2fb6628101f9f2f6e628101f972f6a628101bc3b7ea5e8101e8a63b6de8101fa72fb69e8101dfa63b69e8101eef2f6a1e8101dea632e9e8101b93b5fedac101b8bb73e9ac101b83b6fe9ac101afbb67e9ac101af3b63e9ac101aebb5fe9ac101dbe1ff69a8101adbb7ee9a8101ec72ebb5ac101ebf2e7b5ac101eb72dfb5ac101ccb25fb5ac101d8f21fb5ac101d85cfa61fb5ac101cb325fa9ac101cf61fb6da8101e872fb69a8101ce61fb69a8101cde1fae9a8101cd61fb65a8101c8325f6dac101cc721f6dac101cbdcb261f6dac101da72e769ac101d9f2e369ac101d972df69ac101bd325f69ac101bcae5f69ac101c8f21f69ac101c86e1f69ac101bfdbf261f69ac101bf61f729a8101bee1f6e9a8101be61f6dda8101bddbd261f2dac101bd5bca61f29ac101bce1f2e9a8101bc61f2e5a8101bbdbb261ee9ac101b9dbb61eea5a8101badba261e9dac101cbfb2ff56c1 (cond (Nat.blt j 8) 0x4ca4cb41b031d90e010764308058f4daf1db696c1438520a05f9c3b71ce01952a10b05cf2e0a816a4b82da1b040008632105efc18aa54c86412fe0002a1914100a863504e9402a545413a800a9411056e4eb402a4c4415e40725a4000003f053fdae5cbc026148413360cb852806e1768ec1b85da4b058a14c681628541a053009532506a54c4241008532204194c820106d07b199be54f686c15c0218c4410752fb24acee3655281141ad0a0c428100ca10ca842c173314abd807642080402190cc1842a10b045065007a954319049628431a0418ae1368ec100c8cafcce4b8c1d8c82013c02550941009543506a5504241008542005cc0010c40416818c0218c4c1158eae13686c1b83da1b04ca104281540532a10b060ca842c1b8da53a051009e0af01d90ca01a54320906610c8241b8da54a0432e10e0102e36a5a81b86da5b057a94d12891b002a544c1952a51b0402a54cc100a954304b98b88a909b0ac1d99cfa0ca546c1842951b0432e0ca010cb842806e3698e81b8da64a058ca946c1642a51b042e58ca010b964280658e946c1964a53b041d8c4201076431807d50c4241431a50b04782e3690e8101e953f92a25ca946c12a96f501d2d94a81974a52b045fbb694824101f9c00000bc10eda98805dc5098025d94c17ee3f506b0693f100ed955051993e1289080036a58c1 0x5f9c18e406285500764300402190c01086432804492950c8641339369008743404321d0e010873208048daa5cc8641327651a0432e5ce0163f1f50e9843804d9b6e994641fda651904029944c1dca6519048f85998c08f03fb2620197ba54a047a8325d0e0100df8384f00dcb800429dcd44d18ed4cd4c4036a54c10600cb874804e9cdf41d0c8201d543219050c9946c1b86d54b0432190e013a0a96d54b05e97658c8641133624fda95190723b65a811360fec87804006809a982cc0063a01980261914106637c063852063336736064f1bb0636e3720076324042f82fdfcd0c9442c16723f6951a50b076a5442416ac12101e3bf06033173100a9535041ac70ba5760725aa5707f8183ff6a548641da9531904e88194c42017ebda9310904fe00062f1a32b60ee40150c8410b457007e766009865504026150c1252e8182e062cc032e1d010cb76480432e1ce0172509f8cf9cfc4406406607e62900ea0dc0ef002a4c8410685a70113c2c02ec1915f1fa9bf0026150410cb8548076e1486412ff6ff3e13eb0b17818178d88c1901984064942a0ceda06906a648532a042d81c41b90a14c2810a021adc05767e424ef82b80294844162d5bf24a0853208053b83da2b0432e0c20100853020434a54e842c17f67f06b05a63873492c00cb862804ed82996e0021884c10cb86480432e18e01)) (cond (Nat.blt j 10) 0x164ac8ab02b891acdb7410904ca1d06810627ddca6d54b04dda6410904c80bf0be8890a0e034aa9ca5906810e10cb972806e5f552c100380ba07c821cc42014c9fc182f2fb0ba6438076994424100cb98004036e6101da642190769bd52c10aeb96d54b0432590a010cb732806dcf546c17bb087d42c4027a0c9732805ce594681c96ed5b04037c77238c9d942811ab0087320040064f95acb9432ea0e010cba54806e9b552c1dba51090662990e81832a51b04260c42010e98328046860e99068126eb8d643a05b8c0db864390429c5bc29403fc0ad5247ac3e4066f019ee0953208044f81f8695cc46c559c18311ed0c0190c88106a0a20a4015943b6a52011ea6a0532761b046b53fde9c1ed70843208041f4250c820162194a753a041e8a894c3698c864100a643504fba61298ec10668c1a032e612010eda548041a14dcabf694c86410edb948041a652e94e8132e94a653a04321d5201d65321905ecee9f596c12fe3726ba1fa0cba748069d358ec10ec98480723b69e81ecfdb9a043fb21201014b46cc5ddfdd9a418f44e9771062c41938550c9d86c1069a64321907590c864137a0eda64804021d0c814520d87438043a1d0e0113044036e1dc1365476dcc86416704889888130cb743804ddedfb59281493543fadce0127122d97ba64a045e09b803fae941553fea6519048880167 (cond (Nat.blt j 11) 0x10669c97354d467349ced500dba3104186a5ce80ad0188afb25b6cec10639e59768ec1068d45ecd983b65d20175b0e8740805b974a10b04dd4181c9c186b7c1881977652da1b04180066d0629c18c1907c419a172d065f4197f6336bd068a81aa506206194a532a041d94ca0100a65370402e94d416e9dba653907ee994e416e36e5ba632190418e20638018be061c003b6194137722263d0ed874804cf81866128cac1849632a0402e8c8c1a32b10b041836edb3209041839a65cb3b069976cec1a32db1b04da0cb323b69a8186eda3a065bb68e8100edca5043fa1d2010e87548043b21d201758632a0418a40edc98804ce4193ba965219049f03b721201e8fdc6a0613194a81c65db3b0401b15f300eda94058b019a500ba6530402e99541004321304193b008432404193c6b6064a17c019b7005321506e94c8641984a53b051f43b6612010af2fe5e65fc065b0182e0edca98056fff6e99641dba6219043dd6ec32ea12010f384a732a04321cca011c60feca88042d80326108184ca62a04a9f29bb56c119da005f30b132b0af00af82bddd0cea9d358ac1fd53219042aae9f54ec101eb819a1432760b043d83bd542f0088818a2064f03c02f402190c811bd1651e11bed54320907d50c82410fe004320305590fd0036e10c1db84209050880361d1010087426042e42e82b018e82f0322 0x16fb00dca6304ff8192e32c0f371d0b2066b1ce019300f7574974a53b0421d0ca01b54321904c4bf3c2d0b1828c3b65ce013211ea96da54a047a032590e012251f9ba6510904006997da63a065f6992817f613ea64b51b04c9d9068100bfc197ff543219052d0ddc9651905fccbd87810ca946c107613820073b007632204a9c0190c8411350ca64280402e99141ba43209065f690e8196da43a041b83258ca012ecc96da5b0402f10668de853dc19f54806e0063c81e8ca02d81e418ea6b83ba0ed9808057dc90bc36e994ca41067f81e5cf0fc0e07b542b07067c01a81f01f4036994c106484028c85c100eda640403b6590106080036594c160192d01ae018ea2e806bc02b81c418e26b07363ea0723203b200ed984041d0e0a53ad442d2996d4ec1728a65b63b06e994c64100a65350402994cc1a65ba3b041973063942a2e9508641a98421904f0e62965c19ad2c537f073061e68c6cc2c1542b30b05897db54a05601bfc301bc0ba81b4ed80062ed2fc02e98cc12b8065a81ae0062f0df8325d52011c21d0820138c425310a04e063e6e98c424139ca58c6813b25b68ec17e80018b36f1062d509d8c681a9742190509d4c68100b631304d7e1975db3b0400e8742804325d0a0136d97da54a0470ed972805ef65ca8c6c100f2bd6750629dbd418ed063c5b948c8a941aad062a419a9)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x12730087322043260ca01682950dd94681437650a0542032dd0a0100cba74053db6e9c86410639c029d0801ba4d53b0432e90a0100926f106831d354ec1287ecfdb7a04000fd655052c7b1ff5ac174cb53a043b1d0a010327b6de81430b74d53b0403b59541064e0081a430a066290c6810c98108040375067d499c9a06e86f0013b764065d8dd02902943e84fc19f4065e01a81ac1b09981df25f552c1208d89986bc397a643a0401b6a6db54a04196a061914910cad46c100ba513065f6d0e813670e701cf0196e36c067b04cc1f0197007d0f21370620630645b417e232a65b51b049a81965060fc8b02c08b4190073a065b1bf8df01ab5784c41e8936a07b0f07e8068e819ea065b9ce11810f1f2838883a2fba621907ee994641fba5329060f298a81701a70741a48e6e9bd52c10da64380406f373306595bdcdd44a81cc321d0a017304380edc83804c4330b90b800dba6104ff0036e98c10087424041a2c33e067e0a2c1bc19be76a42221d2594e81839652a0530699947d3c840a16e5f6e9281060bdbba4321905b06617600481ca4193b06906a5ab339066e4193d0b349ca5946811fa507e48dc06e700c983205c981938336067c001508441ba65219041d948201067943e81d1ec41a23181a3d983a52b05eca94ac42c1060063ee0f258a81962db1b0406fe069e40372a501 (cond (Nat.blt j 14) 0x177b98a742a0444cbb835221bf4367e27f474ca53a043f04a0be038438807f4068987ad0904d04d46a87bd9b0b9cb941a767780dc74280418e7532cb1b05ef080c3e429042403714c81535010801aa00f82f33099c07b90a1a74d53b04500eda74054c4674dc53a0407eb067f4788fec4ac4b068479998caf8af01a6b069ec785fa460f207dfb532090403ed954152f4770ed742805d3694e81003b8ba69b2d52810b20018b8065d9f9019f63f4150913c037295201a65cb1b069472c2c11007e0067c8fc06dc2a7ee9442410765108040062c429443fd4e90019ee061a81abc069881af606bd0911ed01b6f4ee1aa0dc98380418af4a98b2c6c10a24e63fa0019eb3e9069ec19e506c8419e31a74eb465cb6fd5b04bfd542090401ad7b6067a03d84f4294f981aa00b20b30b4069e049c186406ad81a6677c068f01b2f1ac77607d1ab2624a600da65104e06bdc1af106bbc1aed93a742a049066f86cc6d0b0cb9838042b83b260e0177426a0fec838051dc9a0192d543d62b069cf58ac1ba7d54b0432e9ce0100183a06ab1e912983b660e01983a62b042a698b6c6c10a90668c076817f7a8066e83a01ec1aa63b80e913e0765318041d94c201068a019ba06cdc1b3b06dac5f002dd95c11a05fd06213512d00dc977051e8036d95c177bdb532190419ac73e1a1278dba65090432ea0601 0x138a1f41ae261471a97432906a610ca41087430804cc4c883b610e017b253853413da52db1b0403721081160849652a0613258a8117b00a06d9c183b069b418e906cec18212304a3060e448c58313698a8143ca62a043b710e01001bea569181b69060dc1a6946722e1771781ed069ac1b7913e23023213d6af2331e723c47f22712052f32a23a001be9568530141b6806da81836069a11988b45d85dc7b018e406cd81c6e06efdf925d36cac1232984a62b041e02b08894d86b8cc25d76cac106cec4c0606dd48b08b88bc0060c81a644622291721731e80ac06bd01afc071a81934069988a04b868c4bce1b4427651a04c9c3e84f4ca419650f7a65b61b041a3a47800531030558419330609c6fd4a41bb822c06c1fd5251a932b437652a041b702296a622a26e2b3141a28973db1b065d76c6c1278327510a04000b6103054cac42c1327610a065f6d4e81272001825068dd0d41ae71fc17606bbc4845945986ec1a3906ed81a3106e801bbc06fb87ec680e07006a354e54dd2c41bb806085ffc1b968c19397fd2230feca98041b88bc19a82f7068b81b08fae9f54ac17bf0ca742804d00a742204029cc8010cba8280729fb5ac106bd82a432e8ca0182a641a04298193a82a431a06eb590e8107e2fd121007c1fe41a2b42913913a1af1ef1740d8742805d1f3069e81aa81e67837260a01)) (cond (Nat.blt j 16) 0x15bc2b33b65b406cd019ec064d8ea49b0bfcae50cdcbadf654e81fa53219057f8006f9c021d0881224072d804e11af064fc1bb1071b802a595c106cd01876070f575ea0edb988041c22061bc1bf7065bcdb8dfcdbcdc03e1d0e010b874380585e3060fd5e4186506007a07106e47d84d652a0612d94a81301a2756d57136f0ec843804600da6570418a7fda621904036948c14f34e5069e56fce84bd76e58864106b001bf85a753f5753a1fda5209052bee5b696c1256eed8b686c1626069f9d2e54a813f900036988c100da62604036d88c15a300da525049b189a132d8a8100187a06ab81aac070ad2a8192806de81a41bae06eb01ba8281aa4060d85b09eb6e994a41ba6d65b049e4187606522c06eea10e98ac106a0c9843804dad4894fb6e9d0a41067c4029d0c81ba4d62b0432e90e01001801ba306e94187106a8d2849a06c46c83b01b21060d41aa506fb099c18690709168c81754b30ce6c1a6b5e94ec42c122017647d405c1f885b85b40061bc1aa1063f41b6f2650619c347f0729c9986bde06e841c225a1195947a55a5ff5a749b01a6906dde61294ac116b16e16c00036d8901066f802d884c10018f806da88e0037261010dc9848041bac0dc87480547fb12f0ab00ec980052b888c03b66181014f9306dd81b7823b061901a761a4063c81b6447406bd01828069e01bbf1684a6 (cond (Nat.blt j 17) 0x1069d7f68c864100da323055ac1ab9427c96ed3b0727b69a812ea3b300ba019b8070a81aaa0086525041ba5077067a54e41d6107398bd4ee819e1070c4be369948641074da12594e812ed0cb954806994c8641067aee5768ec1849532a0400700678819b0070881cbf073063a019725320a963c0740723ed0f507190bec1a4b802d43bc02610d410e53ab2fda98321904f2c03699541063f4036989410773a63ab56a00da321052e8acd8d4032e590106bc0197c2e80fc8748041b63b65ed3b041b76c8eb96a0723fada81ebfda9a0405261419019b606de818ba062f01c3e5f61c032e1c015fb5fd00edc8205d62c53a56000fec840419b90668caf59dd6fd5001c36e594e4137e2a7001caf00da86505d066bd3fc1b71062d4aec40d4ef1fb69a812b4568381b6a3ee065b97d8a90c46b6c62c06c19ad00c874204ae13f01b6e062c019b2065f01a8d4a7171fb6da81c8edb6a04a06d994c08065a8a8119d70cb95380460128de06da8a319b0036e54c127d0cb9648053964da3b076e7e96c162eecfdb8a071fb65a810fec74804024a5e82cf8050212e54e81510eed9768ec1273013b01b605bc5e65385ba72406ce82e0c8201069f4193b32b271324438207625001c772d3a81b3e062801857d0c070b4187a07088d9402e610812be5250edb8480402e1d0012a7062d43b6dd2015e05b65be 0x55475b9da54a040652a10b041ba033755e9a0f2e4a81441cbda943219040068bc1ca106c856c41c63074b84a1aec3cc021909c1076d02e6152010ed068fc1f9e7c1912e2a614ca41062077a0214c42016d906fcc1bef0f800db96504edb65219041d3e994864106f899f98b99a1106bb84e25d368ac1139469c8ed97a0424230002a61141135009842306e5368ac10cb94380418e1943a10b043a41b6e84cb92a06e4b686c1001d2c0e057f06ffea550ca41069067f01c6e381da607384192e0f5071d81c72063801a26b95d62b06e5768ac112c3fd33706ba01ae0743962b05a858ec32e5d2010e3da65319076e5d4a415a6007653204325d4e0146062a015d41d7d0748b6e594a4133367c071b0fd419fc008067c41c6306200a652504029884c10af068855c41be506fc41d790649c1cfe072e96b41ab7064fc1ab566163d0cb7548041bb632f071a018b2b75da2b043fc2a9d0ee8ac10020ab067f4cd4290abc0067a81c3c6cb0aa067f01cf90ad56c075d01922066b038d9d82b81c7e3350a3984a93b04be5b3377085a7064e41a2163707c7a106ec612e58e8184b932a04ca2a58c8641071813d612d8ca81067be4ca842c17a032106cc81b7e622b65da1b0402f200a321504ef419e1070cc019485c106ac8021908010729018f10b82199d9a76e590a41db96519041d3f06e8c928b34c))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10aea65d53b041a6b00ed535044da63109041bfb37400da31304de8df53b50bc036d075310804daf6e5d4e413710a6001e26368da65309041bbb0e72e14720a4375db9751906e5f54ec11bb43742d1e100cb81c6e074f419aa00cb97204036e5d411098c1bb627e09388197062626e4bf1b801aaf27b69e8106be07e46d8b00ca7f6994e4106981889aa12f8016a6fd1350fd00db955041881cf472000ba765057c41c63075b81d3406684025d94010b2fdb965904036594410ee0ed00b9751046b48e08dcdccb8c2e9d0a0136423b6be00dc9750499c19b92616617371ee06ca405ea071f1ff9fc04e3695086410180084325044f9bc44a5bbdc5e7071e4e072f4fb8021d0d81072d0b09c0af06ff9a9000698c1cb56ed13013c6eb6ef2235e5074a019751a84766a50b7081cef22c2b42aa13712e12f06cc57cc1b3967b4af2254232b600be1bb04edba97901c640749c19744b62e73fb10fc4fc92c023f54b74ab06b997c99e12b8000da64304fe1df17c19d92b000b35e1071841d3e074901971dc97219076e5c86415b94a300da513052811fd2f4fc3f694424106ec4ee8a997acae129cfec030f8c1caa6e41336e61fa0fe073fc196c0c984280565bb071b402150841072c01cbc070e81c78074dc1cf2066a1ab9ac0184f9c9e8cb0025c84c15b2324127005420104427d439652a041ce1 (cond (Nat.blt j 20) 0x1427510a0401a706bec1d6d06fb59f41cef073f41d2f06aa41dfa078a9dc4490fbccf01af30628c2d3e9508641542a31b045c032e58a011a51a77b47b6a964219043b618a015fd0cb642804037219c1542a10b046533076841b2d5a300c8732043b21ce0176b1a10fec738045d46841c3e962da1b040069f01dfd076898b01ae8a9643190432190a010743108076e8c4241243f21ca01063bc406e844b90855959e7b3f69a8164cba3a044005d09c64da3b055803b190a01560ecfdb6a040c8fda6a0723f6da81fda310906d9368ec1006d9da46858fc1cf10af0a6074d41dec1a007586a5508641129db95219041da0067b428c2e01dba763765074464076074ac1d6f33406b301a2b7310e446a3af009743304c80edce9c4a01b720095320044a2e5368ec10cb932805ca54c6810cb942806994c4241942a10b050a4c428107082e4f686c1001daf09c99bc82e4ea4e9003280758d8c41ca5076b81d740678448cd9482b87796e30dd6e53b74fb4ae63f74ba53a053dca987c00121326075841ce1078dcde430b63a75111ef3a24610b73b50f94ac4a497ba53a047d11a800ff065071c41d70066f53e0c8e5d298ec12f043900da535042cd83a62d8e4a253d41c233790f0018a81cbc0fc06233e3211a17340cb980805cdd9078c41a690769803b594413cdc8b27398a530a04d9597b68e81 0x16356b022b56d001d3d0701b3067941d2f401931078856d4fb8723236db75da3b06dd7686c14682cade1ed94e8184b653a0548d5a2dcf686c12b852b001d37742b91b05d2d8c68174b963a05d2d94e81438a96310906a594c641437001d7c070070804881da4341d6a2fd2aa3cd801cb623919cad9468183b652a043b6dca01077c6dd368ec15a43bd001d65060fc7e60f2d8a8146a077b96898c4eedd2e54e81001e6f6e2075d04a41db87ae074a12841d367b27bc069e1bf81a766f8077902941b60076c81c32075881d7c07ba81aee5635bc06f89c6a1ee55281071dc18e70edb8780432dd020100a5415043d818c1901bf44cbc6a614424100a5103041ca8542da1b0497277a9060c5fd41d2942b851a06df6552810629c1b290edb428043b6dce0143d73b862a041de25746230cb432806d3654e81001db55f267e5e10cb8728059d418a863363d738652a041cfd7ef7eb076f56a95bd9b43210ca011bcc8ed54a0723b59281065a81ca2642d51b04006ec81cfa073e1de99dc32e1c20162c066c5f941c775a4965da1b040076acda0a2692ea59442412c06a7074e5fec1ba30bf00965130418ac26636501a941d37078c87983d41da70680085423041eac1fb7ae1e6071f81dbc00cb984045b96d82c8036e14410640edc878054881ba1145cc2e418a736000c874404980321082014b1)) (cond (Nat.blt j 22) 0x41bb306bac1ae90779c1db5076a49d81e251a517c078dca0b106ad5daddc41b23060941827060841d0b060ac8c5c801ea22323f5308cd9064ed4f13bc1e237f124bd52b4eac7101be0f2dca814c1e3e070a97dd0dd0e55b418eab7da43a04073236506ec01e2207abc506a72c72b062b01dedb6952810cb6438041cfc62327f078e81b4006abc1e6142642506dcc18a3381b41a59f002e5c8810664b44a926207190006b842a5d8c1e6506b8dda41afb07ae89b85f4a90183772d076fc5d02e614a0106b060888a48a81baa077f01da07fc7f822800cb87705bd8fac1e780edb83804e064c1391f981e20075c13a41f321bb079cc1e2c077901bfc5f200a65150428a5968c6c10a306ff8e070f81c243c4073d81cf41e407f067d81d600617ec065881e320708823ff6098cdf93511ede4ae599d55f4990bb958400769c584ba98985896ed7a06732ba1b041c00076dc5b01dfb4e43f307694d00a6103059b20ee54a81078b4413d2e662213e5b75e4b7da54a05cee54a8106b001db23f7088ec9c1e46b66d46c4a658007c9c6c0a12054da92958f08c95d1adcba6df694e81537001daf164077cc1d634bc3eb07c946b81dff0e0075f41db713500a5435042881870070c9c5234b6077a9ee1307500541030421d04201101ce600a31030429550e842c16604632a82682bb2330c3e4e36347e (cond (Nat.blt j 23) 0x10ed67f006421104192f07adc1ca3141c8007dbc3d03901b6c7fa07ab1bf9eb01b7e070d81ea4072c81dac07889106ee003b69541071fc1d35770073f5db81b819bb068941a2f079bc1e79073b41c002e5888173b962a043b6d8a0107ac85679941a50b042e590e010764108041a404a7832941b05dac577106c543da2b0528c196c064d85b6da43a05ddc1e6d87b632a042fc006a85dac1caf769065a42f9cae5068187b942a041e69001f3d06cf1fa9d941e7c0043217046cc1f2a6ed070941e7307da01d7300dba530418ec063f02e5a99cddcedadc32e182016b906a8c02618cc1072e8c07a901ea006893ea58ca41863a42b05ab9ef1ea81c226af008430204313629bd01f254b686c1074f80068941c2d06ff41e6b078cc1dfd638542a044f1ba01d3c6e62a14b686c100c7632071bb616810fec6380406bb6291ba073a41ceb0b954380419ba007632605bd831d8ca01078e1db2e1681862a41b041c706be6e06f6004310305ce5be0272f73d6fa6e9074c406fa6fd6f8074c0006c96df699281b7da94a042004b76da5b0432dd8e0106fe819ae079b06b4006fa41e3706dac1c33724722942a51b05cac196e06789cb41e2c964a51b0658a946c10c1e660799019ec83b962a0599d006ce4043d439571b7da63a045725063b5c9d0ea5a950e8100ab0183f277079e01e6d73507b881eb2 0x1079ddda4db1606edc18650c27216e56a9072d4007ee5fd81be807ecc1bf4065e8197806fb03ac1cf0071e81cec6a806b901a7a67f07b901efe0bb0bc001fb836a0bf767079d41df5334501be17f506f9c18c4065e4197700b8747041c78073aa12e58a81069dc2e01ee1001fb507ecc1bb206181d91fc81be407e841c7c07ba81fbf077f01e6807ca04c5b81bf81cb07b172f07a73273100a8625041afb009864305cf41cb000a8421041d31060071eee1368ac17ac7aa98432190610e54ac10a0981ef8005321007ea54864117c060c1ff81e0507ae04067e9cadcb1db2e0a8106c9e10e842c1730076c801a876e07bac4071dc572807f001ba6060d1e91ce1bd469ddb4019084010085430041cf2db8531905c901ec007e95f881bb4071b01eba073a01faf7fc6af6e4fda965905ef81a657ed07abf6a588641009862105bf01f7e06ed4a2b96eb1336b7069a41ee96b05ee6802a591c16b2da9432905ab41af5068c76a55064106af9eaaa5b50ec1075e4197700ed545061ae50e81c86ed5b043218ca01001f7906ec01e387b606ea01cbc06ed0193a87b962a042a81be7063f41ea107b729541a041ebc07391a95aa0f001f7607acc1f5c95ecc1ba52f206dcc1b7f06084308006e06ea1af01f6f001f7406dc5ffdde81eb17237b106e8c1cb7076c43e4600a964506e36a5281282e590601))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x6e769928110b99ca0fe01ba6071985528078f0adae4b546c1001aec07cd94199de1ee992817383f507dbd0d94428183ba62a041e37a62d51b0403d0a64d52b0690f54ac1244739542a05ce590a81073c59d0028021cc9016fc07ca42a81d6d731667a64d51b041e2e329510a05ce01eeda9d543a04087ba43a041ae287a543a0419ff07d85c9c03ab064f81806c8dd4481ea01ce007cb81d3c078d8dd9d8868c6a87060d5ce0036a594106ae41abf07c8c1f3f0767261ba66406a9c1e003699141669078da4321905c8c1b6b06a9c1e01b3506bcee5b50ec196ba43a041def067ac007fcce941938686b05f5cf0dbc3e9e881cba07ca01d36060c0dc01bfc1002e5954137b1f1070ec2941ab97f4076841f3906bac035509416ff66306a80006fb5dfc1c2525bec1ceb6bf17a73916c072dc1f2507fe81e3707a8c32e582011b13357eb06cd002a5894107ca96432905d9c32e18601769768075ac407bdc1ab706ab402a508412a37c7a81cb42a4061b882f1249d5da41f34072e01ce207cb03b1d8e010761e84a30b501de01bfe00cb974041fb4072bc1efd075d618a946c10bd770fa96219041af90cb7628041cf6074a87901868dbfa98a04384ba9db2e56817610ec76280431d88201076d11ea18a842c10064200041de6a95420906e53686c10a8276006320206a50c824100cd83841df7 (cond (Nat.blt j 26) 0x4287d07cc01fea0628019e23fa060b01cb20778018ba07b908d8cfdb942d88fca072a9a2467885e10e546c1743951b042e10ca015ac0b74328041c0d22306dd800609c1d2507afc1d71077c4e850994c68107ed000a1d82e990a01062c819ba3f223700db963041ca1072a42b5af0cd88b41fe1076dd5381878742951b0418795241c2e98ca010096320041b6e27407de87ed55fa068598c6942c15f6275278426510a06e4f546c1079f40066c88981fba061d8974ba63a047e1bf15f8c9944281062079e8e887d5e801b6cc8ed94a0652e98e81942d51b049b40066b0f901c7c32922007e981fa406ca87008432605dc4186f0728612e98e813b90089990e946c16f7061b05061b59294ca8107e841d3b749632a06e5b54ec1000259080106cd498c1f67262729431a041db6b94d53b0403b73ed06680ee0589fa81c7007fb41d2207dc01d7e079e01fae07f94288bf5a8dce818c02ea1c01071d419fb067e45b08e41ca50788c1d6d073dc19bd00ba832041afa2c183b069f01838077a01f6406bc04ec1f3a1fb3c1875071881db8294c418690b9943a51b04bc4bc01f7306188807dfd5e1aedd008732605ccc1f600e107691aa59f9906942c100a6413041d7ab9da43a048dcca5042815ae53546c10798403d007481a8c007194bc81cf707d9419f122f743952b041d7273d643a52b041f73 0x106006396e1354ec1073a41ce5268073064cc1d6a5354ec107e800061a41965063d01cb7007801f2043507bd81dec062e018bd061a11ac19fe0a18c2ea1d201073d42062f81963064f41cb50028b74691be061981efe07d07bd01ea0077a81a3a072c90cc18b6067f10d01fa80a2ecb06c9018ae074e018b806d8018e5063d01d7e07fb0ad81b7807f886e5b073981d6c06af84401b3c4c28b3073a8308431080418e53a80638c00a2d46f01efc43107bc81de8062d018b96f707ef919c186407b079f81a38072c019fa43207e9828b9241b22062b01d36062d81b3e0638c18f2075f01fea2b406dd81fe01b7641ce4075a81abc0b9432804d08743180418bf062f5c06cb01b381818be00a963506a5b54ec1062fa4c6942c1063b18f1cae4c681072e15808906a400a2b86d4183d063ad1801d01eeb074bc1e77077841a31072a419f342b075d41fe30a2c8ab50a818af062b41f7fdb95439041afa062901b6e07ee06bc18bb441cbc07fe8018c85413a0062d4018c40c11f92d4f0942b961a05823122e07bced3698e81073801cb20639400a2a018b4062c81bb307af41ffd0639772a59641077a8c0064313041bcd232736062cc1f6b00b86440418b00a285b072e01eb47865b71f3007431304fe8032dd1016f822a6f743b961a0529e586942c1001de1f2a52811fb7b4b8d964a055072ac0)) (cond (Nat.blt j 28) 0x10b0da9631905b8c007cfc18fe063f018a4842931b0418a50629828ff076b81b6476cb84a076a550e41fa9543904bc83fb1da01064bc197600854220431d50a010798a15368ec1c7ed85a04046a0b40a0ec1876063bc7d4187d441aad26a7f9060d4907eac0261084107ef81d7a0a3dc40095427041829063a9dd01d6b0086422041927075060ac01f1061e4d06aa5fd51982c09981831141e7d0076426041ff4060c81db007ff828f307cc01f7c47b068b9198025948010609d1b81924073c418e406190182b079f4b9831d90a01062cc6f01836002833061d41dad07fec1d730a09c2825076cc1ba90074324041bb8060b402a549410608c4e018e406dac182f064801967121077d41822061b01db51e10c6532804187c748532a04ee0187407ba418731b71af00c7642043b1d92011af5790fec6480400a2f82901faf43a1e5061b41da507fcc18fb07bed1c01a2343b0a3881d3f069d41ea7077c41a61072e4af52062fc18bd06dfc1b2b07fa418b51e0063b01881ced14207ff41ffb06e844a5fa50c81cf90028bd1e443907be81a74101a60074f818be0a346f068890e81fae0a385106ca818b4063ac186c063e81ea6077c01cb8076901ff22bc062f01b7e07fa06fc1841cec063a41981d7206b90a06d981d6a07c9018e10639c19d6142d01b642392ac0a1952e81cf607bb1fc818e3 (cond (Nat.blt j 29) 0x46b4287a33b0718018f02320c28a6078d08a05d3b3ea5e81001ef43e522e06f9803f8954a93b0418fd0a298207aa818ff0718018fe0a190000a9313046071c01c280a188023d0639429600a4892c83f028a30a09c1e41af52b24418612e0061f52070dc1c76e10864100843200419392419701e3b8da93a041d3c141934062ec1db2064c418ad061d818f70c283e070901c3a932a31b0418f807a8c0862a31b0418f507a8418f600292f065ac18be06bb8a0cb8718041877060e41df50a18c196b0a4e01f7507f841bb3063e01c6b06190192c064a81e3feda5319041d3c22d7e733200292c1c18bb06bac1837061cc19cad81c2d0a2d01d6507ff42879076e41e6f065a4293607da41f73074a4036a5541065a86a17074e0197406de018600648b6a590e410098641041c200b3061a41c287b37e184ba53a04ad0032191010be1ad07a801dc1b41c2407fb02f43801f360019b106d060c0022c062d01a01ae42a10a2b4292d0eb07fd81dbc4a1077b0283a07db02878060c0186c064ac18019293c18b1062cca601b7240e4523230edc76807b3ea6281064fc35d50a01063b80371d5c1079cb72148641c54da3b0403b215010ec542804007d8c18ab06aec18270618d70648018fb2a607fb42869078fc292606e8418e606e8c1bfb060c81828063e81e2d7b4064e21ae94e81060dd0a18c681 0x418b407ad81eb400531010418ba067a4298dbc1977062d489f6590c641062cc0075ed00678b6a54ca41062e41827133001ae30639418e30629c296e064ac29a40798c28b107cb41fb907f8c28390eda968043f6a5a01065dc18f7063d910668019750cb8408042b4026100c13490ad6c1ce11ec952a31b041e6007be019fa1b4068901ee80ed75280460a2fc79c28670b1078b4dd029819620a50639429c032e150126a0a70cb5428041c428ad5368ec1073ecfdb5a041d01d8000a9545041e370a2941e670065320041f2a00532170429e30a2ec1e69079ad0b0cf47a079614ee8ac12382624869000659c18e8063a418fb078cc28a107ecc1bb9062e418b81818ba0a1dc018c84c1070d018ba0a2e01e68063a818e9063b01ce61e0063b818f007dc800639818e70639018f9078c4287f1f9141bb7064981bfb101c3307c9402a548c12330a2dbf694864107dbc1e6506588ab018e700187e0a2c0192f062901bec0018f5078b4287b07fe4d0a0f42837202871071d41c790659418f200a94130418b807aa81ee41b50a288d8c50a2b8fbc1bf0239064b48e818f8063e8193023c065d01933101f6c00a9103041923832910b041976065a00064c41932064cc19670018f0070c08b7ea508641063cc19e323522b17f140063b81e260a1d01c2a0708002a508c11b2952a21b041e26067801ebc))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1066901ebc0a4a910a3981cfc0c74328041c73071bc031d5101067e435b65508641066f81fc196107e0019a0078c0283207ff01fe800da9130610b646c1842a91b071fb61281b7da84a041a6bc7eda5a0695364ec10ba54280661508641f95421906df61528106d8c007af0292e071c0197407ab028fa0a0b2550c8641235f94321907650c8641071dc31d50e01b7d843a041bad00d9545041bf80f1c7ed95a04196f852d91b041fe800196b0a7901ea30a3c41f6d06c8c19230cb75280402dd94410ad36b0648cd9018e50a5881df30a094286f0a1ec1e6707bf429e407fddf0639018f9071ec1ca10a39429212c1ac39bf6a55241a95da4b048e81e250a2cc28a90688478c28b7073dc18edda94109041cea064c4407fa01fb2962d41b06e1b50ec1063a48f00a95ed4b041baac8ea96a061ae90e812380028e5063bc1c770a3dc1c730a3bc1c710a2ec18ba06ff41c614c1a818381418f0a95d53b07f6a54e41078c418ef138067dcdf018e323406388f9a58b4c6c107f80006fe4198183413b0a2076a41c31070cc1cab073fc1ce9060d81864301d23642951b044dcde46063801da6067d01db042a0cb632804dbd8ee9468164ba53a0419b7065fc19b8066e46da9f54b04283e008b1ddc1eff07ed699354ec1962d51b04197b062e1b890ca546c106dda9b650e810018ab0668018bd (cond (Nat.blt j 32) 0x107e9c7a75d94b069d364ec10ba7638042dd50e011e407ccc1e429a50019ea079e81ab81360a3f81f220a5c01e7c06b8829b62829e92c5a41bf4070801a7c06ff828a80a6d01ae60a98c1fec0a289006ae89141aec070da9db656c1fe94219042e9d8a010748c007d54cd41da8076901f2e0738828620a09829a0075b75d94b041fef0732a7062a81ceb076077a85d94b041c220ba8528045981e00067882a3b07be8296807f901abe12e0a2801bf806fd81a740a3d81e7406ae829aefd95219041beb1c1e7106abc29e0c76d95b044fc2ea1ca010a8d82921074c41ee707afc1c31070cc6dce076841d7f0a09edd364ec1a84d93b05b0ba842805b74006ac41ae107a841f2f079c41c8ca828e3b7da85a041f220a5d01fe4061fc50a3f2152a4ec10b854280418d50aa46c106e8cd880065241bf2330001b6d3a2066d42a2e07bb4293b07edc28630a19c286d0a5e41b6b0a6c0032ea001064c0196c065b81ac1a82a2b0a1c81bea06fa03b6dda010cb760804c848fc196b00cb76206df6a5681075c81d7007be01cac073c81eee0a5a8c0a5881fba341fb4061d41c3c6b22c4bc1a6afda9109046271790caa46c10ca8438076a3e52c13260eda878041be70028ec074881c7a071d81a213900819e70a8065a829c04d40ba8548076a3e56c1001eee0a5801ce8da93219041c730728402a50d41 0x51b83ea1b6d0e81141c72004e7ea5506411b4a95fa4b0429a5077942977fa4321907ea50424132b076dc3d019fe002aa11000aa8090aaec3192802aeb0a6dc6dc22f6002a7f1b6202aba009865704447e0a5b41abb0a2f44c4297d4a70a2a42ae90a6d4b0788c2aeb06bbc2a2076db95a04af435d90a0117b10000a9855041c3f068ac006ba829fd1b0082abc07b881cb20aa8c1f62070f828b606bf81ab713e0a6c11e41f7c07d90282c187071e8b306ac498e0140a8a8292906ed436dd8e010db76280436dd920107606ac82a7f07cf81eb607db81d68075881d380aaa41f640739028b40a2c829ac06bc829e00a6e01dfa07de028280a0a85d254ae86c1942ba1b064cae86c10ba0db742804806bd81ae2c7db94a071f6e56810c03b61d01003e9acdd76e528174db93a041e82a82b4007d8c29b5074dc1d3dfa93219044b01ce80729830a8078075cb1f6e1281073940073f82a41ca2c7db85a040077e02a610a3d8036e1d0107a941ae1017dc1baa0a7bd788db019f407cb01ea607a901e7a0a5e829f713006006bb058029e00a4a01c2a070a140620c29a607cc82e9d9201066b0b06be41af506b8c0067c84f81c281ac50292607ca8297807a901aea0a6f3fa5486410a6f510a2bc2a6a07fcc2e9d4a0107a801ff44b11dbc802dd090106bd41beb0a59c1abf075dc1d7106bc41fb5)) (cond (Nat.blt j 34) 0x1072dc806d9c18c28ab06906dec2a5cf040076436041abf37e0a4d01e7a0b10aa9d8b92c8622f0a8881941da80a4f802e544c17c2825068c01aed4a22c00a2a08b42a200076432041d7b0a81c1a3527e4d3881e2d201a6e002930079d82b42aa306a88292e07bb01cb262a4ae06d8b236e528107cc41b6d0db87480428a406206dd0289cd5d71f6c1db80a8e01d3e2290a7f036e1ca01077a41da107700b7653041ef207d8828ae07fc01f7c0a0c8293c1ea0a4d92bc19e8071881ae647b4cdd84075d828e54ee86c1068bc9e0d4bc0789e192e8ec10699c01c1af25210ee86c184db93a06136d4e814b8531ba0b047272078852d92b21b6e52810001d90c4106ba47bce1436e192010a0fc1d6d4b300b9535064c6e82c10210ae86c100b86450618ee86c11f406bb49a1aec0632ba1b05d36d8e8184db63a0419e60ed8428049bc1abd951ba0b040069981f7e0a7b028f207ee0292432b06206c9836e5520101c06f0a9942aee4d906add2cc29a20a6801af007bd028f20a3b81e38501b3007c8003b6e9c1071cc1efd5eb0db8738051bb21b696c1081d7f0a7e4007bc01b2c602aea3d506acc1aec0a3b81efc071c0036e1c81075ec29bb0a3ac1ef307c8c1fb11ab0a1bc906bfc1b330db9428041803b5d8a0142552e86c1954ba3b0429ab077ac297d941ba0b04cc90cae86c1076f41a24 (cond (Nat.blt j 35) 0x41dbc0a5a01eae0aaed9893982c9d07cb803b6e9410a1b429772250a5c41b7906eb470a0efb6950e4107ea01b2853506cb41e3806cbc1c41aa3222405c8db96a065ae95281076d81a351a04b3c8db64a040241a351800e006acc1f6306dfc293f07bf41ce35028b707506e9c2d5da01c01b7306f07206e077ac2a6b075c48f02a2f076d4296107a9c2f82ab463b4bf07ddc28e30a0941fb10acb829711ff6b6071a41cd038800b9846041901ac406be81a33067f21b6952814e60ed8638041e30077a81a81ae9068ec006abc1f3f06dec293b07be41cbf06e06c06a0779c2a67075b500a2cc8e02a2b441f730a2fc282107eb428630a5b47ec1a2e0788419ba00b94350650ee86c14ed741e37069e124ec1f82a84aa5c6581c71001aac07cf01b780a4e01ef6072f0d0a2c01b81ba00ae76106906db01a01ac19c1de40a990293a07a802dc2aad6344b80a43c1f200a2f01ffe0a180296a1f80a590c2c20a2e01a7a101a2d068ad2a41840282939079fc2d82aac06aac293707bd41cbb6334b706dacb0db94380419c1d680a5a07d81fa807ff028ba07db81f3a06dd8b0660a2b81b01b7e0ac73f1c5069065077882a622330a89829623a2101e2a179078a01a7506bc929c1b2a86ba54a04880f4e8071b4a93e94c4241001901d650a5947cc1aa707e94293307fe428b707dac1f3706dcc1ef1 0x773ae96817b028b64dc53a054e03b590a01281c3b567fba32190400aafc2b7449574db53a05932d4e81062881dbf87cb54a0460a7d01c300b70a74fbc8db54a054a41ef106eec1c2996cba5a04372592010dc6428054b80c86db5b061b2e968152307bac02c1ffa6f9072b048c1f3606ed836e612010638c1ba10a8cc2b2e0b2076cc2bab0acf02b2a0a7b54d09801a220a79428a707fc54a428a14f90649c36e59201076994941cb8b96fa5b041be50ac0ed8648061b6e96810a18d50ae86c187db54a043b61ce010a0c82aa6069b54cae86c14ea076003e42a41daa0a6a83903dc2aed06bb029a40a5e829782380ad9c28a007fa81f7c06f07b81407cd8283e06ee01f60073f19d01b42ac1b836e1c6014f70a3bc1ded078d41e772740a99c2981e230aa8d200fa955053ecd201a690c1b3f079a81b6106ad41894a48d4b9539c0254c541233078e5ac8006ce0a0a1a91eb236952813f1081ab45262e22ea0d3d41dbd076fc1e01a643bf2ee001de0079b01a75fa9531907ea4c4241069d800768429a106cac1a64007643405a0db86280436e18e01079801dfafa95109041af8069a8007cb3236a5a8107d0a0fc1fad06cb41b3206cd089c306c941dbd061b2a5bd52c1001a3a1a54b81c00e706ae81f6a06e98296607c901cea079077075077c82a72075e1b0a2f898c2a360e50b9)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x41c2395cba3a0437255201005bc1dc1bee0aa815cd7071c02a24074981b5d941cf807e881c220db9808041ef50aa9c18b90a9b42b7a0ac8c1aab3e60abe42af706e0a294606957b0dc8738042a36c8eba6a059071c7fae886410a2c01c550ee8ac1101bdeb01aa9005a41c41be80a9e95b51071a829fe6206ba73f073c81f7c06ff02b2d1836e60e010aa8418b30a1942ab7073b41cbd0ac8c1f2f0629c28ad0669594ae86c1962ba1b0418aa062d818f4001b41be4065a8182f1650a9d95a4d0719829fa0a8d01c6c073f018dcec1cee07de01bf8064064982b2900cb982042b600adc03d01df50afb49181ce9073ac2aff07cac28a90a59c19a1965ba1b056651ba0b041ca76ab078cdfa889c192b068d819f1064cd9a25cee86c1975ba1b0419fb7a50019dcd41ce813f07dc81bf27819200adac1bbe0ef077c02be8068fc28be094fd4d94bdaa000667340739c4f81f7106fc5d063fc1bbd0a9bd58860658c30a38c2a270718c3a81828073d42a3d4e2702b6a077c4283300d8741054d41aad408881b740a6a8757054a56e53c581bee002aed06406eec2a6d00a5425040294c8410a8a54f803e99541071804e41cf0542a51b05672e073841f6b06fad7063e42b640abb5fa9ddd3f1f80b0a697b6e84241feba1090402e840c1072eb236e9a810a5f418725330af981de706f9773ae9a81 (cond (Nat.blt j 38) 0x5e881d3507efc1c3f0ab065b41a320abe42b70069069bc1f73067a439c1ff9073f47066c428f10ab9418f70660a6bc28a90abec2a7b0aaac2abd0aee06a85f818ea0668c1976074cc1d2106bd819c18eb3836e5ce010708c4069064e418fb0acd01afd06484010c80815fafa53209041c41d60072c01f01831001e79739652a0418ea063bc1ae7063f41981b250028eb070942abf063c41804d81e370b0bc196f0a0f429a90e107ee41c390ada82ab70ae880194c94115206cb418fb0d1065dd8941d2c065f0b4e5d2e8ec10a99c6065f819710a4e41972002b67070882ab40adfc286c101aa3146074a8197d065d110a4e0196d0a998196e065c49065c000a0778074ac6882a81fb5070d42b667c1c210aaec18ed0aacc4c81e330b0ad69d6981a81d390728c2a37502b3378287100b6535042a6a072988074981d280acf01f680a4e02f028e60a69019be3c29366c294e073982a640a9881e3407ae8196a065bc1ca40abb86975ba3b0436e5ca010db974804196b749652a0430659c196800196e5fc065cd8c6e82c1064fc1968065d006e50a207eb45e84a81e2b0b08ddc01a7a0a18c1d4c8201142b34073d81983b61ca01577079ec1ebb0a5e41c29a32cb0b0481c1a41ca2070982a2a65dca3a040070a049428ba0a0b194ee86c10659818b20789e596e8ec10096533042bd5c41f39 0x41973064d41a7c0adb848c1b22007907882bb8174079d43284d41af70ec7ba0a3cdd0ae86c106bc829280758000ea071842ab30af81ee07886b402e9d9c1065c01ffe0adf01d3ec7dba6a0436e9d201075901837fa7421905d89f9c03ea1d410edc748041c790038dec41d641bb07fb81c6e0ba065f02b7f07816b16a070e82aec0aedc1e6c0b191a079810069f81a610f607e882b280a0a019f8074b019a4342a7000b9656042875072ec02e58cc1181976fa65319043066a819a9975b63b05af40066b419a006c8019a163e98c42410668807aa074f46d02f01fe70719c1b459058c600b9651041c320abb018fe0a9a01cb46a9063dc2b3c4880ee0a0802b77070069d81f7a067c01d240a3e01ca0078e01b220aac86c54fc21a5066a95981afd064a4906c94d0c1af306cc407a8074ec6c82e81fe5071941c7f0b1065cc1bfc53f070c42aeb063f42a67072cdaa05881e630b0ec197b0add82bae7f10668fe99442416b706bf01ca5ed94e817f2069ac1aa47f5006bc4fc1e600b0e0e103a81ffc7a5074e02dc1fe2071882b7306c069c81f76067b01d20065e02b81970078d01a350abf029b20a3d02b41c2e0aba018fa0a2b02bab0aeec1a4a061e43007642005fb4197f5b506d6b406be42b89cc1bdfc01b1bdc1e7f06a881a3d7f306e069a400b5070b06b42acc078c836e95201)) (cond (Nat.blt j 40) 0x401f97ef076886a41eaa121071e0282c0abe01cac0aef42d987c1c34341e7e06cd82ba40a4c02068d8182007f802b41d7e004801c770abdc7e06a01ea95de070ccc079f41b350ae8c292f0ae842b295fc076bdabc1eab54282b072ac2ae90b091fb81ca90669819725ff06ff050a7842b6100c74240430af62306ef58c7db54a0429f92400aee41d7c0d8841bbb003f02827072941c730abcc7d06901ea54da070bc8079e41b310adfc1ca70aee02ae5101d7bc7db96a05cf21ca8106ee001f11a107a883e42bfd417071c02b22141e766a807a90197f065ad7e01bf50a0901ca20abc01c2c06cb82b7a5f5076a02ae27e7075e82a43c80321c881072d43b71ca01078403d029f2542ba0b0401ed17d079f8c4c4f81c280f57e3075d82820072803b019ae0aec42a81c6c0abb01a7306cb01afd06bf02b3a075c81d74074b81d6a07ed05f829320a7c01a2a0a0e81d3e075881b38064b05073b83069e60f25ca8106cd82b7506ca400a3a02b3a0a6071a82b24064d82aea0718e5cae86c11018001e9179079e883c4e9efc1af9074a85e82836075c83c41ffc071f02bad0a606ca01d6e07ec01a26074e81b34075c03a019aa069bc2b3606c9c2881aaf070901c680aba02afa0b1fa64219057b04981b32065881a9e071810ac197606ca0193006d998002c720a9f036d90e010a07d90ae86c1 (cond (Nat.blt j 41) 0x10020b28402271f23c2bac0aea829380c1bfa0aa9829320a2a81e2e0a190296c0ae801ce6078a86f05ec1f2e4bf1f6072e81cee1ed1fc0ed7648040342baa0a4d82cae0ae982ba82257fb076b81ca40a0e029340abd81cb80afa4490388c072d8506c95ea4292c06a0adf0198296a0818386fb0bf074982aba01fe81dad2240a0dc1cb7123302ba70a4cc46240d7d01a6f0aed41ca30abd42be80e12c1cb57a80690650a2ec2969482c83881a2906d984adf801a76076ec4961f6d4e81073a01a2f00889fe01ca10abcc2835282ba50a4c41dab072d42be60bf241cb309e9819c18c29670ae9c29330b2ac1b220a4a42b790aff019eb06d8428ff0adc42b210aff82c2e061901a606f80ab8c50028347f7242ba40a4c01daa221072d02be50be201cb20ae8848018230b407ea028fe0adc01ca00ac802bfd0ae9829320b2a81da6076a02bbc0a7984f029660a1b829200bc075c81d76067a81a60060d4037258c1066b818331036f60addc1fe1975ba2b04182e0a2060b00073fc1d210aacc18210b80add41fbf060ec182d067f4182b01fcc1da61fd0a0c01cb00fc142b7e0ae80292c0af842e840b007e901a2a066c41da20aee04e029b20a3e82b6c0769029620b8072b8286a075c81a3c060c419eb068ac2bae069946981af684cb63a07e98c86410aff41cfc001a37060841fe10608c1d7f 0x10add428a90a5ece7a136e8a8184cba2a042c3d063b81afd94cba2a06529d4a8194dba2a050e1d4a81c8dba7a043b725201783650ca010b1a028e67c1bb6328751a046f51066a2e9fd96c1079e01d6c98db53a041b20001d42b02a01b41cdf06907006a2b10a1f836e842010b59c49c02e9454100a52100436dd520100ba5170402dd44c12459c2b640a1d81afa382b620a5a002e8854165dba2a042c667700098424048d8c0a2e41da50afc41f2b0edc938041f2c324f2e8a81302c2f38d40f1af06ec9184d653a0488fd94c8641079a4007a7c1941a1b06e701fc28700acb02c602a394a652a041d300b08c2beb428751a05da036610a010e98428041e22075f01dea076e0286a0a3a0293c06bb81f24ca8db7b0432a10a0107c8036ea0a01074a20a9d4681ca7d65b069d6d8ec10ca74380421d4ca01062ec3d42610ca0184a653a0400d7070a001028760060a1ec025506ab402140d8754804019206dc001510b87548040242bbc00b06607bdc0381941e7600d06407bcc030287c00b0a1f4028287e0090a49402029620070a6d40182a6c0050b0f80102c3f0060b3840202ce6007070c40281ef000b581ee900a5402a194c10094c1ee800848029d94c10070b1800182c690063802a594c10040b18800c2c690050b0d00102c350080ab9c01c2ae80060aba40142b280040acdc00c2b60))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x41e7d07adc1b7506ea800f712a0f50f60ef1290e912d0eb0f806e881a028340b288ccc2d980750a4802bbc0b3c029c2bec0afa82b220a7c003b6d9410a9f42b390abfd50660a58c1e2f07da72b61b053753b62b0421d4c201202cb0069f02bdf069751b60b041bcddc1ba00773f50709a629d4e81a85b61b041c2306fd8ca144281a83b61b0432a0ca01003b03fc3a83ac38049048038421d4c60106928c9c2a8c0a3d02bb007b0a694ca72a04035949410ac06ff41b1f0b1f028ea0a3a2a16d8ac10943108042610c2010dba8480610e986c1003843883b03d82d42dc38c3c418402e984410abac1ae800b863304bf428032a152010a3a42ba50700b2b4299d4ed86c100b753504289ccad86c10ca754804369d52010a3c860b1e25298ca8194a732a040358c941ca7d63b040842a61b050f90a14c6810eda848042aaca85d63b0400b10e40e00a90a30e30b00a60b20a00a50abd02a380a6a81b3cdca62190428bd1ed0a2e42b752ec0600c985480418e706d8403261101985a62b06616d8ec106ca42c3f49d4ad86c1402c7a0c94328044070753b60b041b41c7c30325082010029c2fc2e81ec1f028b00adb01be42e35edd4c8641532b61b05e06ee4f07a9a9d6d86c1075e4d06cb819b43c00a30b60ba06d0720bb0770780a2b04d82b680b1f0afd35104550b5d920075215055705e82b77 (cond (Nat.blt j 44) 0x134297d00dba75041bf1102a6c07ae01eb20e985480448018b00b6342cf5db7521904017716016e484c84e45844d44ec4f1524297906fb819ef0718480b0c41fed0ada41a78ba5d62b0419ec0b3b80294c801067bc5527631a042b362a6294ca8184a532a042ce064a1cc0afa8b240171168304e84ec4bc4cc4d4f13600a75440419e60ba754804297106f9819e7070e42bff0bb98a752a06129d4a810b3cc2cbb501b64427610a042b2e0af92e9758ec1ba3d61b060a94c68142a310a054c5d82c100412d0a5e00102cb90050f907a980102be301112c0a1a00444a029710111270fe13c13e12940d9429320b90b48920e8060b039870e70be0e9079881eb0079f82cae0a6b82a220aac02b6c07fa01b2f0ea82a631a042b21101a81ac3b01b3106d731b60b041c60a9cc681004e849448c4e04f4d0f9304983e84e4e0e3079e8292e3610e40e50e207ab029aa07f903981ded0dba838042d02b67098420804015080c1752b60b042d82ca60e714391184a753a0438a0e9d4a81098320804394d072e800e70ff103ec4c04d450fe0f80f2182ec1e720a498ce42f02f42e81ea40a6881fbc0be077941be10b2a02cf6060801e360aa90907ef8296a0b32e70e293ca72a042ce1071901e038cad82d01efd0b50020ed12d06c0020f206e9400ef0ee0a4801de807ae0193f003b439c20a5f42d38 0x41906753a62b041cb706f0b5d42d6b0a6fc1901c34db753290419bc063cc19bd0e007bd029f2437610a042aad13a0b0cc283113b06782e8b586c10a5c0017b0771741b517f17707a1a31a216b7c2d6f792193702bab0aaadb0a6b42a7d0acbd4732a61b0540a6f81cb90a7c01cbc0b8bd00a7b0b301eb210197c28f5edd758ac10b4cc18ee85b732a042878005dc1cc6c45a45cc6cc1d81c05f8e3db602aa75c29a93429e920907abc2b2b482be30a9e4029d4d41078941ec4c8283006e982d220edb82805cc6982c100ba822060adcc6810720adc910a1c818e7005d45e05c41b46ac5b45e41c05848255482aa14429a31c29e300fec94043fa6120107a9c2a712090a6cc1cae0a7941cb10b8902b2328197110e84b752a04c065ac2d32b85d63b04384016c0aba82b6c0ba06e842d30005905ac19c6945bc5c85c459c1e05cc1a8029d4cc1dba753904d282a79242a6b975a63b042e5d52010a6ac1ca60a6f41ca90b7f01b750abedd4e986c10add82fc1870072c038661698ec106ab82cff0b9752a61b042d280b294b752a042cedd758ec1005fdd13d1370b5b81c69072a41ea107281ab8307ffc1cab06fe829b70a9a41cad072b01cae005e84d85d85f9c13c07ac81eba07ad01c6807a801c7ffdba539041ca906fe029b5072ac1cac004f85cda5c5bc5904e85945981ac01d94c01)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x12291f41e10ee1fa06b06e3802a1cdc10658c1f640657c1cf60ae882c3a00b7534057532a61b041ce0ca986c10a8075c212dcca81079e019e7079a060a9810074b02a02dae428651a050a1cc6810aeb81d6e3594e81073d14c9842c1542c7c0078478c7b48901901d240b98328041ee498a653a041fed1a3007cc8807f07a07a83bc1883846f87807a47986f46d0193707ce194c1cea0add87144ec1a2113c13d84b753a042d7b066f81f85b42db713f074901d230a8dc1d200a8941ee107b0a9ae5d6986c1b8da73a045bc1e6d007f07e07947bc3b46f5e742f46e591e01ae1b0064cc1f345500ba732804029d4dc1341ce40adc02c280a8c01cb30b78c5e662e94e810edb938041cfc00ca9320652dd4e8120014c84c1932a61b041cc0250c9810680b5e419b2078e45e0585d46982c1073b92f81a62073842c6ab85d61b06e0f586c10eb0798001e21aa1b80ab1ef1eb1ec1a11ad0b000ba751041cb80ad9019250aef002e9d4c100ba726041f240aef82da40b5ea4edd4a8106a0b59c29b3b85d62b043b819a9843ba2b0401a31bf0a3286982e46b02982bba0ba753804029d4d010a7a01a3e070f5a802c019ea070d419e70ea067ac29fc00a743004297b164073d8b0b5cc2c3d165300186842ec014680021d4d0100317e0e000217d16f006846d81e82b86a05f46c868c2c01f401d50d81 0x520eb2c400ba613042becfeba619042be707ddce073c01da4004c89d42d44c08b08c92224225542801903f44a01d7c075f612e9ca8184ba73a04d00e9844043a50ca01e6532190402e610010a2d838803fae5010e984080428e41eedb7f65b042d2506284a610a041d6f0b3882862ebaf65b05207daf23ae9e8184cb72a041d73075d81d750088429049098829c4887075b82d200b0e07a03076b5f063242cbe769cb586c17ee07d8c2831008f81b2c0ad07d882bb8008b489c8808b888449044c1a270084321041cb0075cc6d01d770af981dad075f01f3cdb742190401fd0fb1fe12122a2610fe23c224402df8286b85076ac5901f7e07ce8400a8425041ef00a2f76e9842410a1981d780a4007e87ec4b888c3f83e089c8f88843e42df53471ab068f82a731ad076a01f3707dec5842ea10e010b7aa5ca986c1242a7306493ba82a045bc2de007bac28b80a1881d7494cb72a041fedcb586c10b2c001261f50f81f2081a37076881f7507cc42c290a1003c43dc8c87bc7c402ea1081072b019f407da4036e1d410b0981f801f11f0074d050a8e4685d6e5ca81007e88903b47b08c48b47ec4803c87bc78c7b8196807da42bff0b08c1a81901941cfb0660ae9c2d7d4850b7a42de30b78418c1af906bf9a07cb402e60c010a9a02bfa7ad0b9843806e1768ac117c0b6a82b4006f1f622022d) (cond (Nat.blt j 48) 0x40089c0197e009f05c89a49b4ac83c8ac45bc9bc1c81bc1c2e20a069cb23b6de8113700b9742044064f852310c1d7907ec76ebd96c1076e81d29076f01dbd005ac5b8ab89e0aa43b81b81ac1c2a106069b84d002e9d08174a653a041db30b08428b10a206488027d2742672ab1661652a116b06b07a07f8828b20b0b828a80b0c81f3b22f1fc0a872a651a041b210b8bc2ae10aaacf076b401632a42721692a926527526c066069078281cff07ef02bfe102a030ab801dac0bbfc1dae0769090b8b88b428850b0c02d20b7d653a041af707598026426326f26c0769c2942aac1f81220a900580a849ac39c3989bc5981981cfc0afec1f01fb9063075076b428ab16dd7586c10a70b3f02e5d4e010a098a610a042aa8075f819200769c2aba07698013c27d0e223e235162062073e02bf707806d06981f2261f30b89c1ef10094324041ee0076941f81da40aae002a013d0e023317016023d13b2370600ab06f128748bc913323000a8435040194c841076947fc2d37076993181a3c57000cb8420430730741b14c1eec0b8882cf407af01941e828680640aad07b01da00aaca52e9ca810769d7076a41da8076a802690ba13827627422e0bb26c263264006531305707aeda702bed076075c401352790b9136274230236642901a04844b16228229076801da184a652a0419730b4d492851828bf 0x10020cb9c6c000d5704bc00cbcc2afe00338292300445a27a00441993cb72a0400c81b513e002606c82fc00980b5b4008ae1f1a900329293b742a0401130a5bc011100a82130400d10aff80106a0c0b40032ed2a4e994a810020b9e003112ea2b61a42a71aa27d1a72ab2bc2b52b32b83830aeec2c7107de89e83a4ca1946811382781b4136079841d6d00b8c4a0af8ac091a84d41a22a52ab2e42030aba45e42c3d0be0b3d429650a58c28ed135061918ac3bdbe89dc2fc1df81b3078841e6c0a3bc3da0add46810068142af20b9868cd1272a32a906cf41fe707dd8036e9cc10a4e81ded0a5901ae91ae06b9c9d01df50032a40ed0061a30eb0081b22600090b8b80246801fb900807ff00282af500b27000cb987040242af000917926200827623600727523e00627417d00526907c980109c82e610a01))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3022 : CC8.value h 3022 = h 11 12 14 := CC8.value_turn h 11 12 14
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
        exists_eq_left, v18, v3022]
      cases h 0 1 2 <;> cases h 11 12 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
