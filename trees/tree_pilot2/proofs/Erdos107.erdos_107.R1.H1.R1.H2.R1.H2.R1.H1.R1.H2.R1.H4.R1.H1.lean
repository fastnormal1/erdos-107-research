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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,false)],[(18,true)],[(3022,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f30ba95280400bc0ecb42804013107654280400ed0ba932804012d06543280400e90ba95180400e70ba94180401270b654180400ae0ecb708040123065410804012b09821080401290b7210804012708721080401250b6210804012307621080401210b521080400ff08521080400fd07521080400fb06521080400f90b421080400f70a421080400f509421080400f308421080400f107421080400ef06421080400ed0b321080400eb08321080400e907321080400e706321080400e5043210804006200fecb40405418003b72cc10137803b72c4100400feda5040000007f0403fb68c100c00dcba5040280372e8c100800dcb95040180372e1410019002ea618100000023c100dcb750407c02ea5d810028802e61cc10028002e61c41001f802a61d410000002bc100ecb640402c02a6194100900a98630406402e1d8c101700b87610405402a1d84101306f0098765040441b40261d8c100600ba9560401002ea550100000017c100ba95204020021d954100600876530400600098745040000000f04021d914101800b65440405802d9508101400b654004048029950810100096542040380259500100c00865400402801d9510100800765420401801d950010040065426040000004f040195090100000007c1009870704018014840810040042102040000009f0400c84081 0x661d0c641006fbfb688641006f3fb6486410079f72e486410079772dc8641006dbfb588641007e2a6188641008a099261d88641006c3fb548641006ef72d486410019772948641008f261d48641006a3fb508641008e261d08641007a2619086410068bfb4c8641006b772cc8641008c261cc864100782618c86410151a7dcba6090401a5dcb95090403f72a5424100ddca5209040172fed3209040170fed51090401f72944241005b3fb4c4241006883fb2e60100316a00216b006cc5f83b2ea601005f03fb2e201004ec3b726201004ec3b6e6201005d83b2e6201006a43aea6201005c83fb2de01005c03b2e5e01005b83b2e1e01005b03fb2da01005a83b2e1a01005a03b2dda01005983fb2d601005903b2e5601005883b2e1601005d42ea61601004f83fb2d201004f03b2e1201005bc2ea61201004e03b2dd201005ac2ea5d201004d03b2d92010059c2ea59201004c03b2d52010058c2ea552010068c3b1952010068432995201005fc2e995201005f42e595201005ec3a195201005e42e195201005dc2dd95201005d429d95201003f03fb2ce01003e83b2e0e01003e03b2dce01004ac2ea5ce01003d03b2d8e010049c2ea58e01004942ea54e01003b83b2d0e01004842ea50e01005842d950e01004fc1d950e01003983b2e0a01003903b2dca01003883b2d8a01003803b2d4a01) (cond (Nat.blt j 3) 0x1336da97659040364dc87659040362ea87659040360da8765904033e37ad98765904033c378b98765904033a376a9876490402efdcb9549040179dca9549040177dca85490401772e9dcba6390402e7dcb963904032e36aa9876390401712e3dcba5390402b4fed95390402bfdcb95390402bddcb85390402bbdcb753904033ea9875390402b7dcb6539040161dca65390402eaa9865390402fa336987653904013d2afdcba4390402addcb84390402abdcb74390402a9dcb64390402bea9864390402ee32a9876439040276fed54390402a1dcb543904012bdca5439040322987543904012927bdcba6290402e22fea987629040277dcb9529040121dca95290402f8a9875290402ba2f698765290400fd26fdcba42904026ddcb94290400f7dca9429040269dcb84290402eca9874290402ae2ea98764290402e8a987329040261dcb63290402a82e4987632904023ddcb4329040272986432904022cfeda9190400e5237dcba61904027e2baa987619040226feda5190400bf231dcba51904022fdcb95190400b9dca951904022bdcb75190402aea9875190401fafed6519040225dcb65190400afdca65190400afcba65190402682a498765190401fddcb64190401eefed54190401ecfeda3190401eafed93190400a1dca93190401e6fed631904023a27698763190401e2fed5319040272 (cond (Nat.blt j 4) 0x4042dcbda53a0404b0987a63b0404ae987a53b040470876a53b04046e4aa876953b0404a8874953b040438864953b0404684a4876943b0404a2879543a040432869543a0403f9cb5da2b0403f7cb6d92b0403f5cb4d92b0403f3cb3d92b0403f1cb5d62b0403efcb4d52b0403edcb3d52b0403ebcb3d42b0403e9cb7d32b0403e7cb4d32b04042e876b52b04042364ba92a040466987a62b040428464876952b040462874952b040460873952b0403f0863952b04043c873942b0403fe43a876932b040438874932b040436879542a040434879532a0403f6768542a0403f4768432a0403e0864951b04042c872951b0403bc862951b0403ba863941b040426872941b0403b6862941b0403b4864931b040420872931b0403b0862931b0403f9326541a04042198a210a0403bc3f8876950b0403f6879540a0403fb3f4879210a0403f9639210a0403f7435210a0401f7369dcba8690401f5367dcba76904037e365dcb97690403ac363dcb87690403aa1eddca87690403a83e4dc987690403a63e2db987690403a43e0cb987690403a23befa987690403a03bcea9876904037e3bada9876904037c3b8ca98769040324feda959040322feda859040320feda6590401b932bdcba659040329dcb96590401b3dca9659040325dcb86590401afdca8659040321dcb76590401abdca7659040 0x43fb2a60100ca9810400000fc123423600ba766042e9d82010ba7638042e9d92014341be2f21322ec0f80a23ae4f64ee00d9545076550864156bd943219042e950a014a22ae014af72fea6c1014a72f6a6281014c96b263b2de81014972f6a1e81015b21ff69a81014eb25fb5ac1015a169261fb5ac1014a159a1fb2da81015921fb69a810158a1fb29a81015821fb25a81013d72e769ac1013cf2e369ac1013c72df69ac1014e15d261f69ac1013b72df65ac1014d15c261f29ac1014c95ba61ee9ac10149d4c21eea5a81014b95aa61e9dac1012dbb67e96c1014aa1dbb56c1012ff2e7696c1012f72e3696c1012ef2df696c1014fa61f696c1012df2db696c100d872a3656c1012cf2df656c1012c72db656c100cef29b656c100ced2b72eb596c1012af2df596c1012a72f661681013c21db256c1013ba1dae96c1013b21dae56c1013aa1dadd6c1012fddaea56810139a1daa56c10148261e996c1013893fa1da616c1011df2e3692c1011d72e3652c1011cf2e7552c100bf72a7552c1011bf2e3552c1011b72df552c1011af2db552c1011a72f6952810119f2f6552810139d1972f595281012b21dae92c1012aa1daa52c10139261e952c1012fe62995281012913821da612c1012892fa1da552c1010df2d768ec1010d72db64ec1010cf2d758ec1010c72db54ec1010bf2d354ec1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x13f0b6ca95a0403f63380b742080402dd090156426600d93130519c190c4201426310a04ce5102a57b4ec1a54ed3b052e02bc2b400043213055d15b001d0c901225748532a047c36a4c8241427874a93b06a17b4ec10fea878040201f8d8558d1acac4c843faa620143a2765ad47e5f80ba8748043fa1d2010b76428044c43b7aa54c6413f0426531a046f54fc043a2684644787c9d18952d803faa501442e4cdcbc44bd25397530b874280535165700d96872f6b8fea6a052c404606d2c82d90d8991884e12c33453640f691515b93551d0589617e0fe9848042e1cca010a6327651a04df400753208053da6531906997b4ec1427531a050814c86e0042757623f42d23b437503f2a620100fca940500fc9848057d52984f82e1d52010a932700da655054a3699486412c2e1d0e010fb87480402e1d101437652a042e10ca0153a984a53b07694c8641076532804af4aed1e6e3f29a810000000bc14be32612e528da542190403fa5654242385c9a89c060fca8780403f2a1010ec0fc872804cecbcc7846a53ac02dd890100ffc9949c56a4b3ef22156722b562564425475225263caed98a042ea1c2010ba8628042ea18e011f337916f16b5214e93b93a31e90b76328042e9d8a01369261c76d93b0403f29d010fc76280403e51f753d5341fd3f50feca58043fb29a010feca78043fb2a201 0x10fe763805dbb656812746226266a24ee13632463b4fe482b4a914da95219043f4b53b423d95432905857e3f80715fa12f4a8638542a06a17b52c1013cc2c0498ce59f53a44c54958a538cbfd8d93e549d5a52b41858288d48cdb0f70700a86765372eb0ba532806614c8641d953219042ea14e0128696a3b656810ba8648059f95d51ae550c864123e0b6432805794eb5284294043267462000b7634043c002dcc9814a62b85b20ee1c1982ea1ce0106407c2a74a3a86d95b06a1bb56c100d9513042dcc82014ad3c042a1ac874a53b041907bc02dd91010b76438042dd0ca01432651b0400790ef4b20fa3264f83b25b44bc3224244ac2e85ff2e04f00740b87418041e82b0ca46947ee5d0c86412c02a54cc10e0072749531a044f91890c08c07c16c82d0c8201742951b04c9944281da951090404b30700e62f93693a94a32bf5f64b900da53304cd82a47182e45a07d003654dc10c1a419cbfc03faa101001b0388d94194c82014b40b653280458d2b4bcce8c0194c8010b31f40c2e0bf87b8cc82bc70634a20ea4e0686176ea95439041986e419c1940009543205594387650c8241012b42cc1902e8be44f47a4cb42aadb2a16816c03aa15415bb0eda878051d0ac179c2ea1ca014373f94a32e9691e43876a150e41351a80364c8c153b187fc01d90d8156a1ae26c728541a076a550641) (cond (Nat.blt j 8) 0x153e1631a66a93b45683ae3fe6d5f08c81c8bc05a58c8713f00a9537042f02e85b8abcaa42fb6a54c641da9543904194c4201272da93109043f4cbc3fca63d014e04f46810e18e88b01b0ba8eb15f9a8ceb9588ea12a8d995d8a881e85a4cc82844844cc0321d0810a80fec74804363a0ab0ad0ac07e0aa4fcb4c873a0404346362b6413a31dbb56c1008a8fc94b0da19fd4f02c01b01b8217e10dd006e34316334eb14662538fc42bc4c928c95fd5311361793a557767c3a753b3a133f56f22507a0a80fa2fb0a6b4c872a058d0042f00b652405899381b818c13a002dd944100b752405880fb002d94c8100b7536042a11f02d9442015bb6e452912e1715333796bd52333f6766785670b106d0b02f34ef0a00715b5577d95320906550c8241c76d95b041ac19ad31d8a810633f16290e94e5015888c14914b94d14e9690036995c12671bd1a51a31eb57f1283e316b0a100da95505c532a91b047d402a14c814380a700da8550404f832a67052e53463e0e513b6b03fe6204b84b40ba7528046546dddbb69681a7eda5a0402d949812d7c83f9d8a014ab002fc4d4fe17e82e55e18b18a09f12b06a043701ec073ea95219043fa1ce012ac019f84ac2f04c8dc55d58949cd3fcd958ad09c2dd8c2010b5009765304fcd7d49dd29ea5bb56c157c2f647a0ff4ec2fe664132a76ed5b0403fa9d01 (cond (Nat.blt j 9) 0x16f64210683fb46b6e55bb6e14bb0feb63805e957a1b892f82d0c42010ac269137b6ea95a044b42f52b803faa5410680065430058dbfa50c641b3c852a043c3217a52c14af738542a05ac0794062119ac4c9454a16a35355a16ec3f76b5333337b3c762a040321cc8106d0fec73804009ad55f4ead6ecaa569c6e9da17e45d47f51ec9cc1ed9f46845dc5e05ec05766e53ae28ea15f0ea96996e81e501b97675f86f44b81a01740b97548047ec5d85dd1e49c4867b1751d9fc02d0c9013242fcb4c652a054ed4b725fb56c12c91652e017917a436c65ed3b057c6e3fb1a810091b24b15753a3072179170432761b05cfc5b09a90b12f04f55f97c07d1bb15b9af4e983fb262015b127f5a3427651a045952f92f3699442411620ef1e11722b913ea97321904c9d44281b4c973a04388006a5ed5315673a36ba56d57757d1724bf46d42d3e93bd1b5708b500f50b11b95332420a85f92b90af17e0b00b56610e33370e4015f08b06895995b03ac3a4cb85f4ff8ff0af9bdc5e43b42943c43d425ba2a4444c04c80d954319046b40195080132d0b85428044b05ccff10d18f1ca14c6810fada5310904056f206c54fcdedac849d5d542255656b03bb0fec87805191998f804e16883f59c19a03f8be0bb8acbf654864152507ecafd98a043f439f217b4ec1da8521906d3214a81015b8d1fe43e660 0x15333e3735da932190579120ec74280419b1d364ec174ca93a04afd10700eca8680407aa7a807266f7e406606723e2f37b063943776e2f563526d7b51662315e92325a10097657040365d5411e10632a962d2674bf42b7716abecfd97a04b73f6a48641fda931905b80a19ca8ea9990af0ce02d94c6011790b6310806614c4241f953219044d1a01df9995ee9c748d0bacba58ac98de998bd0b5d93e55086419854219057580408988d4ec1483f64c8641721a74d93b056c02e9d0a0101ddc185ed4026191c112e9843219048cbe50c86410b75438042ea10e01a75d94b071d7652c1da8f94b043b1d4a0114076d5d8d1ea4b3088cae8ae17e88c9cd5dd57f8ff1ccc4a8fc9ce16b1bf9bf13e0898f66e24384a9a9db656c10ec7638059dbb3f69e81985432907e550ca410ba8548076a3e56c101d94f62c7a100a96550499c026195c100a9855047e0ab5da97ccfc5ca0abc3fd685bc53b43add8e0100eb8740402dd8c816606f05e67234344786760760edecfd98a07aff66281459a0d122164b6ec85a05387b2bf66c1dc8521905b843b2a1e010ba8528047d10dd0018c16e96c1bfd56e86e032e506d5d892c07e1ac95aacf1d4a813c38c55fd537119843902ab1fb656810fec76804045b81698f89be505ac1b11f44ac6ae30380a803c0d987890a18b1af0ca8025484c15331b85b51f75f9)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x48f80210c9017b25b0061c5fe9fe09f160eb874805abcde5b9c03ae61017eb3224b427b27c27aff6a681ecfda9a043fadd2010ec984806dfb25a81849652a049f372594e4127c27d009ccadff6994641fda653907f694864126527900a53250498cef807fe0e6005421004010c8441005431405de9df1df8015084814c9d85fd3bd9dd5d4d00b954005af189897bb47e2b84e61a442423200b8742043b21d2014e86b2ecfda8a052f7f6a59641fda951907f6a54e416f4632951b04ed49e807f11764e666e4b06a867684b962a04bc4cccfcd69dd8658a946c1036a550a41954a32b0655368ec10fda98807f68c864101f982c1fb9fb1c9dbf5badab59dc0254844106085e9d1d028c28b725486417aa0a32e727a66b7ef53d4fd4b933132f3277a85f71e51ff67107877148036a54011770fa1bb1ba1b91750a626d00ec87404eb41d46f0032dd5c152a52e21da1d99598fe07d43add920100b7642051dc93219041fddb2a56810a10a30feb64804290286a1724ec10a20a4002901f5df89d83a43ad50a012802e150c1dc854390403ae1501b7ec85a041e43fadda0101ecc1f59e9fbc1c41c89a4c80bf99809e1dedeed9910e1df84c1189de47b86d01c0ad98e89d1ef9f8049cba85c448402dd488123b6ff6e75f342123c37d71bc53ed3fc02dd51810b75428045d890ec7648043b1d8a01 0x418e700ba647059ecebcdedcb5cac288ba9d00db95704d328b54da3b0578c399df5368007036e768060a98982814c9d901c8d84182c2bd009432404182d0a06b93c90cc8e612d4ac161ca006fe0053215041c41ecea0b63a56600fda65054ca986c106efd653190652e94e813e001be5be0ce018257d0d42f26128cac10750e9840804e8612d4828100cba6504036e98c16001666ab0617ad00b752105ce01c1489cd018203315fe5307fe2ad071060d81d4c3ea53a37c6fa06f060f72ff6a6812f324bd61254ca815b05a476a84b952a042d61fb256810e8740804ac9d2d48281e8fda6a07a3f2da813802262ec84b953a04df007ef5eb00ba74004c95fc8a84195fd0a89fd97d018b50e875480421d4820133a33c20374a653a054acaf8db4b98180b940da6532907594c86410628ce983b69520174ba53a04b8401307e55e135fa5facb861294ca8184b532a055dd5acfedd2d94a8184ba52a07699482416aa061edcb9cb03b295201561ecafd6b061298ca81fd632190407bf26e49ccd2fd14e36f584ba73a05ee96d802ea10017e15bf062802e9d52012ef7ba29c9a12994e813e53a75eb53900b984005cca986c1752a61b04fd252dd4a81087320805588dcb594c8241087532804072532900cb76504b953b8a84a88cc212d94a8100b984205580a98aa0a9c00f67b12e25af4e17217af) (cond (Nat.blt j 13) 0x1061e418776e7985a62b0419370e9854805f94fad3e5c9c0062d818ff7ba490819b94a0186e063dd68018ec5a67b800ba84204182d00ba822046a0193b5aa00edb94043b6552015ba5fc6ae73e4aa065850815f838c39d3842a61b04261082010e9842804026109013e23ba06189bf20a99468182a631a0402dd48016b76eb060a51e50cd2ac182d7fb42b530a050edd4a81753a60b042610ca0184b753a0401b87a936c7e347d064d168c18fd76d0e20b984380418af7a600b874004021d0c815765727a80e733c3e40e566243afda65290418630ea361061ec064187a061c19b8192f061a1990186c064ec2c19a9dd002ea1881063995ac2c070bc098410804fa19e98d96982ce10e98ac184a651a0612dd4a810e9843804eb8e99a9908804818650c02ea60013e21d8c007670618dcfdcf540c3c909dbbc032e554101da418ba7b9061a4186f0618418633747eb62f66146b136d50ca41060c1e89bb0277a3b633020cd061ca018b4182f060fe61298ac1984a52b04183f63d7613bd7b506194186b743b52b043a1d0e010f8743804e9040bafda621904fa4eac1d1e96a5948641005f98941827461569061d82b8dece9cc9f725886410b183b962a055cc07280648c1838636076410804182f62b060cc18350b60b72e20b82e30a60b53665656330a553776907576d18032e9541774069 (cond (Nat.blt j 14) 0x10e84328058ed1f5fed884193e062ede8402dd8801062b8a3f9065b18c0fe0d061c0f0087436051cc1d419ff698c64100763200421cc42010843108045c02e5cca01dc9731906a5d0c64106a001810a18ec196e00cb8640402e191814311b22af521008e58b91c1fb97d0193106480fb419606746243ec0619109d8c68108743280403a1d1014653d0974a53b04f94f985b45950f9316a58183a66e01906723462946b7e95ef064b0193084ba83a0402a10c4184ba63a05a91a89fc9fb819634ee630460464066b4ff418a212c13800da65304ee0ee4036595c1264064d97eaa610c6413bd3e100765220421d0c6010f1008742604ef018b03ab16313b199c0eb41d4c42010e87428042e5d0a012d0c7725d0e4113c14182c2198006797e7064e018fe0eb7528041b44e3725d4e411390ec9728050060a2a5d0864163b087420805ca58c681425310a07698c424100216e00f1fc0668818ad062ac18a90629c197c065e9aac01d50841008542105ad4f981974060f41d94420106481a81791ac92f01d5a996b9bd9be018a200a621304dfc3841d90c2010874308050ad0b56ccfe59b5e9deadefc19645b17f122b4fddc9752905ca8fe81884943b25d2013fda974329065d298ec1076062e616e58a81da63219058a5d658ca8100192477b009864505ef81963674061d964240a66721401948401 0x1063804f48065d84a5091dd25d28cac11ae00db953054a0d00a32170419e14bb3418b71a142a4696ff7253818bf0af17be8fdc6a07f68c4241c65da3b0400b84a0066ec192566f382cc308193906d467193d400b706492a550864147e066e59b4c0b14bd062dc19be341979972a31b065ca946c1213c61ee5528100b9542041e029818a974b953a052caa54c86417b343d575a96531905cad4c681010f1dd82852b800ad0bb2a8474673066bc18f967d4bf060f598c7061ec02e5d081063b802e5c881065f819a2065b4036a598107642d0774380f306fa9842190428dd2e98e8106f0790a307b433064a10d108c6ec2946cc2992b02906e1af018a80029c18f7065a41bc310c1548419b24b142b081d802a1063d8196806e00854330402e151012402e1d581066b92b50993f51a99a419a500b875104021d51810661a8064d59c52cc1831637065d02e5d4a0187b752a0418ff502a41ccae0ae46c42dd442011a9dc97519042940277064f819068c193066c4ae065cc0210c8810ba832804210c82015e93c182962f063a5da52e4b7af39000a6537042e98ca0100a86310418ba00643220402190d415002e19101422065d58e508419a061947d6819cab1dacab4029944c11a44742aefeca519045f0e07997ca53a04000742130418ee063b0021d09014223fb6674340099c192e505cc19205bc))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x13334ff0b05744e6129066e01976da54329041823062b402e60c816fc068e12e92f82e5d0e0112f30197700b74200402d0c9411802dd0d8183b742a0419ed190a725f552c136a262488ed0883b25ce0136a004b8196c4f5b7ca54a056ec186fd5432190660e94ac10679c0138504a8d40c94e4f14b84ae4b21a4a98432904385eac19ad6ef068ac1967060fc1fc19370751dbec025940c10096513050c9942c1129225fda510905cee58a8122f1a35280048c6341839064c402e5cc810784a6739652a05ca5946811ff33a432510b04011ad000c19f0004062a800c18ab002067c40094ac009ba000f6125068a802a594415b43ae4bd001a286e5527067b018a50628daac1bc19370638c1a944a43ad73f6e74c4062b54a55b467217e16e35b73f4256da9643904b342e439d190f52e06082a5b54ec1003c41a304a106589d81ba1390280d8802190cc15b34800688cea1b891fc18a273a065814915a1598036a59416fb77300eba5305ee1c983b6a62015af62900eda5704d065c1d9259294ec123057387b964a0402e590010b96428061ee58a810ac062e50dc196774b963a05fca58e946c15af72b631a0400e3065dc4b1dd46061ed4ec00e20e16b24f4061c99e1c064e802e5c081068fc18af581923061bc19b80668d2a01a36068d019e80678da8d99c1d90ca014b073406e513a13981878 0x1222fd541090400a817e0a417d43c1819ac067802a9cd98a802e1c88100b873205bc1bd9af01868061a81a3ab8ca94a041c060b954380419f44b1001f85e45e0280dd060b752877306a98193513b069b95acbb1de50dd0898edad44aff6a552414af00a95450419f1da9410905bc12a03b21ca017792b3005d01ec1dc1f01e01e81f8dbc2814ec19b2065e81a7673a3019f2066d95f96885813dd3e0585489e4fc1bd4fb06016e72c06681f0670eb74380402dd0d01062068b819fd50c86410620dd8c23ab2a307327c4630633ac001e4dac1c51a05a4327b14007807336a065bc54675c2e990e01c96d54b0769bd52c127a277001d41bcd989f772594641275278001b05a41c01abe379530069aea5d486417ea3e708187e5b05a80fa1b1005985d41a81c41b459c19a507352e7c38c390a069a41a6e064d42f05c055a55a34ea065cc18ff0b456d1e10659d5947916ae0ed94a8143b652a041a21065f6950c86415f6001981a85c458c1b54a81a6506f064c42e05b019710b96dca419a100da956053c06ad3a43e86f02e84f002e1cdc153f132067842b42d13943164063060dc981ced94a81004f81885b4194ce818c197d5265d3b43dc2dc4c019bf75cc41a610b50ab26a550ca417246818be2690ec9548055877254424196ca54a05cae546810b9643804200181e1661386dc062) (cond (Nat.blt j 18) 0x14ae7e80be06cd1fb064b477a73852d5b06b84ec076420805fbc1a3707973ffd5420906a1b552c10743310689cccccd401f21f1582e190e014af064b4d843b21ce0137411dd1cc949c3b218e016edc86d54b0438c01fb0f41ec7b73aa3ad6c768036a114100da94506a57692c14fb06891a91ba10ca546c10076434053a480ea00f88798036a54c11dcf139c02a5454100a941107fb29064176ca43a041d8c82010e34ec6bf067ed3e01b01a3b007b8437d0ec84380544503800ddd80081ab20020669800e506bb82f838439c1a15a91cc18b77ad063067f44c460ef5ad0679c19735ef6336317e7060fd7dc18a56f700eda55041a3e2ff00b9622043cc8e419fd068e41a755d2c418b90a1669964a51b05cad90681003801ae90bc1b60bd1b53b17819e406346e7a806bd15943891d1bc81a3a381a3634196e6c1aab00cb84305ead9858ed8e5bd41a735a30aada432190419ee6b27e24eb441a2e7387c2e18ca0172f56c17f50c8641a86d43b0721b50ec11592ee00eabb23f52c1ecafd4b043b218a0186ca43a0401aa1a94686e6068b96f83905002cc1abc0ac1a91a80af3a44676e5068b51067ac3fd646177b062954e02d4025c84c1062f002e54801067b4a066cc193f5bb5ff5fd77bda9621905ec8032e94410eca98804891999ca550681ecafd5b041a3e47a06ada9641906a5b552c1 (cond (Nat.blt j 19) 0x17367aa526074320804b53da86d53b042a8023a00a9535052a52ad6a92b0d7b8008e41b6c07e43426707f16023862062b4f106ddc182f381afb0742ba06aa52a5bec5e8a377060f55ac183f42d0640628d78a10a546c17ae0ba8428042e1082015efa84d53b076a190e41fd5321904677f426530a076a54c241008bcdbcdc0dc41a2472a642951b042e190a01001c44d01c10a08b0182b067f4182d5795a036a060c54b0dacdb40141aea08006e13522b096e818e3068c42c01a396355ae5af5b95b35b0001bc1b3d06e22a13106d4252295f15fc4e2060a93a1da93e02bdb060b81a3836806090da42cc19fe6ec643952b053fc006d22706b0d7bd7e840609818f6060d81a38060732951b041a6157e6b17250fc001a56d418ec069910f438d6adb88006a12c0680692245ec5f70a206d8c19210608dfed3f41a3554b069e5e85cca506c1696f55ec1c420790655c1c83e5ea1c894ec00683fe222069dc036a50c10043215040250c5416fc56306cf9fd818fc4f840196a06098fd0a00fd945041b41b9ddc1bc1d8c420133c0a7da9f54b05bf7d50c424101f0603f61fa53e5e206ce5fc418f74f32c19657fb060857b4a3ef144a95d94b054c7f6504241069cc0747dd6fc1b367ee066063d13c085ea6ba6f84580fa4f941da81a3227a0a3007ddc06ca83f43f9a3f21f649ff4fac03f65541 0x4008327e27d53c0030e266f0037b8002063f40081afe009e42f09e02fca9c68c2f91d01b81b3b6223d8a01ba00628d88c1bee06b94dfc6e97ec7c478c18ed00b8422041ae272c3612594e81623622fa53219057e5ae056ae67e46a069d96fa5b06a59086410ed96480400b52722a00b817c0b60675fb217f01b346211d7f97f57d40294c8c13771e90fb84280419aa0e53321368ec1c86da5b04ee6e3f69a81069c4026c0b11760af097ec1be15ee062b81841b2e372062d01a706745ef5e75fa5e95bf002c09ac5c89a82bc1801abb06cb58c98f41ba9062d42992ec18612ec72d1ac344492e914bc0b86418052f372190e417eb0be005bc9a02b42b099d8bc18680f463a06ca828cba5c06ae12e1ca86a53c5d89d81ed03b2192012d7c82064d460e4002b01b7916d2660ab2652740aa4616384ef06ca18b418660f27b25f106e90183c06ad92d9ca069dd8190a12e74fe5ef3d80ec8428041a3984ca53a0721354ec1060dd10e00e20029c9850f58a41ba0060e0193e63456300a9513055847c42be1b294e81008fc1b720a443a23e1666316264f706df41835501b2107a2e006abd2bdc8468104c1865062a4193b43306a37d0618d7dd5c5fa47560005410104b804738)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 11 12 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3022]
      cases h 0 1 2 <;> cases h 11 12 14 <;> decide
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
