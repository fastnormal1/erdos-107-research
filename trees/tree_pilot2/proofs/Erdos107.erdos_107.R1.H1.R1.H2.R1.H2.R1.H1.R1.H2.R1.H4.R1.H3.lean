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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,false)],[(18,false),(3022,false)],[(18,false)],[(2493,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10c6541804012f0a6541804012d076541804012b065431804012906542180401270a6540804012507654080401230654208040121065410804006f00fedc504006d00fedb50400f800dcba30400a900edb940400a700edb92040088002903c40372e4c100300eda940400ab0a000dba900400a900cba9004007c00db98404007a00db9820400a300ba9860400a100ba9820400e100dcb7304007200db97404007000db97204007900ba97204006700b987104006500a987504006300a987304006100a98710401003fb59410000001fc100fed630400ac00dcb6304006800ba96604006600ba96404006400ba9620403c02e6184100d00a98650402c02a6184100b00d97650402402e5d84100700a97650401402a5d841001cc40098765040071000001f040261d8c1001c40372d4c10000002fc100db9540402802ea54810019c021d95c100194021d95410018c021d94c100000017c100ba94204078021d91c101c008764304006000d6542040780319508101c00b6542040680299508101800a654004058025950810140086544040480219508101000865400403801d9510100c00765420402801d9500100000003c10087637040000008f040372c8c100000013c1006541604038028840c100c006210504028014840c1008005210104018010840c1004003210504000000af0400c840c1 0x40278d542109040276b542109040274a5421090402729542109040270fe3210904026efb3210904026cfa3210904026aba32109040268a932109040266f632109040264a6321090402629632109040260f53210904023ed53210904023cb53210904023aa53210904023895321090402366532109040234a4321090402329432109040230543210904012c0fecb980401290feca980401270edca980401b40feba980401b20edba980401b00ecba980401a30edb9880401220eda9880401aa0dba9880401a80cba98804017b0edb9780401a40cba9780401770edb9680401a00cba96804017e0dba95804017c0cba9580400ec0cb985804016d0edb9480401760dba9480401740cba9480400e40cb98480401650db97480400e00cb97480400be0cb96480400bc0cb95480401680ba95480401ab0ed65480401a90dc65480401a70db65480401a50cb65480401a30ca65480401a10ba654804017f0d9654804017d0c9654804017b0e865480401790d865480401770c865480401750d765480401730c765480401710a7654804012a0cba93804007a0cb98380400780cb97380400760cb95380401670a6543804016507654380400700cb982804006e0cb952804013f0d6542804013d0c6542804013b0a65428040139076542804013706543280400620cb95180401330d65418040131) (cond (Nat.blt j 3) 0x661d50a4100bb7fb6cca4100baffb68ca4100ba7fb58ca4100dc4c8a61d8ca4100c8261d4ca4100bfa61d0ca4100b87fb6e864100afffb6d864100dab72e9864100d94bdaa61d864100ae7fb59464100bbea619064100cfcbc261d9064100acffb55064100ac7fb54c64100cf0abffb72c24100ab7fb6e824100aaffb6d824100cdb72e9824100cc4b8ae61d824100cbcb82a61d824100a8ffb6d424100a87fb59424100cb372d9424100ad6a619424100c94ada61d94241009e7fb6cc241009dffb58c241009d7fb54c241009cffb6c8241009c7fb58824100bf372d88241009b7fb548241009affb4c8241009a7fb6c42410099ffb68424100997fb5842410098ffb544241009e66190424100bf88fffb48424100bf3b6c8424100bebf688424100be3b688424100bdbee88424100bd3ea48424100bcaa608424100bc2a5c8424100bbbf588424100bb3b588424100bab6d88424100ba32d88424100b9be988424100b92e988424100b888ee6188424100b83f548424100afbed48424100af36d48424100aebe948424100ae2e948424100adbe548424100ad2e548424100acaa548424100ac26148424100abbdd48424100ab29d48424100aaa5d48424100aa3d948424100a9b5948424100a92d948424100a8a9948424100a83e9084241009faa5084241009f261084241009ebd5084241 0x14be421650b0404bc321650b0404ba521630b0404b8521610b0404a74b6216540a0404b4216530a0404b2321540b0404b0421530b04047c3effedcba904047a3edfedcb690403ebfedba69040476dcba8690403e7fedc7690403e5fedb7690403e3feda76904046edcba7690403f9fec97690404673bdfed8769040465fec8769040463466dcb8769040461eca876904043fdca876904043dfba876904043beba8769040439dba87690404373e8dc987690404353e6fa987690404363a9fedcb590403a7fedba590403a5fedb7590403a3fedb65904042eedcb65904037ffeda65904042adcba65904037bfed86590404233b4b987659040377fedba490403ff3b0b9876490403fd3aea987649040371fedb5490403fc36ffedcb3904036dfedba3904036bfedb6390403f6dcba6390403f13a2b9876390403ef3a0a987639040363fedb539040361feda53904037aa98753904033dfed65390403e8dcb6539040371a9865390403e13729876539040370a9874390403bd36e987643904036c98754390403bc32ffedcb2904032dfedba2904032bfedb6290403b6dcba6290403b1362b9876290403af360a987629040323fedb529040321feda5290403acdcba529040338a9875290402fbfed65290403a6dcb652904032fa98652904037f33098765290402f3fed8429040329a98642904032a)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1cbad63b0405e2cbad53b04056e987b53b04057c75ba93a04056a987a63b040568987a53b0405b5566876953b040564874953b04053f864953b0405af560876943b04053e879653a04053c879643a04053a879543a0405aacb7d62b0405a8cb5d62b04053975db92a04053784db92a04053564db92a04053e75ba92a04053c84ba92a04053a74ba92a040528987a62b040526987a52b040524987a42b040522987a32b040520874952b0404fb864952b0404f9863952b0405694fa876942b0404f5863942b0405654f6876932b0404f4875932b0404ef864932b0404f0879642a0404ee879542a0404ec879632a0404ea879532a0404e8987a51b0404e6987a21b0404e1863951b0405314e2876921b0404bd864921b0404bb863921b0404bc879541a0404ba879521a040527768421a04053aa21cb0b040538521cb0b040536921ba0b040534621ba0b040532521ba0b040530421ba0b04052e321ba0b04052c721b60b04052a521b60b040528321b60b040526421b50b040524321b50b040522521b30b040520521b10b0404fe821a60b0404fc721a60b0404fa521a60b0404f8421a60b0404f6321a60b0404f4321860b0404f2218750a0404f0218650a0404ee218630a0404ec218530a0404ea521760b0404e8421760b0404e6321760b0404e4217650a0404e2217630a0404e0217530a040 0x4066bed8fa6b040669ed7fa6b040667edfba6a04067fc97ed6b0406ed67e987ed6b04067bc97eb6b0406e9c87eb6b0406e787eda6a0406e587ed96a040673c97db6b0406e1c87db6b0406bf670987db6b04066dc97da6b0406bbc87da6b0406b987dca6a0406b787dba6a04066bc8db96a040669c7db96a0406b1662987cb6b0406af660987ca6b0406ad87cba6a0405be6ab87cb96a0406a963a987ba6b0406686a787ba96a0405fbedcfb5b0405f9edafb5b0405f7edcfa5b0405f5edbfa5b0405f3ed6fa5b0405f1ed6f95b0405efed6f75b0405ededbf65b0405ebedaf65b040676cbad65b040674cb7d65b040625c8db95a040623c7db95a040621c6db95a0405ff96db95a0405fd86db95a0405fb76db95a04057676cb95a0405f1976ba5b04063f876ba5b0405fe96ba95a0405fc86ba95a0405fa76ba95a0405e8987a65b0405abedbfa4b0405a9ed8fa4b0405a7edbf54b0405a5ed6f54b040630cbad54b0405e1c7db94a04062f62ccbd654a04062dbad654a04062bb8d654a040629b7d654a040627a7d654a0405e095ba94a0405be75ba94a040621a8b654a0405ffa7b654a0405a8987a54b0405fb98a654a0405f35a4876954b0405f75a2879654a040565ed6fe3b040563edafb3b040561edbfa3b04053fedbf63b04053dedaf63b04053bedbf53b040539ed6f53b0405e4) (cond (Nat.blt j 7) 0x4033a326b8d652a0432e08601005a5b95bac03fae5015ee6fb1323b41e60fe9848042c468ceeded97e5cddd94dbc2e9d52014264a65e65f472172937e3b66a600ba842046cc3b6e0e0100ba83205a84ba73a0612e94e8114180bbc0294c94184ba52a0421d4ca0119a33601bc049cef47dcea45e46ecff51f4eb5aa4ec5eb11fc01d5098100a752505d698ca812fa2e643a0984218047ae12e8ca812ea087321805cca982c12432dd520184b753a05d4e98ac1415320a042610420184a621a0612dc86814eb1fb013b75d63b053a421d4c60153a621a04063e67e0098434042610c20109843180520054301055f9d4e982c1460ee9ca8183ba52a04abcac421d48601752a60b050c5482c10983108060e98868183b721a052e6dd758ac11e80cb75380406ad17836a62e3e83a683a652a0612994e8198a653a042610ca010983218055b4066e572570dca75290729fb56c1ca7d65b0421d4820146c438ca7d52b04acc2e9c860101ad7b6ff6ac101acfb73eeac101ac7b73ea6c101bbfb3f6e68101be1ab7b7eea68101bdbb3eea68101bd373eea68101a9fb7eea28101a97b7ee628101a8fb7ea628101a87b7ea5e8101aea63b6de8101ae263b2de8101ada63b69e81018e9c9b2f6a5e8101aca632e9e8101abfa5ff5ac1019cfb5fedac1019c7b73e9ac1019bfb6fe9ac1019b7b67e9ac1 0x4ef8ef16c0210c86012a5d2d8ac12ce00e76b6757a20cba7380432e9d20113f0fec988043260860198a632a0662990a813b53b30b307b0874218069cf54ac1743a52b065d354ac1c9eda7a04325d0e0101989cf99c1df5e94fe99a10c9c890d8183177f3f26747b27b87e01ac77567e7f463c3ea42ecbaed6b041f002a194c123e1fc0ed314a12b91b003b595413770765318041d94ca0194a653a053d01cc9c050780e384a652a0402ea0c010a20775e83a41feb8d642a0406667753e837006f24a438652a041a57fce8c99ee358ca8101cc5cdc1b98edda05fd0848cc1bc3fd98ddc8f947c50a418246677a57b33bd07000a875005fcc02a150c10cb854805ea10c802a18cc14712ad4f11b10690cb8438043b6e120158029d48c10745aa0ae07500a852704ce52b4cdd0e1c86815818c407a6c214c86010f933d5edb8da32a048d8063b77977f00a8623059901f4014c8441114c6982c10791652dd4e81018c9d84ed18a9981598ba53a04250c42010ae1432e0c60136e0f58ac1531620b053dc0318620a04c61482814f4b85d62b04062c76a77000a86030589dcd8ea58d41e10e1d4a81326353aae1758ec110e33307369820932b5e90cb832806e3594e81017e92d98c0ab8da52a04d8d5cc5c53dc3869d758ec10675694f586c194ba53a04250c86013315e10ca7328069f594e81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4b317d8d00ba432e90e01062ec32e95201061803806904b45d05d432610e01fe64329047aee9f992c1ba7d65b04029d0c8143a752a050dd882814325ec43a521a06e9758ac101fb5bdd3cd16f16ff060b018344a90b0788ec18244ce081bc07ec6f64e00736f023a0608dbf8182b060cd2a02bdd4f2412341c97b1bc9f4ba06a5706914cca84e832ea12017f1128433327650a04c007432204210c82010a43218041d2e9354ec11240cba418046de9d358ec107c00a7412058417650a06129c8681135005b85b05c007bf6e94b3437652a05bf818746e40650a122c4e40763218076e98ca4100653270402994c010cba5380418e50e94ac17ef062f36e9442413773ff008721005ee9ba1fd4bd04925ce94ac10ed973805db1253800d65300403550d4106000a543504ac5ad5fe11b432ea0e010cba82804036e98c1511f16e0192e9f552c1ba7d52b06e9f546c198a743a060e9c868113912f00a832104c5d94281ba3d52b04029cc4010cba3180400667a36a96ad1f100dba65051d9dc9ae1fd818247b96b47e17a80bf6a61acba7ed6b043fa606010be605d8a899eba650907ae994a41eba65390402e99541ba6ed5b0468cf8c1d9482010765308041836e950641dba5209076e94c2415305325760c97218049d661294ec1ba6d54b06e9b54ec1ba6d52b065e98ca8197a642a0662988681 0x10a977d2e15677790f50f60f70f90a713a62f4e312284a632a040061c5ddddecafc3903bc18bc00fda6105dd1e8818af062dd4b04cc29838559018a7061d86b57283c83cc3d03d94f803e995414b74bf0765218044d44d98a9b81ce83f4fc0e884a4021c8481bad632a043a6086010cba218048f0029c8481a7d632a0402b553f53b7ff7630764328076e990e41064a81bc18c196d0e4064e15ad8ac187c3673251f01a31f43a12d94e8173a1ab10029d510133900a7533048d15b803310cba428041f03e01f8029d088106d4a31ab84a532a04d22e97b4ec147f63363f417630a06e974cac11af5c00b80628dcf8183a76c061e418a14f60fd0707607642a80b95605a0620061c5de818f0061805dc1f81fd6f81bb6e994a415ab063f0cec036d94c13280621767b00740615ae9758ec122500a643004294c860132977f994ca41443a05a8010c848117f303ac1c4186129d4a81551d14c9d82c1081919c58b555971a5002b9cd01830762061bc18774ec0f30660a273a57673600a852104b0985218046889c98e65b05241a320a043fb2520162794cba3a06e8f58ac10002e9d0c12fd1fd1f90c98418055c8aa2129486816a900036e94c12f331f10032e9d010ba0cb743804bdc3807cd5b40062f41d0e3de411887843b62b06129d4e816625fc537621a0505d8828184a531a045bc0177178) (cond (Nat.blt j 11) 0x17e30601a9637369181cc3a610a012303b62b20054211054fd49c890eddd9c98c3add0a0122423d233eb7f65b0400616def8183c1a4632364064c8196275e3a07019b11ff271064ebfae98e411b3feba62907fae98641feba609054f9ff155703be0608818ff1a10669c02a1094106a4e91f663f3f14d3b48fa5d698ac10c9754804c1f706f0e98548043a6106010e984380403fb250100984260662e8ca81985a63b0489e10e98ac1c9edb7a040250c9014e51a96ef2212381af00182a0648019302cc36e231332065fc7b418f356c5303b07f427c08e807bc7c08a47c87c47d8027b060a418ff064bca2cdb48c08c58c41927172065e0197e1958468121a21a384a620a0610e986c11b96a71a7a75d62b047f09f0691381dc0694ee800609418fb0648c5b81974064ac6065e873690b87548054f05ecea9fb85fe62e94a811ed745f05f46c800608818f8064a3fae9da4100a76530400000fc13a5065982b49e7fae94a41ebaf65b041f01f5c94006281e9018a67e07b67b27aa7a61bd063d818e1062fd999798bb94d018e753c1630f10b60fe4002e191c100b87470402e610410cb84080432e106012402e990c11b8064fc2901e072251640731320a884a751a041a12ec1d42b2e97b4ac16746a6517620a06e97486c184a510a040061d1e9818b55281032e10a01777062c818ba52f136 0x50fc28c1dd4ed4fcab088cab49ec894006290197a066a829419f90a63e80c87548050a418277c91723ae9e812fc0fec84804032610810018236c5061fc19750669428028419685e119a1ed3e3067d04061d729fb5ac17a82ca976e9d4a4100187c065c9242606081800ecba10419a107c07d065916f43aea0e01551487a019e10eba548055fc183d066cc1921067b8ef41d96c4ffd995b941f803b6d98166efeb652904fac4a418730eba418043ae90e010ca75480439c4d849d4e83fc3ec50e21cd6f412b0f494a521a041f43c83b6506011d6d8037250810018700659819760710723f65fc6ea6783fc53e0b91387b0268ca7e32b044cc0061b81964065d01bc1c0fd18e90694c2812650f70ed0f5124731006e99883f8186c06588197206d06e6383f26b80bf53200a965304fd4021d0881dba7429043f03d03c19fc5e14dd882810af0ed6e8532761b042ec3f888439c3888fc38c380006198193c065b019c1a0fb018306b2062b031c8d8b80bd1df94b84f89d42b0ee82ac0061955ac193b065ac19819ba0673a906257d3eb0658c6b8187f062ac1a8e065228146cc1dc32610a01148d0af8bc9df1de95913f0ec8ec09a08bc0194c9412752742767e327783ba42a0489cee1ac94894d08846c800618419370659c18819b606606122420a063064a968d59ce95e5793e76ad0629c18b3)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1a85b62b06a16d8ec111e060756f0c943b7252010755a366107823b06096636d4a814200032a10e010ca842804369d52016260eda84804e2fe0085210050e148681752b60b05d6d8ca815c5271247400210c841279a83b62b049f832a0c6010018395774a1a8db32a040005321305d4ed8ac12a5200069c16c15c1d46d82c127a0dcdcfb402dd40c17f05a638c02a36d4a81296a9d4ed82c12b094a753a04927ea8db53a04c340a75b60b069d6d86c1a75b62b069d6d8ec157c2e526f2a90ca82180558c02d4c941a8b652a05f8cefc0372d44194cb53a049ccca1d4681060c832a0ca01a8b653a040062d419ab066cc7f81a24066ec2d81a2a0b73f90b25ed22c060e4197e5ef0ca854805c801a90f818365ba5f6061e019ee449e0032a10810ba8428042ea10e0116b0b822b441a1785be59e58e47e43b6dd2015782732e51403b260410d5d426ff6a56631fb1fc2200018ae0669019ac636226066d02bc1a235be2716f61f7067f42c0fc82ad798894ed88f400af4b1068882a9794390ad1a8c8a09ecad49f0ed48a5585ad54fc8a88fc9b08b4990a8cc8c8ad59dfdc8b11840062b019a2066c82b42b99d12c01a215bc26f6346f4061c019e6066a87d419fb3f00a95e4223432061d83261520100c9844041f43250860194ba72a0652ea0a8194a652a065298ca8153953767b6ad2221e33ad 0x1a54ba3b04186b0743218046a418b8965a32b040000002f047067c4193946100ba65305af01a6042a43806e0ef3b206cfba650907ee994a41ba6fa5b050958dc68818610c87218055c00067ac18ef063b41969068fc1a6f16a16b06af81a324ef4ad6a30e70b550192f063cc1882068ed08d0cc19c3a80065a01a3e069b85a45a93b81abd4ac0e6481a3c069a818f2674062064c9ed019a2066b819ba0678818ee7ae72e6ee6b600edb650402e980c13d39836ea0a010dba838057d8dccc0f148cc402dd494107007162b5e776b333ca7d63b06129cca811cce40150404107883a751a04407500b753504cd5ccad82c10078cc33e36636500cd07fdfff29f58ac100193900ba623041a2e068f84e44e91f01e8cfd6f850018bd00dcba107236e9e813af4c2d804b61401a683a752a04c898c81b86e6629d4e81364365062c40062d8192e00dca6504037194c1069c43b715201064b41a23068cc4b81aa212f471219852cdde41c0d94be0329d0a010715f42fc27a060d2e9fd96c142f36f07284db52a04a0ed843804e33a0fd2670628cb8d9b41c4d001928067f81a2e129069f419fc068a98d036dd5201068949c01a7612946b0d87548058e83b6152010720a34ab771067b82ed2bc02a1d1c107230b1be2600edc848042e9984ef4037215c15ea3667687346e86a86700ed984806a16d86c1) (cond (Nat.blt j 15) 0x65d28cac1501b77a65db2b069972cac1974cb2b052e90d83b72620112996e8ec107d064f01f1ea03a1d52014ab06e4a944043c438151076067e01d52a861c03fb2101250e4b00ec964043b194e010100714a6c8ed96a043fa1d2010e87318043b21d201e8fdc6a061f194e81c65db2b04007d42c06c2b9234065c95062a65ba2b05cec197b0790688c1a3b2f0072065fc187b0619402e884c12cd30194ef41b4bc8e5aa3d044fbc0065e5dc4ab41e90a418018b148bb81c01dc1a21068e5ed512b60691c19819e9067068739621a0418c400a6535041aae98c82413b9016bdd2594e8128b3e900c64ba01abb6e99641065c81c019fa068c8197600dba2604183b061d402cc80c1974a21b065ce886c164ec4184b9a94ec82c157d974a53b0421cc4201087431804efc03dee5006286e99482412bd06606ca4681e81997da54a0592f9690dd886812fd10210c42012e26694ec86c144186400ae01b2417bba53109065f694e810c9731804aa8c5d48281a65b20b065d76cac10609c074fb10fa996ccac17ab00a65250418722afa54b21b0524ee9504241a54db3b04183708741080403699541965db2b050d019a4c96db2b05d25886810ed9748065d76cec1141d4c86012b3ba653290612594e810018be062ea5f68ca8152500192a2019b2066f819327325204fa00a542506e950ca41 0x11232a437b3aa0c7b00326100137c3a3066f5cfcdf8ea804fc1e9eb6fd5b04d88193900dc5ef019fc0fa389fc196006a901ab00f3068801a7a0fb974a52b04ea019a1065fdd9cfc97d54b06e994c241064e4ec694ed4ac16280ad08743280419e343533300c973404324c86011019ebdba650904dc9cca4e990a81001aa6065d16a018ac00b650305b9dca65f6d0a8136c01ebc19ef0ed069dcd903983b8a9c183325b0f00b5067954941829060851fc183f4f771d68d063bc50654f31a5d36cec197db54a0429150ec86c101fe51d5f4f9003a562a2067808062d002d880c10af063a402cc84c14c3a51e1fe93c04d0183800b65230418210ae063fde9c19e70e506ea1ffccf07fcde42e02882e42e8cfcdf81ecd9028d4c6c82c1317620a065f6d4e810a500e06cbde8cce02e89ec19b90e23dfd53ac3911cd0444bc3b660601067883801aa2064e87c0dbc18640a9063e801d88401060953dc1e829d0069a41ba206ea54974db2b042b54068c13b91a964e40ae0ec9748047dccec325d0601849621a0727b69a810a0417520a043a10420100e8744041f8184e9c2ba6294c68100ba53504077632b0ad26e066b02d402d949417e74bd0b646500ed984043b61d2010ff066cc2c41a73064ac784d81fdd3a41e818eb7f9068941a2906c00a6523041a3a06dcc19b60ed972804bb82843b65d601)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x116b069e149023b11643b007a4217e007c42c4a96a41294b207e0698000608c1833069ccfa05c4294bd819b76e53ea0719c1b2716a069ac5c803725dc1077795d8182c32b00db655041a67066c41f81c4eadea50a10a40294c5412f43fa3dfb83b2606010ec9838043b2612013cfa873f13a008fe819f17ab3eb3f9005a8bbc7ecfba7a043b1d0e01c74d52b05d32d4a81066904001a257a73e63f200590ba418fe3ab26a06688eb7b2ff56c1378a7cb52a04fa1de81a2246bba7d53b040060881a623b71600742e506699ad01bdde8b98fb01a6606de5fc0da032ea060106c84580ac8fa81814f54e727ae9e810643f6065f018ea3a53a437098a721a06629d0a813290c981080403260481427650a04b81a420a043fb206010c8420806e9354ac1c8eba4a0403aa7f5068d44cc19cae0197906fd818ed12c068e44d0032a5c4126c0c97428041d4f940325d1017664e4365401a2812f984a52b043a108601281e043ac768a65b30b0418f312076b5cf9d190eb0ecdd9419ef0c97328041ac0063944ae5f694a8197db52a04196972772556f063fc18ef52ba65db3b04f84f8a94f6c6c13a63ad73f067a4025cc9010650049418e106085700b65330402e94cc13a273d3bd3a93a106785bf589e5f6cca81009d3fae996417e206888ddc48142a5065999d0484fdba653905ce4de4ee4329c8601 0x15d6135065b418ad061cc60d0d06f43c4d881a237317f70d87218057b15a1e5d1d801bb329972cec17fc474467069f29b2d4e8100187a06ae86e03b0cf52130065a1df90bc19fe0dc98380660e94ac106cc8182e061b037261201381b2f06dac6b86d8014c84810d83218053a9b950c80361cd014383e70dc743804953d5e1a65cb0b04500fb655057cd5ec3b5d0e0174dc52a050f01a357ed110ec01ac06cd819ecfb543290419a9b2d52814394387ea003121060fc37260a01061a81aaa1a80bc32d3ff1a11aa355067a10dc18c0061a41aa93fe1a70bb32c067b5bed0801c7d060ec1839535586a4929f85181185a1ac32d43320242d110981ba42760619c7cd6d4006991fa2e9bd4ec1432001b7e14186606a986913190f82e0ca48067880354c94143c3fc071e4fe8658695ef41aa906ef0182f3ab060d40372a5011a34284aa421c94d53b05736e1ef3b35ab529060f41a79282854c4006188fdc5e41aa23c68818321a00b432506799bd1ee8c990b0d42ffba6539050e0fe01c75fba51090516b0ba6fd5b0419bbba6fb5b0419bc06c981a7606a881bbe06fb05f402dd95c1069a4ec12ecee41aff974b52b04365d0e0142d295fd3060d4cd12069c7f6e9964167fb2dd641ecfdb7a04da2dd354ac1005d01b2a067e1ed2e9bd52c142100fa41834069d05c8298bdc19b806bf01b28) (cond (Nat.blt j 19) 0x1071cd336e36f063e4643507389ac4da818a5071ad2d8182d52c00a650405bc81b36066e08901bf2061f018741819a0064d0187252f0ecb83804653152f343a6102015f85bc5be57967267436156953f060c01a401d4c941001c3e071b8e369072f4da9ab0d9418a06ee22006e881bae071981ae8060f15ec5061c3fb2e9a41063bc3b2e120152a5773790065305054d41865001c3a071a8a36536698a650a041cb86a72e16e9062a4406bb4306cfd8b418b10dc980804b8d7f1688980006bac1b29070dc1c671cd88d8c1c2a070cc186506b9c7e8187d23a001aec070d81c6618d841cb53626a433d061e1b981c291f8062890d4fea129942812fa3680c984080612d8ca81627fecb63904006fa01c31071847b818af06bbc1ae71ed06ebc4851981ce33c032e60816266245b400ca655041c2b062a7fb2d9641066a818eecb6eb5b072dbb56c1062901abc06ae8cec18224624a2feb5329041973066e419e3066c41abf0e8dca530905bc90b90b50b0029c84010e836e2b608182706a8cdb1bac006ba81bfd061d109c1ae61e47fe5ac42b42e3ec3f60a45243ed0e632e8e8142c4303f83ef4693f04622bc5293aa001ae806fec187242506b907895914e802a0c8c142d42e00a7312050bc06418a14361b806b844dd800dc98204196e062b818741c4087815c15a84b57b84b80061fc1abf 0x126206406556e0ecb8280418b956c064c41971066f419f1070bd572f5b057808ddd8dce8019f9001c7e072b81b8ea41cfd3aa071bc6065c1bb16bcdcc3a5d520123f0614c032e9941067e01ceb0ecb548041ca3062b4e8818bd06056972b57e84b521a041d2877a068901a66632620566001a41c79072a4e90e95b9dca41cf823b06ef41c77072941b2f495dce47843d34cf8becbfd6b07fb2d8a4106626a00ba63304ecc55fa4835a7324db75209056b01a615785aa36d26462d57b0669c00d7e01b2a0642361bfb2d8241210dd1c873384eb071cc1ca337e073c81c71071fcc57137f723067a41bb706f8c186306a9c9ad0bc01d0d81891c463374ea0738d0a81c7207288df4df9c888d0390fed6fbf6e94a41dbaf65b04fe81aa20044337d1b833344e747c071bc1c7f37a37b6ff23106dd598ff6d94a410e05ba001c6d071f5d378073b0de5aecbd5bf418bd06c85706dcd98418e50752f86315b727501c071b01c7c3773786fc070fc8b818b8062d165bc6600be001c6b071edb376377070f88b5324342f062dc18b3556ed8fc3b260201001c69071e59374073a08ac1c67071d4706bfffb2dda4156600fecb5041cb83ff373063f4a4396b52ef0629cdb818a96f706ced337a5080ec8408058e97a97f8499940dc0036e9d41065ddbbcbd95ad5f8ca821d4c2016e22f92fa323001c63)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x11fea984329054b019b706dc4aa802ac070a01cf62f806fa9b89b803b71d2010708c32190e0100c87400419afa9643290659294ec1066c5584a901b6b0170606418f61fe071e819b83819f0006520704fd41d773819ed1eb06aac1bfd3c1bf7965ba2b05b89ae060147580605818f3074d0b947ec1c772c19636af0699cfcc1d66072e01aaf3bd24f06bfe12548681009752704206abc601a553441a643f006ab061c1c7420906a9818f01f8068c83b721e012eb6bd84c521a04d06fc081e406ad8186866ec5db62a04059944f341a603ec06aa002108581984a62b041a3c06fc01bf2071b803b6e941984a21b041a7e064e018e81f0068a9ab1a98727d06fa9dc325b68ac11bd06abc186166b66787db62a047980188068e4f941a3706fb41c690689c18e584c652a0612594a812bf965ba0b05a980081c6300c06db002c1b7f00a06e980241bef00806fe001c1c6e006071bc0141c6400cb9840400c1c6207c002071b400da940081bb2001ca7072dc1caf0772693b23b307499cddbd41b7b3ae063a4f062e419f906b2402ea08810618870619833ea98a652a04eb41ab96b7001ca4072d01d0ebc1d233018be571067d85074d1d46982c10618cebdbc4ea818e526506706865ccd8ed88419fd6ff6b56b70ecb428055d90add468157b001ca0072a08062c81cb00703ab073fceb1bb8e9c18e2 0x10084314059a610ee8ac100fa535041be3065321804cb654ee8ac10619400e10e60098413041e2106dd41b7106ca6546e82c1c84d51b04025505c10608044aa0c8421806106e82c10788000bf0ba06ea58fc1d9086015ed0628a10e54ac10cb8648061ae94a81341dff0659432d8ca01849632a058c6e82c1198dc19fe849532a0721b696c1953ba0b043218860106598086ba53a065ae94e810c8631805cb00005321004bce54ee86c1060ac00a90a746447906c801b3807a1e6002902c01ec19b307294518a06d8c1b3b06cdccfcf07285c842463064b418672f80028c2a81cb0066a9045df1359b002882b82ac1cec0a30a4075a42a41961269073941e419b16fd00cb9760419a806a88cc41cac072801b81ac319482010c65218041de406cf0019441410cb8528061359468184c651a0612594681851ba0b04cd0025d95c16f506cec321d4a010075425053435008765104031d944100c76530419ea76c00d865104031d51010c653280403594d010cb8748043b614601678141c760718bea54424106e85dac358c86010cb7638041a31001a41a36069aa552e86c1952ba0b05eb018300c764280431d08601063d0006407006806f0660729db065cc19232ff6e13819a52b3065fc1abfa9841090418ec601d9042012b61a3068e61f594a8106bd05965ba3b06e5be96c15686682f4) (cond (Nat.blt j 23) 0x1004e85884d45844e058c4d9df41801cb30729df84e941a7106ec43d04b81d3b12b0084211043d01bac276984a32b041f81b2b6c02e9494100ba32505932e8a815ba3c1bfc06f901bec12e5247ec074b80255094196cba5a0613594a81eb9fa5b0450fe0f10ef0ee7360d65328043b6192013e0070f8036194c10ed376073c41aa348ba41b2b0ea12837e066cc013613412b071e81a2c7b407289c9b73ae628176524372592010dc87480437190e0195cba3a043b01a7d075370070dc013012576a341c740fb06de81a263720f14f795cba2a05972e8a81072d866fe0dc9548040372548100dc966041e2600d96550401201290fc0fe181c6d06acc1ce300cba64041cb42b806dd83c1d883cc1b7284cba2a041a350b80b906bc5e943ac2fb236e9a810e506be81cba064ca5b2e8a812ad0048048c1d610f70f90fe681d3a066d83b81af806b901a78068e019fe2be00edc64041a2577107607506aa41b230699c1aeb7b55fd7b37b107d0737e300b9651041a20076901c41dea7ee00cb8700429c39560e20ba5218042b4c95ba32a041a7f064a4190c0749cd060dca628843921b041d90c6010911018777003c0294c88106fbcd00efce061c0187257207431080618ee8ac1316520a0418800f00eb302dc02e54941063fc02508441073f2552e8ac1060ac189efc1e4e0a5063bc2b10d948681 0x41c2c4018327a406f4a1b6d4a810f10ec072ac1a310e90eb006801de117717e179441baa701dba069f81870241b64008641206592e86c1065b81a2420a064884a0021d90417cfac1d2b293061bccedfa43d02845941aeb079a5206dd45ac1e23143ac18f9849631a043081c26070b82f001741600ae12c0a70a9005e81dbb178171173581db4069e0b061a84910061b002a54cc1063d41ba30cb8728041968067f8021085010e50bd067fcee82e94ca010cb87380418f95cf8c1d2300b9657041e223327e00eb07813c07980ee8906db1d9003ea554100fda530418227740bb084dc29448c1f4016a0708c19a30b33fc3fd005d05ac5a459c5c8518c076a81b6848ef8036e9801525079d94e83881be112406685ffc4ec4941e3006cf6132d4a814201297e23049ce06399db83b61ce01002201afc12d12f52206dd1fc01d2a1347e6005ac5881e291641c1da506d8c4e4ca4d3b9073e4025d94c1074883a00372594165ba21a05946e82c1079f41ea306e9589b197686c112712a005945805a44f84f0c8c73b3073cc1cad7e7069dc1bb70fa1310fb27d06306ccca1205e50c1cfd139065c9dba6a04be0bc01b3c065d0013e16513c13a06ed44bc724ea44983ed4b82d998dfcc3f01c6d7630cbe41ab33a60fd3ef3ee84dba2a04197406ce801651387b906ce4197313687db52a0419e03ab))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x431d50e012801e10ac438075e018be00b86570418e192e8ec1071e802a54d411260c75218041dfa066ca152e86c10738432150e01064321806a550ca41006fc1ee61240ae0c854080418b47e2fa954090401be1b5077fc6f02810b0df0182a13507a077e01abc06f062b83886997060e01d621680cb8718041b2b06f9c1ea942307206bd41ba106ed46ac1e6307a8c612017a0c86428041a620661019e2643952b05a12b1280698c3218ca01006dc6c05d83f01e7f071ac2fc5a960ec0e41240f00e2067bc1cb1067063f5eed70a6006bc1d01df206ec0206ff01ba8066e01ef60f906798197a0e8006e46d46b86c002e6158106706c901c81df006de81bae0780f00ed641804d841930b06106542c10f2008410506506e82c100b9505055d9af402e1514100854020402e5514100b9301041c74421063a01bb80e70ed64db32a0610e546c1067802c838419280e2001dbd13f13906394017f064077881b6c06e801a8fd81d36078d951002e19141864ba1b043941dba13c1360638801a31a5077985f85f019cfcc1d3349b061dc1e333637f10fc061076fc1aa35818750a916d12f44e06bcc1baf079c4fada06af41b6906df45cc1e2b1c8065d41929068acf181ae90ee105a8019484810b70aa1350ef0af0bb0ad066e81c7c4818e87a686db32a041c0017917b06b983ac6070d019b40e2 0x165cba3a06132e8e811247311f0074edbf402345e607b80186e060881dba0ed643804884dca3a047b5cb9be81d3800222b5eb0088c89c8b48c08943b81db6181ba4079981d720629018ae47206cf81c7e1e11fb1f81e2071e83c01bfa060a83e4f883801b7c46b066921b6e9681077a44a87cc1c217fd068d613728a8100ca325052d597728e811e272846b074c8022b22222a2272201fd0e9181abd00edc65041d7a075b818a8076c91b01b3806c801c781bb0fd078897c45e5fe87c86f01cb85f000dc98404cf43a448c7e41bf3077e43b43721ce010e90ea00c8640043b03b8197b0f2008881e631f907b808803911c0f80186e1790be078f01bfa06f981b3a06c802e06882dc2cd1a01eee07bb01b70063c018f2079d44986b07a81941ee5077d81dee076a018ee063b018ea063883b71da010638c18580cb8628041ca20d762180419e906794f00a97550418f40cb7618046ac32dd9201067e8197c06db81a2a00b94250418ff0c1d2d0749c1cf7077e431d4ca0106db8196e7a2007c47dc1a271305c1bb906eedeec36dd0e011831d48201481f33072ac1a2917217600854170432150a010739c6a019ab74db52a041c642ad7f80019a5065fc1c630ed753805fd80075dc1dbd077941ca32c02a55141169073b01cb6062d049c1dfc0edc648041bafa953209041ba464c753a04190c8201) (cond (Nat.blt j 27) 0x1078cc1e3b062f419e3079d41eb572a21ce594a81087420804d00542010402a4079c4807ea98841ef63fd1e5d6e86c177a7646fb0075210041d61009d4a8418b4078b01e34062d819bc4b6723749652a041d3f1dce548681470001e6b543ba2b041eef3f63b8973ba2b05dcc1aab4a26f4437521a0594ae82c147b4a1009b41f7f5f6079c9dd801d4c80122d7fb078b41e2b066cc1aab075d41d6d1c8066e418ab062b41e23301b2976a3c1df74ad975ba3b04ee41af8738009dc9a89d818f507ab49841c2d06edc02994dc106de018e406fa81c36071a98a1100dc9630725b696c1c96da3b0419ad067c5094b1003e98d41fa65319041d6520026307dd57b01e686220628818a4077ea1f6d8e81653ba0b0594ee86c106bf5cf84632ba1b041a7e07581d258ca81066ad1fd280eb01aeb72b012806dc1bac06084026823cfa653290594ee8ac1061e41df1009988e418e4079f01b7a06ee818e65f806e881dfa87c963a047e658ee8ac17606bc075a8023726326250372106015f4079baa61502410dc8548041b3607bb01e3807d8c1e72070c81af2060c018be13412e0dc8718043721ca015c1978065c91e41a340698019f8067d019b212300c9651041d290698c1a650738c037259011291794188818e6ec8fa5b0419f964dc52a043b21920186cba5a041df0061b83b610601101ca10f90fa 0x100af81d6506bdc18fd47b079d400bb2e62ea2bf2e92bd0a967c07d841ea607ad82a1290ab803b72101065a4196707bfcacc1cbd072a41c3d06f8c1beb064dcc76d068f5ea819fd64a061adec4354ae9ac1d801af77bf141eaf739642a05da01b6a075b9ee5ab819740f106480df402e6679068ec8061a41eb376b067ec607cf802594981125ee9528107cd81eab765ce98ac1741d3e112c52d002b82e26757a411eac1a370619402994cc107f9d8f9807981ee047394e7475076817067fa652090538539c067207ab1d9019f4072f01f3706ce81df03f742e97ba53a052e01e3b00af8af4ac4193c07bd0aa01be0064b01bf2072c8193e180294c8c17b9271067dc3fa65309041bc18ee07998007f818dd9b41f3207acc1b6b7ac471078e41925ee8ca8106ce9de802b92b82ac064dc1eef2a306fe41901fbe06eec19276353c1bb306fb41c2d071e41cad064e41e7507ac40298c9c100a5327041c6d06107f8059de076f41bc218c860107320025948c12a606267c84c963a041d3a06b89df19e8196000b542505ca818eb87db54a04d9c2ede8c1d7e06cd25ae952810c964280402a42ae7aa060c59841c2b07acc19e94e7777119d41d29fa53109041d344a84ae6203d2b5dfc1e747a4974ba2b0402a127f4e407ec58a0025d48c1062f41e350c7070a41937429074c425948601009f018bb)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1fda652904bd019a5069bd98c321d060100c8744041cb70c84108052f01c82e0196407af003243306e3068076f402e548c16f7072b84181978065f8036d95c100da65304032932d4e7221073fc1bbf066ac7fc3bc1b2306ccc1d770659c18fb07acd97728a8100bfc3f0c88cacbf8ca828306a7076ddbc9af402a6094100a95210656e98a810e707cd03a01bfe07dfc18f82ec060066a019a65b407cf81caa063d0bc81cfc071f01c3c2b52e722a0a307af01a62072f82882d9e6c2cd9612281d6ec95da2b044006532105d658ca810ac0af00c90bdc1a3e066881f3a070e01c78073e018f007ca0018c84c11032370bb87c953a057400537062a02a94c01e7f53400bcc5187060b819322002f32ff2f52fe2f20aa07acc197d07cd4ba41cb50ad0098631041cf26b007ca82f96a8028c84c106818014c80c1632ba0b07e98c8241060a0192c85db63a0402f82eb065d81f2e071b07079d8c07c0a21802f72ea07aac197507cb4b841cad0a5071ac18e3dc9620904b880258c9010063203041d3a0c1e72201e01f821cc8201001a2c6a407da41ebe07bd93893a02a94841879013a12f81d372bd001eb64f584c973a0430634f57e54ef07400bb4b8c1ff366a07ae9a81dc8d06989ebcf061c0307ad13ce5d6e8ac1253cdf8d3b41c80068981ea067e07d8c1eb8070079a92f138d2e41d322b8 0x4ca81cf8074c00194c8012b706bed7888ac286b22807b9c1c351ea0a1a402e1d441071f81fef2a2366141b24066808b3e950ca410729c7841ba16f30708c1e2f0d86428041b6086ba54a04c00dc4de05bc1ee0072a01cb2073c81d3e075c81aaa2ac46552e82c100b9543047b01faa07e901fa207dd81c26072b250ee86c1942ba0b041baac86db5b041af52e00dfc41b3d1851c58c1e39065dc03ea5141001ea30709656e90e8106da0036f3680cb8638061ae90a81078cc1a6b069a43b618e0186db42a04036316137072207dd01f6807cf0806027eb95432906552e8ec1b954109065528cac1073801e620d841080419bf5aa00d8744041cb600da4da0cf01f2900ba765042066e17901c6a33200d80ce8d9cd94d91272e6f9070f4d064dc1d6307c941f3f0a1a90301d3b07df71f6e9a812610edc718043b71ca012fc07bf80321d081069dd5f81e2f1352a0073cc8b0193f064f4300c8712041dac06ce0033a070dc7064c7236e8a8100c8720041af706bd402e9094107793236e92812f42f200cd4cbcce84b5bb81d381c5723070c803726181064ac1f330a0f81b690a90c1a6f5770789c1de12780679c1cebc8db54a04bc49d0bbd7841936124004a9bac282618720bc1eb0ca8032d069c8ca0321d0a01141baf27100cd849ccd4ca4283b6e8073801ef0231066b01922074a81caa) (cond (Nat.blt j 31) 0x107794bf8e06f843071840190c84124ca81d3e0a3f0c8cc8483262f8239002190860106ea07f41ea812c068c803b93ae3b506c5fd07bf41cb506a9c98028a307bfc1c6d2220a285a072dc28282bb37f781ba91fb06eecd841d2f0759c1de1641c3f2ef06ccd7e8372d07a9c1c3d079a40190c94106e981b7a12a067068c1c37300edcecceb0b381a81dbf070f57ec1efb072cc1aa533f074b41d655cbb41b315f8075cc28a123e07bf41c6b2200a1fd8072d428262b937d701af126106cec7e45072dc1d79076b41ef90748cbd8900db8600531c1bba0c1d38078f8bf41a6400c86440498cbc403b43a92f31fd00b8651041cb30a0dcbc592e94a812eec8db64a0403a507bd01ce6074981da60a31f6074c1a00400d864605f06db81b2a06cf0cf4ad01bba065a41bae3003ad3a23a9101817c4287707bc41ca9069ec8d01ef3071847d82875381cab07ff0abcdcd206b9c1cb5074f4c00d864404bac021908c100dfc5f4ea85f0e99d5ee07bb81d20076c81c30072981a78332074e0a2e006c917acaf41d660a1d08c41ef0070f87cc28722c1ca807fe4ab0dc0f06b908d01b2e1ec06eb01da01760620d84318041cb1066a419a70054103048d3ee54424118b9836108601064881e2e2b706ea836190e01334864ba2b04193f4c1d8c420106df403a237737e541daa070a17981ee6071f81a70 (cond (Nat.blt j 32) 0x106f98008f070e4009f07c8800c90c754280401443d2401de30768428390a0ac1ef307cfc1b3f3640db7538041dec0044c1c3900506ea80141bef00607098019706ba4018d3b40053032dd8a010032889c02c322200b581af700a401aec009075b4024ff032e1d6010073f800db874040181a260063f0077c40181cae0087ad009069f802028ad00907d980201f6700707de801828b70053e800a98550400cfc402a595c100784c07f801fb807dc81e7e0a3ac706ac802594dc1069bc70a3c028be00854160428f56fc0087513045ad8d0362f0738c1ba707ee4295ed08a0ec4aec1c7f066f41d392e362c07dd41eeb07b8c6e00194c9810031c1f6d0a39802e59541069a9df01f2e0a2c81c7c06ab8898eb81aa60028e6081d75075cddec01b9101fb8079d850a3dc019484010a39028ab7ae629074c41aaf07cac31d88601071e01bac06ea07887c81aa400f8cee0efc6d88b01d989c28ad0a2ac1f2907c9c1901c77076e41da5074e41cbf073841ab10a0c8b948949a89b4ea41a01be506ecc1b6706bf4b1c021904c123808c841c7432a06ce81b3e060f1ecc1ef4001bad0064326041b3c00b953504bd64cae82c10659c03bd3b23b92260700a29cb072f4286114c818841f21072e41aab26406ebc1f23071c428a5781cbb0a0b0afce8c1881af706eb4d947fc1d7f076cc1eff074a41d6b 0x10030819c1a3800322a223003341ea4003241be1002226))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3022 : CC8.value h 3022 = h 11 12 14 := CC8.value_turn h 11 12 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
