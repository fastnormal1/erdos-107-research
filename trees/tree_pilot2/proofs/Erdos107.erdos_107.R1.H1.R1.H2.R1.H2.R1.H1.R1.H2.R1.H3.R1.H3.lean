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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,true)],[(2765,false),(3294,false)],[(2765,false)],[(1144,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013c076540804013d087430804013b087420804013908741080400b500fedc70400b300fedc504006300fdcb404006100edcb40407c03b72c81002ac03fb6941003f003f72941003e803b72941003e003b728c1003d803b7284100300edba5040084003c5000dcba40400ef00dcba10400ed00dca9304006500eba94040200372e0810018402ea618101f00ba984040000008f040372dc810038003729cc101800ba9760405802ea5d01002c403261d41002bc02e61c41002b402a61d41002ac02a61cc1002a402a61c4101d00fed650406c03fb58c1002b003729941002a8037298c100000017c100ba964040340326184100b00a98650402402a618c100900c97650401c02a5d8c1001f802a1d841001f01c00261d941001e81b80261d8c10000001fc100fed5304007200dca5704007000dca53040071008765704006f008765304007900c874204007700b874404007500b8742040073009874004018025d90010032000c500248006c060008764504006a0087640040068008754004006300c654004006100a65420407c0299500101d00965420406c025950010190076540040000001f040261ccc1017008743604054021d0d01013008743204000000af040372894100000003c100876270402c021d09010090087422040100195098100000013c1006542404000000bf04021d0481 0x47dffb4c8241009a3728c8241007cffb684241007c7fb5842410098b72984241005c32e984241007affb544241008f3729442410079ffb4c424100797fb484241005d43b72e601005cc3b72e201005c4372e6201005bc3b72de01005b43b72d201005ac372e1201006902ea612010059c372dd201006802ea5d201008cc3fa1d201008c43b61d201008bc3f21d201008b43b21d201008ac3721d201008a43ee1d2010089c3ae1d2010089436e1d2010088c2ea1d201005b02ea59201006c82ea19201006c83add9201006c0369d9201006ac3b615201006a43ae152010069c2e6152010069c3a9d520100694369d52010068c329d5201006842e9d5201005fc365d5201005f4325d5201005ec2e5d5201005e4361d5201005dc2e1d5201006f83b595201006f037195201006e832995201006e02e995201006d836595201006d032595201006c82e595201006c036195201006b832195201006b02e195201006a835d95201006a031d95201006982dd95201002dc3b72ce01002d4372e0e01003b82ea5ce01003b02ea58e01005fc361d0e01005f42e1d0e01005e01d950e01003902ea58a01005dc361d0a01005d42e1d0a01005c01d950a01002f02ea4ca01005bc21d0ca01004881d90ca01005ac2e1d0601005981d9506010059c21d0c601002c02ea486010058c21d08601005842e1d0201) (cond (Nat.blt j 3) 0x13a0dca952904037edca7529040373a987529040327fed6529040378dca65290402fea98652904037736b9876529040372dca64290402fdfeda32904027ecba7329040363a9873290402f7fed6329040368dca63290402eea98632904036733b98763290402effed5329040360dca532904033e2ebfedca190402e9feda61904026acba761904033bcb8761904033932da9876190402e1fedc5190402bffeda5190402bdfed951904032edca951904032cdca7519040321a9875190402b5fed6519040326dca65190402aca9865190403252f99876519040320dca64190402abfeda3190402f3a9873190402a7fed63190402f8dca63190402a3fed53190402a1feda2190402f2dca72190402e7a98721904027bfed62190402ecdca6219040272a986219040275fed52190402e6dca5219040271fed32190402e2dca321904026898632190402be26bfedca09040269feda6090402bafdca6090401e8cba76090402b9cb876090402b72aba98760904023ffeda50904023dfed95090402aedca95090402a3a987509040237fed65090402a8dca650904022ea9865090402a727b98765090402a2dca540904022dfeda3090401aecba7309040229fed630904027adca6309040225fed5309040276dca5309040221feda2090401fffed6209040270dca62090401fbfed520904026cdca5209040 (cond (Nat.blt j 4) 0x14b0cada31a0404a5987a61b0404a3987a21b0404a1879631a0404ab876a50b0404a6433fedca790404a4431fedca6904042ffedc86904042dfedc76904042bfeda76904047cfdca769040424427fed9769040422fec9769040420feb97690403fe474dca97690404753fffed8769040473fec8769040471fdc876904046f46cdca876904046d461ec9876904046b43fdc9876904046943dcb9876904046743bfa98769040465439ea98769040463437da98769040461435ca9876904043c3e9fedca590403e7feda959040438fdca9590403e3feda759040434fdca7590403bffeda659040430fdca65904042edca96590403b9fed865904042adca8659040428dca76590403b0dc976590403aefa976590403acea976590403aada97659040421dc876590403ffeb876590403fdcb876590403fbea876590403f9da876590403f73ebf9876590403f53e9c9876590403f037dfedca3904037bfeda6390403ecfdca6390402facba76390403ebcb876390403e93bda987639040371fedc53904036ffeda5390403e0dca95390403b5a987539040369fed65390403badca6539040360a9865390403b93ad98765390403b4dca643904033ffed54390403b033dfedca2904033bfeda6290403acfdca6290402bacba76290403abcb876290403a937da987629040331feda52904032ffed9529040 0x1b87ca6b0405e95bd987ca6b0405e787ca96a0405e55b9987ba6b04056ded6fe5b04056bed6fd5b040569edcfa5b040567ed9fa5b040565ed8fa5b040563edaf65b0405b4dcaf65b0405a9987ed5b0405b3876ed5b0405aeca6dc5b0405acca6da5b0405ad876da5b0405a8ca7d65b0405a6ca6d65b0405a7876ca5b040579987c65b0405a3876a95b040528976a75b040573987a65b04057aca7d54b040578ca6d54b0405a2b9d654a0405a0a7d654a04057eb9c654a04057c98c654a04053198a754a04057898a654a04057697a654a0404f5edcfa3b0404f3ed9fa3b0404f1edaf63b0404efedaf53b04046fba7d63b040535987d63b04053cca5d63b04053aca4d63b040538ca9d53b040536ca7d53b040534ca6d53b040462ba7c63b040527987a93b040531876a93b040523987a63b040521987a53b04052b876a53b0405294fd876953b0404fb879653a040431ba7d62b040520ca5d62b0404feca9d52b0404fcca7d52b0404f1987d52b0404f8ca6d52b0404f6ca4d52b0404f4ca6d32b040422ba7c62b040420ba6c32b0404e5987a62b0404e3987a52b0404ed876a52b0404bf987a32b04046e986a32b0404e7876a32b0404e54b9876952b0404b7873952b0404e14b5876932b0404b3879652a0404b1879632a0404b8ca6d51b0404b6ca5d51b0404b4ca4d51b0404b2ca5d21b040))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x54dd88681531620b06529d4e810873108044ce9cf486c1b4ca73a042d0c420100214c4201087531804c5d88281da7532906529cc6814f43640078c7949bc03faa50106d5365b25aa5b000fecb4051ed48439d9a599d5cd5853ed2d43fadd201332b7eda6a04d00da65304e2f69484241076521804cd36994824132f529417520a042a2e3fa9a810b84108050a65ed2b06612886c146c00da2130401ba1b400da625040368c84100da65504036988c13ae2f86c1d8842010752108050dc842813adda65219042e10c2010791bd437652a043fa612013661294ec13b2da53219041d94ca012bc965ed3b053cee3fa5a810001d8840137e3a2843a72b045be12948681521760b0549d8c681043210804dc54c9d86c112e84a532a040ca6ed5b04d850a41d9442010000000bc10c4e8aa8fb81d94c20102129942810f50b984080405ebedcfa9b0405e9edbfa9b0405e7edcf98b0405e5edbf98b0405e3edfcb8a0405e1edfc98a0405bfedfa98a04062798edc7a04062598eda7a0405b9edcfa6b0405b7ed9fa6b0405b5ed8fa6b0405b3ed7fa6b0405aeb97ed6b040625b87ed6b0406235f7987ed6b0405a8b97ec6b0405a6c97ea6b0405fdc87ea6b0405fb87eda6a0405f987ed96a04057ec97da6b04057cb97da6b0405f3c87da6b0405f15e5987da6b0405ef87dc96a040574b97ca6b0405eb (cond (Nat.blt j 7) 0x15f72821cc86013001084081418210a042cc84201842a61b06cf2a0a810eda84806a0b586c1010c9d86c10fc0b94328042a4052d2fd57d120633005410106a61442416d14ad533421760b04188b94a752a043cc92cd3029018925819135d3cd4983a52b0405272f75775dda9ac43e988c035504413764a800d521106617486c100d42110540875218050e1486810b94218042e50c601943a62b04d07100431020505d8c281418520a052dd2d769d482417003718cc15710741fd531760b04f008531004f0b98318050983a62b054c9d82c1418320a0404f22e2562985a62b04214842013604724f894a521a0652988681436224a75d62b05594886529c8681217630a0529d294d1e194a732a04c85d82c10b4321804214c8601b4ca53a0694f58ac1017d1390ad06b8f38d17e3343746335262ae294d13b12a90b8b22600a65240506188281438620a041ed0e1886814be37c4d435738eb921ea985a63b0555df61969b785b5c7402b20655f62b40eda9480403b6a50132c36c0af5ec4bc2ac62b4fe2a60feca88054ad38c88c1842a928509729bb4ac11fc87a652a045cc68c1cd2dc02e611010b98418042e610e010ed9848041d4034c84c16f76e60ea0bc07632180505d88281437620a050dd8868136c37c0063203042e5042010b943080661758ec11a408532080652994e810873208049 0x460a71468828a10e98ac10b80a30a4129438210a050dd842810a35a5016c8e898883894d019c2d41d82d05f02c8023f0e50750a4128096bc1dc1e83a81e04bc0485f05060075a75d61b0568480b43208044984b369cc864101000b4324069cb586c112857ca73d62b054c9842c1120002e93be529946814b45a63762700670087420043b88fd8bcfd56b4184a2330620b9a75ed3b054f938028d09d8c281076310804a2d5fa52994a81521630b0421c842013e9cb4c6c1b4ca72a04057c36c5ec0ac0085320042e60ca0116d66c54fa91e93f17c8f0ab2509d8c6814b74b50bb26f0ef6028860b942080509d84281428310a055aa60e986c10250a986c10aa5691805ea3e24725723625e257a0730b42108041a65294ca8113b4ae4ac0b226626a0e60a7b4ca52a04c9d84281a52d61b054fc04ee06306d06407b13601a8ccfc3c88d44ac5cc6855accec2d5eb8c0b42253610af13e63d3bb3fb46b4ed5bb417650a0505d842810b806eda74109053d14f14e94b14914883fa9d2012710a91c0150c8410a00875328058a75d63b0650e986c15bb06723906c428531a0418cc07907a004d199d656133122b0ac0b98428042a82a5d843b6952011f93350a356707b1c7b41cf69d44241438752a050a1d46813c60b353a6532109044074a73ed2b042e0076b32f07d4395393296a857b323)) (cond (Nat.blt j 9) 0x16283f8678a985329041c8ff45ad2dc1d85e85d83bd7ac58c04a02b40e31a41a8a73d51b041f46857a45fc047e524532621b043d43d03a5356b2b136b074007d5bf9600d541504fd46a1ce4fdc595bcdcc5884fc59c42f0790e2bf47d06090bac38c5a85ac388785f94036944c10f30618c8d88a0037144c1943a51b069d3546c10b7205c0600c532004400c321304031485c1011a459c4cd39c4ec01eb1bb4742b267a6a25fa33eb87c32b041c40060e47a46e51c8ac02c91995e03ec3e96c96c03fcc804e02cc2d5061cc28112f66d0f60bf5ad12d12c011c9aa884f41e772c7245f65fc67c26217a6e4676632291b2e3b69a811baa65d51b04ca62d51b0509d94681217530a06d3298a8107e00f845d0781aa53b5c95bf5c8c5d57bd7d44c1667523b7bd7bb6e76b566f6290b87208042e1c86011745754630075200046c45d05e05d46886a4036945c10b84328049386af6994c241465da653190518105d4c28167b0753108047e85d45d06926128c6c1a65ed3b040368c4415bd00018c84811ab0f8da6210906d3298e8100a63250401ae17d2e717c0b87328045e8c9d946811ef4e7003edfbceb04fdbc0eb83f03f52e06adba16e0ea1c9d7e8e883f98a17819d869dee49c8a881e84844881e448c4905e147ea1ee1e00f50e80b206e12b4c3ad3994809e81c92008532504021d4d81 (cond (Nat.blt j 10) 0x10932108045b048819a4e990a81a72d51b042bff9908641b3ca72a064e9d0a81ca7e64b04026c67946967b217650a04861942810b98218058421650b05ddcc68db8ca74a05f3ae93a721a040060e9e889e0995db81c8cc018757fc6724627a81fa0feb98805dfde8c3f6e6201246e4cd0cc2e7295281b9ed54a07197546c15295f9288b002194901636634008620204c3a928d3ddd41f31d354ac13d0b9c743a050445d124d400183032623b506cccca63b552815f500ca655055d94900219410107652080488c0218800162d62b0b982080650e94ac1984a52b04dfa62990a8100b943404019080c176706ea74d52b042108420198a743a040188414116493a621a04c61942810b931080407fd438652a0444f21361ab00899cbd32f1060d83d547bd7bf6334236a3350a45dd8ec824b2ed2fd2f707e17d0f417e1f3061949a48ed2b53fca403f070f7103c0029d44c1345986d10e1d46815f51ab1b0018c1081a80a07b0f906188187322372c40bb818330f23ae4261744e077f6723fa6ee0d7d8907c1330fc0ff1a40fea82d51b041f0017d17e1a11a21ae1311a91a7578018b4ff59f47ca6532904b981dd8d10885c1ee1edb7194ca412ef2f50ec176060f480f44a500d6516040194c8c14f5173061b07f1c9492e7060b03ace9d2e43f07d458841a4097bd5cc5e06885f06a4006190186b 0x194a632a048b0c85942c13f41761a407717800ffcb99bcd38dbd4ef4ad1a8588c4ec021cc881179071432651b05f9c4aa9d354ec1437651a050dd9428107b084310804fb4c5d9428198a732a064a9cc68100b9824041d02e484201218430a0407f60b408bf0d00ae1f84394e8c18e81a75153f11ae06195fd5b952d5fec9b41d5b9c3fa60a010fe983804a8c29662994e810612a367007d5a030c9d9428107e2a06ab7bf0a81ba7cdf42e0c82010832108048eee329ce8106a0ba7e0b9eda7a065d294ac10b974380402ad7b60ba378062f45f0928f9868c0354c5414af1fd7e96b94a9060a1bed28c7fdf9dfac1a9b84b8462a51f2094321804210c860122eb94d53b049dd990a995d0881f073063e59f85b69cf54ac12282331ea3ef00af12a87e403b66081060e4a99ebc2ccdc418b617507653180694f546c13bd0b21f50eda93805f81ac12803061e023781f91fa1711fb07d0a156c0a7001f8801ef8ad0a85ea82b8db1ab91f9ac0da0cc98f16f95b01ac9b59d8021d0c013e93eb1f8984a62b04c54021c8481581b577ad1d09d9428106106f0625c1c4f906d58318420a041d007b82ae060b89ede902a0d99aa11e018705d9b99b0fc06f069c5b0035485411f2984d52b04dc18d16d9590995e9064110680d2382e108601010c5942c106d98a643a046b407b16a14717f06e346b1e773f)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x4edc9009521405a6e4005210304d8659354ac17b80df0720646b47700653108040da6321904c99442811b41e3036a548641a95ed2b041948420176a0019643a90619401d90481060c8036a54c177171d0e546c138194c8601da95329058e91d8ad06064749631a0698f546c11a82e327d316520a047ea9520904006095e96593546c13a06e65f4632950b0592548681743952b046c02dc68698f54ac1001929060ace3c2dcde4183573b52b062a9df5d85d8dcca546c11a187eda3a068cb546c14aa4c00c84141064849632a0480b7621805410f6bd5ab321950b05d254ca810609d89d0c40a96ed3b06a5b4cac16fc01ca95d51b05d0a546c17337350065210048594c2810a5ea9530905ba0643a7f60b7632805886542c1b7ca96a05abc02e01b613613902a5b54ac1a96d53b05d2588681749632a044c4e1341b1001838060c018362a87227282f36204f47bc2a71340ff09ea0db8a9818f0063b9fa1e884d44d8aa5aa84dcb9caa8ab8aacae0afc4e458459802f27fb0ff4f52630eda92804187e060b9bf93b818342a60ae3bc064847803b01b41981b9081900532130694b546c146614c90181968af26298ca81681e82f1aa58acb21fc43865d294ec112b0b974280402eb0670603fa6f84e8768476985a61b05fcc3dced5bfc52601b8262064cd0ca146c11e926d6a462606d13e12717f (cond (Nat.blt j 13) 0x5f996d81935060a1fa1fb818fe0e775fc9e0607786fa6a866647c6246225fa061062066d018ea0638018b6062b818a87f67f807d06b0076432051ac1a460064321042a1acb6a5482410766790751d0d94868137324280a361a93d21b05400197f066e418f0063e0385fb186977726f46a26607e05b0064bc18224767e25fc5f406289fc17f9b7f2466064062c019418ba0770639019ae7107e83c5b04f0900ed52505cb5e9def5d2548681416520a041999cea574cac136d0633297b40762f56b03d2faa4f546c184a631a05d24c4281077013d8500ca964042d02d82b5dd52e590e4749321a04bbea4f54ac120073c5bc0658818a00ba6218042b00065c42cc906389ec968819217f45f035f910e0a5e67e27b45ee0628818b64686e600976530418e92dee4a37d1c57a960189ae5d24c8281223da9321906d32a4e8100280b0a1632951b048f018702d6d00066902b000000fc10fea988056f5ee418b97ab5e5062b5d248428106381ed03b6a62017396bb6696277a7577063d9fa50f418695e500fea8405ee10b0a061d8b065d03faa120156f2eb7ad19df7aa544241a92d51b041dc3fc8cc5b4ca92a052917e14cb546c106f0061c82a1298ca814a1ca6ed3b05af9de8c0019763bb061b401d908810619018a0065a947a449dd109944281749510a042e10820167fa95d21b06a574c6c1 0x450b36eb00dca51071db696c14e90edc748041a2201bddc9c183d0a8060ed9ac3c01cc3a01865b4c953a043a7257b4ac1060c41cc1ec3c43bc2dd8c601da96329044ac006580183834e06990f0a3cb4320905b060fc26256650a600193e060b97f8197d061c17e0dd1b066e019ba060d92301a624cb34ab4ca83a041a0187d0658ced57069b41a6b6ef7de2e806a0a44e734dd8ddcbb8de1bedaf489d4dc18af381a700084321041a3e4d181fc1dd126f86e83e638182a3c46b43705071ffa75d21b0489821d4420106088033583a620a042e60c201001936060b819b0060997d81975061a17c0db10ee60a81b43c52b06d0f28ac1068dc0371484131b901e5d3d44bc0629019383aa4c02e610810feb848050d1af0037194c1b4c653a06d0f18ac100dc6210403b589416ab7633b57f9364365068f9efcda8db81a3961ba5494d990e1cca81068b01a3a2b5061a87d0cfae3b69e811ec379ca7ed5b04dc8dd8dd0dd400668c52867bf1cf9c1c662994a810019257f55e50659018375bf33b00eca630419a03c19e624500d652204600da65705ee803b695413e106b4bb01acbfa994a410664b9006ac299482013e05f10670019ab00ca966055063edfb40372a4015e05b80610fec9880596ab669625c96ed5b04194c8201063ac18e125cd5ebdaec1f0395f9428c70a53c0066fc18f6)) (cond (Nat.blt j 15) 0x13a5763060d43b819e3062cda8c1a22063d59f418f9069b81971527621a051f3fa98864137d37f0d9a5eac1925752a61b0402fb06b85a95ebcfccdf8ec908cbf4bf018a137f001aa71657e40e900feca60403f298c100fea670419bb062ad9ec19fa063b59d4fc42e01a35068dd1f8197d3666a1068ac19e143323b0bc57546a43826647b47a060e5eedabde85fedfe5dfd8a4d886b87f17d49b17a65d2986c1984a61b04021040811ee0b98108047ae629886811b42aa226c62d51b042e9d0e0122d5e898a721a040475064f9e881a22068d42f419b2066e10a81960069c81a70065c8196a064910adb374461a974329054edeb5ceddac2cdcfc2e1cc6014f00b84ba301842e10c60143d1b1310dd44281da6510907e9944241a96510905946842c1a6521090508c1925365435061a5296cf25ca81972da1b043b65d201006437521a04fccc5d48281421fa6520906a59482414b9063f4ef51f4042dfa6521906a59486414b6063e8ee91e80069981a650a8065f4186d061bc1875792f52ed2e4ac43b7262010a4068f01a3a065c01966064f0193400b97460402e10c810075422043b801d0c84100754320402e50c813210a3a954329077250ca41fea632904032550010edc548046a98432905ca803261081b4c873a043fb2120147900186472eb4c763a042c81867843952b0402a548c1 (cond (Nat.blt j 16) 0x166c1bc0bf064a01e92d9ca91a50d9442814fb064ac3b610e015a2061ebb69442416a30cf852c41fa5ca946c100fa9886942c126e84da62a0401677b20b87a257cb76da5b0419230be4f3fa9521907ea54824112c1ab46c001ae57be1287ae722063f06c04a85fc4ad1ac6a86a02ec2f079801267c19fb063adaec1a3a064b5ad50c418ed4be069adb8419bd066d4e981a94e41a770f8481b2e4350fc5b50ac4aa478ca6fd5b04a952e92e418786ee06be3f550ca417bf060e418377bd6671eb1ec5a763362700fec940441f62cec402e60d0100b9836048c8ab48a56880067d418e56b5067ed1b49d418e72290edc9eda7a048a83fae0a01b8c972a065d298ac197a642a065ca986c106784d849ac0067b818be6ae06c850a12c43e41a2d06481aa10903ac3bd1ad6a09e4182e27f6286b4069a9b888bc7852b8182c061b12b419e4067a8ecf299442414524c7ac8f42e4c860123e268066f88cca84a8e4e9d06813e62a62330019ea062e9aa81a29063f1a9108018bc654a039c1a66064a92b419ac3752b46b076a0f5067c118819ee342e908cded0943b6e12010ba06bd42b81aeb4ed0724787750ebb87d65b04df060cff03802061f8182242842742942c42b43742f43843200f9cee8edcee400689418fc069c4192666e060c1cf8192a752a60b04f94f84ed4f810d0c614828101ecc1ae5 0x100da6350768c842416b0119bb6a54c24123323c229237b76ed3b048b419280018ed2687bb2333c8d41afc239da963090418f800fd535050f88bff4c842414e9849621a048a0006cbc1af51ad76c06598e06998193672606a941978720745b9ed9fe0186a065f01af1786981a261bb069b12f81b264bf068e9b064f87ac6bc7a44666247986a833a93ac1e73e6da95109048a4006990193472406a8c19766fe47a064f069cde0699490694192c1e5036a54c6411e0426531a04f846c2d3254a811f257b4ec1064ac0764064f88b81934064d889addbb56c1227da96319048a8eaced003b54d413bb0649c6aaa4b4c6c1001ae8068e419296f9069e0196b769179068fd2c41af94b2067e41a23068b41af7385901f5bcd1bc1931069c9bac18b1060c5efddfc032a5541ca9ed5b072a7f96c172e722064d9d0a542c11ac1f9679749520a058d1d254c2811f1067bcfc86ac18fd063ec18eb063858ed8841a23067dc5107c05dff94c86411fd1a4ca6e53b04006afde8018b21704ec43946e1691e5364012a43b698e011f61ea632a51b047d93a40068b018fe09bd1af9ec85cc192c7381e006790006bd01a2b063edbac1a6a064f5b94196106ad818fd0648419b9068bc2bd117200ca98004192600a765304182d7350ae06ba41ae7067cc19e906785ca43b6dd20117d1341352287ea345c9bf09))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1231427310a04000763240419b206dd0c889c61254ca81963a50b041878c96d53b046f53210904c86942c14b7a96f53b059d0ed96921f68ca81066cc053842e962a51b06d3258a8100197b76b06ba819e106cd87c828ddfc1b27064b41b650668caa018f10d0acfc463bf07f061fd89f21b696c1066b830018ef065e5da41ae8066fc1b341f00a177d062b41b63066941b673b2069a419a11403b721017a257c00dc863048228b4c863a04fa40066a5884187900a9513041e210a546c184da63a043b610a0101e8bea544241065fc98c006d9c795fb81a3e1f306a881b3e077065b9cf81abd066c0197667e67c6767e206cd17e828188019a206ce95c84e7ea54c241fa9532907ea54c6411352256fea4c86416e223618980fe8006d88780185fa4187d068e47b81a79069fd3c41b394f206e065a5ce41ab8066ac19711e31d3cc036a5941068b16e81b340fec748071fb69a810d9d99b8a5488562201b86be232b4c762a048ecfd4023c12a47d3b71b91f54001ba1bd779065cdb069cc196373306ac819a572d06a17b7e3069e53ac1b334ec068f41a67068065ac447c1fd1ae1b61fe1afda93209059c81d8c820116d12d3a26b5788b4192954006ce46dc6e9dd81970069c0196073006abc19a27a042f61f8018f2065b01a301e5069d93a01b304e9068e81b2e06598b2ec22a26d2bc2601e2 (cond (Nat.blt j 19) 0x50d41af606cb01a24068c86fc80639865ad06ba65320906a58c8241fa532090612594e810643c0741b27067fc3f14c06e818e10b73218041a786b07fa06e899981a2c00fc984041be10af06f8c010c848137006191588186c0753218056fc8ac6a01b2957b06f8d5f17981aafb7edc6a041aac06e941b260fb22d5a5849321a07b6884241fea210904c240254c9c136df654e81175fa521090612594a81c96fa5b059996c7ed96a0658f68ac102a5484241dc95209055c86c85d05d4906fa81a71297c40005210504e8212548681c65da2b07257a8ac11e31ada96532907e994ca41953da2b041be2069a43b6552015e8001aeb06bc558c1bab5640e0066edeac1b2a067f5e941a2106dd819e32320e20679c38c5c02cc1cdefc1b6706e3969c010c85014f35281a03fe3ff0c206e806919b06941ba600193d061ac3a1c94a9400678019b87a806c9c19fe06dcc381ef01b643fc3fd7e653606bb01ba80e106ac81ba6066f83a82b0ac8193c061a98ca942c10e617f963a52b06d3258e8114d731a50b061258c681134564729417320a0404304b563a521a0558418fe07ac96d52b040061066b9df81afd067d01b692250b67b2067c1de02d458c19ba06b881b7e0b7069f81b7c066d019b65001d8c8810da632804a90fcc2f8280a981820064c018b000a9533058873a51b044432618c6942c1 0x403e98d4173a67887d932a041a7d002b92bddd01aea06489c881bfb63b2a306de01a706231f94f8b4c652a06d31cca81b4c872a05ecffa8c8641c65ea3b0589841476bf011cd09d4c68119890992a54c8641fa5321905971cc681c7d953a05ae40fa6531906a594c64166606b98006aec1fdbcc183d06da41be56a91ee67b06ee44f81a61572604062b419bd765973a50b042e1cc201001b66068f84ed5bc1f01a36060981aa606ae018ae064430b4c853a041b6b5bd070956f98a01af106406cb418a55a36ef060e41be147900a63230418fac64da3b041c321f300dc851057f9a8879d9e81be506d984ec857e1f4259e07d4196c063f001cc84017119c206af5d8d8f41d0006fd95ad50722d890dfc8cc1f04065fa53109056f12b81be58e886c1065c006ab6a9069841847953a20b0419c19ee5b906c001aad0710628d906cec1a3313056406fc5599006fe583a7061ed5e57ddb94182f06edd9ec7819b498c1b615b306fed6d17f81ae7681bab06ef9190998f6710b40edc848041a3e84c972a06a5c8424143e156e56ed96819418819e1f654a811af71d6a3c96da5b06dfb65a81071780a98430906d325ce8106a91af01ba206ed41afca97410904010c40010fc974806a5cc424117f063a01b441461c1a95001a7f063061d4b00a532504186c56a1215356b6060801ba866c06ebc1bea)) (cond (Nat.blt j 21) 0x53ec1913f819f17e3063482cce433060074068ac197d964da3b041cbd0fb26994c8641965da3b041d4c820112f06d8f257a8ec1b96ca3b04df1b632a10b059ad5801aa01a1952da1b040064899c42dc1802a59a14f83e84cea58c8641962da1b045b01a7c532a10b040070f59f6a61086414ba069331427510a044848ba994c42410b0003b01c2606e06ed81aae06ca1d8018aa070c9bd88edba029534ed7b20678018fe070e59e41b760ea5d08641064509c00403a81c2406c06ed01aac06c99cf818a8070c1bd08e5b9828d14eb7b04e8061f0bdc1bba62c071d18b59dc1b600b3064f81a2e070dc1aa4061d01ae000fb984041bb71ac071c46a01b7b2be06aa4ffcc060065a41c532d8f94cc6067a42dc8420100b73240436647edf194a812322336ac06cb000600610b36fb001aa64b3692d5b9049c1d41ab21613194a81c65da3b058fdd7a1f654e816f7008b08a9a981b26026128cac106be818f0070ad9ae98c8424120934d898eae5be8ec1063d01b2606ca092d2a12b000bb06fd5d06e941a7d06bddcbc187907085b948a9adc1d2a5cc86414bb7a0066b92e0186c2e76bc06ea97f01c645fd66706cc028c18ec0709c1b64071997831b66128123500c9742043fb1920106823c6b740aa9321090694c84241632063b41b2111295286a594c241fa65309041af967901eebe8c84241 (cond (Nat.blt j 22) 0x55902e5cca01001b7c7b46ed335070a81b226e6181d250f900b8734042e0c860109a91a94ca819b6732768330001b797b16ea061857c14b6d3260e8147f76606a900071d5ba036a26a10fa973a52b0418205bd001c7306cbccb819b306ea47c65ea2b04812406bc25ce886c1a53d21b049c5ff006e206dc5ea54a9ac9a9c1b2b32a06ffc1af7067fc8068849ce997486c173e06e90c326b8fec6a059b1c9c3b0bc046b952e06bac01948581c65ed2b040071a9ab01ddfd94c4006dade8da841961067d41c696bc06ee4c901bf906bc53e82a43d819419f9fea6519049b148c9cdce1aacc81aa9c89fd14bf65cc8641183994e8006da04b0193e067c9e801c796b91eb072d13fc1bf606ff19b81cb666f06ed81bbc06ef818ea72e0ae414e54f002d90c4100b743104a4f50a420663014014c40c1327510a042dcc4201528067ec026626506db1bb006b24f0071c84583a18f8c5d44281264001c705c2898f18a6a610c641001b3d775062fdc8dab81b77064cc1a65071b81ca943756b321750b05485f99f91f801b01901ad9f4193806db0206d4ec4f0060a01bc19a00b61c006da41b6500b963304e8c18346244ee6e44ea06c001fc1b390fd771062ec1be70718dc9c9b1be4bbdaa81b73064bc19710678c19270659c1c37071a86f01ca54f006fb58fc1ca766006e9c1baf2f206adc1abf0b6 0x162936f15a898067840194c941639072d41ba8064c1ab14b9ad5485882c16b86776e5ca5ed2b05af5af81b626bf6e07f26e16e2019fc1b273696b206d85ad81d1b8c006da8192e06d00edc92041ce106d841931072c01ba7073f018f906aec1a3b067a41bb55ed753a62b065ce98ac100832100421d4c201b4c753a044ed39c03725cc1c97d65b0418f66a61e63694a8198da53a05486982c153a620a04606beb1d758ac101ed019e6f65210904029d48c10975218040235071801b30064801b3234196c3a711fe99e588c192806ce1a9d1bc032a5081683fb25201063e80070f41b2f2819693a40648c1cad77b072e48c81c2306cb418fd071f01b6f063dd9cc1c3b070fd2f81b354e86fd6fc7b5067ac19a906aec193152f062b5ae9c851f1bc19c50c00314c54100c5215040294854100a5315041a7706b9d0aee1f14ec1b87c52b050b898018f3090c11c11c5bcd9817c11c9ba12c124674736716206356a567a061858f00070d81c3c6ae06ca0cb898cc9ee325d281008a41c34070e9ab01b2c073d01ba606d81ab45a9bdc19b4063e9ef819be065f01be07d9a5ab9c0043216047472560066876994ca41065f94f299768ec106edc4bd511af1aed6c5af94d02ee98b4c6c1c65ed3b041afb001ba0065d87854c0186c534001b7f7b76b56f0070b41b255386e03c263610c8006ef071e93))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x172a631a07b58c4241001bf76e9321a60b048614c2815304ab98da32a07d8c84241061d4006e88197206fc92b01cf106fa002a180c1074f0193906fd41cb5061ace84ba5988183b06ea4014c8541532a61b049f65321905ff81d64b8da53a05ae17c17cd8b598860bb142e0c4201623628001cab06df41e019b73f206dec196b06fadfa41d27069d52941cea06f841d36064cc1bef06bd4706f060d4a812e81b18897b8ca1d4681328510a05d46982c100c86182c163c5fd4b5001c81ca5072adbf41b75065941b77066c4fb01a4183f3753767a9073f6e3b71e812790738c02ea11810ba432805aed995af0182c7e0073f819e006ed0193c06ee01d2d06f89cf85fdaadb815e99cc1a60068f8187c061b98ec18cd067b0a064a81aec067e9106f99a8803b7258106449af4032a500194c753a06532a0a81821a60b053e0466cdc75209058672fd6210905af99f806147ea480066071e41c7f6f106da4193906dac19a53e074183336936a77d26e6a26819e37b7066ddadc1a37061cd8c81bb95717356b462a6b36b20608c1c61067ac1d6c06dc58acdc430062101041b2e06cb01b3c06ce9585781fd9b980071dc1b6f26c6a006da419019f50668cef9b060841b67064dc18316b06b1076a81c7d6ef36736877b73306edded55bd58419b56b5068d41871630064f5aac1c3f067a41d6a (cond (Nat.blt j 25) 0x4192506ef419ad0629d9f9c9dc981c2d070bdab98dc3001a01cec06ef019ac074ac1bfe06699c881bbe0b9060a8fa41a6a3f732c063f9c8ddd9ca41bba00372e5e6001cea073c1d881bba066a81bbc0b7067d90c42b818a43ba3bb30f88afc1cb2060a01a3c076f59f019b06fe0667ee7236ad67b724069a01ab8072c01c2a101c2c6ab0ddd01b24064898d00250c54172c5e4001ce806ee82d41ab606406ee019a8067d10bc2b018a27212bd072b819ae29bf026a9070a03073b9d80ee0ee4f801cb0060981a3a076ed9e9fb19e41df472372206ce046af4c56b9064a178dac1bd5cade89b9c00739c1bb90b4067cd0b81bb70669c1c27985a60b04aec2a818a06ff6a9066b086fa72d073b1cf8ed8edcef81cae060901a38076e59e0189fa99dc1df2721720061c01a24069901b3606ef84003210305ab1067b431850b05ad419246705bf6346f167172706db98d5acdb8c0068b41861077bddb41afd06bec18fb6350d9c01aef00ed635058c58e81bae662635636001a2b060fd9b4021d4d0162101b072fc2b01ce573706ebc197f06ec419eb4260a3061e4ebcec1c7e3670061a41d2f7fd074ecad01cfe06fd41d6a06ffc1bb70659c19f706ca41aa9068dc1d250708dbc418f76bf54e66b975a63b05d4e986c1753a60b041c2666b72d065a1be066bd62e63c2fdb4c752a058bf1d758ec1 0x17b506d9934227b6062f803b5484106adc1871fe5210905e9c06419f94c1d3506fe419e9071a4b5f36641819ef4fc7ec0658447640638c18a906adc1b29feca659056cd47a57e90eca738041aed06d941bef5635206e00019f6074c81bf6067981c666ba360da75219040506067d0e074c0706fd019e40758c1c3a076bc4071903cc9069b81c7c062b818be062e018b606289cfcbfeca61904409adccf4d9004819f2074b81bf2067881d61070e01dad00da7650430f0071e41a6b061fc18b323fb298a412819e6735062e9cf1cedac5ce81c605ea062a98ec31418b4069801aa006fe045e479ba9ad81bee7296b93f676e66800f067bc97e2073841d2b00edc66041bee066f81c3e00da75505aa1ec3fb194e410699818b000da6510418ad061e5af81c730629418b50eca74807fb298e416a57336aa6a63c1b2594a631a0400748c1be7066dc1d36070b41da206fa50f91841a670688e9db596c1067f01cb6072b803b5954100a9746069d358ec14f4a74d32b05106ad81b3447c001cf106f8419b1074c01c310708c300a9855041876437001cef06efc19af073d5d9c1be106f9cb901cb7072d42f01b3f067ec1abd069b41a2d060b50d81a61066d41de20b3061e418a93bf7286a03e06b2077edfcc1ad17236a13e773618400a6204041ba208c6f26b56a46bd6bf67a63e67b63f06de00)) (cond (Nat.blt j 27) 0x1581d7b071841c67073079060c81aaf0711003b298810739818ac00feca5045d91bc1d251627fc7767ab6a13fb001f01a41b81a3c076068c94fc182f074981d7806f070f01a2c076ac1c7e068981d7e0edb988041c3d39e9002e61181063f818fab9ca84a0419230789ffb194241fec652907fb19464100ec65504032995c107006099d7e106097fb14ca4106ca41ab70eca83805206e801c2ab94c53b044ad4e95e9be9fc15f5b2818ed517e019b342b73c83a410a060e9d06816e6001b9b060068b81a01a24531060841d6a070b819fe075f41c70067e0407491c85e9418be06bb01bbc06cf975e906a7bb7ff0eca848041b2306c841b7d06dec1c2553e065dd4d81915ddfe419677ee5b677784a721a04006b1d8741a2b065068855f14b9ff81cf50759de00eda66041c2c070c850639018ba06ba01bb806ce803a994c14979018a10657e87b67fa201aff361078e41cf1241b770708509848d4c8b6f236e5754c029d0c0106390b5ae065a15fc2e9082010019802ea504106895f067ed5d9fe01cef0758580709419f5070b41ded2bfb29d641062c81abc06cb81bb000ed653041abf061edf7223fa00ec65705f84cebfb14864106fe41cff062fc18bd3fe57e00a74320402e50d815ea0eca43804d9019a06b50ba41080407019fc581aac7ef074e01bfc067b01d6b071881db730434193a (cond (Nat.blt j 28) 0x12bf694ca412a7ecfda9a07aff6a6810ec9848041828b7ec96a0436b7061a8a9c182adc9652904182a00186f060ed0f4182a060e90dd48281002e81cfc06cd0186d0758819a618fec1839141828060dce4284277b57f9002e5d076d41c7b0639c1cfb075841d21071e41a69077a01cbf078d02a41ca100eda5604a4f2061ac1b321ffa94ca410668cfe1af840c183600a6523041824060cca4244237b17f5002d419a117d17e06185eb85fdec09001b240076320041cf506dfc1b73074ec1cfb7651785233f76b71b26e6002c81cf406ba81b2c0619560758818352a000a653305aadab05c45d11231721060b1c8ffa948641002bc1dab071c418bd074dc1d3f075a41d73078f41c6f068fc1dbe072d41e2a07f072c41c77069953981c21064941aaf141aa538673e071fc1ca70648418e11ffb294641feca52904d18be90d4b8c197b3694f456136a53153b4f5071941c3506d84db95a400ac069b01da8071b01a3c076ec1cb20789c1cae071b818ce7b00698938cdd0192206aa01aac069e829ff69d964106a841e39075941d3b074cfb3f6a2810a6071e81ca2063f01aa2261141cffb2942411802a540c106099d0e542c1003b2a620107c06bed8a92a01bb3002901a3a4bb063d81a7a071d018fa1e13298e811ffb2a5641feca53904ffc18b32b7065bd585ebd4bd4ffb54c8641001fc1a3f 0x43d8e53c077073a81e31074901aac0b63418f61c1dba06d901ee50eca548041db7078a875e4fda74390769ff56c10f606b8424bf1c1841aad4e0200062c419a806ce818b2062841c7efd53219057ac00789403b2a50106cac1e2a074841e76060a58941ba90679661298ec17a34ba0eb984805b4ba06a9daebfdc9a07f69cca41069c43840062a41d7e074e0197006dd01b32071901be66710618c1875061e418a8070986ec6f818a27ef1bf1e0001eae077c41cb506a941e24073ec1e700e5073dc1cb7072f40329d941064881ea4076e01dae076901d7c073c801d900814ef2c80eca64807f6990241da6432904352a4418a3060e41d6cb7eca6a0400eca638041aa35240690658c1aed06b8c1b6306c8c3072f41a21066f418360683a15795a56ee53d003b01de8072b818fa073a81d74079e81e7c072b01a7c077ec1cf20799c2f01cee072d140c1aa2523065881aec06206b8818faff6a281072ec1ce3060d0193d06b8cdfc18df06b2a2064067dd1cc19b906557756f5a3061a5bb14ec1a400ea077981caa069e81cac063e01ce800eb984041d2b075e41e77063e50f818f5074c41cb1523061f01b6306c846061b0adc1b27fda653905b886a01d3e2109d4c2811aab8ec96a04852e0618772594e4106188aec0063d01d2c086ed11aa0038c6881876074fc1d2506cf41d6b079c41e73))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x17e2001b2557f063e01def601e6e1390710ba079841d2506bd41e740759c1aef074b41ee90f906b070064e57da5432904190907a801af2081b2a06eb819ee770061bc006ecc18f6061067b41be1072c41c33062c018e2071cc1a6d1418bd071b42060bd36650002e60c81143fae0e01069001e63063c81dbb0768d5079c9aa076756aa341e21974c52b0496642c19306ae0eb983805a6e451b889001e60063bc1dee7b706fc81a28076e01da0073f01aec481e6f4b10ec9838043b260a0107c067901bb8072a01c2a0629c18b9071a9b85fcca7e363c227dc52109043b25ce01181dfadc9742905af2dd314ac163cfd52109043add0e0106498b45a900063981de567fd54210905ad019b00018e4076ed887550c864166f066b80078cc4bc29048c1aef078ac1cf7073bc1abf6d5a41e3e074c41ab90e3681923078e15063881dab5f20eda978041d7207ac84079841de6077901b7007bc4e4cd078a03070066e1106eb01b6a06ff8032994c1105061e818e1062c01c3d072b466ae5f45fb1c86b36fe5f5241925299f40078c04b018bf076a01cec06af0036e9dc1078f81ab92419b53819b106ea41b6706fec03f59541ec6fd5b041876062f418ac070e41ca9dc5321905aa57bd7dadd314ec1d53210905ab1bdd7b83add0a01063f7adff5ac16740138cb4e430006b881dfe073881ab2 (cond (Nat.blt j 31) 0x41f31075bc1e3107cbcb00da875041c746707793b30eda748056e4036a5d41075b840f5075d819f006dd819b0ecafd5b043f4cd0fd9d294ca810fa0a05ec63a63c001efa5b207ab01d7d067c56aff6a59641fda951907f6a54e41077f18c81a685ad630001b7906cc41933067a41d71001ef55ad06dc01dfe078e81f2607a9c1d78067b01d7c07c801b625a6079d81e7400eca84042a43c41d3d075b41b3306bdc1cbd070f41beb06ead0b81b3d06db41d655bc06aa41a650788455f9074bc18be4370a762162d7765e5001ef31745ab06db81dfc078901e2e078e01f2407a941d76067a81d7a07bf81b605a400ca866041b3913cfec8659043b85a41d6a06bd01cba070e81be806ea01b3a06da81d6206a995d41a62430077f81df6ebfdc8a057d418ba0969818fd57e62a069bd7f41c7f42501d298ca81627068c508c1ced005b81eed06cb85881e6a074c01d2e06bf81e7d075d01d7007ba41e8406c916955f90d819e406da81b6e06cf03901b6413707bf81e28077f81df6075b02905941d3e0eca9780418b6da743290439c1cb4070d01be206e881b3442006a801a3c077e01df05f86246255a1063e0016b06cac4fc1dc3801961076bc1e67074ac1afb5a5061bc713413cecafd6b0419e4067d01dac52a061cc187507200e984404193d52a1340e94328042a4187ffda753907f594ca41 0x52c19e03d3afea628113513013113d06406ebc4d90a9594fcc1aab5f7076b56b59851e59c58d83ad0ca010eb420805efdeb8247f3f5017c41bac076a81bbe06452f076881da6063a01966352a58d8f98fa8fc801b95f007ba81dbb068bc1eef0778d2841981904e01bb306ef418d4b81da1076959410b018e70c1965062c8f80f894fdef4d980298c9c13e007cf95881a2a56307d90007cd81f701b7078fd6cc1f675ee06ee41db7065d52801ee8076e41a2d13606142a2c18e50799c1f6506eed4b01ba75e70768d4c08076bc1a2906ebc4bc4ac3b720e0106b894fa1ce94ac163953c27d0ec974804193227dfec96590418e383c962a0658a942c1001f691b05e7681ee1076c81a2642307d801bb2076c0196e479078e16b01d7807ce9fecfa98a041f2006e87ea58ca413ba075f91fd8c805e407af81daf0688c1b695c1d75076c419bf07ce54e31f6a5a81532062951f590e54ac1006a97841bea62407aec1dac068801ee0076d11c97544a41ba407ce81d78078c81e6407ce14075c8b31790d625075e81a7a062e06078b999019bc0b76308041da10096303043fff6a4c241fda9529056e58a8187f001f241a53d6d4ff8c0fc075f419f706df490fd0f933c743a50b05d2948681743a52b041920064b84801b989c007ce86856e01eb20768c19f707adc1dab46938c12006dec1e2957d)) (cond (Nat.blt j 33) 0x1078ac1bfb070841c23067f83ae10e010eb8428045c028656ab1710063213041be81a9075c81ea600fda65041b6f27afd63219044072881d36070b1d00d653004186d16316b32bc97d53b042c400788c1bf316b06f8c1ea107db81e2b07e8c1ead06af5d2994e81feba6190418bd00d653504a8c18e6742a61b04a8418af06284193a56106a86d325ca8113c2e5001e3b077fc1a6b07ea41dfd06fb41e2507dfc1be707df41fb2070841c65075dc1cf706adc1ae700a8613057f01967164432861b057f003ae110106ee81fc1e785ee26d832a61b0418b5062809e1ce00238ecbfa9b040236176008d43b00234ec9fa6b040232ec8fa6b040230ec9fa5b04022efeca76904022c06ea8022b06ec4022a1f3008a41dc02282200089ffb258e4100897fb254e410088c7d00222fec95290402201aa007fc7b401fefec95190401fcfec62190401fafeca6090401f8feca2090401f6feca10904007be4032e98c1001ef700cba5304007db4026194c1001f6d009765704007e90029d5081001fa2009754004007e85790007e818b0007df801d50981001f7d63b001ee800cba030405f806b081da3076fc1bbd001f3f1e05f706f901a94d41da807bc41de2068d81841be2077a92a17c01ef606ee81f7007db81e7a079c01e68077801dae065f92a41b41ac4fc8077a0192900eb74406ddb296c1 (cond (Nat.blt j 34) 0x106bd81dfa008321205eb5fd85e45cc1f6d16e1767b11787af7fb7baff69e810608403f69541175001e68070e01ea6079a81ab60e807fa84a41d68068ec1b019370c193aa843219042877066c81b31075dc18af177776063b800e606a079981c3600eb980041ea30799c1ab307f941a3807eec1f3b19b3140ea062ec02dd0cc100eb846041a803a6108100b8423041b2b077bc1d710719c1e1db8f0609d2061c9fc5da5e9400e0064079f81e6206ab81f3807388286306488282407cd81e60070c01e66070e01cb0074b81caa079075f81b6200ca635053fc6945fc18be078b4508fa05f47841c2d001a3107be818ff06ca01cba075b81aee7ad06887f54c4241dc53109045dc5cc5d81822179061b45e000bb7c1e3b070ac1e79078f41aa907eec1a2e7eb63c77f63b06c94f901cb7075ac1a2f067f81dfb17676206085d8c186c002e9e079e01e3c06aa01fe4078e81c2a07ee81a2d4091857ea13b63b77ecb83219058e6e1318ec17600084326041b21077941d67764061a1ff40078f01e74078e01aa407f801e36070982d9a07ed8c17718c8641b74c63b04d075f81fb60f50648c3d81a2707ea8963406bf9ea41de2075901c3a06b1403b29d01003d02c8491ce1ce83ae60a01775001eec73d7f6061843b1d0a0116bebfdc7a045af1d358ec120007eb25d298ec1079a41e2d069e41fb7 0x4806ad41f31001c3c0f706bf81eae06bd81f28071f01aa206be83726120107cc41d2f078842829069f07c01fdfcc3725d2010699e5f298e81975ca2b058b82e5cc6016327b9633634652ca0b041aae07ca8007b8448c1c7b073cc1ea507a8c1af1071cc1ef37018ab067c41d7106eb4196c595067b01964290a0c8681064a580eb832805f8c19a2060b020729c2e06fc79c1c6f223001ebe07a881aee0a0b01ea0071c1a81a841c761e822107a071801efe07fac282007ca81b3a7bf6abfeba62907fae982411793603ee325ce81065f0d90dacd9c3b7252011ba06bfa53294a81001e7a071a99e99ec7881c3a07be019e507ae01e7c06ba01cea067a01d6806e90196307a80032e1c4107a841f3707fec1c6307fe471fb0719c6dc1c61071fc1df50748c4901b332019a528032a0c81065dc8064f05e20e994a810698c03ae0d013643600eb3208041af7b3ca52a040071ac1ff30a81b90aa0b10ba06cb4cd65d6982c1328750a051c018e4975a62b041934001cbf066f41d3d069881b391b6074b5ee41a2e007079b81c3e07ab01e7006af01e740ee071981a610a28019b906ce01d2c071d02941829067ec6d01dbe08196717416d070f000ed07194287f066e01b370a41b307fb41cbd066ec1d3b06ddc1936069801d2b067e81828076f4de85d81fe36c3b1d0e0107fe01c70071c81af4)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x106be028210a294e964ca3b061ee58e810700a4a81a40194c9c10730dc9548054bdfbc1a3b075e44f41fa1d8ec97a041f6c0c1b2a067fa6320905ff8282b061001fa485dc63a057632ca0b04191e7fb0a0a00060f4360c8601075a81a68072b059c1b6e07bf81b66073b01af2076801aed07fb0287a077900361cd0106d8e58f28ac154183e0973ba140073c41d7d974ca2b065f29528107fdc9001ff2076f81ca607df01cee075e81e6c06b9c1fac07ef81fe60a1d1084b07e92597282c1965ca2b041a7f521ca0b0549803e9954106da81b200ed743805d3714a8107fc0187aa54210905ce590a8196ca54a040071f04dc1b3e07bb81f72073901d7007989941ce594a81081f6f06bcd9e1010506994000c652504190f431520b05ce588681069840074d01a32071d84c41b3807ba01ab707df81c7a072d81abc072f81d6a078f01fe00a191b064a4e743725ca010dc973805988f4bba97320904182b48371c8601415320a04314c820138031cc84107fa40314c9c1b96ca2b05eebe9884241621ca0b041ae300c6527041f3e00e071a44901b2b07aec1b2307cd41f3f074f41db706aaa5cf28ac1281820069d58f82440219880634749653a05ff6e5b296c184b963a040071881f38074d93cd94f28ac106ae41f35001c600fb06c881eb206be81e2684b973a0497e10076310058ebe98c4241 (cond (Nat.blt j 37) 0x41ab1077a41b01cf51b006edc1f6706ebc1d3506cec1b360a0d428018a907006d0a2001db206ac01de806b074d01b3a073d01bb20dc9838041a6d1ae06ed41f6506eb41d3b078e41b340a0cc1df1839652a042bc2c20ee58a81062a658b286c106bf41af8062901ac1a01f402300bb074dc6b01f7b073bc1bab07ff46f4d146a81bb107d841ba907d9c28aa0a2f46074bc1b300a08c1f71201b3d06cdc36e5d2016bc062981b2884b653a04906ba15d95c0720022d0b8074d06a41f78073b01ba807fe86e8a83ba52a041da906a9c6981bad07cf41f630a2981d2b06cc41dbf0a2e402a5d5c106cac296607888f071a81cc842010a60a706006e841f6b00edb84041b3606cc0406b8d5c55ac36e54a01cb9fa5b040074941ce51a006e9c1f3713c076e41df3b65ca2b041fe4200076841a7f0738c5f81ba507cd41b7d07ebc1b7f07cec1d2306ca41d2b075dc1db75c19fa0c1b7b68a3e5d728ec107f53e071882840075d4328c8601073801b7c07ce14067dc1c3a00a5327041d7d069ec1dfd5003618d01061b81cfe17906e801f3013507ed01aff07eb01f60076901b3a06cb363b2da81539701f15821ed94e8106adff2d94a41001cfa06c802841cba06dd81f323819f10a4e001cc8501007431304010c84010a09c1d75069cc1c2f065a85f8186717206de41f29073fc1d6b076ac1e7d 0x47c81bf907ea41bf30a4954d860a4f01bef0fe0e30a1cc1fb957e974a32b041ba40d87218054e72e7e8ec187b932a040074c87b41bf407e901bec07c881ab84a606dcc286a54321090428750a09c1d7106ddc1de507bdc28710a3fcb1018a653106d886749652a0428a0421530b054c4606e9c2823001ef4201b290ac074b87a41bf007e801be807fe82824075d81de20f50f697ca53a041b14b41b3e965ca3b042826094c54b94c019ac38d001d2b1e606fb41f7d06f941ef106e8c1ba507ffdc9194f282c100c65330419a9077a4a97dc52a04007bb4c87282c1074987841be807de01be007fc81ffc076e82866425970cac100542130418760a0881ffe0a1d01b354e200a6535053edd658ca81061c001d484810e80b97218065f28ca81523524070ec1b7997dc32a05bdc023e0e9073f46e01bbf07dbc1bb707fa41fa906ee4282b1eb074f41b6306eecb07b8c7a41db1077c41fb906cf82867076ec1ab96e0cae82c1069d840690bb57806a9014c842010ab07785a0a1d41fe90e2074b41bb307ed41ca16e58e810ae0619c1ac2bc1b72008e879c1d390e506cfc1cf906edc707e957069cc1db706ad46d01bbb07dac1bb307f941bb507dc42827075841ded06ce828310a39ce068c0b06ec41c0614306c890d4842810e10a1b82fc2cc0073dc1fed078f5bdd94b286c106db81fea001db3)) (cond (Nat.blt j 39) 0x5de1800c651305106ebd7d41eee20210c820197dc53a054a53c0013811d067e819af00aec9a01e780a0985981f818c1ba2076e81be0075e81c380a8a983219048d01c3b07fac1c3507fc44fc286f077841e2d07afc1bba0a1fc28b10a59dc0aa681dab0a0cd52620a88428f106e881a690a3201b84da597286c106ea54cb286c11028bb063b169c3d81c3f06fd5d3714e810ed74280401018f20f80b96438040075c82868076c81bb8076e81f3806ecc28aa0a58060a7c028b6a543219043ac3f43f9ca59468156b06cd90c9442c1651ca0b05d84286206f980075b48a01c2f07efc1e210a1ad4ac2863076b41bb306eb828ad0a4ec6c65d328ec11280f80b9729631a04206f8c4bd5fc6001eb007cc0283e0dc63280594f286c1631ca0b05094c4281001d652200709c1fb7076b41df907aad4bc010c8441065e028b0186a04854895061f41bbe98c8641632ca1b041ae106ee82d00214c981001d601fb070881fb2076a0292e0a1f0282e52a079a0197406da612e58a810690fc40027f22c07fa84a81887075f81d3e1f9070801fb01b506fe81fb606e901df20a4b01d4293f06dfc29630a0e81bf60eb0a1e828720a0b01fe0539528062cc1e6606eb0361cca01065c41b6673e84b652a04306db41e28b65ca3b04283b07f015a55aa1ee54e81074001d7806df81d3806fd819802a60d41 (cond (Nat.blt j 40) 0x1079bc1b6d0a08428270a2b41df50a29c1c6f071b41a633a17e10a2848a88b17d81e77fda6329058b01c646617e1074c000658c287b241ffd077b4f90d26e0a2cee3b71a810a09028aa2ef27c06fbc28ee06added4706af41b677f11019f208df88a46a98fc28a400b2ee27b0a5ec2971071ac1caf0a1f41abfb8eca7a046ac8e0007fe41de906ae9fb81b6406fb0193f06ee0287707fec2821077c4237b2a60779c1c692c5f81eb74eb072cc19e5001ee20a6ac03b259411a52380a1fc1c657fa0a1e5de1e8c1eb1001ff806fa41ce01a87b7071981c6406ed1de1eac2878064a01f2207ac1de4deddec1c382232a30099828a914ba09d41de706fa01eed079ec1e3b0769c1bed076a49881c6516e0a0bc1c6916d22b07fe403b2e001071801c620a1c8193a063f029e20e5185bc26221655fd064f9dd81bb37a10b00029e1077941beb076941c6316b0a1ec28a107bcc1d01ae506eb81a2c0af5fc62953f065bc01d4c881569068e41f2c00b909c41de307a841ef106f90282f16f07ba41e77078dc1deb0768c1be923e0a1e41c61070fc1c6516907fec1ff5070f4286f0a706c06eaca0a794193716a063e43725920106b883865d7286c116a0b206ea82ac7625066d56bc1a200ddd16d54b41d215f806dac5973ca1b054b53d000a1e41d7f23a071841ff1070e41ee507d941bf706fe42873 0x100eca6504a981cf5074941b6b4fc00a81030428bc06e95ed01c6e4e70618a628c86817b407bfc9f81fa1076fc028c40c1081bb64fd64183c5244e8070901ba454006dc01bb606bec1b377a80028360789828380663292b60a6b02a720a4981af7741ca4074809b400a0d41e250a0dc194ca0ad429ab0a88c1835701ca3073fc9b000640600a0d01e243ac0a29029681460a0e8c9cad01e2c3fb304072801c78065e09a403298541078dc1ebb073b41cfd06df8ed41e211b8525081b6c77d06bdde9003252b2078a8283800cb97104998283107884184296500edb8204036e6101071cce9c1973078cc1cf93b1077f46d1484036e5cc1077a81b7a0a1f81c7a068d81eb64ef073a01bb0079f81b7c07bf01d3806bdee7b71e81070fc1c650a68ee7b29e810a0d01baa7e74f1301b2f26d06fe2e5f196c1213e13dc29f107dcc1b6653a621a04054282b0a2dcbf0aa428a7065bc2e5d06012a530197206fd01b61081cf21ba631071e01c767bd0a2a81ea063652766b071a88d4ad400a0bcbe8297d06e94a9c1e7706dd42827077dc29a7241ef5a64ca1b041d300a8a41aef1d2d81b720899031b7002825077d4282d54be0a9429a7077bc297b0a594fe4c06b9cdc002f72a40a698029cc94100a8727052239269072f1ce994a814b50a28c1b20066b018294b8001df80a6808d4d997fc8f93880))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x133307194292e079a8f84ee0f90bfc1bfb072d0fa3f6990a4100d8cbc01c630a5d81e222a7068ac1b02824001fcd88bbc29ef07b0a1bc1e3f0a2fdb68ba4d141f330a9c81aca98ac4ab4aa09ecad81d29074e41df706dfc28f106ee818771032a40a3ad38a5d6986c106ca93d53b41af5066b400a1b41e3d650d0d80bb41df5074dc1bb8432871b041b3f07c0749828ee061d13e41b2d0a2f01bae0a1d01e644fc3ee06ee01e3a1f153e06f8d3ac1b284e04e106cad3981b6d06df41afc065e1ef538899d38c00a1ac286d0a3e428fb07dac28f3072ec1cb90608029330a3b41b3d07ddc1ee306a9023b26745b707a06ac81fa55e20679d7d01fbf5bb064d82ec18fb278072b4be000a1b01cb80a3b01ee207dd81f6a0a4c81b3c072e828f20a1c828f807980fb0182c2752772a466119fbff69946410075102041cae281df40c321cca01060a96981aba001d70075e06f18b01aa30028e707af41c3806ab41a7606ab01d6f075dc2d4ef97e41de1072ac321c8601620069d81af4001bce3c28652b40a3e428f10733362e30a7d81c360a6e5000ca7140460a3aae3b29a81072bcab029290a38c029c40c107be82e1c4201077a4028840c1070a81bf906ff41a5fbc03302bd0a6fc1e2700ca814041eac06ea872b60a0f01e2c0a2b0286406c0a6c81a6407ca81f20075982a3f06c95827327e27a (cond (Nat.blt j 43) 0x164b98824293007c982a7c073e819b6067d02a610728419e0060c076bc6f0072886141be743a062c5acc3070edb8dba4afc0254c941061e80009652305bacba8286d061e1a8000a2c8292c07d902a3d071f41c690618c186b07dd0186c060ada841836073c0186d001f39071f01c750718c1c6818037b3280a8a05c5a5992f5073f028ac073d019b0071ec1ab90a9f02e10801e7a2b12c1cf60a2c01cf8060f554cb80032590810edc6480419ec2ff06bb819b606bb41db2081c6966763866806cd8adc1afc061cc0071e01aed06bb01dab076bc1f350a8e04070fc1b35006521705ca58fa58a8c6c162807eec007c8029340a8d58d4292407be98cc1ab45a506ae17bd8dc700dd0c842a2116a4cf481cf1060d8e0a2a42c41e732ee073d428a52aa101cef073b419e7071d0307bd41fa507ccc1dad00a6513050ac1ae7070fc1ae842c00dc8bfc1e750a7fc5a11350073bc18343090739c2bcbb01cf33f7079c428a32a800ecb82041cec0a29892a90a9b01cea341dc2a72071c4293a079c81c2800eda96041aab070983b65920106fa02932ebfd98a07f65946410a0a81c6b06cc7f6944241070aa612946c1001e7b070bcfb802e3073a8287a073882a6a079b01c690ec964804c88fc59c01cb7070e0fc803672f40a7d04f4600a96510442e00739c2877072fc197b2ed00b97420428829f4 0x42ab8076337072075331074d01d380a3a0bb41d30067068a819ec074c82ab220283c07ef01f6a07ca81cbc23d0f523c1f20ff1f316b068ec19f7071c41ca30729c196c072881aa5072947c97fa5b041d3d081ce50a3dc00c1cae06ca83f81b2987dc53a040069a47c01af687dc52a0406f36a0072a803b033d0a8f46981bc1ac1b83b41eaf32a074c428e12e6060074ac1d2906c067950d41d2d334072c0297907ac41eb30a394187206a06806707495d101c6706106baf27b6968107194cf9c8429720620a1b01f7c068cc1c69362fd9521905eb003ad33a07ac02a3a1a306c06806b074a8186f0670640aab83a8c9c1d2e43207ab028be2e3741d280a388194bc9454293c07cc81f7407f982aa80749819e2068802a6d072b4d06182596886c1060f01ffb071dd018186c6f9071d04965a93b0659698ec16f959b9400689418b90053211041bee00e9ccd02a3417d06606206507490c841d280a2e01d20067e819bc0e407a98af57074881eaa061a4185e0aa88293607f802a671c183a060dc1c722d0b028bc7c025944c12f6965a31b041fea0aa98ba8c341f2a0610a3801ca5070fc193e071f84072981c750053101059c8187eb7c953a041b235f05ef07fa81af7019d98d19bd9a41b3f00e84cb81ea40a8b85dc181c7c1cfe0618db602aa20be2fb074890981ea00a2c8add1073f028b6)) (cond (Nat.blt j 45) 0x45e829a9b8dc96a051b41cea2fd0a3e83dc606400f90dc42a71381dbd0a212107b8ccf81d650a3d4be81d01d3f0a7845d01ce4071f99b429f5974a10b041ee60aa8cb0a3e030a08818760a698197c0b00f506e801e9aa81afec65da1b0428bf00f84db82a6e2c1dba07f074f890628c28f61ff073841c7b0fe07b80cec1d620a3c8bdc1c41d3c0aaf029e86ee071fc297007d9829be16b07b908101cb16fc07db029a40a6882b83cd1a4bf41e0be42926fda3219041d336726e484c651a0403be36b0a9ac8076dc7f01f03ec1ebd338074fc28ef2f406e074e429b3067c8186b0a6ed99c2abb1b4072f829a707dec35f067d6ac0728c1ca506dec283706d86d3218a81062dcbe4bec30a4891b41d30071ccee803bc3690a9a46076d47e81e83e41ebb336074f428ed2f206c074dc29b1061a429b9068b82ab91b2072f029a507ce41c37061070881fb9071d5c91dd01ca174be018b60a484beb727e96c1074b91acee01c7100ee8d9c2a67101db30780f707ae4cd01d3b0a3acbc01a81d350a6dc5a81cba071d01a2c0a6bd18db881caa5ec071cdf00ee4d982a660c1db20770f607ae0ccc1d3a0a3a8bbc1a41d340a6d85a41cb9071cc2ab60a4982e01ce07ef0a6b81866074d829a20a0f81fbe07cb01cbe07582df725a811f312016c6fc072a01ce71028f9003d0edcd902a641ad07ad81cb7 (cond (Nat.blt j 46) 0x1066a402c1efb00b3cd8c028f0a2b4024e07de8020d07ee401cc0a0a0018d00a7657040142929006281de00050aaac0102abf00407ad40102a7c0030a9f401029780030a5e4008dd403f237f073c82a7f07bc429bb12f701deb0b036c075cc29233280a2075b42aef0a88c29e70a684293f201fb907ddc3c41cf9060a0d07efc29b50bf368241cba081cf76c8b86809b5cb49c003f137e0a9f9b077a82bc4b81ef036b075c829223270a1075b029f82019610a6801fb8072e42a221cc07ef829b407bd02f82a01b2c0a3802aec0a7b99e81a7a0a4e99f01f760a79a5d2a4ec12f306890187d075b42aef0aac01cf00a49418b2122c95da2b05cf019c4965da2b05cf6e3b65a817286a200fb0de42a79581de50aa12907bacd981d6d0a3f4c881f01d670a5ec1fb30c1cb40a7f65d2882c1181fb80a6b82e0d842ae60a7c9be01ca90a7a018380aba82afd0a6a029a6108f8c95f888fc03ea3770a9dd40778c2a049c1ee9364075ac28fb32007a0759429fb974a30b04407ed829ac07bb02d82801b240a2b029be061d829e6075982aa9061f86c818a9062a01ce2062ac2afb0a690990c8d9883b2552010678f25768ec100f98dcc2a73401dbf0a412307b94d801d670a3dcbf01d81d610a5d41f6b0a6ec19fa061cc29e3170068e0293307ba42aa6073981ca01760dca16072fc1cb60a19c1f71 0x40102701ef500471a84a510a0401080a5b00101851517620a0400df0749400c80a4b800870a2c40101a01e7c0030671ae9fb4ac100239153a0024043cb30d0635d9586074a80241801d750080aab4034906384a752a0402c606184a753a0402467e129d46810082528c01c807294018706fe80146072880105074b801d7476006154a40283077f802c1f2300b))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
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
        exists_eq_left, v2765, v3294]
      cases h 10 12 13 <;> cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
