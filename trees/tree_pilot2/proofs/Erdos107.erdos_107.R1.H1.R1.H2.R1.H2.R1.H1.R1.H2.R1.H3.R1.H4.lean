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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,false),(292,false)],[(3567,false)],[(3021,true)],[(2765,false),(3294,false)],[(2765,false)],[(1144,false)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004c81d950201004c01950c201003f02ea48201004b019508201004a8195042010028c03fb71c10028403fb71410018803f72d010018003b72d0101e00edcb204007900feda50400ff00edca50400fd00edca10400fb580372e901001c403fb6541001bc03fb64c1003d40372a5c1003cc0372a541003c40372a4c1003bc0372a141003b40372a0c1002d802ea6181002d002ea610100000023c100dcb720400e400dca750400ad00ba9760400e300a98730400be00dca630400a700ba9660400a500ba9640402c02a6194100b00d97630402402a5d941002800361d8c1001f802e1d841001f02c40261d941001e82bc0261d8c10000001fc100fed530400a700dca550400a500dca5304006e00ba95604006c00ba95404006d008765704006b0087655040069008765304007900dca4304006200ba9460403402a6114100b00a984104007700d874104007500c874104007300b874304007100b874104006f06c009874504006d06a009874304006b00876410400690087544040780259500101c00865400406801d9510101800765420406403728cc100000017c100ba936040000000f04021d8d4101700874350403001950d0100a00654320402c037288c10060065426040100195090100000013c1006542204000000af04037284c100000007c1009871304000000bf04021d0541 (cond (Nat.blt j 2) 0x6a61c8241008ec9c261d882410078ffb54824100787fb508241006ea61908241006f7fb684241006effb6442410098772a44241006dffb544241008f772944241006cffb504241006b261904241006bffb4c4241008d7728c42410069a618c4241007a6610c42410069ffb484241008b772884241008ba61c84241005f261884241006fe61084241005803b72e601004f83b72e201004f0372e6201004e83b72de01004e0372e1e01004d83b72da01004d0372dda01004c83b72d201004c0372dd201004b8372d9201006f02ea59201004a8372d5201006e02ea55201007a03b5952010079837195201007903ad952010078836d952010078032995201006f82e995201006f02e195201006e839d95201006e02dd95201003d03b72ce01006882ea60e01003c0372dce01005f82ea5ce01003b0372d8e01005e82ea58e01005e02ea54e01005d82ea50e01006982d950e010069029950e010068821950e01006801d950e01005b02ea60a01002e8372dca01005a02ea5ca01005982ea58a01005902ea54a01005882ea50a01005c82d950a01005c01d950a01004f02ea4ca01005b01950ca01002a0372dc601004d82ea5c601004d02ea54601004c82ea50601005882d950601005801d950601004b02ea4c601004f01950c601004a02ea48601004e019508601004902ea54201004882ea50201 0x403a498754290402f7feda3290402f5fed932904037ea9873290402eca98632904036537a98763290402edfed5329040373dca53290403749875329040327a98432904037337098743290402be98643290403692e1fedca190402bffeda9190402bdfeda519040363dca951904032f36498765190402b7feda4190402b5fed941904036133ea98741904032733c98764190402affed5419040335dca541904033698754190402a9feda3190402a7fed931904032ddca93190402f932e98763190402a1fed5319040327dca5319040328987531904027bfeda219040321edca219040277fed92190402fddca92190402fea98721904026ca9862190402e52fa987621904026dfed52190402f3dca52190402f49875219040267fed42190402a5a9842190402f12ee987421904023c986421904023ffed32190402e5dca32190402e69873219040234986321904027798432190402bd235fedca09040233feda909040231feda50904022ffed95090402b5dca95090402a12b69876509040229fed94090402afdca94090402b32b0a9874090402792ae98764090402a9dca54090401adcba54090401fdfeda3090401fbfed93090402a1dca930904026d2a298763090401f5fed530904027bdca53090401f1fed430904027d27a98743090401edfeda2090401ebfed9209040271dca9209040272)) (cond (Nat.blt j 4) 0x1012bd09ffb729a41012b5097fb7296410108ffb72564101087fb6a56410129ff72a564100ff7fb72164100feffb6996410128772a5964100fdffb619641011f772a1964100fcffb5d9641011e7729d964100fb32e5d964100fabaa5d964100fa36a5d9641010ff721d9641010f72e1d9641010ef6a1d9641010e51bbe61d9641010dd1b3661d9641010d51ab261d9641010cd1a2e61d96410118ceeffb72924100ee7fb72524100edffb6a524100ed7fb71d24100fd50ef72a5d241010fd0e772a1d241010f50eb2e61d241010ed0e3ea61d241010e50db6a61d241010dd0d32a61d24100ff50caa61d924100e97fb69524100e8ffb655241010a772a552410109cdfffb728e4100df7fb724e4100deffb6a4e4100fbd092a61d8e4100ddffb694e4100ff772a54e4100fef72a14e4100db2a6194e4100f94fea61d94e4100db7fb690e4100fcf72a10e4100fdcfd2a61d0e4100d8aa6190e4100eecfc261d90e4100faf72950e4100bbf2e950e4100faa61d50e4100f94cf7fb728a4100ceffb724a4100ce7fb6a4a4100eb4f8b661d8a4100eacf82a61d8a4100ccffb694a4100cc7fb654a4100edf72a54a4100ed772a14a4100c9aa6194a4100dfced261d94a4100c9ffb650a4100eb772a50a4100ec4ebaa61d0a4100bf2a6190a4100dd4eaa61d90a4100bf7fb550a4100e8f72950a41 (cond (Nat.blt j 5) 0x1016bd7921da54ac10179578a1d254ac1014c219254ac1016fa1ce54ac1014b218e54ac1015be10e54ac10168d6e21da50ac10149a19250ac1016d21ce50ac10148a18e50ac1015ed6c21da4cac1016c56ba1d24cac1013f21924cac1016aa1e590a81016a21e550a810169a1e58ca81016921e54ca810168a1e50ca81015adda150a81015a5da14ca81015fdd214ca8101595da10ca81015edd210ca81015e61d2946c1015d261e8c6c1015ca61e886c1014ed5c21da546c1015c55ba1d2546c1012f2192546c1015aa1ce546c1015a21ca546c1012da18a546c1013e610a546c1014b558a1da506c1012c218a506c1014a54fa1da4c6c1014fd4f21d24c6c1014ea1ca4c6c1012a218a4c6c1014854da1da486c1014dd4d21d2486c1014ca1ce486c10128218e486c10138e10e486c1014b21e54c681014aa1e50c681014a21e5886810149a1e548681012edd25486810148a1e4c8681013adda14868101485d21486810139dda108681013f5d20c8681013c8c9950681013853da1da542c1013dd3d21d2542c1013ca1ca542c1012ed3c21da502c1010fa18a502c1012dd3b21da4c2c1010ea18a4c2c1011f610a4c2c1011ee10e482c1010d2186482c1010ca192442c1011d610a442c1012fa1e544281012f21e484281012d0c9950281012c8c5950281012c085950281012c50a7fb72a641 0x6e5b296c1019a25db296c101afe1db296c101af61db256c101bc261ee96c101ae61dae96c101ade1dae56c101aca1aea568101ac1daea568101ac61daa56c1018e7b73e92c1018dfb6be52c1018d7b5fe52c1018cfb6bd52c101afe1fb6528101adf2a3652c101ad7297652c101acf2a7552c101ac72a3552c101abf29b552c101ace1f69928101ac61f71528101abe1f65528101ab5aaa61f292c101aaee1f152c101aa61f2a528101a9e1f29928101a961f25928101a8e1f255281019e2df195281019fd9f261ee92c101989daea5281019ee1ee59281019e61ee55281019b99de1ed95281018f61daa52c1019cd9c261e992c1019c59ba61e952c10199988662995281019919b61e995281018cd9a21da552c10055b600986570400d6d8025d95c1018f199598a1e595281016d7b73e8ec1016cfb6be4ec1018fe1d368ec1018df2a364ec1018d729764ec1018cf2a754ec1018c729754ec1017e9daea4e81017e216ea4e81017d9d2ea4e81017d152ea4e81018b61d294ec1017cd8a21da54ec1018a589a1d254ec1015d219254ec1017b588a1da50ec1018821e590e81017fa1e550e81015b21a550e8101795da150e81017d729764ac1017cf29364ac1013dee9728ac1016ea16ea4a81016e192ea4a81016d952ea4a81016d18eea4a81016d61da94ac1017ae1d294ac10179a61e8cac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x15613af135105010e90e08d8c0fca988050fd0f44cf2bb662810fca8780401b46ea5ee3bc7280feca58043fb29a010feca78043fb2a2010feca9804ed4ef4db402ea1d01000003f05cc8dcd8ac2e9d82010ba7628042e9d8e010ba7648043a4bd48ec8cd1c47a478d184fec68d4cc03654d4100d954505d9466ab0ba542807650842413f90632108059d3650c8641010fb655086410ba54380419084201d9543290764c842410643218040731edcfd9b04072fedbfc9b04072dedcfa9b04072bedbfa9b040729edcf98b040727edbf98b040725edaf98b0407abdcaf98b040721edfcb8a0406ffedfc98a0406fdedfa98a0406fbedfa97a0406f9edfa87a0406f7edcfa6b0406f5edbfa6b0406f3edfcb6a0406ec98fca6a040765c87da6b0406b076387dcb6a04076187dc96a04073fb87ca6b04073d772987ca6b04073b87ca96a0406e3edafd5b0406e1edcfa5b0406bfed9fa5b0406bded8fa5b040766987fa5b0406b9ed6fa5b040121c96fa5b0406b5edaf95b0406b3ed7f95b0406b1edfcb5a0406afedfca5a0400f7c96ed5b0400f5b96ed5b0406ff876ea5b0400f1c96da5b0400efb96da5b0406a0976da5b0406f7876da5b040727ca9d95b040725ca8d95b040723ca7d95b0400e1b97d95b0406ffca6d95b0400bfb96d95b0406e9876d95b04063476dcb5a0406fa987ca5b0400b7 (cond (Nat.blt j 8) 0x1583801870061b9dd9ce1ca1bc1fcdfad4812e91e8980186847200fca9405886e1f296c106100ca655046c45c5c061b7fca6a043fb262011710fb742806df259281281b01b53ee5928cac10fe864804400da655061bb696810716e1036950ca41a54da3b041a368c8424102a5508641da54219043f255201c9eda5a0400a407e0a077576d67143f7ab773259cc00000bc14260fea988041fc83ff00ca955056f94c12f11d91ab2a7b56c16f522d0764ed1bf6fb6e75ccc50a54c68156a0c7802ea10a01008c0fb99f9db9d99db003fb2d010feb87805206106306562e06206432a7b30ba6428042dd90a010790fca8680403f2a08100fea8604f76ffe942190729ba52c10fca6280698b546c1b7eda6a0540feb73805cee18a81781cc84201864a53b050ca546c107643280401fd23927d3bb66b7a210527f649532a053988a1ba8518720928b317c0d007ec8dc9ecee59a5afde8182b94e52276e9341d084201076421804c86542c127a07432180590e54ac10764308042e190e010ba6438050e548281b8eda6a0579699354ac10190a546c1421950b041d9082010762108050a5442812e65ea0fe862804b962d51b061bb65281b8ed96a042e190a0100ae02e1c8201203fa1ca01729510a0401d084011665e0942d51b0400095420049dda942e1c8601168729541a0538c01b600a985505afcd 0x4186f76a22c1bc5d868182a1390618018280be72c7bc7a87a20b772dbb696810b70feb608043fad8e01a9eda5a0402dd808100b7632049890e16b84c84c59d09b82d8185bf999858c02e17fb6ff4ed7f97fd3c89c18687632251b54114818a14c4c8183972507800da951053c04e15c9426013000ca865044b87f42ea18a0165a985421905fc44f087b10c9a59bd5c50d4dac2dd8820101be539c1833765062ac2bda7e74616f763f66d6bb0652108042cc84201267a52d91b06cf294a810002150c41594959d42a50cc02b406c7ee6f24e07ec7f00fdb988047e4183a7351f71a70edc98804037254c17f10a76f11a30a817b1f3060c8036e54c1061c0036615417f11200609dbcdedc18849dcec3b6a62010fc061d2ddb256c100da953055b83fadda0177522b0ba754804025508410f91e953f0f81e700fca7205ed18e82ea14a010ba8538042ea1520100fea76048c21524cac10ba8438055a0ab82ea0ca0134b4a95364ec10fca548042e9502012ac854920b042e94ca0166c985321904ba410c842010ba5218066148424101e9c3f0fde95364ac1666009d5df4183b53776eda5a06dfb696810fe7648042dd50e0152d4e79854329043d83e660c84241009c8036595417af7f84a147d00fa98104036a584107700da956041981f9491bb8c38026d7ab0ba7a37a97daa5ab42d002a59441)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1fa9532906d3218e81236503b6192011c2dd04201416520a05058c8281952a20b0618f68ac17600128d2e402a484c16b0853da2b0721768ac1b4c853a0404243f000a95250402a4c84162e5621fc7b25b65fc1390b1436210a042d884201fa95219042dd0c20122463c3a60ed8548043b002a54d41a95321904194c820142c932a10b0721768ec173eb6c852a0614b686c100f85ad401948401862da1b06a5484241b4c862a042d084201013cdb944a52a52ac03b2a10100742000402e1c8810eb8728043b21ca01642950b0548c4abaff72281b76ed5b043fadca0103550c8641432651b04aecdc42dd90e01a96d54b06df2a5a810105944281416530a05ca5baea4f546c1a94d53b048729431a050c5942c100f800258c8811611687f1729631a06a4f506c14ab729310a0400ff0633adb3ca92a042e1cc201a92d41b05ce48428101300da855049d43b6a1e0100bcdcc53fc186b73b06fb6ca85a0567e0001833060adcbd3f41829060b5f060c439dcc42a48dc18787732351e30e87910b40eda54804491dd018b40b4255b051600eb0ec12c0b266a064a841687e00076524058e695084241128002f09b44ec8a402ec06099ca93e01824060a1a232061cddb88c07801864060b0388032a604122916306776ba85a04e0600b75428041dc02e80a054806089c993d0182006091622e 0x106b0fa4621c05eb062ac18f35f76676adb7ca94a041d41843cffb294a410620661b7060b46e418ea53486c132607d6e60f60d0f848019dce5042810650a3001e01994c9c650c2810b871080403f7064dc1833060dc183b1ac1e2065f9aad99588cfac19fb0638c18b30765218043b6a4e016b1124067c4025948c16a0965a32b04ced01aa061cc6d04f8edc6c888c7983ae1c6014e206092d9728ac1061a7aff69a81fda21090719768ac1c95da2b07aff71a81b7c954a06a550ca411f4fa32109041a7727e8ec165c932a0400a9108e818e267a0054211042dd086010019b50a60757d9ac19230608c6b9b859c58ad6ec4c83b2a62010a300dc984056b54a95d32b06a5750ac150186b4ed066067304beddb296c10b300b764507297b4ac17ec00d321304035084c16c78b7254ca41da9642904fd1ce59068106e0b87318050d9482813f7002dd886010b76418050f0eb0025084c1da954290418b4010bc184193e63d17a066a471850feda95209076a548641543c14da92109052e800669402dd9101064e42e1906011b6174063fc2ea19201066a10a046fc57c2367f06366a6065b18b050c3ac1b59781b1bc09883a4e862a10b0419de840065a909802a548c1629c86da5b0419a4590e15e08c9fb17b18c85bc19d0d9486810b74318059d0ef9ba93210904194c86010b4321806a54c8241) (cond (Nat.blt j 12) 0x106f58380aacab6df699281964a52b0590a942c1643a52b0538402e1cd010e90b8310804c5d08281011e51ec2a02996dc99819f106266d675062e4184197d0634f90e979f6c2e5486010a952180419e36f7665618b403b6a101065b019245418b8062d03b61c601739521a050e5486816650e0064a52d61f650e8107d0a32b94f84b600dc9470401cc408100eb98407710c4241b95c43b054b4014c84c10b73218041d8c86010d2c3550c42413f713f1600002550941da95409059fae57b52c1065dd7bedf2a4e81060f1fa93d42b040065901d90c601390f4046046206f06d62e064d95f832548601066ad7d4187d63106a719520a055f801d0408100975230401d484812a206c00b871204187c009521204193d6b9226066c42ea1c60162c6a20065212052dc29c219486014b8006543005aa42d76a550e414f00054213041c88f52dc50639418a312a009643105925486817bd6750ab237b86ed5b0404315fd064959e5ef57bff6a596414faff6a281da94109043fadc6010094310043e8192a06082a5354ac1a93d52b05c6508281719320a050994c281432650b05fa139848003c5d019290763ff22d2795f1062c418f97230e60659418615f566d6b306195ab42842dc1e01981901e8015080c153219f0eb7418042a82dd082010edc878042a52d4ef4bcc1b8024c84c10690ee0a106a6ea 0x11b77e406caaa55082410ec06b8df851c4032e1d8100754260401d9084113d0c75218042dd48601b74ca3b04032dd5c1326133067f03943a21b046a14ed8ac824a2c01252e523d064b01836b54ca2b043ad50e01272e150a41b85ca2b054f9ce14868100b7634042dd8c6010b7310804c590828100ea803ae15010b8543807afea6281854da2b048fadfb6168100010c8441169329431a0402a50d4101389399006bf9dd02c8ce819a2065a81a6d77a7346f032e5b65b4772a954319043f002550d41954a63b06552a4ec13c3c03fcba418f4065881d0c42012eba953109052903aa59728ac10efeda3109043d84f81d94c601064dc19354ab00fa635043db19768ec137d0edb87806e3725a813630f2b8edc6a043b4aac04b306be8532b066cc193b0e276b2ff0f3a95410906552886c100cb76504aec1d818e60bd0e44a200927e7b1761068a45d07d81e90bdcec4bca00a9545043c4bf040f512053ca9421090419b50adfa9542905cd0da8f99a0329790ac176aca5fe4b07f9084241066c004ab0b84d4a579c2d81cc3e49d911fa0c3b850699402a550c16bc0019ed065ec18e906e63b3fd00cba530404a54a74a10b40a65218042c49c4c1f5662067d0192e839521a0578419fb06c06d5230f30680695250e817a068fd8dc182b7296e5066fc18e14bd67506a2ea0edb718054fa1e94ca81)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x4036e1d014300edb6480445e9065ad2b6ed95a07aff65e81074003c88b81a0590019085815ed0679edb2a56817280678858c695dd019b876206bdc18a03f27604f600ca870045e721b656c11fd06ce01866b4c753a041ab306b953c41a41a7906a94d881aed2bab4ca53a04c00ca8550565c89403b2a4c1193c85d92b049e9add92148681063d87e47ad4caa42c1863a92b047e40064eff6484241c8ed95a0520fec868040066ddcfdd849dadb6a16813fe3fc1edbb29681c7eca5a05f0ec764807aff71e81c76d95b0403afecaf98b04192f335a53d92b05927801bbc19a906d846e8ae5c8cb853a92b043b2a1e01fd9542906553486c11edecafd9b04196c0fec87807217b4ac10365504241064faa1b656c11b0001a7a07116177e3210ff06bd89e42d9486010065214043f02a9ef06c07982ac28c5ccdf82982b52885dd2a131a25e65be0a4068e04c1fc829527b83ee46a00ed87405006a1b43cd06596dd328ac1954ca2b0402dd50010668091673b51b27a217f0eb76480402dd90810ed764804800eb87405db7256810767ced46c83fad9201065c84a86dadbb61681003c41ae87e606ce8ad07ecf7e0001d86d01cd8dc019504011757be7783ab13d06898c5664d4556001809a01d03b44c01ec6841f0bc1eb4590dbc1dc5a05cd6dd6bc1d5c068a41d8efc485ea50ec3b61ce011b6 (cond (Nat.blt j 15) 0x123b1bd0f02e8001aa436197282c1557001b667b417b7b0060e8187c060b003ea554147506f9419ad062bd5bd5d43721ca010dc8708041a617a506643b42c00b864405085942c10b842180510b8431804c863ca2b061b2a4e8186ca53a040190c84100fa9350436326b4420a5321090407fe468060f09e3ea54c241274216530a048a9a86ca32a0407fa464061f8197c0b8632804e006532004c85942c12716293f712d675357009a9c83e94842410dc84380613294a81017884f911b43f01f37e20689818624d41b077a1b106ba8e63653c068a8f41dd9bd14d9ef11d8b30d060c11c818640608926c7a49a49b0014c80c1623621076320804fc08fa9432904686ca94a0618f24ac13f00b8631804980c5948281121017e9255bc97f9017e3c01ea76d6eb77152d7b346d00dc87404371d860176ca95a0519818241a41a513206af802a54841060d58a54bc19fdb86ca5b042e1886015b3009542404690f81fc8b1b923923c5f2fa952090418337b1067d6e5728ac10b95438043721c60106fd03650c6011ba431520b04efc1d8c4201864c92b05b8837218e01019921b24ca810dc8648040064dcdd8284372546010ed76180435d84201076006510005187ea5442410019e906794c070016880365d54116b2418a91ae7772e606f0f923506ac41aa500a9325057d13f16d836dd9201073 0x106d8418e90dc75480457222f03296a075ca93a041ab50b7531806df2a56810018642ac3b77fe5ba2d6e0906ee0d0dc7628043842c0011006188ed418660628a57290e81a432109041b3846b29988006eacd060fcec9fe41c2b1e05bb06aa42b8a9d6d41a01a7b196cc4061fc19e906ecc18af231062e450ac08c8032e727f6f9202f4929c841d8b0af46f0776fd0bc001baa30183e3b17f8070a86fd6e81aa80ad2a65b4067067a1c91a901c82ec18c006ea4b060f4ec199c1bb17f75b100dc9740418b60dc7648042a018ab22d0709c6f16dc1aa50aa2a35b1064069dc03721c81067909061e90b4beea57e8ec12e14fb6f30076216042da55328ec1953ca0b05be01b50854c2c10a546586dc32a05bc8b88063763b4af070fc1c3d06d941b2706bdc1c2506f8818654a362f62d070dc19f35418f739236a5ad43e3c19d18c5c81a794135a5454062841abb3419bd061cd394c87282c1965ca3b06e5728ec11a00dc964804fd09be993e8ec16381ed9728ec106a8592e54a8164b932a04bdb2e7e8ec123d4f665dc32a041aa5001aaa5fe4f2177018ac1afb4a3623063ac1c33070ac1b390679d6841a6d57962106bac02950cc100a64370698c842410b963280402950d41581d94ca01009653104192c337469570061d950c842410b74328051b81a6606988dc4ef51ada88fab25768ec1)) (cond (Nat.blt j 17) 0x10029819372550e4162f072841937101a818b3061b55a55b7ea550e4112163812306f06c901d01c9dc02dd4ca0133d06f001802881a680f0062c01ca006db9bd97541a5888700cb951058ac032a54410c95328050a58bc321cca017c3901af806be81a3a5625660ff0b5fa95409044b1ac5bedbd42c52e806b46f207c069883a9bc0f4001d8c901401b670097533058062b81c7847f78186806bd01af02f7062901c6e1c67720b95328053e0df5200762120485d4c2812610b5060f41a75eb9540905aa9bd02a92cc2aceb1bb93b09fc1a72201a363ff061f0706dc80075068ec38dba484c186306bac187f0b8732804906bb8bc41c686ea06d811e58542eb54c84241dc9540905a99bc02992bc29cea04068c8fec187806db834f1768a96d53b04e801a356b74b406de4028e941a343a42ad01aa41bc1ae5061e41ae96e5068d42f5b8c01d8c8810074326042dd8ca0106ce10eca47100a9503052b81b736b137a964a53b0518325b54ec173f4e8007421205c86542c1217430a042901b62643a50b04186b0da642804fb4183a0018c18753e82bd067fc182f5eb07e0dc873805615ce837254e01321540b06553282c16736bd47c07301e061c0ae0f8c182a5e607906ab17915067e81be4068902b01c3a00321030654c84241345b0037255010d76328043714ca016b3531ca0b0650c84241 (cond (Nat.blt j 18) 0x10678802a50941070d54e7ea4842412a10086421045a213254a813f101ef61b250a8117e003c41ab713f0af070182efd0c84241d43210905da725750ec10a36a2478a95f43b041b675b1001ac2a83b0192006d9018fa065b81cea06fd99065e03064f818b85b05b4062e819600670ef06de1bc832550a013be13306d9c3a4e944d05b14b45e05b405c19760ea065b01a42bc1853bc1c7a06eb12c92801ab006da086a067e1ab581c727b87eaf9321090569dcad0baa17e4ec1a85d93b056fd0a87d41aa5725321a90b0614ea42c176da32a044b4db000e306ce418ed06cf41c3940196f06fb418828418f5065941aa94e80a700a953304ed4193e37c33b7b0391b0cfcfc403254d41dc9530905c072d3fb294e41ca5ed3b07724c4241126064dd2c7b4c842417fa00762100519003b2e581c95d32b054e018bfa96d32b076a590e412677ab06f942e588601060a9ea02d17f0be4ba8cb41a3a2e82f32e600d99390cb03cc006ef930790720b4063a01b2c4b9071901936067b13c42d90ca016e7cb9543904e072a18f11b4d06cc01b2c2ec43c20ce8eb41b220fb216430a050a81aafb6ca54a0550ea42c10ea550c241002b4192f301c84072ac1bad66316e070d7654842411b03ef069a800ab064b4a0700b65328052bc1c3a06db11c9181dd9ea0d915a321764ec16ebb6c854a04fb6152a4ec1 0x4ce0197f73b34193d064d4bf01b2556e0759c1b2f068c5bc5bdd8f46904a01be5060f5f9c7a8a5ab1c6aa19328ac11e15af1a51a714be0182a521ca0b046e03b610e011b884dc52a046d59d4046110ff06f8af801f27ff00c95250654b282c1606f0017e3664a95b643d86ca54a05ffc7ac0072f0197473000c9856041931064a4bc019f106be41b403255141c954329043f499650f28ac1070c01c2e064801ca4071e1ed14fdba250b282c1421ca0b04c9d8b01bb4060886e47903b618e011b986ca42a061b710a81fa4210905bb0076d06bbc18c032595413837254a010dc9548043d83c18d80372590142c2b83a00dc5218041bbe075e01c2400c652704fa14c86f5887282c13ea00762140418710629d7fdfbe487282c185dc92a0403b615012b20ed5438041c6554dc92a0400728c18f12b8557a579419695b30748c19a7064cdaccf817b41ba13e31a67792f41802550dc1fd943290437e57e31741af161b254a810179419655af067a4ff8fb45d0c001c7e4179019645ae06688eecef9dd0bbc18ec073f8acdab81b7c1a1064b97a01be2064e0706fb85c4238625cd01c3e2ab0019635ad068dc1ae51a10dc862804fe418e43fb0a22ee325528186c954a044ed5c84e805bf064fd6a419295e306ef402610c4116b06fa0a065f0ed4ee1db8ba419e2064c803b725411fea508641))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x42b41a6a0dc763804182f07c076c41a3747006af5da41c351a30db7538041c6000a9755059ddaa6df7252810ed7438043b5d4e0174dc92a05d77252814254fc9542109040074982f019fe0ca3218041aa5068fc266a5ef068dc1a3306085fad8e41a2d46646906266f67f2bb2b32b9001d28065d8cf419e077c0ba07806e065f89067b87918e01da806dc01a2c7327384651e5070991a08adff8de4533a061b0186a1fa1fb23686ca52a047ec8ac196f12d061f41a8029509411e7b8ca54a040142d819ea634068a118519019bc77807406a065e81a3a06d891ca57290a810650b00cabea57e92c1073881c40065bc19e763172b1621bd7b70608441fe0651bc001d207bc066e1dd01c01981976065c01aae41e881bfa068d82c8195ed9a371558c01ca8071e01d637b006ab01aa2543ca2b07e950ca414e922c5e264422547d7a60db954804f9199619728ac12fa2ff070e0c800073edab41967070cc03e99541066c8a77c06fd1db81a3006ce0cb1664dc52a04c2259328ac130bf03b590e011a46b100db6530436d90e01b64ca2b045f59d32e7e96c1001cf26a40658019aa00cba4305dcc1beb6f77650db964805dd85d98e1ab0bcd992e3715281306c0d016dc6b6a590ca411ae1732daa4a661001cec07681c068881f81a7a44025d50410075436041d4c8601953ca2b05df801d90d81 (cond (Nat.blt j 21) 0x1075ec3b6dda01b7d754a0402dd91817ba3c1a34078881d240095321041caf077ec1ca10668cb00dc757046065f818ac101c282ef09b656b9ad5afdaec18a454e6a75670018370eb854804db179cd8c0060d4b9d1178b6c543a057940060cda6c1881c71068fc1dab071dc1c7b1725bc2e05ad008532505dc2db214e812f770b9dd7adb210e8100182f799eda9c1ce50c1c731e7075fd1ede8d0cdebc1df7073e42065d45b8af1300182e753071c8799567a6a6073900150c841075f51e5e850c402dd9441072881c7406280553b2f1854a92b05db214e810eb85380418752bb6b0280060a17071b0780f061f01da734e0628106746a07a6068801a22071981a3407681b801ab65a45b976a543a05db150e8133306b98cf04c54d92b041bf52bc67422dfb2968157a03aff71681578b7edc5a04006080866c67877e067e81bf02b7b7ed95a07aff66281574001d7c303b71da0100ca762072a4842410092105041c3d76a852a05db214a817352bdb7ca84a04ab210ea4ac1c84d92b05db210e8101fd9fc83b019a444763e071a1ba19a81db8068f819ea77023b4776a4070f01ae42391aa0dc7538046cc72390699c1835064859e81ae70dc74380440e523074ca92a05d72a52813f542f5263007ef7f17ed0e730197f63966523600a965505b8819e467e2331ae069899d41ae206dc88d018fc 0x402a544c1064e9bc018fe075801cf6625066b9b8658a946c106aa6e3150e81642a51b048a86832951b060e590a815f9c96d54b06cf258a810020c842010b8320804c9d90681327410a05906942c1001d6806a981cea06ce97bf2e548641064adac81929676078842ea1ce01069f01ba8077d01a76da94219041a3d00dc957041d34074b81ce80739371508641069dedf150e815aa1f90eb873805ce5082815aa0076320050cc1be31da855c4a06cf5ce590a81060b909944281dc95109041ca0732951b06a4b546c15e25a100187d46feb9fd5b051b7f55086415700609c0568b7ed96a041be306cce58f54ac156c074a00074cc1b255ba3aa062fc1e3906cd435d50e01622069c01cb407aa10b9200d952104025484c1078c1fa81bbe06ed1bd403b5d5410ed763805db6e568100edb9504edc57eab8da95a055883add8e0100eda95041b255f76ef634001d2806be96bc1a66072a88078a1bb42ac029484c1636079f52f18c56e9bb41ba706c8e55368ac10e7643805dbb65681001e3d0748c1a610729402615041cb95429041e216e606c841c01ca54a8072a5eec1ca736f0789c1b235f1068ec1cfb06806e94be018b95cb5700646b05b7780061804e81b2c0b63218041d6706e0728c7dc19818b70676ab6b77bd4ba06da4019084014b0073d12076b92a9ec91881ab406beb2dd50a41)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1061f14b01d70076c81e22009521104192506bfc1dfb7bd072bc1c230bf06caedf6a1681852a91b041c69076f650f64ac12a152a46c1c85d94b06cf214a815e36695baf943219050caa46c1069b41c6b00f95450418a227d06099db690e810ed7628040076edba81e75061ec1d81ebd7a0181c25738542a0419666fe42b2790b73208041a67326410a05506a42c10018f606ec9df018f4076d81af4074e01ebc06ee030b66e063a6a607ad8187406588291dec2b5a8550aa46c16a306fc40076d01eba06ed9a901e66081bb0063c9de9af818722ac074f80076cc1f294c183d0c1ae7061ac1d3300cba51041aa8001db107c9d7a0186f442b5b819901ba36380054217041aee074c84064e02c11951ad180291eb9e801bb0070c1dbb6168143a53607c9d0a01d333e342677db8dc95a040063c4c07c8d7901dad6bc078fd4c19801b7f6340799c1ae906bac1a002e1cc8126306c075e9bb803adcd0147fecb7659054c578db83fae5964142107a9c1a7f070e7fb2946410b9643807ea59024100eda55041d6f63406584c9d9028106e89bf83acc820150f540076881ef80d76438041aa95b8060fc1d7d6b063406a8436990e0106dc989c1d6c06af003b6dc015b1078eeddb716c1b76d95b06ddb696c1b7da96a041c2906de54881c6506ee4036548c1b76d52b0715354ac1954d52b041a6d 0x41e28127072e9207eb19b42841eaa0728002dd8d81078d4032614410c95438041bab062ec1b71076d4032e54c1063b0f06da9d841e2c0db763804bc0fd818250edb63806db725681b6dc85a041820077e066b606e481a81c74071a8037250c1b6da95a06cf250a814be625942a10b0418284a2075a1a998b51980065a41f2f73806adc1c79985410904199a801c41c64070b7da95a041ce7fa954190519c18240032150e0107891ccc1ea86b7077b96f018e4671658a85d92b04b881ab10636ab001962078881b60076901b2e07b8def41b2c07a981da206cd81daa077b01f2806fd1aa41cb473107af01dfc078801f7800a86550402a6144100ba85405ae59d99b82ea18e01078a1f8e14a506c16340f467c2bc07ac41cbf06fe41a10db721486416a47e2079c2cf1d4a81141c610800818e6001df906cc5fc41e7d06fac1df3078b486e967f673c75d94b059d0fdc0077dc1b2f7ef06cd41d7906c8c1eb87b206c841b31077c5e99eac03b29d010ec763804218ef0fd59c4fd00077d01b2e077b84dc6670b6ec85a040079d81df206cb01be407899b82dfb216816771337a0fd9521905e93b3f6628100192e069f1ad36a1506416a8001dec6fb07a981de6078801bf8065c1eb5eb81cb0a85d94b05aa98e818b7001d742e206af01e680ef00db753041de906eed9c01e77077cf72548641) (cond (Nat.blt j 25) 0x6db2a528107781bb43b5d4a016ea0bf853a91b0419600b375da43a04dc80072981a34b63ca2b058ee94a816f7669073e81d285ff077f00066dcac4799d818f01dff1a61a70019b6073079d9e941f30079c01e6820ac1cfd9f5486502c117772f0085425041934064c90fc1d68072801ebc07c981ea0060d3e50842410a971b801875074ec1937166421a90b06152a42c176da42a041b60622001e6106c079bc1ba70c1f2500ca8530418640a306d001e3f06a079b5df01f27070fc1e676bc2c407bc5c801e37077c5896ddb216c1064b0cadae4f8f6a14864107e0ab6f30019aa078f01e646b920032a1581079a41ba7077ad6601f69060b81ba177806efc18e30c19275f0663077b41867060ed1eddb72168113b0019a70799c1ba5077a54581f67060b01bbd0638418bf141921541901ba1776079841fbd67e13e4d7326072c42c92809dbed97a05e07ae803b6610113d59ea5299a068dd3e18fdc4bd0768db8654b686c142b0019a3411078f41e7700b7633041d66071b819e60eb63080418220608c03add9017fe0909c0065fc1e31130078fc1b7d07784c3818f947835c078e41e7307a8c1fb507ba41ce3fe9521906ddba56c1674648075841cb5071a419e10db6308042d8c42017fc00b6324041eea50c8641632063f6a17e52c14eb065b01ce434183a074801f50c6a42c107b001976 0x41e6d7fa07adc1ee707ba55fc18373ae66c864a52b056b81873b7d864a04183a16306fb6e1bf56c1b96c52b054a3f548424162077906f981db087da62a05886942c1942a50b060e5886815ab5aa008c01e695bd0095423041cb64a04ab6e7001eb90a0d44fc19fd096ec4a88b81e6747f4aa6e600283413e067f002a5504107ea81fae07af41bfb078fc1be907df9fb01f7706fd41bf9073fc1ef107cc41f2528187800d7634046bc0369d8c10d73218053b003b65d0100eda740418b6070c01c2efa94209041fb506a941aa9065a435d8860117137f6bb065d98e818a86b036476607a801ba6b3c952a05cf40073801a38061d40250c9415670019f207ac01eb206fc01e3407f0a1065b01e38b86c85b041fc1fb70758c1be97e007b9428250a09dc00b863205a241e38062f81ba2062881a437214e0100dc876044b8371d4a01072a43e01873144053210804186d853942b041cb72be17e062a52f40075b01c8dec1a2e014f019b51fc078cdc84e840067a01ffc4d207ff8517907aa01be6078a81d41dc1fa807eb81d3a06f801ebc3c1869101ce206de8187ab63ca1b04a06006f0d76318041a2a0019e507fe46d5dada901eb9075a46d81ffb00b6434041c41c82841e7e07a901e280edc85805800dc84305ae5c841fb4068982dc38c1a90ca442c100dca81041966533066d3236a5281))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x47e47dc02e59541cb95109040009543305aab6a50c6410eda958040069b1ed01fb007aa81c7807f9079c1a6807ab01ef61c1ee21818e406992a61486410738c18312b616b066dc1826060bb23b696817b917f1ea061ac3b21ce01061ac1935068bdceb727e96c100186b7af07eac1ea5071cc1fbf1e207a9c1eab07bc50d484281060d41d687f36ad070e9ee5e9c1db617b76e1e6070d81ae45fa07bd818717701e21e70819f673f76d73e1ed1e91a01ea065d81e6a001c3f0748ff550c24173600fd95504186526600287807c8857aa16d16f7390719819e007e99addedc1eec0f006aa92c86ec036549c100da9230403550941766067bc007be01efe0a1d09b41ea2079f81c32781eb4068f01aa67355e56ad6a50b83218041ffb0835b762d63d6bd07394026b07a801feb73507bb01cf2067b0d18007bd5b07ac5c881abf07bec1c3726a7aa0e900dc9550771484241079f4286f068ddcc1a801ff7060a01fb306a8c3f01e79070b41aa16a85e007b941de9309461f54210907550842411a7a96f54b05cb818f47a95370778019be421a50b06592942c187da42a0485d90281061ec007bc4182007af41eed0a19dce508681060f20e50868107afd6dc1bff5b87a206fbc1db91705b4001eee23d079c8286472567507fb36948424107dac1e6d070845883b6dce010fb8738059e96c81c29 (cond (Nat.blt j 28) 0x1c64da3b040063a818f5079d259368ec100192c06ab0283f07dd0187a330067a0187400192b06aac1d2507dcd2c802dd0d0106066a0028b90a2c41f71064a41aa9074a419fd060801ef507cec1d69076e41e670a0f01fa11e67b972042823100743000401d0c401007432004b7019e21aa590c641061b41a7100b742405bb5efdfd02dc84201b3c872a041df2001aa9064841aa306a841f6918186c1d50e882c1063d0f941fe607d0748028b00a2a01d22067f81eea067d81d6007de028ae1e211eec18b46e90758adf655281062e019a3062ec18e6079d659368ac1001aa50a2b428a507d9418fd069f41cfd067c5fd36950c241066e12fa543090550e842c1063b8efc1f2c07dc81d3a0075421041d270a1bc1f2707ca418bb075210805fa0b077a961f2079facf218a8117f962da1b0428bf543ca1b043b71520100dc85104197957c068d419770f8062e889c29c1eff061f546fc76c001a76070e81fff065b95061a419e407c9831af1fa07ca1dcdb85fb828380a0d81c30077a803725441075dc1f237e806bd41af75418b30629079479c7ac7a47a80071b019f007ae069c1c2e006b17f8fb81f256be0a0d41e21075d47881b671e61ea001a7a07ee81eba07ad81eb41cb004321307150c8641a54321905da01a31069ac1a2377b3ea063adf99db01d750718c7bddac1f231f41f61ad 0x10ed64280419e400197306bcc1fbb50ca820a9063fc1de33c8c01fa9001afe4c197206bd01fea06bc81db232906495b369066f81f600768019340799029220a3e81fba075c81a66074a019a873e3e700cb8670419f3079bc1d35077cc1e7f075cc1a6f07cec1a67075ac28a40a3fc1d0c8201063fc1d6c74a4e4964ca3b0419fb4f33700b964280419b2066894cb282c1642ca1b043b610a0163eb8dc64a0613714e810b843280404bd48192f0db6428058e819b46390060779c1fbd065941da52fc063e150b286c106b90d067981aa40a3d028ec067b01cfa065e81d6a07eb01d64068e01f74076d2dcf28ac10db8738057ac197e066982fc19eeb7dc96a04006ba028f00a3a01fa8065801ae0075801a3406b881934074a81fb80a3b81f3007cb01837601db0588063bdaa818f8723076062b8ccd50e886c1060721063ada819fc18aa0a07fa07bf41db1b7c643a06df218e81063c4ce8da03ad90e01063d42062ed8c418f80c1eb201be1bf1be719368ac1001ae1064e51076a4f0a3a428e107e841ab9074e41a2d060c01f2507ca41abb064b41d33075e4286c07ec41d353818ef3bb063b018ab062b3e9508641542a31b05be418a2067cc182f078061fc19bb4ea5908641622063f81eec00a310506d9328ec10eb64280465b47a9062c81eaf06cedbc1bd03adc8201fda321906df190a81)) (cond (Nat.blt j 30) 0x402a54dc1079b91b84065fc2d429b20b954280435d90a0153866c001a81bc1c11ac18b8070a41bf5fa9321904f068b99a99899a0006806b06d68296906e06706906bb41dab079a41ef5469062d81ee1573069a41a2dcbfa98a0419fc6601b200d7651041a6f101de32d994026190410776665737f62c1f41bf0065dcc501bac070b81d41be1b714e8107b5a10793c1c6d30006906ba019710064324041b67067bd4bdaa419336635e30643108049b41c7049dad50a8154dc93a06d5324ec10ed5428041a6e01c5c189b7419f5078f41ee9062a81db963b63d952ca1b041be606f90196d065f07065e41ebc426531a06547282c15b920014c40c106dfc1b7d5b3068863ca1b04c99442815730105019ee075e01e3607b88197c06106dfa19328ec164dc93a0654f286c14260653108041c66931ca0b040081f7c014141aaf0be00cb9550400828b4002441cfe00807dcc0381fbc00d07fc403028a800c0749402c1d2600a0749c0241d28008075d401c1dba006078a40141eb60040a3ac00c28ec002063c8006c881b26065e8292a0a4a01ff207f8828ad076e8196e06bf01afa0a4881d7a075f018be069e01f64069c08067d01af007d881dfc074f8cc4192d063b018d706506bc819fc4ef37806ae802594cc1066ed3f58883b61ca01077a21ed90a810648c2b54cb286c10649593714e81062 (cond (Nat.blt j 31) 0x1068e4187cdc93219041872b74c93b07b68c8241079b01fae00b76400418706a515aa018726e76ab6aa0029a80a70a60ac4a8063d4db4282406eb1b060a419a75ad06fb8186c5e5061b54b41ee6141f26071981c78061ddfda9321904186d932a30b041a6a063fc1faa07da81868061b4186fb4c852a0400a2066d5eb41a9098c42816ee0029c1f02801e2006be84d968d2881ea2077901d3a068e95ad7bd12c207ff81ba64635580608c19a1066cd69c1a01be80700028028c1dc29829528418ee07be46ec1ff16b0b54ca3b041e2256c4bf6a0201a6467867e2ab079881c3c070d01a2c932ca1b041efd942ca1b043b5d0a0174dc93a0568463bb53a367065b01a320db542804036e5501001ec1f81dfb4794e65e85375395610c1c35078ed5f9006894407bdc5001dc1e81c81f4707fa01df606bc01a305e5074c04b01dfa478063941a2c074d854e55e753653856000b7544041c33078e55f0e0688dd32a4e8107bd0371d0a01001ff047a7b4060d15fbe950824106ff5df0006806307506c077077c01aea068a95f54ed78c1ae612657347206bd85282068981d30252fc1c304780668c2e4006b07607506206bd41def06ba41a2953a076cc1efd125471081ded06dd52f81a35299a4e001841cc1a81981d41db2077b81ae8068a15ed5c44901ae45e153923e94c8641070dd5881af3 0x42ea1ca015fe079edacdba5ad05064c0192eda85439076950c6410739c1a82e88da53109045d81d2c06607cd81c36002a3d067e01e755fa07becedc1e3f07e9d50ea46c107d8828f05620b700d9325041ce30c85428054c6a42c100b7624054f05c0180006fe43e01f7106de47e8193d067904e8c953b040649403ea1541064941aba07bd01d8296a108ec6530079b8006fe41bf70f607dbc1b7742f079bc1ab707518193b06788c8c02a1508106488192307bc9db6a5681c8da95a04035d9101536079a54ac00ee0f10f00e700fa984041b71079b428bf064a59f0aaedfea568100fca930403f6a4410fb7608041a3d0a4e41d6767d068f01faf3ea0709c19633fafea16810039039c3843a43a8190193a5e61790a0dc1e6306cf5fbc282f060c9e53172c0a4a4ec1394193207cf41e14c9cafaa550e417b9062a01aa8dcfa98a0419b9064f3fa950e41eda5439041af906c8403b61d810e722a00db757050067c019af0a88c19be078ec1f9ca8507e8c1ef7931a30b0654a8c6c1073bedf254a81138002dc2f42b01e3d063e419300a0942829b54da3b043ad50a013bdc54da3b06db150a81b7c542a04187513207ca01ce8728531a043add8a014e8b85c93b05bcc2e150a01854da3b0400af0b20ae0a20b44f7061d41a744b0063f41f280075420041f2d071b401d0c901071fa5528cac1))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x6a5b50ec10a1a41962004fc4f829fe06de818a7064dddc56fc1f6a070f81dae7af2fb36906bf8da1d841fe0004f84e14e41eb763a1ed06ec42e0297d0a2ac28a70a28c1863062990902c81d5411aa1ba802d94901063dc1faab4c762a041926067065004d44ec1c81bbc07ad0c6ec72206ab002a151c15350b4418d87a428a706eb4183f0a1fc18a20ae0a28c19a20a6b41b5bb018c1a660842108041923073c81d281c196706594ac2a134cac1a84d93b07694c86410ad07ecff64c864107481bff217b4ec16ff004b41cec0093215054b4197a07cbcfad4caa46c132e07d981cfc0a8574004c04a84901c311250fd12d12952b0aa0671819780a4accac1ea90a1d418780a1e4287d07e8c19ab066b019ad2019b7065d55c81ab7063e8196007bb6d31d4a810a6981ae872772606b99ca4457807db83e43066c71d764ec1065a5bb9ca8012307d887069f50c5ba9ca401211220a68c1ae342a066ec1a7c066e01f71004a04ac4943fc1c2c120121065cc292632606eb0296a07a902870061ccfc41b7e060c0287407aa02a6a0a58028fa065901a256b72e607a88900ba8520419a50669819a7064e8c9a14a4c6c19854319041ae106afc1f3f0e20718c1adcfd09c5065fc1c0aa90b01ffffd93109043ad88201c54d93b041a800fa0f8079f508819b3069d01970003dc48c2a62067f41e7a (cond (Nat.blt j 34) 0x1069c001fa06da801f9064f801e606bc401e50619001eb065d401e506dcc01e9069c801e1475007808ac01e646e00794ed401bf06db001e3069ac01bd0ba75380401e0069b001b80fb87280401b6066e001bc068b001bb0698801b50ba75280401b806ae401b063b006ed89001b50ba86180401ac064bc01ab06ca001b77ae006d41962006a03ae1c201006b42ea1c2010069019e00068c1af9006b819750068418e2006b05f401ac067e801a200ecb910401a70619001a600db9840401797a6005e0036e1c010029f20609c0072a403e61441001ca7368001caa2350069002dd94c100688029d9441002a7b136002a7c009764104016a0609401693b2005b402614c41005c802d94d01005c018660058c02e1c901005841962005b57005b1aa80071d8025945c1005a9dbc0169064d0013a00b87020401676ea004fc5a84dcd06bf428af181e730a3ec306fa418b207a942825072cdce550281065c801620a6ec293d0a9fd58c19b0065801c6707a8c2933278097a01cad072d41aeb3680059c5844ec5905941be80a3f82a7e064fd5899fc1fea076db654c864132a07dddcd419f7065d0cf801640a2a828ae2029200a4e82a7c6f100a954704bb41ca9181e7b066e03064f17901c63076cf6a550641005845884bc1e330a4a418a6142973062a8193cca5ed4b041ffc07dc0282c0a5e01db0 0x42f419f70aaec1c41bc032a1c814eb0a4801e01e740a0b01c2c629541a0402ef37700bb8aecb80de402ed3a800bb10d002e772200adcb90186c00af4b9c18ae00af0b9818b500b9c1a3e00accb981ab100b801aba00af4afcb801abf00ac01aea00adc1c7500ad81c7600ad41c7700ad52c802b45e200acf2bf6628100ae81c7a00ae418f300abc1c2900ad8ec802b5a86f95b0402b3c86ed5b0402b10669c02b206a9402af068cc02b0c76da5b0402ae073a402ab060ec02aa061ec02ab0629802aa1b700aa5db6a1681009e01cf6009c8a91fc802a5067b402a4073dc02a306be002a2073dc026db8ca95a04027d86ca95a04027d7e7009e81cf9009ec1cfa009e81cfb009aae5b152c10098d6f00262b85ca3b040260b8c963a04023f96b872a0402624e1009860e550a81008fd2f4023f829641a04023d829631a04023b829531a040238366009801a3c008f4894023d0679800758e152442c1001d63759510a04023a064f80239766008d41a39008d90d944281008d12f802331fd001d3c064b40074ec1ef9008cc1efa008c81efb008cc1efc008c81efd008c41f22008c01f23008bc1f26008ac1ff1007fb2e54ca41008a01ffe001d2b06af002260a1f00074a41a6d007e32e4c8641001d2606ab001f52b5007d32e484241001d2206aac01f706afc01f6069bc01fd0fda9880401fb)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x10afe8287c074f81bbd3c0077302ba94130afe42e9506010aab04df725506410b3068e42aa1072e8f0abadcbc2b03071801afe00b43240488418e306ee42bf22c1d3a0048080ae9429bb0a4bdcb46844a85b46c41ff30b8302b715f83c2bf5072e02aa9341cb20b70a6afe55086412b0074e2df69528176da54a04182f068cc1c2974da63a0470a8ac3ad8caa46c11372340619218ea46c12a50050a9d02a780b10a9d880afb81cb10aa88600a9546042c42ae17250ae068c818b646e060a86e05a5d8c1ae4f9532190479028a00a5d81c231ee06bcc29a20a6904cc1f81cc1b37073b01d3052f2a80a074da53a0429251f8002b42a72102bea072b42a7e9543219042b42b6b0a484286307ef41fb90650670a300da87204186d2a82a0072d006ff1731e70abe429a91bb061802bf94c780282b102aef0a80a40a643400dc76204193b061ea172a528143a006e1bf101bd07ee01f9eac29a21e4079a82af60a698183d0afd8282800dc8700428fb1bd4a90799440d2f2553286c1065072b818f207552501be46d4d1ba07ed41edea0297f1e10abcc6ed29c1e630076326041c38079981e028f8432ca1b041ffd0a68c2b3307dac18332037250e01941ca0b041f216e886ca43a07e90c8641075ed9821b710e81743b618a01001ca407fe3ea50424186c943a041efa6e1002b671610ad8c1fa5 0x1385d1f0f1073c82b2976d0a4e48f87064f029ef064f4192b23f073dc8b41f3d071f800f8401b7f06706e0b0d1d0aba01ac5cde0f00aaf81cf10aca1db07807a81841a41c7d23906cec1f2a07cf0434900fa8520657ea12814e67742382e623b0a7b08f01939064e800f47690ab941ac2c31073b9e073d4292b0659478c6f42b695690640a6d41ee595fb64a042b24065071e41f3807c981bf31ac067645bda0ec069c81cf30f4079f08e40364c8c10af0a7a403fad881779072f419320ad0a2d14e85df72150e41002b200611a87640ab801982c2c073a5906ccc806dec18c2ab20aad81bed1b814306ecc217506de44a02c42a6a00194706de9d8c6dc1882ab50aafc2c2b073a1806ccad3294a81a52d31b043b2952010abf1d071c41f3007bf83b01b736d116748393ea148641da8531905da0ae86c48bc2a70064b48c0192e0180aed5c7c2c25382ab91643c3841a670e80ae858a02aab0aabc02e951010739dc0ba4328041ce00e773b0a10a2bc293d0aedc2c2b00ca54004f94a242bfe41dedde028b6070e4193807488522f17e06dbc3f95420904e069881b2822c006b04d41d660a700dc751045988b829b706c9800e21980aff81ce10aac96542aa4142bfa7777740a2c81934073f803b71d010e0070d02aa71690a6ec2af173506f831f694e8146d31cca810a206c8858829b3002aee) (cond (Nat.blt j 38) 0x1004fc197f068144887887c41dc1be60b20ac842b250b50b1ec1e01d3e0acbc2cc1e41d3813e0adbdecc9cc29a9a8fd95a0572a309fc0292e072c5206458283c06e842ab85580192e94e81205289fcc07e882ab6073c0e34013b07306f882a82b82afd0b10b1dc1d01d3a0acac2bc1d41d3413a0adadebdf381d39e9542190550a4c6c11ab7c49c29e91be072b07ac2ba5077c429290748c19797eb0643208072bfa5681cafd95a04fb6ca84a07fa4c864127900da84507297a4ec1275070c41f78532910b041ce50aaad8a10c681a43d91b040484b81981bb57a21f60ae896881f429ee0a10a40b1a81cc2afe1a907412606ab02af4074b42884b42b3e074b81cb306dc4296407bf81f600750b7640804197debfa87a0419a129c1b11c1f702600fa077906bc3b2a1a01b4ca82a05920842810a09f2bb65681a82d91b042aa100499e06eb402a14cc171e8c28e71ec932d31b0419640aaa9eac04f500ca851041b301c03f2a0411761b9569b6ea85a0403fb20c100fea83041ba8001cd506ea03f41ba40700aafc2ae30b0e41cfc0abb41c41cf60fc7711e506fe5ec803f2a0c17ae0a3b01c6f081ca106cfc18c19252601b407d801ba577a4ec0cbb00073e429ef0e917e001a43e42abe070b7ca54a042ae90f9441ba00b0d5e073e01b41b02abb7ae7ab0a3a41ae60ab06bf81f7d0a6a42b65 0x4a90507f802171061d4d07cd007ef101fbd074bc1fbf074805bc3c42bb90ace4a844cc1fb7086c5c074d5f89e8400a7b83c11069bfea54c6413bb07685eb803c9a41c7737f0ee0ca542805b948f09fc5ac5b41a6c07bbc9aca7eb276241cfc0076426041d2a1c5ac2b340a9d829ea12e0dc85480403214cc1853ca1b048e86a41d2d37c7797ba07fefea4c42413b6075e803254dc1160003987069941ee87e406d941ce3061a4d842a220063760e5069901ee726300a854305f888d81fa007db0cf0de64ca946c100a9323041ba61ea12b0a7902a640ab901ba21381700b49c1ba937674b852a04e901d730accc5882b3106ba4ce000e07be2320b2982b3a16a169075a41d630be0bd0acc02b2c0a206fc41bf5073404b47b4207f7ff7fc0a4e81cbd781c02868073bc1bad0b107d065cc1c2d2ae0ab908881fae12b06fcdfa02801c4ce801680b80723c4b07ec81bc0b3bc2f02fc2ca50ae0ace47902bc5841ae707589ef48c42a331851fc1f41ee5a81be1bb221071a00294c801075a01ef064ba32a04297d0a69cab07ac19b71281241afebfca7a041d31066ec4856b80085902d01b8b1281f7102ec2ca1074f82b350add5ee41801dfd0758c9e41cea07ea401630b306d2849c7d8300ca854043002bae07dc82a7e070842838001a871241f30b1f5ed5c0c1c6007e8c29f7073d58a14c681)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x113107206ac01f33074f001d90c41062cc1933060b8a8950aa901bb407ee129c9c428ea2350ade02cf222b26e2b207d901b3b070b418b5073d07a018b61ea148e028f40aaf81eea87da63a058c6942c1643a51b041a75007fcf0afd9016c0100a3942c6d2bb0edb728049c09e02b34104a81ac1aa907cb01d35060a09f02a7e06eb81fb0075a01fb2074e42b722252682ac0064215041d6467b0adfc806ac07dd9e428ed23306cd00258c801230202bfe1fb0acc02bf22c5a0c0049c1a01aa607ca41d32060949e4c0a9ec1bab07ebc1d360a3848b02b6f061d8888994aa4ae4018c85410064320041be70064317041f684310649c7c02b2e6ad676632951b06df2992810aee82cab1f00a3988b01b2d22aca6ed5b0650a946c11f30a7c82b280094320042be907086a53546c10afd01fe626c264729410a044f400fc741a7b07bf9fe85e45e851a92c1bbe07d80a0b1f02be40aeb82b6a0ad909d4ab0a902aa613e0aa80187e074ac40749d0c50a4ec81f623ac065e613294e81064b037210a01064d028201e6065f4efc1dac7b901fdda201bbb07cec70aeaca842a7d120074dc2b6113b0aa8c2c370f90ca5438045d81a771b70aa83d50c8641074b01936ec8f54b05e983b218e017e60a9ec1ff9064e10c9442c1065dcee41da67b3014081bb507cdc3cc1a7207bd45c82941bee063d86c80 (cond (Nat.blt j 41) 0x10aedc2d31071b02063d018a70a6dc9dc00730a4a02bb606de49e02b78061b02bcb802ae206fc81ff6075f42d30082aac0add88b8282e2fc2bc2b4648988a818c187b2760a6d802f1061ac2b8afc1c82ae106fc41ff5075f029270aed49a0aacbbc1b41b1afc1db10a0b46f8aa000a4982bb40b4b82d2900fda5504927126f0628c1e7d074bc006416a0ab06ba41f6c075d5b063b4ba8196d06f0add018682bc0aaf81bee07fc93841d790a4902bb20aed82d2a2652a82ec301c2c281fb02d40a0c8286c0a0b939002dcc9012030aa9d0189d06e81dad07691aec2bbf068237ca6fd5b049c40061942a0ae41b02abb06fac1fef075d8292126c0aebf25354ec107deadf250a8106dc019800690a3f82ca8074f818620a52b60aae01be807fb01d7333b2bf56c14ad26d075f88c42bb90019c28fc0aeb82d22dc5321906d9314ec10a1070881fa6005321504183d2b10aacc1be307f9c1d6e0ae9c02a58d4106c842bb40a3f81d79643951b041da14aa4a706a946c64d53b07b54c4241fd53209046afadbf56c1264001aa906dd498c013707806ad81f39075881bf907df5c0a8ac193a0ad851060d4aa42aab06eec1fbf4ae2780a3c42c792e72e52a527d272270382e08420153222543b301d7a1a21a7fd53219042b3d142c2b87da93a04d932d51b0428f11e5075ac2cbea64d93b041d2e00b 0x4bf000a71ad0ee06cb01faf076e02c829672b20afd42cef0b5bc18ab2ff2a82eb32f0a2a428a748d989c42e5442010a4e001d440010b7610804bd4bccd84be8bfc3b6dc20187a541a04015040c10764108041c350a2916889d43b61c201101d830a38d1ac19fd06bb41a41d69dc963190428682f2077b02c6e2772ac0a5a02aa607cf81e0006284390bd42a02af70709c282b076c8293d2a80afac18f20b59418b00a7b431029eb07280bd098caac50aecc9d82863182c6d2f11c00628038cbd029c2af607098282a076c4293c2a70afa818f10b5901fe607f8829ecdc9531906e57b4ec10a7a01c7d2f12602a8da96419042baf2720a0fea5b4c6c10b1a0bb1ca58428100187a0bd2ee0a10abc01c200a0901dab0a288287807617c06bec1f7e0769c29362a10af9018eb0b4f8407f8018a9070f429e60b7062af25754ec10a78c1c7834a8c2d77070a818b300b8424049881948c8007e0ae8c18770ba2eb0abb41bfd07ffc1db70a1f4ad49a41cc5e41af807dec1da40a4cc2cbb2a50af842d3b072f82d3906a065f018fc4090b1bc80ed53280403714cc100d953306e354ca8107eac2b7db7c532a04283a07ee9f4ee2e206a0d864280418c9891e000b3061c0b901dc2ae606fd80254c8010b19c1ff7076bc5c41af007dcc323f0a6ec2c3d0af9c2837629531a04af82aae1ae001d02929)) (cond (Nat.blt j 43) 0x11e512606d901fe70ea0b69c297f064d02b390b0b4ba81c690a1b41df43ca901ce010025505010aba1ccddb41ce10ab99e2ec7cadc1982c780a0b802590c813303240b1fdda9d8cab9da001e212306d841fe430a841cbd06380cd0af4c80d909e443660a0b036190e013222f3008732604abdda93942c742b32e80a6907d81f7a008241de90b1ec6fc4801b3e07f849f81cba0aae41865062f4cc43902b330718c2865077f429792e40b09c406580c80282b072e03a47f83b01f737342e70afa41cbc07dad0ca946c172e5ad87da43a0452264e25370a2fc0146077982c78062e83f4cb83842b30071802862077e829762e10b0906f01b3b07ef8adcbe8cf82e8aa02c740af9a592946c1632a51b05ca9cd0bec2826072cc3907e5cbd6a4b8adf258a812220a5f54cc2ac28bb4be009bc6e03e41b3707ee820aac8183e2770bd0a5c8af419fb7310b633f2680a0902822072c5cb400f808b3264e4071e41ffb002c06d83dc1b3507ee01de1062d0ca02ec2b2a070e8283e0779429702bb0aff819250b5e02aba72573f0aae09fcaf8307fe81ff800953140419b8064e02af506f801cb2064e9cd450b70b2ac00b90f50aae0af9c8dbc4ae0296e2b90648f2574c6c14f257b4ec13230af8802a40b1ecad82bf907fd41ff300953160419b3da93109041bba075cc1a2706bdcc5660a1cdca50c281 (cond (Nat.blt j 44) 0x463b10054327042a7d0b2f41b680ac9ddc8237506fdd20709c2de50ac940781efc078d02afe32f0b6d42a7c073b41c7e073801d6e32a26b07b982b24072c01afe0c2cb00b1a81c2a073fc8ff236a5a81072804d969c1ce0075a8f0728c2c23002afe07ac938c9e4069b0095325041e310a1881e30018642e230b1dcd0a19c4325436a54ca410a1801a13881b642bd0052103041c770788c28a70162828640b8802c747693ad0b1c0437e37f0abf02ae20b6f02e282775291c636c076942af40c1cb82e30d74308041cb842b071e09e02c610abdc1eab4bc27201437d37c0b7f82c722028627670abe82dba3ab0b1ba5a8c86810aafc2e25274526103076882af136900a5103041a790afe08fc2e3b0729044b9062d41cb507aa01c340b0f80275060a0af040b0f41bfd06c849d08c81c3a0100a1f028a0077f0182722d0b0f09cc03c2be30b8e02db52730b1b42365074fc1caf4b6072f418b207a942ca106fed5e49980060941cbd0b0e8acc9c41c79071c400b7dc2c6b7600b89ccf8c88336708be42af326707cac1af672f23a2ba069d00302df63775b82a52a43203650b898cf401d0c0810b8881bac0b1a42c653742e20a6b76a544241a95d21b076a58ca410b280ad4adc02590c0107399eadca5dc02ca707bfc1be95ae00ed525048842c2200236b0022fe0022e000232e0018e3337 0x10b2b4da81cb52e72e6071b41ce406d8078c1cbc06cfcfe8ef4b36d072a02cbf2ef075d8a841cf40a5ec29b5dc92109041ce106bad11ceac1df027e0a6c02aa0fd95439041b2f27e2a90b1ef6a19024106d8432ad0abd01eb73772a7853c92b05ccc007b1e0075cc1b2dda85329041b2d073dc1b2e001e4186a061c42cae06684d84ad8ad4dec183107e801cf61beb4ca83a041af7a83d92b0400770760a1fccc82dff0acd41de60c2ae707d941de7f9521090400750740accc1de4061b02ca90738c18250b7ec1aec00a53250430b6b82abe0af90036a55c12714000720710acc01de1061a42ca6073802df806ba40294c8c10a1e4ce81ca52b7070f4aa01ce20b1f4adad32a4e8100a93270440ac8ed31d8e8106da01b672b90b1981cbe073f41b6927b27c3790074317041b30073941b31001b01ac186333507280ac81c380b1f02ca07f63bb06afc1cbc072ec1cfb27927a073841b2f072fc1b3007390006b0aaa4cf4c84ef13120079841bec0acaccf0a0b2a4ae4ae01ebaf954329041abe072b4a989ec1cb5073b41d3f07bd0bbd90e486c107cdc1b29061aca9fb6a486410acb02bb806b944075e01ce8862a91b0420a7849b4ac01aa5002cb8070c96c09f40521a90b04985d3694a81001881843281e380629880aa80ecf2a54ca41774071901932102af93775007c1808078d818a4))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x13ac29e882a8e9c18b03a507484e902dc182d3e10b9a02d720b3f8cb8cb4c9819e73b6076d41d7f072b0bf0bec1fe6076d02b643e022467c0b3881cfa0a4d802e50941065ecf0b9cc296d0639418ea782e90860107cac7e1ba419e91fa06cf290f64ac10a3d6a1364ac10ba431806df290e81738421a06550c424106ecc0062b82ce706fe4f88206ca81aff071fc1aec071bc00b63e14303a2062b42ce6581f270add02b7e0b9802cf432432332207898eb01dab075d41cf007abc2b3a0a4b02b340b4d940b6881f23381cf72030a79028f206ed46141dad0a0b0282a3ba0b2e82da6370078b91c818350eb743804183e010b81cee0a4a82b320b4d02da030efc18ab0b3903add86011c1bae06eac28ef06ec83076a820a0a428273b70b2dc2da336d46f078ac00acc02d3277707be818380b688076fda85429041ef80b68000b5ec60b2a6a1b652c13aa3a50a0882ca6076941ba876c0a38800e80b5e5c841ba663b761a0428e0006310207650c42410b291da0e981da107ff800b5dc29a10a6942c630e400b7614050c6482c100b7310041ba10063100058ecc42816f800288187a0b2cc194d841ef2070ecdd8afc2d908601075d81fa83a9078c01e641e60669428b81bb1e906c842c3a0a5e829ec0bd002842801a4fc82abf063067060c570acfc28a9073bc1df033c061e02e290b2d42cb1 (cond (Nat.blt j 47) 0x10a5c42da942d07707da02dad29f99dd1bb9ef818770adcc00f60b5a08078990b01d81f67060a41cf907aa02bbc0b9f0cc0ce81ce2140321cc8106ef83b71ce0132132c075dacf1d8a810a4f400f207af90a029627e16e9952a41b07217692c10aef000ee0ef06f07d8018e60b7d42cfb3b840a2418f500543250477b00b83b2060ec2e7633433307cd41cba061ec2aec3280c1d7d06cd42d4beedf254e8106ed81c6d0a4f400eb0ec323062f02da20b7e818e30b3f02d7e33a06cfc036a54016ff6e23e10b8942c6706da42c3b0b5fc036509410a77b10777b9b7da53a041c690039c3a018ee0b5f818bf2f00b8981dbe0b3d02cf846206dfc1b303363350b888afc1d220aad02b32061a02c38072d0293e0a5d82dac06dd42bb66ff6fe7af0a0d1ce418a072107dc818720618c2b7c0022018be0671c3007062f42cf20660b49028ac7f9076942bac3290b9b000e50b3d4bb42e233f0076f02db53ae0b3c41f3606df372550a4106cb02e6e33233132a0b7f81e343ba0768c1cb00acb818640b0d02b340ada02dbe062882c7c0b9a818c19e7067bd50ea4ac1542a90b041b3c0a3d81bba06ef01bbb06ef81bbd002db10818b83aa0b3b42cf10610ab3a8060b9bd8c9cc981cad076802b650a29c1801c65067b01d7006c4b607ebc2c310b99c1f819e4063b000e0062dcea42cec0b3c01801f31 0x1170178171004c418c1f7a0af941e6107bf42c41fa2642da33fa68ff570baecdfcdf909c1e26077c02dd8c2010a6a82cb000643000402508541dc94219049141f7a3eb07df150e442c13ff3680a0c908c9c2cf2a0a81638210a049c49c82cf2004a5b43f0b184ffc1f720aef41ef50a907de950e94ac1064cc2bfe0a1f9ebdfdc2e2600d941306a17252c10b3d81bb44ad00495743b7e7342d770b4d4e3f12ca0b0cc1ef13733fb0a5fc294dc81de407db82bb93fd3bb06de41dfa0b6dc1f7611db2952810627f77ab6fb7f306df1f881bb223f65086410b0fc1bb4181bb50048944387e4282d740b4c8b3ee2070b0c0288dbc1de10ae981eee3703f80a5f01f6b0aed8fe8ee01b76077dc2db4078c8f85ec01f7341ed82c36c7eda5a0403b21d010768402d9090106889d07ac9e99bd82dfb7ee7bdc85ed4b04036508c10b2fc00fc078b01b6f367471281d7d0b0c000c2d270af8c1c3e0f2a95d41b041c3547f3e84770b7e01cb90b3a829e64a113533d003e4b07d882bad07b950bc1e41f6a0a9dc2a732ff33d069a81b280a5a418f7364073f01c34075edb8c2f800f83200b8d8a07d842bac42e7ba3b7078a01e01f690b7f82d6a0b4a1e9830ba88d98d94bd0bbc1db77710739022af7eb07f982e7e078a8187a0b0802ef8064a9994a901fe8061cccd8ac42b625800f7241ee33653ed)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x50d81aa007684297506accda8297d12f081e2e073b41cf443b6a41070a7941e2d07d85bfc0202e203fe0a3902dfc6fe0096421041f3f007185a96169065850cc1a7d075f82972073a9a841ab03670a5e84b02d76438073c41e2b10025908c1078a4219086016fa01316710598ff82e270a5dc4a41ea7072a4193e430069e81d7b0a5bc1f3d0a5d4025909813f01bf0a9b1ca51e81d29074ac008292b01140590e2c2b660729c1c7f0b9882e2a43234c5dce4010841c10a6e41ce4202b610b9bd0bc2d6f06eacfe81da3073a02e230b6ec50aaec1d7d3a6078913abfb2952410b4910aaa5b50ac1478068f9ce5886810a99928d1a51d029b00738c1ce000b13f301ca2102b3d42b3f60b6dc2e6b0b6c4036950c11474429b40ad810b080b8f01f2a079b81f603630a6e02a260b4b9aa003b551414e43703a16bd004f090c53c29b20bb88e80207ca01e6c07cf829b60a8901aad0f736200813b1cdd42ee100954170433429b00043212041c7472e064c02d6537c070c81d73072e42ab10a6cc1a6f07088d9801050095415042dfd0b8d41c720b89c010840816fe0020b7dc00b406609c102d603fd0b8901fa20710aee0de41df3004cc1941eff4690b30b5c428f9061981df2060ec20afe42eb93760b6a42d3f47f0a68c1db50f8002c828f8077c42d700afe84cc3e82e3e3fe0b4f84a41df3 0x42cbd1829f33a4065f82ead153cdd902b29062d42cf90acbc2cbf4b04f24700b6cc1f7b076c01cf3073c81f2f00a6425041cf3c96d52b05da81cf6427073d401a4061070093bdcc0ff42f2a073981d3c077b01d6c0afd000601a207006f0bca429b31650c29f30095215041dea074e82bf2075a801a01a106d065e11a81ab4076d429a907ddc2f270b6b41d216b82c40baed1b41d700afc42861077a650e94ac107388b763c94d52b04017e06a17d688065d519c1ab1076c829a606b90ded3881cfe6b50b6a85081e3f075b41db3072e81f72005f05f41a59065d11981ab0076c429a507dcc2f210b6a42dad0afc42cf30ac841cbf07dd01f7d72d6a007dc429ebb64c52b041f756a1229c64d52b05cf82cb12273b046a0019c5e45e81982afc065c518c1aad076b829a207dc040094321041cf96b00a8f401cc84014a20b6902db20a69829fc42a423466073fc7c41d3b73b072e81d600140631764c5cc5dc196e46006aa81dab0a5fc1abd374073dc29a71390a5f41cf807db42da376d07adedf250e81072e0186f0b2b8b464073f41e37963a52b06df258e81191810ac036a59411c2e33da62109040298c941b7ca63a048d02c640b2981e30074cc297e0a9f0fe92901d3501b16e16f16b06a881da30a5dc1f650bbd42af7061cf276992810b1881cbc0629c297c005b4a645b09065902d79) (cond (Nat.blt j 51) 0x4306606907fbc008b466001947c8d747791b834e20adf82cbc0bd8c192c0a6832369928106d9800631c191b0e1069607c04702e2e4a607b8d3891b12ac2882e6cda6421905ce54428107b9019610b6f8ad9094297c77200406141cec00d0060b3c842a0400c2e60003518064cc0102b6a0030bdbc0082f70007452782d9942d42c06ce96e0fbdc9c2e3b0aabdca0008d7a500a3ee00a486f002520076302040202e390080af0aaa80202b82aab0084b60074b30064b30054ee004528004401fbd0043c1fad007302a290060a8880142a2300507342f0060b1cc0182c680070a04801c6c818ee0061b107b840146c01eff0041af07fe000c6b81f7a0024e3001a01e41e019a30b6e023f03ef075e01de73a90a9b8eb40078067066882db7253dd2d11fd28519082829f73a8111dd1882e230c1db4764082de543d43c075e81d69075b41f750b384f8401a91aa0670770760661c9081f7e0a7e034760a7d8e9c84f573642347e4b3066851cc1abd076f829b207e802db6076fc1fa1079adcdc1fa30b4802e2a3bf07de801a9066076065075091d462029f53a61d3d1cd508819a00b6d50d1ced0841e69079a82cff781fa9006a01941d41d019051c29f43a5193cdcd1084197f0bab93d1d942f2e0aca82cfa062d8243373973c42073b0a3e1cf4ed5cfc1c714b273e0068c1cc1d018c40bcb418ab 0x1003093a000c1c4a07ba000c1d9eb800c1c81ff7003710fc0091461001d4635d07a07040406f4c506c682cb00b7d829a6b3ca62a041ff107fc8282507fcc282207b8b21b552c10050f30aea40143c82baa0050f2061639510a04011c241931003201801ee30020b9f402c4243b08801c01d43141adb181841a01bd2c802a591417a63fa3f8006141fbe0060b9066840142e019240040b707ae80102f690040600e607fe00))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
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
