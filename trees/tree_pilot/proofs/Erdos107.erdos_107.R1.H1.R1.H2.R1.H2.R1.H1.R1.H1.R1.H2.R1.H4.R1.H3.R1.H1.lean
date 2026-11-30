import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f403b72d01004e803b2e8c1004e00372e8c1004d80372e841004d403b7250100b00dcb95040240372e44100900eca950401c0372a54100500dca910400e412800cba950400e212600cba9304012500edc8404012200cba7704012000cba650402c0326194101c00d97650406802e5d94101800a97650400b700a87650400b5280261d94100700f9855040140366154100300c985104038000007c100987570400bc00f96550400ba00d96550400b800c96550400b600c96530400a90b400976520400a70b20097650040000003f0402a610810029c03a1d1010029403a1d0810028c0321d1010028402e1d101001fc02e1d081001f402a1d081001ec02a1d00100700c8642040140321900100d00b76400402c1cc021d900100500c85420400c0321500100706d008754004006e00a654204006c064007654404006a062007654204007800cba330404802ea4cc10019c02594dc10019402594d410018c02594cc101600765360405001d94d01017008743604054021d0d0100000023c100ba92504010021d894100000003c10087623040440259494100f0096523040000002f0401d94901004008742604000000cf04021d08810000002fc1006542604000000af04025940c100a009210504020014840c100600521010401000c840c10000001fc10032101040000005f04000013c1 (cond (Nat.blt j 2) 0x1009cc3fb71201009c43b72d201009bc3b729201009b43b725201009ac3b721201009a43b71d201008cc3fa1d201008c43b61d201008bc3f21d201008b43b21d201008ac3ee1d201008a43ae1d2010089c36e1d2010089432e1d2010088c3ea1d201008843aa1d201007fc36a1d201007f42ea1d201008bc3b7192010069c3b619201006942ea19201008a43b715201006b432dd5201006ac2e9d5201006a43a1d52010069c321d5201006942e1d52010068c2a1d5201007a83b195201007a03ad952010079832d9520100790369952010078832995201007802e995201006f83a195201006f036195201006e832195201006e02e195201006d82a195201006d06b031d95201006c86a82dd95201006c06a029d95201006fc3b724e01006f43b720e01006ec3b714e01006943a1d0e010068c321d0e01006842e1d0e01005fc2a1d0e01006805e01d950e01006bc3b714a01005e43a1d0a01005dc321d0a01005d42e1d0a01005cc2a1d0a01005d05b01d950a01005a81d94ca01005b421d0ca01005ac3a1d0601005a4321d06010059c2e1d0601005a05801d950601004f81d94c6010058421d0c601004e81d948601004f421d08601004f84d81d950201004d01d94c201004dc21d0c201004c01d948201004cc21d08201004b01d944201004bc21d042010058403fb7101004fc03fb7081 0x49ff72e4824100d80e932ea4824100dd7e594824100dcf6594824100dc72594824100aa66194824100db6594c824100daf6594424100da72594424100a866194424100d96594c424100dbbfb48424100db3f708424100da8db32e88424100da3fa48424100d9bf648424100d93b648424100d8b7248424100d80bfaea48424100cfb29c8424100cf325c8424100ce89ca61c8424100ce37188424100cdb6988424100cd36588424100ccb2588424100cc08fe6188424100cbbf948424100cb3f548424100cabb548424100ca3f148424100c9b7148424100c93e548424100c8ba548424100c836548424100bfb2548424100bf08ce6148424100be8bbe5948424100be2a108424100bda9d08424100bd25d08424100bca5908424100bc05bfd508424100bb85b79508424100bb05af5508424100ba85a71508424100ba059e5508424100b9bf4c8424100b93b4c8424100b8bf0c8424100b8370c8424100afbe4c8424100af364c8424100aeb24c8424100ae260c8424100ada5cc8424100ad258c8424100acbd4c8424100ac394c8424100abb54c8424100ab314c8424100aaa54c8424100aa03ed50c8424100aa43fb72e0100a9c3fb72a0100a943fb7260100a8c3fb7220100a843b72e201009fc3b72a201009f43b726201009ec3b72de01009e43b729e01009dc3b725e01009d43b725a01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1fed96590404aafec96590404a8fdc96590404a63acdcb965904008ee804a346c4b0cba96590403bbed98659040468feba9390404664aadcba9390404a8dcba6390402e5dcb7639040465da876390404633b8c98763904043c4a0cba95390403b4c98753904046ffd9653904046ded9653904046bdc965390403a3f9865390403a1d98653904037fc98653904036bfeca92904042afeba92904042846cdcba92904046adcba62904042937ec987629040466dcba52904033ddcb95290403fe462cba9529040376c98752904043ecba652904042ffe9652904042dfd9652904042bed96529040429dc9652904042732dcb9652904033ff98652904033dd98652904033bc98652904042cdcba4290403e642acba932904033ec987329040426cba6329040331c98632904033898753290403f3f9653290403f1d9653290403efc96532904032798653290403b43f8dcba9190403e9ed965190402effeca9090403aefeba9090403ac3f0dcba9090403afda876090403ecdcba5090402e3dcb95090403a43e8cba95090403b9fe965090403b7fd965090403b5ed965090403b3dc965090403b12b7cb965090402e9f9865090402e7d9865090402e5c9865090403723b6cba93090403b4cba63090402e7d9853090402e698753090403a1f96530904037fd96530904037dc9653090402b59865309040 0x405ac876a92b04013984a972a04013887a962a04013684a962a04013474a962a0404ee863952b040521753952b0404f3875932b0404e8865932b0405a1437652a040573a9b531a040576876a91b0404e9875921b0404be865921b0404bc863921b0405a0653921b0403fc543921b040571437651a04056f427651a04056d327651a04053fa9b840a040562876a90b04057d721a90b04057b621a90b040579521a90b040577321a90b040575621950b040573421950b040571321950b04047e865930b040562652930b04056b721930b040569621930b040567521930b040474865920b040538653920b040536651920b04053f421760b04053d321760b04053b421750b040539421730b040521437650a0404ff327650a0404fd417650a0404fb317650a0404f952f217650a0404b452d217640a04052b217630a040529217530a040527421650b040525321650b0405233a2421530b040374431520b0403aa415320a0404bbfedba990404b94fdfecba990404b74fbfdcba9904033afeda7690403384f7dcba7690404b6edb87690404b4dcb87690404b2eda87690404b0dca87690404ae4edcba87690404ac421ed987690404aa3fffc987690404a83fddc987690404a63fb3becb987690403befeca95904047dfeba95904047b4bfdcba9590404bdcba87590403f1fd987590404ac) (cond (Nat.blt j 6) 0x101b8a1fb69a81014fadfb29a8101afa1fb29a81014eadfb65a81014ea9fb65a8101ae21fb65a8101ada1fb25a8101ad21fae5a81014cae9f71ac101ac2e1f71ac101ab988e61f71ac101baf2eb65ac1014a32df65ac1014a329f65ac101a9b21f65ac101a92e1f65ac101a8aa1f65ac101afeea325ac1013f9af6e9f25ac1019f2e1f25ac1019eaa1f25ac101aaba5bf96c101aa365bf96c1019beea7f56c101a9325bf56c101a8b65be56c1016a32a7b56c10199eea7b56c1019f325bb56c101a9f2eba56c1019e365ba56c1018feea7716c1019d325b716c1019ff2eb656c1019c325b656c1019bb25b596c1019e72eb652c1018cd9deea7152c1015bae5b152c1019819ceeb21d28101986e3195281018aeea7f4ec101982597e4ec10168661fd4ec1015da61bd4ec10188eea7b4ec101292ddbb4ec1017feea770ec101282ddb70ec1018ca59770ec1018f72eb64ec1011eaddb64ec1018b259764ec1017ceea754ec1015ae61f54ec1018cee9b24ec1017b58c6ea714ec10159661f14ec1018b6e9314ec1011f153258e81017aa1daa4ec1005e21ea58e81005da12a58e81014c219660ec1016f6ea7b4ac1011829db64ac1014ce61f54ac1017ba5974cac1017e6e9b24ac1016cd7deea714ac1013bae5f14ac1014a661f14ac1016b57c6ea70cac1017bee9b0cac1017825970cac1 0x41821ea54e8100e53250769f94ac1781872f69d28123e7cf2e0b4da73a0421cc860173a952a0400fedb880500fedb48054e4cdde07a2f60a05b11b85b73223753e93f172f62d5a9065cbfed8a043df2e365ac100cb744057da196a46c1865a92b06196a4ec1865a90b048c59a18e0aa432d0c60179f4b74b5b4d953a0761ba56c152bb4d863a041d8c8601863a92b040401b14ac37215c3f2dd2010e900c854a4e06a2e60702ba2f20ee2be6ea3793ef33712c0fcb848058f99918b92b002ea1081ed953090612a54e811d8f5d2a54a810ba7438047c8210c86012a34f80a963280765b94ec100bdcf952dc9fb65b952c10a964280404fc2ad6640fecb78043fb2e2010b92af56419700fba72043ee9d20100fba860403ea1d416ee00af8ac8d94eec3e1c62b26c47956d0b87218061ea54a8101de72ffb6a8101ccf6ebfa6c101cc5dd72ebfa6c1019bbb2bf66c101cb7aebf66c101caddbf2ebf66c101ca76ebf26c101c9eebfb668101c96ebf7268101c8dd9f2ebb66c101d99c86ebb7268101d92ebb7228101d872eb662c1015fbadff5ac1015fae9fb5ac101bf321fb5ac101beae1fb5ac1015db6dfa5ac101bdae1fa5ac101cd2e3b71a8101ccaa3b71a8101cc15badfb71a8101cb95ba9fb71a8101cb1bb21fb71a8101baa1fb6da8101ba21fb2da810158b1fb69a810158adfb69a81))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x1077438721a041c82e9cc601c4da73a04c90310c420100e956b42c83b8da83d1894dd81b02a54ca014642b35b22f55a20c87328045b91c42b0cb02ac06f438b5aa0af0eb3670f16226283733a83e64627a05fa0b60feb748045a01cc5999a59841d81dc1e1afdabcc802d8e0b752d52ba86e95b072ffaa281ea6f95b06dfa98a812b00b862180443255a00086324061aa54e8101bac500fdcb6057c01a56802943842b01a9980cf439d7f8ef01b5ad97e0da50e01bcbdc2b42b94901c99d09bcdf87fd6d81d0310c8601074c4d863a040642882f95f447735eb0a92c1cc4f03b82c10fcfa45b8bd1acd3d432dc8601db7e52b040595e8ed81fc2eccdc3857c88dd0c8a84cacdbd680cbccb4a074544f5db1a999e1780b84e2c2b612e58a812032104201417620a05d06a42c1fe962090402e9d0810e50fdb74804057242a38c943f6e12010760b232e0b806b304b95dc4d1d8d7a49e19bcae03210860184ba62a049e8ce212a54a813235b400fcb84042817acea612a4868184b621a052b52a403654941db6e92b045cb23f6da8184ba52a058949d1467d00cf81ac29d598bdccbdc9ced90b0dd05a41a19f1a899b13a99f818418c1881908d4194b9d4f019819c033d56506a0a63220ac5bd2f632e34c6c1f81e01d0b12a3f73b542b37316806713867b2bc66b4e9fe95329059f12f02e9c8601 (cond (Nat.blt j 9) 0x5db82e01a4ecd8c9cf0bafb654824107d83a952a07136a0e81017e9da81f04a57e03f44e4ed44fd9c0f850987ec18dcd3fa54c2410b606b0bb003ec4dce09edd0903c5cc8006c5f77670791265f50fa1363b213c66d3be5fb1b867d14db191230dd168b87e95b05180189cd005f34ab06a1b05f91b60cda9764bf83e04d0ec04e99acef0485f95bfcd981f18e57d5d941dc4919c50bc3b42a42a14d54c42a891fc6a587ba52a04bfdca02fc96b01005f71b47e35f14a90f61323ae1386692f86ef3380a242d6792c6b9aa58ddbf41a17cdd8c1d44899bd96a482810bf4b2313c9ab858d2b323fada815c2a4284bf0be9c9594aa42c1417520a041da12e486810a252e52acb6d92b06d97a4ac167c001817adcec1b43e97a43b84a8e984c1984ec90952857bc2a1d0ad506b0699eedaed9c40321cd016a0875a92b04320c860120183f4a800a65030528c4e12843fae0e01320ee94a8184b953a04bbc3210c601437521a0405bf0e412037c1266373a807e5e54c28ca1a20c8731805ac1ec05ecef08f42c955e07300620ef3fa27b4765f433532d3330c87218043210c20187ba62a042dcb982d50dd886810feb84804c12cc4d963a07fa58ca41016e1ca1a0e75ba72e00fdb95041c403b6e9415b40b90f53710fb62c36537d5ea42447a1b706f1a76f46ea32bfe95209042ea10e0152a0700e0 0x152066a7ba20d00a653304f912fdba539042a9df01d4dcc006206e66516a1a64221ac6e34636b50e512f66172576b133001859905a46950846adaf11899a81b489dbb112216fc6667b61200b14f43372e34fc67a007621004ee8f80dbbb6994241653a90b05d9d8f44d438c0298c94106301c9d8fc1a07f1bdd994889a94591eb41a916617b10e31700fb0ac1a03fc1a66bd47b67512c06049bfdbf40369d9414b23fb5a816ab382bc8653a92b05dbb13594e81d65e92b055e14ea4868173a921a061ee94e8107a003c84ede9018486367c7cdbb891773f317d6b44721236f629a918f07e5ab9399af8b5e2301e90d196a4ca81875a93b053b01d4c8201075321807b64c824136027c2c00ec13577e6c03fae94162f607b1b9ffa994a4116f3eb1756ac46a0fb6eedb8ea6b059ed8cc7c1a952f5ad61d6a46c15b80075210041bc981bf41941b02e90c6014e274031d0c4100ca431041ec18382a1ee8ca8106a336873a92b0431cc8601018904a4594f845ad9f11818a8d1e76ac78785af1bd8fb52f18e838c1e019c3c4d953a04294bc96bd6064141d806224b21271633bf16967a2f56282c794fac38419401d8c40143d6a96c6f9ae5bcd88ddcc2f41b92e58dc6061b56b54eda6529042dc184c5d48281072561c4da63a058ea48681001c188851bf5fc12113d3b91636743e50bb5576ee5fe)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1013896c9a911a725b552c11ed012fd0fc2a5c860100dc65505be08a4a27f7194a4106097f7148241974c52b05fed9e518b71bd52c197c642a04006297f71942415a7222ebfdc9a043faea2010372dd0a41cb7d54b05fc99d00071063e5f85adc5f5ea48d9eb5fb4826a2a42a61b76e1060a55c52889e09d9188b1cf91cee98a8174ba62a04a7efb7d964a04a67466a13b342e990a0142e3592a54281001ade9de8c8c00372584127f6ba2637ba6b04b00a9321807fb64ca412fb060810e48bc9b5da09bc32dd0e017a553f3a247856727a1ad063bc5cdf8c1b44d030edb73804d4c2fc3a9d81656a4907e43bb0019437e51aab74d92b04d5ee0cea40063669661b7d954a048fed950906df650a813bb01f5e93c025484c11a37e87be0094203058ec03650901ed9f54b040691ad4e802e9cc01166fed952904aa5cee94a813ac7b500652050508c72019d7802d2d9764ac172f014dcb650905ced94a810ad0ab3fffed92090421cc42010ae73b621a0400b70780b4310804046c4e253826d7aa3635f61721717ac62a3f3d96f54b045dc016fca7d54b05ea58ac00eca738043b29d20113374a953a044c5dd59ac03b56680cb732806df654e81019bd9ad9a5eed4845b83b45e81c88b1cec198509e941cc9a8b77f338376181e02b40119a05b46a50946bdb811999b81c48adbc152257200ec4a4 0x55c4db8da01c12e018a1061dc197d061f4186753006f6e124a89f078061e41908d41858294c818bb00ec98405ea0e42f23f7cf8ceec1843b2a120106819ae436d3e93e0bebfdcaa040c87d52b049ebfdc8a05e9c00f206952927b56a06180d856b018706ba61d52d367063f4187a068061db7254c241070061c5000fecb4054a464275cecc197422c608dceed90616204af3634f900fd95504cb89bbaff262810eba84805e853c2e1f14ac140052a062b4197306307100ec974043b1d0e011edd314ac10eb7438049e3aff71e8100fd655071d354ac16a60018b17390bc4f4015f023f90608174e506e00384c539060bccc15ec183f6a91d84f85f14a04ea20e903fae92011538eebb26281baed98a042a1c86013243b06a1002f14d0182a32b576060e9a900314c94118290c860137d064f87db7258ca412203a400ba840045a018e306180e5e847732d778103eea12016792f4548b49b88b004f652e06091799bd91fc51fe013d02d53d55bc184a3ec775313b08f97951d1752d0608c0354c941c97d52b04dc96d53b04eec7e8dec89d1ec7e42d0c86011bd37c1f30ecb848045812b6e3b65e8172f973d52b06d325ce81002b13acb060b018b7566060d37254824100dc9630538418282ff0a97438045974d52b0725b54ac13b41edbaed97a0400a5667fed520907b5bf56c12e82361e81e9) (cond (Nat.blt j 13) 0x13750e84318047bc6a81a43b6e12010e8410805994bd212d94e81b84c21b07a3f6da81b65dc2b05bbc00747e062e061b818766280658892f77e6065e448c3c0bcc3dcda6a3ae5a810eb9638041c419a00628818387f40609b658c8241c974309043a10c2015b957ae8fba6a045f01e97e18ea12994e810019714c031949c106b7b75eb2ee063fc3bc29003fae9015650668818a0060d9ff03fa9d2015f15b33243380e46f77291f0062fdacd0d919188c186ba8feb6a04b177634005320304600a743104290c42010a73208046998902a1cc601004e818b43fda4b653a0714f486c1b65ed2b05adc0005321104cb54c68176200dc53704068af5e98193f390bc18ba067e9ab030be073535061c018260764695a44f7678062801e0fccfd42a1cca0107847c0187a442d5b8064f45533061e9fb01d001d908014ee964c52b059819983ae59201060dc2e0bb02dc051e816d018ea0638018f07a42b70edba880450076212053a5ae9b998f03ae9ca010eb962804c9c2c40061cd598d3a03cac9b00a984004193300c65230418ad067b5de5088186777f7a90a70e8721804ffcba490ad0af0a5fdc653907f714424107a009742604187b061bc0314c541437984c53b04999ced3a371bd4ec194c632a040061a14f0031509412f80eb9748058b0dd4280998187a4e1003e419245225346295b3 0x134a12b067a818a6064d83254ca01661fed95390441850079418a3068951b3b67d4ec1edaf98b043b69d201a7d952a069f64ca811a053d01bd58ec1963064b5bf6d3214e810b43208044b55d9ff49ed1e00348061f0fb418e6062c019fc060f0dad7f97c5bc8d955ec3fb2d2012e1338a7c852a046d4000dc8550418a00689000c18a3003065f0018fa00141830004065ec032e58c10020668c05bb066f419bb0b8065b8182433b065917f83b6e620107e541937064b41a7777777f775729132061dcdd0dc9ecc19e70639c03a9d1814f50ea4218043a90c60128ba19e095af067b018680eba748041acda8ea818b50edba480692e54a81a4b863a076e7f16c1b86dc5b07abf6e281001cca06489db0186c7a8066c449cda419ba1019af7740ac06588193832f07a0b83f127f002adfdc193f066c01c8906485dac498e983b661201061a9e98d9c19b80e84218066130cac1060a819ab7700ed95280418b57e17ad7ab063b61254ca81d95fc3b057ed0b8187fe8fd96a040066b028c1939064bdfbdfd418ad068bc1a2d47e63d009752705cd818a472c19eb8018c84417a732c631a0403718d4133c336061941d018335aa87a932a041b108c007d7e9637061dc187d061fc1a277316e757c5e35fd064cdf9419292b128ce8cd0cc819ab0639c18ad0618dffc1831060a489189579d6a3a3f71a81)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x41e81ec1d818ea43b064d01a6a0a016c063f81abe066a0e5e916e330199b18fd3f4ecdfb0307010e9e9f254a81224001d01e01e41abc06698c5e716c113edfb1fa8f06ab0197648d914dc196653f1786018e8439064c81a6807e16a37914eec9fd5b047bafec8a040071076072225301aa9065ccf3615340658c1ab953c1755419a3063950d8192f069941ecec85a0ed18f018a5430b4c953a04ab4c963a0418b300dc9530721bb56c1009632504781f915e721b54ac10a8621804006906e101aa1065ac733952c064ec1ab153416d062f50b81927068f41cceab72194241732b4c863a04ea8187b001ac7e81987062e90ac1924068e81c0e9c18b8069e99d802194cc167313cc85d93b0564c65d85772fe5b7001a07dc18c18b7428064841aab065fc1abf7735622439c1a3706d062d47060dc18334b247c13a558b96a7d963a047060c06d82a18ca0106ad915b42fb0019f80651f47818018b4425063f81aa8065f01abc770064c94acd068d01a818b2063a0c6561371c1ab55737281b4fed9309051493a75d93b04be16ddce819601c0254c941529f654e811600ba7328054e80067c9f6818ae068b8190ffc18f8064b01aa25250638861d3404c4032195415ac2f3100214c9413c4f16d418280c863280470019ee6d61ea062a81a2a0603fb063d01928069f948418be00c875504026148c1 (cond (Nat.blt j 16) 0x163a1203ea002274665002068b400818e40040e24a8003673002069a400bf0b80ba26e06ab819ac064b8192c0e447f065e01941906c48dc906cd018620618018385f57ea5a5069b01f02b02b41f421be5b90a007f062c819bc7b61d8cc19323740c5002f82dc9b42e4192d06ab438c18c6c019085f407b064ac1837069ac2ac2b01f0183f3fc063b4fe82d51f81977141931ed8f95b0403721441a7d852a042b4dc01fd8bc19b87b2002d89a42e82d4192906aa42fcfd91e819730607c6b08c913f8063a41bc1a0198c14cf86117c01dd3f88b1fce19764ec1863d92b0419b53a3062ac00b70b20b0266064981aa60bc3f3477065c1d706a48bce3f5063989fedba8904ce83b6dd2010648819a2067895e5c887f42893e428c1cc67ee2340093213056897b09e96a9ce419bd0c1d8c42012365a3068002b57f94c6482c12f9071002c02ac8fc2a418ff069fc2d551a2470065a419bd5741f8063f5bf41f41f81b819330dba748055227ba8d95b042a148601008752705fbcd84021949417f87ae3e7c86d95b041a7d063ecfa018af062e59c002e9d101065d94a619764ac1c65d92b069d764ac12e4063e49d08066be93194e81b4c653a06df194e810fe062d08942dcc860143a0ca7318069cf64ac1008b93edc90994183e06193b63e4ec1a7d832a04007c0818eb43c064d41a2b6eb7f9066a40 0x419e428dd0b94013c2f107e0a407a66015ca3fb6a5641241a3e84b432a048fc5f9a8019334fc3f61801392ee13f0a107763d00eda9505c90727d0da65380419ec87a653a041bd3c0193b520066f42e1cca010b8731804dad9e88e588018bd060dcaf002e81335dee03feda929041acbd019e3001a26069a0b984dc4cc1e41b66064a88d9ee13d43d80254c84155606cfc1b63066341ba96706280054301042d4c4201069a432d0c2010eb4308058c6482c100b743304fc9b4e64a04b44ac064bf7194ca412770664f353d00dc9330419bd068cc19af57a2f284a631a0505d4c2810b8410804006806c1252b91237ab4e8693880194c941062b018242e5268843a92b0419b7743a92b052ec4b03d41926baed96a06e329d2812a40b84318041fccf000678019f2064067f848c194ac802d50c4106cc402e54c4106ca8f9819b4066e002d94c4100b7633041b2c06da40150c8410b53208042d4c860174b532a0612d4ca810cb4328043ad0ca0106dcc032e110100eb7440403ae1101060892e56f419762b92e143b63e5ac1064bc83f86662e166800963030418767e64774b10b016e3b69a810eda84804884a652a04027e0e9edaf96b046065e4a9403c39c9f01afa062d849e1e98ca81062ac18ad00ba63304197aa65d93b0519bfb6a4241edaf93b057ba1f68ca810080659caa93e1edc18a5)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x46a83bc6bc3c4cf82fd5b5d573068c0c2a82cdd4183006ae1ea91e81ba04337754e70ecb748041b6600ca842041ba22660073212044ad19d2c04aadf258e8133f658ca41fed5329052d55ec3fb1920143e4ad953d21b041924062d81ab4c65ed2b0400e70689b6a1d4e41060d5589b901a85a87d93b041972065901aa0061d9bdd29c6f6a1f4cac15b2064e400e31a1069069f99182a4188a802ac19705650c2c41832a87d53b05b801980067069f0427e065c17b4197200843240612a4ca814706a9060d0017c0be501901aa506f9972d580197b060adebdcf18c0a4266360750cb843804253152f2ba42406c67d43d3b9462002f0ca45d42e15065e5eb4db1ce81b327602fe0638c18f74b206a9d1e018794a6141aa5069851bdbd93f3729d0a412f9dca652904c841a2773a621a05eb000b816f0b417162a0703b43202f9dca752907729cca4136d3bc002cc2d4c8828d1914c49cdce52ac00b4068f419f3638063d440a2530da875290418702f3da87329057001a3a63506ec9eb019f006ce8606ea018ac061a818a263b1599610e886c16aa0b84308050dd4428100bb81a02ed0f800ac068d58c018ed067ac1b3537b0633a20670058c1b6c2f81690ab441bb33120a172f5fd2a8007643204afeda65904662d00743210590ea4ac1063a0dbc029949413366663a242bcbda64a041962527 0x1169062068b038079c9a329b656c1b4ca63a04ecdbf58caa42c11777a000dca7306d329ce817be0e11cfa82fc02e1cd010683b7731a90b056c0192f0b83108041ab816f83c621a041b216f8065b71b694a8168012e1ec3a112a0bb0b506efc4f81af706ef45c505cc82810e747d064a85ac1afe6f5065a9562df694e81004bc4b87a84ac7a44c04c4df81be00634e000ca844051c80329d00106f881a2222b139068901a3e542c02dbfb6a46410ac7b25a85a64419fb74efa1cea46c14a1213bca06be12bc1a7e181af41680b016565c732a04029948c10648bfb694a413a7c7da53a0401e0128375181a673aa0af08eb0e881865069c43e401271bf374147fc3f5bac19a41200fe0f20ff0688001be373126101a653a8007321005cdc19b606b803d43f801211221bd0fe1bc124371123283e9b981bb346612e4b32200a57a857e1c19f10a2feda93905506ef81a384e6064e81b77200372944187da52a06d3294e81067e40294c9410ea06ae81a704a2006d83f43f8dac1a2307f7a207c0f40a547d572069cd2812881ae972a6e04e04384e1b7da52a041934edaf95b0400f80f90fb1b93682b2349c83a419ded15dd5f5dfd3c554a42c1a861ae2059803b65981fed63290403658c4196ed93a0400f606db1381dc1fe4186f06badc8bf65482414b74b8003fb212011a64f5b4c873a0400ee) (cond (Nat.blt j 20) 0x16418ee4b05bd5b10e1073070b0195aec1b666fb068aa1298ca8187d632a0403718dc1067edbb002a481013bca65d92b041aeb0649ee9b64ec16eb417630a047dc4c1dba12988681005e02e01a81c2371ac81a7900fba84041ab800d963505ae818b70819f7067b42e999801773fb5203f900963230418a9005cc5d01a762c1a740ae6b10d3dc1aea005c85c0f845cc1bff069d4a062fd2856881bfd581a73064071941b3b06cbc6bc9f41a254fd186b02ed85b2062f435b606fa82b019610ad6b0b8fec6a053d41ae800efcebc03b6494117f064f85f698f486c1005acef01b6406ce8025480c1066a41be4456c123aba63d92b04016a16c1680aa712d01bf5393f48069b403aea101069c01aaa06fd9afdb8c196c73b07194021d4941063c4ab801d4848167d3eb065c019aa06691ded7956fc4e32fb6a2812c1e56f01a353cc0c18b34755a2065b76994c2413bd06c893c019f801c90eec306c841e419f7004fcec87f458459428c1bee1c1bf016f55ea44ed80e30682d3d92b41a3230352772306000a73250580e8007ecec058818424e6701ab4005887e84f0584ebc1bed16c065068bd206fac40e04f30606761380e90698c1afd067cd3ad3b06d4300dc865055ac1b7a06ad81a3a4e306cb1c8c1978061066004f04e87e0580eb44d9e674401be900b8432042f53c01afa067c13a01bea 0x11e306ea87941c6e06898d381b19841ae607b071c0462717e4f206ccbaff6a281fda653904006e9d0bc1c6b0688ca2c4802c8291be81b210c6dd857b67f4ec106b068d8006e946f09e90b47071a41a212090738418bb283f82c0289be01f01cbf06bfc1ba306cb41b2b186b1ec802a4c0010640eda308045c803728dc106372b721ca6d92b041a37066d4fe5594199db018f3063dd416e16a001ba01bb1b6428071903101dc1c7a481b280f90ab07d6f306be81b7e065888d90f5f681a62065065f943f8066c9ecddac5b9316f16916d001b7f06cdc6d81c63067ec015084410b84218043d8307f7d8b801b506cd06cc1b15e43d429d3fc1c6007956807306ae01b41c62064893917c4190318029d8d4107d758b001b50f30a506e821e994a8116a7a81a9005321204193a068c83d401ac1b01b23ff06e070f41ab3068063f52fd7b01c3b76c1bc06bc41b750f00a272a070c866e66ae6aa064e418e57a07a4849320a05cc7fb4c824147900dc323069974cac116206bed46fc006ac6b4fe819ee069070e01aae063063e12e979c3ac1f41c3606f6e506bb01b70518a57bc03b6a10106a94a5355818e7da6532904196e071a81af80eda5480418e10cf9c19a17a273a13d0753108044f44dc4ec01a4078a53d92b042a329764ac174a521a06129486812301381e3072006845f8fc1f070b81aa4))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x54b03897ac187b12b567007f04f03b81ca706e9cd7a20b84328041afe0b3095956b82c81aae5bf06ee01a404691f713a0ec071f01971062e5ab9f98bb04c84f9c8801f7072901bb0281bf0074c3699442417b006377213806ef42b02b9588036548010bd065bb72994241ca6d52b05ef5ffc1f46ac01f60076322055f85e41aa67bf569065a804610c1cf706edc1c7d431067ac025880c153d5321a7001bb71ee1f206bcc1af7071ec1c7d073cc1a33063b5a6c4c02b83882d168ca0738c1be306ee4bec4e4822d0b61d9b82ac20cdc13fd8818b18d08a828401ef06ed87b47c01c7a068c99684bc3842cc92fa13806bc829c1c7c218bc1b664fe5730638001ef43d0e6062f7fb294a415710f006d914ea482811bbb8ed96a050a81c001ea1e806ec50e44071d41a2d51512a0889c2f02b8bd44cc1bb3073b418e757d06bb42881c770718818ef1245b8066e53e41e18a96d8006ec079c7a90e01c74068b13504a42ec2b432f413206bb01af006ae018bc56d06d815aae3b29a81061b83d57809f4006eb87a41c72068a91482941aee071d04081c0566506ad82898f43e801e21e606eb47a01c71068a50444982e01c680739c1ae907e071cc7c81b2706eadbf1b90196f063edaf9ed9ee9da12c45f01ba124c8681069881a3e735681b34007907941ae707c071c58806cd3cc1b3b061dd5a40 (cond (Nat.blt j 23) 0x5bb41b28065f002e90c81063a16c818fd1ac581c352d281981ab10a1898196d6346a81b106edc18ff064f43a4300ecb720518c02682642ff1a61387e0069bc018c84c10689019387b9073f002dd0c810ecb6480772d94a4156010d89df019a33694e806283729d4e41070f92add298868100be08f4be81d341a22d6e87e52a46ac6b13e159c02fe23a4ad00edb7205b841afc064c01cb56fd6b96a16b36b133b46547c068d81b7606eb2dd764ec100932030548d96a4868143a921a052f81c344b551a920a041c2100a53150612e94e8108431080418612650cb7318052880465069c01a2c072ad9dc0073d48c88c05c8491eb01cbf072f41bf706cd418c3c0c0f60076412043a41bfe00d962105da80359490118037299c100dc657041a6477570353c6710729658f54ac1069a41a3f5766e0008adc06fe01b2e0e3145ac3f57e418a9068895d50f406660eda648054e018fa5f764a921a0419ff0089c8a089459c3e41a6c7a10e5601bf406ca82fc1b2e072d0a2c3884e99f41af62198c7d81914d803add08100eb746041b7c073e01be2062e018a3065c83ad0860116856e7e8b4ca52a050068f01a60863a52b0772be56c127637e23801106fb41b61141c0193d081cf15ab007fc7f44fc3c5de403658941072ac2f01b25a84d92b042e04c19cc1aec387b81bf406c802d42cc50e3 0x12a64f435ca41b64065e0a071c98a41bf6393901a7c6ed37906df802a60759cd90a841c6d241c7131ca01b631e4176064917b8197f3419774a31fd6f806fcc19397ba00dba67044a2d9364ec111d2e98e8174b953a0551317d9e1e009eca84cfd3b8721c8c1b3e6f306fb84071b04916537071a01c72177065e019727f347e067b9becdf57a0186157d6f50eb7408046c59d92f5d2a482815650b232b0682ac069009e0cf06f05b8472006cec18fc5e6067ac56f837a061801ab95ed73c009dccec6ec5b436ff06ce819301bf067a846f7379061841afc84ba32a05df00074f09e41d26070f81b7c0aa13707306f068069131071981c16a01f819c3a5891fe41d6a00192733800da96004306cd9bec1bb80a806607c0719039d8881ab8753852b041d67013909dccd418fb66d1b51677ef078073b4192a063d5eac6e56fc1ab207188298197a6f9310d58cd9843101d2c416913065a998d400eba64041bbb00192262a5fe0fe06bd002742733324e1270073a86c859018f25bc06abc1c3f065dc18f866a0a36f663063e432662065957d81be3068c4a06694b0649dea1f99fb01a7b38506f846edad03b298e0106fe01bae06da802a58c0156e0fce8fcb6a051066c0e36f00ca4cad6c81cad0658cd43a621a04e070e01c6a74b653a05d2e58e81066b0dc818a900ca92e49a06a84f002a108c1)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x4ea8bb0e94d07294e9cba01d7776e06ea4197f060813981a3962e6e26a80ecb7280402e9c881062a10d1cc1c801a7b068a419abdcb65390419212aa6b3072d9d290ca8172874b962a05d2a4ca8174b652a0772994e4106bac1c01c31075005076fc018b802ea10a010040779800c1d76008642604037b2bd52a1fb1ad06406373f06de819ae065c1cc5cbdfc47fc1c2a0610c03658d014e26b27221ed06fdd116653600de54a07e46ac185cf41b78064e588c189cbc24071ec4f16b100de0ae8ad0dcc181cf01b77065b5fb9e6630689c185cd0ed9cb1884187a0709dcb81bf1066ac1da500a6535054cc5f858d4f418f506fd01f01cb46ed2e374b621a06d9764ec15f906ff9d2a486815a10779d000ad4dccabd489b73706dc9c727070898072806ac19ac0669818274b206889cbcec57f018755b17291f31a5060b41ca640a2bf1e600cb7420418f46aa0fec74805bac6a834f00e10e607c1a207d07e317620a0402b136f2ab181d660edb64804ae9673206db419fd5dc881bfd4c1c7b5785019a1060892b5ca8eb17dc18705ac72406f9edd764ac14e83ad87b653a041e189d596dcf64ac107800aacda8a981c73071f5272e06da536fe06fe4f071dc68819a3065f58b81bfb06ffd2a418ee74ba53a05e0be52806815391aff23b6da8106e8403fb21013a3063a4b8403b2d90106fac0365 0x13bf077cd935bf08dcc2e741ea01be36e277a075f01ab70679c193e6f0073ccfcc1da976e766fec9539041883073c1d2994a8106cfd5b0da43899dc19360019c1cbc3e12ff3ba24b90d7a506f80a6f96bf588d1ddc19e46ed06ad0193b3f007699d8c1801c70067d819ba077b81e2206ca9d698868111aac6b169909c21d442010bf064f41ae6569073f1d29946810018cbec1cb83bd74ee1219bd48c052e025e841bbc773077f81b2646367206185aec19e06e906ac019373ec07689cfdc071b019b4767073b01823077a81ba606df81b7474a632a07b27f4ec1565a7c932a0403b93826f122c068e8ac5dbc4a81bb877d0159cee0197e08ac04a5df01bb7067addb15d01c67015981cb23b72f974197d30ae8377b06ed81a6676d062d432dd0a01063d0f95da81d7b07194501b076801cac070d8580010c8481064b81e2d06a8c1ae1427531a0402ee2f456107784df019781cbf81dbf0698419a7768569060a05575072fc336f2e0063a01924b7d952a058b40070a6df64ca810b462b0648c02ea53d065d1d901c27068f559432fa4f62e50b372c5740648818b406db58aadf68ca812e600e9ceb0bb9253b2e8075e58c1dc01bab068ec19bf0668418220c19727604eb070ec1b15a158c1926072eceec94ed075c53d018ae7227ee61d2e8ca81070d018b16761b2064a41ce85985b806b900) (cond (Nat.blt j 27) 0x1003079980081e6f01d3fc0a70a23de690841d38074b81e7839bb036f60639c1b9bdc6b1aa5bd01dec4613e07e506df81c2006ac0a060841925258ee94a8100d33d074b02076dca06df1694068ce8fe0fe8c5ad0a46c8774074d41e752dba4a1eb074ade995bc036a48c1b63d92b0724f64ac153a2f55a60686f13e51a66a3b84c93b06132d8e8143906fe32db656c1001f41dbc073a90981b7e0125a50763c1e4ce0fd84074b41e6d0db8423a60748c1dae066f09b41b3f06dcdcb91f0ed5be9ab1ee95f9bd1c8803370763f55a43f03330c1d2c079b02074881e20061a4186d061bc1c6c6eb06db018bb061f41ce06ea5347b9076b419bb57906dc9cb55ed5f5bcdc840341d420678cfd0cd8fbccc968c1be906f9c1be3073cdb9d5fc4e8b0c1dbf6eb7b8065b01bf306a8c18f2064d019323b5155f89066e81aaf72c7206f200fcc1d81aaa066cc1e6306fc819617b76f700e2ccc0fb4cd1684fb01be10097630041bb83b2ca7d53b041bbb06f8c7181d73141b79064d01932064b83b65d201009730504025d4041063ad4f0c94eb4eec03e732807232e155ed9c0ce01bb71773fb2e8076c41beb774069ede88ee018ea57853b078f018f8064e9e66800f995e81c55d42e9d0a01066c01af1d96f53b05c8418e16f51746e72e5005073940101cf0003073e40081df8001cbf06a3e43223bd 0x400c247b6e80037c76780033cef0cac0091d8eecca400956260042c2e1d2994e810033c69400c717500364416b00406f0760c1958685a400c1901aaa0031c5b400c1d22004581bc1941c0190be40141c4ebcbe8014191cac01418dd94015d06b84019b7ef0060670a9121005702a12ac015c00a74210401097740045819c598011185bec011876300349ef001438d3a4015de80141841b6000406006a9400dc06ea00097b41a2400b257b1b31d0bd281dcde5f95fc55f16d41cec060f4be8193f67b1c5a54c6a42c1083d0ea0065224a6c81d7a964580750bb57a7ef073a8be0193d6797e31459ffb650a41061818a16c835b913d1aa3aa0eb5e80eb73180401d81440b818c7e0081e6d6f35777ec0739cbd4193a6761646627ee072c43b03b98c45940546074217081c835e65af060dd1dc5896c86b16d8010dc9eb00101a6800306b8c00c1df8005070c40182dd1800142d86ec0101d3e00942e7f20090674a8008074cc6d8024190bd802470096421040201840194c84100617700506ea00101e65)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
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
