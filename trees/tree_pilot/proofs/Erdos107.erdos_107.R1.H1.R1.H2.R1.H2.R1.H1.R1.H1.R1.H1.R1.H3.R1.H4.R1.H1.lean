import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,true)],[(2220,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432a10201003f01d950201003e81d94c201002c432a08201003d81d948201003d01d94420101e00fedc40400f300fedb5040088003c1900edcb40400ee00edba70400f100edb900400ef00dcb930400ed00dba9504007c06400cba860405c037261010039c036e618100394036e608100400da984040000003f0402ea610100000013c100edc740402803b21d0100f00da87204034036a1c0100b06600ca87404008600806300ca8720400b700d98710400b500c98730400b300000cf0402a61c4100000017c100cba660400a600db96204054032a198101300ca864040340366184100b00b98650402402e6184100f00b9765040180361d84100400c8761040000000f041e80261d94100000037c100ca854040141d40261d54100224000000af041c40261d4c100180031d950101e00c765004070025d950100188036e51010019c0261d141001940261d0c101400765460404801d95101010007654204058036e4d8101400db934040640261cd4101700987330401801d94d810040076534040000002f0401d94c810000001fc100edb2504010036e498100000023c100db924040180261c9410040098715040000001f040261c14101400b21050404802c840c101000b210104038024840c100c0052105040280108414100800421030401800c84141004003210304000000bf0400c84041 0x1006c43f6a1e01006bc3b6a1e01006b47a03f2a1e01006ac7983b2a1e01006a4790372a1e01002165002170006946a032ea1e01005c43fb71a01008ac3f6e5a01005b43fb71601005ac3b71d601005a43b719601004b832e59601004dc32e19601006c032a19601007d43b5d9601007cc3b1d9601007c4371d9601007bc58c329d9601004e43fb71201007cc3f6e5201004d43b71d2010031b00021b10058c5f832a1d201003d832e59201005e832a192010058032e95201003c032e55201005d032a15201004b4329d5201006dc31d952010031ac0021ad004c45b032a1ce010039032e58e01005a032a18e01003e43b714e01002f832e54e010058832a14e01003ec329d4e010069431d94e01002d832e50e01004e832a10e01003cc329d0e01005f41d950e010021a5003e04cc32a1ca01002ac32e58a01004bc32a18a010029c32e54a01004ac32a14a01005c031d94a010028432e50a010049432a10a01005a81d950a01001ec32e4ca010029032e0ca01003f432a0ca01005881d94ca0100216c002f43e032a1c601003d832a186010029c3b714601003c832a14601002ac329d4601004d435d94601004cc31d94601003a832a10601004bc1d9506010039832a0c601004ac1d94c60101c0cb92180400e00ca82180400790ca72180401230765218040084bc007e0b90ca87080400b7) (cond (Nat.blt j 3) 0x4eb7ae48424100eac582ea48424100ea47aee608424100223f00e987a4dc661c8424100e93f988424100e8bb588424100e83ed88424100dfbad88424100df2e988424100debe588424100de2e588424100dd8b9e6188424100dd3f948424100dcbb548424100dc3ed48424100dbb6d48424100db2e948424100dabe548424100da2e548424100d98af66148424100d93d948424100d8ad948424100d825948424100cfbf908424100cf3ed08424100cebad08424100ce2e908424100cdbe508424100cd3a508424100ccae508424100cc2a508424100cb84926108424100cb3d908424100cab9908424100ca2d908424100c9a5908424100c93d508424100c8b9508424100c82d508424100bfa5508424100bf19508424100bebf8c8424100be3ecc8424100bdbacc8424100bd36cc8424100bcae8c8424100bc3e4c8424100bbba4c8424100bb2e4c8424100ba83ca60c8424100ba3d8c8424100b9b98c8424100b92d8c8424100b8a58c8424100b83d4c8424100afb94c8424100af2d4c8424100aea54c8424100ae214c8424100ad994c8424100ad3d0c8424100acb90c8424100ac2d0c8424100aba50c8424100ab190c8424100aa950c84241009b03f6e6201006b83fb71e01006f43faa5e01006ec3f6a5e01006e43b6a5e01006c43fb21e01002178006b868c3b721e01006cc3faa1e01 (cond (Nat.blt j 4) 0x4043a4aa987542904042e986542904047afedb3290402e34a4b98732904026cba9632904026bba8632904042547e9876329040267ba8532904042a47a98753290403fe986532904046aedb432904023eba9432904023dba8432904027d47098743290403f498643290403f8985432904043efedb61904043cfedb5190402a5466b9873190403f446498753190403e8986531904022bba843190403e498643190403e8985431904042efedb21904032a438eb9870904042afedb609040428fedb5090401fcba965090401fbba86509040422fedb4090401f6ba964090401f5ba864090403af42898764090403faedb54090403b442498754090403a898654090403f4fedb3090401e8ba963090401e7ba863090401e4ba953090403a83f8987530904037c98653090403e8edb43090401bcba943090401bbba843090401fb3ee987430904037298643090403befedb2090401b2ba962090401b0ba9520904036a98652090403b6edb42090401aaba942090401a9ba842090401e93bc98742090403aeedb32090401a2ba932090401f53b6987320904033a986320904033e98532090403a4fedb109040179ba85109040332986510904037eedb4109040172ba9310904033298531090401af98431090403b7fed21090403b5feb21090403b3372edb21090403b1ed921090403affb92109040 0x1017be486cc2c1017b5486cc2c1017ad086cc2c1017a6486c82c10179d086c82c101795486c42c10178d096086582c10178508e086542c1016fd086086502c1016f4ffe0864c2c1014ca152482c1014c214e482c1014ba146482c100eae106482c100eee0c6482c1016c4fce086442c1011b15ea1e4c8281011a95e21e544281011a15da1e4c4281016a4861902810169c86150281016948614c2810168c8610c28101685085942c1015fcc85942c1015f5485902c1015ecc85902c1015e54858c2c1015dd0858c2c1015d48590c281015ccc85502c1015c50854c2c1015bc8550c281014b3fb6d9641014abfb6d9241012ed4d3661d9241012e54cae61d924101493fb6d5241012f94bae61d524100bdaea59524100bd6ea195241013f3fb6d8e41013ebfb6d4e41012d1493e61d4e41012c948ae61d4e4100aeb72594e4100ba2ea594e4100b9eea194e41013bbfb6d0e4100c953e3661d0e4100c8d3dae61d0e4100afaea590e4100af6ea190e41011dd3c261d90e4100ae6ea150e41011f13b261d50e41011c261950e41012f3fb6d8a41012ebfb6d4a4100abaea594a4100ab6ea194a410119ae6194a41012cbfb6d0a4100ba52f3661d0a4100b9d2eae61d0a4100a8aea590a4100a86ea190a41010eae6190a41010e52ca61d90a41009eaea550a41009e6ea150a41010e2e6150a41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x614e54ac1013c610e54ac1019d1b921d650ac1019a219650ac1013fdb821ce50ac10199218e50ac1019a214e50ac101985aea1da4cac1019a1ae21d64cac1018f21964cac101385ad21d24cac1018e21924cac1018f21524cac1018ea14e4cac101491ab21e594a8101489aaa1e590a8101481aa21e550a81013f9a9a1e58ca81013f1a921e54ca81013e9a8a1e50ca81012fdce194a81018b9d6190a81012edce190a81018a9d618ca8101295d218ca8101899d610ca81010bf2136c6c100c89531c86810148d9c261ed06c1014859ba61ecc6c1013fd9b261ec86c1010d6a1ac86c1010caa56c86c1017b21924c6c1017d19921d6486c1017a2196486c1011b59821d2486c101792192486c1017a2152486c1011e58ea1ce486c1016fa18e486c10178a14e486c1010fe10e486c1013958ca1e5946810138d8c21e590681013858ba1e550681012fd8b21e58c681012f58aa1e54c681012ed8a21e50c681012e589a1e588681012dd8921e548681012d588a1e508681012cd8821e4c8681016b9d6188681010a5d2188681010e5ce188681010ddce14868101699d6108681010cdce10868101689d60c868101896486d82c10188e086d82c101885486d82c1017fd086d82c1017f4c86d82c1017ed086d42c1017e4c86d42c1017de486d02c1017d5486d02c1017cd086d02c1017c4c86d02c1 (cond (Nat.blt j 7) 0x405e1a85b63b0406337f4987b53b0405bca96b53b0405bba86b53b0405b9a85b53b04062b7ec987b43b0405b4a96b43b0405b3a86b43b04076d876b43b040774875b43b0407727e2875963b0405ed7e0874963b04076a854963b0407637bc876953b0405e77ba874953b04073e864953b04073d7b6876943b0407647b4875943b040738865943b0405ef7b0879653a0405ed7ae879643a0405eb7ac879543a0405b7748653a040738758643a040736758543a040778db4e32b0405fa7a2987db2b04053bc86db2b04072e875db2b040536c93db2b040535c86d92b0405b7873d92b04076fa8db92a04076d423a7db92a04076b76db92a04076975db92a04076754db92a0403fba7db42a0403f9a7d942a04066c75cb92a0406f065ca82a04052fa86b92b040565a76b92b04052ba85b92b040529a84b92b0405b473c987b62b040525a84b62b0405b0738987b52b040521a86b52b0404ffa84b52b0405aa732987b42b0404faa95b42b0404f9a85b42b0405a472c987b32b0404f4a96b32b0404f3a86b32b0404f1a85b32b0404efa84b32b0403b1a7b642a0404eba8b532a0404e9a8b432a0406ac6fc875962b0405276fa874962b0406a4854962b0405356f6873962b0406a0853962b0404fd843962b0404fd6f0874952b040674864952b04052b6ec873952b040670863952b040674 0x7236d968101aff2369968101af7236596810018b087d965a0406e8a96ba5b0406e7a86b95b040062a818fa987b65b0406bbca6fe4b0406e1ba8f94b040063a3b6fd92c10018e6edbf54b0406b3cafd94a0406b9ba8e94b0406a7c86db4b0406eda76db4b0406a3c85db4b040061da1d76d2c101b9e9db652c1019f721b612c101b8e9db612c10018b7a8db94a040062d71f6e52810018b3c6db94a040062c5db6e52810018afc5db94a040062b5d76e52810018ab65db94a04066bc8da64a040669c8d964a040667c8da54a0407ae75cb94a0407ac65cb94a040060c1db2a128100182e75ca84a04066da86b94b0406a3a76b94b040669a85b94b0406a9061f261ed92c101992a56d92c10198ea16d92c101a8c1876987b54b04063ea96b54b04063da86b54b040060801870875964b0407f5061ba1da552c1019e4186c879654a040635ba8f93b040060f3b6fd8ec100183aedbf53b040060e3b6fd0ec1018b6ea3a4ec10189f2a76cec1017e325b6cec1017df21b6cec1017d72176cec1001831a8db93a040060bf1f6e4e8100182dc5db93a040060add76e4e8100182965db93a0400609f136e4e81019ae1f658e8101cb9d32e4e8101ec9d72a0e8101ec1972a0e8101eb9d32a0e81017b6a1ae4ec10188e9dae4ec1017a6a16e4ec101eb21d6e4ec1018e5fea61ed8ec10178aa56d8ec1)) (cond (Nat.blt j 9) 0x5ef9e8cae8ea99e0f0782e440ba9e2224e85207dea41b9f903fb696010feda6805aa96db4b0432a596010ca962805ab83298860121bfe9936cac17032990e01b96542906e590ca410ca654805aa65db3b05d8c187901dd8ab4df59ac036d894106a2b600db42504aecf1711fb4b54e57b500a642404ba64db3b05be81d90ca01061adda69976d2c107532180432994e01b965329040ed964290765bad2c1076421805adc07a37682a336f63d00db525041e8ab8036cc9410bf13d1bf4ab4e300fdba405dad00ca964804cb6a5b6cec1a96db5b05b88cbc5a41d508601725a54db2b041d0c86010ca543806d950ca4101dcfb2bf66c101dc7b2bee6c101db72bfae6810019a176bcafdb9a04006383b7ea628101dbeea3e5ac101d972bfb5a8101d8f2bfada8101d872bf6da8101cff2bea5a8101cff2bb65a8101d871f6e9a8100196f73dcadb96a040065b5cbf236e5a8100196ba8db96a040065a71f6e5a81001967771a7db96a0400659418f387db96a040731cada96a040723c8da96a040731ba8f95b040064e3b6fd96c101c972bfb568101c8f2bf6d68101c8f2bb656810018ec064f261f6d6c101bd325b6d6c101bcf21b6d6c101bc721b656c101bf71f6e968100192b6f9cadb95a040064a5baf236e5681001927a8db95a040064971f6e5681001923a7db95a0406e3c8da95a0406e1 (cond (Nat.blt j 10) 0x429908601141d461c8068f097250600b743946b6ff31029495243507700182b077066c03fb662016818676574790e00c642180402590801068e06fc1c402e508c100b942506e538cac16fe4321049b1db6d2c11180afeda962905189bd874fc250b01b800689019312060019fd0b75a2068c421908601121c76d94b0535150a96518056061a545908281536421a05c4f50c75108040254c501060a44fd3eb9532906e5790ec15003f90d417a30a7064321804acfb650ca410019f0066d432d90a010ca642805fc9e0feb98804ee01901a6d4c3c9559700eb96507ae590e415bb6a592415ddc8dec18e6eb96549040261944100a9652042a594a010a965380418344f24364c4bb1f699681b95e42b05cbf6dbf92c1da6fe4b071f6d96817f3eb6532906d9790ec1eda864904aa82190ca010707b401cdc18b50678418b1398a13a0936c7337311b01620feba78040068e42f8f00b964507ae590241b96e54b06e5bad2c1eb9420905cf1c90d9418b04fd37d4e14250c7521804be31f6a56810018307ef37c00b9845057b53ccbcc03aea54107a0690c764280403fae9017256fd7b316a5bad2c1171f6a5a8101f9c18250687ac0777bd7b24ed3b32ed2e36a160284a10191c89be832a50a01da9eb4b0401a02222f0526568060b0036a1941da8eb6b07b6990a4100eb63504b737eb64329041980 0x419204e2eb9632907ae594a41416320a04a8c1d504201546321a04046a640190c901061e8320197a061981862331b94e53b04e22e001834065d98dfae590a417f70096435045dc183a00c76440431d8ca013d0c4182c060b8a8cb942dc0061cc18f22740a4eb96539041d50ca01276eb654390447fa4390c7542807ae550e411b3010f0186d1088880c74328050a4bf4182600b96350404b90bd061a802e50d41b94e63b041901822060a1fd109652d8ca810c74218076dbf8ec100c75440428400b642a4463601660a8152c83e5d069cd7916896807c07a8b0736bb6508241d94e32b05ce81d51b9280c88196c0650661a853a06806906a3802d0c90128c7ec01098d0feda780458428c19b50a13ad061902f01abc7b2141b84956b55f518d0fce8cdf4b8c8e42c9cc5c95ea9f92a7fad28100a9641043d42ec19341310e90bc0eb0ea0ed060c994e50ac10eb01ce44f41fdeb8f9cb1a13610ad060e819b30a006b06c0a10a27be7a6064c8cfc01950cc106d3fe2fa5624a60a3073b95e32b05e801cc1d41d81dc505432180596d0ca817e2db4fe3b040060060a0bc43900067a1cc8fe8298183307f066e018ca240329d98112d12300b9643041d81dc18c1e057a57b53be064a4029d49010643f52f153947d07a17506a7781a906b75a643a042990ca0106b06c06d0be0608803f407247c0e3)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x46c01abc1b100da76504006584192706590395e1750feb968044d87b43fae4e011750feba5805aed9fd99d4a51a50f4e84decbfcbe49edb84193106499fdc18a20669403aa19413f21bc1bbc64db2b047802f43e5b9c2fc19a92c2a47882c818e4062f018b2063b13b432a4ca01a64eb3b06a5bacec196feb3a0419fea9feb3a071f69928117c00fa9660468ee5950e410fa65480402003195141ea65429046e3ad950a4112e1e6dafeb6a0403299581064886d0036a15411b10019b62f6ba5432904ad96eb5b0489b1f695281dafeb5a071f65928100ca9660418fa17116f16216e002a018ea0626c19693ad2eb0fb165600150c9415420638cbb8d014ddba418e810294622deb543290403ae55410028031d0c60143b1dfc80e654329044d418e2277c7db54a057b94e62b076ff996815287e1543621b04052e130062f402e594c100b965505d0689c19faeb95209050fd0ec31cc86010742f4c7db64a06e4f94ac1db6fe5b05fa005ba060ffae5942412b900de081f8eb9542906e57992c116f060b4066f062c018f1681830063dc6c41ab2064ec31d90e016e5950ca410096433041a031d50e01eb9432905d819c8998315082010019c18a9063f8f4fa0731690c43218058b4cfcce4bac0254c9c100b932507ae4c824177e00952130419e310e063ac6941aa6064bc31d50601654921b040 0x10e73c4f04d9ce1cd94f94893e10e10c85e018bf062bc02e54d4106afc193a18423206add19e54ec86c172e061c81b670612307a9976cac11fc001ab022d0681c31d04201009f019ee58c8241c76d93b041d8c8601001a22065dd6a17b0186c00d9325051b69d764ec10c86548044ddc8d3580065cc19fe27437806a983e9cc81b4ca0c00b954104db5a06bdc5a435e323242935b39e065320805c061887602995001970067ec9c4dd41bf014193a064e2592d4ec10a4ed965090765b94ec167453800196c067dc9b4dc41981a6c539ed9653907657acec107ffeb32090580019686419f326936d068b41aae0ef7270626167b327d13f07a07d5d5142063e018fa064c81a68787c08dc7bc00659c1841aad54db1ec89f04f81e41f019f22680ad069e96e089cffb1d364ec1d93eb2b051060d8928c350380066dc1964067bcda41d81e5bf46d89953542a81a7772379d1e206906bdf6a7ad6c1daeb98a0592a54a816592a54e81c7da86a04187d6fa069f945b597acac1060be592c86c1954b21b0402cc84c10764108071f6552815aaed953290403654d41415320a07b64c82410019a7064d019bf235381a7afeb540904ce1df89a04a81941a2592ccac1067dc02d50d41c7d654a05aad4cdbb41d0c82011ef074310807facc4241c7d864a05f8c18f6068b3597acec100ed865047e43fb61e01) (cond (Nat.blt j 14) 0x1166d95e64b04036d88c11e54ed8ac1001887c03cc19f92ad30ab0ab8abdc887ce54ed0ac100feb45059916a0193f13fd95e42b071f654e8101d06a8402618c4106a99ce87a819f35b85e4ed96549044eb1f658e810191e7067c019ec067a819b4006321305be85912c81aa0ed964090418fc064b96540904025949416ff00653200404c1bf81e1067a89e05e8a1419ba216dc19ac066b819aa47b479d95e63b045f831d4ca010b032d954b63b04006fd09d06004321204f2a3006542504017376a068b821a0175065b45f96816f0197d43200b071881bf02700065437040194c8c15ad5ab1701b70ba067801be23252e10610e7065e9695657ded9643907b658c241d96eb3b05691bb1ba803facd4107427a177629065a2552ccac1d95e32b042880081b3c001b3d4a75bd062ac0626066dc1a2c6281a127713073c73e7304683fa275068886b80258c9c113100b9421045108e818e3084e84e44cc1bb72db2681385f6002b819b4068a467a56ca3251c5c44c82b01fd95e562900b9213050062900066c81a272b72b30aa06ed06130144dde8c006899ea00194c841ed9632905e8313618e810cacf63ae5a810a50029819ac231062eb1f6596812fc0c7531804031d4d010a1006531306e58c4241963b21b0431cc4201061d97f361bacac100010c85817610668801d95001068b0e981a2a2a2 (cond (Nat.blt j 15) 0x7b65946410f506f8c1bb600feb5507fad48241ed95209050c9946c1066957e17d365394ac11ba22dc7d943a0509a50ed4ac10019f3067e765b952c1473635121773002d81a6d3b22641513819f3067841b65349061b8600c7434054a43071e82069801f47637002d09883067c41b6307a6303c19cbec1b81cd8c800b3069a8ebce2c19be00b95430419ef06d849140250c94152523f07762d073905891a4e07b2fd063dddc41c9ad419b000e4325041cb65b90ec107263106f7712f6002b88f0ae01a656341f50a100b943305194e2829bb650c24122f774067bdabb65b8cac1004ec37e63c1e000a913a06980e97fae552412366ae2c197d06df8c46409f90d0760029dab41a3e3a300b9545048d0ac041ed22794b432a046c75db4b047ec89c19e70028c8c41a3a00432130442e94f60075434049931d7652c1001fc8b41a3637b6a5009542704197306dd3b6594a414f5060ac2942999e5394bd2e550ca4110b9c036591412371f130c5908281001e41be5068c31f550e8137400ca752048944a13c50bcbb01d50c601954b62b07b6550a415c6676ed962090765bacac1431620b0418f90753108042a4006f1fd00ed965041be90ff064cc192900b6213055f418f50d8543807553acac100ed85504cc03e4b881bb4a54d62b040369d5410019c7d419fe006421304197b065e41921 0x41aaa5771722751f5006e41abf06da8f8139019c1cef37513d006e01abe06da4efd38c1988901ba306ed81cee069982b0dd04f001262b44430708d38bb6550241065004901c7f2b20ea6a057c2471030fd3200ee0065431041a2e7e3076667324012e92269001c7c1846a77271370c02590dc14b8402ac00ff071e8408ab46c030fa0ed0fb4b7069882949d801af27f375060e95983b3fae58e41003f0aa83895d19e01c771ad0d2d0be0d9c398288da1ef0afc2f55c15b8272207b2b827213c0ad1250a36f8003ec62a90689819fa66363f06c2fc06d06667d1fa7bd003e81ab1071d4510aa01cbf0a52263f6065075081a256621f906a943881b19f003660783641f857362b0a700d9625042a019a412b6e60018af060cc1f0798fcc1a3626b1ea003d81b29071c4a9069c1aad06ff486f06765724b07cd8cd854188c870ff0fec738047d14f54ed89c01d4c88136b1e700b962304db099c5cb1fad968117231bc00301aa42360bf001b230f006a9d388e27e67065bd95b1ba8025d50410a2071a8681bdc8affae4ca412200f70bc536534005432304d987803f0b850e45b003b6d84116c00feb6505ba4500b96210650ed8ac16eb4019a2d94e62b040006543507fad88241066914c5882c11be16e0038c9c51f598cc33032e53d6e9070f85d01a7a47ffeb9659041986ac03659541))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x400c55ee00193126d5ced459091ee50c42415ec0c1aa36e0277061881b25070be596d0ec100ba0fac19e200c754504c55082811a2005cc1ba713f068e2596e4ac142596e52c13ad33c26506fac0321d0412fe22106c9c1b68076ac1da91a30c7320804193173d77d6b7075f81a21174067ec1a7a00a94250419f8067d97f17f8b80321086010c5421807176a5281a74db2b047e4b93613acac11bfeda910907176a1281843a91b0717610e810c5321804eb41bb8186f418aa0058c1b752f106be81bf206efc1ba54ff3fb260740261504106e818063e80150c8413aa4c42350ad2b367966f068d81a26070dc6245d1cbddc5dbc19ed5efa85d92b0432194e011b806294013e074954063d91601af506e80fd93e81bba64bb07bc8a86f4dec1d90c6011c1c33761b96520907657acac100d9525050c5482c10678419e5076310805c985a85ac3fc013706d84b941aee446d803b6554106de0fb81cfd20e8d1222964b52b04b37206ec41ae84f12321e6068a81a2400b52130419ff67066e00db5260419bb2320d86438071f590e81d64eb2b046f8ed86fcdac1c7a36a1e0001bab141ae2073d818e70076436045b81ae506dc0f993a88ac1bbd24015084c1069a81a2266922c0f4079963b52b0488c19fb001ae206db4f8d39c8a01bba073c8637011fdc3fae594c2410758c1bf806f86e54c4241 (cond (Nat.blt j 18) 0x421b17393cae8006ae4019484c106ee41aa0001e0206cd5889880c9831a20050770b406dc0332506db01b6806d998b58acbf51c422e51e61a40630628c1c700019bc064062886a00075067c4196f062946b018f30020740b106db56a05f448819f0065b8406291ef83063c86ac00730b006db045a717c121065b437bd725009632304ed46a41800065ac1c4e06c9119c2d8006f9818c1c098c1b6906ea92074d41bfa06ec11b91b11a9198984cb01d6b3b37226f634bf8a98af0af8193028ac4810196006f5a600c54340439148c89c1abc943b21b041a81901a38065981a01b0006d9919c1c23075a01be506e9c5fc193f06ec4253552173b06406b98006d951981c220759c5f8193e06ec06f11a88f48fc1ba6feb9429041ab81b8062369c5d864a0418fe001bff075901c215ff0096431041ab51b82b33660648000698001cc84c106cdc01d4c9815fb001908dc1b7e06ec8193e0c18e2063905d01ba80b95ac5a00c8632804ad41b20001be9064f0025d0c413240c54328041af34f42f101f2320c290bb42817a7fae592412ed16e06bc4c6f03a1005fc1bb3074c81c7541d07a32d23006cd81b77064dc9cc736b5f71ac4a706e84e808b9b8daac1a6400b9625049e0aa818fc53637a3bb06aa524c51b176c7ac1a3068a98b2a1b64ac10689432190e01594063b8193260ce0314c4201 0x143f376063f0acc28c1bfa088c019b06760bf0ab0be0e6066e15a9637c27800193d065fc0150c4810ad06a901a6a071e001ff06ed81855ad84201dd8cec41b2a373065f41a23483e8baceb4ac173bc005410007b610424107394900c75360450b9066a88a8322f0a9b96420904dc51a0ed007e8060b87fc2c81aa201da41c41b6a77f368001baf6959113f973c06c8c1cbe071b0cec196e064c0ed14590c281225201a2f066959ac281ea42d0010c8541007d4031d44813b134fd5d90706eac3bd62e05600b23a206fb0031d4c815e7c5d963a040314c54166506d88014c40810f322107942d3b3142d0ea41cb60c76318046065e401c1ba5414e89fc1be6075c41c364aa4a84a627d3680769c1cb43623ef065b0192a73e73206be4184188e80190197c1f926433dc7da84a041b3e36e0aa0668ee50c82410a8c5d863a0433a80699d458c828106fb0197201eb5fec7b82841a71001b7f081c694a0341c71001d7a06df838892b308ecdd8d8fc7d01be90629cc33b06795be41923062d446671f61b72e606db80077dc1b7d0e120ac8290b8ca910886c42ac1abb062d001508481071bae590c2410818ae071ec1b81b71067e10a4de001e36ff0a106de82f852af009654104dc1fa8b84698bcd8b869488b657ad2c1963b42b041ae3001a7607d2c01d484c12452bd7266fa6f00075327041ab2)) (cond (Nat.blt j 20) 0x46b4b80ce3b67ed6c1fb543290401bfb650a41ed9fb4b058e50868106cf00081d63001c6306fc0ba84d03dc1ed6941c81d2f06c3c9991d4c241d273460754208052b4d069f81b637a077e3370d86538071f594e81d65eb4b04b8d2ecb911f41d7f47b2e5008d04078a41d22183f419c1b41d2a06fac4bca2611cf886c46d4036d08c147500d9427041abc06af899018201f9265001901a81d2706fa04b0723e103bc1ccbf41c14b46a10ec2ec21ae0678dad4ed0ec81b74001be712b188f418c2e91e43b81c8bf01bd4b069cb842c46c07f91dc1bbd008bc1881a01d2506f984a8523c965b42b043b11a94a81c0be81b55e8ef0afc014c84410ba125feb4209041a7206c1a91ef4a132b06cdddd0022a781901be206d5770e912637f42c066a5dbcef1312e0cd2ba56d62700db87205ad01a70066f01ab466e66c23c2380f30b7008a5c06f804901acbd439d5d41890a9112c46673506bb9db41b3437d0648cae82a8edc71419ed071ec8e29d7612c123b3a27f6060d89f81ab46b60ad0c197ec76d84b04f8c1c7b001a01bbd36947327f065e0022506ff419cde4196179099dd428832af601bbc1202f10e3571344a1189da41b30063fcad8298ecc8cd60ab6a53e20e156b7e9067b41da206ac5946027b43a37fa64d92b055b11c4006ee81955bdc42476706cb836108601543f4bb8380a125 (cond (Nat.blt j 21) 0x110321886015aa06ab81a7a067f018fc643b51b05499ccc69400a07aa4c1ba507283b6bed6c100ad9cb8b56e06a0710086523065976cac1067f1fe819fa5940ed9648071fb65a8132b00ed86204e4ada85db2b05306eec1cee06e525c74db3b059536cac1525074a81a6a00ab41d003b6610107b941e655645a80603ab2bf00c753504031d8d41068b9f99ef01878007531204ba41b7e201b6e06cecab81b37075fc18b700a9625041b3206cc018d2c403b6a541071bea1b6cac1073c01ca8060863eb2b041a6b061146c403b219811c006b064d41ebc078f14ed5fd72092341ce88ad81a277bf7b5061c41b7800b952504b06d9c1b2e06cc01d782af062c01e7f5dd49cc03b194e0116300ec864061976cac1ecfb98a05a1aa001941e36064bffb64c6412bb16507ad4af31d764ec14e222c07ad94cc22ad1c1b25001881eb36e22611e64f1324fed964907fb658a41ed9fb6b0578dbc41879fb64319041b333761ae069a06f418b468187c01d0648c1e2e52d571fed963907ee58ca41067e658ed46c127f47b068cae594c641edafb9b041c384c6dc0250c9c1092ac3fd3901b7a01600dc765041ce934bd8197f6bb2bf6ebedfb98a076bee6281fed9539040254c94153ba86db5b041b3d077941cb2074f929a18f6cac1c65db2b04a831fb61a810ec6548043fb1d201ecfda6a0402419f91e6 0x1072d81b357a71f12fa5e3003d81b2006bb01a6e065b150ed86c15a27a92b9003d01f6507b941f67066e82a8281bf81bc1aae07036cc75db3b055c8af019bd5e35bb5ff627064b41b41a6b4ff580194c9c10bafb65319041aefba653190594f6cac116d6e333400fb965041d284f6963db2b04036588c1edafb6b05dac1ceb073815e81faa5b6cac157b0086212054e1886810ca963805dec1df1075bd5ec1c01cbe0c852180723b65681c8ed65a065536cac1fed62090438d5bc019080c106feaa3590a81ed6fb4b0400be6e8066a18068d81f2f07cc419a4641a7868cd96b81ebb76e17ee54c641fb965290403ee5541761077a41be023f56a38fcc00ba76a6e4066914068c81f2b07cb419a0541a7458cc96a81eb74c1cf47701b423e56937c77a3f2438621a041d693020779c1a35793e95fc1ad4e41cb932b4ff002e02edda01be506f855581bbf065a01bbd3e706da3b5bed6c1641cb7072b13f6a136cac15620c1c2b075f65976d2c153357b535014e4681498476653e643db1b0559f23b59281072a40964db2b0590e54ac1575522002b802d4c94100db5200590ed4ac11b8c7db53a05cf0aa41ab6964d52b04192352e002a02adac8197293b621a0419ff07be01efa065b402e4c8c1069831db6cec12fd57507a888076cc1bb206eb8fb9fec0294c94172a0749b1f694e812273653bb))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1654db3b041bff06f96a176c6c10f70085210042a01e77093857f0285fb4016c07b881cfd073a41926a8d632a057db65becec1ed6fb3b056e17ec2981d60005a03077a96b96fd0f97a49dda5be281a3862e073c41ce5079c8b300167679071d01e75060077dc34c511ced6b48077a41b21008653105b005943f01abd28ad018b3005919d802d950c100b653305cd802e54dc15e2270965b32b05306be81e6a5525b70853218056d41ce8072f1896a364ca81ed9fb3b040077c84f03cc02e6084106d941a73066b402e58cc195b632a041e637b95e8066c41ce6a8db32a05cc000768500779c8b81dad076ac1c64062a418b10769c4a18955f4d0801360c18ea071a6a36d968106cfd0066a419e7181e3f004d2596d52c1262965b93b0402594cc1101e3ba8db52a055066e03fc1b70965db3b056997d5694012e0679819fe00b930306a176cec106db00077e9f856e81cb6073901df8a8db53a040071c01c7e077baa36d52810049c1c36077998e41c34105077b871885f30c1e31066e419f500b960304ca41b30062e99801c39004941c3407792a176d2c1636070c402550941077a8021950c10c854280403219501079daa576d2c10ca952804ae4193c2b1a8db42a06a3654a81065c81c35fed9549041b2500fb945058d16b81c2d073c418aec8ed96a0419400645765be5780019f9 0x1073e8007adc1ef6079887981e3007bc01aaa069e802e5414100b9101041c745002108401a84db1b041e7200984310419ad069e402e4c041070801ef900982010402e48041070d1206fa81caa0098211053c58c41e71078dca00b9527041ca21a91aa1c02619041064b403219141864db2b0419675ed073981f6e1ad56007b9c1b58bc1d62062cc1b10ac020c84011ad078baa0f6c6c11ae06eac6b5999fcc007898021950011a6168078ac3b42a81cb206a9419232e40ab0002d50941954b52b04ad83006c41d220a96ff06ef45068ac1a650b507aec01b000b6523041ebd00b9523041ab6065901860078101bba06ba002e540c106c00b9533041a60079ec183207ad98ec1d61068a1e981d40064944841e3ba8db64a040078f41fa8078ac1df9063fc1831421626075d003bf1a807d952f002e195c107aa41c69854b21b041dfc00db8240402e084c107ab81bfa20707e8cabc1e3807ae52e41d4aa402d480c107ac41901b3d401eba07aa654ec82c1241b20078901df2863b21b0418292a227d2a1006801f39060c01ea6965b52b044901af907ec41c6106fd41c3d965b21b04fbe596c82c10608c406bec1dff86db53a0618f486c10c9f00110f14c6c82c1318650a041bc1e7c010e194681543b21b041e2506e005d01a5a99300b653505331d9ea3659681623654b10b05952c82c1) (cond (Nat.blt j 25) 0x106fd81c6c00a96450402a590c106ef81a6a06cbbfb699241771170181a73066e41d7207af41967075bbb6bed2c1a96fb4b0617690a816ec0ed8538040075d41cb06243ef3f9001ffa22f0a1d01cbf633079a419e30799478aa1b6c6c11c1be400654210418c5f81d2a0bc07bb01ea30085421055218868117657e07caee5904241008641004007fcc1e7462c079898641f7e6761bb066f11a01be8078f98f01bee005432005367c12b00864300402d081c107ad4b1706c98c5d81d220b407b901ead0085321044f6a0f6cac13ec07c9cc6108281008841fbe06f9d4d5a881ec1f3800865320614ec82c1538420a061976d2c1071cc5a07c5ee43b1d4e01007ec19b30f507ca41ee20764208059fc02d08041074f01c6f065dc197d078cc1ea163f146883f44eaa3650a81133074c43fc7d44e825ad1210018a76661296ab134077b80076841dbb07b8ca007d41e61066b41eff00a8625041ab806ab01aaa06a984b002e581412c1cf041400b9401041bfc072881c32070903b2a1b6d2c10a500876410428c1e78064f05066980219080107ad2a136cec106b8098d9ac18a666d075e41db307aeea36d0e8100025909417bb678074c81d3807ac0188007be87a81fb507c8cc07bd01a7e18d071801a7c00b9601041bf3117b4197d0788c5f04841ce6064c41e3f00a8525042d002148481 (cond (Nat.blt j 26) 0x7ee50c241073e09cf1b6a5281003b6192010ed8658041a34068c01fb40ed65280440065434041baa65da94a041cf1001bf606fe0287f07da5c9c1ba6014dd4ec1fa337d06fdc1c7363a00286b2a007199a901eb6064c0187407ae98fc1e3f06ea8c070b82d81c2853e964b42b07ee590a41070a1bb41c380708018dcc81e7e079d56075801cf4069d14c5b0760065413041f7d0b071bc8de43061466318640a04607e802c0027b064ac1f2316717812a653b21b043215060123a06abc214c42011b4431b20b06576d0e81009d41eab63406dfdaa41869064941a29006542304807bf051019a6653b42b044fdeb41e731ae601b6bfb9640904027107a9da941bf306bfc1daa0739c5e09581e71009c01aae6640854218058e03214c60106fc1f9800a0e09b41a214ad67107a9c1c2d07a8da8418fd070cd4e190a81067c01daf63566006fb90d5f801f03218c601079ad0a90fb942090400a0d01fac07ad49a418f9078a01aa9064b4032e4d810cb3218041c21079f59ed9ac1ea1070b4036a18c1076601dc28a786db20a06592c82c14f70086400041b2f07dd81f6d076064b459c210c860100b9203041aef6b6069fdb982190c6011b12e90ed9658043b88ec1ee7a8d943a054e19068107d850981aff001e6523c079c97ec02ea59c100ba6470418eaba653290419ed47906ffc88836a59601 0x10054210041ae900be8292907da81c3e066c819a607f8c1a81c600818c500be41aad0c86528041c3a7e47f0fb9653904b8002f6065d02078ac1bf207cb0b074e0afc2fc00a4901f65070e41a7d72e0c1f6307cadf841e64571219524cac17a1001f7107bf0bcc1a7b72c066ac1b3307ef01901e76065c53070c542818f922e1c57a006a8c1f69068b41e7000fb9350419cafe1768ca810ed85480402ef062fdd7219281070e997e62b700bb53801beb077abee58c241074b836a58a012b400ba81c22074a81ca400b6303046a969c1be7062f418b9776069e4e07cfc18230688c890007d98ba0196607ec4807080972e7b640407fec18a4775069e01f3e0085402046cc6f01d2707285952cc2c11a7062e8007decb940260c8410c1a200084326041c7d0f6001f602e2065801fab00b9631041bf9241b210087531040210848107fa4688547776c008543104021508c10f007ccc1c771a917e654b32b0418b000aec18ab579071d41e3821cdc5fde85d7299281001e20078981f7e13000ae01a6e0ac0c8642805a9de8c1c23fb9643905ba9eb81df927f07ad9bf03886e82fc1b60fed9439041cf5964db3b05cc1de9ac8007af01ead2b300dc867041f7b00b9431041bf706bc402ea4dc1078cc0250c8c1061b41bfd0608c2fc3190ca0107ab8406eb88b61b68ca8106797b6becec1078a402ab))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x10a3fc4a1b9c2c81ca8062d85c828f707df1d99006c3303c021908c1201aef073ec1eea2360a0e41fb75c713f658321a040210c841548321a04329946016f60a0fee9950e4100292633b0a5a828f8864b32b041cf4865db3b0419b76be06b9c1ee2071ddcf418cc9819e50a9071fc18ad0a3b81971065cc1f6d6270c1d2b69bc83b1d5201072b8cb01fb2001ce56787aa0ec643804ca9ea0cb43fb1d601001f7e3340a3fc1c720a58cc0678019b26b90a4071e85901f6e73878c88c8428f100b8655045e5d9c1d7b0b20679c19ed4eb22d2300a184282b06af41ab107af01e766ec7b86fa3a0062a4918292607d95bfc283107dc47ecfda7a049f43fb1960107f871bb61281843db2b0400659818ea27912c658421a05460c82810a1a4032b077b41da11ae851b20b04286700ca419a7066d41d7107de419e17f76ae079071bc20726f90a0dc1c2d22306b84007e98ca05066981f787f61ef071802937071b01a4b0a0d81abc0db652804021948810065420058e81fe41721fa06eb41d65001fa2324066881f747f26a9066f01941ead53e66e27f078841cbe1f9a86db3b041f790863218055e040d2e99bd9d4194193a1350a089060c828106f843fc3841d77001c74063c1ae5dd400f506c8cac94f01de100bf8197c07db9fb07941c36066066d81aaa06a9976a873700c752404031d5181 (cond (Nat.blt j 29) 0x40150c5810ab072ac19670fc077cc1ee836e0da94280400a08428753a300875110429b1073982876008651104287d3c1fa100feda5043842878fea8539075faa1a81508075e828bb3e7067801fee0086535041d6307c99b9dddc010c8501073b030fc06df81b76079881e3436575da93a04037a07c8c1e26fb93209041e215f136276da93a040377141f770688c1d670758c01d50d8175da94a04192133efb9432904007fc56a8dcc1d390b448186107eb431ef0a6a81e35077a47c16c04cc287d06dc41ab30a2c01cad070c4036d49010a1a91dc99c28a0074b0bd81aac001fef37140183f07eac1db90b20828690678c19b32642662fa072ac287b076c4bd4988287f06fe403703c183e0a0ac1e6f072b3b6be62c10618403b69d0107ea81fa8067e81cac076d8297d183b41a22526141bae7273380c5b019a6066a01fa0060f8286c07eb031d886017ab078841b6b0a3ac1a3b063d5d881e3332807ac01bb733a75cd0ae1e07ff5f00d06ee828a90ed75180418018f73b800da81ef50a0dc19720ba07bcc1cb006bd09902878001841af7081ef407bc82836065c400a2f81801af6a93db2b047073d46060d41fa1060c41d63005321004021485012ee07eec2163065f41f77060d41fbf6a6072ec1d376fe00518721bf42866654a93b04007f801f6b0a4b4d89a0678019ee0728028c2971 0x1010ebfb6a5a41010e3fb6a5641010dbfb699641010d3fb659641010cbfb6a5241010c01d3a010bc1d3f010bbfb6a4e41010b01d64010affb698e41010a41d63010a01d6e0109ffb6a4a41010941d7d01090f940423075f40422fed95290404200768803ff076e403fefed93290403fb56700fec1e2100fe81e2400fe41e2b00fe01e3800fdc1e6d00fd81ea6001fee06e001ffc00dba660400a4d4032e5981001ff91b6001fe900dc86304007fdc02ea1941001ff500ba8550400a6d1fb400a0d07e400a0c52f800a0c8021d5041001fed135001fec00ba9330400a0fc021d8c4100283b00985310400a1cc0261884100287200876210400a2a87f400a2a5300985110429e66c1bb306ed40254844106c0a3cc28e4060079a01b600a0b0e06ee8150c82010a2dc1d2b00ed018829e3073e070a091807ed02934069801cf2075e81db0077f0e84df46201ff012d302a231402a4c941079f41baf06ed41bb10690a3c1d3fc064320804c50c8281074844c400a5ec1fa93b0782930073b8df403b61d0107fac1faf3782029be073cc036a188100ed86404286807ab1ec41cef65da93a0460ed6518041fbd06ea5fb01e757ddb6a4a81001fa200dca9105607ea01a26078d01e303d175ca93a05cb1c8c1fb9061dc03a60a6d41cea07fd9407e981a32076881dee0a1f8406cd01b301250a2d01a60)) (cond (Nat.blt j 31) 0x17620aa9029af1650a3941caf07ddc1baf061ed7068dd0061e000a5ac1faf0a3b05983b5d4a01072ac1f7506df41ba71630a385d80007bd8222d383ec1abc1381360fa00d0fa0aaf01df10a3f44ec1e3b16d203665181baf07dcc1ca90093213045881865136004e42aba077bc3e0b1828fb079c41ea7077fc0150c4c10ed7548041ab71310a0c9fcc8a41f6f072ac00a390296307e9c1a6475da84a0428b913d7380728c4ec1f6d06dd400a5841fa50a3d82a217370a690292013a7e7072901dfc079e01f6c060fc1ba40a0c4282b302973069f0006cc4546f0f20aad01de90a5801fa40a3d42f41de70b11802a50d410fe65ca93a0428b50a2dc18e41fb0a68428fd137072841df907db41f690fa06e8428bf242061a81e317e4079d4183c0a0b828280a5c01a79001fe907f842967067b000ee0aac01de50a4f01fa00a3c44bc1b2d07ba41c27070bc1c2b1352200a6bdcc98e41da70a2cc1a371f8002f82e02aaf0ed1aa0a50ee07da81c7e0a5f35fae5a810e8011f919c047d46a011f01936011efb7ee9e81011e7b7ee5e81011dfb7ee1e81011d4eac0474436011cfb63edac1011c7b6be5ac1011bfb5fe5ac1011b7b7ee9a81011afb7ee5a81011a4fac04684610119cec40466edaf95b040464065800463edaf65b040461edfba5a04043fedfa85a04043d066a4043c1b1010ec1a37 (cond (Nat.blt j 32) 0x106da8806be85d86145d0287546713813b7ad0ee079801e3a4429340819b806bc12c87ac00a495d9c3219060174c863a041ea9060f4183b060f0006dd0406bd88e03847dd80a4885d828e8074a07bc286506a981e36068f01c2023f467077a000c5c41af50abd85d428e75c7bc292107ab42ab8081c6f1ee064801efd076fc00a4982ab716e060c11844c9e9c1fac0e8078e91c01ce6060cdce9e8005428ff0f90abd05cc28e51ed06d8c1b7135bfd2bd588f10292117b741ce1078e41ab507eac1be106ef4182f5a0062bc1d270a3dc1b23066c419b5069b41a6907ef81fe05790648c1d428780a0d0187e061bc1eb574da62a043b5d0e0100a1700a9882a6b06d801ea807af82a3d00ed974040371d4c10e30ab8c707e981cbc5435d442015245b45280a6d41aeb167fb93109040258c4c10829bb52752c079fc0066b10e12881d8c8201002a3506ce026f40d5d419aa002ae81670a2e491e10a3cc1c611e00c1eef076c402028f206ed03f85b02a7b0a8cc2ae71660a2e078028f006cd81b646f24a2060894d55cc1fb3062881af606bf035d486010a4941973069069d41a3b0f756b061071e5d00d763404286900fb865042824a75b93b0435cc860107ea0183d0a4ac1f3da74b62b041e260fe0a5901ea2004fc28b106cf42ae0077d4296c07ec03f9147b3518c2d02ab4144082a2c3bf 0x14670a6881c660a2a403ed8d410f00b923b23c0028bd0a2ec1bac06dc829a0069881b742bd001ce50a0e01e250a7a01f6b0738c28ba06dcc1b710c85328041a6000c005432205ba5cb88e48e019f2001d65072cc3101bad079cc1f79009532304293e0a7cc1f6e072b8a8c2a32078a800a3a828e80a3b829b742d0a7c81bb10a4f41f3906dec1dfd5b7072f419fb06de40181cb00758829eb073800190c801065f89c435d8ca010abfc1e2e76da94a043e018b607db41a73077fc1e2547e0a8b41ca90a4e49b41c3727a0a1f028c8b800c29a80020aca00078e81ba81aa0a3f01b02936442809dc222326a001ac1e39401fc9d86a428fb07e0a4d41ba70c4079a61b6a5281063d01ee6001a41e37381f49d02aba1a70a9e45ac28f907c06ddc2b680a2b028a2171072fc1b2706b001bb01310ac9c69828f806822006dd9cc95d41e36341f09cc2ab90a9e05a81ec293231dd0f262281eba07ad81eb82e10da964805d7218e810a1942928064bc1937061c4031d8d01061fc182c07dfc5079a47d85875fee5a8107b905f83f5d4601441cef74da92a041fbc005fc2a71078bc60751630a3c41d01a4183e75da92a04183e07ee807c1b6d7290ddac1e2d101cc9a82ab017d0a3bc1c87b8186300643230459818a7061801e6206184017b0a3b4207006dac19e50708c1eab0ef1ec06bc40702926)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x1061f402a5944107b8c1aa907dd42a2e0a7ec4c82aa20a9d4287000a5425041fe00738044ba0a1ac3faa5bed6c106be420ea631185001e780a8ac1f72078e028b9073e81b300029f306ebc182206cbc1cf906fd41e37a64b53b041af262e071b828674a80fa0e684da52a043b610e010040a3f81bef081cf9241e3507db400622428e70d1a028f900532130429e30a1a8ed41b7b0a3d828f006ead7c41a350018428e70a8a470a3841b320a3942b610aeb45a02a2b073e1d901b6c7ac069b1506df829fb0a6c8286b0a9a850a3bc1b3e063841861068a17c01b7a0a6b02976681bea658432a0418e207fdc1af16fe07ac43b595201066c03ba996e4ec1001cf20da9638041bb9078c41f6b06fa41b270a48018b6001d76482141be8065997cc28fb068b81bac07da81cf0078c00201d750a3d028ee06f943073bc02a58d01078a81f6200f0a68c1ba35b806e8579c1a2b002927381d720a3ec5077e02ba507fa81cf0009431304b07a9429fa2a112a0a6845b828b413d0a8801ced079d4523927a201ceb0deb50c97941f75078b41e2f46c066f81ce123e0a69c19a0071ac28ae0f6a96fb3b049802d498400a49036a4ca01075b81cea077d02ba107f980254c4c1101ce700a96310448829f526c0a7ec80a5f01e7023407a805805a428af13e067e01a2407aa01b201f11098019b9069a01cbc (cond (Nat.blt j 35) 0x17fd481f63069f4d382a2d0af0689029bf0890a3d028e833a06d8c00a90a80a6f8199ff1107d88db41a230a8e10069f0c342a2c3a5f965329041a3f068902b6b068cc2b41f3933076607cb598190e486c10a1b1536a4a810ed54380458058a952e4ac1a8fb96a04286400284289f7f5281f3b069d429b707cf4ccc2a31245182a2537e1a9068a99a830a19c1da77e375ca94a04abcdb41f2600281d067e869d4f2a4a816650a7f99a000a8b51e0c47a001f41f1a067dc1f3c7f0141f36361069c01f2a06ce828bb065859957b05e42aa606bc003214c8132a0a7ed9941ff766263c0a1859e194e486c1075f99c029f807bd0007a0795dfb4207ccccf81a6d067d0192a073dd9bc29f707aac00795819f30a7d0c06da0bd41da4074a840a3b4019084410a3801d2b005432704286f06ce01cbe06aa829fa141b3a001d93067c092f206d841b6506fc41a200a59819fe0fd950ca4107d904b829e61a6061c01b2463c1000744419ee1cbc01b3f0708590708dcc81eff06a9c32150e01072d81f204ff07f9829f60a0e1cd81d78737001c8506d841bfd3c1bed067f170a7b419ec0a58819fe07d841ab30a78c1f31081cbb0a1a9acc1fe5061fc5a4182f06a9db88c80017d0a7f03210c601071c4187d0a180286447e0f784da62a043b8b001b8b06fa419f80a7a45e93067a0293e079f402a59541 0x106ae01a3f1ec0a8e8183c068841fa80a8a02ae6282aee07cf82a30141af0081fb2069bc8449077a828aa0039038c40a8cc284183706c07df41ab7060ec90abb558c1f3f541f330aef13069901a3e064d5aec1fb3543921b042a340a2a01fa2072fa176a4a810a28ceb458400e007e060d01a41f7a06ad01838182aea07ce82a3e0a0e01df8481f300aee50069843064c9ae1de5af116bd00a9525041de30a29400bf0be07c060c819c1f7806ac81836102ae807ce02a2a0a8f01a3907e882ae00a8d019fb0a8887981c6207eb1ba81a696bb74c653a041de165ca92a0428a2002ec1e4182f06407dd42a31067e029ff06abc1833341f2b0aed0b068f0384207ddc1afb07d843bc28e4674069994a400ba0bb0a3942a751ec0a2fc1e01a35008532504182d06207dcc2a2f067d829fd3078836d95201281f280aec48068e41aaa0a8d82a24074a819200a38428bf00a9521041ae300b9657041aac64da92a05d3214e81068fc1fa20688c3b590e01163165a64b92b042874002c82c41bc1a2c0dc06095a07dac2dc1aa50a3f029266b90a4901eb10a488bdc2a210da9548041b7a0a2e41ff2424002c02bc1b41823601f6900da964041aa2068a42a3e5924c2a690a8c828b90aae0607dc81f620aac036994e01076cc287365da92a04e0ed6538059d028ea126a65b94b044e800aa0a90a8e51067)) (cond (Nat.blt j 37) 0x10a8d41ffd0a1bc1f717be07c841bb10aca419a20769429a4003fce060881a79076e01f3007da0d082a7a0a9a02a3006b9829ad6ae32d364070e029690a68c1aa732701507d9c29a40ab9002e14c41076d9acc8065dc02d50c41063b47c01dab3601829f71be17a082a6d074fc1c7906a90cac000b96270402d94941070f81cf485a963a047a0ca01b2d07bbd4b800a5f42abf06fe81cbc0a5ecff81da24290a9a01b24001f3f07e9c1be106e9cc8e592d0ec100b94270429ef1e84f33fb00a07cf029790aaec28b4078f81e74079b05c47d47dc7d829ee4e3068d01abc06fd82aad0a99029772e9075f8cdcfe8cd92c41a7b33401ff029aa075fdff41fb50e8008532304287a07ec01d64074e01a7b0064327042a2507cfc2a61071ac1f750c2bbc082a3306bfc1abb5a2063841e77060c07d53fc0181c6a120070801c2606ad819345b0079d85b47d029ea3e800507ec42a23006532505995fe01a21064d430a7f96ba58ee4ac10a3905a8ba429e70020e90eb07eb82a200699c1901ab406a8829e61690a2b01cb618516c003a43a83a029c1a64060f41c81fa306af5c3ae6c1f3907419ce01f3b062ec1927f96543904197b7f096532090429fd0ae881a72069fc1f310a3e07dc3e4aa02a2b067ac1829067f01b828ad0f40ed7538045a85a028a8a75b92b0400e50e40a2060e01b41f7e (cond (Nat.blt j 38) 0x106dd94ec02150d010a5b94f01def06c9c19310132a20ad901d7c233077e0186940506698a942af71002594c415206290095317048b44c44a01bb006dc880a5ac192e077b00073077c41cb756606b98296a0a5a158429e41f4077cc4c1a06dc46e88f82a3707aad4a0007206194f313c540aae09f82b60075e08bc1df40ad901e7237f101df0072d819b006b941c261ab5600a79c29e3066d40254c98112e654b63b041b6406db974f91b70a8d0006f0ad8494ee27b0acf41d7522c077c53e88a06332061cc6a0024c844112b36912206db01baa08543180402d95141fb65439049a819254e10a5f15881b6d06af06c8dd02a2f4e4013d488c2ab60a78658eccac106798fb040085435040282a6106bdc2d94b0ef8006622c5f01ad0a8a93d90f42b3d0aca8d90021504814b6004b44b01901837382ab04e30aaa8506a9c18a006adc1841cae072a00258c9416a40828ed07acc6a88c42a2753b06bd52d81aa80254ee4ac1074941b35560001801833292fc02190d410aa9402194cc10778029ad52c0085326041dbd0fa06cc5488187106bb4dc47e81b7908543280418f6076d0da440a4cc1efc06ce889c1e70963b60b04e076e429ff0a6b068ae57d8ec101906cec1b2d0a6a02aea078e50dd6d02b270a38c1e6d07a8c68089089829fda8db63a052b93952c40120076e4f069e81823082a6b 0x6d90c4241062f03065b01dc1a2f1701eb0a9d9106af0017a0a0f41dff06bd07a800b00b1941b640aaf01b60142ae4008654504ef4e981b610a78819f20a9cc1b20654b93b047d4dfcbe879c19331a8005d930adfc1a98079ec18b70b188ae42b7b076cc9a81e2f06280407ec402595141066909fc1b3c06d8032d946010aadc1e6d0aaa41fbd3b83a20a6f81afc37c1e406bb81afe1a50a3f400adf0ad82b78076c099c1e2c2a60aa902aa827f07ef0edc02e994c12c2a6d0eda6580420ab881cb6538261005c05bc1e75060d018b12b30add42b73079bc61e000b9321041ae9063881a2342936b26c07f0a0a81cec066f51f418b30ada80218c481418630a042b6c963b20b051949c4007a981df65293ac067941af3073a0eb94b48ec01693b0070d419e40739c19ea37a62b1a807d8c18bd0093215041af1077d0016807f078842b712ab0adb41da523c27b0a9f41fb13ac0a9e41e6d062a4798dd4eb819e2079cc20aae41e670739419b6067a0ddd8a419b52eb06bc01df3001f859c8d47942826072901cac075320804ba48da16a4ca8106de95ec007b606079a4296e2fa0abf81ca92340a7c01df90829740a5c81f3b0a9d54acdd02a3f1e20172a60ada01da0237143077f0a80aa4712e0a5b42afd077c8186a0096543054f54dc1faf0a8f41f631370a2c400a5ac2afb072988c41bb4))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x106cf01b3f2320a5d41da113113026f006cd20a9dc1b2d0a28018bd09f139067c01b2f12d063d01b7a061c4f8401b20e9442a7606cb0d0a1f418bc0ab8d0b8c06fcc80aab49d08c18fc62e30a1c616a592810819b313d066b02a2526a07181de05841dfa07ae062a9065b8182106fa90fc0074fc4f81bbbb95f64b07ee550a410a7c90ec01ad0a9c4ea41b270acc02afe07ac81df40a1f01871fb9620904186a061bc01ab282a6f0aaf0e9c2bae06c9420acb82afc07ac01df20a1e8186f7f5061a4a8910a5893f42b36004242a6e0aaece98bb42baf0aeb4557106edca849d9fd01c6d077cc2b350709dfd41ebd0c1d39543b62b044d55f4984027f060a818675ae4355a70a7b099c00be1a7182a6b0aae0e8c1b2142300643250418b007206ccbed94ca410a7b41d340618d6cc1b2d2c1eac643b21b0488818680acbc29610a9fc1ea9a8d964a056f02b2622b06e80197c06cb81b2c006882e418ac078ec1d8b942ba7076fc9d8190afdf0aeacd52b242ab72b107facf9870aacc02e594010c7c41afb0a181193ee54ca410abc47f82a7b411005fc2d82ab0078e02ba82e20ae901dbc27307fa0f8c1ea40618caf01eba3b10a8aea576cec1071fc1e3300a9650056cc1b2306b9c1c78642aee507ec2a7834e005f01e35642ba50702bf0ae841db92700629830aac41fe53e0781ea1061807068 (cond (Nat.blt j 41) 0x13700aaa61aa4ca8107a941af743e43507f9c3618860100b075ddcf01af90658cadc532d0afbd6d8346607fe41b6606ce42beb07bbc2b6d097a5788c811dc2ce20a8d01f674eb00bb0b941f646ef0afc801e832b0afb41b6208bacaf01f67078956b02aa42a90079c1b610aec48075d1ce56f13b42bf006bc81b93c82afc0079851c1d7373807cfcba4206d813b01e7f06bc4de13c42afb003f06075c9cdc407cf8ba16e82bee06cb81f6c2ea0a6981af446106d841b340adb024e60a8bdbf81b6d47207fc96f49902b684e0002b6b0af942cbc2f8071e4be81c3362a5bc7b90ad9c1e3d538421a042a21003075bdde2592e4ac107698c811a42b774e80018ea7db384067f428af067881b6c0abc42b31082abb5a706fb4b893c81f2b0769400f67818e934306dac1c20067842a33067f02af00a69150ea4ac116a23c2770a5fc1c6d7747a50789c5b801bd0f40a2a82b280aa841b37601d6c202b26072a0025951c1082ab723a18d0020768044e24ed16906f980061e01d6907c941f612bc2bf3fd66806d897cc20acad68419b3564581b6326206d941bb700fe01dfc5ff0a6c42b645fc01db81d7d077ed2fc00ee0ac809e48d470a5e02b3a76d077f801b60ed0a9e81b300a28c2b212e54791e45e0450c82a2006c9be590ca410eb0a7941b7c06de81b7e06db01ae93e300ca654042aaf 0x55d4c98040d281c39142bec0a9b81bac0aeddac040ad841bf56ef574076f4c957c57f42c35438521a04fa01823067a1490c61482810b0a401cf2282802e594410a485a9c2bf20b0c42a305ed6f332157b57006fc40347282bb033c0f7008654204292507eec18b40a6ec0214c4c13b74e0070d019e2008321404ca42b674fd074ec0241cf20080addc01c2bb00060af880142bfc0040b0b800c2cf70020b3e000c2be5086007e4c0c2af506f8c2b77082be45ff065b41e770ae841be50ac9c2bfb0b0b02b2f0a2b5b06ab01be117d0a8e01abf06af81ba22f6072c57c82b7d07ec584b56602ff007e4b082af406f882b2e681da676b0a2f01da206dcceac012f1f864a06efdec02b2906aa89d8b8851ee0ce8020a2ec1aa8182b2d0a8d92a92a4287d06b9c18b2062f0012e1f61025fc065a89d4906ef82bf87ec0a0a028aa0add01e7406af12a429b87b707be9fcc05c806ef5eb81bbb0aed01ca9071fc1caf0acac28b90a2a41b7100c6532045a85ac2b742a4071e89bdef4012b1f42be272181bbb0adbd506a982bbe06db818f70aa89e8c20aad84069b81ca5001d7c86a943a042b27007c42b01b6b0c1bb8481aa3069cd18ee53ecec137307fac1ff10a9a19a82bf90788c1e750ac9401261ef401d7c06bf860aba89b4af51e7ee59524132146a0ac8c1b680a907f8c1ea3069bae5bd0ec1)) (cond (Nat.blt j 43) 0x157a5b0082c7107facdb18b18e17f0026706806b06506a067069082bb65b206f9c1efe066c81be10abac1ef00aec81c300600b0c57c0df02bb80a9dd88d1e57bc006426606906606806c389066fc18ed00b654204ce58e82c6e1d884d8820b0bc1bbf5ed3f70aed8180006606806a065064067062063069181a74954b20b04da018fb00954230540096427042a390aacc1be14bf244063a0cd58d82c6a066e8cb851a52d08681381bbc0abd82c61631061ac28bb6bf6f52bf6e453872f190902ba366801f781948fc184700954330418e53326330b19c025504c100b9415041c230709c19b30adfcfb9aec1bb65340a3fc2c3d081c696e0067accf406c2bbe0aeb01f600a4a802e4844106f9029f7075c54cc07c8e42be2102c3a08b06da01c20066c0fac28fc06ecc0716788e030b0e428733620cb6548057c4ca81f68072d02bf70a9e41bb736c0ae9835fc0aea019a20b1801f6e5ec06ff819ae0a3e81ebc06ec42abb001cb31c2d680cdac02e550010ae98a01a4d4142d260095435045063858a08881b6207180014c85817390093214041bfc0aed02ba20a6e81a760add02920067b41d6200f5830ae84d94a0096540042b3c06cf81bfa00c48f072ac2bee0a9c01bae0aee41c3b1c18bc00b95470420a7a8cc81965065e53a01f34076b81824067a81db05b007fa82b780b0b01bf65ff (cond (Nat.blt j 44) 0x449bee54c2410b1b81bfe0a28d2a42b28070901c6b07cb419fb0afbc28e30030a136b0051b93660041b872e0031b73750021b62fd0020ade4060ec82bec0afb96542c7e4dc843768062a254f6cac10aa90e0b2942c276fb072078b41a39001e41fc1f02849e963b00afb116ff0afa97981bfb0744978cdd027676fa5ee0b2902aa3001ec6c41f81e0d0b6e0e810542be95e506fe81cd15e2373070856b13482baf66b06eec1be7282ca3438652a06a3594a810aa802a780b08d9e2e5bed6c132c00da84505af0caa90f6cac16e06bd6f607ea03290c601d96fb5b0650f6cac1072f4006f270071077c8c3a60af8876f520a242be00096523042aa0061a17b019bd06fac1c3136a16a36552810b1b82bfa066065068b0006f06c26d06e072077bc93a30aefc46f21c2bbd5b906fb819c55b600b532104d985061b57ac19fd0b1d81fa406fdc18656ec5e95f2061901a2a06ef4191bb82c6c367a8d953a04006f06c069071182bba5b606fac19025b33641030b1b02a285bf066dc1dec001ac1c09a41b81a83082c6b4850aee56d41fa306cbc1bea37f0aeec1c31070cc19e10af9c2bb507adc2a720b1cdba429e16ee0a89c19a2066d81f6d077b41866061841865001bc19c292c06f9419e0070c0006c2680690680660c2bb75b306fa0184df42bb90b0c81eff06f8819b30abb01ef10aecc1c31 0x1002101dc2ab60042c1d54ea48681004381b3700465074ca53a04008e078800088071e0006e281c03c515970ed06f3c29bc130f9543290429b91c2c3d0b0e41ce13a20638c1c3a72222a0abc02aad64da52a048e48e0de80082ceb0020a10022e80718804831c3b42b6d0adf42b6b0ad9c2caf0b2c41df2076e0aa8aa4dd800c3a900e60680a6d429b30b0dc18bd07b848902aa70021c1f6e0020b0bc010f074880142c250050e7070c80143981a370050e3070fc0142f41ca90040728800c1ca30050bc0acb40182e01aea005073880101ce30030b0980082c37002ec2e570b52b4442071f01a2c102c320b0818a01e387672818ac0a9d818b007ee018b1002c924d6401e3507dadbd3ee5942412c2ce90a2894c4807580187a242c3e07ca01c3d0ad8c28a4281f68002c9355150e86a953a07ee550e4186a954a041e3007d9802a194c1865a92b0429b83730b38fee5482411c41a12a54a810b0d81f20070d42b3b0a1f2e5bd4ec107cfc00ad2c2a81f3a070a6e5bd52c10abd00182876068c4186e074c800b0842bef071b41835060f82b346f3070c000ab0a90a31c298a9419f0))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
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
