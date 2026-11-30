import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,true)],[(1725,true)],[(1690,true)],[(873,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40137087530804013508752080400ab086520804013707652080400ef0a9610804012d08751080400a3086510804012f07651080404803fb7101003ec03fb6d41003240091003dcc00edcb40402803b72901003d803b6e401003d00372e4c1003c8036ea54100000013c100edc8404007700b98750400f500dcb630403802e61841003c4036dd94100d00b97610402c2a802a5d941001d002a1d8c1001c802a1d8410020a6001bc1980261d9410020a5001b018c0261d8c10000000fc100a98520400bb00d87540400b900c87540400b700c87520400b500a87540400b300a87520400b100a875004006f00a96540400b300d76500400b100b76500400af0a9008765004007d00edb4504007e00db944040180261d1c10040098745040000001f040261d0c1001fc036d910101a00a964404010021d91c100000003c100876450400730087546040071008754404007500765440400730076542040000005f04032e8c8100500a97300406402e58c010171002a58d0101500000bf0402a58c81012009863304040025d8cc101b008753604064021d4d0101700875320402002594d4100600965300401002590d4100000033c10096430040000007f0403b6c94100000023c100db92404024036d89010040087526040000009f04021d49010000002bc100db614040000002f0401d94081 0x402240cba5480401690cb95480401a00a975480402670c875480402650a875480401620cb65480402210a9654804016a0fedc380401680edca380401660edc8380401f00cba8380401620edc7380401ec0cba73804022c0db973804012f0cb97380401ee0eda6380402200fe96380401fe0ed9638040184a0032e194100513a00412500cb7650400c4d40084e001f51200cb96380401f31e00da96380401f11be0ca96380400849001ee1bb0ba96380401360ca86380401370ca76380400f30cb95380401370a985380401280a975380401ef0d875380401ed0c875380401eb0a875380400e80cb65380401a70a965380401eb0a765380400e10cb94380401250a984380400f60a9743804017d0a964380401bb087543804013108654380401bd07654380400e00edc7280401b30c875280401b10a8752804016f0a965280400e40a9742804016b0a964280401a908754280400ff08654280401ab07654280400ba0a973280401741610a9632804017f087532804017d0a8751804013b0a965180400780cb64180401370a9641804017508754180400aa0a973180401641310a9631804016f087531804006c0cb621804012b0a9621804016908752180400bf086521804016b07652180401200a932180401610c875080400ff0a965080407032d90201003ec2a590201004b03e42a58c201) (cond (Nat.blt j 3) 0x6e59086410088fed8c864100887ad8c864100683fb6a424100afbb65d824100af3ee5d824100c96ea1d824100c8cbeae61d824100daffb6d4241005db72a54241005c3ee59424100d97fb6d0241005c372a50241005abee590241005a3ae59024100a96e619024100bc4ba261d902410058ae595024100cdffb6cc2410089ffad8c24100ccffb6c8241004ebee588241004e3ae588241009d6e618824100b84ae261d88241004cae5948241004c2e590824100c97fb6c4241004b3ee584241009a6e618424100ad4ab261d842410049ae59442410089772d042410048ae590424100a9261cc4241006bfed8c4241006b7ad8c424100bc7b6c84241003e2e5884241005dfd8c84241005d6d8c84241007f83fb72a01007f03fb72201007e83b72a201007e03b726201007d83fb71e01007d03b729e01007c83fb71601007c03b729601007b83b7216010039836ea1601009d832ea160100ad836e61601006e432e61601007903b71d601009b832e9d60100ab836e5d601006c432e5d60100ac43f61d60100abc3b61d60100ab43b21d60100aac28c32e1d60100aa43aa1d60100a9c36a1d60100a9432a1d601006b83fb71201006b03b729201006a83b7212010028836ea1201008c832ea1201005dc32e61201008b832e9d201009b836e5d201005c432e5d201005f03b719201005e83b715201 (cond (Nat.blt j 4) 0x1631b20b0402b8965b10b0402b6964b10b0402b4962b10b040333632b10b040361631b10b04037763b410a040439876a90b0404b1427650a0404af327650a0404ad317650a0404ab217650a040323321650b040321321640b04032f316420a0402fd326410a0403bcfed9769040425fed87690404233fafb987690404213f8eb98769040274feda959040272feda9490403b0fb976490403f9ba876490403f73eeb98764904043ffedb54904026adca9549040264fb96549040439fedb439040262feda9290403a0ed9762904037efb976290403e7ba876290403e53bcb98762904042dfedb529040238dca9529040232fb96529040427fedb429040232dca94290403b0b98742904022afb96429040228eb96429040365b9864290403b13a89876429040222b9654290403f7fedb3290403a2f9873290403a0b9873290403f1edb43290401fafeda919040338ed97619040336fb9761904037fba8761904037d374b9876190403e5fedb5190401ecfb965190403e1fedb4190401ecdca941904036ab9874190401e4fb964190401e2eb964190402ffb98641904036b36298764190401bcb9654190403b1fedb31904033cb9873190403adfedb2190401b8dca9219040336b9872190401b0fb962190401aeeb962190402ebb98621904033732e98762190401a8b96521904032a98742190401a4 0x405f4a5db62a0405f285db62a0405f0c4db62a0405eea4db62a0405ec54db62a0405eac3db62a0404e483cb62a040339874b92b0403e0964b52b040562987b42b040569333876b42b0403ba965b42b0403b8964b42b04032d873b42b0403b496b542a04053f876a92b04057187a962a04056f85a962a04056d75a962a04056b84a962a04056974a962a04056754a962a04056583a962a04056373a962a04056153a962a04053f43a962a040520874962b0404fe873962b0405254fc876942b0404fa873942b040521768742a040579437652a040374ca9db1b0404fb876db1b0403ed632db1b04036a964b51b040368962b51b0403e7632b51b0404f12bb876b41b040362965b41b040360964b41b04033e962b41b0403bd632b41b0404be987b21b0404e52af876b21b040336965b21b040334964b21b0402a9873b21b04033096b421a0404bb876a91b0404ed75a961a0404eb73a961a0404e953a961a0404e743a961a0404e572a961a0404e352a961a0404e142a961a0404bf32a961a0404a0873961b04047e872961b0404a547c876941b0404a347a876921b040478873921b0404f9437651a0404f7427651a0404f5327651a0402ec961b50b0402ea965b40b0402e8962b40b0402e6961b40b040375631b40b0402e2965b20b0402e0964b20b0402be962b20b0402bc961b20b04036b))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101ca25f6d928101c9a1f6d928101c93176d928101c8a976d928101c82176d928101a9e1db2d2c1017e29f2d9281017da1f2d9281017d2972d9281017ca172d9281017c1d72d9281019ed1961dae52c1019c261ed92c1019dd1861dad52c1019d61daa52c1019ce1da952c101a961ea5928101a8e16a5928101a85d6a59281019ad98a1da552c101b832b6d8e8101afb1f6d8e8101af29f6d8e8101aea5f6d8e8101ae21f6d8e8101adb176d8e8101ad2976d8e8101aca176d8e8101ac3136d8e8101aba936d8e81019a31f698e81019eb2b658e81019e31f658e81019da9f658e81019d21f658e81019cb17658e81019c297658e81019ba93658e81019b153658e81016d29f618e81011c2972dce81015ca9f2d8e81015c2972d8e81015ba172d8e81015b1d72d8e81015aa932d8e81015a2132d8e81018ea9f258e81018e21f258e81018da97258e81018d217258e81018c9d7258e81018c293258e81018b953258e81015da97218e81016ea61ed8ec1016e261ed0ec1018997ce1ea58e81018917c616a58e81018897bdd6a58e81018817b612a58e81017f97add2a58e81017f17a552a58e81017e96aa1d258ec1017e215258ec1017d9d5258ec101082e5bd0ac10108b2a76cac1016a61db6cac10169e1db64ac100ff32a754ac100feb2a750ac1017b9cf6e4a81017da9f6d8a81 0x403ae59413b04a4071456819a07c9188321cca01532641b04c9d906810c8532804ed07c158000a66af0063211051d14b82856e03fb6620152b7380ca7628058901ac1a50b0ec8ea029d8420132a761a04029d91010a764280429d90e01783f28ca0100b64250402d90d4156d90c864116d0a743280767fada81ed96109047a83f65d2010fd975804321d0a01b97542905d0a586c10542108040053210804150c8601b64210907b5884241b9743290429d08601874d62b042a1d0e0103ad88424143feb643290410c84201016f7b6bee6c1016f72bfae68101fecfd98a040772bb6628101eb72b6e628101eaf2b6e5e8101bdc9fb6b0406efd97fb6b04073872f987fb6b0406ebd97eb6b040734d87eb6b040732729987eb6b0407a7ca8db6b0407a5ca7db6b0407a36e12f25f6dac101e85cab21f6dac101dfdca2a1f6dac101df5c99bf661f6dac1019ddc92a1f2dac10024aa019d1c85be261f2dac1015db2a76d6c1015af2b6dd68101dbf2361d68101dc32b6d968101dbb236d968101db31f6d968101daa9f6d968101d955a2a721d68101d8ea321d68101582e5bed2c101cd7b6fd52c1014f2e5bd52c1014fb2a7ad2c101992a3b71281014eb2a76d2c101b861db6d2c1014db2a7552c101cab176e528101ccb2b6d928101cc3276d928101cbb236d928101cb31f6d928101caa9f6d9281) (cond (Nat.blt j 8) 0x44b9fcd6e57c42903e1acd89df9879c321d0e01392e11c09443150ca010c543080403150d011e5432761b050dd8828107b0ca8538055b214e58ac1016c84957f89c01b18f1ad9fa988150dd8ac127f27d5ef0ca8548041ac9c01a4284310c8601532761b0406b126f5e76377e56235bf209c46efae9d82410c843080432150e01543760b0405a80fb6ac26a5e25a642e0e56a05f47b342ceba7649043faea201003f19d1ec9bd4183406d73300b9647056903ddaa09981e16881a4182f00b632505f0086435041862006432705600feb94043fae5e010680b666343706900ed967043b4032a1c4100a76360429d8860107300a8736042ac2a0c86010e40fe983806e60c824124e43a762a043f290e01cad864a072b659281cad974a0763fada810715b1074079b97532904056f0e25f956d23723d0fca548072b65d681018edfdd5b02fd7d95a96e993e829583ad90c64107e0a8054320804310c42015b5237c4d973a04899698321cc601eb973190406f35650b86692275637d9e42d0f07c3e100eb945053b10b3ae4c82410a007642180490853208056b41a888485d90281eb42109055c4321c8601a87b42b04053c0af6601fe53a56617a64314c8601559bd4dd90a810a9422101c405390ac63d1fb537103fae620106f3be0fca758042989454cd401d998954d82a58e801d94c0176d533 (cond (Nat.blt j 9) 0x1491314b1e2c39450fa547321a04ba589d77951c842811d5a05cf1361ca81018a05ed9d93f0cb97321904025cc94116f13ab972109048cafed8a044c039c6670a87d62b040074457f95018845d1c9401d50c412ea1c82e4676060e17f99b98d84f4bb19b01c4af85d53f8b80036a10810f00fed848041c459c1c31361ce81017f05bc310b819c9a997e99a8980706e2c3a8d3ce4fc4fa1391805fb16e00c8744043210ca012bd66f35a8d7dd99d6affad8864123c2fc06a0c39892ca4f84f61350ca87380402b42b00ca8748044c8016b217d059de9018e967e0e85f26625684ee13b5a6feb6509048dc8b45dc1940310c9017600ca542804c85d82c1542761b0431084201005917b45819dc18716f172b060943857ace5614e747f1341cad5deb65439045c01fc32950601122547621a051994b188049cad9b2aa32c0bb0c8521805c521760b043f0013e6b60bb211e54ed79c4e9ffd795e183f918d7f449053d0444346cc7d5be54432760b0520c53208055f53004edacc23030fb0b8144add0610af0f70a90a0061bc013a083e82dc412a717b46cc68c2b82a03b4186e0f607f004e42d831294746d7884d5b98a917817b02b04c42f020ec294c86c82fc00f406c1a306d0195e013366a061916f97a9c1b000b65450458c443b0f607100fca54043f150e0101aad6f15606897986b002e590c1 0x72b6616810e17882c181267024f8801ee0629d9dc7a9c842f92061d0690025d51415760e152e674062b81903b56064d8a91aa019c1f45e82a85a9a81e983b120e2798c0b1e3a8c874a0483c2a108601984b62b05c1ba127c5d974a0432950e010c542180552a18a81007954982e99b878418a670394288589c81864de16b17686d46de1765d2813c0061f19b06fc1cc3899a818a46838c2ccc064b09e99f9d1700a06fe6b83c784d383546d4259761900566310ec40a84b62b04dcc3210860149085d82c10018767356661b9061f940bd0ad18192627467806d07a66467067c1a36b20b31bb4fc5641c2c4814ca82f03210c6013421ae5f706e2a3304ac2cc0061d0c899906dc187c482ec4064909c99d99b9bdb1761ce811290b163b34e3d00018727316621b5061e900b9007643004192126f63f17e6ad1b600da852043fb6160167153d0aa4f56b70736696f10ca843807176a1281843962b042943150c60100b9623042990dd88681feb6209058c068430c84201437210a070f61ca81ba872190406331a66bd062ddcdd8c542fd6830a35ef4eb543620b045bc2a19f8bd93a1a9806311a473548bed86bb2ff2f906562f64bd5a9de0e50610670965e3453a438c3068016a96a05b5c018bc689ae4bf4bddc00d97520418720fed658058ac3843295020106271cc0d2f64d42f066a67a)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x57dc18f46f726a2a57fb064bc7adea42a14c2010a853180479802a14c81537410a06e5d4c241537210a054dd90681163eb64109058b42e48d82ec68c8e03f294e010eb0018fd06c064fc485bb4981fc46e419256eb062ddce43fb2a2013aa00c87340485fd56f2f37a36fd66f5ad2a13ab00974030518931bb532740b041d884201536410a04320c8201feb4109050c51dc023b15b908dce886c818cbc1fa018fc1b86ee1ab1b51ed3a41b46f6ed9641905ac6ea1d0641334327410a043f40063c1f2ec6e02337e41ac063e1af96b1a818b001084001681d904201874a92b06ea1d0a410096415057ddbb40258844137a536210a043214c2010018271d66b50064320040190c8810a84328059210ca81065cc02a191012be1ff6fe0018be060c5037b064841fc395ac4891ed4dcdfbdabdaec02190c0100874300401d90cc136c6fa1eb52e610c641571984b63b046d86ac1d0c4201527431a0402d8c4c16a51a1feb310904314842010742108047d6e610864116fc5d842a04287613acec1007e418b20700b66a21f51766a06ac063f4321d02011a50a80e800764020418051aa00543240439c29c9bcd8c5f3fad9024106267a1e51f31a5342aae5d086411ba061e80062b07cd9e99f07bc18b406a0f30e370193c2aa6ae06d1a06a65c187957c5341a90e71ae610ca4100985450717661281 0x1278663feb2109041809e83e717610e81ca7db4b07613acac123316600867a7439dda0aec186c7660053214048b833737b32a436b62b272537421a040159dda7652b8061a5dac1a2552100964250431d90e0173973bc76db2b0430167612b406194197973f189f9eb4ffc1dc36ed5e53695b17f9773623312b50852e5ce44537621a04073f2b273d109f1eacff48b47e4ad018b90be1730618c197776907022f0c8531804ff9dc03fc28c480237c0fc6f02a70112233c891bf402b3062d82edcf0abc18602307627665e262006d1b65bad2c13ad3a73c32210c73218048858b9be87d0c016fce0a37392acb432109048a0fd089802ae7372aa060ed6f41a02d97edac418af062c4c0a116b7616cfcc7c41b48945a0320c86011402d908c1983b42b047ef17660e811f900aa4598899cf3fad08641feb4209047bcc5d08281ed9642904314c420137f00a8c581cb09fc18303ee061a9ca9cd81809e49a57916c81959c002a189010a821080490a76418041b149d906810a86418049d82847c717660a81c5d862a0448a60ad06c1d86eb4b05f009e4c720588fd6e9b6660a132626f06c7222752ae0f00a95438044d418251f57b3feb6419058c02a190e011fd00b64330489c3a3fad0ca4153a862a06e614ca41d95eb4b04036614010a20bb0ca53080498480e4636009b81d9bd4b2346212fb57d) (cond (Nat.blt j 13) 0x4183d32e7f90609c187d068b40329ccc146e2442fa01c853942b0592f70019a5066f41dc02d8c0c177c00dcb33052cdd532cec14b6581822287831cf6cac121df57fc0072060d0c95fc11981a26066e927fe060c018740689090a87418042a1d0a0100743110401d0c841a73db2b05ddd7e47547310a052b82a1502010018af06a42e43e7f6068f92a92b103aa4c03ee59414fabee628171a0ddc9be17d01c4150c420100cdd25d600cd81942a1cc6010608818260619819f8063b81a316346ae2ef07321080429cc86011ae0eda75804010840410a541080508c2a50820147c2be00743230418e5007431604b88029d0d01067fc01d040813b41360a8710807ed90ca41564ed9fb6b05b9c02c840c12e7c94db2b05db43b29d601a7c843a069f259281a7c943a04ba250f6cac1a7ed94a06a3b652810fea758042a104201eafdc8a072136c6c100be81937068fddb772590641006430204010c404108731080429cc4201068c90e10910f1f983729d6012e62b607b6a90020659007777752ea0e75c34062314357e32e42b421a9c2a10c6010e501506a0bf643210904c85042c10629dd8402e90f143c00743120516a37712e4061d419a926577b2944317a309ef4df42d82bd53e30100650ba0e00ef1a47702e3061d10c9db9de8af4ab4dd18d1a801c82a190a010be072643b21b06d90c4241 (cond (Nat.blt j 14) 0x4010c8101437310a0428c2e50cc2f1906c82c1ed8fb6b042edfec18a93a20a500d8745042f42ba10f6cac14ef3700bd3a60a94218042a43803843887c43932136cac1001a720ec3b93bd06be949148018ae242b12c11e818aa063b81af852200a7531051065d41ab8248dc2a150601676060c9fd02d03b6612010ed985804de54a82d4da002950d013ac4e7061a725b6cac14382210f00e70a94318042e02d800e4068b0dbcdddad000e34f70628c1af14fb72b53b6be62c10a200384196b2f107e0bd50ea8ec118c00c840815a4062a0186460032a14814f946369010196b0854318051910c5882c107d7e9368001a6234029d8d013aa060cce815fca4f70874318050c5942c16543109050c5482c195431090418bc062c8025940c17e97a9066ddcea54a81b9521090400ca743804d5a53800b043e06463c7ba002bcf068b938cdf90c4afc2ac21cc86010609821d042013760a8004310304dc401d0c501061cc182f0ca731805398032a108185ca74a055b13882150c2010843218055e830eda748050cd96317af002901a233737fc3696aa32f5386b87b026a064914c5882c10ca754804197a4ba00284192b069b819750628c1863781aad74182d3340608c91c1801f81f042f44333f3060e42950c20115393ee5cca41060c400638c1f98a9f99ea16873db2b07b7ee6281060d00 0x1065c51e51fca1019ed3e12f94e743b0ca7538042766197d01900062dc19e9006543204bd90e09912981fc19ac06afd08c19204290eda8580540eda538055c93811f0307f0ac6223818aa004ec18233e66f50619dd62331162178214c86012f785c743a0508818bd004e1be018fa2c273e3e35ec06191c004dc1e1bdca062955d418af066941ab83fc063e50891383b6952015704760b10a662a0065213041a330d92fb6bd0b4060fe9d76cac1004cc19a106ad018ab061969db6cac1060f1af9ad93a019b20b000b6535043294c60142a009b41cc1861001ab512e06298197c06abcfcd5329ce8106495194025d88c11029cbc97d02ac3290c6015e5074068a419317e9060857fced81ec3b69ce0146a004a418a1065dc1aaa3ee063acfd158e1329ce81063d03b6a1201063bdfd4ecbfb69da413ef6f6c5da73a041ab3065fc18b13611cba44f8012406398fbc1a746f200eda8404fec197b0d87438040361d1017e97273ac00da84605ae96d1bc14c5d82c1431760b04c5d88281062a44d83690c601060a14c9790b8cdf14f800f30669440720ba0f8081969061cc1a7c3e0003e819ee3e9063f02ddd91798eb41f4187c36d4ac46c062c81fc182607c7818ae0a54318054f400f80f006a0668819b406b95806c994b14c018ba062d950b84bc4e83400c8418100431000505cc4281))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x17e7181b7c1f3060b5acc18a90a85328048c4de4fb467ac06591ea04d43b614e010c2a1486016264ca2342c90019ed1ad474064951f01a2906dbdf8c02e508c1753942b04193f0609dab4dd01a61069d419b500db7440418a200b74030401d48441521740b065cad06c10a32108068f25ca810068d3fde8418a5066d419f10659418fb06c91df54851a019b1064ac18217bb7794b30ca7328056e1bc19c01e4187a7fe7b860b6aa66419be8014c84416a5068e41a21652b41b04f951e83294ca013b56bd327610a05bf800646633c189886d02c15f25f01dcf9be01a34521640b0402d949410ca5218051cc02270076210046b8329c86015e9f6d4a81a75b42b05486d02c1069c40172063a8193422b006410205dad3bc1aa9065fdea52858fdfb5e9da9c010840c10832108047f98c59dc006bd05b818e6066f01aef43306e90a902f819304397f6062c9a819d19a9fc1ff9fa9f98fe520655a4a7db54a069d36cac108531080520c19f7a75db4b04b17b3a7060b00069dc5a458d51d90e81543b10b041b3d061fc2ee9d36c6c1001a7306b081b7b062a44fc5800066a459029418bc066c81ae5429064990bc19ee4e6061063f033b716e6f0062b05a8186e0fc5a05ae3ef00ca74405d1da655f539c2f82998dd8acca418b10e23d00698401620649139019ec062e819b006b8d09c0329cc81 (cond (Nat.blt j 17) 0x1069ec2a1c82011bb517620a048d1a944842a144201066a12bc294c4201859421a04197c5fefed42190725b50ac1007dc1a3506f88182d239061cdc063bdd7fb06bcda60500cba80053952a58069c82a1c860162742c4320a87328051cd0e801f306bbd606ef81829235061bd8063ad9069841b744b80723844bc06e841a6d090e50a90c11c80068c87c819b406ef4186e5c1a418ea06a7ec070065e94c5d02c162722a001afe1f006888186c2e9cad06c106bad2068f41b704b406e166066c41bba5018e75419fb065ce0f29ca813a1729ca811c1ad5ac018c40417ac76e7e276c7680e3069b01c02f14c5902c17b10053215053902148420106b72d57f0eda5280401e706ec818633018bf350b4ff81e401e606b889068d01b674ab13d066a1ff0706ec418622c01908401227062f4b4ed0073211041bc21c842013fc068f542109052ad8d81aa4065982e61729ce817b746c0a853f7e33fe069e428819d9ec1abf019d99a019a247301eedee51c819a1006f81ba0060e802e504c106ea002d904c1062d002d900c106794193d064cc1bb74aa069c41a372ca21e85b968cad06c15b057200a53260429484201227752941b05ecc196b0658debe14a506c113b0ed8528040069e90cc294c8601616a4e9c01b206dd1fa0706df47d04ecfbc193e7ae006c51e019294a0068b41b63066ec1b73 0x43f019fef64210906e5fd92c1001bad2670650dca738055d979039418036d08201441abf12652e069c41a2d484f8210c420150d2772a606bb97a95f01b2206bc0313b5a45641b46cff1ee01820069a9fc819a4065f01b7ea75db1b040262062c13b5de880f41401d0c8010ca43280509d8428177f065e40432651b05950c8641062d81a6201085942c1654210904192f068fc006df81afe23858406ac94841a64141a6a0f90e506cd82dd22f906bd10dd90a811a7084b93881933062e55851f43a42f41d81aef06be41839001b7c23600dcb43041aaf4fe069860f2d0a810f5443ad4d02fc1af2303a01926062b002d940c100b651305fd1ea8390006ee01a762310698c2f81b2f3c025d89c136d00b96250402e5c84100b64210402dd0841009642404329d0a010c18e07284b5062884842f838402d508c106b9c02281836d086016b1007621404ad42c0019484410b006bc69f6d0a810fb4af52e0609818c1ae4001af9223068d41bee06f941be3063ec187f060e54ac1a1c949941e1ab4d72b7a146c2b23ff1e26b310197b4e817a1270a143806206b95ad418210c2e4aa82b03903e82c12b81b35060940194804106ca8006bdc88418376ab061f4b7293fd06f841be3076063e5dfd1a8781ac42065e539819e37230ab637061066a419a543b4ea43a008813c5aa801d880814ee06ec41ae9)) (cond (Nat.blt j 19) 0x100c85502c154321090419b506cfc006bd41b762b007398dc91b019a8064b16e03d9ed3d50c8641061d41bed06cfc3b480096541048062b802ad5781ab06994014c84c1066b8193463462862a5be061c93c418ac062a8192a066901928073801b2c0f7532b41b041afd7af073ba9f6d4e8106fa03a03b69ca01951b40b05caa5468100806db92f00214c9010d85328053ac5adaf01c30070c8329d4a0126308192b5ef5b5061b419e50a17ad631001c282a2072e0ee07c83121630666067d018360ba066e8bc65936c6c100a80a4e6060c019e4066e0cd84ec006b909fc8072d419fd072bdad5adc1a2716326c23f0e156a069854c95894c0bdffb659241065f81924062f99892ed2cc1f03f53913f52d6e508424112807aa7d942a07ed084241ed9fb4b04027906af81dd45a90f85241b6068ed7dc500b964505c9818fa065d03b41852d52f8c9d9028187a942a052b13d42d92b419fa4af53f009d418e31b2068ddeb4193d060bd4801865068841ae51700f4401cc1bd106e841b3106bfd7dd7ec019080412b6068135066816b05007432704e8d5066b5ecd44341254f26f5437069fd0db2369d6815f60c8542804006ed89c13ec3bc1b81a9c0874328041af742c538069ec19f3702bc51364a5f643219050c9842c11819a706a8dcca586c1009ac18b91a8068b5e8d3d90d1d4e58ac1 (cond (Nat.blt j 20) 0x1063601bb306ebd01fa2e300eda74041e81cb8072d9ce9aa03b5d4e01072a9cd41bf906fa42a819e31a10750764208045074d01ba006dc819be06e066a9e075944f81c58c29976d2c12432994e01068ca6db4b0457c1a61001b612fc0a55610096413041a3f065e45065532640b04c9504281062a5d536c6c1068c002f769cea50a817ec942b10b041a2d014141b725f41b5081bc4539065f0006fa4bcc8069c445ed3f953c066bc1b6306df559d8cd8ec98c6e12d01a31065a69db6c6c10a65a5068a81ab45bd1b672867652826c7b84b406290006c066cd4b80141b7c06e801cac4a800b75450558edd0c864106de08f81a6dd4c86411ae646903ac006f88bb14d419a8069a92c82c49649ac1af206bc019aa7e023c0981a016b0659018640bb001be12eb6d4d019a7202c01af1066a49074c04a52c41aed6ffd543219057f8906b981aee06c88784189caa506811419bb065842e002e544c10ac061810ca546c106dc5106dadf8c18b1941b50b04006eecb95552e066850c9486c10a906ba819a20076520041d2812106fe52a41ae56f79543219041abe3c010c84c15b5a6db54a05ca9906811028c19ff289732a91b048aded254ac42c1067d4006d9832990e01065f4acf29b6d6c173a642a05ce99468108732080419f7432510b0402b56637bf7b5064c4192d16c16906d86d50c8641 0x4506ba17a81d0c86012e45f37a77a97a323406cd498d2c18d01cfd06ffc1b6b06cad44f85fc5fa4f51f1065dd3d9efc1ab7fb621090697658a81331001bb60640637089cb951333201d54bc7a0706ca17dc62317a40d5cc7944007432205e9403646f2728068a0cb8006164b88e06006ecc507222452c1e51002a1d08122012332f06b80ae47845fcf00d85bddcac1a2532b001c26422075d98adb888e9377a001c2533f070d5532c28af9d710841d750769c1a7700b63110402cc40c100b610304306bf989c8808d9b81dd91543e46543761b04033a071c81ab85ed5eb066c3fb658641547610a05bf128c6dddd86ed594006ff41cbd337347e15e40329d5015133f8075b01ab406e981a74066b01954c9842c15e8069b46dc1af7063a5881bac7e4881ae5dcca00cd13f46dc6d8776e06c808b91ed7fd2ec1af65e75f75e50729c19e8069c019204a4a5d973a069365ce811fd0eda4280552a1ca8142a861a056b0006fd0fc01d643f11802a1d1015f81f16b1085432805da92c87dd2d1b887069f8006fc4cac920fb41d61072fdd8d8ad7d9ab41bf3b653219048902f01baa764766008432404210c82010ff0869c18a0063981a68062d81c620698039803276b56eb069e418bb0842108041a3e061f25976c6c1001bea3e6074e8b90a801cb87606a60b6001bf906da15b019bf06cec1aa1))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1317640a04c9ccb40074ec1ce3072aced41c252b0070076bd3adfc41deb006430704f0eca74804029d5141006540704adc1a1d07c0073214041b7267b2740eda83805ccd3195f12d4ca4bc81d3d67806eec3069ac1afd5712614f00658478a9cb6c6c106b980074cceb41bfd2a86782717e34e306cad3ac9fc186127c263068fc1ab7063f590ec82c1437610a05bcc1935270063a4006db19d4a91f901da47e8570275069989e150d886c1166001d2e071f8ea01d79070d0c9daa2d950ca4106eb483834bd061ec0190c5c12cab01ca427306ac01a36064a818b60659818fa163001be53a500dba7004bd021d0c201238a74b52b041aac066c950ec82c123500e80bfdee01c3e00642130481be1696a72ef16a233421b50b041a7000df587b3264075b81c79060fc18610618c8bc5ec9887070ec1b7b2fc13467d060dc1c7bb6521090418702ec6bc167060e802d909c1087421805886d42c1b542109041a6a22c001cfe26c53d22e2380625b447d3aa060ddafdbed7e021508601001bb337507590c401af31a06646286386264bc074a41b773265fb501ce80668cf94196106053b2335f827b47ba5d974a048e470c1a2e43a862a04fb885f24a306b849140066812c02a18860132b06a849d40060e293658a8110036efed962904cdc1c69060d418330eda438057ad1f050ca421805f9c036a 0x4186b06a84e981ca7060fc3cc1cef001c6b073f01d6c6f74266f3280372c8c10658402e584c10e706ac329f6cec17f70608e9cf2cac106e901b7a00dc9630725b6c6c10716ef0e806ce01db4076c81c22339066d0029d4d81547320a04ed0186062b338672770001c3e6ee3fd0729c520032e9c017fca73b41b0725b6d2c1069d803f9078c41c7d0728c19ef6a433673a941a041a7a06eebee5042417754b0001c3b06dd0183e73a921a041c7f2c9078b41c79070b42c05dc1981e213a9062e402a1cc813b41e6062a0182c071b81c6c6bd0708027247260ff6290f5100070e0fcc7941aeb069be486d02c1063e928403f100b9421045d03f01a2647f2a206ca03d20f298a81a62db1b0406be3ed73a641a044d0f941a6e75fb19dc29c0073e41ce16bc3eb071d40190c4813e406ab018700689b72590a41964db2b04fec010c8441067dd9c9f9dead806ffce9c1b65a64db2b044b329b6cac112c73a621a05ce994a8106cc5981d5298ac1071b801950cc1435210a041be6069f803bf077dc1c63071a41ae9069be506c82c1063c11dc03bd7f5072d47ccbf81df1070f41c2f06884cacc5508281072f81cba06bc8186875a642a0419f10bf0bd0be001bfb3ba076ac1c2a2b51832dd0e013295d8fc01d0c98100b742305bdc9b1a8819ed06b841a6727b26e31fb49e01c61064f418e943e26d) (cond (Nat.blt j 24) 0x41cf176406fb5ce8cd89cc1e6f32c069dcdb1c800072d41cb2474079cc19b0581eb507ac81eaf06df81b2400b92030419fd00b62130402e484c1066969cec86c107c07d00ba875041d01c3f06ffc1bf706fb418ab0629c18a5062fc18bd075fc32e14e012bfb48424100d421304035484c1739421a05ce54868106a841a7b0727e773a951a042a81e7e7ea7ee0e6073d16543920b041c6d0718c1977951b20b041da2001e2308621080616c84281521008652604021481410738401484001065c01d7c010fc197b063079d5a06ef418a706b5cfcc1923594071dcffceec1df3061ddf94187b00a873705f801cb8073a82f1c9c187c071a8ca4e064f01bac06ad8bc01fdcca0ea54a81201b75070962db1b0694b6c6c1952db1b041b20f294a81ca6d95b072b65968107506bd40071ec02e58541483e802e440c1543610b0550e442c1070e01c2e06bc05d81d66001c7643124f94c06ebc18797418f518eb4186d437541e673f17b7072f41de5063941c6922306e4e00a906d921b50b04025950010ca6548041b20070aa9976cac1721074bcde8dec0071c50b07f9adcda41ae2fb92109041bed4ba062fc042a0e516d069e00429071b84341e3f065941e2807a0e406bc5ad0d99cc6a42c13e0fb97319041b6106fa41aeb06eec183b7a967a66b1716f01bb06fbc1bab1b906095dec7903f0197b (cond (Nat.blt j 25) 0x48f81c3c00fb64506e5fed2c12f6077829d6d92c1071a4df0988dd89b01be1001cf94b4077f0fc41d22078d5de4184c2b23740739061c1b7c071d81a6e3af0da7328058e81aa9060c41b21067adcf81aa3072851ac01d908810075427057841aed660060dcdb8dc8eec206ffc5a8572363713c063bc18256be070d57b1fb57a96f404b0077e0fb41cfe078c5dd4ab8dc01ce0c75db4b040329d58106ad01c70065898ed3958e8d9018ec2ee468070c97b1ddd9ac0774069f41c39065b5d5258ac1854962b056c41c3f67217142d0658c9a21325ce81638071c88e404a9201caf074a41e7f075ec1d67074d41cab072a41ca70065413049c01e2777777112f070801c7076d3a1427063801d70653210905088d8c487d950ca412637a60fe37d06fd0018840c17300658c1bbfb97f65b04fd1d0e586c1071d40078a01e254a207ad1b9002194c010748c1cfd073eddc1da81bf9664072b41c6976600ca83204de4bfcc079d81d3e141bee0096525041db50052101041bbe067d8fe419723ee064f0494272937512200af098de9c1d39001e22075c91f01ce1201e7207ab9af81cfe073e1dac1bf476133d2fb073d9d941c6437500b965505b901d773f626b0f4372069bdc990cc18e106abc1db1065bfee5482413ea74a952a044800190844142f641a047f403ed91c1001dfb47507a9dadc1cf7 0x11004fd3e80eca548046d9eb539807e81d7dd0cc000dca8505f881cb3b97430905b99de040ed974805ea1ec03fb296017a5013d41ae14bf6fa1a61ab00b076c13201cb677a081c767a706cb8186e778775013cd21dde41d7d29da13d829d0c2016694f8075e81dae09dd9dccaa85d0186c060d81864071801caa42c4773602ab2a9072900074d81975066ec44a9fb97429043981bfc4b9072901a6243406181d4e486c130bd404ee06ca0347306fe01ca6163060c80079b1ef1ec81c65013b01b26874db2b051c01ca3001e6e7bb4ea075d01da607adc026190c1201d8184b9cf3e03a00649418374f6a7d864a052dca4ee769fb64319053c53c01c69070fc010c85813f93f64b077d06dd92c5ed41c7e37b4b206ff81ca4873db1b053d8bae9721ce81a5c943a05eb12d12e52d52dc006f68b8083b93793a3084b84a50c85a4182215d8c1d7e013841b83b29ce011773b7064810c018200c1d6a0618a9f6592814a8072852a5dc004be06b3b52bc074ba9db6d2c123f2381ed6fa06fcc237206f9c1b6d0698c19ef128564373013b5490dc804bb0684c1e2306b841ab17663f8074a41c7d078f018397a00818fb060f55d53841af77e10dbc098498c0073fd2e81ba23f7071f01a74067074a01e3b3b5219841e2277f765472481cec1c9a01d7400754230458021d082017324be2607a1))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1743920b0614e486c1074f8ef01b744ef001e3f5690798c1e657b20f60e10e8075bc1de9066b47841cfd56a101c732c02d880c1065901966641981d3072e4e6061901b7606dc96841cf44ed0648019aa0ed8548040060dd59819aa073e928419705dcb01b74066c01b704eb073f80079cd594183607207c0a407900a8746041dee078801e34079c01ef60f10bc0e3075a802d9014100b641505f8ded1ed402d8c041072cc1c671b2581d270738cb078f45066946e41cf50d1f0196b48252a001da55604f8401b6e066a93941cf8014fc1826071a41bef06bae5cec86c1710001da206090182e53d078e41de77b007cf9ef54993d4626972592810097435051d8025cc4c1071901bea931b20b055893cc05384b94601ad676071881b66066892f41cf001ff8182453706fcc1ca500b6211047bc1be67f119ed91669725d281382ad1bbb7e616814fe0ed54380553658a8101fe01822531065d5bdc290c8601064ea9325ce8112f973db2b053e03b65d601001ce87f952c065b01ac1801de2073b802ea1c8107af41c42e028c2a8ca5fc1f81ef9367206ce41bb97f46ba727073941c791e430182162a0f5ca5db3b072976d2c14f33770a5421805ee4afdbb2e6150a417315a90a8543805efedd4c4241b75431905ecc290c42010feca48069321ce8101eccea070a84308043064f5dfdd0e58ac1 0x41cb5016a81cac06fb01ba6062f01b7007588fe14bc1ba2074f9080cbbee508241536421a041b703ae001d630bb07d061b0fa5fdc0079b01eeb5a6078c03942e81e3c0ec1330fe125076b02f418c2cc19e653706200cb64205cf41d7b581c61dc62109040318c94100cb63604906781da11b44071c81c307316b23af7290cb3218041be708187b076429067dc0075981d2210057f12c0f70678c1d33070edd943ec1cbd0be0b3075841f310fe077fc1d2b060c819e1075941d210a8542805c984523602073c03e019363ef001e730798c2f02c41f2f12a0f51ee06e065e402d8c5417700660018621750719c1e3f06d72206c015e81ce81270f907681cc82e42b819ba52b07cb03c81f325f00750639091da80a4b4061d15f4fa01d60081d260f073e0733ec6aa4ff071980254f59fc1c6906da5aa41c8300b6215041880577067d6552d8ac1064edfb95a040074c018610b30a807c981bd4941d3606a0ba0639818bc073d90e418276bb062b01c22985b64b05a8c8a4e812b1be9fcc8908980075981827075073d02950ca010638c0079981db5078d95c03f43bc1d7631ca01f429c2bc290d077e81e2c07c89ee41e6c079a87c8d8802d8c84106ed41901d35073c418e11c1a92a53c11dc18b96ad46106df4dd43071e419b90749d3d01b791650758dd0e486c1015b41b7b073e43ee486c82c1) (cond (Nat.blt j 29) 0x107bfcdecacc1dd1a419390ac060e87a01b7b073fc05e6079c01f7807491ebd1a10dc73a6577060e81960064a81d72075fa14e586c156a073fc007d841ef25e4067f085cfe54947074a81d227ad46600a5322040294c9012ad42b0f607dd01e7807790fbd8c54079b045bd004210205da4c064382079ece855c81835374064ec1925075e55981cfb37a376077d400629c18b1073f81ca006199e841c02b0294183c30007cf01f6507bb418a65bf0749419f72aa0f33ec076841de107dc520032100053fcfcc182007fc01de400a975604c5d0c28100432050419fb3692af0bd1418380a4210805ac80290c981067f41d6d1c4c02ac1da1075fc18a2062cdf8c1d73fb65439041ba4061c418690619c2dc0061f818a8073d5cfc2a550a016435370a207b060cb725842410018a15b4067e019f6075a01d604edb973209041ba306dfd5365ce810ed542805d07e954b63b04186b071d0007af41fe5073cd6a56a80077cc187f13b3ac12d078b83b43881e2a241fe43371b5201d30066c850cabdfad5bcff01cf2003210305fcc1cf33ba001f32061f41df15ac1393aa12b078b03ac3801e281ccd46cc1fe2181d2e066c036e2060c81c6e06fa023b26335bd06af83841c3c001f31061f01df05ab0ea0bf0789c6073841be71383a912a078accd06c81fe1141d2d066bc26e1060c47d97cc1b310e0 (cond (Nat.blt j 30) 0x12e013907ee579489c1ea1070841e4e622432072cc062436406fd018af2bf138078981fb82261b0077981ea007ae81c2007ddc1857841a34075d81ce846d06bb97521904e181de912b1ed060b418ec5ed062f01dbd062d018b2122001fa807be18881e7e53800a7324041eb70075321054078881a64076d01869072f1f981fb247142d07b901862077881dac062cd0077988e874260cb067075c81d70066cae5fd8ec1076dd6900063bd7f818e5068a019fa1fe075c01ce206ed029c842010645e7074d69325ca810f0972db1b040063ad7ea614c4241543dc1a23067d47e81bad074c40076d018bf063941dba077e83b81faa3fe15ba5f2323380074324040290c9015b0068d81a3a076a9d9870e8076f018a973d151e119dbd6e614c641001f7a07dc41eea076d81df607e98183d072c01a2c6018361c01d50cc14ac068ddee4e8428290769dd8c40c1ce3071a5f854c9d82c14754747005f1077cc1a35076941fa3075f41a33074779074bc1c632bd576462076a42ac1ae9066a41d2906e940062dc290c82010c385ee01db50719418a2017b81fa00e915fec294c82017b6060aa5d4c8641071881cae076801d78079d81c3e985321904183f57043d064d4007dc17a99c4dd040a0801ce606de8dac1d2e7200748829d04201061be1d36c6c1071a01da056d001f6d062e179c1829079c42 0x100196b5b700196a5b5001ee300eda9504007ae129400659803b6610100196900ec984040078c45ac00659403725941001963272001eb6629001eb5062cc0065840326148100193400c975204007fa002a5d481001faf435001ead3f1001fed5ad00286b00a653004007fa818a6001fe9779001fa823e001ea623e001f36007631104007cd0ae4007ccc9d0007cc80190c401001f300628c007d9d790007d998c8007d940190c001001f6346a018d0bbc18bf17a06fe16ac1d2a56a07ad01efc1ae001f29633079e0187c077d55c0bb820a606fe41da50768c1da1241f275f0067952077ad6e17ac1d2f54bb01eef07af418a56360668438818a8001f60632467075c01eae7fb07107f988d10c01ee847b141eec5e3069c9bfd69c207af01d766a1065901dea5b7070a81d6c077984001f3f631069c5bf91998efd90c4241065d01de85b5075a8fa5d4a586c107784007c901f3c07f888c118c1d6c07aa9fdc1b07481b51dd2c01ee4061dc1cea00764270401d085c106967b5f10073215041f50c9cc6c125c881ac18a7001f37063d98a41cf9070941bf9062d0b904f41fbd07eec1ebf07a941e2b22b612ac19c1a0029cc981110f419455e5542731b041a370aa075e41ceb470063899d81e425b8068069a55803d17c41dc19f5001c2267507807ac01a6606681bcd8c0062506fd418b0)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1456a81c6306aa42ec19710728c1dad076941fe307eac1f31fb65219041a245ac063cfd94c864107e8c1f7f5ea2a6067c81aaf07cfc1ef107ed52f98893b81e634225ac003bc3d03d81b3c23c3e306d381aa6079881dbe06ef83d55981c6a08ad45941ce85a70a0801f7e077f92f41fa807cf8b2a5000329c88107ee03cc3c8f84c079819f4193632863c067bc1c6007ff81fee07bb82860532961b061329ca8107dd8fffee544241101df90096513041d24071e028fc07ec93e428f806cf99a7d50c4241669068ac1fab003b01e3a070e8283a0b60b007fb01fa007c9bed944241f653109054d019fc27b077e81ef206a90197a07ea8031d51014f46660c74318041b3801bec19a601be99fc06f9edafb6b0406f76e101bd9898006789fd0006794bec0067901a2d0019b91be0019b885c974a040067832536cec10019bec94d63b040066ca9725ce810019b085c973a040066e13c00066b61325ca810019ab5610019aa83c972a040066c8b880066c725b506c101af96e406bd072a406bc072c806bb43e01aebfb694e4101ae01cbc01adbfad90e4101ad41cbb01ad01ce401acc1ce90019a32ea01ac41cff01ac0de006af074ac06ae074f806adfed9219040065f37258864101aa41d7101aa01d7a01a9c1d7f01a981dac01a941daf01a93fb50824101a881dba0019720ed01a83fb504241 0x403c1d3506b4202790a3ddfa01f670a2e01f2d07ba43dc1b3d06dac1eb7078a41cfb0f40e406f0918019e20a0067808fc8e5bec5ac18b2001d3406a3ff2780a3e01f223828f67e707ba01b3c078a01b6a067edce9ce01cfa0e3070f84ac1f2626c5a707107fb829310f306e0a2dc1f0607ad8032a14010f512f07d941ff913d1e606e941ab71a476d6f467f06e8c4f81dca5ac735a5c942a0650b6c6c1001d300663fb27456d06dc01e2406a0e3127073d82fcc944a02ec1eb206dc82a428b30a092e5cc424112b07d841ff50a3c4907be4423606d8e9721ca8107c901ad69e9321ca811381a46ee13717e1e006dfc027007bf819ed0bf0a3b828af07af898499dda46d802a1508106fec19ea1e9066e019f47652650a7431804183406de9bac00b9fd96109041b3a06cf01ef22630679c0102004c84b800c841c100d1a853a2828e807ff81fb007bd8cd801d4c44167053162a09a07bac1a6513c560101ae526f0739c2c802c807eb828e453807af82079c01e6c063ec5b968c028707bcc19e407bdc3841df506cb48bcdad9b97d828e533362807eb41fe75375b11a511e804e81db31300a73208041fec07ee9393ed9086411bf069dc007ea82f81df206ca01ebc0a388cc14b03ac1db606a9b1db6d2c1065c831d84201160071e81cf6336014c56ac1b3f067e88fdc9c1ea33e62b807b070) (cond (Nat.blt j 34) 0x1066b419f5074d1dc83fe50f6c6c1001d6e0a44392b20a4c829300a0d01f3c73e38c221067ecf1dde9ded49cc428106ebc1bad13743a06df42a1482010e5069844803fc2a6e614864107bf41bbd2290a095791cd419ef0619419a8a5c432a04183d074b81aa80f9c43db1b040206067d49075a01f90ccab01d74077b828eb0620789969418e80ae07be818fe068f47c81bb60679dcc90e9d86810c206bc41aaf067f54e019380029ac068067a82814dc197a0050c19f219f0a3a01d6507b4302a90788d68818e50ab063ec1bb372f07bdc7bc1f37322573ca8db4b0429261f70f80f7060f88881837067a00077a41d6307942e2a707fbc193c07cd41f750a49428e6740150c98106ec18f50c83d41a23189b09ddca02a1c9c18e2078815fc0075841dd0b0a947901ee372e06e840101d6007642b2a407799a081e83842d81eb8072d81ffa06d9819e346007bc81aea06aa01b2c067d94c4193100a8c1d3f075077941e3f0fe06dcc1ef1068d07a50a9d86810a6910f8197206ce99919c5de019f406ba00241a3607c9c3dc28fd1395c1d3d0734282a10a3fdfc01f6f0a3804d01fa90f0985b63b06616d0ec107af41e2f074842d03a81c65330401b6f0a1078ec9fb6b0418ba0a4dc1ff40fec75804a077f418b616d6ff26306eac7dc19e61aa773a7c742a05a931fb6528107b1e9f250a81 (cond (Nat.blt j 35) 0x41bea06a94ba819e6471534069fc3ec2f01f3a06cd01e6c07ac9be01825075f01c6e5ee006ad807f1700a79c1fbb0a7ac5e0f1d67670a0f453fe7b857a5680a185bbc1b3b06cac1b2707d8c1f3706bcc1a680c74108041f760064103041be72e70678d1b94c41a7c0b907cdc1eed56c85c742a041f665ea1a40158c31d0ca010a6981aee06c981f3e009481e4846f09bc9ba41b2306c841f3307cc41a780698819bf07dc41be30028a216f441f3a07806fb01bf007ea19e436950a010da540806e94c86410a3cc2c5ba0287313b07fe41f6d065c81be30075313041e6e0a4acaf81be07297e306cd03b41bee064c91cd4e41f3e07b901f721ac073ca1328ca8107be52900082d85f85a4b07cd01c84b428f207f904c118c1f602bc0a4e8283e07ea81f6a7651a9068ec406ce8607db81efa06fb0506fa9cf88ad1c5cf418f5064c01c06ac1cea0029bd0a5d05f45a0a07ccc1c43c419fa067ec4e05bc1ef9079ac2a50ca011211360b80ac0ad46107cf8ae8293a0a4e028700a0f01fa807da01f647630741a7068e72bae628173e06dac1f6b7790af10306fa402950c4106f99ce889d1b5ce418f1064b01b069c1ce6001e671330a943e2b70a4dc607d85cf1ddc1f65068d81f250a0e41ef50a6e41b5cf526bd16f074e41a200b21e412273406f8c5cc1a97b1dd418818c000543130401d0c4c1 0x107d8c187206291ab08ada88025084c16e1079f0efc0101fab2fd06ad01bfd07d8429790a5dc2863067e4cf019b637623c063bd79c1a6872a06be41b67068983069988a41ca9062899f01b6d6ad1353be0a9210804007ea41ab207cfd1a41ea9062901b6b079e419aa6ab0ed3bc076dc19ab07dc400b040dcd7904301ab52fa07cf9285995d941af616b1360ec12d06d901cfe0c1a2c079a01b68081f201374af6691756c19fc06fb01c2407da819f306abc19a70668c00af2cbe52804d54caa46c1073f0296312712b38dc4029d4dc176266206ac98808d81981f6f578074943070861525cec15819a9065a81bf84bd068a42fd5c41faa00706ac01f392f547c0e717107a94b36e6605bf06bc41b3f0689c1e630a1ac1a3406be445a2074855d81ff75a12f223406407ebdc9018b90f1068f81f65842961b041afc0ca84280418f106fe4020dac42f263d57307fd0293d47912100da734041d250da3208043896e81aab07cd01aec06ce81a22078f82866134075d8196d56f0a1915d4014da16e5e0a51a207ef41f7d069b81f3d06efc1be906ec43c41bad1680e813100dc861041e7e0a1903941f720d79c192a56f07db83e81bfe1396f4732b10b0419e6068b41b2b00d941ca42f40a9137075b00682845f830a184207de41a6a07ce57e81bbb0e4002805c420a181eb819fb0a1f81bee17d))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x44079c01ba6064210807ee508641001a7ba5c764a05f7ab00190282b0a88c28a51e60a6ec01950c411eb72e27b06ac819ee07b901e36546210a041fb37bd071a400611b507fa01f7e070e81af133a501c6406fd01c3206e981b3a07ff81bee2dae1d9c1ab00608818703b3101ba8085c81cba7c19ec3fb0a099706bbc283201bf1bfcd9c1c3f7755e2073e41d794717a4a7d965a041d3407ce05dc29366f101e0054317041fe4070d9d8dff8ebdad01c6006e88cd81f7a0a8e1ad5aedac418a900654110429f70a0849856ec1d7706ba802d084c100b4215041cf1008742404282a17100b41030418ac63b630381c6517c062e91c0fc9bd005ddbc9bc6f401cc84017217f7008731405dc4021c84011bc1be0a3a401d904011e4523543821b050ddd846c0329d060107cc01da0075c15e829ea07ff03f05c85bc1a2b47d07ca8282e43174a652a043299060153b00e07ed41c2776632707dac688287f2c1abc0a58c1fff07ddc1fab73506fe432666f97ef76a0a38c6fc1bb71ac07cb41d7d075cc3e45bc5b5ecc1c3b06c8c1b25070add52a4ac14fd0a3a90dd5d81f280689c030dc8287d07eccc941c2507da4681a8dcca0f258a817ec6a637d5ee6b006c801b220a0820ea50a8115a88287906dc71f65928106dca0f1d0a81767434436210a05b8c1ea20f200607eb41bff72c7e73785e92ff (cond (Nat.blt j 38) 0x443f23a606bd8282706cc1ca4306fa41be70a3bc29212b86f74b70749dcf028a10a3c5efd2b01e98f0eb90a81ba5642b10b0478c007e08ad9e9061e83f03a406bd0282506cb9c9c1c796f966107f841b736f54b5075074947ac1ffb06dd5bd85c01841e428ef001f451ea07fe879c287a0a1f9da25b5cc6810a4c47e820a08c1fb9071d4dd5ed0183d069c5ee01cb322d06ca81deb07784286d1bd1bb072ad1e81b7306dc41e295a9069d95b11c4007b7660a4c031e807fe01b2f06bc429f47fd060b41bf2081c607ff060f41eaa7e3005b068029ff1b11e0077dc00791fe1af641b2d77b0a7c9ff81c227fd08ac5fec183b07aa01c2422a07fd81f78165001e01b2c5428b91fa0a9bdde87907b01abc3818ec3281b0081af006c819fd09c1e2d07bdc18b8069e81963722189001dc18eb6b806aed40a7c1ff01c2063a1eb0a2e01c6407fa8286607ef87a3c762a041c3f07bc44bdc801a781028e51c1b857bca3c742a041ff200dc87104db0580806afc1eed065e800a9b81efa1f6064a41abe36d001c8799ace8f258a810a7a0e331a5d964a061725928187d964a05ed01fb706ae4197406bf019f5a3c872a041de4872db1b046c0006b77106bfc80a2b01c3807ef87b5db429e47f00a7881eec078f81cfe063b81fbc06b8c18b107ec81c346362e71a4a76d92b071db64ac1071e81fe6135 0x400b4708842831141bbd3ceb42a2b0713740a0ec1b2a610999dc1bab2ec06be028f506ad9bd47f0310fbc18ac63006bd8292336d16b241b321f81b906487c964a0490a0c81b27002c9a1ff0a0bd642467506ea4ba81af634eac28f306ad019264f90ac07384adc29211ea064c01da9002c591fe0a0b8206ee9542367406ea0ba41af530ea828f206acc28b223636143b1e91f54af182920002c142e87b62cea41b4182f0a0dd81fd0a0b50899cc1ba706bfc7e41afb5692330c2aab201af23fe09fd8ddc19b0065c47ac1b2833a07fdc00af4cb9ded4a3a806c060b971fc0a0b10859c81ba6437641a04606bc0ff01f2f2310a894db8283506c9028ef06bf5bbc1af21f60a2bc1a35158a8dd81a373671a36e50ec8538041bbc643b10b04183a1f006ca86c41b20703fb28e01010d01e211ee0043a20a880198da4283034b8511f60a0987c428aa3e436806c841ff00c8b41cb8a54cb2b0418fc7ee432068bc7b01dff0029c8a8b2bf7ad08e8019018261e81bf077d81d7a061d53881bbe7ed00298a2be06bd5eb0e1f03f87620a29ceb01afc0a0b41b36765072958a0906fb4700543250457e906daad950c6410a1bc34e5074f41dbd965db2b041d781bb00288a18fd0ea01af80a0a4506fa429232ba6f91ec06cc92e41d2973e0a28c1d3963e3b0063d81ba7110b079804ad3ae0028081ea)) (cond (Nat.blt j 40) 0x4183018e63d5e41fe07ecc1bed0a3c4025900c1d54310907550842410a599ce550a814f907ad41822003bd80ab8818270a4f8c3270a4c0fa0182b075e0025885c106e88282b062bc9dc1d3922006e9c182000952130429b40829620a2e1ff01fe60150ec0a4ec93240a4b4f9418280aafc182406e802829074dc7f81ba57fe062b418220a6a41def07bb46dddd80369d5810a3a01fe64f5007531604329d46014ee4f20a4e81e34754db2b048a400a49029a406b84c942aa406ef8292c0065423047e41d3700542120429aa00390c3419650619c1b2873b72524019085c1241d6c075a9a9828b61b50730b90a2c828b46ea06dc41ae50a48800e228b254fc9a9eb4be81b267231c8182a390a48c286906cb58f81d7123b0a0d450a18425c3226001c2006f901b3906d0a2c000e02687ab2f8364061b820691af002fc7204141b2363b72022706cd4de01a6806cf4192506ccc192a54aa878400be1872667a92f60c406c8820a3fd8e88dc283106ca42a357350aae4553b06db01ac1bf30a2bc2827071061b131e12351ad2220699cddc19242a9064a401460bd2657a82f573400621020402588541075882ab606dbc1c22421068f428ac06da400ba0c9a13f440aad49881c217a5181de90020a6d800b80602250a0d5c2f04ee4cec49072f41be11499c01d0c08164b210a042a1cc2011ed7fe (cond (Nat.blt j 41) 0x12c29a5008543004ef90c820022cc341a5f0bf0ab2ae0020a3a00081bf60030a2c000d77f00034c8e801418660060d08c019d5fb0050fe0040a39c00c29a00020aad403cc5c758969048806fc41bed076e128d5d1d80292e22806fac1ef2fb972190403ee5d410aab829200a2b214e5cac1fb74319041ae406b86a16dd2c106ba801428f00050a4a4014c3f80052dbfc015020fec010a076e400c6076f80089076ec00c1e01d40081faf00707507200612c06dec0144addb00104a818300031297a000212806db000ccfc00c1d2b0031257f00030630022ab0048829717cce8f073fc307c8c7b418a7081cfb3fb060e818e3060f81838004842970081f221ec23578ce4e13d0a9e018a3065a19a01ce60629418e307cc018691ed071e0287e00634a88296f74ce02afd0a5a41afa0dce88cc7c81bf733c0d87318041ce8073e0286627072600406be01ebf0a1bc019084810a6f81db06e9141abe3f6a76cb4b042a730a6ac9e5b988edb941e3f003ec296a60ccc2af80a5900108414166308fccce4187c076bc187e072fc7b02a7f72223c0a6ec7e400a5a16331184d42062e9dd01cf26600a281fec00f8141cf500ca75204286a0a599432f060cc3063e401d4c8c10719c1c796360a08c78c0060ad794187a1ff003d0296344cb029ad0abc4293d27d0ab9c29352c182c062d41ba83ed302831 0x4008306e071069e800d3062e400c2ec1ea30037c99400c19891240030a2d8008293d00e0b668d21b06f94236e2b523e276068e16fc030a))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> cases h 3 6 9 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v873]
      cases h 6 9 10 <;> cases h 3 6 9 <;> decide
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
