import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,true)],[(3567,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013c0875208040137076520804013808751080400b1086510804013107651080402400002fc100fedc40400e100fedb10400c60023000bd000004f0403b72d01002e803b72c4100000017c100fcba40400b800fdb940400b600dcb930400b400dba950400f700da9820400f500da9800400f300ca9840400f100ba9800400a700edb750400e200b98750401403fad941003b828403b6d941003b01fc03b6d8c10041800c70022000e707d00db9640400e500db9610402c02e6184100b00b97610402402a5d941001f802a1d8c1001f002a1d841001e82a40261d941001e029c0261d8c1001a003b6d4c1001a4036e5481002b002a61481002c00321d501002b4036d95c1002ac036d9541002a4036d94c100294035d94010028c298021d940101900db94204007c00a984204007f00db64704007d00db64504007b00db64304068021d9141001e0021d5181001d8021d5101001d0021d5081001bc01d950810000001fc100edb33040000008f04036e4c810019002a60c81017009873704006500db63504006300db633040000000f04021d8cc101f008753604074021d4d0101b00875320405801d94d010140076532040100261c9c100000007c100987230403c036d894100e00875240402401d949010070076522040000003f0402a604810000000bc1007651204000000af04000027c1 (cond (Nat.blt j 2) 0x1005883fb26201008983f6e6201009a43faa62010099c3f6a6201009943f2a620100216b0098859032ea6201004f44d83fb71e01007e43f6e5e01004e44c83fb71601004c03fb69601004b83fb65601007c43f6e5601004d832ea1601004b432e61601008c032a61601004903fb5d601004b832e9d6010049432e5d601008b83f21d601008b032e1d601008a832a1d6010068c32a19601003f43d83fb71201003d03fb65201003f832ea1201003d432e61201007e032a61201003b03fb5d201003bc32e5d201007c82a615201007d8321d5201003ac3903fb70e01003883fb64e01003803fb60e01003a832ea0e010038432e60e010079032a60e01002f432e54e01007802a614e0100790321d4e01007882a1d4e01005d436e50e01002cc32e50e01006d82a610e01006e821d50e01006d41d950e01002c832ea0a01002a432e60a01006b032a60a01002803fb5ca010028c32e5ca01006982a614a01006a8321d4a01006a02a1d4a01006802a610a010069021d50a01005fc1d950a01005e82a60ca01005f821d4ca01005e41d94ca01005d032a60601005e0321d4601005c02a610601005d021d50601005b02a60c601005c021d4c601005ac1d94c601005982a608601005a821d48601005941d9486010058032a6020100590321d4201004f02a610201004e82a60c201004f821d4c201 0x100e90cdfb6d8c64100ae7b658c641004eaea58c64100ac7b594c641004daea50c64100ab7b590c64100de0cafb6d88641009b772d8864100aafb658864100aeae618864100cc4d8261d88641004ab71d48641009ffb594864100bf7b6d086410048aea508641009e7b590864100bdfb6cc8641003f2ea4c8641009cfb58c86410038772a5824100a9bb65d824100a903d2ea5d824100be42ff721d824100bdeea1d824100bd4c92e61d824100cc8b97b6d942410089f72d9424100997b659424100cb0affb6d902410088772d90241008ffb659024100c98ae7b6d8c241008efb658c24100ad7b6d4c24100acfb6d0c241002e2ea50c24100bf0abfb6d88241007c772d88241008bfb6588241002c2ea58824100a9fb6d4824100897b594824100a8fb6d082410079772d082410029aea508241009f7b6cc8241006ff72cc824100282ea5c424100b93f6d8424100b889d7b6d84241006df72d84241007d7b6584241009f4ab261d84241009b7b6d44241006bf72d44241007a7b59442410099fb6d04241006a772d042410078fb590424100987b6cc42410068f72cc424100192ea4c4241006efb58c4241008e7b6c84241005ef72c84241006d7b5884241001f371084241005d85bc3fb72a01005d05b43fb72601005c85ac3fb72201005a43fb6a201005983fb2a201005943fb66201)) (cond (Nat.blt j 4) 0x7b6d9524100eaf72d9524100fa7b6595241008cf72a58e41009a3aea58e4100fd899aea5d8e41011ac8c7721d8e41011a76a1d8e410119eea1d8e41011951d2e61d8e410089772a54e41010cfb6dd4e410088f725d4e41008daea5d4e41011e90b7b6d94e4100dbf72d94e4100eb7b6594e41007df72a50e41008b3aea50e410108fb6dd0e41007cf725d0e41010f2e61d0e41011a8ff7b6d90e4100cff72d90e4100df7b6590e4100eb2e6190e410108d0ca61d90e4100cdf72d50e4100dc7b5950e41006ff72a58a4100e93b65d8a4100e887caea5d8a4100fdc6f7721d8a4100fd6ea1d8a4100fcd08ae61d8a4100f8fb6dd4a41006cf725d4a41010b3f6d94a41010a8ef7b6d94a4100bff72d94a4100cf7b6594a410069f72a50a4100ed7b6dd0a4101080ecfb6d90a4100bd772d90a4100ccfb6590a41006d2ea590a41005ef72a4ca4100fd8ea7b6d8ca4100cafb658ca41006b2ea58ca4100ec4f8261d8ca4100e87b6d4ca41005cf7214ca4100bf7b594ca4100fa36d94ca4100de7b6d0ca41005faea50ca4100bd7b590ca410058f72a5864100ca3b65d864100c985daea5d864100dec587721d864100de6ea1d864100ddce9ae61d864100d9fb6dd4641004df725d464100ec0d8fb6d9464100a9772d9464100b8fb659464100ea8cf7b6d90641009ff72d9064100af7b6590641 (cond (Nat.blt j 5) 0x1522963b62b0403a0a97b52b04037ea97b42b0405b2987b42b0405a10eb876b42b040378a95b42b040376a93b42b0405aa987b32b040372a96b32b0405770e1876b32b04036ea94b32b04036ca9b652a04036aa9b742a040368a9b642a040366a9b732a040364a9b632a040569876a92b040576873962b0405a5438752a040563768532a04057e537652a04057c437652a040336a95b61b040334a94b61b040332a93b61b040330a92b61b04032ea97b51b04032ca92b41b04032aa97b31b0404b6986b31b040326a95b31b040324a94b31b040322a92b31b040320a94b21b0402fea93b21b0402fca9b631a040521530876931b0404ff52e876921b04053d438751a04053b428751a040539328751a0404b2328651a040532437651a040530527651a04052e427651a04052c327651a04052a437650a040528327650a040526417650a040524317650a040522217650a04046cfea976904046aeda97690404682a1dca97690404bd1d2bfb6e1da41012ec9f772a1da41012e53a3b661da410032ec0042a40033ea00cb9860404b34e2277dc987690404b14e0eb98769040271dca965904026fdca96490402a4eba9649040432ed976490404302a0ba976490404a526bdc876490404a3da876490404a1ba8764904047f4aeb98764904046fedb754904023fdc97549040272ba975490404b6469 0x14fcc4da93a0404bec5da83a0404bcc5d983a0404f6c4d983a04047fc8db73a04047dc8d973a0404b4c5d973a0404eec4d973a040477c8db53a040475c8d953a0404e8c4d953a040471c8d753a04046fc8d653a0404e2c4d653a0404a4c5db43a0404a2c5d943a040467c8d743a040465c8d643a040463c8d543a040474a97b63b0406a8987b63b040470a95b63b04046ea94b63b0401bd874b63b04046aa97b53b040468a97b43b04067c987b43b040464a96b43b040462a9b753a040460a9b653a04043ea9b743a04043ca9b643a040661876a93b04066e874963b04063d66c876943b04067b548753a0405afd96eb2b040629db7e62b040627db5e62b040672625db6e52b0405a3d63e52b04066e621db6e42b0405ffdb7e32b04066a5fddb6e32b04057bd64e32b0403ebc95d62b0403e9c94d62b040539cb6d42b0403e5c97d32b0403fec5da92a040438c4da92a040468c3da92a0403f8c5d982a040432c4d982a040462c3d982a0403f2c5db72a0403b7c8d972a0403eec5d972a040428c4d972a040438c3d972a040436c3db52a0403adc8d952a040420c4d952a040430c3d952a0403a7c8d752a0403bec5d942a04042ac3d842a0403a1c8d742a04037fc8d542a04037dc8d532a040123a5c982a0403aca97b62b0405e0987b62b0403a8a95b62b0403a6a94b62b0403a4a93b62b040))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1016df2b6dd681016df276dd681016df236dd681016cf2769d681016c72765d681016c72365d681001829b6c875a0405e0a97b65b040060936dbf92c10018227b5db6ed4b0406f5cb6ed4b040735d96eb4b0407afdb7e64b0407addb7e54b0407f87abdb6e54b04072dd96e54b040577ca9d64b040577c97d64b040577c87d64b040573c95d64b040573c85d64b04056fc97d54b0406bfcb6d54b04077c56dc8db94a04077a5a4c5db94a040569c8da94a0405a0c5da94a0402e3a5db84a04057cc5da84a04057ac5d984a04053fc8db74a040576c5db74a040574c5da74a040539c8d974a040570c5d974a040535c8db54a040533c8d954a04052fc9d754a04052fc8d754a040529cad654a04052bc8d654a04053ca97b64b040770987b64b040538a95b64b040536a97b54b040534a9b754a040532a9b654a040737876a94b040774db6fe3b040772725db6ed3b040723db7e63b0406a1d65e63b04076c6ffdb6e53b0406fddb7e43b0407686fbdb6e43b04067bb6e653a0404ebc85db3b0404e5ca9d63b0404e5c97d63b0404e1ca5d63b0404e1c95d63b0404e1c85d63b0404bfc84d63b0404f6c54d63b0404b9c97d53b0404b9c87d53b040627cb6d53b0404b3c97d43b0404b3c85d43b0406e04b1c8db93a0406be4e8c5db93a0406bc522c4db93a0404abc8da93a0404e2c5da93a040 (cond (Nat.blt j 8) 0x594c8424101fdd0c1ac81b83f26060198b631a059e1fedad90883f2616010fc9838051817a9b8c6f82a5cc6013f7317640a057a97c262d94e81985b64b0662d90e8100d65350403590d410b10b51250a97538042a5d0e01531760b050c5d82c10a95318042150c6011b5954b63b043f25520101f8c1869062c002194d817e86a33ef659f51a56e5aa818a85e75694f717b0076300041d8c42010076322041d8c82010763218040218c8810f87308058e0021cc9015fb0085326041b86d07151516217630a07b4c842410a9721804a840462070771ed53109040343f25ca01975b32b065cacc6c177208721080754c84241521630b05cf65ed94a8143d01eadec59b0ee003f2e5014315a10a97528042a5d52010fc97580549d8c681547632a05188214842010854218042a5d0a01421760b04077bcafed9a040060fb2bf6e68100183c629cadb98a040775cafed7a040060e18a7236e5e81001836a8db97a0407b7db7fe6b0407e6d97fe6b0407e4c97fe6b040060e721ff9ac100183787fcb6a040061d36dbf96c101d8f2bfb568100df325fb56c100186e060876dbb56c101d872dbb56c101e8765bad6c101fef6df996c1017a72a7596c10179f2a3596c10179f25f596c101fd978f2b6e568101fd1797236e568101fcaa36e568101787236a568100cf56ef2b6e1681016e72b661681 0x55098c6c152f08421080490f70ed0ca7548041864a75d32b04076373b5270fdba78069d6d92c1203e8a0fc250858c2c198b741a043e54dc3df2bf6de810ca75280400f20a974180551d8c681417630a04215042010018744ad063e9cbd3853edcf03ac284c0086532041964985b43b06616d8ec1522064e419376765f85a60fcb6580403594c410b00b20b36ec6b0432b31b06616ccac13be0bb0764328053e54bc0190c0c107d1f60e10874308040061a528818a6061bdca91d83805077724064d829c61d40732481003b595415f50795e54bf43f7bc07fed54319046a00061991fdc842f43f2612010a3984b63b0419310fcb63804e06d084310804214c42010619dc891b81b81bd2b94e96d9cc44984a81dc2e94dd88681537641a0550dd86c15f35e10a95438041bc1c2552d8ac1085432805690215082011731770b90fc95380509d84281953b61b05a80046f6f10fc98280662d8ca810fc98080662d8c28106052b6fa0ac0a10fc9738065d6d8ec17ec7be3021cc4201973b21b065ced86c1973b51b059dc6754c9842c1087320805100cb625056f9ac01d88420100032d95415a36797fc01b813f9bb4018c404166d972b61b04800b6530065ed94e810fdb538057ed48c01d948017f1063f58d81c65ced4ac1321650b04501addb914c5882c162a336973b62b041b021cc8601)) (cond (Nat.blt j 10) 0x10a63c329d0e01421650b069d2d4ac10874218040534064e01bc4a5ed95a106fc67e6285be23e226441d908601737983b42b04d0b90bb1401950c410b200d54350403594c810af01eedee14b9ec048e62dd4e81062881a5ecc1a81ac3801868061995ad59558c1b04944a94c9906c1520083210805ecd485902c1ed42109041d818b2a75d42b04329d4e0101ec1499ea03e8032d91415395f9076420805ca2616d0ac166d076410805d881d8f22c6ea0b52c2d83d03d5d0f706b76c0f9d54310904c2b398b731a04183b2a80f653e0fdb758053cc3dde9d4c5902c106b062869d6d8ec1537642a041a8214c8601752b41b04c85902c113d001b1de9599b91998a884809190c58c2c1fe431090402d90d01cb6fe4b04052707643180421d0c60157b26300193d4f07720732b253e63e0f8110065f57b03e9be112c3d83f03fdcd048c3ec1932dbf8ec16bb0e30a20e10076430055c95e039d0753891c1dd96060f434930159c5cc187212101dd9dd1db94e950fc126fe321090662dc8681009721004186036f0ca92180558154283848e9d6ccac1061c004e6773770064cc03f6e90176b00dc97104036a5dc10b70660760b57654f753160197b65a53b537065c1abd8c56fc98e62d94a8198b654a043a43ac3b1c95ba5b984b32b05b715a9d0b923298b642a05d563392cdd9c7060ba62dd5281 (cond (Nat.blt j 11) 0x451635311aa6a71b5016f0183e1b062a0620ef6661b516f0e517013f16017117267c19ed1ce0018c8041437620a045e8210c82010854308045343ec05b7060e45a9d639246ad8943a99846c03805ac4e84ec6b01d07183e98a4985bd4192c065c840ad0fce653219055e06bb2d944241019d8193d23e37994842411d49c0060f16c81834135984b62b046981b868e62d8868116363298b742a0458c4cd9bddb4d31ffc7d87d2952d8ac11c210c8601543762b0662d50e810ca543806d5358ac1380766321760b0798c8424198b732a04c9c0060b818261386e00fdba58041e43a1cd50c9d86c1542761b044ba62d50a81a54b63b06d5358ec10ca5428072bf6d68100182557b0a40b616f0fe17012e16d7fd0e4742a41a05d0bb662d906810bc1746daa89e85e15b818226802d94d410b94018b20e336e6108641006421104021509816f24c426ce643219079908424106a001d43801b4385d4ed8ac10853208041dd0c9842c1643210905dfc6cdd4ad86c101fbd8b46c9963d06f0ba754b62b04199d91ba10c5882c10f30f201fd0b7ec0780b30075431079950c64100543250550d886c165432190591ef6e10b2983b62b04d6a9d2d8ac1654210904e01fac21d0ca017e206e98b743a042cc2a04dc01950c017206a2628cb6fe5b043f90c9946c10639ff950c64100b5215048ca60ed4ac1 0x13e53b3fe532090794c842411fb00fe655045a57e109d8c681062ac18729ff9ac1018841a251f51b61b706ab99bdbf48ac182917c76f22918a1b41346a91631fa1f32341705f5062a45a45006532107b54c824153d652a045f80062a17f4680580196c1b21b306aa99adbe489c182513e76b1b0067f4a065d0197267566f13c13d16a16116316213723806698066a067f1a806974b53b041aa87e77696f700db53104888890894183e060894c88bc0667067e450fc9748065d2d8ec17e37656f300cb63504ee07f8880884183c060814b88ac0062817d47a598c4a19f47b8c1781ea1a81aa067d402ea5dc16b47300fd359e06a85e06a0187c5e816423a303e06b002a5d581233232182c018c30e91380720731a00a95428047d407af238521760b048d42a5486011407e676a417620a0551d8868113f017ac6fc02e615411bc6c5d8183a1ee476017a59b48bc5b06f8196c1e6309e5ca5ab5973d0669019a01e106095fa5ead6ad4f44b9d1b40018725e8061a86f18d81b83ed9c87844c43c4517b17c16b16c17d17e1231bd6a8343f6dd2010e91341431a77630a45c912c0643d6a5d0ad86c112c7287f80ea1be1a3064ec0061bc4ba9d2d8ec10ca74280508c18656310f6b7421090430e6128076754b63b0478c00658c19350dd0ed8ac14c6bc6a86dddfc067e7b673a110dd88681)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x431221231247f313608b818eda2bd7bb0f81b82260e17ff27c6c9f419ee345f4f325064843d86f06fdbac79802be06966c064800064899dc1fc1f02801a4186397cb63a048a48a87e47e89a9b906a5bf89bc9ac1a760a3736583061b1fc02f02f42e82f82fc7f17a83acc5d8828173d1b826b26d0e2669262063f419f81e21791bb019c418ff6741f751be85809a1b8869dbf09b4ae489c19818602281f867600eba95041a3700feba40418f600fec91041d83fa5d20100ea977041dc9902943f254a0195cb63a0471fa0b50e13c3a03980194c881067842a54ca013efa75e63b042905b0bdadd398ec10a9063c72bfade811ae0199c7e9ad45e9bbc6a47a872390b8062dc035909416018321fa1ea23a23f00b98450429e50ed8ac107e0fc9438042c13c46982a5086010b1360063a807212211a67bb0b101ff83a8a9dee84d83f407fdb983209050c9d82c1532760b04014c81410084326042b819bd12e245fd7f1df08c841f7e653209046fc18692e3743b61b041c801fb0053101041866532b61b047f4186d742b51b041b8afb994c4241007f4889fc832d94e01002881b9ac85f4062f0629418b916b062d403f724414c3f65d20116b586c078078803f2610167a7680a76308047841aba06ae1de5c9cec401d8c401232234235061b81832982b31b045a83f208601206854929d354ec1 (cond (Nat.blt j 14) 0x41af4068e5b99cf0183c2f6062b018ba2f54747ae2ae061a1bc01aee6e20a9730804cb0025d0c4159da81a3b2403ad954176336f00b6527041a6f0698402d4c941fe5310904bf03b803fad5414a50c97428072bfae6810e31c294601ae01ae47a42a4060f9798bf41b71732060c8bb019282fc06191f812068dc18b02bc7c1a790c3888a0caa5ed95281002883108420100a9840056983f2a1201ed9753904c98006da9cac182b2e506485985df49f418375bf2f66f106af402190401068e4723876416372b641a0432d90601068cd5e91f07b9ab8314842011f92fb006541304bdc1a37975b64b040065841aba776276006421004019085c106ad0182e5b62ed06d85c8818222bc063e0bb018347b00086320041a262bd5d8061c4187f2ba00b6327050f02fc1aae006432304010c85c1fe432090402d0c8c143e642a046e403f991414f200ed64704e94de42a1cc201ed4310907950c8641069e1a8019e30fd972805b8c9fc0194c0c1068ee9d6d0ec1975d43b0472fc0c9752804325cca012e44e62e60ca975806a16ccac12ea0fca85804067e069f9cf88f9fe1680adc1b2b6ec7ec2a606388ad8018c8401327631a0418680722702b2985b62b050fcafc2a5cca012bc66e1e8064881e40064919e49b42c07f09b88b09ac1a790a66e77b5060dc6b1c849c84802841f81ac18651fd22d0b6 0x47c88ac1b3516217d1f60c84328045c51f850659116436f616f061d91b89d0efb99508641005c18a8e804c75d398ec1400066ec1b3013d2f42b72b66ee061c8ca0bb41aa5234ed75319049d4df401f31ea061c09b807ed2ed0629d8bcd99dec1b2d06ee8187b3353c19710ca972804d900069b0e06cac1a7a76108187906f3418730ab075001a33069edd98c881a797ea2ea0629079c8801a6b3419b206a8d8b0e069c5cf8a85590bf45a852b110187232432328add7f0f1c193a1bb2e80c832080401d4c9c1530007f0ac01a7c0019b1068bc1a777622fe061d01a67241a751662ba7e62e60628078c7f019ae069c41b3b628281a6d06c984cc018c40c1064d660ad86c1257d84063a889c1aa7228272372123d75e63b07f98c86410019ac06c844b8becbe89acab89bc6b4dbf5d7992c10019aa7bf2bf061e41a281bc1f5067d02fc1a6098b752a0419a6069dd880021d4801069901afd12a76b3252f006ea819610f50c82108057b8807a141a6b7320600064316041863432631b04bcc990a9c9a3b5d50e41367001afe47e7660b80f63200075423048ec025d51012360ddb81a7b3cdd03ccdb81f861c1848001afb062cc18e12fc7632fd06e88193947b76b72f3e106aa81a78069901b3c00eb6530418e43550acc6c15353710f04690c9730804da81e825d0ca01097431805b0064311040)) (cond (Nat.blt j 16) 0x41ba43ea06bbcf84ce81af75bc401862362063f1a90eec606cf5cf1ce81af50e237a0d4c9946c100019440c1fe651090419ae0626643630018b906df418bd975b61b07b65d4641066ac3327610a04cdc3e4d8403370c4320806e5cc86415770077dda81b767aa2f27fe4e82370a91a000a9744042a50ca013b332c06ba4ee810c84201060ccccc18ed67507706ae86a802e5d4411322f6009843705ccc6e5e062ccda46f0cb8fec19a14ab1ac0197643af060c0cc018ea06dc1af81aa70d506b94ca25d6d0ec10be0e2001ab9766060b8cb818e806da8992a0ed8ac10c3f2a0e0100751cfcea8182b32b063959b4e91dfc1b6b3b3101aa40b5ed97549041bbf062c98c89a65cad06c10669c044ec1d881828328063888f889403660c81069a9da428dad41afa0084302041a7d1b60c32108058ec4942d9ce4e901aee66737e06d9550ed8ac1d8eb54a07fad4864107c62c22810a88192206291ca01b21360065eb65f952c1972b51b058a001f8543610b0765f996c1065b5894c88077006cf0306f9c1aaf0e36f8327641a04187d0628c9ec2941a741f7001b3a081a75069cddd8290cc818a222f002c8c433333001aa306db5fe0be018b263a701a7f06b941a79069841a2d06781b1f50f822e384069c4c2ee2af082c4b4323320019e22eb2bb7f72f7062c469c021508c106ec43dadd508641 (cond (Nat.blt j 17) 0x7f98c424113ad94e63b05b9400ed0084211041b6c0608cdac187707d06b062bcebc1969060f4192b1753e843337c4312a2064f4cc8e8c9bc19a100c5422056a80064a50b50cc526d37d0c54208040060e41beb1f5974b31b041c77064e01a2e3f201f8d4841837064950bd4ac79c19370e562336d3a2231ed97319041bc5bc07e106f9c18a73a70658418cf6e90648c1d0842011a61260087425041afc06ae93f5a84021d0c817b8424148e43150c201438210a050dd842810be067c4006f8018a03a0064e9c206801ab57b4420060b8010840817b94f70c5410804cbc192c5f83bb0fe2418fa06c00c4324047112956f43214ca013aa333548732a041ab6001bba061e8de819345a5d6d8ac117906ab9eb402a5d501063d0ed54c9d86c116d05421080418243f63f97b00f66720fd984805adcfbbb65c864142a00a97240552a5ca810b10a921080765798ec10098217059f44066fd51d842810a9540804433943f00186c36c064982a443f013206a9d1a1520842810ca5408040952b61b04021484411be009851404006194d9418ff6a73be7b906e941af077d06e7793e458c853060b53dc9982e06bccf4fad106be900e60e73ef3ed101bec0639d08c1b64769767fe532190419bc12b0e4065d97e53b059a407a406b06bb5de9dd81ba27b64cbf8182a4f42630b51ac38d0e30e40be 0x479c90e700f063fcffc19b9065ec1c3f2f03fd190b40065e81c3e53a972a054e1d0a810a9b97421904fad5f41c00053210804314c82012b72e4636436d97e64b04026d3ad95b643a0654ed8ac12e52e40018670af527641a04197a065b84081c32063c8fc819ac07a06cec1aef2ef42c1b83a93282e31cb884a93e81f0863a24006b070c418f13f1066ac2b41e41865061fc196d3ad062e568cbc890698402d90501527610a04019040c108741080418c184182106c881aea1b34264710c8520804ee51b93d0197a12800ed97504ebcec7b5d486410f73b457400183d3a5062c55ecba818c29418e93e90668dcad1881877070a4fb83065dc89d1ad1b45c46bdbb41ae6ed9743905ff11b800b5061060841c270639cf9c19a10a306f061d431c018c85414683ba16e6e0018fc1961070941b7206be94f50a1cc6817f80c5432804ef918c1b152a5ce812a22a62314b4425001c21060d4df418a95732e222b062bc2bdb063841f4fa8f84197b064f419bf06ff46f49c4e9650ad86c10084320042a10ca010eb06dc402a19101070d0800b9853048cc688fd402ea15c143f3a827d2ae065fc19a13fe2ef33e56127b3a500ed955049f88a4e800329d5814a56353f806ce81aa1829531a04eb07dc3f43ddbcb55398ec10038d4d9fc01b3d06acc3f6616017e946b0a10a2943b61b04de94a10c681))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x41d818a0072981966466068804883b8b528741a041bec47e0c85428055b01bbf990ca4132f4f93790fd983804cfc0072841961461067ede8d2e914c1ab14660fd062d418ef071f4ed091e9070067a419ed5f347ba8b643a042a590e010a87438041bf106e9c1876061c84cd1f32a7f9ac1974b61b041c0ca1d0681fe64109044d8191d8800639ceb01c79064e50e419f377b4b224b06aa50f82cc18730f5062b5ccc42b01ff4bd0680f206784032548013ba47200c9724041a2306e815dc186b475006201aa6061c1cc05cc1c76064d90d819f07784af43b73a06390ea41981ba306ccc2894c94e084281061a554736765ff92c170dfe43219047eb65f90ec1002ac18478819bf1bc0064313045d80061a4192f42f6a9306ddca508c3006321704416a427001867064b50b419e7292c47cd4a419a906de81d252cd06ca818610a7005421305a99db929418f4396f8f001cb8064ad0ac19e5212bc7c41b28060fc1b780748cf806cda942941865061fc18b9071acdf802d90c014684044280cdbcf00b6425056ec0061f100c4b98f819b046200187b0668c1c674240ee00c5324047b59d07973b41b0419ad06a8cd90067e501f8183e071901924424066f83802b10b5d991f41878066813067a819ac5b64818384f04614a4537610a04b8c2a54c201341b6f4fe0ca53080440d0ee5ed90e81636 (cond (Nat.blt j 20) 0x11616371149c7841a3306884e982062e41c7206fb81bba06e881b6d47b46943c4be32d1b246b47246f62f1b6001ce4064c85818d83526068c8e94bb9bf9706de41d23066912901a3e12c068801ce026452412d52a52c1374741384704e747242a16d92c116a2653818bb001b6d541b7707485106ec41d31066892881a3c7e4064c019fe072f9498254842010a521080499aa16d8ac17e306ee81b7c00875400418b2526260062d802a1c90100a87420402a1d1010a8742805d3c02a5d181181ae912c0f912d0a94308051909d448c029509012b506895bc4ce42a1cca010543208044f0006cfc706da41b32072a8036a55c1073c802ea55c1065c91c81a2c7b44eb0648019ee072c91dc6bdec03f2952010fca53804c8d7901d03ee10ad86c10772ad06ff0cb819fd4330b200196e46e068a1ec139c19ea072b818a807e781801abe4733824f21f623476877206eec1b6b0ba56a1ab6818a252406e301c81e01d92b0cb4034193575f06af41f439c4a4196d46d0689c19e9072a4d805062841bee06ed81ba206da86a8da8fc12982a0842013a200a832404cac832a337a8b743a055b168000e30791fa240190c541072a0196846806889ea93858681ab846d062884903c019e44e80f10f63282b70f80d2993b8c9c5909a5d99dc071a50fa4fe1ad12019dd3657992c1006064b97e16601ab6 0x117924c26553f069ac19bd4e606a8c1c01bb2074f01b1606cb443b0066941cfd4bd069dc5941a39073e418f15a95654fa53d156dd6ec6071911d13d835ab1b223f1b1075b8fccaf459cdf4acccb12b94812912a93ff990c424137b5f2073001ba61c19a32898d406cac1b81bb0074e81aa94ad86c15620fca528056ce14ad86c1070fd3c4196617453a069991bc1cf8066e12e01a72160063b14e13d41a340a85438042a14ca0136b1601a4001a05c419b54b5069bc1929073c41d90c201081d69068f019e606b9838dce94e09e96070841bb1076b14f0fe49d82f018ec1ba7c0065850981cef6654ed07407606ff018eb53b1a80018f206506e9c1d3106fcc1d78066c85b92ec1960068b8197a664454d01a7806980b06c88e945ac1ec0325488100c982404032615014a34e8145f51f24cad86c106a81aa80260c9816a300c542604f803f44d8ab0a881be157800197363d2859c406becdf96ac1ceb066ad2ac1a6513306aa419fb5ef0c18bf06fd052afe64320904eb1780052913233e474001936164065c18e8752a068d819a84b1069b9b06edc1d37073a12a01a621300689042a5067e0de42062f15d14c179939510a61280a706b0b3063801d2926a001b72064d458d4a41a350739cbd019a74a7069869d6d8ac1068881bef06e8c1b6e3a343d3bc1be3761303e06ee5340bd001933)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1431650b05dc660ed46c10c831080401dab8e070c419aa567068e1380ec01c65694d11f3f994c6413fa654320905791098406ad3f98842413f63a9d74e62b048c0f76a67237a001c2c477071814bc19a5255881a334bb072c0ea0fc81b2d4bd524001be1074f0806fcc19a4561068c92b50f1dc14941d30070841d6d06ef81c3f071dd4074d8d8c196a076ac03ad90c106bec1a2762f327640a050c50890e41b36e542109050881ca422b065bdced1c90a81cbca75b42b050b1680cc75d790ac12a6fe42109040070e01c703433e1e432109054a1ae01af44e2436001bb8074ccb0032105041d2606fdc1d6306ed01c21071b41d2c339065812a019b446e1c6076e403ad8cc106bddac41b3347632746c0728832108601066899d11a55941cb3464470578329d75e32b0403f98d4143e001bb2081baf06ff01c30071a050749ccd12ed2ad3c8e887d01ae76714ff4f7071f10ac8951b55d4006f8c193a4a2066b93fd2cc1c67468101a620075435045bc24b947c36537e16a5e7002065c81af0068811bd59d5a4006eb819710678c1a3f4e3069f45fc1d81bb806e841d620723c19ab71267506ccc9aced85f15941a711c1c64070b01bf806f801bab7432a54a014b63bf2e23724654fb98db75a0400c841016743a00c954280663550a8150efd2acdece815c8e887f55f84a0006ea0196b 0x402e60cc100ba837041d01d763a3068d81b3417e1d380fad1c13915e032150e013ec3a60ca5218040294c8410d088f998d56e16e90828edd0a81668001b6706bad09d3e53e0006fec3076ec1db9070bc1c65066f81895ec1a6c4f4075c0df41cbf072a41c6d4b34b66ba4740fc8438041cf25e950006fe596e0060070ac19bc579069a93951d01bf60718c1b01d6e37b1c1d6c5bc00db7520494ad110d8242b3fc43946742c4b7072f0006fdd76be0d3a91f01c6106fd16e884ac071d55981c29066e9e577069a138c1d6c379068b01b6206b9950d882c1421072913c92d53cd194006fd41bf25b8181d6807184036dd0810709945626c1c3e066dd5d01a654ed3bd075a4dd81a293ab06cfc1ae33b03b23be4d2bc1cec46d001bf34dae9a0709419b6573069912fd1b81c3d4ec3bc071c41981d68375181ceb071dd0f054624b2072dc1ca1112a123509f9950ca4106b857850cd7c4edd0943f210a0142f6a03a8001bf00729904a76b75c1c3a066cd5c01a614e93b906307594dc81dac06c941a2d42f073f818b943106d8d0b90c00075a81c6d581c21066c95bc1a604bb46aed75329050dc1ce6070e139cedce53d069cc1ca44a56b5074f41c2e075e81beb06100ca97604d8598838098c1cb1071ec7076a49bc1b2206a901a2a33f42c074841ced062dbf948424142d06de49cb5d394ac1) (cond (Nat.blt j 24) 0x1070d57fcc841daf2f9073c2a3595281a84b63b051c14ec0060d01b2e06ea81ce5066b01d294c19a80b2067a01db0076d01dfb069f019f006ae01d6d074fc01d95001074901bb1073078c18c57f43f2a06012f4079f6a12d4ec1151f65d2d4ac15ae06490fe1090018c80c13ab00b632405cd000ab43707b4346a7001dac2c19a05a90aa079bc1bf8975b21b04182b06e841cbc0668c1a6b078d81e34074f9684980cdd7d57cc19a57a30c43108041960073849942069c98a01d3506a001db200b8627042981e6b06fd002e084c1074b81b7d066ec1da74e64e7521620b05c074bc1cbf975b42b04bbc02d084c1069d91c800a1079981bef06de4357b067570002801cab074541ded077ad5e8307495ea8643f079941b7806fb95be60ec86c1065013072a41ad5e81c81c3d067b96ac1a7c4f74a6071d5490fd01a600cfd538dba90bc3210c6013c0101c26075e01c69076d4637d070ec1a55dc1ca7578067b01c16a41a7a4f5075e868c6901cf707c068f9680e3ef43b3f10660c8321804fd1ecd7f755398ac1001b41c70067a56981a774ff3ef072901995d41c23075d41c66076c8337a0f9070e15d13c92841cbc079068ec1b390054327056fc3dd5f1784a3ec42967063c001c24070a8c00dc751041c35063571072e52e81ca157206a0679968c1a744ef47e071b53f0fb01d7417d17e 0x1529001a600c01d94c01069a41c019e50ef077c56a41e7e06ef41aed6215fb62306fe58b58a18b01d7a001bc19e40ee06eb81df0158dd8d83074fd2bc2f8cb9ba81bb0066f92e988a5ed90a81001dee06d067897ad7236075dc3b01a2270ce01a2a06ed085d902814e45ff629015075841ac19e00ea068801dec4ba1a473e4b8517a8c081d2352c06eb01ab4066e819605fe4603e85b77720c0077ac1a819bf5e8508cc1d600e906ea419392034653e73727715b206eac19b95b65fd97b632a040077a41a019bd5e6488c41937075c81cfa067841e7f0e7067ac1a37077957d16e0f06b956dded5fa5fd5500a9734041e2d06db8ca82a4c8601078924ed94a8132262e32006e9829819b4d97e52b057dc00779018c19b85e1348b01d6d073d419bc074e41e7a0e2077801aee0065325056cea2d952814305b120c916c1f898a8a9800778418019b55be288a41d6a00542120401d50941073e019f34ad00b9753041cef066d81d33079d02f01dba00654270401950d413bd42a5ac06ae19996ad6a8320192a2fe0c432180588deec9fc06419ae076e819ee4a817272c4a6974b62b056dc1cf042d4293fb0b06f3001de1073a419b05c19ac5b5074b41d3b079b82d819ec076d01db8441e7b06eb81b32070912074fcd153dd65b03b94c1ae05a506ad01d61571515c957b44a6ed97529041aa9))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x153d4e767d6fa67f4e595b742a05cb4045f078d84d018002e5c8c106fcc2d01a2906467446667506bd41e3147d1a15b90a1475077981db2141d3000854020402150481191a01c29064d4ee5e0c85218041a2a6f4374062b99f03e9a9800689c2c01a25078c5a12f304981d0c860143a5a017c061a97b9f67006bc0800db85405ba46070941ba9463547620a0518c255042012a427063022c76f00db95007b65cca410738004e152d8ec16e30618c45e7078a449d30a8067f4192b5f7548721a0489c32950601001ee43d6e8492e608424107894252d06fadddc6110bd398007890488e07b88d5b807606fe819263c19fc541be23e9060f828c1e205f31d4a97c880608aa16d8ec120e959ac01200083213052cc1d745fb001e200fe281ebe256d01c81bf606488b067e1106ef8f941fc19f43d9817f8f90247a47b3a71d2d46001dff0fd241ebd216cc1c41bf506484a067dd006ef4f90183907e077ed7b91cc314c86015ec0073203041a5fefb65c824133e664001eb9116bc18350f906ee51d51d0985af41cf6260572003e01bb8079067b99819841df663f184e1cf0df365f98ec1661001df80f6b972109041d819eb198dc1a2b069941df307a901be306bcde858858898e83a81bff573064bc1a7f0a8721805da08067b95843cd38831508601133974b32b04dd9cd98f98f1dcb65f8cac1 (cond (Nat.blt j 27) 0x401f81d2e50848002941aa8095e41b66303cc1a680a36b406cd1f4e907d079c0fd8ca46c81c87d59d84900079e4b063dc1b81f01e7317107d0f2069d41aa7079bd48c1c4407ba003ad914106d915bd5801c741630668803fad14107c3ad069a4fcc0079b01e41ad4801b88e4806fa81c660ef069901fdac01b306d39418aa7e211ae0fc81a681f30a87318052ccfec150c420101efc506f9c1e6d07f0064213054e03ac1a6007b6ac06cb174e1185a81f2f072e01c62075062981a6606189e919997c02061a9eb98991d98955f148800c1be5071841d018a50666290ea068fc1b2b061ed97429059819a0fd92b97c000e8068f41e1aa41b29512f81c818a30646270097321041b62079a05981c81a6a069f01c26065a98d81cd8f81a603ce07aa4fa8e91ac01e6a069888231060c803150d0106194183d775d97e62b0548d08c4b8cf9ced8868193b621a04183e0a93108058e81c2963d06dcc785d85ce42a50c601524662003801e6113f06b0658c1b01a3920707a88f8daa41a3b075b94e1c8681068d01bda801b202d2d41c41a7406ff80214c8c15644fc1f70778018357b10c531080488cc61c82810a506263b77f63d0c54318040139584c01901b01a6f6345b206cb558558000b9068b81a59e81afa152bc5c84e1512f2a306fe19e51ad1b01ac1a6e09854380402150d010e446f53e5e4 0x41ab53ef6fb07ad41aad17b00e64250436ab076fc9ddbe42f94e1086817e9521001bec12f06a91b6e2601c2a0e10bf2f91ae071b9bbd385388353f63b076ed8f04f1bd5dc9bdde981e8006fac4b81aa369b8570be2f81ad071b5bb9381385bbc3801ab106dbd652410fadbdca07ac40254c9011762f8d95e62b043cc18b3004ac1aa00bb6ec1aa06be976be6bc071e13b01b6c5212fa07aa10b803f2a1013ed0fca828042a03f214e010f500a982006a2d8ca817694fb52000d1a4071904941a7a07a981af445ae1ad81c7206ae82e81c6c7f85b64b06ec6ed063801be2381c200b56e506aa0f89bb81ea806a805b87674007532104276d7e72ea0b15fc2eb0768001a206bc848c1a783dad9ad01c70062fbb65cc2410ab218730a040398c941078a18d400ff069d02bdb801b604f517e06bb8b6b26b0071b01bbc201bfa2e9070f81e7c42727f4fa0e6061e14f4300a9850041f52d96949b000ca854804032a1501548321a041d400f9069b81e7a17806ba056ac6aa071981aae0ae07181fb16a9290c999070e1b81b850e41bb60076210041bf3069ec1e75319ede1b77a77bb3fb94b632a050d4ed1b808ac150c8601079e4a993c41fcff800f5069a8295ad829c1aaa06cd81e7607f062c01c58d01853ace071b01bf05fe115ec1b687e8081a6e0daf8a650899b08dc1b14b1699b4a07b8)) (cond (Nat.blt j 29) 0x1381ae423223307e23729ccda9c01d8c80156528600d63250569d4e81e2110294c86010ec061f418bf06b8c1d7e7312372397fd2e8843b62b041c800708c5981abb0726f906f071847941afb0fb072b41839241abf22d072948b9cb82a1086015360f57254f706e99abc1d3600d652505dcc2a14860146a077c41b326f4072c018fe22f53e00a8734042a0c860157f07e89c88a9a14ed8ac177b23272906aec18b97f91270ed53654a872a054dc01bd06bcc4f81ab306a6f10f307294183106fec19c1c390ee6ff071f41ebb459a4a6b81fd077b1184191c9d4d81ab932e0c52a32a40ca531805c943a8e7f652e006ec1af113c06ac41a1bbc3c41ca3060bc1c7b07af54dc00c840c14636bc27d57d56e006e41bf713a06abc199bb418c1abd07adc1aef0ef0728461f943d3f707af468dc8c1ab50ea6fb359941b296eb0729c18f5217610a041cea071e1aa42f4025cc941073062bc18b77e76b32e6070c7f990c641063a1ed8a8b65398ac16fd4766fe00213506aa8395bd81bf2219806d01aea0616e80ea071f1e070c01f81fd98d3b4a8ca896f15a0013406aa4390bf9bd41bf11d8fd9806cc1ae90606e70e9071edd070bc1c736f44e64e707ac41de06610c24371f36fa1958801b206ba04cc1aa87db983a01c7a0e32fd071c9bcd3953981dbf95b642a058f81bef6c1c2d63f6b4181825 (cond (Nat.blt j 30) 0x5ea5af15f80572749621a05edc321d0601001c01cc1c41903bc4b980a0a01d3b072fc1db1341fbe6316330074321040190c841070e41c3f071858181bf94a1658828106ab880ca8508059c616a5d281743962b0400670690f84a1ea58e81077d81bfb0d9b43c13a5ccc321cc6011327ac061f9598006657f5f17390c8743805bcc3c5ea819386f40019018848838c706fbc387a964a041df1070b81b6a626001f3f0621200e12e16a59281070d003659141760ed943290419aa00184025d88410a9620804f06cdc6071841833060dc1eac0c851080545d88281001f39703a0183c0b81d3ac19a4064f9ce41a38197e842a16a58e81060ac1b33070f616590e81017654201de426a1ed92c1476071c8007cd14557590060dd39802e588c10097421041bf507175a943a0616a50e810779832a146014a65e2859621a047adddd488183f5ec565001f3d076b4e40f34025d894107999ccd4b801d8848100732120401d08481071e0018c84810655bb1650689e16a5ce812646fa0a04bb854963b042942d54f41829060dd2e1dbc192b1e306500407cc40141d750040778400c1de2008075d0025d840201d76007076b80181de5005077e00101e2f00306b94036e6001001d6307bb41cab070a41bad06cec1b211eb16c00dca91041ae00776fe0744dbf04801c66074f01cfc072e01cb206498183e 0x1063b2e508424100943250419ec00ed94505acc0350c941066806a41a307e5072d81f31070d81f2f254e832a50a01771060ac1829078cc1f34704859642a045b59941d32da9e64b041abf0669c00e1062abb6a59241eb421090419a406ba800be1b637b07ca81c2f07ca1d0ca9658054c9013c16c08007ee43067e50072f4036590c10a08c00b8062f41801cab76706085ffc1e2907cf81f2a759421a05d658c6811428700768c1df9759620a04718197c062f9d6590e8106ce41db10728c8316420a04056606abc32a50e01002c01fb27f707c881f367f9078842801da3eda9629042869065d818b8077c81cb406cd1d650c681759310a058e800ae36b07be01efa673070bc2516071fc1ea073b7f3001faa0ab0ad00d9635041cf3072841be55257ac06fa41bed06fac1f3007bf01e7e0feba88041dfa759621a05d64c8681759641a041ffeeda96390419f6ed93209048feb210905058c82813bc759410a0418aa06c9000a20a033f67d17a0760953218041eed06fc81eeb06f9926660708867c2a595201101c737a0546321a041bbc067981be007edcf071b81e2d2dd24c86815000a007e0780660f6001fc1f58a41c2706ecc180258c8601076067901c6c0f4075205081e6d7b07e072801d5258ec1547321a041e3073b002a5506010c8541805db5ff80074fc1ce3081e626b972157d))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x1070dcfcc8b81c71060d81d270698c1a2907e881ca3063dc1bff0b60699c32a54601009751204d6f7073ec19793c1cff0fe0738c1de10053214054074e17b07887c4192e064d865e50a020900d9430043e0014c408127b64c424106cb432a4c601004c41df9075f43d599c3d06da165cc6815ae004bc4b41c2d6ef073cc19711c1db95e506fd41e6165086810fd0f1a85d43b05464c8281079e01b2606fc019ee004a04ac1c29076d5e0619001d0c941859743a04196bd97eb4b0765fb52c1076fc199bc48b545d9028106c99f859721a0419bd0e80028311241210ff581f7f1f96fc3be07dac1901e685d800543230580648d9681a256dbb5c066ec7914281eb8101da906fec025d80c10e974183b074906a5a844063c81d6e3be87a943a0419f17e27e1003ec4803f53079914541920597069a1ff41cf00bc0b607aadf841c24076b81839859742a042686999f81d6b3bb7bf067bc00fd0fb00b9641041db90638c18bd22370b801821973b42b0765f90ac1067ac00f50f7341e3e38f063e90441a627f7073a81ce8009753504025d49417a24ff060f0183a0b1066f840b30b40ae062f81ea300c8734056a83b42b049b000f30f50ef0f007ab04f41d7b06fb4dadc86582c10bb3640c87218072a7992c187a942a0400ed0eb0f0005321205b9cf004321204ea078c1e3200c43250403150d81 (cond (Nat.blt j 33) 0x1060981881b7907295fd41d2107fc01cf1065941c6d076bc1e3106b07bfdf067b41ab506df4930629280193d46f2075047be3700678ff5d4c241576219530a05bc9ec01bbf006946986845f41f2107f941efc00ba975041fea7790c9532804193800fda750769ff9ac107fa41cea064f83654ca0100d97540519802614c41849532a044067a01aac7b20c943280419b5fd75319055a9fcd1ec0070fc1da10788c2cc197b0097420050a54c6810c8420805fe01867079e10a4c428106f8401777f3071c9f881cee066d95d81c3a072b01d7c077f9fc150dd82c16a556d064941ce71db94025508810ac06a88250c4201829431a0423a256706cd01b3c062911b11c40070d41df9062a08650c28106e89de40070cc1ca5077dde9025d086010628dae001d509c1062819b94f002548481066f9dd41ba200e063ccf30ee12b9aed525cca81079a9ad15248428157906ed41aef005906f01b3807ebc1cb0064901c2c075b81df00a1aca0ca93080540ca93280402a58d41009630204024c8441009532004025cc801077f41b356ab105060d018e50639c321502013ad07aa928dac01c22079815c01ae606eb0013a13d13b07e981ca70ba681ce9071d41c23063ec183a074ac1d2d069ac32a5520100975420431b7273060c04cc6c438818e3662549321a041ea6076981b3406ff819fe004e44d9cc56 0x49c41ee4009c3b6508641009bbb64c8641009b01ef7009a41efc009a81f23009a41f2c009a01f370099fb65082410099c1f68009901f6d0098fb6504241009844c80260ed921090402670feb98804023d6b3008f0ad0023b0ca85380402390ca84380402370ca85280402350ad008d032a0ca01001d240cb85180402300ca841804022e0ca831804022c0a7008ac6fc022a0ca84080402280ca8308040226270001cef07e0088c03b65dc1008853b0007e8028401ff4fb007fc032a14810028fc00b96530400a3d49f800a3d8036591c10028f41b80028f600b96430401f700985430401f600985410400739403260d81007cc0261cc410028e700eb6350400a39c03658dc10028e800b96330400a39402dd8cc10028f400976330401e7069002923062f001e500984310400a2ec036589410028bc1aa0028eb00976270400a3a4025d88c10028e700976130400a3942dc0071fc1df7079d4ea8d752a06a2d90a81063a5fc818eb001f311b207cc06c46d46cc8a81833071e81f2e481e01ffb7aa38036a5cc100eda91041c7647a071d01f3707bf8036e9481064e5c9418a60fea548041d403aa544106af41ba500ed9570533436e06ea76dd681063cc0071d06b46946bc6a910ca842804036ea00106e07fc5f8aa35d528167a56d5794a457a0ca8218047d0007c906a0690680507fb9df41ab1)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x100e841bf200dfb653acec100df11e4037b6e100de99fc03796ec00de17f00375a87b63b04037332e00ddcdbc0377849753a040375849653a04037226a00dc4ce0036d3fd00db0ed4036b47c00da91b40367a87b62b04036507698036487a962a040367854972b040365854962b040363853962b040362843962b04033f853942b04033e849752a04033d839752a04033a849652a040339839652a04033523700cda0e5d0a8100cc89b40333839542a04032f859732a04032e849732a04032b859632a04032a849632a040327859432a040325852961b040324842961b040324829751a040320849651a0402ff839651a0402fe829651a0402fc829741a0402f7859641a0402f8829641a0402f5839541a0402f4829541a0402f0849731a0402ed859631a0402ec849631a0402ea849531a0402ea5e200ba45dc02e51e100b96125c868100b920e5c868100b80ac002e0849621a0402bf839621a0402bc849521a0402bb839521a0402b8849321a0402b7832960b0402b4849530a0402b1859610a0402b0849610a0402aa076a402a7076b802a6076bc02a763300a981dbb00a8c1de600a91af002a3077d002a257000a841e2200a801e2d009f41e32009f8ef4027f078e0027c078f4027b07998027a365009e41e6c009e01ea1009d41ea6009d97c4027507ac002745a2009cc1eb8009c96d00 0x16be0094320054a50c6810a3e8ad41aea079914a4c4281001d2007af01ffe0e80f076f0749828f83306e9001ebb1ff070ed7983070dc1f2d06ca4206cadcc838418e5001f2c07ae87f81c3a5e50097520041b276e0070d430638c2fd2d01b7906fad0cf59084241001eb707bbc1f29066c53bc1bf10c1e2b46c067f0025084810028ad06e201af1067dc4ac1d6b3b206f9c0077801eec068f01f68070c02a3707ce01bac07ad01f262b2069b48ec2b6d0a2b0282e06d060ec1ae80a4901e62442a2f0d9754804acc7a8ac81de3143081aef067d419f75b7067e02a68077fc1afa017f81a236b50b0001eb107c8c1a21062ec1c37009742204c9002af2ae079841dbf0a8a81c250708c55fb441afd0f10e90ad068b545d8c2812730c94108050a54428107980c800421530b041ae65ad0c942180448029c1dbb0c841080549d8c2810ca94180506548281001fac07ff8287c070801ef6547630a041a2006bc8a801a2206bd00215090106dd81a201b90e47b61af2260a4a01ea0081b66001ffb0a1e41ea107bcc1c21076c43067e01df1219540a0419e5017adec01aed075f403b567100ed1ca803af77700ec01af900ecc1afa00eb08d003b106c8803b0dbfe65a0403ac06ca403ab76400eb01b6d00eaf6dfd92c100e90ae403a666500e957d003a473900e8c1b7400e80db8037f06fc8037e33e) (cond (Nat.blt j 37) 0x10c8732804186d07a942f01db9371009a082f60a79c18a406fb14edda41a2c0e207ca8fe03a829bd06cf46a1ef01a230a58800899cbd42a780a9a0406aec1a2b0c018bd06902d9fa018a900506d81fd81de50778c1be9061a418267666f013b1a507c9c29ba3f5002a750a9941ab811fd49909981b290a963280418a607c942cc2f41be776400286c072a018256ac068a828002ef07edcf44207f21aac1ca700bb81fb63902c2a710a0c8197b0075436041dfb07bbc1c6b0d97438042dc895cfc0214c901066a41bad06cf422e42e82e97727a01e0001bac075981d680669019a906fb9fe4292806ee9dc5d52d86c1066a97d81de9071adff04d40074b8ba01fb020a142a6d07db81be207ba81f220a9ac283e0787f07bc6a40f60d97328041b392206e4d75e43b04025d4881077957c9fe01d2f13b001fac101df207b981efe0a2a8196c43706692d0c842415e42e1074d41c7b2bc0758429390a2dc025cc581067e14901e38068a01a29002869075dc1aaf0063213041a2456107b001ef9069a41f750a9901f6506ee41ee10a294afc8f41ded388942dc1c612e45ec2e52471a60a0ec2941d256396eb081967432063f83b429374bc06ba41bf3001bfa077b01ee007be01a6807dd08901c605eb208f02d81c3c7fc0a08828a4737147881b3062a1f40a5981ebe06e901bfe6e1077c81d2a 0x133a0aafc7c41ae40964328042d90ca01068d87a87a41f740f127b0aeec29ff0a7802ba90abd42ae10aabdeac2c341ced418e607db8ec9d650ca813e60a4e428bb0f3516430a053dffacc8641434feb3109041e7c1b107ba88590c2813ea5da001f6607ef90d01db61682237350ae0018d227525ea018f5083f5cade901bf3001888062f8cc019ea0e30857a3067b82ba10709828f80e4064881b3c00cbd0c9886c10a2d819e8067b860a7fdf0602320a7d47c43c43fc19bb06dd41b3a0e20819ed0b306be81b2a00296b22306c805941dff0628c03665231029fd78cb0fed0d802e5d141b943219040289b4ca5a3630a9c02aac101aef3ad142c41ba7067a50c9906c10678829b00ade42ae50a9fcff4c77b0e00a7bc24323a020efd0729061f82966077a81eb200826b3273610a9b8025d514197432190560aaa01aeb06e8cfe82fc2b429ad3a90094323050ca586c10a3847e7b6a586410748019e16f900c8520aa901ae706dfc2abe0a90a6a422653a5066ecde41ea70a4fc19e06f81c1cff0a2fc0320449c8010c84c10aa882ba40ae8828f30a1d41fb50af2600a2d5aec1e3f7c9f4c2ca06b94e8c29c1b7d0a69c2b700aaf02a76772759632a041a34759210a0461af0a790ffcddc4326410a05bcdd64c8281073e428b9007c42966752941b041ea7061bc1dbb002a6f06895fb1bd42964)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x12310c2bec074dc1ff106fe42c2c0a4dc1b61063cd406f8029750a3dc2c260abe09dc2c6e0acc81bb1602bab068069d565b6427630a042b63073a0d845f9606f8c18e806f8448000600a0bc1a4de510aa9018f1121182a6023422e1310b90c87428040321d1012f5168061c9d5258ac13e00829700a3c81bb406689fbc02e75ef436072e5e8406c282a302a7f063b03f029fc0abac2b3106437448182f24b981dd1d90d40150c98177f072bc1cb300b9435041c5d6584281752961b0429ae56d6b185a942a0616a4ca8177dda9e63b05f9819f600a4c2822102a77063903d029f42250ab8cc0aca4db02c290a59828e82bc759630a048dcd6f64643fe072ac031509015a47ad06b8cf0638098d001007ffcda42aee2200abb0283307efc1be70a906cbc18e1eb9753905ef8ad829620a3902bf50ab949902c3b0abfc1b7e00c8544042b77525d6cc6c10acbc366b16a0065215041bae062cc1bac0eb001d82ae907fa81ab6065c018b006ee00281ff90753630aba01fe90ab981ceb7fd08282d06f8428c1b29062ed6e428bf0afb82ae0068f41ab50091fb07fe123620abfc2aeb0aae42a6d31d6590a81062e41dad00a9435041fee0e80afecab8293a0a2f028fe0a7a028fc754932b07b6a50e4107aa9ba5d65082813be6a9426310a041ab53eb0a6c89060752931b041ef3062c41dfd00a06c (cond (Nat.blt j 40) 0x1063801cef7e217307ad403b260c3241e47bb107a82887a02aa307926b0e446f4b416c0a9610805f7bd0a9e01aa00a7bc1ced2a0067a41c2507484216f171065981a390649c182a07acdf800062f41a39139060a41cfa067e405493210e1064f42aa007626807f2a50a3bc18b946c4b11741697297bb5700a9d81b76069f89cae5d0c6410618c1cfe0658c9d004c72ff3210bf06fe81bfb064ec2a7e07407d2b17b05aa213816e52bc01d484c106ff02aab0a3b0296e32f3317ac067ac29ea062fc1b7f06dd612a5ca81527310a04021084810a8841a3706ecdcd01cb5478061901fc19e17e4527431a0400b906fd02c7e064d42c640a68429232f71c2bf815ea969003214901122526310a041bee2fb23a27e062e01ff50abc01f6582a961a05e909e803a30b0f8293f07bb438cc8428ad0b5064c41a88f06d41ff313d85a962a0440a9a48dc013c0a2ac28fd0a5ec2cc1bee19fe0192f06823a0a0dce841ff70fd0f606fc42a548201084e81cb007fc07c06c91fc1bf2071881ae44fc078e000b0e828fb06ed429f10b11029790f406fb03ec199cf82a7023806af43066ac1bf3008742405f8c8d9e801c747a147d1a91e406bdddfc1c81be5002bc1beb0a29c1bee37d0b0e029391380a97518042a6d0630a0e81a7806fbd6d9fd41a760ea06b816dc5b01cec00188283137b0ac808c82afe 0x10a8901ca817b061b41ee4002b683e50f70b50ac2c18380fb0b0d81ca70a6b4292b0718c20a3bc29a506eac1bef070cc183c072ec1cf9066a41ba0068cc1bf6072d41a220619c5b81a730619818f20a88c69068c197a069b41c37064cc186c07b8402818370b0d41c623e407d884900214c8810b294021cc98133b0b2842a428780f40ad9c9e42b6500b632004506fdc3082c7c0a6edb0a8cc9dc1837064e41f02b780b1b02b3e0aea81f81abb5fc06cfc1d2f06d85b984f07947fc1c2a070a0192f1670040ad8c3c863390b1fc1bf7065d45060cc2c31070f81ca2078a81ba6201c2d068801c30005060c82c30070f43c42b620afbc5a0aec1caf07806465d6d8c681002b600ef0ccd82c7c06fd01972009753104182f0b0b41c3a071f82938078981ba2101c29072c9d0ca885e93072b1fe459400ed3bb061060c81c2854cbc4071f4bdc1cb1076853b8a845e4297b75b632a0656d8ca81072a419f9685881c2941fd8079232a0ea0709819660a83b8307a829787e1075d8a33b0c29f6264060e4ba0edc1ac5f8ca5842817310050e87019643b640ca07a02976075d02aa707d0a1b0298300b973505bd81a0ad02a7c2b317b7677e1063885cc5b41d2506a9019ed00399a0658830a5d8ce4ed0e3261e67bd187b02907a82aa5065a539c1a3c007321304ac8ac4192906e986a5d941a8182c)) (cond (Nat.blt j 42) 0x1075dae5d0ca410018110c1c2f5819b22e50a4b8af8ad0b901b37070a023a22f62ed0a3a08066f81bf206ee979d3857d53b807c1c2e2b306cd8292354b8c1c272bd40014c84c1061e41a62071c07f07183141b266b400c8534041ce3073c5ff06a81c30078cc1bb71ef6f701c070acae922e0070907e843202b006ccc29202ee067ccb881877341a6033332d0accda2a0008531205daddbdfad7f01c710a8f41ce1073bc1bbe1a86f51ed57c078cc6cc18b6071cdd941c7406ee41c7201a070a4ae102be070887e02061d419ac0abbd358b987ac8141ce07f9070b5fac1bb41dbd000a88429a5066dc1bb306ec8061d6d90e8106ae01a690a7fdae419b55bc00d0c85318054dc8428106eb9bb804c2c271a07a92f332c00eb975055f3add4ca41073940401bff07dd01c610692c297c2bd06ac47b8bd052e22b600da97004aec9068c8186b17c17d06bdea36dd6810fda83804900c06fec1f701cae47a801d4c8c10ab80297706fac1c3c0640b2e4197d073941df90c8530804206199ee82a2c06f85a801ee41818b80ac841a2d2bd0093700a8c4ac0292d06ee02b20063ce0ea58a8100706fd81f6b006521304acc790ba829720a5e81c377c1c382b82ac27a2b2068a4186206bf418a606bb818b40a3a81a6d7301e683a972a04bacbf02afca84b62b040214c08173306ce9ecda87f9908641 (cond (Nat.blt j 43) 0x1072d41cab002981cb1064c0196d07ce81f60065f419342b206db4287e0a965380400a464ca429785d633a073982b73529347098ed8c01b2c6390028cc80a30d5ff541ce50afc07bc2aef58ce41da3158e01b2b065c53c4cf429a3eb94329041da6daeb97a053b81db11ff74a961a054b4007f2923bf33d0d0257ec2d2d2fa454b53ad380007e2513be14cf0025084c118e1d7e4f072fc2b6c0b3c0ca8ccc2d2b2f8753972b053901ba13a32ff5353330065423054d539018a24bc6304bd001e83117d8c072f02bfb1e60ab98d327141c2c316210a045848c18b85625201d7d1829f54e11cbf000789753219057cc9072e42bf81e30ab8ca3243b7753942b041bf0288b4cd3b6a48641110d8842814bc37b2f73220642108040759430a0418a10a5c41d75001c2e5d4ca41072c42ca4753962b04beceb82cfc06568b753921b04cac006c2f10ac8419be071f81c3b0b3e8189d3cd074998b40214c84118ec08a4cbc18973c2ba16a5ca811818828620a7c180a8c9fe88e4ad81c2a77e0a9b01e3c0ad841c21063957541ab15ab6e81e14fd83a942a05a8d086582c1537421a0400b3d0e98bf0bcc28ee15d48a537620a054d8842810708dbe8b8cc882b3b07faa0ea586817f32fd0018828ea2ef2f82245284e30a4882aed5be1bf2e106ce41bf406ef029262e55e94f01be7b65f706ba97e41b64 0x107dec00e20658829bc06bfc1d60235141f7a064f0eb019f4071c4b80df000b1a8db41974eb97219041c773a00ab886114f9ca5946810a7cc1ced067bc2ab1072bce077c41d3d063c429e31a12a54e813303b300d988bc2c6efeb51090400bb6f2065c01c6a070ac1c6b06adc1c7b077b41ead0c8430804193507fe800b973206e14c2c306da81b7708fec18f36f30b0d0819001bbc2d6d0aa802a240abd81c7706d941c63721071901eaa001b09082d72063c429713390a9fc2a230679d4d4606fe41de90a4fc1abd2f91f6002d81ac800b9755042c3e0b0c2e548424110ed81ce2067902aa600652030432a5d201073a81de4074c02a7a073addecb37807fc88fc1c74071cdba81c7207a9000660c2a630a5ac8801c6e763071c81f2300e5425041c70075f01ea26b46e806db01ff606db81ca06ea00cbc8889882c2a06bbdd841cbd1fe002b8fc41975072c92dc025d49c15a00a1b42c280a7e42a3f3611019bd077e41c7d073941ce6068f8322006bb5af652d94a8107fc88e41daa065ac00ab072bc286b33f076f5dd0394dc41feb238071b41c6c6e3071ac1e7d002a9c8db8429300065425041b3a071ac1d2706ba41b67071a87f1b8c1c69076ec1e7b7726e184a952a049a0db800aed02bb20a2d4bfcbf819e30b3b82a3f0a784296b06de01b670aadc2a216f50b4f82c22081b706ad))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x51349004a02a3c0779829b4072e82a7407fe828ee0a4982ca30b18c01d4c941539752a04bb03a5d4a01439752a04014c85c10ca9538041bea3fd56d079b81bb00b0b4a005310304507bec19f4ed75419041b7e07c983066e01be70097322041f3d4bc002a380acc81e646e4003f428e30a8950ac19e70c931080424b907ce82868072aced404bd329510a0419730a188ecc00f906f84f902a2d076dc28f70aa8c196d0ac9c2afb06adc286330b2019e300c83240419ef2f84f3ed75109042aafa8d753a041e3c0ad88c9828ba541760b047c4ca5042810da9328041f2f003c81eec07bbbb5d50241067901bb80054100041869001d3b23f0c1ee3003b82afc06cac196307ba81d3a0fc83280400ec0a6e82841a42d740b1842bed0a9e029f60a5e828ec074b9806607cd9d942d39501c7e0a8e01926062ac2da30b19c1cf73019b328ec84981c2320637423f0b1e419ac56a150ea5ca810c19600abe41861078a43f290e01005a4287d2b3074841bb1263068d000669c1b7b078a01ae40abd81d200a1f000e77603ad12106ff8307dec1fa1066f819752ed0a7ec2066981b7a077e41ae3001b7406cdc19f6072d80066b0f9cdb828bb2340a1e7f9508641073f08fc1ae023e060e01b7707df81b7b065c800e3066a818f20a08c1abf0658c1cfb089c0f94db08c828790a1dc1932068f019f5268 (cond (Nat.blt j 46) 0x10aefc2a3307dbc2a6d4632419e51c0150c801066801fae060c82db106fdc1b73142a7807888bbc1a230084324041b7d079841c7a0d6b95f652d94e81064d41cf13fb005842a2f07dc41eab07ab41a21778076f41cf0079b42b6306bf01b6e37c2ac068e0016043e0a8b81f6a102a6806780197c0054322041fa90b6b01bf206db80190c8010a8881ea00a4902bb80a3d028ee332071d428f22752a9578068d41f6e379004f429e9073bc2aa90a48d0702833061bdb242dfd00653150428ee0c2daf0a5a0296a32207de81c244f9329751a0401829e6073b02aa60a480d642830061b06e828a00097430042c605a34428ed5a400b6520042ca90b1e40195054100b5425041ea2079f8a94c8c1cc1bfe0788828ec06fb5807de13cc00a7841ce73e22f53fb0aa8428271828fb2140a0ac18670a9a4e063f8b079c52b42c6007c0ae8428f9082b373ef06ee84079fc1fbf5a00678c7dc00a3e82a3c063e019e9439520a041e7f57e001bb70a2801e7c439210a055f000b1950b40365c881004b829ba07380eecbb0fc82a7a0a8d8025d4c01063b01969076cc1db5066ec4902b79539210a0418bc0a3c02b2e07ed8287a004ac29b706dc82a3f072f42a7707ff428f10a4a42a3300954300490b0c55d42820574060f0250842011c18ea063c81b7b0a98c1e6f4352f97a706fc42d3e065941f23 0x42b66062941ef407fc0c655028157c006b029720a6a82b360728c1c2d075f42a7007981107bc95ec2550c60107fb41d7df643109041fea2ff00296f0a8d42b330a00095437041fb8061d81bef2e9075e41bee009541204efc1f330b32e600698287c07ed0287807707990296c0acc02cb1195d428a03f00c1fb62672e706fb0cc41f3206cf4b95064c8281002caf0b7cd388250c86015ee00c8434041eee07bb03060b81dfe072901eae06ed800acac2bbb18707d841d720a594cb01f7b0afb519c1be721ef81f9950c424100943120400a1d0287006f0a5902b2847c4ac7f40c9321804d8c287706e8018aa56c3e3009531204c654828146a075b01c70ed7520906129d4e810acc41bbf07aec1ebf366369076c8207ad41eb37ed2b74d78c2c7e00293e0a8902b2206efc706f1978c2870002aab490802e250b3b802594c8107ed01b383230d97538041d14c95901bbb472009731204d0b1ed6fc1ee07ab0b1fc70a1a96f84074074f4c65082810ae842b2b542760b041f6e07ae1fa0d8800c2bb3081f2b07db5df99fc07e606098cd8ee01b73012c5bf8ecc1f290609400acd82aba07fc01aec06dd4300b6424041c2d078bc1c37002a300064203041eb1095420804de3b5d50a417ff07d8c006540706dac1e660af7bc06e850e5486810acbc283d005981d2806ec81fa406852300594292b)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x42aaf07fac29a74660e05a65aa5a75ab7a6086e01d3a0799c2bfd065fc1db6076bc186307ae41db5007802ab836f5a35b036a006fc3d02af3079f41ec2aad07fa429a50a6f42b695210a2c4df528c70be5a40b30ba065f80254c8c1072d41be1079901e660a2e02aa21b51aa77f0b0a81f20539720a041dae3a90a68401c84041077d41fa00aee94e5086810609150e5c6c10a2c8183807af8dd9ee001b90ee0a2ac2a82b630a99429b70a5fc2aa707f8c1d42aed079dc18c2ab30744b70a2bcb06a182cfa0b3901ab60cd901bff601d31069a01eb707be41c66071901eef06da01c6a32962456e061cc1f23061d02829078d41fbd743b52b041ee4006dc2c41cad0619c1bba073bc1ef33fda7c841a0552f54a5843a71b043006d02aa207f882b3e0700aba01e720a5e81fbe06f0a2a81941faa4b34f6372178074b428a60a50a98029b279f902abc0c1fae0ae072ac1c35074b81bb70a9e01e680afd95acfe81efa3216bd072fc186e6f5079f028e8077b45060ac1fbc06fec1d3006fe8010c408107cfcbc8006a0e206a94207be02b6a0a9d8c981c7b071c818750b4b4187400255086012f7070bc1cbb0a3982b68324071e418730b4ac1872006bc1fbd0a2842813c4db42b390a8ec29ad0a5d41fb90ab8c1e6d642aa906a0afad2173287341bf6102d2407ea41ca40054312042f81aa1 0x41eb40b10a0d0e8d7941c3c0a3282bc1dbf06dd01fb00b3f59841e02bae0aef8186c66007d881dc1f3c0a40b484f982940082c3112a0b10ab8c1fff5250a6ec2ba70aabc2a23364076c829b30b5c82e680b4e018a7076d909c2882e640a19c59829af5e407b8428ef0a0dc18a9073dc293b073070ec282507e84cd8cd01c400ab8890065317041dab0b6904a02bc1ffd5230a6e5ca81d7e182d360b48002d50d4107ce830b8ac2ba40aab0d842bfc0a6c82d7d0b5bc18a40a5881cfc0af8858c2866073f428f007af829280e342f431072b818a85a7062941ff60a4e001d0c5c1070dc29ad07df4cc000d3c81f3c37d63b075a10e5946810029fc4660a0b0fc96f418a493b651a041fa7007b04842a02aba07fd93f029b20a7a82a780add82b2007aa829c1d9ff0e0aed02b380c2d610e0078377076ac3ad3a41d64075dc1c220b463707ce01c790b3ddb06fcc1fc1fe60a10cb6428041f01cab4ef0a3c58a801ea302b360aec83fc2b740a6c02ab807fd02982afe0a507aa029e80a9d81ce11a6075902aae281ff807cc14983254c201437009530205080254c42014f3079fd2f168c2c234e40a0a41877061a41dbb005430304553e07c881f200b0c8c943250c2010a6a50654c28107fd036a50601002a6e681c29060007843d829bf072e02aa507c8c2a6d0c2b2d074ec2ba917d0abd41e7f) (cond (Nat.blt j 50) 0x100631c061c8015b0a688011a0cb6328040095ec050990b07ef002d94d01070c0ec800d500963200400968801cd36300907a800202a3d0070ad980182be7006341e36005301e360050bb80014a73f0050b5c40142ee10062340a5e00142eec0040bbb40108c40194c8c100222f07088022e0ac892cd8067ec01d8c4810a963180430a7c82ab40a8887841df43ea6721bf0bac82d790b6841ded079b86739652a041de44ac012bd43c2af80cb6318042afd0788c19f65f8082bbb0ab8c2a3707b941d2f0b9f02d36079ac1fbb073b02e78101dea07c9429e30a1ac5066b0da81d2b0a0e4296f0a7008a12b52357dc70abd828660065313042d7c073f82aeb142cbc06de65ed8c6810aec01bbd08d9c283607dc9590600d4aa3d0ec2af31c1f233640097410041c2a0a00afb028fe00d4a80abc59a41dad0b5c01e6500c4a70a8882a200b5bc6dd9a002212c19ee0719c2d764a6197c02aef0a68c32a44201210d13b42af4077e828620668c187407bfa52d8c6813600094102042afe082be64b47300a3e01c7f1b11ea06107da01b700fd0730719401d2880258c4815eb0a0f8197f0abf84430541620b042d6c071881c41def07d841ef35e46be519430a04300347e0aa9c2aa50b5986b98fc06bc070c42d65073e81eec011f02ae512c0ae842aa30a7d429bd0a0842ccc1402594c010f50c24f8 0x400833108c00d538a241801885686dc00c1909f01aeb00330a781a418419074c7b800cfa400c2ee80060686c1e310060dab9754390401191981ef004064421004741bec00306107a8c00c80a99c0082a360083877c926f5c510c075e98b01b3600972120428ac0a1e02c200ae882a7c3bd078882a2e0bb842d7b06af42af2132076942ebd07ed81d210a88829fed74e53b04e9029376a706d90287d4a800413d0077918c019d33e))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
