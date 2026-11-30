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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,true)],[(3567,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004b02a610601004f021d50601004a02a60c601004e021d4c601004902a608601004d021d48601004c82a1d4201001dc3b710201004b821d50201001cc3b70c201003e02a60c201004a021d4c201003d02a6082010049021d482010048821d44201001a818803fb6d4100228006706400edcb404006200edca40406c03fb65c101e00edc9404006500dcb9304006300dba950406003b72101002f4036a6101002ec032a6101002e4032a6001002dc02ea6001002f803661c41002f002e61d41002e802a61c410021402400002fc100fed630400c03f71841004000004f0403b71901002dc00001fc100edb65040107003200089002c4000023c100db9640400ae00db9610403402e6184100d00b97610402c02a5d8c100900a97610402002a1d8c100600a8761040101e00261d94100000003c1075009876304006500cba5204006800a985404006600a985204007600b875004007400a8754040072009875004006f00db657040000002f041b4021d940101400cba420405c02a6118101500a9842040700261d1c101a0098745040600261d0c101f008754604074021d510101b0087542040000005f04032e8c8100400a9836040000003f0402a60c8100800987370403c021d4d8100d0087534040000001f040261c8c1008008752604018021d4901004008752204000000af04000027c1 0x46fc3b725601006f43b721601008f432ea16010078836e61601005cc32e61601008f03aa61601008e836a61601008e032a61601006bc3b71d601008bc32e9d6010059c32e5d601009883b61d6010098036e1d601008f836a1d601008f032a1d601007b432a19601005fc3b729201005f43b725201005ec3b721201007ec32ea1201004cc32e61201007f03aa61201007e836a61201007e032a61201007c432e9d201005d836e5d2010049c32e5d201005a43b715201007a432e952010048432e55201007a82a615201007e8361d5201007e0321d5201007d82a1d5201004ec3b728e01004e43b724e01004dc3b720e01006dc32ea0e01004f036e60e01003b432e60e01006d83aa60e01006d032a60e01004ac3b71ce01006ac32e9ce010038c32e5ce01004943b714e010069432e94e01002f432e54e01006982a614e01006d8321d4e01006d02a1d4e01005ec32e90e010048036e50e01002c432e50e01005e82a610e01006a821d50e01002ac32e60a01005d032a60a01003ac3b71ca01005ac32e9ca010028c32e5ca010028432e54a01005a82a614a01005e8321d4a01005e02a1d4a01004fc32e90a01001dc32e50a01005802a610a01005c021d50a01001c432e4ca01004e82a60ca01005a821d4ca01003f01d94ca01001a432e5c60100590361d460100588321d4601005802a1d4601) (cond (Nat.blt j 3) 0x402fddca97690402fb0fafba97690402fa2b9fed87690402f8dca87690402f636adc987690402f4368fb987690400caf802e594c100db0adcabffb6d96410052ba00b96430400cadc02dd90c100d98ac4aa7fb6d924100abca9ffb6d52410090e200ba6330401cac002e58cc10052ac00b86330400caac02dd8cc100ce8a949f7fb6d8e4100a8c9effb6d4e4100a809e7fb594e41009fc9dffb6d0e41002d2ea5d0e41009e89cffb590e410090ae00ba6230401c9f002e588c100527800b86230400c9dc02dd88c100c989c49a7fb6d8a41009bc99ffb6d4a4100997fb5d4a41009a898ffb594a41009a4987fb6d0a41009988fffb590a41009908f7fb58ca4100907800ba6130401c99802e584c100526200b86130400c98402dd84c100bc08ec8cffb6d8641008e48c7fb6d4641008d88bffb594641008d48b7fb6d0641008c88affb590641008c08a7fb58c641008bc89ffb6c8641008b0897fb58864100906000ba6030401c8b802e580c100522a00b86030400c8a402dd80c100ae088c7effb6d8241008847e7fb6d4241007f87dffb594241007f07d7fb590241007e87cffb58c241007e07c7fb588241007cf718c8241007c83b72a201007c03b726201009d43b6a6201009cc3b2a62010041b10031f100ba96704026e2690cba9880401e50edca780401e30edc9780401e10edca58040 (cond (Nat.blt j 4) 0x550ed82c1007e25cad82c1007da54ad82c1007d214ad82c1007c9d4ad82c1007c250ad82c1007b9d0ad82c1007b24cad82c1007aa0cad82c1007a1ccad82c1007994cad82c1007910cad82c10078a9c6d82c1007825c6d82c1006fa546d82c1006f1d46d82c1006ea506d82c1006e1d06d82c1006d9506d82c1006d24c6d82c1006c9cc6d82c1006c10c6d82c1006ba886d82c1006b2486d82c1006aa086d82c1006a1c86d82c100699486d82c100691086d82c100688c86d82c1004c94ed88281005d9d52982c1005d1d4e982c1005c9506982c1005c1c86982c1005b9486982c1005ba14e582c1005b1d4e582c1005aa10e582c1005a1d4a582c10059a0ca582c100591506582c10058a0c6582c100581cc6582c1004f90c6582c1004f2086582c1004e9c86582c1004e1486582c1004d9086582c1004d0c86582c100299d659028100389d6588281004c10c6182c1004b9086182c1004b0c86182c100f98861d4281004a9505d82c1004a14c5d82c1004990c5d82c100491485d82c100489085d82c100480c85d82c100db085d94281001b8c5d90281001e085d8c28100bd3fb6a5e4100bcbfb6a5a4100416f0032b100dcb830402f82f52edfedb8690400cab40372dcc100bd4bc4ba7fb6dda4100b9ffb69da4100c94b97fb65da4100c8ca8bfae5da4100c87faa5da4100bffb6a5da41 0x402faa82b61b0402f8982b61b0402f6972b61b0402f4a52b61b0402f2952b61b0402f0852b61b0402ee752b61b0402eca42b61b0402ea942b61b0402e8842b61b0402e6742b61b0402e4542b61b0402e2a32b61b0402e0932b61b0402be832b61b0402bc732b61b0402ba532b61b0402b8432b61b04026c75b631a04026a94b631a04027c43b621a0402a8842a61b0402a6542a61b0402a4832a61b0402a2532a61b0402a0432a61b04023452a631a04027e854961b04027c569873961b04027a753961b040278843961b040276743961b040274561872961b040272852961b040270752961b04026e842961b04026c742961b04026a542961b040268832961b040266732961b040264532961b040262432961b0401e8739651a0401e6729651a0401e8729641a0401f0729631a0401ee429631a040220749621a0401fe739621a0404ff879421a040232432861b040524438751a040522428751a040520328751a04022c543761b04022a542761b040228532761b040226432761b0404aa427651a0401ac537641a0401aa527641a0401a8327641a0401b2427631a0401e4547621a0401e2437621a040230985b60b04022e975b60b04022ca84b60b04022aa74b60b040228974b60b040226754b60b040224973b60b040222953b60b040220753b60b0401fe943b60b0401fc743b60b0401fa))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x100fea14ed8ac100fe1d4ed8ac100fda90ed8ac100fd250ed8ac100fca10ed8ac100fc1d0ed8ac100fb950ed8ac100e9a62d94a8100e91d2d94a8100e8a8ed94a8100e9aa2d90a8100e91d6d90a8100e8a8ed90a8100e81ced90a8100ea9196a6d8ca8100ea2a2d8ca8100e9a62d8ca8100e925ed8ca8100e8a96d8ca8100e8256d8ca8100df9d6d8ca8100df292d8ca8100dea52d8ca8100de1d2d8ca8100dd952d8ca8100e81d5298ac100dfa14e98ac100df150e98ac1019d94ea60a8100de952a58a8100de20ea58a8100dd94ea58a8100dd19de1d258ac100dca15258ac100dc1d5258ac100dba14e58ac100db1d4e58ac100daa10e58ac100da1d0e58ac100d9950e58ac100c8a12594a8100c820e594a8100bf9ce594a8100c8216590a8100bf9d6590a8100bf1ce590a8100c921658ca8100c89d658ca8100c821258ca8100bf9d258ca8100cc950e18ac1018e90e1d4a8100cc150dd8ac1017a90dd94a8100bb14dd90a8100bd951d8ca8100d80ec6a5ed86c100cf989661ed86c100cf0eb6a56d86c100cea616d86c100ce29d6d86c100cda5d6d86c100cd0e96a52d86c100cca612d86c100cc29d2d86c100cba5d2d86c100cb1d52d86c100ca8deea4ed86c100ca260ed86c100c9a5ced86c100c91d4ed86c100c8a50ed86c100c8210ed86c100bf9d0ed86c100bf0db6a4ad86c1 0x6616d8ec1013ea9d6d8ec1013e25d6d8ec1013d96c6a52d8ec1013d2a12d8ec1013ca612d8ec1013c29d2d8ec1013ba5d2d8ec1013b2952d8ec1013aa552d8ec1013a1d52d8ec1012d1686a6d94e81012ca62d94e81012c29ed94e81012ba5ed94e81012b292d94e81012aa52d94e81012a1d2d94e81012b15cea6d90e81012aa62d90e81012a29ed90e810129a5ed90e810129216d90e8101289d6d90e810129215298ec101291d6a58e810128a12a58e810128152a58e81011f9ed61d258ec1011f215258ec1011e9d5258ec1011aa12594e81011a1d2594e81011aa16590e81011a1d6590e8101c821f6e4a8101bf9536e4a810109aa76dca8101092a36dca810108a636dca8101082976dca8100ffa576dca8100ff2176dca8100fea936dca8100fe2536dca8100fda136dca8100fd1536dca8100fc90f6dca81019e60f2e4a8100fa2572e0a8100faa932dca8100fa2132dca8100f9a8f2dca81011993b6a5ed8ac101192a1ed8ac101189cfe61ed8ac10118139ea56d8ac1010faa16d8ac1010f2616d8ac1010ea9d6d8ac1010e25d6d8ac1010d92f6a52d8ac1010d2a12d8ac1010ca612d8ac1010c29d2d8ac1010ba5d2d8ac1010b2952d8ac1010aa552d8ac1010a2152d8ac101099d52d8ac1010912aea4ed8ac10108a60ed8ac1010825ced8ac100ffa94ed8ac100ff254ed8ac1) (cond (Nat.blt j 8) 0x10018b875db94a0405bccadb84a0405becadb74a0405bcc9db74a0405bac8db74a0405b8a8db74a0405b698db74a0405b4c5db74a0405b2a5db74a0405b085db74a040064ae61f192c10018fb85cba4a040060cea32e528100183187cb94a040060be972e528100182d85cb94a040060add72e5281015ea972e1281015f2a32dd281015ea632dd281015e2972dd281015da572dd281015d2172dd281016d19eea5ed92c1016caa1ed92c1016c018ed987b64b0405ae675a95b64b0405aca85b64b0405aa985b64b0405a8a75b64b0405a6975b64b04057e66ba9b654a04057ca8b654a04057a98b654a040578a7b654a04057697b654a04057687a964a04057485a964a04006099ffbb6fd8ec101ff3b67d8ec1018e6ea7d8ec101fe3b63d8ec101fdbb5fd8ec100182287db93a04006082976e4e8101ff9d76e4e8101ff2136e4e8101fe9536e4e81013f9536e0e8101482a36dce81013fa636dce81013f3176dce81013ea976dce81013e2176dce81013db136dce81013d2936dce81013ca136dce81013c1536dce8101dde1f2e4e8101dd6172e4e8101dce132e4e810138a932e0e8101392a32dce810138a632dce8101382972dce81012fa932dce81012f2132dce81012e9532dce8101499786a5ed8ec101492a1ed8ec1014881833987b63b0405205bba95b63b0404fea85b63b0404fc (cond (Nat.blt j 9) 0x1368002bd6952dc2a54c201775c95d63b040174322f654219042108420101aa8193a00cb980059c17e0192036498cb52a04900dcb53041e00006543505cb41d802dd4841f65321907d950ca41063ec10c84201f6521090402201662f40084302042a108601f654309055dea36d528106c0019b156f2f9008530004182a53e00192700cb9520419aa062a018280ed985804d5a3087321805521cca810a95428044887f10c8150c42015b5528731a042a5486013632a9722c74d63b06571d0a814650542108056e1783d8c842410638c4f6636cca8101fec197d054320805520c82811f10a95408040064d3b6bee6c1001932edfba8a040064c3b7ee628100193ccadb98a040064b3b7ee9e8100192fa9edc7a040064b6a3b71e81001934cadb97a040064cb236e5e81001930a8db97a04006386a32e5e81001926063fbb6fd96c101ceeea7d96c10018faedfba5a040063e3b7ee568101ccb236e9681001922cadb95a04062acadb75a040628c9db75a040626a9db75a040624c8db75a040622a8db75a0405fea9cb75a0405fca8cb75a0405fa98cb75a040634721a97b65b040063a018e0edbf64b040062fbb6bd92c10018bced9f64b0406f9ba9f64b040062e3b63d92c10018b6ed5f64b0400638b236e52810018e0c7db94a040062fa1f6e52810018bca5db94a040062ea176e5281 0x1438210a0407691346da01ce81a82d81e97a54dc9f418ab768133683294ca010eda5480498407373b4141a79062d018b076f0ee0eda848044dc19330660638c02150c812a84a60a85328042c178c07b3068857801c429518018784aa7e13b059fe573a4615061b0183343e144e03c01c02a1502010628c2a5cca01201d53d29325ca8101cbd6f0284e80186843a43c061d001d508c13a3401e432a5d6013aa75291eec182b5449b2a758ec1291f42a16ec60ca54080551c842814ed84a972a04032a1081061fc187d2791277c054a973a0552a4ca8100b9735053f400ca543804c54a972a050dc842814e301dfc19ed37c076210805f90037188c15aa06f984c62b05ff03dcdb41835427094210804da1cad1d0992125cca815dfe032a152017270ca943804608543080432150e01439210a043d12c8186a84ca92a0406f33ee060d96803108420106436f0cb7538051881b40210c90100c4324055f93b03254ca012332351fb23d0618c18750659c32a552010ec1f400c540205525c42810c85328040314c9015f8a85b73b047cc31484201852a71b041fc3b614a0101ff4fbd5c4290842013600e80a00a85438041833433780290c9014be2240001950941710440125c97d63b0725358ec10a97318044c97d64b05ec1de9cc9ab55bcabc214c42010002a5d1010a97438042a50ca01)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4ca104281001d16f49bc1b8ca1d06816c19f8a5c742a05037300dc74504e300372d0411e301ecc18e6065b04ac1976063c018b7201bc20c8420106f52b753942b0614e50ac1839742a0418f80a85308054dc84281574060f43e1d001a3c063a58fd6c41f4e96165d0e81f643219046e40372d0c16e972d0e8100a532404b5ee5ec063c039d416601ea9e99ea019c18a81af0a85428042e432dd4a01138063e41ae6575064f5c5ed00a75410402a1504100a5434040295090100a74260402a109010a521080429c842010a82108057898d818e4060fd588f0f300db98004197f062dc187e5b35bf0a541080470b900ed984041a341377a2c85d64b068f214a814d8a58ac19c70d9743804db88b97f64b0401ea6b0829741a042f68f25ca81398915d8188294c820136985db43a07d90c824117d01dc48913e08a94c82a104201065f54a1d06816a80cb7438047d57fd01c0283f41ab3066e019a4065a818ea0639802108441008542004021d08815ed7a252b3b153d05321080428c842010ff469069dc02dd51410eda538043c06dc7c432950a01061d84f9dec18fa1c07e4068c819c182a0684713e15d7c418a946d0a24819610638c18e1062f4021d0c8116677b3a42b00fa087210805494c0eb252cc0290c8413f40a95438047ac18717761818f5061be8f260a81a54c62b053fc2950c201 0x5ab9db9caa50681063db2a7592c1001ae0067f5a858d5b95a94fd429c8fc2a1a75db43a05d72d0e81065cf1f6d0e8100c73240431c8420166e187d8196285c732a041997e4369d4a010ed752804e85d6a50e811ea23c008d4321d0e010c8732804ae61ea50e8187db43a048dc3b61ca011be001824060801ab2066e41933064bc192206dd0032e9c012be0eda758041842f12d551760688c19e10648945f966d087b41b37068cc19f7073001aad62200b75430418641765ad0ba2bd00b975704d068f832d4ca0100b7535056c8ef802e54dc106f5f5227070a7db43a07276d0e8106fa5c932a06a324ca810a53108041dc1e5cd978a0a5cc6810a975280402a5ccc101a897c87a8cb53a04a84f0a83208041ccc950428107b729002b05fc2a578829da47a7419e427e1ba0cab000ab17e0a85e157b06c841b3e06ac8aac50a66429d1e51dd1bd2bc2a5d4e01066f819ae061e50d06b85c75d64b056de8f1d4a81001a7627d06bf57ad78484312a3085210804ca1506815b306894365d4a013a07ed687c9b2aa32d0e810ed98280402a0c9815a5066001a6f5e4067c019b45ac10e8818d6647b985c07e2069b818e0063c41d81fc5c8032dd481683c4798192265826a23e4745b45b02c1aa527456827a067b819b2538742a041e1784556b6f900b74130419c187d7e54c599498db43a041ac19fb) (cond (Nat.blt j 13) 0x106bc99b9fd01d0c42012614371b10a97428059a109cc428101c91d91ad216a50e811fd0b80853208058f07e14a9cc681327410a04325cca0166100025085c1100063a418a42620a96438044cc3f40341894aa506810620e00018a70649c18a21aa065b72a758ac100a9320041ae06f6736138062cc7b80372a4c16a56b5062b002e1cdc16a067e17306b818d918018fb0f606f2ae12c00a9436072b6d0e81071a5db43a048dc3b28ca010c73108043b694a0107c06099ee94aa4c6810a20b485a732a0544432a0c601caeb98a0418ad32c0a87438040061dc19a072812a2818bb068d9b888d019e606df419e46246c9334332141ed0e002e5cdc16730064323059b860648d8e12c84d05a61ea4ca811690029c025d4c814818a070ca55068132600186c061c0197922d066f41a2f6bb5002ea5dc132a32c72012200b75410418b212b1fe6bf069a58f432a0ca0166e066f01b731e1065b419a624d42e063943809e2dd7d92c1a8db43a0403ee5d41140372a441061dd52200750eda858058ce16a50a8107f00025cc8010ca97280463ada9db43a06165cca81065901e8186662d58006a80369d4e0107463f06190186e0658832a4ca01a9db53a0405ea6ae068e01a660689819e22226aa009754104329cca012f0201bb7069e8029d4d0100873260421cc82016a72f30f70690ca9538041a3e (cond (Nat.blt j 14) 0x4025c84412641ef573072cc025d4841007ac7a07a8c9c0004321305df5bec1b250019ab22e067c42981a4193907280a9c78c5d800c840815af83a972a059904cc19b1ca9d65b060ea54a8183a542a0421e36e9507955c41ca9001aaa069a98e9cf81af82ec06af94e002e484c1067a0383ca52a0468cbe9ba80ca5db2b05b988821f295281435210a0421d0c20100197d2200678e95358ac13392ac6eb011069882d01c2c1e6064a46d87901fc03b695015c72761b21655f957f62953a972a041af80ed8538046d4aa1c85b9cde4ccccdc1a3900874260432150a0132f1b52eb6b906abc1a7b83c742a05cf000ad06489c8c1b33251ac2a5d52011b02a30ed542805b85db402e5d14106bb019b37616a5d2817611e5008542404215082010854328044947a0fb01c9a80182a68031be403b6a101068c82901ab4068c1ce050752108044898c40214c981065dc6fa16a4ca816e13ff3bf067ec384abc06fa72a066a4c1bca75d63b0403b69d010ba3e06be1e106bf89d4c99ad000659019761e7066a9f0a9210805700964100419a20661ab17d07b0eda8380418ef00dca95041af5220ea50a8107953a942a05fd402e504c16e206bd84a03d41afc065ec197f1b2062101a224ac72000a7522042c99cc02e50d412667f80019e354a942a041af20a94208041aed06a3730b7180250c801223 0x106af10d82f4a914b12f019b937a0b80148e12a5ce814b8066dc3b610a0133f0019a17ea0cb8428041c64066f002e6114100ba84705dc5dbc36a50a016cce00073981ce4073881beb06edc1afd06be41b2506bdc8d48dc1827066e1bed3b5cfddcdc8ccddd0eda82805cc880ad00a9754049b88ec8c8ca0be9ded28463323909c1aad3e30ca4328052b1742a871a050aa5c681066bc18ac12f328710a0404fe4ac36c0a800197806ebdda41af706dd419a606ba41aa7072d8fedd94029509811f7088adb99f762001972065d81bad76706bd419a406a94fe41cbc072e002a1d00106bc81aee066b4cb03b69d201070e8036a1c41066941ae400cb842041ae75b37f92ee0a5432804a06eb8021cc80176b76d4ab4710a4320804544327f5cdb9ff88b0a981f91e803b61501005c418a206fb8014c404100196b6e6543871b05fd41af749ba4187f328510a040065a01ae506b8419a02ff06b9c197606ae41ca67350eda428041b7e738069d8fa8036a5cc1065b03b66120106ec07e9c981be84b2428731a05faf660c86414686f400832020418a100b7315040210c4410a43108050a0c428100b75110429508201067d87e550a0c6c1a4db53a0432dd520106b9818644ac06de0a85bb800ca9428049ad0a54c6814a5001d0842012a667f00843260419e146c72c84a932a0489c8fdbbd52484281))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x14ed061ca7d64b04186407690b885074701c3222f0ca7528051f55e52f5fc41c2b070a45b0187b729431a041c3c06b8d5e8193e0eb72a931a04bd40068fc1800190c4c106b80810bc81861081ca37ad1401bf75ca93a045981b3d7eb435001a3b701a731781e7067d0d9c485ec90e000a93108054a4c42812ed063001a3760193824a422001a360739019f2597069b9800cba80072a3592c147946d06c8df9df8c1d21160577128611985c64b041af33418340a852080464094a30708c2a1cca01060a149cc4281064c7d90c42410db432804fe400087433055b402a1d1013b60021d0c601527431a051e41bf9001cf41ff267a5c942a05acc1a74859432a04ca80073ec1afd06ca51dd59421d0ca01001a22072c02a10ca010764328041a3800dc643041801824481bfc072954a11b80261cc411c6067c918c1aed7797b1073acf561063f43caa17192c10e165d0a8136806bdc8f088daa41a6a37d36a001be800a8524051cc8f01bbb1e5001ae2468097432804cd1ed57d45d14841c7606ad81ab8067981af717a1777671f0194c4e3ff773529431a041be20ca95280402ea55c146a53809543280402ff07d0094313050a5cc68108431080418ef0019af7f40084320041beb0cb7328053b1fe801d0c80106ab1dfcfcd0d43250ca0106ae9490fc0f4ba1cda032a10a010c3210ca013f2 0x143943d06a9198436a0ca010da8428041ba306db869002150c013fa00a8531058d6172a52814c180ea40069a03b495e500a9547057a018a63e70bd061a018b00be072a01bf01f606190c2a31d6d02b8361cca01069f0e983069e01b7906da01d770765ed5e517e3f500a8547042bc19a8002cc4c88a94a5cc681060d9fd819a64a6429310a045e400e60098433056f578418a90ca97480436a5d2011ae060d418fd4eb4b306c901b713ff0b9a84d63b058a059c1a3a001b791ff0c2956a45c4183306dd53a56ec1b6f0b73fd00eec380bf02c4183c062902dc1f8cbc1a81cfd06eb01b3f249dc02150981181ccd00c87440431a916e060c0032a14814a506dbc00785bc7a042206ba41b6e3a04ba85c942a041829001dc28954ea07606db81d56c87cc18284ba47206de800c18757eb06eec03b30b82f40a9060d01d8c9cf0c01d0c4c1061cdfa41bb9001a750d8432804c06900d8744041a650b4061e04f4bc8ebcbc029418300723230097431056acb07306aa9d06cc3297592c12f90a2528431a0432a14a0136b1023230f95fe7fe16346e006ac400da857044cc1a26017d53dc580047c5247fe065a05dd6b01c343f006290329d0a0106bb16a4bfc1c312c0069a4e942a8b981ec1826068501b2706dd80150c8010719cbe0025d4c41576068069fc1941c029d0ca010c7432806a1f592c1) (cond (Nat.blt j 18) 0x1266635112f41ae23e817e060c50a5d4681067a01834329510a049c80073a818fa070f06fc1bc1c06a83060d10aa54681074dc19e3001ce2169660466429b97f65b040070c91c818f46a00a40ed7428050998add2a54e8146a47a001aaa0738c18f3070d45c8c060fcabc5ccfc81ab80679c6e18841cb346f0648c306db17fcdfc1cb10ab001aa9063b81c3806aec4901ce2063c85c41df506667a5a6622288062a01ce8060f85c81ab71b7620072c81c2e46e0648818f00ca7548041b6a0874208057f0df07072b819e40a8001aa6127063acc070d41ab8121073cc0150844116d061c01cbe061e81c38421470241ca6203942a1082013236755b5004320204c94484db53a0419ad0738418375f9425310a04ab419e05ea2ac001af046d00b753304fe41cbe001a7a074a82a818730d4fcfd0fbd1ac0074a57e8fb42f51aaa32d52813f2003f0ce0333712b62247406de5280bcd9a002150cc106ecd7dc0069d43e9b062d17d8fb41bb206de45081ba806ddd3d829418680b00b3001ab80f96818b31078c1cccd8021d0c013343149945f05f4070072d82e01aef43407506f91f077e0abccd82c01ca62a307687ca94a056ad7b54c419b3071fc1c7d063bc1dc1b3836b001a713325ca062f03d97c8fa41b75497b818b0062e83a19805fccd01aeb5f60c87428042a1d0a010d87428041bb743b (cond (Nat.blt j 19) 0x15b22a8001b7e42106f90edd30c3210804da0ed41845f819620799489cef018e0409a42f10ea5ca811f4224063bc1cf3072dc032a0c01073a003294c0153f0639c1cb3073940329088156256800c542604032109814310c821080418bb062d424b306ca81b2e072a52b47a49e959c0072c02d02cc1c6416c077ed5816d88d70f6a0a8106be12ac1d7100dca73041b2b00c530204032a5dc1070a81a6e2088833ae4320c975480418c0074a07e8ea53b8006db81aee093210805db0fc01bb33a6ca3d62b04032a4c0107288cd8e8c5b01930076c41afb4f406be41aff072b81c2a34ce5fe818be0ca85380450ad322062d46c9394e9c32550a011f457e4e813407288025484c183ca92a0418a4014e6a16dd2c11ee47e001ae620594192900db754041bb506d9c1b274b000b75030402dd48c10b5210804b841d370798c1cf906bd0dfd0850c04dc18a35a75a157f071fc1c7b0ccac6e20e5d4a814e800192f065bcf9d0a41aec001abd13e064890e418c1e29074a81cf6072f069479c3ed937c601d7b06eec1bbd54210c8201008543104506dd52a1c00b751304fec1cfb6ad66f579070fc32dd0a014fe425065b04f59b01b75a4d653a041ced2064e1001ab706f801cf0064801c62071a81dbb062b01e230f517f077c3276d5281cadb54a044ac4e58b8c074d81cf40669018b417c74db53a048 0x107f6c19b3067cc8d8fd41901935078801cb1071881e684029464ab3ea1418e762156b06dc01b684c1ca10758469cffd7f4de840819f12c3001b614712ef063b80075fd0a0d914e4006cfc19f0071f8ec4f9c1b6523300974260419af009743604fc0193e065b0029d4c812ac14d814dc1d17c469d4a5d0681063901a7437d0da743804ca50428106fdc1b3d2fb2f7070ec0071dc1939065a41935009732204be418e66ee3aa5622f52f233e070e54c8324c4201563469069d657690e810ef0ed9528040070f01b330773019e4541df1070cc1ca02e55fa5e2101d325f05ee14d9c6d909c74a006788aa46071d035e65e42bd073b94b0b3fb1a70802ac2bd064ac0070e81b31075297e1950c8641074bd7b56fcd9019e1481dee070c06cc2a5d460147c00c9750041c6f0da975804a8c19bc4212bf5e8062e0192e1ae061801972237008743604dc8facb8018ef10680ba0ff0bd4a99ba4eecfd14df2b65d68197db43a040066e019e2064981be932d62c2f552222f3f1632001ba8070c41b280652ba1a9065b50ac1bee073210804efcdc8f81ea9c297b96d8025d0d41065b48d818b10ca97380436a5ce01063cc617b141e70075c47b08c821d04201f654109041a79068f402e9d5c10741f74a34b8261001c6d3bd5bd3347ab061d41bac2ec262072ec6072e53fc8ad6dd75b1361012f01b33))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1383985074d488c19e7072801dbb1251d5941eee2ac461065dc9a81da1074dc1ef2078c12941c684a643a3ed43ba83c62b05ef28f210a81060ecb815a4196342c244a3c742a041d38065c97a0037b063bc00709419e2077a81db6075f03e41972120065a03aa10a0153f00dc971041ba110a9c196e5e86220ed9838041c7a0bcc97d65b040070831f6d5281c7d654a053b4006fd41b751f6066e91e01c3b501e3900cb970041db7074f41cf9072e54e54c41ca1066ec5ac1ce153d141b90b0efd0b418b7062942a41c20077d41d6753b074b41e8207b801dad27e065fd0cc1cfd26a2650ae064c40061e0ce0fb58a0232b33f06db0ad49e49dc033c0ac539210a04192e001b703c1e3452d072f41cf5066dd4d459c2d08074e44e41cb5065c499019bd30b00ba8750462f90cb750804f9d1f81b27759210a0419b075a942a05d8c1c62064a4e90ce0efe172a4a8157657c071f94914c81cb2364366002b89073bc19b152f1610043217041d32132078b54981cb6144075c019b623d075c87a8187c066b81eb5076881d682737819b2690a0cc81cf4628066f90c9442c1232070901a7b26172a951a04062b6215c1d65001df1074b819b232b078a41d24066c01966066d81caa072a00329d4811636ff0729419a73b737c56f27c3b833485cb43a04cd01c7633552a06688ce80071ac1b620a62f4 0x4a981dbd076ec2a10c201849752a04af819a7001c3b07aa48474101d705d5ad1e01d6e4be072852fc1cb9a87c62b051e4197d46607ca8187507188ac54d81d2ba43c62b049ed4ac193c061068f81cb9076d92f80154d14568475075ad4a81bec0d784182307cec19274770ca843804197a4af001bb6495991cc1db50d4c818ed2ad42127e4bc0608cb901be4075e41d354ea4bf0f8063a5fe419a1227439521a040415911c4c072c82067fc1a3d07cb01d77075f41be2064dcb880070cd2d81c793d3c4b072c729358ac156246f0758c1e2d0c1df5076ec1d375790749c032a100127d001bb0315811b48072b81ded3641822785222a54e17a1131063a41c3827d06094ec84001baf2d484a913814fd1b09de125d4e812bc3b26f7066ad2d407f87245b6078c81dec16b16c06aa019ac5272a61048212a54a81477563001bab27307bbc1eed074a81d28074901d3006ee41be37362b956212c722476077aaa36d4e81066a4006ea41e351539c9f93a54e51981ef7074d89c41d3c4fb06ef55d01cfa07b9dbb1ce8187c066984a81c374ffa4cb53a0419a70779dbfcad9bc52bcd9c1d233e0569065cf1d758ec1a4c752a04006e9489819ea0e9062e110728c8076f81da4074e09b44a109109c407657000a8434041a3566b6674ef076941d635ad067be0a5d46813b306ae1c001c22079c01ba2) (cond (Nat.blt j 23) 0x69f6d4a81076bddf49e419836a54a013f90709908cec40369d5810decd9b48550c28106bf8006a07dd81e630874218050854c2c10019c010c854100543220594c842417ab7f707dc08f0006310210c860122c0032103040070801801e315eb073f97941de91e9347fc1e2f5e7076e4032a0c81079d01b6a06ec91e01e2806ec0d075901da42c1baa0ca73180440818a96b307de8f8c1dfd0d698193b072995ed101d2f7587181f7706dc16941dfc54321090406c1e3a005321205fc590c84241018008532304c85502c107dc15f8006fd55078997801cf35ba076f86f8329d0e011f3079a41b3f06e9d1b41e79077f41ba50cb7218041d78003210104854c428100532020419a507db021cc42013b806988192c072ad5b02077b9aa8ed01db66a4200079e8e5bb56473cb52a041db2077e00150c941543b52b06e550c64107310b8dd2a54a8173a952a043076bc46ad0075b44fb5b61031d086016542109041b7a6a42af01d36d4a81060d83b5d0e015a1001c614e40729dd2ae4e7571063a8182e47e077801d74075c8e53d42c47a063801d6a081d665ac5a8063d81cbf075e8b903d839cadd3a83ed3b4197e001c6007ab81be034add4f1c57047d07cb81d6d2a84e3072993909074c482a20819fb064bc1d39066ac18273f8001bbf070fc1ead15b5314e20729538c8072f6a1318ac156e47b (cond (Nat.blt j 24) 0x4025cc8411588c1ba852a4766a60018e707cf81e39076fc5539421a04b07ba81f2007b801ebe061c019aa660241dac3018f8009832305464c828143f06e914991c9a8800b606f8ca6a16a7318bc1dbd002d41f39632301dfa3c1d019aa63a0a2076e818019b6074841e7e070981db81320ca753804329d4601063981db406691d64c868108532180418f000854360487273bf062f50f1d650868185ca93a041bbb076858d4ef642109059e2e9fd92c187db42a058901db2002a81db7079cc1bfb075fc8bc18a9075f4a631002a40250c941063dc1bfd6a10a30029c1dac2418364819ae073d41e7006fe01c3606ff81bb65f8007532605ccc183d06e00f6435048c9d650ca813786777bd076ae1f6cca810a8721804321c860162c628074fc1d746262261f549cb0ef94da9f6cca81070e4443f001fc1da42819a60097523041be10778c1e2707ea81e3d077c44cd8a41d3c6231b70629c1e2515d06fd41bad5ef75a932a05cb9ca97f1d76cca810ed754804007a061f4196f065c49c81de556e431520b0402e5494106a06df41ab773a921a041cfd3b2001c36076076ec1eab0799d2bc1bb1621074d17ec8d5414010c84015001508481065a5d5294ac126b07dfc0071c81c81d90c601072a41e3a06f897d8329c860106dec1be306eac1d75076d4a079c41e6f1b17a57f506e94025d4cc1 0x4021508410085321044067d94e1c8681077fd3c01967318420a041f34001eb540192b06207a8c2a0c4201839421a040074841faf201d6d3236e6325064f9c016070a5c743a054d14c41ae6077e81da56a0c74d62b040077981d29073f41fab0763218041d6a077ac1f6a46e07fc41fa207c941eb10a8521804e0764218041b3b63a0c94218041d6500a87140402a1d1812ed2f9064a9da9cb14dd08681077bc1db60a8531806165086815f70678c18a90a851080402a14401203b694601a5c973a041933517320a041bbc53e4306ba003b81f3a07dd01bfb071ed03fa23c7610779c19ed0626b953752285db42a059a1488ed83066f00072b03b01f38139077c41db9077067b41982ac6077f41dbb076a81fea677064e41f2307bd41ea10719c19bd07698294c860100a543605c9c1939a5c943a0725358ac1681bf570a6b34fd4fc0039c1e2c0610a6066f01dec069066d01c81e7007dad9901df44c18f0079b8613c070f0215086010819357277250779c1db9799b419af47e003941ea047b47f5ae07bd81ba600b942504c550828106fa02d41b2206d075a4ff800e207cb81f6663f077bc4d01de70678c1d2e065063941eab070cc18ef46e46c0ca95180480610d872180599c1db3141bed5002d0c9416aa6b04f375db42a058f44f03b5d4e013419ae004381eed07c8c1873066b4c3c18fb))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41da06a62b5071fc1f69a8c754a041a2875cb32a05afc0372ccc17fa001d28074b05b01fb833807e841f3d5a5071ddef4236c36a7b10708418e11222ad062cda881f652b118016b133130063b01f2a07da81bf6136001e33074985a81e2833607ee01e2c07cfc02ea51c107c98026108c107d127066d4b07df41c730c3d5aa1a00b542505fa1e6686f4005981d7207fd01fb206b076d0a07cdcb6ae07dec1c7112d00b53250444802a10d81061854cca9dced50a816790759c0074885881cef26a07707bfc207cec4f9fa5f955c01ebf001d2116107dd81c6c0a2981f2e57a7be4b406fb14ec98c1d650749c1ee01a87ba98db52a048615028107dc800789c1d6a07fb01cfe073e84f81faa063076b003718cc1077ecca41e2c07ead2bc1ce8065a019664fc061a87c63b04193b7ad3aa6a4074b8d071a41ce907e2640075426052b81d3f0db521804a07053b0cb85380508802e149c1070fc1f6b1c1da40ac72356c06c98db42a05d72d0a8198cb42a054c1b078d81df50a8321806a325d68117963a073e55845e80073c81a67066c5888007df44c41832566066d1594295bf0013007df01cbb0a9077fc1ffd07df81df2077b99c02a5086010e777406fc8025d08c100b742304196000b742504197f635075d829d0c601070d19914fc1d6fa9db54a04197f07ba4b065bca4002a14d81 0x402e1d1c10028783ec00283507d00287100fd6330400a1b803f18cc10028720a8001ded008643004007684032dc881001d7a00b8727040077e402590801006ec01c840c1006e4010840c1006dc5dc01b61a5006d41ce01620bd06f6b62e0762006d01ea9366101c39521840b040301da627428193d3b23a8006c41fe6066f02dc1ea607af832a14601060846145a1ffc1c39072f4990861d02810ca8218041a2b1227795f7a8db42a05c9149803b14b807aac1d7a001deb1ab0076420041d37077d81f02dd4d81ea9006a4282526b075dc1a7e007432505ac81d3507a0069c2f01e65781d28074d81fa4701d320c5bc01d0c841701923063fddad8d81e7f0ac7f53ab006941da50a0cc1e6371a074c01ff30799c1e7407d89e07de8e98e941dbd7ea3a755209da8ea418ec479006902a8206aa41e7d3a1068b4eb41fb7070e50001fef1a33303a300a8544040361504100a8546042981d2d072b4580da81caf0b5006432005bc03cc182c76a7727744c1ea60ed521806972cca810f300da5220460a94318041c2e1c1fae6ed0c18bc217430a04c883e4037ea5d974a05afc1d3e005ddd8818b000da94304dc9d94dcdaf4dfc1801c2b07ea48610c281005d01ca30084212041941cc1fa6062b01e4dbc1e6c370067f2a765d2816e3074e1ffdae5b900074c45c41fbd07480e943b002dd4c41) (cond (Nat.blt j 28) 0x4c650828106ba032a4c601001b2c641eaa76cca81064cc00095421041ae17f10618400f20a4841f631ab1b80a1804f03f41fb20a5a490a2e018aa06ab82ac1eef17562f737063c825d086011777bb07b98eb4025084812c1b2607d942b81aaa0a180eeb275d528106bd7fb29da4107b948f83fb26201c9ed74a04f07074db32a04192900216d0e7063e8006307808287306c063e419215245a6079a0006107324f0a6063d818f45ec074919958b41e7d0799c1e3d4a407cec18eea9db52a0530ca92180402767a9009d41d78009d01d79009cc1d7a009c81d7b009c41d7c009c01d7d009bc1d7e009b81da7009b41dbc009b01dbd009ac1dbe009a81dbf009a41de0009a0865d02810099886550281009908654c281009888650c281009801dbf008fc1de0008f81de1008f4861cc281008ec8614c281008e41de4008e01de5008dc1de6008d81de7008d41dea008d02ec02331ec008c87a0023176e008c0690022f22b008b9dfc022d1ea008b07d00077b436dd5201001de94b1001de867b001de7660001e200a965280400778118400778ccac0078802a590a01001de0434001dff420001dba0cb8518040076f032dd4601001dba1e8001df9120001db826b001db33e3001db4639001db1729001ebd5660028a700da9620400a0f5c9c0076c17c000a1f4037194c1002839621001da7 (cond (Nat.blt j 29) 0x50e5d4a8106be72b69d6810da7548041bff7ad20192146207f8418e50c8421804206bf01866003e829ae07eb81eb007fa43b6146010ed843806165c868107c84da72a04006b901eb72220854318041afd439721a0418760780ed5438055369ca81007dc3bc287f17b13c1310a5801ff12ec07e8829a812f0a6cc1a028f706bb41aeb542ac015084c1141fa363937507a9419300da7428072769d6810759819fe3b70784e86f1064d01a59a4f22f0770b400a9324041a350100a61f2081ea9079d818345e90bc7260ae00f0a50ba06d1f10e90a1e45d44d84ac293a07df01feb0a68818828f106b941ae72e61290a2c59ec527b5e65828b709dc1598198192b067d41ed3941d71002f41ef307aa599d79df9c19fc00b9431041d6d47507bb829d1e29f6d0a8126a0028ed06b8c20a20700ad068bc1a3563a76807a9800a01302300b50a3b05f58a81ebb17e0a6a0607a95aac30064325041beb069ac898006607c8429998418a05e422506c816e0186e7300ca521806976d0a81001ec18dd9819216e42221a1539742a042882860061f002e549c1a9db42a05c6401e30a1ac59c4a03f4292c07db81fbd0a5d140a38c1ab92b80fb0a5fc2ec2d86806d8e07be98e818b561d8818fd341ae1075c72769d281079c41f6f2c909542180419214b76361f4189ac1aff004320305af56edecc0254c841 0x42a2623906df818387b40c02e5d1c106eac1df90618c1b6d26331c8800760ee0a3d01968065f029508601061d81c2106d9c282d009a8f7210075321041b77060e9ca01b7f6220719570730eb063b5fcc6241eed00eda95041bf606fe81ef90c542180403294c81c5d974a0428bb001b83981b3c264069c17fc1b64009743704fc01def2392e60a0ecc5d08281065f818350a0898f00197e81c3d72006ddc18e57eb261381ac38c28e9060dc1b7f064f5e9d7d002e5c9410b80da9002a14c81064d41bf9061a8282306cec0060d01be65fa06407ac81da8060c41faf53a921a0598c023c24a0660be066901b32068f802e5d5410a8c828750a5ac293b0a494af81ef8077842d81b3b7418311cb941b79070e41f6e0f6062cd0e6136d4a81061f01865065a81fe3064a96f83290860143a952a06936d4a810eda4380400ea0f47b0069bc07b33bb068d81b62069b82a3b0a3f818670f301d0b523307f80296c63b091f5ec81b33065ecad82a2a01c06ca81fbf0a5ac036a510100dca4304032a50010a0b58dc4a029bc07af82c48bc49c1a2300a97470462b85310e3163c8da74a04369cca0107fa81a6446b0eb2320a3d9525cca81068ac1e7d7ea603254c6010689004c1b210da94380419fc00974300418bb06bbc1ee207ed0296062f1200a6d01eb60a5b036a10e010a82260fe06d801b64)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10a15f907d904d44c08cd8cc3e05c55f83aa48601068a88b41f6794db32a049f03faa1601a8ed94a0400a4d82e0912d1302ae0736676c4c44ad8b82974185ed4995e43801fad1c50a79c2837279066f819b26f22c1c2e12816c341a262f5390065b11a8d974a043aa086010a1f829e706ae0bd525752f6a87e94b0400b412c5c4b429700094326042ec1fa80db4218058a15cc4f4182312506d73f13b00a975204a9c1d01d4292f0098427044946d41fbd17e53e1e441a00ba7470402dd09c10709002e909c10fd07ef05843e82a5c86010608819fa365f6cca81cadb32a06a36cca81063843f65d6010ed975804ff83b2886017266e00a6dc19f60b42e8e94f63b069764ca812f6ca7e94b05fb429d086017ff06de09f98d000a10f9117dd5e84b1fc83d1c72e12a6302770640657bc065ac18fb0a0d42bc19af27d636071e41fb01357f7067bee5fd8ec17fba5db32a0418b77e9001f83d89d028fc2fe1cabcac040a0b8300b97430419ab62f0a0c428330659c1c81b6f06db418bb3680020a0b0bf052ad07c0f406da89c8606ec01bac3ff061a19b0286a06dc82832066b8bd4007b0f32fb100150c841189c45fc1fa717206da09c019780669002e508c106ea41fa41e00618c9c85b81b6f76f2f207484196f07f801ffa273013627071a9cb5c941e03c09b8606df0183f1429a70a0a01ff7 0x4407c902e98c81f7d06b801ba206dd003b651011600ed4318041ba637417f16d0e0737062a41afe06b9019721a91720a6d01e6601c06af43cc1be1141fa2061f438c5ac032a51010b00b6142a3962107e943a98b81f7907da8197c06ec07f97912e01d2e0ef0e416217b00b7525041b7f06dec1b6f3be1aa0e60b213c06ddc1ce3066ec1bff13f00ed954043b828a4067a01b6c2ec002cd800da975042a355fd07e843998a81f7506eb03b8598296c0a1b431a8066f019f43f6063bc2a10c6013eb06dec1f3713d2ac3c00a1ac287c0ec541baa402c01f64067f05901bba2e20a5a81d81c262a22a113c07fdc784f36c070801bfc2c3aa50e012ad064b45065c4ab0296b07084fd6a31d0e816ab27808aa4c0a7a8292a063a404819730a59ccc9950c4241079a01a2c4ab0a49800a1dc2a750e7401ba52c19f70a198a36706fec9f01ff21bc18aa41bed0a5949f44de125c8681079a8197013e27f1018e77f806ee0eb01ea01b20a49828a016f859741a060e5d068114aac6a0a8c1c7007988cb418a40028621828730a9c438cc06e847067ccd8c1bf727807fb86e025d0c6012a406fa09ec9c09e04c81e661ad0ab841bb222422206ee831ae985db4b041be30a4cc29b127d27e76c0029095fc07d9c1b7e3e8063a20e5c8681071bc9f8ab0af800be2b40682bc12c1c1b7c0097420041c35) (cond (Nat.blt j 33) 0x17a20a4d43614860106ae95f5ea028fc06ccb236a5e813a83a6a87b32b04292e06680006cfcbe01cb71f90073211046dc6f48b05fc51b206c36200b97270480698c2b3700da9350428f600da8310419a906ad4e88292906eec006ab81b3a2f30a6239072c8286f1ab00a92120429191018b500da93307aa7d8ec10a3b41aad64a89a6c0781aaa0b206fe88d4ac028fec7db32a041b352ee0a122323e1aa0a8be632cca8107ae8dfd106aa8c0a4812b5dc81ef0065c9ee8df0eb0aa84c63b04193a84d932a0460a3a297261281a5c721a041b340ea5108041971a5ed84a04007fa019710a87318041b200028b0265ca7d94b042a02bdda81c266e2002ae7069b41a690c28ae367065d41a7b3a107ea69f64ca817ae001979065acdb428bd87d932a041a2a0a3d2e53d8ec10659c01f222d1790a7f8193d0a4060c217b652810699c28f10e8520804d9db88da0d801974001f0365c860107ed41fb107eb428b60fea2180697b6528126900ea524040087e80081ffa0021ff003fc1bed17706806ba5107eb828bf062a43bcd07cb43210c601154cd5210c6810a2c4015084010679832148601070bdcecdec69800fa06fa018cc07ea418a4201f28066901bb80be1722f60f6145a8025c84811641343790094321043a81cea072c01bf81b1062b44c81e7806ef0c6548281003d81be47c807e9418a0 (cond (Nat.blt j 34) 0x5e8c28346ff734071c41b7d0a9ec2aa71f623607bd419f357984a953a06a36d4a81066ec18ef0029019375e106dc81a2c0953218051d41cad002b34071f02b6b3f90832340099ca887b82a73073941cf7075ac1ce90a6942979741ceb075a47b43d019a01ea0a0b81aa50a3f800a02210a8f1b1f11f70acc81c7a0ada4fdc1c7c0a6c8998a847b42a7227a06bb09dc19b10650a3fcc19f85d2a4ca810a5fc40a3f019419e9065f830a5ddae81ba90a0908c8365d52010a8f01b74001f48981bed0648c8c01b650a8edca81b73001f07f42a380680a0a5ebdca51c41bec22f0a8e81b7006dc95d019e0001ec6d09849f07a02a6d1ec06b9c19ac2732751fc0a8dcf06dcccb029ad06e8dc22e06ba42a396b607bac43e03bf0a9bc7c0025509c10828f7063b878c192d1f606da000797c19e3065e01b6f43d001e08f89e47942a6a1e906b9019a906b99acc9c09c888403b65d0106bac3ac0365cc4107c063f06fc1975063a9c0a3cc007506b847987b029a70abe029710a3d8b00dca96041be407fdc1ae42271660a8c81b68260066c8f88ee42a683b8001cc2b252392741e00a9942a2b3bf0b5421804db03f17a81b780a99802e151c10a8bc19a40543218041ce000b843505fc81ef507bdc28ea1e61e02210a8ac1abbb75f63b0402610c4126406d9520a3b070aa98292985da94a0436a4ca01 0x107dba55318ec1063a02975418320a0428790739293260e81003882b74180210c8c1075cc1cf1076bc2ba40a6fc29b92b507100b8545041f3e0a7901ce0063e5d6d50a810a7ac1ca90aed82abd0aab41ca576c06784c61482810a1adbfc29ae1000adbca8caf88a82aaf06b072dc1cb90ae9829e90a7bd0d1d70290c86011c2b7f0adf429ba0a6e029b40a780287306ea01bae073c819f20678cfac1926072f81ce60829ac0a1bc28692ee769072982ab022b26b601a28002abb2a12bc2280aab429b3073c428e20adf829bf26931d4e81081c767674e1072901efc0a4e42aae224009fcae88982aab0a6c41cef0a6cc4b02c819f90a0f9bd030aab419b1c75d62b0428bb0a4c4a9c1fa84b0008989981a23337002d828e32b2072c829e80aa889f0adc88c1bb20709a61318ec10a2980194c9c10a4cc307a067f819f03380a69019bb06dd81cb607cf29325ce814ba7604a5071bc1cbd0ec2818e3002c81c220a28c1cae0a7882a7e0ad901cac0adec292f2e4ca4d63b04b0a8e429f90a6d419f5067dd6a429a54a006da4484ca93a041cae3b5549321a0419b6065882baa06df58a000ae06489c982a4c86012002e4c94107cc00254c9c11f72200a9fc1c730a6ac352807ec5054c82810a6d01cb0001ea574a921a0428ed7a20029c1bf70a1e02b39072842b70063901ca3060a01ba7071fc4))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x43ccfb01a2c3f2066ce176cca811ab0ed8548041a65004a8b841c260a7881c764240788029373260075433041c770a7b41c292f40a6a01dbb06e103bcfa01a650a854180429f807d90286c34296d064e01d2a161076c97d62b0401262ea441c222f10a6941aa00c95218041ce766106ff4af029a2066b0e1029f906a8c321506010a1a090c84108041d2513c6fc072fc012206f981bba141d2407ea9bec1cbe0a2bc32a50601072066d01cff549721a05064c828114009732180551cc868106f90215042011bc0a974180505cc8281065b41f7d06d0029ee065c01cbc0a7b03f01a760162bb007521104b9829b62ad2bc2f72630aba02bb90aedc29f40a7c829ee0a7e81a780a2b41cb606f881d3e068b10d0292306580bc81a763bb072f02a22548721a042a5506011829e40a29c28a1069b0c9859c3295060107dac30819fa0a4073d4196d0098ca905a01b3e003c41cb1441de1073c419fb0aafcc61c82810029fb0a79c1bbb0aec0032a11010a284297c1831780a543180419f5076e49d92003b029e406ee02bb1064a42baf06bb8506bd29725d2810b307d073ec19fe00b7435053bc287f07dc0286f0a5e819ee003a42b750ae9829f50a7841bb50aeb819260aacc1cf506eac1ba30c5ce95318ec10b0067ec287d07db82978067b02af9001ba90ae901cf306ecc19ef0054324041cbc 0x10640da9418042b210c29e07390a3c01ca9060b828bb081caf2f10acdd5dc18e126826a06a9d2cc01620b0ac19ad065fc1c620a8981cb00a1812e001612e10abdc1cb12f40abfcba43066b0206b941fb10719d2dc01602e00abd81c3c0a7e01937066b0bb4283c004fc4f0afc2af5070ec1a7b0adb0abcbec02e10cc10a4c4cc429eca5cb42a0418603280a6f029f53270a0f59e402d0c8012b20abc0b902c29072a1bfddacba9084e8c1e202ee06ea04c01a760a8891e51e91eda8da84013b07a3232ff2f42f20660650098435041c36077b19d829f2070c8c06695da41a6d0eb0a0f8aac43233f9069d81c343ff0a7a01a39077f81b362ec12e06e981a7433184db32a04df04903a948601004dcaa0ab8b80bf4ce0a9029b4369061a802a10c411c1bfe1a90c29fa069e91b01dfc4a606db01ba00a58cba01ba2476099a418770a7a01ba6069f01a6e4750a7f11cc0060c419a90a2b51e018b3001bfc2a52ab06dc169c7d41d7e07eb029612e606300752010428c19a706dfc6c87bc1a69a4db32a04186a85eda4a05fa44a00065fc186e0a2f44d198c012f2f3681c2b2fa0a6b81aa92c1cf10a79cb981c7d071ec70a7cd0a41c2f07894293c18ae0a80b841b7b0c29ac066d81aa7608ec1c751af081bf70a2f07e419e2019b07bc28a60668819760669c012d06de509c1e230a4e8ca41c29) (cond (Nat.blt j 38) 0x4182806be41e6b079c45fc1d21075841c42a730a4b01ab508380c90bb0cb41bc00aeecbb82b22a4d873a069365ce8107cb87dc01cc8401329005d932ea182afe0b0fc19b3071d818612fe470067d4b910a9006ce8f0c28ee06ab0cc01cbc0a4b41a750abd82a6e06ac8ba419fd08bf46901fc03200a7b0ba42afd32e183903e401742fe0a79cba02afc2357ec2e2066f01cf608cb418ff0c18f5071a81cf20add019be07f883bc02fa1a127f06bac00ac8818fd0a4941fb43a42f4005c4e2bf0b0f8d2001d509c12f717e181e3c072f01cb20a8b82a2c0a8a02a240a49c1c3c071a81aa6066e81cee0828fd10016f0a89c1c6b070ecb2fa0a798dacaf4db82af30a8fc29fd0a41f9069dcbe002dcc9410b3070c002e10abd4aec1ae5279073bc19b554a873a0419e60a3fc1fb837e2ef005ac81cbd829e22b9007421204ff81b760a7f321358ec123c2bd0abc41f41a7306dc429f706cb43290c6010c36a5ca015eb066f83e02a3d2f0327066d8282507ecc4cc2a33070c4ba8de41ce5076b419b12f9069f47980166070b828f30a9901df8067b03dcbbc01651622b90abb4db0b94aecbb42afb0abe41c616a10a1941ffb0a7f41c3d2f1065072c41c652f3060c1ca50a828f27280a788016428dacb90ae8ad0bb12bd5ec2afa3200abe01c606a00a1901cb41c182907fe829fc070f0bdc2937 (cond (Nat.blt j 39) 0x4933b0090aaf8024d004321404020eac0202aae0070aac40182ab20050ada40102c750043ba0041b007ba000c6bc1f690021ae0a3a801ad06a2fb7419f81820f2079ec1e7d1bb362006b050c1942fce06cd02bf17019f70693370a88cea0a365072c82b64095f84d01ffc339006ac936432c0ad9cd1002a10cc10b1a43690c60126d7e30a4b990aad4198bdc2aa17e4071ec1cb3074a4cf02b7b0ad9ccb81ff9006a0a071c02bed6019f30aad0194cc829fb3793330a7fce90bd883310d9732804292c14d801cad0acfc30a4d02a770a89293194e813390ad901ff633312e0a9f9f841c7807498cac2b7800694188be4025d480133d181b2c0b08cbd82b2a2f20aa89db95d81c72071e01ff4320063dcbb42927074802a250068cc902b3f137071ed30aabc5071accb018e10602f132a1b14681a706ca41b2706c842a220a8802a7706bf4293084c953a05fac1c702f8068d51f09b001a10c1b290a4c02be645e32c0a7e0bbd3b0447b501c63070c41c650a9c4361086010a9d0292d0a4cc2b220a9f81a272f3078e15903bcc9c1afe0a91a4071e81d2606ae01d8017f70bcc2b272ed282a6f0c1e6d064a81c750acf48fc01cc84810e3441c60005f5a2eb2f10ac94d0b19819ba071f418683253280a7d0de480a7e858c1a7c074d42a710a9b41d330da4218051d819e70aaa0c8e5d6dcac11a9 0x40083481d7c00354ac801182ae004381950ea5c68100306006ec40087702a40082a7b002581bf4002449d402020cf075e01de22e606cf000c2068a400dc07fc800d406da4008df400c81f30032c28740033310023e70051e1550e1c86810042c1af50061be07ab00201d7d0070a5cc0))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
