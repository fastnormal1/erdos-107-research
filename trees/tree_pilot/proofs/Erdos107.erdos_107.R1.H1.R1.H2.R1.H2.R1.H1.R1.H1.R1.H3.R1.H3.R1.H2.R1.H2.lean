import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,true)],[(1692,false),(1128,false)],[(1692,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100edb740407403b25c8101b00dc9740406403725c0101700ca9730400eb00ba8760400e900ba8710400ba00d987504012e00edb6604012c00edb6404012700dc96404012500ca9630406003e6194101612100c986504050600b9865040503f40325d941012000006f0402e5d94100f00a97650400b500d87650400b300d87610400b100c87650400af00a87650400ad00a87610400ab07900987650400a907700987630400eb00edb52040073009875704007100987550400a800b76500400a600a76540400a400a76520400a200a76500400a000876500401003e611410024804c1880261d14101106000987430400b000d86450400ae00d86430400ac00c86450400aa00c86430400a800c86410400a600a86430400a400986410400a206200876470400a0008654404007e0086541040063007654604006100765440404c02e1cc810040098737040000001f040261cd4101100876370405801d94d81014007653404006b00864350400690086433040000009f0402e1c8810040087627040000000f04021d88c100600765260401001d949010000000bc1007652204060021909c1016008642504050021904c1010009321504038018c844100c005321304028014c8441008004321504018010c84c10040043211040000008f0400c8414100000037c100000cf04000000bf0400002bc1 0x1005d037261601004d032a61601009cc3b6dd601003d0372dd601009bc3b6d9601009a83b259601009a037259601008b03f9d9601008a83b5d9601008a0371d9601008983add9601008903a9d960100888369d9601008802e9d9601008ec3b6dd201008e43b6d9201002e8372d9201007e035d95201007d82dd95201007d029d95201008bc3b6e8e01002c0372e8e01004a03b260e01003a032a60e010089c3b6dce010088837258e01004982e5d4e01006e02e1d4e010078835d94e01007802dd94e01006f829d94e01007e43b6d0e01006e81d950e01003c837260a01007cc3b6dca01003c83725ca01007bc3b6d8a01007a837258a01007ac3b6d4a01006802e1d4a01006a839d94a01006a035d94a01006982dd94a010069029d94a01006881d950a01003802e5cca01005c82e1cca01005f01d94ca01005e81d950601005e01d94c601005d81d948601005d02dd94201005c829d94201005c01d950201005b81d94c201005b01d94820101b1a600fedc50406469003fb70c100500fecb00401003f72c0100210017e4803b72d41005f003b72c01005e403fb69c1005dc03fb6941005d803b6e901005d003b6e881005c403fb654100400edc95040000005f0403b72141005ac03b6e1810019803b26081001900372610100188037260810000000fc100ca98404016000edb7604013e) (cond (Nat.blt j 3) 0x100e8f254c864100e86614c864100dfe594c864100df6194c864100deff10c864100de7e90c864100ddfe50c864100dd7650c864100dcf250c864100dc6e50c864100dbea50c864100db4af2610c864100dacdb6190c864100da7d50c864100d9f150c864100d96950c864100d8e550c864100d86150c8641007e4d93fb728241007dcd8bfb724241007d4d83fb71024100becba661d9024100b9e61d50241009b661950241007b4ce3fb70c24100b8661d4c2410099e6194c241002d72e50c24100cb498e6190c241009e3e610824100ca48fe61908241009d2610c8241006f4ca3fb70424100c9bfb644241006e7b7244241002972e5442410028f2e504241009a3e610424100be48be61904241001f72e4c424100a8e61c84241008a661884241008fa6108424100bb7f0c8424100bafe8c8424100ba728c8424100b9fe4c8424100b9724c8424100b8ea4c8424100b8720c8424100afe60c8424100af658c8424100aee54c8424100ae7d0c8424100adf10c8424100ad690c8424100ace50c8424100ac550c84241005d03b6a6201005c83b2a6201005c0372a6201005b83eea620100ab43b6e9e01004b8372e9e01009803fae1e01008f8a9c3b6e1e01008f04a0372e1e0100a8c3b6e9a0100694a843b6e5a010068c488372e5a01009f43b6e9601003f8372e9601005d83b261601 (cond (Nat.blt j 4) 0x50ff661d924100d9d2cbfb715241012c3fb65524100d8fb7255241012b3fb61524100ef7e619524100cf52a3fb728e4100ced29bfb724e4101293fb6a4e4100cdd28bfb720e4100cd5283fb71ce4100ccd1fbfb714e4100bdffb254e4100cbd1ebfb710e41011e3fb650e4100bc7fb250e4100ca7b7250e41011cbfb610e41011b7f2190e41011af6a190e41011a72a190e410119cdf7e6190e4101094fce61d90e4100de661950e4100be5193fb724a4100bdd18bfb710a4100ff4fae61d90a4100dc661950a4100bc50f3fb72864100bbd0ebfb724641010e3fb6a464100bad0dbfb71464100ba50d3fb710641010cbfb690641010c3fb610641010af2a190641010a4cffe619064100f9ced661d9064100cee6195064100aed09bfb70c64101093fb64c64100697f2e4c64100ef4eae61d8c64100cc66194c641005ff2e50c64100fdccb66190c64100ab4fe3fb70864100fdbfb64864100c9fe618864100ebcdf661d8864100dee61d4864100c8661948641005bf2e50864100d98dd661d0864100f94bee6190864100f849efb70c864100efffa4c864100ef7b64c864100eeff24c864100ee44ff6e4c864100edc4ff2e4c864100ed7ea4c864100ecf2a4c864100ec7e60c864100ebee9cc864100eb4cf661cc864100eacb8e618c864100ea7e54c864100e9fa54c864100e97654c8641 0x15e1932ca1b0405e1864c91b04033fb83c91b0405bb932c91b0405b9832c91b0405b7632c91b0405b5532c91b0405b3432c91b040339b94c51b0405b1864c51b0405ad432c51b040333b95c41b0405ab864c41b0405a7532c41b0405a5932c21b0405a3a32b91b0405a1432b91b0405a1864a91b04057d632a91b04057b532a91b040579432a91b04057732a841a04057532a641a0405754ab864951b0404a9862951b04056f632951b04056d432951b0404a3865941b0404a1862941b040567632941b040565532941b04056547b864931b0404f1872931b040477862931b0404ac842931b04053b632931b040539432921b040537532841b0404fe535327651a040533327641a040531532641b04052f325421a04052d321ca0b0402b3b95c90b04052b864c90b040527321c90b040525321c40b040523321940b040439865930b04046e842930b040435865910b040433869420a0404a9879320a0404f7321640b0404f5321540b0404f3321410b0403ab4f6fedca990403a94f4fedca890403a74f2fedc7690403a54f0fedca590403a34eefedc9590403a14ecfedc65904037f4eafedca4904037d4e8fedc9490404e6feda9490403794e4fedc8490403774e2fedc649040429fea96490404bb4befed86490404b9337fec86490404b7fea86490404b8fed7649040473461f987649040471))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1b95dc4b040473b85dc4b040471b8dc94a0406f186dc94a0406ef86da94a0406ed86dc84a040469b8dc54a0406e986dc54a0406e7467b86c94b0406e5a86c94b0406a3876c94b040461b85c94b0406bfa86c54b04043db8ca94a0406bb86ca94a0406b986ca54a0406b786c954a040675876a94b04063287a954a0406b186a954a04066f63d876954b0406b0edafc3b0405636aeedcfa3b0405616acedcf93b0406aaed8f93b040523ec8f93b040423cb8f93b0405396a4edcf43b0406a2ed8f43b04062b987f43b0403f9b85dc3b0403fdb94dc3b0403f5b84dc3b040675864dc3b0403f1b84d93b0403efb8dc93a0403edb8dc43a04066d864ca3b0403ebb85c93b0403efb94c93b0403e7b84c93b040665864c93b04066487c963a040621876a93b04063f864a93b04063d573864983b0405fb5e9876953b04063956f864953b0405f75e5876943b0405e3875943b040569865943b0405bf879543a040565869543a04062d864dc2b04062b864d92b040629864c92b0405e75b5876952b0405e55b3876942b0405b1875942b040537865942b040535863942b0405bd5ab876932b0405a9875932b04052f865932b0405f752d864932b0405a3879532a040529869532a04057f879432a04056e748532a0405ad768432a04036fb94dc1b0405e9864dc1b0405e5932dc1b0405e5864ca1b040 (cond (Nat.blt j 7) 0x4300cb53ad3b5ea18c41d90ca0157001ae41824edcfeab0406b70608bb73fa6c1001820edafc9b0406b37feedcfa9b0406b17fcedcf98b0407faedaf98b0407f8edfca8a0407f6edfba8a0406f27f4edfc98a0406f0ebfc98a0406ee56bdbfc98a0406eceafc98a0406eadafc98a0406aa7eaedfa98a0406e667ddcec98a0406e4baec98a0406a4679dcea98a0406e0badc98a0406a0baca98a04076998fcb7a0407bcedfca7a04076598fca7a0407b8edfba7a04076198fba7a0406b67b4edfc97a0406b4eafc97a0407b0edfc87a04073998eda7a0406aebadc97a0407aaed7f96b0407a8edfcb6a0407a6edfca6a0407a4edfba6a0407a07a2edfc96a0407a0edfa96a04077cb8ec96a04077aa7ec96a04077873787ec96a04062ddced86a040774badc96a0407724efb8dc96a040770a8dc96a04076eb7dc96a04076ca7dc96a04076a72987dc96a04072787dc86a040766ba7c96b040764723a87c96b04072187ca96a0405f7762edcf95b040760ed8f95b0404bbcb8f95b04073ced6f95b0404b5b8dc95a040638a7b985a0406faa7b765a0405e9734edcf94b040732ed8f94b0404abdb8f94b0404abcb8f94b04072ced7f94b04072aed6f94b040725e86f94b040723d86f94b040721c86f94b0405b7722edcf54b040720ed8f54b0406fb631986f54b0406f986ed94a04047b 0x12bc932c10b04bbd6c404e8187209014fc187ea5b862a041e40190c8010a52108051b0f4e4526431a052cc29d48201c94310905498c428101ca41ec4c41e09e402194cc1113f8348021949410a16ed07e13101c9802194d414fb5772750750f76650777630781310fe872804389a802a17996c97c83b5c86012c2915e485bf76dc93a048d219724ec10a76328069ee0ca81a7dc86a040369c88100aa0a981d9086016ef421530b0436e243a01be41add904637060886439216d4a8dbb5afc8550c281295b006f706976200fe974058d1cacd009431704976ec94a05dbb6528100c9435040325054100d943505e4701faa76b94b05b9dad4dcc9e4032440c12aa56c01bb5f543dc18c3fa9d2010fea75804300183b32c27006801ba516d7dc1b56a7b854a0475284286b09854219061524cac10742108052bc01d0c901a74b93b04015e3418c1d50ca0146da75b94b04700b9435055ac04640076434069dae4ec100643130559c150c4201018bc29d90a0142047605421080405324e4a7b843a0459401ec1bc00c9313050cc06b200fec970418d50eb0ed87380529003fb25416ed00fe984042e83fa1d6010b55bb7e367b6390076326052b02d83fa9ce010fea728069ee18e81a7b853a069ee18a8147db8ec95a041d8c82014a31efa7b953a044076210804acc9e549cfd44bc7dc5dd0c9442c1)) (cond (Nat.blt j 9) 0x10a2069062cc186e3a03382fc00d7647050b429040ef13e5e73ab2c8dc8bd49d9068175dc43a04f0028418b347e37c270061a81a89e92a03721d6012c288d855f470732e9843c90b0446720704322b20a86218061b70ca81002a01cc1ca10b246c101a856f4e842988940294c90186dc43a0696e18e81017fc183f0a356500943150428c3b5d4a010053200054990428175dc63a04025040c1632c90b058a02e18ca010a8863d91b041f50c7242c1f94310905db710e811f50002e194816b900b865405f81af06e86e0b28019484c10675330a76208046104c1206206e862c10b0618b706c15fa03f250c641281b92e007b9108ac5744ac94b776dc94a048e076b85a216e1fa01edc372196017c8228a6dc94a06db7252816049844ba4b2a5b642a042990ca01065660002e829d90e012fc2ae536006a41f95f4800b8750043b61d6016a10ff1a3533fc9430904be0bc82d429d88601a5b762a052a08590c2817002f0758432a0588c0324c8c136252852c654993d2e13a4ec10f7a5b842a048060dc9c8ae900642108051842dc1b0578007617700b30b17760e577f67b16d1690f30b40b5669ee196810b86528042e194e010ed8658043fa196010eda758054f47b47945cc29d4ca012a806906b12594842415f50a7521804b8005650661c1b82952dc9940190c88106432080564bb101d484201 (cond (Nat.blt j 10) 0x16529c29cc8201107884ee197252c13237e700954330402bd531f54320905f9000648819212c18fd64e8c18211b30609419aa5eb065e46c5efcdfc02610cc17ec26a629431a043b69c2010eda728043b69ce01066ae9ee182811a71a5179a7b943a05191888f90ff1799ac86a1aa95f12c8c95042812e35a9542c10b05fc802e523b4e701cc0187d0e90eb0ee34032e50c10dc9438043250c601a5b943a055c019a17d7890880294c9811c5b034730ea3710a87528043015ecf8c6ac49000c94328051b4191fac3ca1f250e816e60663241a8015e53b4af51b469c194390dac0063a8da002590cc14b977d7372352335fd0ac0fc0e25775f143536906c0af0a53208046b0c9904281fc94109040082e4300ac88a14a007f700ba861069ae196810b40b60eda658042e01c4182900fdc93058d54f54cd3c52bd42c200252c32e17a07b002c82815ad4d52fcabd0fc5e570b607a0639880ba069863c91b0440b73760a85cca9a6a80a6468c86f93b04b9c28c78ddb70ca8172c002fd68610f246c10bf0d84328043808f419806f0062fc35fc6b65f23e823c26a77614a1be51c57e01bbcc84032e44c10f800da7610441665f96b35ef3e5142e08e5dcc193a50036e1041a5b843a0404fe32016c0e50018af5f55eb00f96450418ac2341bc16a06b3a24301429d475d843a0402f80a107f7f7 0x44f4029d89011700a7210806df721a8106481fdddb720e8176dc84a060cb242c1120a5b832a04fbd1ddca10c681628310a044b44b8f94c8c0065fc187643a009843705dc5df5cfdda54a4813e658432a04590eb0ea038e9bb212817edc84f93b04a880061c50d437218a0113b1f272076c76673a7640a54308043720ca0113e3a63a2a5b764a05dae0ca81b7ec86a04edc18ec6e97e54ff0ba001d81dc5a9c1e51e4007542405dc5ab47b85c0bd5b9d7bd8ee14b246c1432c90b069ed94a81b6dc85a0597710e81063e43b594a0100186a060a19f05fc7d41bc0064cc1ccc06690182b06006d06e0eda748047d19b07c99c29ed8ca816c7e9bbcf8c80c1867679c953209047c4b900064bc7060fc19a0205c05067a19858e47906d6d97a4ec11af0074326046bc6c418ee7313997724e8100192b6e516c106b85e06b06a87800064a9de97fa9ed95281060e4026195416b45b257000cb92304032e4cc1a74b92b069ee4ca811aa0743108047164b65c93b04e889a29ee14a811a20ed65480468869138a61484241721060ecd859770ca8100ebc1837060cfe54c4241531c90b05ca4a9d93714e81b6dc53a045f418bc5ff0ed64280401aa432950b059f1a892d29ee5528101ec9fb0196527453c4f407b1bd219e8798ca04fc07634d43ab7e72569d3e53cc1d95750e5016d0eda328040369cd01)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x176e0638002995041ba5c94b043ee94e01533063ed96a10e81ba8c94b043eea1a0100fba8406196a4ec10fb865804018bd8ac0cd8a6726265e44e8464ba6c94b054c46d03ee8ca014f2bac943a06eb710e8172c37400cfcbec19e76215bf0fba6580431b15f03e02aabadc87a04063a43c2a8badc86a040064adfe819200feba38043fae96010feba68043fae9e011b80be122298a889dc9803250cc162314cbc19bd063bc18bd061b5557b5774a16af06a63f00c930505ae1ec9af07a4032440411b123f23d2a77731b26331b41a4a6ed84a040066ac29019680e40e507a1b9183079067e18cce848cc2ac8d08d59f5af48e91f5dfc18e7852931b0400743208055e08b9ae00066f839c1841964063f8b103060dc38038802a1c0812665766e46b826a2330041405f02760c8320805aec00b4067cc187a06180c897a96884a4ed89adca00069a0f1ec6bf066bc18e12310a63208043dd5b1960c82816252802990d014ae1727680019b4065f5fb42fc1d97063d01ac19ea5e162d6250afa65b94b04e989b83cc3fa996010680601e6062a59ed9629621085b05bc182317214192c7b10cbe46d99dc5e80620628062a19e886b864197472662e5e24c6d476760a62108040298c90100a6424069b720e81a6dc84a04a1292cfe506e774cbcfc401af6220dc863805ac46f0196d0dc8728051 (cond (Nat.blt j 13) 0x16bb6b900d97510418287347266ee6b606890ff003b6610100d875206a57102c100c941304032904c100c94230403190cc10e5a95c43b043b61ca010096501057c94d94915982e194201231333337532c40b04cd21b714e81862a41b043b618a0101e814f00254c84106694197f521ca94319072a50c2412f62b8ca9310904b94034e5e94fd065ec01a4067f418a40ac0fba73804decde43ee9d60100a973204ccc18e900a9752041ab50699828c3ee98e010fba6480429cea133e036a07d33607e23a0fb8628043ee18e0107e361aa54e8147516196a52c1cba9419072ea50e415bc4f0065b8017707906aa01979065bc192f7bd3201538cfaf2ea4c2410fb8548061524c2c101de65530c6c1065a1be81ceea770ec1032ea54641cba9529072ea54e415a54f15254bf2f32f501ee1b81ad99d18c98b0032a40c100ca91304032a48c100ca93304032a50c179400a6431052cae9324ec10640fba428053ba8c95b0592a14e8176a064e002994c41ba5c93b043ee9520110192f12054a832a0597720e8152d01952a42c1654a92b0433c182452a2ac64dc83a05bfc4880064f83900150800165dca4a0690b242c100af41a650a842a383eea1e013aea324ec1403ee94a010a84328045bc03210d410643108053fa0c7242c165a832a054aa0c6810649c012a76653a0fba43806eb255281 0x107a064e81ae5581f01a75064e0b1ddc9886dc42a0423af37c0753b35e37e53e30642ea0605b30638dc061001a64069cc1936078064e0192e7c18c18b2060910870c2c1a94c32b0596508681005aa1b10ca815ab5ad3b40ed753804606291ec218b106c13bb06495ae54fcaa00068f08d01c0193006aecc072341ba920b24a5bc2b01c406289eb8032500c107e621940b052327001a39231069a0192b06d064b49fcaa502b3632940b059caa53042c14018b5008b81a3606a064a81ba30b862080401908081ca94209056cc2e18860106ac42ea596010ba9628041a3f0648803250dc1242ea4ca0100a9435061d6a4ec100943220418e707532080462f7062a194a506c1a94dc1b0400689c1a36063e5b063edfd5abc5659432a050cb042c1063bc18a32f2a93dc1b045001a23068c818f55c18f7074a94dc3b04da4187007500c93030594a4c6c1621930b04bb00067f92063c81a2b00feca707ea19524177a76407bca865490403f6a1810ac00ca94504e9dadd0cc3f61ce017ec1419e60f1865a43b0419803290cc1064722865dc4b0400a66b2007532305fc59958bc1b2786dc95a072a508641ca94109043b618e015731e536b0019ee1e600feca50418e1068f82ea5d601069ac2ea58e010ba96080419f9062f0032a54c100da95306a57712c1a95c54b06a57252c1a95ca4b06a57192c1)) (cond (Nat.blt j 15) 0x43b019ac141be106eec1aa0069a002550941063d50e17ec18a566312720ef41aa5542931b04183e129425310a04006ad0ab03a019a843606b842e09006543305fcc9f9fc57ddfb5fac194dd567e53e21bd06285e46100fda84041a6c067b93b1ef98f8dd8d983f61ca010764208056f98e018fe060c250b0c2c13fd87a942a042bea530c2c137a07406a07c069010b92cba954904312a0b112b0ff59b861ea54e816f6069d802a106ae0ca8dacdb0c767068ac19e54e34bd062add0eda85805d44db0cf0acba94090449f2ea50a41ba9dc4b0594a502c16be07c6247b00b8520804bf4dc2ea710ec185a932a061b724e81064f00118062b4efc0069f89d8d84bfc2c819724200a213053c00dca84047210acca15acd854bdfa5efddf44b18fc4b56edbb5bacff86069a59ae16a50e81065a818a64ee20933028b30da40069ec9cc2bc196f06be8ff41fc1ac2b82ea54a010ba9538041f0be8cf0187b0b853280497e47ba77873612712812912a53667a5bc40372a16010dca87805091591b90fdc1a620659018a06644e887dc43a0617710e813280ed8528061d6a4ac1852a91b04cf80268069c0290196406bbc180ccc18723320b86518041b25069f81aaf4a94a74a32fa00eda740403b6a1010eda87804c80cc03b61c2013bc4fd060fc20040ba9438061d6a52c1061d8ea000699c0150c981 (cond (Nat.blt j 16) 0x1065a01caf4b630b94706bf01ae446e065c92cc37215201a8c954a04372552015fd061065d48d479cac6147242c135362a851a059001b2e065881b670dc8438041b3c16123200ecba00403b6e8010600eda868052b0372a1a01070b84d5cbaed86a043b618601b7ed86a0403b619010ba632804021884410feb75804806bc19c81930093994480671064bc1965061b610b242c12a0a82c91b04a8a9b710e812a232d65a842a0418b51f33ea75ba82a04006ecc18792ac063fc18fb2f10ba653804ea65dc4b052f6ea3712c10eda62804193b62a841a06107242c1001b77064a0032615017ab3d2dc18630ba8658042ea10e01a8dc54a06a3725281064a418fd069fd8fc1bf406af6a17712c1063b82ea14e01001aec06ee81bbd06fb41afb066f848019e054025950410097541056f96f01bed06ac81a7a008754404485e8548d3f41f41f84c50e818bd1c02a54d4162c62a67646943d46806488192046656c101838ba9dc5b0495a107f0f96fb062f72a54424146246500af5df41a6700c951305ae1bd9bd0cf84c8cd0006b8c3dc19b70fb77b4fd07912b06bc819b5062c5dac6464c5432090418fa0094321055954a9dc43a06a77152816b3060bc006af83c819b2062b19a8f06bb419b0064d18a32a54c641a95c53b06a5770ec1ca953090467e2064a0efc4b550b0c2c13f0573127001ab8 0x450af0b107155a095a8186400df53683468bad865a05fd01ac036d6f32a70aa002c42d9bc819a206dc000618d4ae9f210e8156c001b7f520073e8193d7419b31b32a40744305bd06eb81d42d01a7352106ee01cc1c7a0618d60679418f16235f100c640304031904c100c84130419b406699fa81b2c7c019500c1453e4200253e375306f5ec80071f81b6507106394183722ba85c94b069f250e8137a0dca75804ef9d6a50e81070d401d4c981461109e0ffdb901b6207b065d2997252c10a70dca628049a01f40369862c91b04ce82ea18a01431432265652c41b05ef995037294a015297250e8100d8dfd5fdcf941b396bb07a3f652f1c1829001b6a06e8c5f89bdf3fb5a84eb0b76438052b41b787c1f81806068cdfdc1a37a8dc43a0419f27b606cd01c770f4068a8ff02ea0ca0152b066ac182508fc939dadc1b3500cf9efa1b250e817ef3bf001b6433c065e01b7d601c3f060a01cbf064882d401d9090106dc85dc9a18641e1a4e10703c19392a91750ba8638058b94981ac19a00669818ae00dc947041af106272372f72b865d94b05eb81d9042014220ba7328041a803194d417ada7dc43a06eb7196814210ba532805d6a10a81a5dc63a050943b694a0152a841a04006cd4cb45a48e8a06d90b06a3af4b108190fe53e4e9419792b5001b3406fb01b63239285a090692c1841b6d))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x41ca072e066d0029d5041781b14d0ac8ad52b14f424a246a060bc1ec2986d90e4f9c3ac1d02a81cc0072b418ae5683ad0b272a0739c193a006541305cb4e9db06eacc8c1ac19b306c5390e83b30e9001bbc06fac7c0b842c42c83c42cc1c701e046d53d5fa067c1e0c186a06a901aaa06999b80182a00da833041ba707e073a9b501a7d581d55fc19ff061e41d91994edcac1ba900ec818a20c7643804186d070a01c301f953a074d0197712a077067b51a97dd3f41be80ee0b053b0b1537281cbe3418b30679c18210678ce065a41ca562d5633c2b43a402a10c8157cba8d92b043b690e01067e819220a82108042d8447846049ddc1823077060941e03841f29f610e81a5d843a051e41f41ec1f92800533067981c7e53c0a6624074b4197007053012306a4f637c2b62f82fc1019a806b980369904152d0ae62d0b70b106dfc0071a019e4074ac1cb306de01b603614ea067b819e863863653a181f83815d019f4061a19f0998ad0bd82e990e01066969b25528152a754b42801fc0061d41bbc0e20a4072c818a700da853043073ec1a3606498192253600da843042ed5bc18f776d4362f16fb064a419a106de549ce84006ea97a02fc6f81a7e06fed4b06b9fe01b01b4a07e00dc8660422220719c856d067b42d500c18fb014a81bb74d1b925e0061980070ec88002a1d48107191bd13473 (cond (Nat.blt j 19) 0x137d0e4070a01bfea83c91b041881852952983710ca0167a001c27070d88eccb03f03f44f03f96a41afb061241973063dd6c48ac18e56e732906dc69db252c15f006d98dc8196c074bcc0fe069a8192646e073984d42e01d2b0af5c55704736c1f039419fc068c1fd19e19e92903710c2015a10610b7632804010c80415a10f0001af006ac8ef0187c06fd8dd5eb2a1324ec106aec96fb0b76218050d40074a01d24070b83d81bb106cbd7e578c1b6912e0b163700eda72046c403fa9d0106cf41b3b4a632752c064a44c0e081ab93b77a706fc40074941d21326064a04bcd52b06588019508c156553252756900c931504197a28541daea1281381bef009842104187cfc94219054a96a41a75292d8006890498da41bf4528430a054a104281943c10b06a13706c1069c00073e81cf62fb063f44902ea14a01067f8fe6507042c15a1069b5dbb612814ad0084320042ea10a010a6a84dc3b06a0f706c133d06fa01bbe528310a054a10c6814be001cb6062dd5c41cf00658cb068bc1b41cec0be071eced9ccc1f42ec1ce2062ac506bdd7856ac1b310f60a60ba8738041957f9cd819bc066e83e4ee41bb45620076324041a2b064dceed58e107102c106b001cb4072c8eec18b356d3b20b7068ac1cec06907972f0097433041ce7064f81ce90ba0689818a006b6a22e442a0dc8738042e9d0e01 0x164a832a046f95cc6e41aff3395eb06001ed81a6c06cc8c8d6a02e990a01068a40066997d0eb43b69920128c810881a69325070dc0071a01d36076801a3e165066917c91b81da2071dc9b00194c9812432a99724ac1333666060b8ffcc880066857bdeac19f106aec19ad066941d50c2015ab75dc84a043b5d46014b675a831a04c32d06c8cc84e916ac03b69901067f908403290609ccb02e99520106698197e066f0b001c3d435271362132071b04cc5c81b315bf2610a20759819b90668c192d1ab0630a15e70777c1aa1066a4193d063edbf4cfc1f41ba7068c4029d90c15cce0cb839d898cbc1b7c3a848c8ccc894fe4ff00a86520539818ab46a12210c91d6a10e8106ca01a64060a039c8c5ab297710e8152613c123136124461165001a6c46f3224a10543208054ace91d6a0ca81523062c13b9280486c932a04406bbdcbc00748ce996d81c633fe3ab37a068a8406c881af606b9018ae2fd0ba6218051f14f01c277bd32006bb5189cb69b70ca81015ed1f83e5daa10a814fd5ae067a02e994a010bd0be62a831a044e44e824652f85752fa00c89daa10e8106fe96a10880070ac18fb5b522f070e8cc04848fc4805816b41aff0653418e96eb32d06dd465f506dacddd1cc1ceb074d01d301230b4064ac1977069bc1c62065c5112213a0bd70a575562478066b4182a1364ec111e)) (cond (Nat.blt j 21) 0x11f11b31eb5b52e063e1b416e3c1a7a061a094fb26f06ff01df406ac901b9060896eea3724e81a6dc93a042dd92ea0e81173b7eda6a041c2606de83fadd201b6dc93a057c9d2d8ca81001d6c465066d01b7056f061e97f97c01a74067f0c072b81c2875baa152442c1548210a041bfe00c910504ef5d2ea0a8106cbaa0b706c1012981a3606c8169c02ea1981067ac1a3906b8c1b230779cb1fe06329b241af16e306f8461038c1afb932c30b064c70c2c15b05e2001d6243b242fd7a8192c067a8aa81c7206be12a85dc3b0520299324ec164dc93a05a9919c0074f41a31068b419e31f64c1afb0043200056a82dd90a0106bd55f10d019bf62d076f4a071ac19e30600df8428cfb5d6ea128106ed80324cb242c15b75a50019bb629076e403721101066a803210cc1006bea1710ec10669c09854209056802ea152015afa85c93b064c7242c1001c750758c1d2d066c57fdefc19b3068841aeb47b076bd7dcaa41b6916a072905acba98d58e7eea10e41065f819a406ae019e0066d8197432a3777b233b074993fcdd90941bbe4b32273fb53a341dba071a0198333e060f05241c6206b9819fc1848c7207955e823600675f257d57b066d01c3c016e86fc19b3070ec0074a819ae5fc7b04fd423076a81a6816f066c037210a01341c3920183974a832a045070f819f8a65c93b043f837299201 (cond (Nat.blt j 22) 0x4183b5a84ae00dc864051cc1b60068e98ccb06ae81ab826d0b20dc6428041d42141dc7073a42c00068d9a9019fa060e1695a88186406a981ae6fa93109040254c8c10a6073981aa000183b64ca93a047b819a6001b6b068cc9981c81a3167f067d4183346c5a006ce4183f0710738c1aed532c90b072a3e56c17374b26f34b4001bfa068b99f019f2060c01da44390dc8618055f19e41a33068f41a2f06c9d7dd8b58ec187d62e068e41abd073ac1c65060d50ec1c3d06274ba93a04032ea441065fc79d31f10781eda85c92b059b0021d4841078c40073b01ded4e407690c801cfb66e3f11e11e22211e40fea868047882bc1e250788c18350087437041ae006af81d9e1f90ba8618045ed1e89077fc1cb7071cc7c19958f81ae906b9c1baf06b941ae1532910b059987f2a3b6568172b06d9c796a3b6968113ba8dc95a04037244c1862d91b0479403699441728062b9cb06f5284c4a34c1aa05fe001ce13e60a506d074d01c2b2f51b6073c06dc7d85cc7c019fd66b06bdc1dfb1b86631b92e55ba501a7f061b4e7ff0e152006b27406a0f207084606c941a2d090ac1c35068a58ac193b06dc41b7b0e27bb4f6012e01d78471501c2c06fd1f6200688215324ec1072e428a9b72168107f47708193847806de01cb27b8479017e4c386fc04b4072f01ceb0a03e1068074bc1c262f01b11b2 0x106ff81d2e06291f23800dca95040079d81b34072c18f5ae8187c069e9ba01cb24a8072a84841d26061c03724ca010628c18a706dcc6099e41bff0708c1bf71f7074ad40ef4ea73d4f6019e5d2e0ca8174ba83a072a0c82410018a200c95350489c1c6706bd59c7e55086410ec0bf0640af001d3d077b41c37070d41a716bf079b41b2b069cc1ae1079bc1a803fae9010759c03b2e88100feba6041b76069f81a32067c019ea435061c08bc1de45bd4a94344e3071f15c4800cba8104036ea0410bd3f73e600dca8505aecb892d97d43073dc3c839818f776a832a042fc38c1cfc06e801ab60e00e11bd0e227f6340bc6353fa6ac121001e6506c8c8a81a6b06e8c1e67069d41a6d06aac3a40150c0813f60fc631063d019a606ef18d41be60fa0748018263f90fb53b001de30699dad41a2b061a56d92f1289acc1b6f0798c1b21061c41875069a41ba107994f06fb41bf1066941bbb1e5073e58901b7d63006bdc1be5061bc1825381ba51c19bb22312b0b5ca8f93b044ed3901cfe4e5101a722c2a41c3e47412712ba76c93b054f9bcc3b5d9201003a93829970cac1726001df3070b54acbe41a616af076dc03721d010719895af078f01afa59db2a4e8165ca93a043fc3719520146b069a41c35075420805d6ea5281001a3a6a8067f8183c0d1d56a41b62101e88001db5068e5a9c19fd))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x4bc95884a5812a7272780bd0f406dfc1d6f0018ea00c9531041aa706af41b2b06fd4192b0a86ba2f06a5075b44a19e01bf106c9da904b4509ad9bb51281aff0638cf0f7276725001aba728063a08c13d4fb018e206ae01ab6062d1cb0cc89069f01aa02e9071d036a55201fca9539040062a4183506fa4b8c0079a01df706ad9c903f01ab806c981bf05a006ae933a613706f6e134192667f0f80a07b0072b83e492063f915ac53c4fa2197292c172700dca4507f2a50e41071b400cfa41bb8071b0022726d6ac06ede4c7282c1001db706ab4f98895aa80063f81eac062d81f036a4ca01223fca843905a9c38ff24c42412666f5003c0de8706ad81ba406cd01c2a629064b9dc9c81ae00310c80106adceec1b2b00c6422041c6252d06ce803f2a54164da93a0418ae0746f00bd261001de607a841b3f062bc1aa706efc1ea30629cd2ea0e4141ab106aa401950dc11250c21680e7071f1df83985941b260606676b2061070a81c227322227c0062ac1c48fc1b419f706f8418c006cc81c247226b026206c9149c00799818af3dec438090628c1c75072841de2079fc1f01b3906a85bbc1e7d06cec1cb9072dc1952bd9901cb16e1206141d3306d96a54c824174b853a0402a595414ee67e06c801a148c1b1da01b2e001dbe061079e4b8854ee4fa23d6fd06cb418a50602390c0062a81c26 0x4277236e40da400608c1b3b5d7ac19313ba016e81d64078881cb8062aa1b2a4e810608c1b2b3b563b629065fd6f0192f067ed7a8ee17a405b86a2441ee332e272078814dc1cfc075e9dc9df100a463a0727273dab4ee07141cb6062a01a7cfa943190403ea514186ca43a04ee01be5001d720097321041da707d1807fa061e2a1b10ec10ba87280403f2514163e065a41bbd01d90d87f2a506410628e1ea50e8173500943230405aa075b00258c8413a076d0c1df11019390739455f97e77f17f31ae73f063ccc016a0dfddb01d6afa96219041ceb074c41def07c8019f5067b4ec19f1d6e18a81064d81ce20ba8758057d5f8dfb5fbc2dd906011a973a061e818f85805a30e0078076f81ae906b9dcd41dc1d650739deede95dbc1cf5258b19b4ae98d818ef06b9418e9063841aa9072841b79064dc4a5f841d3f072fc1ee763e064cc337a0818b966f7391873ac3ad678001bf806ca8ea9be0eb0ead9dc0079dc1ae706b95ccd8d018bf06a9c1c7f06ddc19356af064bccd04ad6bc373766d062dcd941bf706ca4d9e18b0c6c172603f2a4c641fca930904f6bc421930b04bdc0072a41cb3063b41bb96ca075ac1cf77b9073bc406da41c3f63e0658dcd41b6306bb418b1071e4fc41b716418e727b0c1b616bf6e00b400dba9105ca09e43bc19362b606e802f8006395e941cb1063ac1abf) (cond (Nat.blt j 26) 0x57fc0063f97f21b2a5681fa95409041e2a0189df84ff82945903f01e62079bc183f7f35a62a12e106bec03b6a18171ca01df2061901de2076b81f6a07ce52158a419e06370c2074901b7806ba819ec0b62f007cdc00ef0c0063c10c81c66076f007b93b6077078018881e6a5a1076b1f98fd81f77343b036fc068f01c385f4063a01dba7b8071a3f2a54641063ec06207ba6a2649ca86539072a18c641a86c95b06a1b14ec107ce81df607631080403f25541fc531090407bc7ae0aa3ab47f063b81db07a1070f81a3477f063cbea544241001cf4063981aba0600a6181f27017d41d7f076ddebdee437250601068d803f250c167500fa94704366d0764318041f223ff0a14787a706ad428c1cef01ea97a01968066aa1aa50e81781de506ffc1ab77a5068cdb0da9538041ab2073b32a7d52c1fca9549041c2c0659805eb074bc1d756b506409bfc1a2d3eb064fdb807c019818290749c05ea7a4078c95a4f85eb81dac064074b9ad41bf44c1bbe442d01bb867337b6b42a43be07cfc707c901be8a86c93b04018c808177e37b701932062f9d1ed77106fe81826432910b0470748c90dca6580418594aa46c16ba017902b81d6e77e0b86318059940190c4816bc1d0ed9c41bf4062a1de0dd729be52c1062dc37298e012a0067b1ffbf2a44241073ed8ca442c175b863a04ef000a67765bf5ed (cond (Nat.blt j 27) 0x106a8437290e0108e06090d88598ca95b81fe322872933a06b9818b63a433b36333d76573e58066f064fc1b2707dd019350609460af32f3390aab7dca6a06907242c1652a41b041da87610e7019ac3a481dff57a93841941b3106dcc1bbf072dc182f46207f8147f407df0193363d6bb7350c1931082d56767067cdd800064e8196006c88ff40079e59a439dfc9fec6984f81ea4064c55cc1dbb26c5e807de98edcccefc4fdc815b41b3b07ef0884c8c3aa18a0118d53756600eca8705fed4e03b29d601378237001f3906cf41c777ee001e74664075d12e9e06ca99981bb8072c10ec1fb70e21a1139079fc4e81e70066e0c2cbf880da8628055841afd2bc2a96fc062a4606cb5fd41be5060cccb41ab9b7c842a041cf232d0b7210804bcdcaa106810dca7280400ca8628041af700a862204bcc1faf5bb1f406898b80c981ab22f837032732f2ee7312ef75a862a040075a98e9406c818f02e50ca0106be41bad7fd43007eb80190848135b85c8cc075c832a50e01fa942190485b52fa6b8081a20001aad3e685c943a0437214a010fea5042412fc662063e90c5a8819a80214a506c1725069c819b86a0065e018f8078901aa6002b45b01e3b7f97e106bf41b277ff2efb7ca96a04006bcc18f306e841ae54e44e73bf068dcee81aa53be0024e646c4b3064981de4071c80076c425aa7bd568 0x54e41a6c069e01dd0d1caddb50e81afa43843343701a841b7107b898801fea07fd801d9080107ff5dd401d4c9010075426043e41dba062f01bf206d901a68069d0196406bd01e720c1cb0072e018f806498196e4320fd8758041b3543e43001a9c19f26ec001eab67b241b6b07af17e81f7c06d9c1fee2330f91b817007ad85c4cd547c1867181b350739c1bef06d841b3b069955e4196f11cd0182436506bc418e1069c41ce13af366078cd9b5d95d981af309dc0184cb9da4cb4da01cad063d40069c194b246c136c36733536b368336269072ac18f3001ea86781b516d16e33207acc186406cf95d8606da01eb95f706fb01a6206e801ce4701b324403faa14100eda8704186407fa48b81fa706db8193e2b866839681d841ca8069b01de806bb818f0063f056eebae865a05d8dbddd6a18e81363691cc991da5a90d98d9cea0007a8d9cc1fe60f11b016807ab85a53a41b41cbf06f9c1b3906ccd03c18255f222b068f41967241caf072941cad069a41cb9063b41963078ac1b2b52a66506a8dcf5cf8be0406bacd8898c532d4585710609ce94d94df83064ed5f41de5260a76dc4b055d9d80ddd82617674713656a23a6001ea16714e706b06f9470699ce0728c18eb1ae16607ab03bcd0608d7c01b3706cc41965072dc1e296632f6068edcf01ae9360261072f41cab73b065841b29528))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x147c01ba01a7806e914b8192001af41c6107fb8706cd41bad07bf8283e19d99e9c5068c4406e8c1e21063fc18f9779060d81a337d2f1ec92f54a0e070dc010c40c16ec0e273e863dc1b05ccc1d614bf01ae81c3e6bd06680df8186a0ae07173c0a5077d02980073bc1cf3065fc1c00068c0e841cec01adc1fb8481bb307ab5e89aa53ac1b7d070c41e6152206ae41af952b73901ad81ba607bdd8d52b52a8dd8183f0764308055201d21078fc1df9063dc196f063c5dc4182e073ac1a2b141eab7a04ec10dfc606bddcdc3b830748c1961528073d54a61b150e8106ec0006e8d39cfdc1e6b070ac1cf5065d4006ac81aac070b01c2a4e6065d01e6a073d006b10739c1a29072edded2c12c53f1fa41c2b08dec1a73074ddfb12d43d1ca5ccc06e1941ca0b041cf9076b53a0196b124060f51b006ae06df81eef62d07ebd2942823077302070881b7406db8183e069e0dc828dbedcc1cddde41e740a207dd81e01e41e806ad06df41e37077c418ef0659dda403250141101a2200c43050420688c1cb57754aa4ab47c4f672d07095c8c06aa06590032501c1078cc1ead7744e000c9507040314c1410c1c21064cd3c81ce706ba41e3f72900c6541053e81ba2001b754b93e907a9c1bfd00c540304196601a8c1b7307b9188a50f242c1072d01cbc064f01968063f0197206fd81b62060c81b3a (cond (Nat.blt j 30) 0x1069a81e2c140066cea1b0cac1a86ca3b054981e25078a41a6786da32a040070dc2a81c3f063e41a2500dc862041db606fe14072b0287706881ce01db2072e81c6e06fa060fd17e08ce9ee41e28069a0033347c076d52521640b041c3c063d81a2c7b4072a9fed50fc06093aebe62c17b40eba658041824666060cc1e66100063c41c6953dfa94309041d3406080cd1101cfc182801cf818be01cf4684073c062f8073b060d0073a1b501ce43ae1960101cdc182201cd83ae18a0101cd1ff807337b501cc93b0073116f01cc149c007cfc894007cfc0372e881001e3c00fcb95040078d003f2e141001e30221001e311ff01c9802ea18c1001e2e00cb8570407227ab01c85ea4007f81ae4007efc026194c1001e2b00db943040078adbf4007888036e10c1001e2200cb84704007880032e10c1001fea73d001fe900a964104007885ab00077e0036e0cc1001fae009863504007f8d998007f89b88007f8002590dc1001fbe6f6001df76a101b9802e1888101b9028394b84b94bb0ad16207206ed01f2566306a3c1ff5071a0e06cf087b77661c3065f819aa066b1ad8187407b7347ae12efa9420905efc1a6b7b801b881ff306ec81ba87f95f40649018fe06fd9df93d9eb035b57be7b7064069a81a722f40a0ec5d61b6a4e814be061bd1f80943ca1b05db81c31076f54e0197b066d4186d 0x1062f018b376407a99fcceeda819cc00c1aa5067f473ef7e12be7f22818b2241f7d219d9ee00077b01c22071981ca8077c028b142e070d01f76301ce62c1837281e383c1c3206e0b3079a81c78064c8280186c060cc1ee0060374137079881a6606a8803e50d4106a8c36a1960136cb6dc32a0419310eb621805ecfadbe52c1a6d832a04adc3a988601ea6f94b040181de70a2a10941c2b07db41c6f064a41cbd0a3a82c81a1bd97b4cbc1f37060dc193b064c440b64328042060cd7060adda04b41de2073a81c7e068f1201dfc1aed070ec1881eb95780035ea064b81c6c06499bcc1941de40a2950881c2807da81c260620a3d41e6a079a01ae806bb10e0780de41841c3a070e019b2441f36079c81eb05636c1865581e76065810c878c698192afca9409040077881c24060071a81924342079a01e64079890d9fa81a7c070e01de007cd01bf65607e5561063001c61072dc1de10a2882d0b070dc18a86a3066cc1e3507294182d06c85695e3818624c1e73064f52a019ad0c1881831060ba50f282c1076e81e6e5ea068b01a66063f94b40241c350a2801c3f0b26a10728d68c19b1060ac18a6078cc1aff076fdc301860441e71064ed29819ab781eb30719c1921281c21754cc51260df881de5069bd4d41e2d53786ca32a054d41c74079b00074d41be9078a55d01db70799e1b728e81)) (cond (Nat.blt j 32) 0x419018c2920079bc1c6b0a70ec07a8d4072c4196b0a39828e81c292907ed41fa707e8c01d48581063a5de819f8061a4369d4601078cc6941874068064802d01e2107ae72d48424107ad019a207de98c09d0fbed76a528163c0fca86804d8419624b3001b65079dc1aed063a8c061a01ef3001e220a38d1801c6607ea1e073e14a019624c25ae0730769818e306d901fae012072a41963071dc1a790608428790788428e243f071941fa7741cb906bcc1dfd070cc1cf7061a1b079a418028670718c1fc28eb0e4079edcc80321cc41072f81efa2d499db2a52816360719d2bcd84600ed874041ef6722341e7006ac1fac186c063a01eb207ac1ac98ace90e9440a7ba8f93b05aac03b6a14167d7e37fd6a1062f41fa8001dfb0a2f10e41c3f07e841c3d07918cf553b23e4001dfa0a2ed0e01c3e07e801c3c078141cb233c581fe9073801df60bd079d01ca2064f01cf05200a2e4407ba82874b75d94b041ffa07bc5bf48079acb06ab41a250ba7e965b832a05fe41fa4062e40077dc28b8435070ec1f7d070e41d402194c41072b8ce01df2481cec44183d401e3e0b9079c01c7e064e13f2db721281101e671c1aa906885f94eb6db6a1281064e04b6d832a048003071e81934071a01a6a7f20a1a81df20a2cd0c01c3607de0e072a81ae4077b8c078e81ce84f806cc01b34061801f7e (cond (Nat.blt j 33) 0x41cb806da01fe6401aec0c2ec4b7aff2a281224263222070cc00729828ff6753828e006d981fe80a5b41dac0a4e8197407f901b62075c90e81c2e6631ec627075a9fb2197692c1065c589c1deb001d700a3f50e028f94a64b3070b01dea637065c01d667ea5277fd13e4eb078d8197a07ba9db6a52816240038c19b6065f81eec7e001fb01d370a3e8fdc9064ec1ce1065ec1d2f061f030a3b83904b44062d419a31ff3fb86a942a0404fe06a066cc197b07d9c1ef907ba5ed40181d340a3dcfd019380c28325fe06db0196c0f4072f81978061e41d2c0e112aca862190418b11fb003c81cbc065d81877074c828f53f2101936074a82f832a19601127062bc19a7065e47e46b81b69065a41c23862ca1b048d81d3407b800072e41973078c428f246f071cc1c750af07edc3d01eab07006b0a4a01e7714296207adc1eb107ad41b3506ce418ea062b41874065ec1aed4a522d0f20729c1ca5068841ebf0da72180418ea07b8819ac47e00da863048b87c55ec19750729c1b72a7d0ec1071909d80067079d41b01e2d0a3b91ac1c7107ecc1cb5065bc1cb70748c1a01a4c102f418a9061c01efd065dd8941872073cc18f4c94fc3b07253e8ec10bf079fc1e77079e41b6906e061e41ce1063d41eb907af419a74f2072065c45c89b40241ef2078a828eb468071b81fb0066074814c02d50ca01 0x41897a419ba001d790a4f10e41ac197d491541d715a100543220428200b6065842d418fe06385e941bb406ef01dea942c31b0650b286c1942c21b050e41de9063f41922076bc1d79076f419e5067841ead06cec1f2506fad8fdd6ae066d549909819e922d9770ac1141a28067c90c01f78436067981a6607dcadbaa1281ebfda7a043fad96010019bc075c02933430062065d01f3407c9002e9944106398193b063a01f6f736067f5d9c007598a062dc1d6e0a4c50b8180197207d80036dd9c165b842a0596ea12810639019e973207ca41eff762064ddd8c1f6beafdb7a04007f941f6306e9419f542d001d600a4ad5c040620a5062ac18afb5dc94a041f6107ce428bd0a1a028e300eb7550400a1b01f610759429284255c1969076ec1cef066a41e33181e29078b41e3106afc18a806abc1a41aed07f841fa707cfd96e10e81072b82867067d01a7807cd96a41a3406a82db5d0a81062a02d884201076d01db0063bc18b307c99bf819e007d994b0fdf2a3e52c106794007ca92075d8292343e075810801aee073a81b667f52828e406da81fec07fa01fa407e882971077e81a30076c01f7a0a4f82925065e01dee254b87068b87bd9e4207bc1694307bb16b989d5c58d089c1d6c63d070c82f44bc4001ce90668c1d750a4890f41e3b072d4a85dc1cfc1c31077bc58c19757ef002921677)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x1076d01d38067c818f30a4fc18b50a5b41d2606ca81de412a072e17c44a01b2836507ea8031d90c1074ac1eab070d41e7106ae41ae906b9fae3e52c1062d97cfaff21e81ebfd85a069ae10a8112907e9c3ad4ca017a2070b2ddb652c1b5dc63a053c41f7407ff03fc3f0192d63752b841a04186756b010915b41d2e067a018e9181cfc06bf84f01daa0760c1c2c079a01ab006b8018aeeafc87a044941fa30a6c1088196f4ee07ce45c9ce43cc3d00074b02dc19e842256b076882965462074066984076a019e60639c2933062a43f019e0073e81d7a063ad1c020f20f373807da01f38061980074943073e41afb074ec1da70731703284ec125baec87a0419b872107e90cb40075fc296243f0710668c1d775a76c1924203fc28270bd6040f90c19eb067b418fd36e170067c43aa196010020fc641d750a58169460a0942ed60659818e6069c41d7d43d06f0668418be461722064acba4192a06490196e0f506edc1f61063ac19fb26500293f0a4ed8075d169050a0902e95760075881ae4065941f6606e66210282a07fe81a6c07fa829720818bd7212e8065b41c767656a477f7ee22d07cc13a019fa00307fd41ffb075ec293e43b06d065fd44d7075cd68c40a08c2e5cfc1d61661065901fe70679da8c196c0668c1db506cfc196707cbc19f943a098a4b80197c16f6a6075fc1f2b001b22 (cond (Nat.blt j 36) 0x41a2407b802d01ee4522077e138029a10a6c828780a1a828245a3067c419f80054300041e7b7e7529067e418711345a70e5074ad8994a94916996bddc4007dd01f76075a81a24062074e029a30818647e0079c1fc41b3a4ba079b81a220b2077d92f81be606fa819ef067d82868067e01870072c89848f0a901d2a4b80029a20a5f81841d3706cec1dbf47f0b10678c1d690688c4ec19240d4d4187d1b80ca8638044c81d2a07dd01f724b6001d6706884192213c13e1377c1d3506cdc18bf067ec1de30af348981b355a60f243d0688c7078b4019484415271ab12c12d142e9d4a0100a752205dd8187e0dba528040681d300a4d84b10dc1f6e76e019074bc1d61067ec18fc1361c8801b2f2019350ec067f568028a8075fc1db70a5e91dc2a419bb076f42968062f81ded133073841b31062e4193e1eb0c18a8064ac18aa07df41f7b76777353907eec1937a76d94b0400a7064f17074b41d3f067e418fa134147f81b2d1819334350a5984bc1b2f062dc1dbb076b41db50a7a02990c6014c19283a31ffae10e410768449018b9ba6d84b041f76001d3b067d53074a41b2b062cc19f3076c429744710a3066d41da922e2ad06fac193f064e0012a4819ee074a01d3a076a03950c019f634dfc31210818f976607dd81f66061d0042f30df803fae9410ff40287f075d81dae0a5c51b828019b2 0x41b26001da3068f41ec1d7106dccec01ff507ff52b9a083f41ba10758c353e003a81da2068f01e81d700a6eda061f01829067a41a3a077c1a98bd0ee9df40598079075bc1ffb4ac076841a3b0a6e99061edfdc1ea7076c41dfd0e963c2c2068bd3b4a4b11c1c6700a5c1e01d6e07fe92ac1da0068e829b960187a0609c1db0077f01ef4416c8b0ba82080484afa84c90b04f1002108001ca84209043001c7907ad41afd0b1064a41a7507fac0072075a029b30a6bd4cd2ed2077d81eee077a03590ca014bd7fc5630a29cd4a14e1001c01df4077b829b14ae0e0067c81d78068c81de64bd47d0a4063d41ebc07f804ac3f00075dc1a3106f0759429b03c187107e85eac1ff1066a81fa37ed079f41da7077cc1eeb0bf0788d3ac1ded4ad077957d45e1df5db81a3347763a7f307f9c0075d81a3006e0759029af38187007e81ea81fa207fc1fb01e7c076981df207ba82f81e224ea077b12b01de45f41128dfc824ae47676d001b41d63075d41a2f0a6b8d061bdfac1e7b4a2b76c94b041fba0d7632804035d90c1077b9fe4021884c15a30a6994a81e29201f7d076841ee50b97774a14b25a6628431a04196d078e0287e101d4c42014b747775ba83a040063e418fa06bbc1af9060801821003075b01a26064074e829a510186607dd9e801f787e2079c81b3c4bc079c018e40a4f0de41fbe)) (cond (Nat.blt j 38) 0x41ee906cdc007ec028b8061d019e50143879c1a2a0a6b41b271b40a3e868c1b3707cb41e2b077a41a6d1fb1f1102a2107cfc1eff079d41e2546b064a01ebf4a6069cc18707f7062ec1e290689c187d0a3bc187e061c428b1061e4187f0629418a00678bf6d94e410a0e01c200a58c1a21062841a227a4067b81a2407ea01fa264b832a041be70112c29aa077987b81a2b078a07e29d6e4ac1a76b92b0428fb077c81a68078c01b221af0a3d4a00ba755045f41a642770a8f81ef707ec41eed069b41e7f0698419b0079ec3a994a01181828067941eb80da74280418b4062cc1a3d0628c1a2d06188287106cdc1b39b65d94b05fcbabf6da8100fcceac00a6841afb1a80a3b85ddfd15b818af17a0029a40c1afa00ba765046981fe70a3b019a106bcc1dbb075e41a3f063e89bc1a65066f9fc85ec18e50051e70a4b46ac196b0688c1df6330071981a66170063a45c43078981ab407f902067a41f7607a801a22069b85e8010196a077d41a630a0bc79819610628c1df9060bc00c1969077d01a620a76418041cf50a0b52f81c797ba065881fe1077dc182d0029bf0a6f41dfc077d01da6069803b81f81efa078881db6075d06d01b767818a07fc07ab04067a019f77b80a5f0287c0a1881ffe062e828e707f801e6e7ea06395fedfd43a990e010ea632805fe0192006fc01c6a072881ebe5b7 (cond (Nat.blt j 39) 0x47c42937101c70071b802550c0106a98ae41f3306abc2062b018f81e00639c1efb06a840060ec1a27001b900680a79c1b611ed06606906dcc1846f4a06a90adc2a7e07cdcdc41f2d07ccc1f3106ab41ebf5f707bb48a0186022400b953504eeb7f96b0428b10a3bc3add0a0107cf81ef807be81efe063932fe55281b7c954a043fa552010ea742804182eeafcb7a0400657c6d029be0601c506ce0794292b07a98222207b901dfa0729908c1b3266b0a3a018ec07a886dd2a01a3107e9800a8c41eef19e0a6f41b371e40a4a9f1b306d9c1a3b068fa992e4ec1101835069d12c028e6062f41ef807bc01ef6061fc18eb063a81a71a6dc95a04187f06cfc18a6001841fe4069dc1f6c071801fbc0a3901f68a65b93b0419fa07af407d91ae0c1f220688c1a7507da81c3e081fba07ec028e2067e41f6601e6029b706cc46f82924081db106cac18e51b007c841a74070f5ff41dff0688829661e60c6b41a2a1818211e0079dc1eb9062a005c29b606cc06f429230648429651e500a8656046ac1b3f1ef068c890a4c41ba106ca4197d00dc9440418770638c18e207b881a3c1ad07c90197f068c01f66070e81e301c37fe061e86f46fc28ec0789bf254c241061d01b3b0194c29b206cb06e428ff06c9818e01ab0689418e11a907b90187506b986e111a8ebfe98a041a250a85328043ae14e01 0x428ee0a98c1ebc0c1aba1419340dc9538047075e404c29c9b57d01abd201ae6241dfa06dc828bc0a99c1b200a2f81cac07cc81d76062897ecf909f8cc41df876e0803310a0c404429428ea07ae02a3f26b5f206aec606b907077e01b700a2e82a65072b028ee0a9d81afe0a3d02ab507be17e02a24072a8292806ae81ab8072988801ab6064c04075c87f49bc18b15ec06bb89f3aa195241c95fa4b05e98cacd840382889a17bc1ab80c1ae1101df506db428b70a9888c01ca70a4941f3706bed9ac196077a2a107aa41f7966a0a0b5da036a50e013a306af1bac006ef41e3107db428e5001fc192f26506ad42aaf07bc97c829fe07290292206ad01ab222d07cd040c28e4009543104800c07d28922b07288292007cc837214e0100c8651041dea23e624064ac1ab807dd09841ab10aaac1eee5ee0a7e81ab006ab81c7e0ba7538048a41c7b0a8d018f907ab7ea5952410a78078418a5061d018320a6e95b81d6607c918ac1f2206aa8029d8c010648c1fb72f46392ef37a337076f56d1ae01e7f5b65a7001dc3108f41aad0aa9c1eea67d07dc08e98818b41ab4077901c7807da81bf80628c1872060c01d3c07c895f81aa857f06aaccb97f432a54e0106fec1dbb6b65ba5fa5fd5607e10040a09000c28250020a1c80072088e019b806d947c828a10a0cc2938063b4007106b0a7a87801b64))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x106cbc1b7b17d5bd3790768c6885fc1eb54400b506127b06bac2ae507ca18a0506ba07622081af4067d4306cb81b7a06e805f16f028ea3780a9d41da21a117e07ad10002d01ee3071bc1db70a4d400b30620607c1e2607ad01fac27906ba42ae307c99898306b981b24078c0522a23f0a9ac9d98f019f35e0074a98a81db6076e19d029340a4c98adbc4b96a5fd0ec132c0a3b41a2e2e132d0a89c1a3433032e3296ec077dcccd7b97841eb9002c4327706b9c1df40a0b81ff0076d02932071b01af0067c4222c0a0a81df00a3a01dbe07ea800b0089d81ae60a0b41df307fbc1db30a4c41c6b06bbc19f00a0c4282f6213a90788c1e211770a0ec1b793ad36f6f906bcc1e251eb1a00778cfd400af6c9d41ae50aafc1f22622072c09c82a2e072d0293206b901ae2401aee441e2206ca19d0707e881f7e07df12101be82aa0dec9dd9a801d7407ce81eb406b819d41ae316547282c107e94283967e36e070d41ae963a0190ad27306b8c2abd07c818802a2c072c8293006b881ae0381aec3c1e20141fa000c9544041f7906f94a9c307df57e41b770a3842a6c06c941cad06bcc196a623075bff254424106afc1abc07cd818a65ff070a8cd41df6180582a97dc1b750a2fc2a6a0a3cc2a7b06c8c1ae02c1ae9075dc18b65f17ad06dccd8dbcc00a926f06afca06ba0b077f01cae0a4b01caa (cond (Nat.blt j 42) 0x12ac06bfc2af907cf18f1b2632601029b7069899c81a290a9e41e620c1fe207ba81e3c075818e59801dec077b81afc6aa0a5a98bcbecb84be1ab47e41a6b061d00372a1c11ea2fc001cc39d9081a6023e2ad06bf429360a3f828b806ed81b60070b81f7e068c01aed6ab073a81bb02f62e4069a428660a1902860071f898819ec07f881df87620679dd8c99400e607260ab01afc0abd81f39639581af92c1f2d081b3f06eacea57b400e50710725c1e625f723c281ef4077a99849c5c8c29fb2ab557848fc1e3862f201b3c0798060a4e01a670a8e89f96521905da432a59601ba9c94b041e276fc62b00a852204006f0e006c06d2a6416f01e330c1b37078ec1e37278141eef0778d8e17fc1af60abc01f3363306bcc1f276e607fb5223726c62d75b842a0428aa33f07890d817fccc800be409a88d4307bb41de36fc33807784293f065d8e2f0066ecce4bb42a33f985219041a3f002f0e2a262906bec19fc082a7c0a4f428f1076fc1ba7074cc1ebd001a82ec1a019c1e3806be97a0d067ec9f999072a106bc50fe60a810aba81f2d62d281aed06cac8c49982a7207d8d8c8507ecc1ebb078b41d312ec631076fc28f50a3cc1a362e967b6f80a8bc1a3c334335009852104cdfea54864133400a975504cb9bc41dfc3385f35e607af800b6062201af5067d89f01aec0ab981f29629181ae9 0x429a601a07fa41deb071f41901aa407dbc37194a0165ca94a04296507fcc1b3410edc05c1fe6077a01b3c07c801833862a91b042963061881ff106cc832a552013b4002a02a42a829ea07bf429e807bcc3248420107d80f39f881fa63418b46ad0a8f87ec28f0079b81a740ad2a9079a01eb007fd0a88a8418a6105061dc1866079887f57f01a76301b2e07d88a06cb03075e018f3066fdae9a8824a45670120fa0a70a62a8079b41ff306cc01fe307ee45062917e8297d5fe07ebc293f07f06cb9a8000a7443e42982941b2c079b02ac1a74064d41ef0ba8c92b057e41e650618c1ead061d01ff1ba8c90b0418a227e2a507be14f55dc1ae8069e41f6a07d91bf55f8306cb41fe007ed81d7a432a80b0418a006ff57d829796ae5fa07eadad4293b07b67d06ca99f000a227c078f01e62061801eaa061c41ef607fb9080183d539260060f8032a11c10eba42804186c003c82801fc1e650a4069b49e41e3907a9c186e061f428e707bcc1feb0aaf41aeb063c8183f3fd47b075bc186023d0a5bc3ae9520106184007e5e1478063c01d6d003bc1ee607bc01cfe63566206c8800ee073ec8d99858d01b21003b4507a079079801ea207bb81fe60a6ec2aed2b77f0063e54c81ce0075901b233362e566407eb01d706346ae06fd01878238062841dac0eba3280400cab4008ab800e90760752af)) (cond (Nat.blt j 44) 0x113506d201b6b0a2e1a881c200a5a82af507ef828fe07ff81ff8071e8967706adc1bae6fa6fc77e0ad941fa86a806da01ffc077f81b2e0a8a81fa2081ca8061a5806de0297a07ce028280d1b81b663e207f801cb2064c0006c1340e006fe56ec2a66501bad06da81ffd6f907fdc1ffb07fcc1b2d6a807efc1b65082979259dc196d06fa551ef079e5b84006b081dfc0a0981b676b80a900506de40101ba200307ab40082a20002e84b8198506ff41ba706cd01fb7101b2767b06d901bf907fdc28b1077dc1ff10a3ddbcc1c73071d5bd5d6e10e8106a99af9fd19bc1fb806abc1b3e07de8196665dc94a04297107ffc1b606b107f0a20a08c28b76fc072cd195ae01b67002dc2e4206fe81828069d01bf006e9028fc0a5e82af843643e2a02a506a91bbc1b74073b9d841d2407be81fa6438075a0aa50dc00620610600b60b70b80b912a0a7e01ebf1428ad0a28c28a106d801efb435063881cfd6bc4b506fecac018a627522a22c4b22760eba758043ae992010eba74805357072d002c8499e06d8c1e73079e41efd07c9c29f20a7d0c07dada641a7f06fa5addfb41fb16018bf2d2fc1aff67306cf17dc1b37064942b3607fbc1fe5076a4fb41b390a3bc3b610e016ea070b0283a13a842d91b0460a9b43079a5d91aa1aeea13246c107fd9af4296806a942abd07dc1984193c6ec064ec1e22 (cond (Nat.blt j 45) 0x5c61d54b0ad06aec1976064d0197a3290a098296406eb02f41f41e81afd07b801fe87286220dd808d9bfc286e0a7802b356be6b9070c1d9019b40a0c197610e810a7f40128201a5718539c58498495806c11949d79b127301ab9065e029620bb06bec1fe6065d0282406ea81e01ebe00ba7520419312fe0648c18f467e77b0065425041faa5fc0043c1ba90053290073d8069d801c5cdb9801c18d9fc0241901c7a008071dc01cca402036f700807f800201bab0083c1dee0070a20a0c401828428280050a00a3ac01028300030add80141f4eb80105901b7a0031636b000216206cec00ed103b820f00c3bc51871610acb81f3246c063e41a35074d01fec06e813b01aa1065b5bccba0b9c18ec062f418ac2ac2ef07aa01ba22ad65a6dea53a829360705ad07206dc8196306d5aa76700607ab40141eb200407bcc00c1f3e0020a0d400e70e934a384ec1cc2a300a4b01bb40708040aca91991b8690ad41a7b6ff074b81d260abb41d3407ca81f2807ed81eee06df9e901d7c0a39bf2990e4146a46b07bc55b41af547937a7f0078cc36a50a010a4881ed1ac1abb003904e01c01bfd06ec41b6e63f0a2ec308006f28fe99f8f8c00e2136241b81b6c0a2e42b6607ea5aa41b696a30708428ff07ffc1ff9071eca07ff41baf0a49c2a2b08ab41a766fa07fb41cb3072a597e206de4ff509400e1 0x10030955c1e0b07d16718706a07f3ef00307606fec00c1ec59819640057908c011d6fe00406f06ce0011707ae80101b1a196601d81e429c1b41ac1d0fcc010181f0f500532900432b0040a5e4014b3ed005070481a2d0057818edf710e81006068079a001c29ef007303adcca0100606c69da00181a818ea00507ba801418428770051a307a98010689be40158073f80101841d21003063077d800dc404cc00d2066a400953660049d941a1c184606b288513))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1128 : CC8.value h 1128 = h 4 6 8 := CC8.value_turn h 4 6 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692, v1128]
      cases h 6 9 12 <;> cases h 4 6 8 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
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
