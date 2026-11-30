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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,true)],[(1692,true)],[(1128,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100c97650405c2e802e5d94101500a97650400fa00d87650400f800d87610400f600c87650400f400c87610400f200b87610400f000a87650400ee00a87630400ec00a87610400ea07e00987650400e807c00987630400b900b87560400b700b87540400b500b875204007400987570400720098755040070009875304007300c965204007400b96520400ae00b76540400ac00b76520400aa00a76540400a800a76520400a6009765004007f00b874604007d00b874404007b00b8742040680261d1410028402e19101001fc02e19081001f402e19001001ec02a1900100700b764404014029d910100300a76400400730760087643040071008654504006f008654004006300b8732040000001f040261cd4100400c963404000000cf0403258c810000001bc100b9632040063008763704006100876350407c021d8cc101500765360404c01d94d0101100765320405002190d8101200864340404002190c8100400b8724040000009f0402e1c88100c0087627040000002f0401d94901004008642404000000df040219088100000003c1008761304070030c854101a00a321304060024c84c101600732130405001cc8441012006321304040018c844100e005321504030014c844100a004321504020010c84c100600432110401000c8414100000023c1003210304000000bf0400002bc1 (cond (Nat.blt j 2) 0x43b258a01007c837258a01009dc3b6d4a01002c0372d4a01008982e1d4a01007b42e594a010089c29d94a01009b43b6d0a01004b82e5d0a01007f02e1d0a010078c2e590a010088836190a010088032190a01007f82e190a01007f02a190a01006a029d90a01007cc1d950a01003f02e5cca01007a82e1cca01006c42e58ca01007ac1d94ca01005f01d90ca01007882e1d0601007941d9506010069c2e58c601007841d94c601005c81d90c601006e02e1c8601006ec1d948601005b01d908601007fc3b6d0201005e42e590201006e02e190201006b02e1cc201006bc1d94c201005801d90c201006982e1c8201004f01d908201006882e1c4201006941d9442010191ea00fedc50405c7a003fb70c10021001e65003b72d410079003b72c010078403fb69410078003b6e981006f803b6e901006ec03fb654100800edc970401803b7254100400edc93040000005f0403b72141001b803f26001001b003b26101001a803b26081001a003726101001980372608100400fa980040000003f04032a61010068803b6dd010018403b25c8101f00dc97404074032a5cc101d00ba97104012b00db87004012900cb87004012700ba87604012500ba8710400e400f98750400e200f98730400e500dc9640400e300ca9630400e400ba9630407403e6194101b0bd00c98650406c03e5d9410190b9 0x1f4321090403ae94321090403ac64321090403aa54321090402280eda9880402260fca9880402240eca9880402220dca9880403a30edba780401bc0dcba7804033237f0edb8780403301b80dcb8780402f737b0edb9680402f51b40dcb9680403770edba580401b00dcba580401f00ca98580401ee0ba985804036f0edb7580401a80dcb75804036b0edb6580401a40dcb6580402e00ec96580402be0dc96580403630edba4804017b0ecba4804017a0dcba480401ba0ba984804033b0edb7480401740dcb7480402ea0fb87480403350edb64804016e0dcb6480402aa0ec96480402a80dc96480402ea0ed86480402e80ec86480402e60dc86480402e40eb86480402e20ea86480402e00da86480402be0ca86480402bc0ba86480402680ed76480402660dc76480402640da76480402620ba76480402f50edb5480402a60b8754804026d0b965480402a70d765480402a50b765480402a30a765480402e90edba380401220dcba380402e50edb7380402e30edb6380400fc0dcb6380402380ec96380402360dc963804026e0b875380402350b9653804026f0d7653804026d0b7653804026b0a765380402640b8743804022b0b9643804026a0d864380402680c864380402660b864380402640a864380401f00a7643804023b07654380402a10edb7280400ba0dcb72804013e0dc97280401f4)) (cond (Nat.blt j 4) 0x1f9872190403bcf9862190404a34379876219040435987521904043398742190404bafc932190404b8ec932190404b6fa932190404b4ca932190404b2fa832190404b0f9832190404aefa732190404acf9732190404aa42198732190404a8fe632190404a6fc632190404a4fa632190404a2f9632190404a0a96321904047e378986321904047c43f876321904047afc53219040478fa53219040476ca53219040474f953219040472c953219040470985321904046ef65321904046c965321904046af94321904046898432190404669743219040464f6432190404629643219040460f54321904043e954321904043c65432190402ab43cfedca090402a943afedc9090403f93adf9876090402a5436fedc50904032cf9865090403a7987540904027f430fedc309040265fec93090403a1f987309040322f9863090403e937d987630904037b98753090403799874309040377f9872090402f8f986209040373987420904026b3fcfedc1090403fafed910904022ffec91090402eef9861090403b5369987610904036798731090402e8986310904036398721090403eafa321090403e8f9321090403e6c9321090403e4a9321090403e298321090403e097321090403bef6321090403bc96321090403baf5321090403b8c5321090403b6a5321090403b495321090403b265321090403b0 (cond (Nat.blt j 5) 0x405f0532631b0405ee325421a0405af876c90b0405ea321c90b0405e8321c50b0405a9876a90b0405e4321a60b0405e2321950b0405e0321760b040579217650a0405bc321650b0405ba321640b0405b8321540b0404275b8fedca990404255b6fedca890404235b4fedc8690405b2feda8690403ff5b0fedc7690404a8fea976904056d521fe987690403f95aafedca590403f75a8fedc9590403f55a6fedc8590403f35a4fedc6590405a2fed96590403ef5a0fedc9490403ed57efedc8490403eb57cfedc54904057afed95490404edf9875490403e5576fedca390403e3574fedc9390403e1572fedc8390403bf570fedc63904056efed963904056cfed863904052b4bff9876390403b7568fedc5390404bbf98753904037bfec653904043af9865390403af560fedc43904053efed9439040373fec94390404aff9874390404ad98754390403a5536fedc9290404f54a9f9876290404a7f9874290404a5987542904037d52efedca1904037b52cfedc9190404eb47ff987619040377528fedc519040526feda51904033bfec9519040339fec65190403f8f98651904036d4fefedc419040471f98741904046f98754190403674f8fedc3190404f6fed931904032bfec9319040467f9873190403e8f9863190404af4639876319040461987531904043f98743190402fffec921904043b 0x6e3714e8100eaee3710e8101b9e1db28ec100ea6e1b24ec101b8e1db24ec100e96e1724ec100e8ee1324ec100e86e1b14ec1019d0dfee3258e81019caa3258e81019c2df258e81019ba9f258e81019b21f258e81019aa97258e81019a217258e810199a93258e810199213258e810198953258e8100daee3250e81019e296e1ce81019da92e1ce81019d152e1ce81018ee9ee58e81018e692e58e81018ddd2e58e81019e61daa4ec1018ae1d658ec1018a61d258ec10189e1d254ec1019b9d6190e8100cc6e370ca81019b61db24ac100cbee318ca81018f292e1ca81017ee1d254ac1019957e61da4cac1017de1d64cac1015e21964cac1017ce1d24cac1018e9d6190a81019e24cb706c1019da4cb286c1019d14cb286c1018d61db246c1019c28cb246c1019ba4cb246c1019b20cb246c1019a9ccb246c1019a18cb246c1019994cb246c1019910cb246c10198a8cae46c101981ccae46c1018f98cae46c1017fe1daa46c1018ea0caa46c1018e1ccaa46c1018d98caa46c1018d14caa46c1018c98ca546c1018c18ca4c6c1018b9cca486c1018b10ca146c1018a8ca194681017a1ca190681017994a19068101791890ca19068101888ca150681018814c9d86c1017f90c9d86c1016dd09d94681016d57e8c9d94681015997e0c9d90681017d8c9d50681017d10c9946c1017c94c9906c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101386e3729a8101ff61f729a8101ed2eb725a8101ec92eee3725a8101ec2a3725a8101ebadf725a8101eb29f725a8101ea9fc61f725a8101ea2ea325ac101e9ae9f25ac101e91faea1f25ac1012b6e32a5a8101f9e1f2a5a81019cc1824edcf95b040777987f95b040775987f65b0407feedfca5a0407fcedfc95a0407faedfc85a0407f8edfc65a0407f6edf965a040663dce985a040475b8dc95a040473b8dc65a040471b8da65a040471b86c95b040764bac965a04076246db8c965a040760a8c965a04073eb7c965a04073ca7c965a04073a87c965a04073ba8b965a040739a7b965a0406297baedcf94b04072d987f64b040439b8dc64a040437b8da64a040770bad864a04076eb7d864a04076ca7d864a04042fb8dc54a04042fb85c94b040722bac964a04072042bb8c964a0406fea8c964a0406fcb7c964a0406faa7c964a0406f887c964a0406f6a5c964a0406f485c964a0406f265c964a040734bac864a040732b7c864a040730a7c864a04072eb5c864a040722a5b874a0406e9a7b964a0406e7a5b964a040726a7b864a040724a5b864a04072275b864a0406aea5b764a0406fe75a864a0406b3875974b0406b1875964b0405a973aedcf93b04056fec6f93b0406ab987f63b0405a3734edcf53b0406a7987f53b040628986f53b0403b1b85dc3b0403afb8dc63a0403ad (cond (Nat.blt j 8) 0x100ed986058857ac3fc3dd88c03b61d010ed875805a9479c7953a4e3cfd438c3b5d5201060ed9e99890452f924d4965421905475dc93a055896546210a04290842015692e18a8152b862dc1b04073b00fec9505da5e95de17d16f82f02e02d803fa5d0100fe984043fa1d60167b1bb1b94bd0a54328043fa9d2013e70b50fe754804182d66c6340a754080429d50a014ae654932b05952442c1654930b0429d4ca0175ec93a05d7b64e8100c9305049ec032440414f801d8418f2edcfeab04073f063c3b73fa6c10018eeedafc9b04073b063b3b73ea6c101ce418eaedcfa8b040737063a3b73e62c10018e6edaf98b04006393b7f2a28101bef73f2a28101df818e0edfc98a04077ceafc98a04073a062f3b7ea628101de1ca773b2628101cd9c9f73aa628101dd2eb72628101c8c18b4edcf97b040062cbb6be5ec10018b0edfca7a040770062bbb7f25e810018acedfa97a040062abb7f21e8101daaeb725e810018677fb987fe6b04006195fe661fe9ac101bc418a2edcf96b04006283b6be5ac100187eed8f96b0406b3ec8f96b040061ebb5fe5ac1001839c87f96b040060dea1fe5ac101fb81874edfc96a040061cbb7ea5a8101aaea3b2da8101fa2e3b25a8101f9aa3b25a8101f929fb25a8101f88182987ec96a0400609ea1f65ac101a82a372da81019fadf72da81019f29f72da81 0x112f75dc32a042b400af0b0862c91b042c005f736b0ae75dc63a042802a6df718e81060c8063a71172e6e8755b9c80b06394900543240429fe5d50a414a00b6754b93b041860065d598439d39c190c8cab4029d890106e5f00a721080429a92dd8a81324178872c91b051fc05018f17266e05559829d0ca016f700965350418f5009865004187c062e1676b06c142a1e611bfe6150e4106d642910b0448c2f56b5a12d2a31ab06506b33b54dc63a04062b00cb933049808f08d2952e4ec100db761045a09f12d95982a18c6010a8632804150c4201f963109058c7242c15bd0f912174dc63a04150842010ed7428052e806ad009654505ce95a12f108990a4c2c107b13d308bc00703e80650608df9803b724416f96b566362d1271250b96691637356ed22d22b52f0740751290629018a26e16a900a86560549018bf965431907e5950e4107900b865405700b8750042a1d52010dc8758041817f83d02b04e084b00096321041c4b0a54208042950860147b642931b05098c4281fc9310904054dc93a0498a92dd8e810a763180429d8ca010a43108040290c9010063103056815a97542761b042a150a010ed54280615324ec116000021d4d414204ac71d7ce794f873e1d724ec131ed82b6df724e81a4b732a04e56b577c86f93b042e18ca01011d95a81c8a2d89a18b646c12c0779777)) (cond (Nat.blt j 10) 0x41e1ca18c6810a80a91a10dc63280403b766357d0a917f1a75630a80aa001967064c4192f063d5df02bdf064a5af1ad93d12b0c1250e514407e08b893a16e04840084ddaed2ad3cc73ff1200b42fd0bf3b557b17d22907c0e50018b94b457a0be001d445b95b727f2652e10b21350002590d412b12bf103f16d433fb0a87438049f09882bc4c804ef3a51310ae00cc215258ec10dc54280488806b14a14bf4e95bb063f9ab484e51830aa2f34273690b5068098dc3b81a4db41ac0067a8ce0c882d9ef83b50c8043f12b00cb861056e92f92a029d882010b15f10eb0ea42f6317bb2bb0001d508c10b35314e537b4c49c06aa47a4e25b4226724063f419350a22018f122e5b00661fd95086419854219055098c6c11eb4fd1230ab3c372152013a033652c566168c8f965a041c04fc1c806fe063dc29d50e015a9063a83ac18bc064b829d086010c2f82fd4902a0cf9932432aa4b853a0595395734ff0ee0fd6bd3cb841a1585116301cc9dd818b9063cd8c0fe03b4cb91f98983f029019daf085bc366521630b057e4b0b02a9139302e00064a402a1d1816f772f73d773063c1a06c57357d0ea0a84328041a8b8819216ac3c1d01d50ca010e30e40a84790a90700e69654209042d03914c83d83721d20113b5e50a7420805ad08748632a04adc28d68455f1965210904fb829ca8029d48601 (cond (Nat.blt j 11) 0x40060b548d2b44b6d93246c1641c90b045a83721ce01a7b643a056e508d89c29cc8201325410a046e8027827c36c7620019fa00765400401950dc1064f021260b22ef17201cd1cc8032e44c1a76b91b0419391b8063a402590c4156b56d00db943069d6e52c10dca758043b69d60100ca763049c89900369d8c14f366956d52fb64c93b069db24ac1a76c93b041a401d50cc10a300a754604cd8cc8cb29d324ac1a54b91b04de13a0188907507707600a75240438c01508401101e03ba590842410764490dc6428047d807421f50767c3f4e0fb0050fb07431080406891292003e58d41f96431907e590c2412830f94be590864140049a95487c932a0400a8752804af87a87b81ad416000c64310590f246c1643c90b054a549d0c6811d90b242c1642c91b059324ca810074202043b19e8187247832a87dc32a0400618a96d90a810a5210805087242c1217430a061f710a810a872180403f15b700c6435046e29f719281010e29d324ec13877ef2e90ee13815d0b242c13ec5b275dc74a046cc6ec2c803b5d5010fa0037eb2e50eb243a801d8c8017fc1031c2dc04f7105a4398053e105a03940063a86b459ce0e4874c93b061cf246c17e52bf0e40e5427310a0509d8c6810b1013c8021d51414b1875c94b044a58914f85803721ca012e10ab3231c1b5d618ca8100a7424041b48550c281 0x13720e5f965309043d885d4c28100029d510114dc88d0053b7777710065435061f194e813f9a7b654a04988516e47800036e9c4106c801922066dc6f12f8914412e46c1353bc00a43260429d0c6011ff47256476a16a063c0fd08f8006beda85d9ca8c7f85cc79c7c518d9e4000653220403194d4122b366a7dc65a045e89fd9f4046a1e967c67427e16c0019357a7066b87c048003fb2941778066d48b0193d06f6e45f25e85aa57e00cb903041cc032e48c117b669dae42c10720750760773e9dae4ec10772ba06c547632a055a6952e4ac1754c92b05d52e4ac15e61270dca54804371d4e017a64f2080091ac7b1ccdcd54c448018bd1a83bd22b019c81abe1469d4f88a848697218e8162d6ef62ba7b862a05200732030458c18b972f3b9012903ec5919a9cc01ab626c1e713c1ba01dd41a382819c197c2418e7062f418670618c2a590e010f306b909f14e0700f9645041f19fe96e50e81a7b943a04217e5838d7bd0e5263d4bf1f26036400e120f2418b24e64ee2be590424128076e068c4183c532062d928018e006af819750076432043b0183900cb94305e2622660dc6438041f88342f43b61ca010bb874c91b042a1d4e014be1018aa3fc4e60a5320804b327410a040105671323001832528062b01aa60a873180441701af87c943a061f710e8166d2ff01a990a10f0785e4fe12c)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4ce86ec00618c1d81bb30a3066a4700c86330430074326042d0b0760608c1d4006bc5d2194e8174b863a04fa80060e4183d56d07000cb8670403258c0156910185ff43b69ce01a7b953a04006ba41d0842013c7d47e92cdd2e18a810019e8060d41ba3068f09840372dc810a500db76304036dd94136837600cba7104032dd8c176e672634620a76c90b0449c4a17dc188371d520100cb757041f45d02a58ca01065b8371cca0100cb737041a58c9027b07621080498c1b292e54e81b63c91b041d8c4201141976531c90b07e54c4241b6dc53a04ddc0006532304b7692d94a81061c078c9c91d05cc1d484201a4b752a0594b246c1b7dc65a040069a988c02618dc106da9a6c1a212265a645ea048003e60d414394372f72a9266061a46e803b2194129ee8193eb65c93b0619724ec10c6a451b223827706e5112f07c3b61d20113212b01f06306c654c92b040748652a046be18f242c14641a6546c007ef00cb9530402550d41169ee552810ec874805e4b10019620fe12a17d4e40deb1e9a1f254e8142f1a527900192e10690e803cc8a8998494371952014194f242c100192b27500dc867057e97da9f619681264001b320754318041d5086010679c7b0032d8c41136a4b632a056c8ad08bc032d94410e306cc5dac6e890648c71700d2dc5e56849b45917cd7be9ee1968123d021d718ec1 (cond (Nat.blt j 14) 0x17792b53772a3064dcbd1e856addd4298a908f4b90b8dc9c4401d4c4201363a75b63b0407700753654a000e23a2af100070a83881cc2a594e01001a2610e13833d36126e76c2be240062fdde49f1eada8dabc3c9addb8dff41ae62eb3b53bd2e00652313c01d50c815a42bd24aa83068902304d8ceccfc9b1da8af07003dc4017b1ef9d3714e8142f0018ba067e0ac439419c2a195201425310a06a1ae4ec12b522d001878067f03067d03c10854c2c10f00195324ec16542109044a8cbc0007543604a80029d0d01176109ec1877061ec19a5261127654c90b0597250e8166b067cc0062996f81ab32b806c9c036ea04121efc0190c8c162c1b80ff7b00dc85380529dca1506812c38aa37196816543209042a150e01017c8197613aa86b95b046d859dca194681075410804400c6544043e0bf4019508c101953246c12c1973432510b04067367f13a4751e626b5ad0618debc4dc99c196726937513200a982a1d0601066a48d57cc01d508814302ba1e40b0b65c91b04b9509d4c681007431104636b0af653c91b05947242c1a4b653a04014c40c12aa0003e59541f96531905dc019b400197d2291bb4f326a001b6e6f40084323046e48ec2a1d0a016a800ea4ebd1e4300186457638d0eda748047e81b4894ae1f4bb22a2b9001bb6066e029c2c51ca9d2e4ac10b44211e33fe5950a417fe 0x4150c820106d327610a057a818e006e42a861a0405fe067881aa042e060a81a2a2ba7aa067e01c2a069f81a7c062a2a5f98ec1141b6a6fb87a963a05d6a58e8122c5bd53f0ba730804ad018dac0006d80193d0ca974806617d92c1f974219041866069902dd0ca0127b001ba1069d8f883070f01a2c58a323253982dd4ca010d7cc19b70018706e6063a01a7257200efc1b383ef32f2f80dbbced432a5d6016f801bc40372a10148032a18c101de1a801832067a1288006adc1c330688dbb54b41c790b7431804ed8ee01b3300fa87704f9c1a6b067b419e70c8653804186a77e6e06a23775f6065811c82e9cca015a900fca720403fb29c1fea96590432a58e0174a963a05b803729d2010018fa06db41c2b009863304a6bf0698cbb8426f6e13ad00ca86104183c09ac818b4068f94f80070a0becdb045eb17f064d468d2a430018f606980bac76bc6a427f5a0064d01a3c4a84646b00ba532804be568552a18a8117c01ea4b94e9cacc0063c8cc81afd00ba87404032ea0416b637c6e0760271063e13911802e90ca0142a761a055f837290a01001a3606bdc1afd6f43e6007421104aec1dc8dd6cc18631f5061f579423702af06184991b72f36c001afb6e63e44aaa75c94b044d5064bd81a2b001a7f063b01af96bc0ff06bac02ea5d0100ba953042a54ca0100dcb6405bc0032d8cc13bd)) (cond (Nat.blt j 16) 0x5b0dc6538051f800669c184be58b41ae97250698dfcdaaddfc8f10cc1bba06ec018714c1bfc06995bf4c141a6f007432204025d0c01060855955fc18b7fa96419048d81a760a4288fdd90b23e4f22337019a84ee01d3c1bf8068fdfbcbd5a9c1a616f9218b4cc818e172d62906b95ce50bc1af1073a599dbec1c320b84328058c037210a01141bb2fa962190419bc066a215258ac1f98421904df80071808c4bec1a397e95cbbda85bd58ec906fc81a3b6f30b8532805898cad8881abe06db81ba7076061919068881ae0470061b81b22424768062e81f216a58e8173b0dca8580437298e0126c4e7a72c90b05007b3b40a32f90cba7280402e9d181613802919622063e0299a00f2e75fb06adc1b7e060fc1b3d06d9c1ba8067941a317e16f1865c91b059e1081d917c81bf1774fc87519054ac025d4dc16f2363fa9651907e5944241f965419042a194e0106e327510a041a6372d0b8320804680183087c954a04372a0e01068c92e1b882ea1ca010a43208052c97f819a0001c7106985cacfdc1a3556b58362908ce0189efdba5b855069dd8ac0068993e9d58006584fccfd41b707decc1b6e73715095ca41a23067ace84628182d060bc029d4d4100975350427233e959cb40064f819fe3ea72e73400cb85304fc5ebcdf42e150a012e1724068b9eb152334ae59598af4af019646b8562 (cond (Nat.blt j 17) 0x10b72108040101aa1060c419233b3872c90b059a81d240073206041b63001a7e46e060b8192006cc01d2807c33476c6e666806c91cf9de176a673a071c41859c0188406fcc1c818c19fe067a95c95e81aa073806766c3713640640a43e20a5842961b07ea584241001ca251a8c1c6e069ec182b0793316e3737789cccf59941b21068bd19deac18fd06c8c2fca0e01ddfc806752d0770c28862c2069f41a6531cd4d0e26693fb36e33c0ea0678ce5290ed0a366b0ef01ce95d9206f072001a79060a41dccbdb852735068b598c1aff73906a63b07f0720766756e767306986d7720e81067d82d4c820152573106e069e4eb15cc0071f52c0f0bb502e9de99f81c69069d8182607432c6be7326612a58e810dca8480549836a1ca0146917106f00a963205e26a33463c06be1b881a2606feddf90f9e8818f406be81e6187242c1201a73068ec02a1d50172a0a85328042d98f4fbcd88cc02f819b7068d402e9d1014fcda7f96b042fc1d43f690a01a4dc73a04063406bc1ca81a6a7fa063b159a1d7246c137e061184ec00662fe63206bb9ca81a684387f8063a98a81a742645a632a242b1db0032a44c1093e4189b9c1809989bc8f498528400642fc069c9690ca01a7c63006bb0506999de818018e206a810d9ca077f66ae7a2063a01883aa1ca014f3066b419a12353b572956112d37a 0x41b2f0eb1bd52f0b201ae1be81cb306bd018a4065d97a863b6074f81b2a5a20ba8328042ea14e0121ea0193ca84c91b04e328410a04be0b98ba94a805e55e106aec81337f306f3ef6f7073981aa36f5072b81aef065c4b819bd88d89c3065b4ed531613e20ba854805af9af15f058960f607e001aa13eb1ad0ba543804193e62e62c0ba84380469c37294a01578064d14aa18681181e4701bb81ca706ba12e0a201aec06ad16f019660b854380461a30dc852804193077a852961b041d4c82010a506906bc90c9842c1001ae24b26b00ab7aa6240a300d0b506bede9c193b06bbea5bd52c101f3bf6e7072d81c7e06afd2bc1b670064322041d0c820137f5f363d0a03bb6af3a30a13b0842951b04181aa818440b000a9655041babfa9510904006af56b54c9842c10a100192df543209041ae406bc3ea595241fa96409041ab85a8532640b041f000f60bd7b60dca87804053eba8c94b041ae53ac064940067b81ba0071b41b60074e01ce506aa99c01b367f87ec7e47b64b24a24a000cb843042c4de01abf06ff018a50e2062dd5a43acef4c1f3a7b832a069f218a81b7c832a07e6148641067943a81a2d00b8522057b83a81c7d1b706bc01c7f5ac1b65f4063f81bc2d50ca0106a0f93be6770c8542804dd81a720e90ea49ea802a108810f900406cb01c3f3f5067d11e19a82e402dcc901))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1069e1cea9cae46c16ab50d987848904c00069f81be00ba0bd24193052e4ab06ce818ea1a876223e007421205cfd70075212041c429c58c1cf7524061a0da81874066e81c3d06cd81b2462e06506ad81aa0069d0fd5cd98e0dac3a9cca0136200ea8740441f50043203047d50ae615082413243f5001bbb0764673f56a3001bb8075841b3252206ee82bc1cf173840294f060c018320fea59424107e06cd58941b3f6b1068e41a3f0fa42f6ff3f7424001bb6074fcd068a02b5cd8e0a3073bc1fdbd1e086d18901a380f94f56fe630423069b0fd96f81b666ac068f90b8006ed41d3e301a2707e6f30da832805c0ab734302843720ca0106b841b2d066bc1bb5060ae197242c10ac42c734070c41d60061991841bb600c653004488182d00c8536056e2153242c106995c9c369cca010cfa81bb4068e01b621e8f965409046f879558402f7a7d964a041a33439001cb70a406ea81d330a172a0075326041d908dcac89c1ab706c8c1837062cc19a516b43326923100a732405c801a3e6c5981c418266e63d0dc02194c011bd852c91b0493e2634638156baea3256c10f60f006fbdf96147242c117042a851a05bb45c40060c018ac065f81aba2864aa1b256c17aba85c91b05ea1e328510a047ac3b82d94cc0060b01834062a01d6206e901b2e5a6182ea14a0136a17252c1a8c954a05eb41971 (cond (Nat.blt j 20) 0x11c193162d6290ed8738041d6706dc15e14c8b0b754280483b6754a93b0418201a4fca910905cca442c101458187f128066ac1db72019b3066a568dfac4d61371ce817fc842a91b043729ce010ed84280729fe5ac156e00e4019a5076c401d8c881066b16b81da113300b743504588794021d0d41066801cbf56647206c981dfa57a076b01a6c060c81aac06ce01bfe0ba87380436a1d20100a8732057f55d55949e819f1063fc48defdf851d8581edc494fc85987ec49003195141066f2eb7196811b9a5dc73a043b6952011b854a863a052b85c05c85c43e80101cfc2b4003073f4025d8dc1003a43982077a81976064f0dbd4e80073e03943a01b65061e418f50679c1bed1ad06fad4064ec6cd4e5db41af94b626976b3418ce07e1a90b4061a5ca4c47a065221066102a11e534276a106a859f41a97cc19c4f04d81c350dca72805caa14681066001aa6073d41aa24438839419385364b37680602c1b62063c86a894770621fe06306fa06c1da8998a07b0b172616d7f400872150418752b8061f419e3141b7706dbc1a819ea1b246c106aa0032ea101069ec888021d844173c5c836924cb87dd5e0cd04cc88889c4d01b78001aa1073c0c0bd0e0064cd4c52b9d8db181b3d063b46944472747e5e06d8c1be31ab765261141d82b1c841af136f3ff00654300418226bc67412d0611335ea 0x41b7b6a74305ad3a886dc93a04186e00c93170578c1e7f761970cac186dc95a0619770ec1072e0032545c106aa40314854100c9303061b714a81621930b042e188601002c81af587a632a041b2a075a41a78065f0193e00ca9030418e5a94c92b04032a4cc136276086a42c187a932a041ae377346b7ff5a10fb8218061ea59681875a94b053b018c19a1770ca811699724ec15c2e994a0127d4ee6b70b852180400fca65806e3f29a81654a93b042e195201001db733424a3a83612a4ca81527a63c90b041ab4062c885d8c281763071e50ec0060d01ae6068980294c8412ed677874a52b061f714e8132d001ba6076bc1c6a32c0b842180401d5048187dc65a061298ca812a0ba6c93b042e99520100b8c210842012fab74c92b0612994a812fa06cd0bec006c06abc182300a632104afa1f718e81874a62b04bf8006606806dcc19bd061b419bb060e4d06a9c5b01de9076e81cfa6dc696841d7e0679419e74ad1705e7663062c419b3658fc4e85e0c4f14b9854a93b046064f1ff85981830060b85e15a65c91b05684a653a0568819f83650ed8548059d617718e811710018ab076d01b7f63362b62f201d7006ebd5fc02e19581067d11fca9219045b8ef1d52a4ac10087537041b6d01d6c025cc8c1066c45810066bc1cee5754a1076f4e066ed8dc19a7062941dae3c1d72164066e41b79)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x100a8633041c23073c52e4b07798c072a41aed5a106fb41b41979fca9539061ea54a81141b6906d96196a4ec1ca6f93b042b4372996010ab001fd8c7f2a4c2410d86548054864c2c1062a01d2601bf41efd06dfd98c1bfb24e6f73bb18de419c1e6c4783f0080125081b6801bb41be1072b54917cc03194c41067066f01b3c62a0a4062901ac1d2206bd01b94870c2c106f06e0700001d0c9010628e1d2a4ec1069a80074dc3f9bd4c6819af67d00dca640403298cc1069e41b02a81873073e402e108010a612800b7423041e30001b72066981b01862067b87e018bc6f063806fc8eb419e400ca923041abf146635076a01b7907bbc35a136b569854a92b04c0b406f88eb01d01c41e418ae0b53f77280a4225070f818f6001d2f0f606dbc19a3069060fc1abd067064bc19770c942180419ea6ec63406fb83f2a16010fca848043f2a0a0162f381da206dcc1ee9064c41b35061072f41cef4320c19336b7074a65c90b040074a43c01be506da47bc1da8301cf107b9c91ca201ced181eb5061fc02a485c186dca3a065bf28e81874a92b059accfdb06cbdad56ec0074903ac1b641ea874a91b0401d08401073981cea076861ea592810096423040259094106eec03f728c10096531041ebb0dca328041a61d28cac187a532a04cd02dd0860100ca531041b220789419783c03298c41065bcd 0x1067bdb8c1bf5071ec825ad7f2a54641005d9cfc1d3707ad01ded071bc1c6906ee53fd99448505c1d6f075941ce50738c1f6906ef41be106eec1bbf7657632e1b294e81077d41c3cc9521090419eb00eda70041ead063b81bf00ea742804182b06fc5af41c75a86c53b061aa54e81262101c656adfca9509072a7d4ec1066ac3c4016d1ce074f01bb2060e81bb80dc9538041bb373506ebd8ec1cf586dc53a041b3600c95030419a1621950b061b70ca810b60059c1f6473006ea98d81b78070e81d284f0073801deb071b81cf0076f8195086014305ff4bb4b8060941eac401bf10a76b1071a450638c18e90b76218042ea1d2015a90b1a96210905e062b1cf9b001b7d06deddb2a4e81062a83066a87d8016072906e8d8bc1c33074853a41f3b06ff41af3076dc1c39077d9c070d5a95a84b066a481f515cb52c81de00709d8d81e7a0c6a86c93b04fcd8dc1c626696aa42d06ef8072706fec18e166557a5dfdf2a194e4106ef01c606a8004f01f3972506dfd8ac1b6d07cdc1db3070d41bf9071c46663fc93209041b7276dc93a041839628070fdac4013972206df18a01def541c2e67e101f3606da81c2c073e93881cbe50907bb01d36072e9c864c2c1725402dd8c60106280006fcfea594e41076b01c2e6fe0dca968061b2a4e81066f81a7c865ca3b058e42cc01316fa06dd18801e23) (cond (Nat.blt j 24) 0x5a8c1f6706bd5aad9e018e106c9dba59ad9e99f19f59f805dea81de8072d1c989cdc881b01d6a0768802590841078dc1cb9079902b42b9eec1ab306ca58959da18f286c1065a83724ca01064f41961076b4371d4a014300a8fa94219059d9d72a5281677259d807a3101caf6fb06cec1941cad074cc1b77071dc1a230d98d0b4226f0ba07bd01ca17a7073bce6e10648c1b2501ec01ec1d81afe064f007a100ba863041cac6f806ce01d30075e01caa67119bd1ebb2a18c6410782210ba8758040190c4c167013566f6395eb069f41d508201001ca577b075cd5919b019fb00ba86105f803725520106507295bc41d2906db41e27072a41c6dca8f96b07f2a4c6412be263063dd10b7632805de93fc1d2e5f007d8059c488bdc1cda93e55086410a513c4602c1d7b349305d406f007ca81b2006cb01e2207290fcd677407bac1c78074901d6c0a907cc81db6075e81cfa073e00194c9814ff0b8653804c7787761e7071c0bb6dc95a05da7b653a05d2d94a81fa95309054ca442c106cbc1c233f786ca95a05da9bb819ec133072987b9b805b329be56c1642a91b0437299201001df6071e0f9c1f41cec76c071981eb906c801f260763208041da90053201041d6c6be6e2201c70766073d81b3a074f803254cc1fc952090403f254c1063a418f500fa957057c8fb01b20060c990a546c1101bf7 0x106c9e1b694e8114321c886b05cc1dfa066d81bb406bfa1b72968101e16d073f1fc81dea0b46d1f1b8ce6a66e42618f706c1070b40ca93109064c7282c10f206fa800720b74208055d41f6900889fb57166073d5fac1de30ad511d5af0406cac77f306addbdc1d7b57b06efc1cbf071e5618517a6650c5a418311a36f936c0701bc67f38032440c1070980220073cdfa41d7906ef55e55164077842ad24736ba00c9313041b28071daa5370ec17ef06acdbcdfa521766610eda858042980324c54100c9511041af40b14b007691c072e08077a99254ca81008653104586a5770ec1063ac5e61ea552816ee48d8419650b042c11b006feea4f706c1001b7547d06e841f7b0a5077a95dc1b054cb042c106fdc07ba073b1cf003aea041072bc1c7b071bdccd9f807e0101aa44a413307389ee01d6806eb01cea065c81b3406cd8197806b881c6c0ef06cea1b6a4e817210eda87805ee01cf0073a9ce1cc01cac071e01c6c67b001b6d077072a41ce172d06230a737073bd300c95370403f2554106cbc1b6f076e4267343d6f1065b41cff07c91edc1cb1001cbe72a075c9ec81daa281cbc6a3072fc9421907f254424100c9545041dfb0096541042fb2a1946410b87215c01e3724078f003b6610106d072d5eac1d3b06dfc1da3078e41cbb071fc1e26072841c6d07184187d4236e407bc81cf9))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x4c34e212e0be13881b0f41d981bc7c01c741b62456c1cec07a90b721ea54e81082a0007a9003fb24c107c075bc183777f0a0009ac183471ce81a3807b881d64070c01b3e865ca1b06547282c1079f802682c1839060c5973706f95fadcf53f41f327ef0f30749419b74b400c9535041d2e0651aeb7dc95a041ba90be6ef06fe41b373bf73c73e00994182e59cd01be27e807e8c1d38076f81c2236d2213724e8100ed844043b508201060cc8a01bb7068bc3b41cff4ab2eb4b57d8ca442c142dc91a05cdc1807841c6586da95a04b301e74008f8182f0609cf72d06eedf85ccd3cc1f287e51c3a41d31076dc1bfb06e8c1ba50679c1b81b31075841cbb060a41ba919b9d2c41b2f13e73407277175da93a04213e00d060941cf9066ad2a002a54d41074881828b7da95a041da73b306fb4023906088a7280096323041b7f06df41a01d3b0608c19e106cac1cb5060a41bb57bb4ed068941f76074ac1db106fd4d801cf506ded655291cbcb846e64cb042c10086535045f41c3b07896197706c106f881e6aca951090612a54e810da9538043b6a1201764002edfe41df1073b41d230651740624a36ea0b9552581b3906ca439826ec20d7271b1177178067077fc1bb5001901d227f8077c02e81852882e05cdba54541b280e5441b3806cf2a5908641073ade074c4d76106100a93150402a54441 (cond (Nat.blt j 27) 0x113012f00ab8187707f77d070b41f250769c5ec4b01901d058c02ad061d81f9df01c2c069e81d8287a138076801e26071a81f24076981d6a07cc5f6dfc81bf61c5e818a800dca90041b7f6f1762862ca1b044754862b05499d72a4e8106e1aa4fc7a01a206012707af8cd402a807bfc18710797770709c20628dbb44cdcc42941beb001d2c2a7061c01e1dd81c1955fb01bf0070901d7a07ab84c992484281077fc1c630758c1aef4d3c81d6d0a4b7d863a04187207ec41df2070e0ff8643b00cba86041da53397e107cc81f7a875a93b049908f09cc1db20b73208057f90b41889909adcadd0aa46c100a801d67061b41db548186907176f0a1b41bbf06ff44ac1d3d061dc377711de83c9bd82ea18e01074f9fa8007594186b07c12972773606f84193d13b074a5fa4027d06e07ea41d3a077a81c303f675d863a041db106195dac194a7bd06f84286906eec49c1d6f077d41c3977354b762a05dd42d0842016f000b4324041d38b4d863a05fc5f8c1e7b0e400b5402041c6676d0ba754805f9e9d724ec1009d01abd065183b618e017b4060f01fb10b8420805d841a3f0fd075941deb070bc1d2f2fb1736eb493941bc192b769073c45adef41d75081ea70ac2bd3647af23f23b02196a46c10ad2397ad009bc183806073e068f01bec0fa07eb41d62077a01c2c377061801d2c7f223506f912 0x10c18ab0b37b10ab181c27075fd645c98283077542c070fc1f39754863b05ea5dfddddea0186a063a002e0062a42c5ebc2a44070941c2b06ca41d7d50f7240a0b9dcd0a81c3d076cc1e39071f41f767237e64b727a77e5ae3f07a7074fc18e9060acae41c390778c2e950a01a54c63b044c018e100af41ef40d10799818a6079f83f8b0ae7ac0a6070a01d7a31c84282b770427076c01e36071e818ae072060c1ff83b418e25727b207781e901ce0062a1d9c27f00710e1235277720001daf062941e35071e461d0cdbfc282262e00aec18a40ac7aa0a4070981d783ca6ff20598d076b81e34071e01e64079f03f018ac0f60f40e6061a0182e7fc073815c190b706c1072f40359514176300ed65405dfc474da93a05536a4e8142d6f907ff18a002b5061f8299e901aa206ec858091c1e3e079d83d81d7210025950c10ef0ed0e4076dc187f06295fd5ea72a50824107c06ff9bdc28217663fd076981e2c071c1f9819c2dc8ac9b5bd802b2061ec1e7307694672f0a37a1069fc1de7233061fc1f41def07a8428240c1da71f900c95150419c1c3e0b1074b81cb607d07b983ac1f819028019402b0061e41da3078a41c6d0a107794187d075dd3f1ca41969074bdfec1db3061dc9808c41ec1e7f079c4472d13b004210405df81a7c0787f47f006fe0206be1f07b903a4590be81c3a7ec12e278)) (cond (Nat.blt j 29) 0x1068cc1ee32ae77101c07aa8c1c32a58a017e2964f53b07e58842412af075cc9f01efd86c932a041bec07898186601432c071d460ca964804192407bb01ea4073a1a9128802a50d41b7ca94a041dbe06799db1d09aedae15f01d6000ca002a58d410648032a5960107f8818a5060fc1dff1f47f506bcc1d69579105f8a9d972a4e817fc00dc65405cc0040b4391a107ce0ebc0241b7700a076a96f40281da963e00a076a1dfc0281da762400a076999d00281da562100a2fb06eb802c182b00a060b80241b7100806de001c1ba300606f800141be9004072e800c1f3c00207cf402f00778c1dad062e41e69072b4385efc2e41abf071bc19087d995cd08b4b1bd072d490aa65dc93a04037255016fa11194283466073177f7ac67b7b55d532a4e81fa9310904187b00bac1f6f7c1f62062d02f1ee81c6a1818e6730073b8371d0a010b3076f41e630729c010c80811b6072ba4cb282c107eb8574ca93a05dc41c30060f002e6062bc1ea7076e5a763171602dded42bc1c63078fc1ca3062dc1b2f281c2b1d8e0282c43d15fa019a5075c4183f060c41df109eedadc4c81e7f062f418232b62af47106600b946637076e018ae078f81ca211f9c19a4075c01830077a0183e0b67b40ae241c2a0a0ad0f1d3724e81601e6d07a94495206cb41c616bd23c0739cde5db82e9d0a01135060d1ab802e2 (cond (Nat.blt j 30) 0x10719c18b900dc874042d82e41ce806707db85a003ea4d4176f6bb00ca936041a7a065d81841ad3269141f38069881f2e066d82c87076c8189ef199cbe4685ca32a05ed0007880dec28c2981f3407016471500cb863041a77065cc1be77819c1a0218c42010ae301f34067f0182f068f83781dbe66307da15218ca812647b007ca419b10677b72f400ddc2802881fc580a07cc9207cc019fa060b41a3c7ba06bd819f206507df00190c0410b843080595e8620428631a04d47d3f484c931a0613254e81060e82e104201641f6023d07a8819aa541630b042e150601001c0db0db81d81e2a5bd0ec144933207ce02e4c8201fa964390403e590c16a13f007cec1cff3f9076e5aca17250e817ff3e906ba14a18c6815f300d9c28b307407006f07225c1301bb201f6e07ca018360064321052f44077ec1a237a918282200fa96304187e0606c1e3e863c91b04a5e8301e41f337fe5f862e2e5061ac006bb7ca96a0419e13f4001c828ad36106a06906c584a8183007c8832a4ca010076436049061b81dee6e200754260476f050afa9631904b062997850858c2c1078d41c579e1b254e81852931b040254c8c13b907ca01821161225068e81e6a4a3770001a4ce018018c484182700dca94041866077996a98861524cac11bfaa58e41a96f53b07ea58c241061f01d7876b07c8a1724ca8113a1fe 0x402c39c032a54c10090e82e50080e84ba0070e400ca9430401438ccac0101c200030a0f0008286d003942fc2f0ed01f980638ce141cf7082801e018fd7ab7f906abc00a3fc2830344073d832a1d20100764220429c19ac7637f6064f018e8001e393b02830a69cac450aa101e7906f0818e90a1b01c67074b48900078e0ebc40a92429a62b000cba9105d2ea4e81079d81b028b90a807be81d60526125066a01ea67f20618cf27b7f4629077c01c7e060d800bd3aa3ac0b70b50b4181d818bb401cf53c5d4dc41b2f07ddc407807a063d5fc41aab08183566d6b507407aec1f7b067b49e000b606aa81de087ca32a04cbc1fa700ea42ac374b932a041e7106cac5c419a30677ed1fc063841c3f002bc2c81f60341c6e06bd9de1dec18e007a8090be0e1073c01bc1b2607dd98ec83281428818ae119c4015084810698c2dd4860100e902c42bc2b0507d94207a2be281f3d778071ac18bd182ec2f81ced079f41af306c07dcd8e0c941fc18ab16d061cc185dd41b231e8060f87a42e47a8183f1f20028ef0b13a30b00ae0ab07cf09071a818bc079f1ddc50ba0bd073b05b04061c81818f41af206b07dc98dcc90021d0cc106a9428e4079c46b65ca3b04d841f6277206c801f38074e9af81e3075706999f901a8199ee18b07bd3ac183c061a42d90841a000a3b02ace802a01f39181aef774))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x1003ee1cea46c1003e618ea46c1003de10ea46c1003d614aa46c1003cd1e800f222c003c4cac00f0542a91b0400ee071b400ed071b800ec071bc00eb071c001b2ba6c90b0401b0a86c90b0401ae67c006b61cf242c1006ad08401aa736006a5cfc01a8843c90b0401a6060c401a556c006912f801a36ac00689f8401a1831c90b04017f063e0017e431c90b04017c621c90b04017a521c90b040178060b40177071f8016d76f005d81cee005b7fa54ca41005cc1d6f011801db2011801db5011841dbe010f7e60c4241010f818e4010e81e7a010e81e7b010ec1e7e002913bc00a356900289ed000a132d002814a0007f5e0001f8ad4007d760001f15c8007b3ff001e958400790dca5380400770dca82804007542d001d129800735e2001d02a590a01004982e550a01004b43254ca01004b03250ca01001b02a590601004a03250c601001995e8006500dca82040079f17e00079f45d40079f0ff800a0c99b007c03729c81003e803fa58c1001e7400db865040079c8036e18c1001e7263b001e7100cb865040079bc1c405002a5d48100293373b00f8d9dc03e57740029300a600292f00764340400a4b51001e653e018a0ed0ee0eb0e90e2074f41abf3b207eaded41eb962e0a3e01fb307de57f57d5edc18657b607d16f06190eb52c819b727d066cc1ea3079b57c01861542731b041877 (cond (Nat.blt j 33) 0x12e906aa402e8061c002e753600b98186f00b941cbd00b92a1324ec100b8add324ec100b8019a000afc19a800af8193300af699324ec100aee95324ec100ae41a7600ae1e9002b5a8c953a0402b3b7c953a0402b1a7c953a0402af0619c02aea6c953a0402ac26900aac8c402ab072f002aaa8c943a0402a80639802a777a009f818a4009f69d6e4ec1009ee9d2e4ec1009e018b0009dc18ae006f81cbe006f4bc801bc467006ed1d001ba52b006e54e001b2322006c4cf001b074a953a0401b287a943a040275072f80274ba5c92b040272875c92b040270063a4026f874c92b04026db64c92b04026ba64c92b0402697f40099ea324ca81009969f24ca810098c18ec0098a9724ca8100980890023f65c932a04023d54c932a040233a76b92b040173875a92b040171461005c1952a4ac1005c91f801714ab005c152a4ca81008c94ac0231a76c91b04022f072bc022e5fe008b5ccc022c4ba008ad8d0022a572008a41868008a2993246c100899c980225a83c91b0402237790088a98f246c1008806c001ff728007f818a9007f6a0b246c1007ec1965007ea98b246c1007e01937007dd4c001f6776007d610b246c1007cc18a2007c950b246c1007c01c76007bc1c77007b81c78007b41c79007b01c7a007a59724c6810078139c01bfa42b91b0401bd071d801bc071dc01bb071e000fc3ed 0x49901c730660c00a8072f01abe062d81b2d4f00a98800a8f42a294e6068d01c6d068f02927068ec02e23a43a73a65fb00e90e958a403a462c00b8ce8d98403a66bf00e95b8802bd3a16ec00df1ca0037e060bc037b37e37d060dc02bb060dc037b37f060e4037837b37a060e8037737a06180037836b37537906190036a378377061a00372374377376061e40371373376374375062a8036a062ac036f371372374373062b4036e062bc0371062d803702af062e0066236b36e36d370063c4036a063f0036d064e4063f064f0036e33d06584036b36736a2a9065c8036636936a065e0036506680036736a36963a066c00639067940363366365638067980362067a80361364363067ac0635362067f0033f36233e361634067f8033e06890033f06890063133e068c8033f36032f068c8062f068c8062e068c8033a068d80339068f80338339336069940337069d40629336069d80338069e0032dba8d96b04032bba7d96b04032906ef8026c06f94026bb7dca6a040269a7dca6a04032666400c941c3100c91998026657100c8ee97252c100c841c6e00c8199802ff7b200bf819ee00bf6d97252c100bee997252c100be198002f772d00bb418ab008cd5900237524008da16a59281008acfc802f2ba8c93b0402f057400bbc1ce100bb929402ed0659002ec0738002eba85c93b040)) (cond (Nat.blt j 35) 0x12b652a831a0400a781cc1f0fb1e613236a2a0194ac1af3735073e03f818f71c00b2c41a6e076841aff0819b8069a41d71074f49a89fc293d2b2201abb0f60fa0a6fc027b0064213047c00218c801069ac1d36075f82bbd07ff01e2806b0aaa03fc60a4e829383f7074e8abc40a6f1cb1b0f71e236627c428310a054981aee730073cc3e418f2428531a0400b00f006ce818a772a831a0478c1aec26352306dc00075e42b62075a47e4190369d0a0106be419000a6acb982aad120581b68068801aad06bdcbb89c82c6f0ab8c2a752ab078dc02d908810ef069882a661c021d0c41077fc3e018920728c2a8293100dba4605013700da74404206c8c1aad789c41b333ee7c02a30a39028e00619c206aacfb418800aaac1af5179066b400aa98a901a3c37d0a9b83a4f06d841e300b1a029a42bf0f90b2802baf06a98b9c19a707306aa8b0a38828f01700a9e83bc5071f8292c3019a30da72180418b51c80a85218041af2175a7dc85a040242ea086010ee218430a040072fc2bc1b361c00a9aa6148424106a81c881b340f5072f41b68002a640bf0b0f8192c06bd8cea9ed90a810a4841c730ba842805bb82c41cba0aa062e82150ca014f306cc02a6500ae48f429762b10bd66f0a9a0480af83a81d200b0068bc19b40a8f8283207c0a9b83b03ac1a2e068b430adec2a2c068dd7e616990a81 (cond (Nat.blt j 36) 0x11b077a148e840fa066a04fc8c88a59d4b062f84d82cab2aa0b82108060a98c681002a780a6f82caa0b0c43002ae5071d419f6066e41d2706fb4182406181ad0698606ce41c790a2cc2a6b002ae4071d1994326b3b02e206ce04e85a21e99528106fac5a0183e0749400ab881c720aad02ab087a642a044bc3c41c751fe1371610ed852804de61e994a810abaca848a3e50c4241074801d367fd85dc43a0402ad32907106cc81ae8068ec1ba30cbd8ad07947805fd8f448c3d0292407f129069fc19780aaf02aaef965219043ad99c4c4006f06e841ae606cc0aac29e428282232856e1c1a7d3a2068881a7b0b2982aae0b1e82c780aaf130f11e70a2802cab16b16c73e0ea8328041e429770a5ac5d42b9e90406cfc1ee106ba418f206894ab418f30a53108042065c82a320609018230a9a018f700b9418ae0029360a4f02a6606c881d2c726965f43b041f2d0aad400afa4a94b98af81daa0758801908441006431104df87e47c41b3c2c1b67075e070bd0a588006606de02be606c9c28250aff81abd2fe2a20a6ec2cb7449069d07e01d3d0769c1d3f29fa8e95bec71843a7984210904999fa81b65268160072d01cc2962075da9ee10a81381b395003a2069c49fc196a06cd01abc075d029600a4f82e43e41b631ed0649c4f41f700710aab849418b0075a01af66b852d42106de81d6426d 0x10639c02e9d581061d428b62a04a3063e0183c54a873a048062ac18ad062b0ba800730afec2a3e071e82b2227a0aae82a380b4b09d49fcc941cbe067a8a0d52108041b2028b00d5424047d81aba06eec29e8129a7dc63a06eb71928106d80412f07cf018a6063ca93718e810eda4280418f1062981d2e2e3062f818a501bec7cc28ad4018bd001ac1cb60afcc2a301419e20054213041af807aec1b320075424047c07b81f09c05cc1b2e0a7809ac2a3475a862a042877301c6f06ac51c81afd002a2c067072c81b33489c53074a82b220a1d11067d81d64070a81861061f45d0f26a07cb00321d541238149274064c803190d810aab036990e0100c6413041d22072c028327a256350006cb8d26c07fdc02150c4157b070cc5d6e9f196c10a6adc951b85f4c8c20abbc2a2f06ec05988e81bc1be72ba005a41cfe3e477e0ad2bb234074002afb072a41b6d070b04c829b5badc87a042e9d4a01077a44d05995e8f841c792b80ed7528041bac75dc64a048d80641ca47a57e37741780aac01cf80aba0980f82d77192817e3018841fbc00c863704980032a19c1166073e059c694032195c123822f2370a865280436994a01073c41c7f77176d53213f1290680a0a8dc54a048e42ae41710a023f0a2caa3710e810758c00aba8f071e8b8cbbcb887b84c06a001d4c8010669418730ab949b02c26)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x1063fc00b1c4aa02c311ef0a9b07c8a901fa61b2065c41de62a51e81f92e80a290cc42abc0aae819763620b751080401d440811a30aed8a95ccc6069f4036e9d810a88dcec5f2e9b64ec10adb18fa1e98c68187a653a041a7f2ae32f0658c00b0a87a02a6517e1eb0acdcef89f41f7f076fc8e46ac6fb69fb1ac110263a075c02ab80a98029fe2e513b002c2c075cc5e829fd73536700eda8404be02b6612412312507ed802b50800b1bc61c1a3f0ad073f01d3a3a52760779050acc82aea06ef81a2e07df01f7a279726325427510a042527075bcbb0d8c0634075a82a3a084bc00ad841eb5062cc18b8001b3e0b1ac0369d94100da861041a390a7073d85d4192106bc828b687dc64a052c01b6f7380b08049400a9a82c2133807167606dc4cc42c31073803b698e010b4f4a982bfe0b1d02b330abacaac4f044e706e981ba80c2b2906ed81b6d081be90a4b41df306dac1abe1260a39400aca01b6f32f06fdc1bf91bc073d81ce60aa881ba806ecc00a99c28b107dc41bb3271076bc193f0719400aba04e42b340b2edd9402a19501765069b41c320a8ac1c720087547044f01b7013b00da7610400acb0a902ae42b30aaa0aa42c690a9e04f402a1d4810a7ec4f41ae5b7dc64a044ccc06db01f68181d3c063fd4a9d8681383b694a013297718e81a5dc64a0418fa063d04d44f000b0c01fb3 (cond (Nat.blt j 39) 0x17700abf80150c8411ee076b4283b22b2322c8e070b4901c332312a950287f075b5bcceb85c81a2806afe1f18ca81778066c42bfc0afa9decec001d4808106af8ede1f18c681f965209041ce4077842ea1c601069cc78c2aa800fcc52320abf47a08b428350f53af1c1be3081aab0759cea03f01c2f7290028340aeb82bbc0a1901ae736d327070b9ca002dd09015e40fa00542110419ba0e3062a4fbc5e400aeacfbc193b6e51edf19528110287c14bfcac87068d8dec29fa37807aa82be22000aea61f19528127f22e00c65330419370a1e6df715281b7d654a04be8ab403150941068c0dd429f437207a902bbc65dc32a040077f07f87a09cc2c670b29c2cbf0669c8a08942cf30aeb82b740aa89622f5c2af20abc01fe007ef86ec2ba623600c873504be07142ba92203600a1dc7fc2a194601417530a05da11a1b84a651a0563a21b1076b99d000ae842aed0adbc2da72f70a8842961067c01a37072c01db320bb1cfc1ead069ae92e0ca81074e02a786ae076a8e064e82ab434c073c019f8002b7f0aba42aeb0adb42cb00eb754804192c0b7531804bcc29fd008532104db0293c067ac1a32072ac03a59541076b403e61541eb7f96b04b9292e14a817360feba48041a61ba7e96b041d2e064c1a929f714e810c2aa974a862a041ce4067b001ae00a8653041ce46260018a8068d02939 0x42a6fa4c853a041a7c42142a831a04034f9c2b2013b0b8802dfe42a102dae0afd9fe46e42bf20095437041f752b82a4071fcfb41caa0086322048e49e82aa6061e01df8004e02dfb071d42afd43829180f909a09a88069a94072e828f522b3eb141c6b07e9c98403218d412610a8e8d842b26082ae60aa907e81af1074a00078e48f02aad74a832a043e4fb56b01e600061340abe50d09909984069982df7071c50072d889cf9c1e3b0a3c42d240065425050ecefc1a72070ec2a3606bc8be53a82aa03ed061dc1e362e9077c82e948601072881c3d3a3010e4ef42d6d0acb819ee77e06bb88e87f01c64262069c01c3912a0a8d01af53e42e20a9f81df0061d45e08f88614c28100eec2d350aed02b6c0ab890ed2d81c6c0c1d340abd01c6023b2dfb41b240af982b2a2760611ad0a2b02bea3219718ec1067ac00b4cc2ae00ab882b6a0aec8ee42cab0a2c07b0ee19b41b220af907e42b280a4a028b4077e0193d068fc50a6909d49d0ab49c00298c881070f4f902dcc42010a1909c0ee8197c06fbae9f21ac11b40aadc00af9060a2d019e600ae00150c9810b7a8196a0aae82be22330c2caf075c990ac881afc0a5d0ccc6d42ab60aac9fb019a40b02a43bc09ac1fa41de6074b9fbdfb800b399bb5f8802313b10728c1afa078c82b20002bbf27e3ed3fb42a0aedc2b250ac8432195201)) (cond (Nat.blt j 41) 0x107a902b2c0e0001cfa0b5a029f70a7cc1e7f74a853a041ca042f0ac881ea213b5ee00733842c401de1326079cc806bad3ac1ce6072a4197000b8544041c7d06ad1fb29ee152810ab841e33062e0a850ad09cce5fb9cec2a77735004341dbe323079c0184bf401d5084106ac4186b0afb5090fd82c3b079fc3618ca014e6326072941de00a9d1ee5fe81f247b600a0b3e01d75076ec2d760aeb41ca133b0690a20a0ec2ba30090b3dc1d740acd0a8429bc27806b91ef020b5d41ca00680080b3d81d730accca809ddeeccc10902de52a17e50b86528051b49f5fe420ace9091081ca8cc9cd0cb9cb81aac0a9c000b8c42c3332e4222a7182cf4075c42b3158dd8ef41aa02750a6e42db7078bc9d82b3b0acdc1d730c22720abec2ae50aae48a41ef10ef3292bd1f106d8400b8c02c3232d4212a60eda64804be829ab102cf2075bc2b2f46a076d47424060c42069fcbd16224069e4292706cdd7841d3b12e0abd48b08b43b47d40071c41aa807bb8fb41c740aad0182e60bfe9770ca810a9ac1efb00fcd9342ca10a38828ae0a2801d6c43800ca833051a42bf10c863280428e83ef0a3e0292054a832a053ac296107c8428e506ce41ca93fe06ad02b3f07ba69720ca813f00b4cc1e300aac02aae07ae819e61428ee0610c8652806eb61968107189006a83d9484241002c360afebe614c241 (cond (Nat.blt j 42) 0x528ea3719281a8dc63a0489c00abe42afb082c730b9b41a01df9065f0ec82d36076cc2b7317b0b0f42bf50adf42b7917c3b527e076d4df45802caf0a2941a314251610638c58800670b4d41db20adc81df82c590ed4fc09b82ba80b5f41caf072c4733d06a901cb0075c15d81eaa3a7072c81eba2a00dc5438041def072f50fc2a3b075b829bb07acc1d22063c036a15201076c818720c1cfb3b7073fc4d01cf00648180abe02af607abaeb7152810689c1a2d064904f50804f819e3002ba40fc26f00da752042af307ae400ae882d2f076b02b6c2b94a72b7077c82ba60ae91fd01a6476c06cd82a262720a4077d81b733ab2b80b3f41bb3060e4ecc690606ca10e81df41616a747d0abd36a3e5ac106daa9ed94a810fda7480488c0742d2b076a02b682b54a32b3077b95102dbf0ae81fc01a6076806cc82a2226e0a0077c81b6f3f52b40b3e4ebc3699520106c8c1cb5077bc5ec1caa06b85a890d41b664260abbc1e6106398abc1cc7a4ccea370ca810aa901f340120b98da0b4a01da50ad95280ac01deb330362079f50d91381bba0748829e10a4f4b0b8e50c8eb0e80e881abf07598182406ad41d2f433073d09085908982cb00acac1aaf26406da80077a82aec5f614ca038daf41e3e076f01d610ed7408041cb8748210a0419e237a06bddd2ea0a810acbc043300ba742069d718ec1 0x13e2301a6b42a631a0693714e8117a002bb4064908ccbbcee94f82e0c420146000bdcb8419b70a9c0036032c475074c8c8caa01921002542e341c187f0b8d82bf407b0b5a41de6078b029f006bd81cf20f30140b8cc6061f82c770b2942e7f07a078ac19ae3e40b9902c7b3ed0b8d42bf30b5a01de50ae942ea3091cccf82af726906bfc1a233a10f2073c400b2b01e42d67077902ba4078a85072ac6a8fa42b2a4c2ca40b9f819ad3e30b1e81ea21ab36d08a94ac418fe76832006d902af606bf80482e3110187c068bc2c793eb0780b5981de30ae8c2ba9074b81de53280750a8d42af507a9c1afd121a6dc53a05d298ca8106bac00aca0f0b2802e7a0750789819a93bf0b8c02bee0afc02d63077802ba00b9d02a2846d3e73bd102e7e06be801084081060fc1aef068ac9883b05ac2dd04201073a8fc01b3e46c2ab0ae903f41de006ba003e40ac8c1c81e233019a63680b08cb27e0d3902e610064320042c3c2250a990af0ad51a803fd4733e207007884a06690d982c713bd06f841eed101e2354e9028ad066a850d1b4890aa10a19468100fd0cccba0186f0a8ac1dbd6ff001b41dfe3ba07ba81bbe1c2e280af9829701263f50afa81e2606a06b884b4fd01e220b0e01d290749c366f6b33f32b5061b82a3c84dc63a0419a60050b1d82e7006b0b4e41db60add81dfc065fc5f8ed02be6))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x51852dccd93cc4ec3ae952010b4982d724ec425402e6d0b0ac2da0077f484aa4241d0a8506c9c029d0981145cc1d38070c4036a18c11283f5079942c330708a1f7152810040c1a02caf4210ae078fc19e23a40b0fcc07cd53b82c2f244d82d220b5f01df90aee53d01bb807de463e12e52018088400670b0b882bb0adf82e680b09829b00ad0b5ec1df80aee13cc2d6f2770a8881cbc1800660b0b472ba0afdd0982b7d0ac4ec1340b4811dc2cb70bac41e3d06780fd82e760b99c2c250a6bc2c290b5e81df70aedc9fc2bfb0ae942e30427279001942cac3fe0ab078f019bf3a10b0f0907cc82dff0aea81b640b0b062b90adf13ac4cc2cff0b9982c240a6b82c280b9902d79077d82bb64f1072f418afa7b632a041ba80b29c4a7dc54a042076d49e800a84e80620b0a431300b3f03b69ca012b50ade02d670b5a42e620b08029aa0b0902d75077c82bb24ed27126c001802ca73f90a6078dc19ba37c0b0dc40b8fc2d74077c42bb10acdd2072e018aa1b70b28cfd8d302c712c2a6307ad41f2d0d28d1fd0b04e8bc42a790678213714e81062998078e92902c7442d002b35782ca53f70a4078d419b837a0b0d403150d410b5c41dee0aeb8f0b8f018a70b2801cb51b43f3202a6007ac81801fac07ca8a0acd82cae0baa06d8fb02bfe1c2df9152f6ea314ec107a9c1def261074e01fc1ab4 (cond (Nat.blt j 45) 0x4db818b2076c12fd3b53ac2d284ee1cd9580b0a81fe80ace8d853c14127a7c632a04fb418670a6dc2b3d07ddc7801fed7bf00c6425042a1886014b701a74e0b491732d00b8650042bbb3e2076ad3a02efb0b3f41dbb57d06fb03c81da60a5bc400a8742045075a14a41ef40a5c02bae0ae881fb8a75b64b04ea01d69071f41cfc2e9019076a13941dee2fe0ba895e93329061ec1ef62539c2cfc85a632a0418a34a20170b3f81da64e3077b0bf0efd2d5157806f9d391da4ca01cf95790d7521805d6ea128175da64a06a130cac10084212049ccef42b2f53407efc1e790ac6fc011076812f429280b399fc818673ef7ec0acb80401d7f4bb0b3852b92f029270b3941daf5710bbbc2e604e200a7547041d3106fc53881d3e26633c0628080b0802b76334142e9c86013bb0acad4c14bc1fbb123a7dc32a052e81c70078b82bf20da875804cc01cee012dc2b24061d8021d09c1474061f92ec1ee77ad07b8c1d740800ab991d01e280afa00201d774b40854218041da60868c1fa00ade81ee22e0076b81e2632d0768c0181d754b207694ea81d330a6ecca41e2507e9c7902b770034a50030b8e000d3900082caf002d42da3079981e200af801e6c06f0b2d819e93ab0b19900c29e007b90031944c10a9c428eb06e8c2cb12fa2a6202ebf001b42c3438b842ba40b30799019e73a90b1902cb4 0x1073a0b8005c1e0e52506cf95f02cb90b2dc2cb50b2cc193043a5730a6ac2d290bbf89c81ebd07b847081f31102beb0aefc2b7120c8c92b5079901c3f001d9606cf42cb40a6a89c41ebc074f4d5240b2e0032a194136c0bba44e1ea0a074e00075501b3b0b2c829a8579064b42d260b2c09bc1ebe10b5220b2d90dc2efb0b2d15c1ef80150c94156207cb429a90af9c2bbb2ff1401d50d01180074cc1c783800704b80aea0eec297e0b498006cd82caf566574064a11e0197a07b3e0b6dc43a042aea07df00349a01eb307c076a4bac04750bca13e819a63b443c0ae902ae806ef81f7a0a0b08e0291d9d38c1eb42715ec07d9836994e010a4fc19a106980dcc006a282de107ca0ef42bb24fc5360648d2949942cfc07ac11f4f9c1d31243d41e2007ad0cc0d846cc1bba14d9c24730ae882ae607de01c7a07898ce08dc007c9c20b4841d730cd940201a01a54d098c1eae4f73a33bf07d801a79001e230c0182e650b399af01d240748d2f40141f2353126007aad3d0eec6ec3011b4bc400d1942cb90b8a0de50e8abc1ce40629800600818c1f2052e23d07aa13c53d0ed42dfb0bad82eb436647706ca51e42cea076f01d20464069cc2ce23b93b8075b01aab07f9878c2bbc001881bf2076c53b86365681fe50aeec23b477c062b4ca02d2548006106fc4536407f902bba481fe00aea02eb2)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x107be050b4f12d0197122e078fc1dfd008653604ed4c6c1a14fc9901e7e076ec1c2307198fac2bf9067e09ac00ae0b10c8b01e3d68998e90fa81dba001bc2077e82e3207abc2c6f4a407bd42d394b1642e76078b02c293b6230075b41aed0b4bcf8c006e0af1d80b5981954f02e6b06bd0ecc1f680a7882c220afd8aa44261075c4cf03aa1d601ea8f96b04006b0ac0ab06253906bc429bf2a607bc550b58c457a07cbcf801f650afcc2bff0a784ec02e68181bfd0c1e78076d4f981fa3071cc2e82de9ee14a8147c62a002a81c4cdd03c00680a90d2005432005e5355780b1c5ee81aed3ac075a829bb06fe4a888e01eed0b9d81fa707ebc1fa9075b81a7c066f49849940066402d3e754d1490506bb13b120a6e9086182c13bb2a00c1eeb2ee075b0ed01d23069d02a2d07ee41fb707bb53d5e80b9aa3710a810018da531081ae90a6dc9f95c81f3d0a6e42beb0c00620b4b01ded62e07b00b0b4e42e2407a842c6157c3b607b9ca0690739420018020ad80fb18b02d2c01f0a0242e22079fc2f6307b941d664f61c1e680b4dc2c3f57a3b406752f073f53dc2e2607acd4ac2d310add560076326041e260d763280401d8c581074e8cfc2bee07ff8ca8cc0e83a9fe5ac1070f8cb43a9d4a01074f40642a290738c1df632e3a00b3e41d37001dc1e41e1853e13a079941da207e90bd01deb0a7 0x106fb029bc570003e82ed56818990bb98026151c1182b780dc8438053e4fd428a53ed0087543056982b7c074b4fa82dec0b4e81cfe0a4c02b344bb068882f7f071a830b1801fb2361068b81a334e30a6e02b6e56c06984010c4041068d04bc1a314e701e6503a22b50b1a000f56d43d70f60620b6b41bc1d31076901cbc07fb41b2606ba89c8197f0acc493f13e92b75a30d753280432b34610b7fc2c7a0b198036e9981074dceac9c4e98ea81e330180b2442afc0b6a81da10b0e9bdc35a200ba752050902c6b06cbc9c805983c3c5d0b6a01d7f0a0881abfa84c63b042877a75c64b041fa80609c2ec1f260b1a02cba26f3a506cb000ed4cc0ee5d50b6941d7c074a41cb407f941afe85dc64a041eb9077d81cb4078c429419f1079e803b6150107cd57929ee18e810b0c019aa6f3422066b41fb40608c00c2ca90050e83bf00707b9c01c1efa0080e53ba00957c00908287f00a07ca00242e640080b99c0202ce50070b3980242ae30094fe0084e20075670065600054e90040abfc00c2b200020bda400b20b507406b7870b4f81dff230079842074b4abc1eb40a8c94e41bb907ff15916cc283c0b9f41dbe077dc00b10b4073188bc1e60077f8edc2d3d4b531689d0b8d81ef907acc1eb5148c02abd1020a0ec2a63073dc1e7c0758c28356b80b0949c800720b20b00b3102e3507ac82c72) (cond (Nat.blt j 49) 0x1067d82be35f206df55ed2d42dbf0140a60a407d402df0081baa2ea066f01efa07ea0aac1da21640a39803530a540c2c807e0fd07c0a313e381e02a0f0a1066ec1ef907e9c2d796365a63f30bad12a81c7d073f802e9ccc10a2f01f7242a731a041e272ea007430304ba02e90c2010a1bc2cab3f13ed075fc0081dc1f819bd0032c1b2c00407507c079b002060a7ec0204d41b650080b2b401c2cae00706b07ab8018fac0142d250040b4f000c2ef20020bbcc012c12812b06a06906e5d107be050c28370b8d81e7e0aebc40ad9c2073cc1a3013a075841aac4f70a7b4012712b12807207006606407159007bdc4072fd88c1f740c2e82b66ba7d95b042e340b9f8af01c7b0b70b8073c14a0186a1a0075802f40129126070067128381ef5081cbd62107dc82dba066d429f8065f13dc006f066127342c6f082d63101f710b6e419b40a7dc197b4f60049449c1b41b04981941802c6c0b1b8c2b9071e120b40b50bbcc025d51c10ae942d3d0bbc0c075842ba9073b10881e78067956cc282737a0a1a4012374189e06b0e4282eef2d00ae88c5240b5982d3e07ef8db435ba5b256426d3f206ca6594c82412f00048848db06106a068074a0031950410a9b42d6307eec1fbf4ec140215090106cc4282007fe81ff807da01ce700c653705fe8dcea3714e81003f8190ac01c6f3ef0085413041a32 0x10020d52fa003182fd706d0e60b606c605f10bc00860d0c800c2ced0020b48800c6280101a06081e6200634036a1c410052c28ad0042cb9c00c2dad0020bbfc00b7602f07170301802a82e8184b0b30bc801fb93660c2f280b6c50881e3b4230b38c2004b9a0bb064242b429980a82f72ed00e0630b57c2f2a090c81a290e1061f828270e20bc902cf70b3842cb53f70041d9296384b02ac036a1d01060d828293b746985a643a04ef15b02bee0a1f01b39004141dad0030a10eda6580400a60ae0a770420499307da01fae07df04f0bf8287a0b4d828245f53b846406cd42bea004601b720035fb0030a05300045a30030a8bc0082b7c002941f8d07f54c0a70ff0b7c419bd07bec1fa90b5ec28770c2d31081f6113507ff57b81f6343d))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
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
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 4 6 8 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1128]
      cases h 6 9 12 <;> cases h 4 6 8 <;> decide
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
