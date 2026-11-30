import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,true)],[(581,true)],[(2219,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10048c1d94c601002fc2e1c8601003fc1d948601004e82d508601004e01d508601001f42ea1c201003dc2dd94201003d41d94c201003cc1d948201004b82d508201004b01d508201004a81508420100000017c100fedc10402c03fae9410107403b6e94100e00dcba20400c03b7204100f5c03b6e14100218031400edb83040280372e00101d00eba840406c600dba840407403b260c101f00000cf04036e610101c00cb984040000003f04032a61010000002fc100edb7504014032e9c0101400ea9730400622002ea1d8101100ec9630403c03aa58c10000003fc100ba8660404003e6194100e2003a6194100c00c9865040281ac02e6194100a00000df0403a5d941001840321d94101f00a87650407419c0261d94101b06500987630401802e1d58100400b8754040000009f0402e1d48101c0098757040680261d54101300b96560406c02dd950101900b76520405c02dd94010150087650040380261d14100000003c10087643040240261cd410000001bc100b96360402401d94d0100000007c100987250401001d949810000000bc100765220407002d5090101a00b5422040600215080101600754240405001d508810120054325040400150c80100e00542120403c024c854100d00932130402c024c844100900532130401c014c84410000003bc10054202040000008f0400c840c1 0x1004bc7c261950241008a88d261d8c241007b26190c241008c261d48241007a2619482410079a619082410059bb72442410078a619442410089a61cc42410089261c84241006f26188424100997f8c842410098ff0c8424100987b0c84241008ffa8c84241008f728c84241008efe4c84241008e7a4c84241008df24c84241008d660c84241008ce58c84241008c7d0c84241008bf90c84241008b710c84241008ae50c84241008a590c84241004ec3f6a6201004e43b2a62010059c32ea1e010059432ea1a01005f432e1d601005842ea1d601005a83fa59601004f42ea19601006dc3f5d9601006d4371d9601006cc36dd9601006c432dd9601006bc4b02e9d9601004842ea61201005a432e1d201004b42ea1d201004ac2ea19201003e432a60e010058432e1ce01004942ea1ce010048c2ea18e01004842ea14e01004e42e1d4e01005e42dd94e01003ec2ea10e01004cc2e1d0e01003dc2ea1ca01003d42ea18a01003cc2ea14a01003a82e9d4a01004a42e1d4a01005a431d94a010059c2dd94a01003a42ea10a01003802e9d0a01003fc2e1d0a01005f037150a01005e836d50a01005e032d50a01005d82e950a01005d02e550a01005c82a550a01005c02e150a01005b82dd50a01005b021d50a01005a84b41d950a01002bc2ea0ca010039c2e1cca010049c1d94ca01004942dd94601) (cond (Nat.blt j 3) 0x1008fcc83e6195241008f4bfb26195241009fbb72a4e4100abcaf3b6ea4e4100cd32a1d8e4100cc8cf3261d8e41009dbb7214e4100ab0ad3b6e14e41009cbb72d0e41009c3b7250e4100a94abbb6e50e41009b3b7210e4100c90cba61d90e4100aa3b6d50e4100caa61d50e4100884b8a61950e410098bb72a4a41009cca83b6ea4a410098bb6a50a4100bd8c8261d90a41008ebb72a4641009ac9e3b6ea4641008dbb7290641008e3b6a5064100bb0bda61d90641007b4aba61950641008bbb724c641008c3b6a4c64100aa32618c64100b88bb261d8c64100baa61d4c64100a8a6194c64100b9a61d0c641009fa6190c641006ee5950c641007f3b7248641008c48ebb6e48641007f3b6a08641009d3e618864100ab8ae261d88641007f3b614864100ad261d48641009b26194864100ac261d08641009a26190864100a8a1d90864100bbffa4c864100bb7b24c864100bafaa4c864100ba729cc864100b9ca8a61cc864100b97b18c864100b8fe58c864100b848da618c864100affa94c864100af6614c864100aee5d4c864100ae6994c864100ade594c864100ad7f10c864100acfb10c864100ac72d0c864100abfa90c864100ab7e50c864100aafa50c864100aa7250c864100a9e610c864100a96990c864100a8e590c8641005e3b72a4241006a46dbb6ea4241005e3b6a50241 0x595324ec101085d6ea0e8100ffd96ea0e8100ff592ea0e8100fed52ea0e810119a1daa4ec100b95d92a4ec100d95952a4ec1011aa1d658ec1011a21d258ec1010f119a1da50ec1011921d650ec100ff219650ec100ebcef36eba4ac100ad69db24ac1010ca1daa4ac1010c21da8cac1010b90e21da50ac1010da1d650ac100fba19650ac1010a10ca1da4cac1010c21d64cac100fa21964cac100f9a1a50ca81011bccadd868100ffa1daa46c1011ae0caa46c1011a5ccaa46c10119d8caa46c1011950caa46c100fd0ffa1da506c100eda18a506c1010fd8ca506c1010f54ca506c1010ed0ca506c100eba1924c6c100eb218a4c6c1010d54c9d86c1010cd0c9d86c1010c4c9d90681010bd4c9906c100efa1daa42c1010acc86a42c100dfa186502c10109cc86502c100f821d6442c100de2196442c100ef21e48428100ffcc85d82c100ff4c85902c100fecc85502c100c8ccc3fb6ea64100bbbb72ea6410089cbb3b729da4100e93f2a1da4100ba3b72a564100be4c9bb6ea564100b93b72a524100bd4c8bb6ea524100deb2a1d924100de0e8be61d924100dd8e83261d924100aebb729524100bbcbe3b6e5524100aebb6a5524100ad3b721524100ba8bcbb6e1524100ad3b6a1524100dcbe61d524100dc3261d52410099cad3b619524100997b21952410098faa195241009872a195241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1dcfe96a04053b4e3dcbe96b0405394e1dcae96b0405374bfdc8e96b040094a405344f44fcdb8e96b0405324beda8e96b040530ca8e96b04052e4b6dc7e96b04052c4f4db7e96b04052acb7e96b0405283eb4b4da7e96b0405263e9ca7e96b0405245664b6d87e96b040522564c87e96b040520562a87e96b0404e6dbeca6a0404e4dbea86a04053ca87c96b04053a87ca96a0404bedbeca5a04047cdcea85a0404badbea85a0404e94b8dbe985a0404b6dbea75a0404b4dbea65a0404ea4b2dbe965a0404e8a8e965a04046edcae94b04046cdc8e94b0404a24aadb8e94b0404a8db7e94b0404a6db6e94b040468da6e94b04037da76e94b040460dc5e94b04047edb5e94b0403f9c65e94b0403f7a65e94b040478dbea84a040476dbea74a0404ac474dbe964a0404aacbe964a0404a8c8e964a0404a6a8e964a040464b8dcb4a0403e7865ca4b040363a76c94b0403e3b65c94b0403e1a65c94b0403bf865c94b0403bd65ca94a0403bb65ba94a04046976ba84a04046775ba84a0404653b565ba84a0403b365b864a0404ae876a94b0403af865a94b0403ad46e865984b0404b2875964b04042442cdb8ea3b0403eadcae93b0403e8dc8e93b0403fe426db8e93b0403e4dc7e93b040422db6e93b0403ead86e93b0402f9a76e93b0403fcdb6e43b040432cbe963a0402f3a76c93b040373 0x1b7ca86a04036dd88157e52e0b76328057a4ef49875dba4ec147a0b521080596084281b5ca82a04ebc00b24323722e22a626cb7ca96a042dd842010039c3dc2bd29402e19481602e194e014b162d0e75336192eb0fd873805b0fd8658061ea58e8174fc03219b88b21d6a52c133f002a1b0bb652931b04dbe1d6a4ec10b7532804518cfd94aa46c1002ec2d990b75218051b2df2a5681b7ca65a042e18ca012f51b365a932a0518800e10b50e507d0fda738043fb29a010feca78043fb2a2013ad52d4002e195010b86528051ed4842c43f6a1e0100fda84043f6a16010e6a87c43b043f61d601ca85439072a1d4a41ca87549061ea596810754328072594864143c07521080400ae0694fa0a10fda7580402a5d4815e4008654304021951412f62ba2b60fdc988043f6a1a012a84a43a44fa3341ba2e8a75c94b044cd4c401d50d010754318043f6996013ec075310807a50c42410ba6428043b40562dbfecaa040564dbfec9a04053e56bdbaec9b040561569edbf98b04053fdbfec8a04053ddbfea8a040574dcfe98a040572539dbfe98a04053cdcfa98a04056e4fddcbe98b04056c4fbdcae98b040531539dbeca8a04052f537dbec98a0400d4e40094f8053052b533dbea98a040568dcfe97a0405664efdcbe97b04052ddbeca7a04052bdbec87a040529dbea87a040422ea7f96b04053d) (cond (Nat.blt j 7) 0x14a075c863a06d7218e810fdc758045fc55611ad2617c2dd90e01b5c764a06152a4ec14b807d005d4fac2d4ac51850ad300c7522042d4c42010fdc52804a1ee503150c6010b8643806590c4241005b97892e9088aa09f94d8c3e443a069526310a0453c7ac2e1902010b54308040190c0410128c3d01c14990c68127aa190e410058dc902b42e14c6010b7531804956852c0fea87805184acc9fc9e46008763106a1ba4ec14ed5f90756e776d721928176a1ba52c1751e4ebde0001d8c98106f113bc60711c01241702a026c0fea858042dd8820106c85a963a0618aa42c14eab5c862a041ac01361660fe0a813100ca96004c9403f721010fdc878041c02a81c4032a1c0116e87ca65a061f258e813b23aa324075875a92b041d400ef12910032a1801143f721a01003cc3d07d4c8c18d5a54dc9f6196a4ec142400e859e59814bc3faa1a01614b10b19d19c96a15994d13e9a0fdb658051fd1e4fd49e49958842dd48201192c96f9a6acb5ca84a07aa108641b5c842a04dcc5cdd610ca8143c00ed4ffc03a50d414c7e93b82d8c420100fdc74051e07dad71cc681b5c732a0436d442013c5e52d42d50ca01004943f72de010fdcb580444e50631250fdca78042dd0081a83e13f063fa1d6914d085f03e426825288a2cc3ba00484f3270b600fda74053892c83f6186010fd863804fd891bc077 0x42989b041f7149a07d4816263c007a47a84e419c195dad7cd9d494ef652921b07e59486410645eb287d3aa3e5ac1fea94190491f007b2e50a113d6b1076263637642910b05d4aa46c1fea91090401f91e11e22350e776500b865605891c5260b85328050f57a5d84a5f713e31ebd3c7faa48641b5ca92a044a569d6955fc49d9bcc97aa3e4ec11e7006e86ec6f07ccf8c032a5c010fdc978043905882e19460116212c5bc6620bb1ed3f8b7c865a041bc7dc1b832a58e01493f0f1350d3a1600b5324044855fd5e44dc3fc2b4bf42ac01b41b50600ca961804184ce4cec3f42dd886015b200c8750054d4c8c025884410701eeb5c762a043efaa4842411402a50941ea94309053216430a05c43500180aa99a9b421630b0401a81a9113b81807a04891b834ba4ed724ca810630069832a59601652941b05dc048032a592013d8bdd72a4e81b5ca93a0436d4ca010b53208041a83a4857f1eb07d0620d527f0be060964320904017eea9421907aa504241009642104c9904281290ec02ec7002a50d41005d85dc32a58a014a7ea93109040258c8410bd43f2e50094323045006543104ff4fed8f42dd90a01426310a04016f0543108042b3aa50c641b5ca94a0400fdb758046a57d45f97cc58939508cfecefcde5c00652110618aa46c1069b4c862a043f6d4a010fdb428047988912a8380f0ae))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1a84e93b042d90ca01663b6ca84a0403729d01232007f49e8680f0fecb58072a3a4ec13ad7190a81379c64e93b0436d90a01dbfec6a040269232262236228318f59ad98d53d73bb7e07bb56d7ff56353f006532604c13f33e3a662c145a50d97e0ae87720194e9698920a00c08022f6be26600fdcb4048808f88c88918e599d8fd8acb4def1eddeacc46f395b5b8ce8c83b77fb53f53b244f0cec5998a432e0ca012b64325f40cb843805daea52816fa5a00764328054cc32d90a0164ba93a04023e6b61fd10546819891e90c2376e438808ca0bf18890b006b523d2262d88de8c31119c65656bb37b4b50af0ba0b20b900895ad08f0d1fb6220cb86480497a10086541052c919032e14a010cb853805581ad8dd830aa0b55320b43aa0ad6be852931b04023622f1f50cb8638054e432d8ca0122162823c0b40cb8658052acbf57dd084bc5d6ea52810cb6528044adef46b53fccc46bd79c02300fdcb48044e44e04dc03f729011ef70266c1a013e124007b88a0ff4d4af46b4252c277713d2f70f87c8a801f57e87ea00fea9505da02ac5c839c8cc57ed7298e81b5ca83a04e9ce8c4eed720ca813380f75f00f63782fc4fe008bdf95aa436d4860113a27026a00965350402614d415b65b413667e3345ec1f7374456b800cfed2947f93c4019484c11675ee0ed0a416b1ff0ec6760a2 0x100ab8ab43b3b2ea4641632910b042ea58e01010e5d0aa46c142b761a072fa9d2810dcb4280406b82af5ac3f46fe5bea74e93b042f9f00a8cae9ab052241ec17a3ea2ad00a88ae42a50ca011b932a0b8432804998700ea933049c41b87c5f6a20b86428040190c801864a93b041ccdec928072a26d06a23f26123537e37c5a0424061c0186e5aa5a87343a83f0c94e93b0505f753529da48bc79568d70d909b1401b16b65b47e75ee5e86be48781a88788a8ceb9350075b832a04ed90a006b35b17e426806523ab75c93b05fe950cad86f2ddb252c175e06b7cedc18018418802372b867c1bc123549f71dba4ec14fb599e5765826a01f8498cfe95f95d8186672a3e61a937e6ae5ac217e94801808d59898e18c91888906bd272265b832a04c95a4036d482010dca86804dded728ca815b2faa1a81402c0d94b1b36751b51ce8407bb57006181c90f80db1aa169802618d4123c3f35777b84f9648b8263b63162b1fd6fb0705091b16731b327437f0ae14026923b3f257656e060f9c88ef8684da9a996915e8183c7b736c608b47f861c8156f96e1abb2a3a52c11af6711b127237dea8f94b076ffa9e8101bd09948dd43ee57656a060e07e801d4c90175ba93a04372dd6011fc73156b1ad3370dcb658055b818366fa3b61793627af2252a6658432a0486690f0dbfec7a049a53a31dba52c1) (cond (Nat.blt j 11) 0x10a80ba964806590842417e420a84480be4388f2a476c7226b64aa6e66e80a114d8862d0b0d01ec4ce43fcbe0af0aac294e2a367f5795332ea863a90b053c8183b521630b045ddf8450bf27e11da5bfdacd29d8bdb8ea1b24ec107d0dca87804cf509c62007ac3340fa2f30a01747be75b864a042ec0190c8412b536c4622f5264217630a04ce5ed436dc86011b087a932a06df28ca812e906399891ae0aecaf93b04032c32b2f4063bdaf93d01ad9ca192a42c100b8642046ecfc002e991816e500964350450ba432805dcd0c6a42c124ab8fd1bb89952f9e893b003253242ee2ed07026000ba65605dc0ac5bc0ca0afc2f0ae41b4894dd81b81b00190c901201c7fa4842414620dad01844668752f002e8c80100c809a819d232832a282c9da078402e754a963a0612a58e813ff2240af1f900bf0b94db819819c9b5db9ba0adc2d0ac4cb9ed17c17b8019084c15e31c372d4a0122e08c88db8184d3df76222132e1a533c0036dd4a0100db7540578dcfc3721d6011b72f300af8bd4aab213a4ec106298a8c03b24cc12a02f77f6127061e462fd0a51ef1f1b5c963a06d5324ec11b207e842a91b048c86e93b04a983d88e4d00add92a90a67af2a33206e000b7644042dd0ca014c01d8c94154b763a04150c820138bf61d2a4ec127f72cb5c874a041e4343f1d0f4af0372cca015e83e8 0x7faa50e41768659432a04000feca5041845ac03796fa52257a060d8182e215430a053b47b003ae3763773e22828cbe12f83f0b80917c36d156a0706f2e686ca93a055acad837219601fea940905b00ea81fcbd21aa50e8147176316900ea01f4bc96881a5cd95981cfb2a5024136a01bc09f55c018240030800672007fb3a336c36b585a4d883bc1ac1a41a8182d07112b078063234201c8c98bb402a18d4172a72800ca8350403aa4d4100ea93706a53a8ec13611039419383a62b61fe401e807f537d3654058ccf03a419418c190182706b125072748b802590c4106b2ff2e6102ea4c6011ed712ada064d5c9cab72a18c2413a22b233d1fa301d803617f13793624bf2fc2eb06175e0e57c18018230672e0875a32b04eb0b13e33712006080e1e706d37a0ccec9146bc6d0025884c11b200cfcea8ec16e25930cac12a76f737d447d4cb0033d33c0fc146acdeca930907faa4c2413ae1f007d27cdcfea8a0403383782a81f05aefeca90904a32407a3a100db8cd8cdc4d0cb42e965157f8703d888c2ea582010096401042ea58a010602b536d00a940505352434df8aa92c0900a9305058864c2c10b86218045f8dbc9fc79d694bf80372a181ea9fc3b041c1b9cddea1b0cac12f9327feca93904032a0a96328042ea4ca0135bb803258d4100c99ed8cf8b84ac060ba96580659484241)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x450e321727b0760667232e77ad06aa86e32b04395ea03d003fb0d41a94fe3b04780f8c1c01ec1b803ed4253ee117fc3a42ed30a10fa36f621940b041e8b898eaa1b90ec12bd3757b926107126001089007e00a8645043d8dad3ac1e4cf07bdeecf806a8e16f1e11af621b6ca94a04f94923eec9430906a1b252c110f843abfaa18e412bf06d106df72bfa6c100f90fb8ae5fb47c46e9d87fa50c241843a90b051ac58c03f80ed3620707b20741851661a64e23331e63b71a10b286a932a05e8de94be03891b438c36d886014e8b6ca32a0403f43bc3bd0e933e06c7ae4be3667bc070066ddbb98d09a55902e0433633b064f878c6cc187e1b41cab828cac803bc06f864a32b050981958c874bc4ba0690ba9428041d908601ca86439050864c2c13b107d741f018e1b2a528100ed4fb1f6e64200e134c9ccf973a32e60c700ca86104181085a00ec8eccfa9b90b33c54ac0cd002194d816290ad0a906e5cb7a177fa85c43b072a790ec13aa00183e3e63af3ae3fa65b80733844ab01886b57c019a923b6260aa3280b85218042e8cbea53b0ec1768a85c32b04e993eca943904ff8423b2190e41018e1100e9c18373a83bf3fb0dca9680403b2a4815fd0a16b7006543304d32e1cc2c5d83fb21e014321b90ec1770207dc7e01d21b28ca81c86e32b0772bf8ec173700df8dfd7d81ebaa7d0ec1 0x418265be1f67f81f90018e306690d75e060ddb8ded58d418e95a906094f9cdc818711eb7fb06394e061a48c9dbc187f7e900a8545054b94b018a04c18f05bc7f67f87f45602772270649d0a43fadd6011f21f114794de47e0d954ecdeca807dcdcd59ddb28ca816badcfea7a04371d920100197e6018317af62f0638e19724ec1061a8791fd018be7681f700ca833042060d4dd50c959c046ab7ec86a04b87b23e4ec13ed0018b7065e0192448182b6b77a9629062f55f5fe4eed9e4fc99ed09018651bf7ef009865504183c225061c9ef0197500eda8104cd90c0182f3403b2a0c100feca407fb250e41a85c94b04186f98521090418be5aa1e27e47e652ea84c93b05dae0ca8175da84a0435d886010fed758075faa1a8100196a3fa10ca889c7a419684240608c18657af4697037fd6a977b5fb062bd5bdfaceb418371b17e11ad3611b94f30828c18b75a37bd5275231ab746e800dff1de97e818ae56e7ea060b8196777e587c00065a0fdc27fb6a77795f9062b55b5fa4eac18351af7bf062a419667b77b55e90af0d3fddd46ad0887b07f9dcc18213ee1b736700fdd0b819671233781ae0ad7be0aa15ed9ed17a02b803aa0d410ae4fd00a9322045e829c1fc7a57a8d9c3e0ba8faddc02886d4d0ca9438046e5f94042a3f30ff37460962418390257e7e020ba01842803ad7a004293f2) (cond (Nat.blt j 15) 0x1127ea8631907aa190641420326012d7b219064186ca43a04c8cff407c1811ed1e89061f8bfd7e9b6360cad981211224ee1270f810079f47a47920187d2fe5f9683f8cb844740f01214ed183dfaa188641ec86219043f849006d1dd1d92b9c14187a4206a81642fb2fd1fa0e0076431804d99aa50ac18755f70194754744ac68ca43e4327a46b061e0ff9a98588be4bec7e03c13a0f903f03c88d1d6e18a814293643650eb0fa120017611cd1c8bdd7c9372249b89b811b420f70e9583e83e53998e0d0f06be0019214a947247145b851b1afda8c7a002a5918100a65410402a5910100965410578c192324762b62d3ef0ba95380403aa5541eca954907faa552417a70e40f06a3121b294e81011a119c76b74626b52a3143bc3b92ec37218a010e46b200a2d1991956ec18fb5b715ad5181acdca4ba97946621862a41b04a80babb2a506410ea182f8572177f52d0dc86380401874626f17252e65e107621080418ac061f98997f1df0b9845b25b607632080418f5325410a04043e2e72f22ea2f1002064b0043c066060fdef58f418f15b108b942d1db40063a819ab065060f9ba9ef18f018f05b0060b0fb9ab90dc19a906291fb95061c08e541c19f5063e018b0062b88d401d485816838d1dc18a70730dc751806a17a52c175ca94a041d425801e937d37607200239f060e1ed98d818ea5aa 0x16762b4063d18f0b009641304029904415b2b7c964a0436dd0a010db74380509d8c6816b800a63150436d0ca01b4ca63a0400af0b05225ea419a82ada9819361dd88d6b6270065f8b8a1ea50e816ab002b42b9480e6680a96a400b8624042e08420182a941a042ea506014ad067fc19305e646e24372a0a014f643786a941a05ce8cfd4ae1868156322006586d729928164a941a042e1906016ac26433f3af2250094315059ec5b50fc00a10a20094215054b418bb068e58f51c4ce214a506c1a8c965a041927001f52e01f93c12e53e1ba8cf46988bc6d0cfd8e08f01e419d18818bc06013e3c18b04b300ca943049207119d4cd10e51b4d06506085ffcdbea1bb12c1ea9fc4b0529004b533afec9419041d9042014af6ea012c41d81dd2c93a4cd98c41c818018b54acca8621905b885f8cdc8d32a1906411ab4391354237f500ea943051ccd981a2771889190c46332b0fec96804ccc03b251c13347f642ea86c43b04006f4ab4aa0704e26418ae4e44346bc0ba961804cb98a41a8be86953a5395011ae7fb2a5241066eca9219045e86acc910f553b133f1ea4744f1001ad2981b129d2f8d00ea94505adc685442f344adfcc5ccca98941998a50c6815f62aa47b3f87ea062a0cac8a03fd3e0fd099019fd497e10e81d4c82013202bf32900a9413044a8010c40c173f0ff076310804412d)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x45b42e184201d7ec64a075fb2128106783fb184241842c61b04056557d12b5e7067949854b818210638c196706b8dfcd0a1aac19c1b29068cc19b30664fb3673f7fec9319060c6a42c1fe9310904aa99c0a854ae0c6810019f05601265780a938906af9988d994dd3a419ea06ca06062e80259514123d85a964a0599178018bc527065f81b224fd066f81a79061f93d02f2d7259281432610b049ec18c1f0057353c53b0a463d4ae3615322fc4af4242c2b42f9fdd4d90c48dc2ea50e0148de418a04aa1731cbe9d6d90e810b7014e15c14e58e938419e20087547052ac02a1d5414ae4e94b120fe53a8187c0b4062c0de0ffe16a50e811429d0ca442c152f3731bc014cd5adfd41f18d4ce54a92f15cc02e1d401064c8bc89d128819b2143062b0fee192a46c10a3254b0053022e87a964a05fac19776bf6f9015999d8c98ad002e191012b12af08052c0f10d5f81a67c964219053d08a400ef56152a5251f4feca91905ae590aa46c11bfb298e4153aecaf96b042e98ca010dca84804183e260003a14eedf29928100db744052594863a91b0528952e18e816b526f56df298e8127a0db7328050ae18681327610a06186a42c1002fd4c42f81894e5f00a94120556b200a9424059dddbd3802a4842010b7068c403fb25417ef6b12e500b942004e065809c0f5f6411f994949cd4aa0a2 0x7fa5042410be17b4740d5c05a0de8bb7c943a048064a4066277053552b841a04372996012f563c290dd8c18d8288606498017a5ec5ed5b617b0fe6b752935e8c2e9906010f73ba5ab53e0bc457d07f0eac1ec48de80025040c10b720ce4eac19270648c7b96b88efb2be52c13f53f1ea6f94b05da6df290e8137075ba92a055954b14aea468162e2ed42fb5ca43a0405ad062f90e40250c841004310004e881930016a57856a83c9aacc00a96340418ba060800258c8c12a55290c24340645a40608c1871128005ad6f9576a32a005a96f56956985acead5f02b402508441061f818b600b932004bd9fec9fd4b4032e4c4100ca933047f53c48a4d87faa4c64175b932a053e54d405b5068b858d6d859018600e76a04f12b306888e915d549c1a285be06c068062982bc19df376324322241801d0c341ae457b0aa6c62a406d881a6c532534461a54c93b042067f440c1839017d97c8edc89005b36e107d54ba93a04b881ec18f82b942c61969aa005b157913e06aed5901b4becbf56e4ce45193a4931dc45fca3cb48032a44c1842c91b041c019ef076179072572015d96b84ec1a8be0be8180187e0a7272060c9de94fc1bd252a27c67c3360db750804036dd481f9642190590a4c6c1b7c864a041c1da45dceec8f96b0568ffb244241b74c93b049caa1b246c1642c91b0435d0ca01) (cond (Nat.blt j 19) 0x173862b831a04072455619ac8063e0ba652805bd86226674069d01a660db652804196572106aec89d4a10c68165b843a0516ad001b731e7639301a2612a061d97fc5c1bd04b8fc99881b71068f81938126061d17b41a38064b17981a60064f83f9206888d8cf882b82bdea95a8ec01a9fe88a01930064cbb2be62c10d76428042cb5fb29a8156ad7ec86a0699324ec1a63c91b045f46a2610c4241f94310906df210e81ec8f94b0401bc1bd62f5f71606f95a13fd5ee06f6c4e832f33ee0be06370ad40250c4c15701b71a25ac7bc2601a45f13b62ec566018b46e86ec1b44e08b44f9bdcfed7b15fc3f418b1061b56f8cf8dec48458c43763ed6f53a3067d4ed525ab4e6843a91b07fa50c64137567d001b631b76291b862a06a1350fa5bb16022d5ed27a51f543f88a818ae33b065c0c804edbd15ed599f810d0026191415643f75e83b263100dcb76055e819667a84402dd90c16ef37d067bcbccebce3001d948410dc7528046b929c2e188201006420004010c81c10c8a49e9d7250e8156b167471019c99d99b9d6e10e81b6ca43a0459036d8ca0146d006a5d984fe94219059b401a71a832b20966c2dd6e10a81577006957dc6997e0187c7786048c3a16a44b87ed6ec9a3faa1924133fb2992410ea064f049db8159d4c9eb10807d8019085413e35b45675fd12c7a9007642406106a42c1 0x46941c2522d06f941bea50c2c506800b652205aecea9f0fb250c64107830e3407bb508ac1aff22c066a42c01aa9233019fc8b81a6c1b13d7f8196e06cc81c60842a90b04188192b06a9419a34371a0070808a0f00fec960437b8448a01afc2290ad0acfc9410905bbd473370006ac0182a069a018f4095f41c848d3e002286a306ec81a77065ac5d002dd504106ab818280699818f22803fb25014311aa6eb00ec94306dd7252c1543fb2de0106bd32d7a52c153b842a04372d4e01007fc1bb306ff81dd184e8c18f6007f868858418c1ba8068f41a39062b58d85958081bfd0764607333a2063d4006ba01ba91fe66f068f018ac6351644281a6063f08cc1a6e437069d819743f006fc57b87e4193e4c40098431043f9ea596a50e81069f019b41f806bb07e4197607d07c069d9b8088056a6352724001ae506e987ec1a39062a58c81aa106fb87d9fec3c97ac193b1614250629c18e5063e419b7230069ad0d01a73065c4f0eca86804af0441cc1c89ca8a2c19b206fa01afc06ba87d80150c0011f62720796bd62b841a04006b841ba21f66681f7632068d579c193706bec1bea1f20699c193b5f5063848b10c01841a7d6a1fea8549041a7e852910b051b83643a91b05c6bc3f406690197e069d0fa407f34e1628431a057b03acfc5c9803fb6f972176d0dcb6280419a80639834be0e90e8)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41b3a007654104ea51a88a4463f068945e15d0b2e66a61729ba52c15d6c83d45e8ca01a261f9c86e94b043a0cd8cc0056b12f72206ca0026d6bf6a76a81f055ea58c17ece8c19ed4e94ae06dd41b98f58c5884ff8906cc51dc1bdbed7dcc941a8600854310440c19b856954ca93a05bf41b2301a91a95af0fec3f8df58994c4494caccc4bc0e42853601aed5f51a109c19b11620fd53562522501a89ae9ae5a8de917d8df819e83a0636661067f019f222056b0ba6438045b95ecbb4cb8ca13803c43d32fa996813bf01add9fda807a17c81bff06c9402a5514162706ca17c98a019802a1940100a9650072994864165a963a057dc19be2645f4620064d928456ee2f808c9cc843ed2e50e5f987e18b859c006ca59e9ac41b6700a654504b90ff158419f062c7e4066a94943c94a97ebb218c641001932eca931907b2a442414337e01f2628161008e5aa88e06f1a6296ce465069dc197906e0c19f17692bb13a06f0b1fc9421904189cb1d8855f8190b1d9909819ee001b212376a8069d46e98627065dc1b0193506a9d1c01aaf066b51846a81c2a23206fa81bef64c463181d5042010b70b631be9ca9f7600675f673e42a06c5b86e04c800ecb6505f727dcfea6a0437194a01001afc2312326a3069c06d53622065c819dab01bbb06a80197417d063f0193006a891ac1aaa066a01ab843c 0x4ae402ac6fd06bd81caa06dc99f01c6822f0ae2231ad4b8443066a81976064e9fa019ec07767a6e30e14e1ec94109041a3b068d41a377b506cad281dfd9ac1cc1e11fcac41e5ee406e46fc3c1b70071988b46acf881ae8099e01a3e068d96b56f8006dccaa5b8dbecd3bc06dbc1c650ab3bf0729d9e59b59e08dc19f3381ae74fd4fe00ea865041ca87221f374ba93a05cb52ccefc9d418fd00ba956041b64066d9ff8590c0feca5805becf8dbc880b8631807a98c424154ca63a041b3a00dc6540773fa96816e9a54e93b0419e7001abc5b006799aa4bd4d94d9006b706d9c9f5ae1bbc206d8c1c392202ff071ed9b41ba534ecd0b819e913112d63966b4af0659d9841abb6312395a956456943b009f1bb9addad81b62070e07fcbf81f81c7a66c071f01b3206e90ec84067a04b19a819ac065999818c158c4dc1d0c42015abca8743905abc181ca1133201ad01b3f070d4dc440818579138402786e96ea6b23b006cf81c341fb1797a84f306cf0b6660689803259141068ad157a0688cdbc20794a3071d599deccbb136ac1086a20fc33e2ee2fd01ba1ac41b3c070c87e5e993c41b3a06b801af60fea848041a251306632002736af06ce81c301f72f6076222ec94219045d0212e5a36ff6a81d9001b3c6ac6e46e306ce01c2e1f57a24ed3a87ae620067c93b92c9a8d8d81b361731e9074) (cond (Nat.blt j 23) 0x172473b4f5281b270623ff677069a5e76f06c8c196b72006cdc1a2b06df419b1421072959fc1877181caf2664a75ec46f17e1b1069f51c14f819f55b7ec93109056be9d324ec13fa6a873d42573406a06406574ca63a04371d0a017222f1068b51f407366ff2e30968c56715246f54bf06c89da97e17c01a704e4110884f0cdccec06fd7352e311a9d876906bf419ab3f9365061fcb85acd9dc02e12e20700b3061f97b5ac802e0081aff59d9c1afb0658dbe0cd81bc2c8d8ca98006ea8afd576606be819626f706ca9ad4aa4196806891fc0d887854841b9fb073c61382266ed4ec0fec868056c58adbf1ba9ce41b2106dbd6a9db2a5281062892e819a2335068a12f92b0beadb72128106dbfb2108641001ba52ba06c9419636b0067fca906f104fc76106bd4193d6f233d069875c94b0497ea77e4761038430bc22037c5a54e4fea843904197d4b44ba4b900a8457324335aa072b51e402b706e84ad8c06bc419396ee2a03390654f87e76ac067ec193706ed418ed070805249ac473176ba92a050c56a001d94801476001b7e2b36a9067e09f41b6457f475065e18812d1df000b50ed06bdd5f9bd1ee40069881a3c068f81b324a777600ea845053841a396e24ab11294032a10c1082c83cc1af46f301ab99c1685ed5ca55e8006c981a2447c0b563076e3706325794ba76ca43a05de41aef 0x1067c98c48f06a52f818f053001cdcbf5ce0bf15942141cb006cd5cb93dc1cae06f841b37072fcf4354ae5e85f84a31e51e606ac5291d906e10c0187f4a80b006995a841bb34a74744ad5760d2c17d1fd407367372fb101b3472d072b41be006cd8e4344ad0fe0c18365e75f74a222c1e41e506ac128dea1cc4ef88c5d8c6dc187e4a70af6a006ec92992b15d50aea4681063ad2b92c49adfcc9a807353b95e93bc2bf72f00be1cd0b06e065edcc09068f430fb33206cf5790181cf9cf01833ecfea8a04edc02422e00609c18337a112d6634b801cc0bd5da1cc4bd86068e81ac19be210b1ae9a901a76081cb206ce9785ab1cedaac183006988bd018b86aa6e601d9cbd5cbcbd14d5c981b33068e41a8021d5141068d8197672b19db89dd494dd94d5a9801d909810a14ed46e5e51b946fcbea87a04bb41919f01ab46ff6f9064912fd3d82e45a97982918b8072b06eedd8cbc5cb019819b90d0a5b997e09b97d14a50c5924842811a506a91c853a8bb9a89881cd54e06ac1b345e24230f243e068e007297612ee06442542777506ca41971726419f41b2d069bc606fec3c41cab06ccda94187d3283164ad7321b71ba00fec830558c032a18c100fca840403fb29c101c90ba9cf0b52a6fb77006fa0192006c91f4224f609d909b47ad4ac74e44655bc5ed062b1bdc1a7e068c90e007232e8))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x14418ea3a6301cf6063b07201bbe29f90183e06ed01b72241aae065f9984657772e2b1101b7a3b547c081c2e2f6063b81b7c2fb4283b36fa0b462001ebd006adc1abd06eddbafaa150641376067902c81bb433906ac8ce0031eb49063a477e106ec41aab0c1cf310506eec206ad41bb57f906aec1bb96e97b50678d2d848c02cce943deb067e006db8197a2018e806ec01aaa007532605ca4ab01cf100985470402610cc106edc18370096433058e5bb0bb81cf20fe66a2f34201b76f25f801dbca31e9c36a0665061c5c88a9d9e5b8c1ab50708c01d4c80100b201ce406ebc1b6d7b9063f59ac19352395af005071d00101ca600406fc8018cbc9d0021cc401c1975006065e001419bd004067e000c19ff00206b80077932676276142f4b843d6423fe228062ccbc0aa9aadad41b6b622063fd7941aa776c065d55f4afdcf0fa018b52ff4a47b501d85d81838b53208f957d50a0bad28dceded0edc073f324294c4d072d81be906cfc1cb85d0f52d8183f11cb909d7dd289dfdea5ecd7c18812ac3fb216012341ed06ae12adec1ce5e903aa1729d281062952b82d9a9c1bb94ad4b34b60ea01cedcf4c85cf0a06cf0183c3a41c1cb506ce9ccd3f02ea5d60106df41a7d0738c1b3f56900feca6045e0196411de9df1aa97c91f1491c9c1bba5bb7a447db5c873a040372a10176d069b9ef819ae 0x17f457c001b019c1bdfa5fa0dd81bb10608deb1fdc1d2806fcc1961065e57cc1d2a06ebdea15c418b17fd074e41bb506594197d85ca73a04a812fd4d19e538050737fa4f34370c7194b03fb2d2015297f1001a81901a5f981c3e06c06d373074d81bb206eb818ae065e89f94c8a9c18207a97f4065883729ce017e0074981bab7a456d063d4193d26f061b49f8182f2e2070b432ab5297ed5270018819c1a9f91f8cdc41d3406ec01bac062b0197827c4bb4bc67553006581ff9e9dfc81baa7a3064f05d10d14994a2d329ce8108186b27c2e000dbc1b242384bc2bf7b700a7437041867004068b800de0095437040060526081c7716d381baf2dec018a52766665807def01894955d8d1c206e90af018a4275070e15065c19b49d007bb7a3781815d4c1818a56f709cd8aedab41ae9070dd601e8d93687ba7b9741801841d2045206fa018f65742d6c15c8543200b8632041d3200b943004372d0e0106285bcc5a9c85ca5ca0df4537c52006eedea928c1ab511ec8d7207351622b80618506680ff26f065b5784bf46f989c077f116b01ced06e89fb81b7e7a9063d036d94e01063c41ba70db753804187812a01df0d85ecc1c2b59ec96a55adf9c1bb706dec1d2a06ac41cf9063bc594906f85cc41861fea841904accb6635791bc0085413041bb706df41ab5069fc4c45d003d8070a0cf937b0) (cond (Nat.blt j 27) 0x41c3b5b0066b41b67066dd88d79418351bd2f92665b51b8234102d90420101fd01ca33b80ae060acee41bdaf01afd5f26215e35eb5b93285c3062bdff81bfd1bb5a1116cc6d818f51ba76677d7a95b46e4cb6e94b0488007f23b60689d7fd784906fd42075d41c675b2065d56cc8bc3fc4916e049405e0063a05f95f96c0006b7f0071fc18273b53b45fd0096437048069e092c1b6828d57000b4322058b802d8c981071d82d8842013c1c35101da10f90718c02610841228081c36070801bee06bd01abe069e99ec6f86c83e4006085095891dac1b23001c783ad0a60a306080eb829001950dc100b64310402d94d41626071bc900b643304be4036d910100b8646055916c9fdc1cbd00eca8104187d060c4032a19811ed5665642b97eb06fa8b806a0afd68068c69d399dd9dd14ad0c6816a24fecbea85a040078101e5cd4aa1dc5a800081cc1ac0081d39001d41bba062e8567b08aac1b34001bc1d1ee41d4df81dc1bb9241c6d73006484472306bcc196f062e54947060aded1ffc182552652a070d54c83729d2017eb2ee87ca63a04bb13e8187543e7e4001c81ccdf01d01d46074f81bba06ed81932377670074bc1bb47ad576063f81c287f617e7f82ba66e4f85a07a3060813e5faedf218e816b74b6568527630a040071378074b01bb17aa57306ecc196352f075cd4b4032d514117a 0x41a01cbd072dc1a4bf41dc1b3b7291c18731fb3646250609025b906c9c1c7f070dca067e41ae32f222776c16200186a0786243752e22ad5f21f55387e698543190402d50cc11c1cb22ef00ecb55045df153a4ec1175072b003f206cd41ca7381862076bc1c376be579072e4183406cdcaf15e9d72192814b406bf83fb1d6015fd0b4310805fecba56a31d3a4ec13fb12b001cb8061803a0fb5bc589c50064322057fc1adea41c216fd068b43076ac1da9071f41c31060b92bd7e5fe02070ac4d819ab26500183e0e10e20a206d3ec7f76ef0618019287204f916f234066b9bddef000ba3eb0e0060f4285bb8706aa47b418fd5b35f75e57f61ec1b37bb0649dbfdebc8cdbd800b93e90e20690a006cb8606aa01b76066f01b7a062b03fa90e01071a4700eca420437290e014a94a85f36fb43e1360768c6bc00b506084183707c065060e02ed300dc984041aa362d45ba05fcd06dbc1b7106dd418a7071956e88060fc2076e9ea558019211ad01ffc1cae3e306307a0bc06db81b74071916e559c032a104106dbc18a75fc068fd8ad7b455beb6c843a0422ec070e8186c06ce08e00060cc26ef63d077c419e906c85dbc07cefc2e01d9fec1818a17a81b6c062901b700718158d96e10a815ba06ce43002cc1c226b90608c18f801fe1c073782c82d42d8021d4dc106cb00329914106d941b6b)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x100b8432056ee10a4c6c1842910b041be6065b01b3606ff81824631b62c91b041aff00b6420041c722f40048c2d01cfd24cbc1973064bc1cf9077bedf25968123422f0048c48039c1c79430431062881b41aef06d8c18a000ca876040329d941062bc19e3163064e50a81cb5071fc1c6d0ba65080498c1b6606dc81a6206db85f01bf67fe1a0a62c91b05d6e98a81003e82f8494384186612012342a061f42b10ac1e114819c1ae9401bb106b9c400b643205d57a63c07467206d07522c064f17c819665ad6242277ee2a1ecb431905fe5cd000be0a94270618c3f81877181bae078b01cf80086531041ae1073accac1b690a506b8c1d01d3c06bac866f1c18a1229289c8dc82841c691179c1c65c7ea86a05ea01af059881fd1d72a12811ed003f01876b4c863a041abf3a05e1071ccbb4ae0cf97f488158f2d3a4ec1074a8bedbb8042007195bb0186606d941cc1c7100ffc1ae406dd81d357300c1dbc071981c646eb5a67a4061841b642e90b74208041b254e1071bd5c9bad8acbe0182a00ff8187006b884b0fe4186d061e0880da58a8182908ded6f01c6e2e82b37303ba5f82f753e6ea0749800f30f25bd06cac1ca3070ec1ae722b5786ef077c96f800af0f607398186e061b4ff01f4fec3c82c8032e510100cba9104186954d06e06af81bc1c41bae07000cb6440419d9d15a01864 0x45066d045819b053b5f728182606cf01db0076ec1eded019386302bb762094b018352265f3063a8fc56c8ca53acdb40275fec8439041cb6062d401661270638d3066b54e01bfd07095dd088de954a42d09cc04701650638818aa1660f1168126481e6e074d81860078b09c94a01831381d221019ac1418337fe060f4dd41825074d01bf0350a03b8ce94320907217a52c10059c48c1d33078a41da9076d01d06072ac8d41b37473060ed9841bf9005981d36161062f85884881d32078a09b9490e2837210a01065a41cfd1fb0769c1db20727ab0669c18e15325a9062e00372a5414e1098a18a87f19f01bf6011a43fc4f818bb46813f16106694182c074b42d81e67060e41d71076940372e14106eb0deccc4025908c137576a85ca64a041b662be06fe837214a01621060ce14aa46c11fc324063e01cfe004f41d2d4634620e213913b062d41d29077fc9953ec1e61060cc1d6b1f3141d7f076a81a9e8c3721d201078f9794c06df81ce200a8745040372158106fc01cf8672060b81b2a071f949d88018b65fe57e062b52dc6fc1a307fc2245e472c33900f080302010f04d44dc4c82f8416a7ef06dfc1c71069f57cc193f00b742204400cb745056f98d4196f004a41d2443a4390b9130132076078e81e381ea075881d20168060a81df643523c666061959917c03d8193c078d002e10881) (cond (Nat.blt j 31) 0x107bf8e8cc16c065b8cadfece01fd82e10c6010b55bf6a6071bd0801ae706c9c1e800b1076b02dc1882b0206706506b81fd01e4ffc1b2601d06d0084320041df00af075882d530a30e6079801e6b07a061901e55ec18e5662eca854907b2a10e41eca8319041da959bf41d41e25338528310a041b001b51f21a023e006d05f49b401b32b9007c5af401eb0669c017b060f001e917a87c965a04017823e0079a9f259281001966068b001e8068b401e71730629001e6068b40171068c001e5069cc01e516f060c8016e06abc016d060f401e342600788cc404e81e166c0139cec4016806d9c01b917c4ff005981bad005e86dfb250ca41005e0ca801771b42b2012fcce004be1b226d012f488c04bc06ffc04bb3a4012e81bff006b41c24005bc1c65005b81c66004d81c67006a47bc016b062c8006499edc006490ba00064901876001922062bc0064899b8006484186b012b92a404ad061f4017f3f2006942c80064b003721d81001cf007a004a00321d5410018f65f40018f60619c017627e0048c021d50c1001d6a37c001d69061d00075a1adc013100965370401317ee004c003250d41003dc026108c1005c05ac3dc5a47060a019b6601db2076f41f5ed8308ef13b418375b4063b0016a47412b0f60639d1d45ac19b1060e4bb4af4f068c58cc18656357a0005b91cc5a43d45b018e6 (cond (Nat.blt j 32) 0x56076a17069d829c00c3b000c2e00082e001491c40ac07f1200e80b3076d82a038c1cfa070078a81e6e064d215324ec10ac0b03f9060c42dc1ec01cd981fc1f2006e078a800c39c00838c0101a400c2e80081ee6004802003f02841df1301a0233f0780698c18280a30a20cf003f83ec2801df02c19c19bc07aad7d0193b2b8181c2e0a20750f60a9a7c864a041f41cef00ec865042336064c8182c0779019b406e6e00a16e1274001fc1982d41df7076a41e610649cfde95318ec10a3072a818240aa06e006066dd7bc03b2a1811270af07a9429c2075d03101fc1a603320a407cd01c760aa001956a818610a45c0066d01ea3076e81d7206ff8192208cc01d82ec1d01aee0608829c1fc1b340019322a5060941d419ad06bc41de3003d02a41d740e306c1c1de4076c81a68069982ec1f020768850780730a7064fd7a8187e060901d49d819ac7327fd064003cc1e6d0ea0e2181a6572b076c41ec1801882a03c01d49b41e780a7061c418568d7e02881d83063c819a766fb7ca84a044b169dadc580df85881901c7800cc4fe81d73065c80077802dc1c01dae078069901d7e075b01d09dccc09f1fe5db2a1281002f5b0ee079a01e730a2061b02dc7067c02a820a15a3063b59a9c800075a41d7b076c43b418c385a067101881c396e7081fc1c6b076ec19a52f36a6001db00086421041d67 0x400837028000cd44ca40146083101ec0182f80183a4018f060fc0181e390060a2007247bc01828c0141f40101f400c1ef600324192d0023818ac0041c53019ea065fd6881c0187a))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v581 : CC8.value h 581 = h 2 4 5 := CC8.value_turn h 2 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1694 : CC8.value h 1694 = h 6 9 14 := CC8.value_turn h 6 9 14
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1694]
      cases h 6 9 14 <;> cases h 2 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v581]
      cases h 6 9 14 <;> cases h 2 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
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
