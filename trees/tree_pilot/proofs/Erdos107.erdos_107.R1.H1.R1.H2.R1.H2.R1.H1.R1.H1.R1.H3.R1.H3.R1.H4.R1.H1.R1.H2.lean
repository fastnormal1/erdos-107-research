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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,true)],[(581,true)],[(2219,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100edc7704000000bf0403b6ddc101f00ec97304013400cb87404013200cb8700401300ad00ba8730400b300c987304007c00ed96304007a00ec9630400b000ba9630400a300ba8630404403e6194100f07200e9865040340326194100b00c98630402429002e6194100900f97650401c1a003a5d94100500c97650400a707900987650400a5077009876304006d00ba8530400ee00b87560400ec00b875204006f009875704006d009875504007e00b765404007c00b765204007a00b765004007800a765404007600a765004007400876500405c02ea114101500ba8430400b600b8742040640261d14100000037c100e96440405c02e5918100180021d91c101e008764504070021d90c101f007654604000000ff0402ea0cc10000000fc100a983404007f00b8732040000001f040261cd410000001bc100b963604028021d8dc100d00765340402c01d94c81001c402e1c88100000003c100876250401001d949810000000bc100765220405002d5090101200b5422040400295090100e00a54220403001d5090100a007542004020019508010060054325040100150c8010000003bc100542120405c024c84c101500732130404c018c84c101100632110403c014c84c100d00532110402c010c85410090043213040000009f0402e1c0810040032105040000008f0400c840c1 0x1008b832dd9601008b0369d9601008a8329d9601009c032e1d201006f83fa59201009b032e1ce01004ec2a1d4e01008802dd94e01007f829d94e01007902a610e01009882e1d0e01004c42a1d0e01004802a590e01004b42a1d4a01007c835d94a01007c031d94a01007b82dd94a01007b029d94a01008c82e1d0a01004842a1d0a01007ec37150a01007e436d50a01007dc32d50a01007d42e950a01007cc2e550a01007c42a550a01007bc2e150a01007b42a150a01007ac2dd50a01007a429d50a010079c21d50a01007946c01d950a01007d82e1cca01003942a1cca01006a81d94ca01002c82a590601006981d94c601002f42a1c8601006881d948601006d42d508601006cc29508601006c421508601006bc1d508601002c42a1d0201005d81d948201006a4295082010069c1d508201005c01d9442010068c15084201001e803fb7141001e003fb7041001e403fb6c41001dc03b72c41001c803b7294100c00fed950402803fb644100e00ecb970403003b2e48101f00dcb92040081d400d20024c06c19803b6e1410026c00c90025005818403b6e0c101400dcb87040480372e081003bc03aea041003b4032ea041001b403b66181001ac03b66041001a403b261810019c03b26041001ac03ae6101001a4000033c100db9840400e100ea984040098002f82ec02ea610100000017c1) (cond (Nat.blt j 3) 0x100ebc99f6e4c864100eb7260c864100eaccae61cc864100ea7b18c864100e9fe58c864100e97258c864100e8caae618c864100e86614c864100dfe594c864100df7f90c864100deff10c864100de7b10c864100ddfad0c864100dd7290c864100dcfe50c864100dc7a50c864100dbf250c864100db7210c864100dae610c864100da65d0c864100d9e1d0c864100d97190c864100d8e590c864100d86190c864100bb4aff261d8241007d4887b6e50241007ffb6d9024100b9cae661d90241007efb6d5024100ad661d50241004df25950241004d48e661950241007c3b724c241007947c7b6e4c241008cf2618c24100adcaa661d8c24100a9e61d0c241008b66190c24100ac4a8e61d88241008a6619482410089e61908241006d76e4c8241006f3b7244241006c46f7b6e44241007ff2618424100a8c9d661d84241005c3b6504241009c661d04241007de61904241009b661cc4241007ce618c4241009a661c84241007be6188424100b97f8c8424100b8fb0c8424100b87e4c8424100affa4c8424100af724c8424100aee60c8424100ae65cc8424100adf18c8424100ad658c8424100aced4c8424100ac7d0c8424100abf10c8424100ab650c8424100aadd0c8424100aa590c84241006843fa6160100a8032e1d601007b83fa59601008d03f5d9601008c8371d9601008c036dd9601 0x1012ecc85042c10119d0e7f261da4100de3fb72524100db4de7fb6e524100db0ddffb6e1241010fffa1d9241010f50bfe61d9241010ed0b7261d924100db3b725524100dabb721524100d80dafb6e1524100da7b6dd52410108fe61d524101087261d524100a8cd8fb6d9524100a872e995241009ffb2195241009f4e87e6195241009ecdff261952410108cfd7e61d8e4101084fcf261d8e4100ccbb7250e4100c9cccfb6e50e4100cbbb7210e4100c90cbfb6e10e4100fa7261d0e4100cafb6d90e4100db7e6190e4100daf26190e4100fbcf8661d90e4100afbb6150e4100ef661d50e41008ffe5950e41008f725950e41008eccfe61950e4100f8ced7261d8a4100bb0bdfb6e14a4100ec7e61d4a4100b9cbcfb6e50a4100eeceb661d90a4100ee4eaf261d864100babb725064100afcbafb6e5064100b9bb721064100af0b9fb6e1064100ca72619064100eb4dfe61d9064100b87b6d5064100dee61d50641007f4c866195064100abcaefb6e4c64100acf2ea4c64100bef2618c64100dfcdc661d8c64100bde6194c64100db661d0c64100bce6190c641007b65950c64100aa3b724864100bb72618864100dc4d8e61d8864100d8661d4864100b9e6194864100a87b6d0864100cee61d0864100b866190864100edffa4c864100ed48cbb64c864100ecfb24c864100ec7724c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x5d6e60e81017aa96e1ce81017a152e1ce81015ba9ee58e81015b152e58e81014fea2e50e8100fa5952a4ec10158e1d660ec1013a619260ec1014fe1d658ec1015ad4f61da50ec1014ee1d650ec10138619650ec1012fe19250ec1010e6e390ca81014aeea310ac1016b296e1ca81016a94ee1ca81014ed4b61da50ac1014ae1d650ac1012c619650ac1014d549e1da4cac1014961d64cac1012ae1964cac1014861d24cac10129e1924cac1013f61e50ca810128e1a50ca810149e1db246c1015dd4cae46c1015d4cadd8681015cccadd0681015c4cad90681015bccad50681015b4ca9d8681015accaa10681015a4ca9906810159cca950681011b6192586c1013c538e1da506c1011a6196506c10119e192506c10119618e506c1012ee1ca506c10118618a506c1014de0ca506c1014d5cca506c1014cd8ca506c1014c54ca506c1012f52be1da4c6c1010d61924c6c1012ae1ca4c6c1010c618a4c6c10149d0ca486c1014950c9d86c1012d948cc9d9468101484c9d90681013fcc9d50681013f54c9906c1013ed0c9906c10129d1e61da502c100ffe18e502c100ff6186502c1013ccc86502c1011fd1c61da4c2c100fde1924c2c100fd61864c2c1011e51ae1da442c100fc6192442c100fbe18e442c1011961ca442c10118e1e4c428101384c85d82c1012fcc85902c1012f4c85502c1 0x1cbe965a04066edae965a0405e5dbe865a04057ba7d965a0406b0bac765a0405fba7b985a04067ca7b965a0406aaa7b765a0405addb9fe4b0405abdb9fc4b0405aa5b5db8ec4b04056ed86ec4b0405aedc8e94b0405a45afdb8e94b0405aadc7e94b0405abdb7e94b0405a6dc6e94b0405a7db6e94b04066f876e94b0405a0dc5e94b0405a1db5e94b0404bfc65e94b0405b357ddbe984a0405bbcbe974a040620579dbe964a0405fecbe964a0405fcdae964a0405fac9e964a0405f8c8e964a0404af65dba4a040621ba8c94b040635876c94b0404a9b65c94b0404a7a65c94b0404a5865c94b0405ff987c64b0404a165cb84a04047fa65b94b040579a5b984a04057775b984a040670a5b874a0405f6a7b964a0405f475b964a04052da9b764a0405e875a984a0405f95eb876984b04046d571865984b04046b56f865974b0404fd529db9ec3b0404fc527db8ec3b040522dc8e93b0404f8523db8e93b0404fedc7e93b0404ffdb7e93b0404fddb6e93b0405e5876e93b0404f9db4e93b0404f4dc9e43b0404f2dc8e43b0404e84f3db8e43b0405784f1dbe963a040576c9e963a0404eddbe943a0404a9a8e943a0404beb8d943a04057bba8c93b0405a1987c93b040527986c93b0405ab876c93b04057b987c63b040571ba8c43b040577987c43b04056da84b93b0404f3a5b983a0404f1) (cond (Nat.blt j 7) 0x6eb25968146e9f256c15b05fa47c3be44980ea924eeb250a814d462f556fe9421905aec2e165d86400bd0fd875806eb21d68100fdc840403721cc1001ad5c16803f6e96010fdcba8043d02b803f71d0156f0fdcb78043f6e9e013dafc3f725a01ba7c96b05c9d6857ad1b4ebc29d4ca0123037ab75c94b06e97252c10feb758043f6dd60100a5434042950ca016a70a40a5320806590c8241472d76e94b042dd90e01001ec3fb25a010fec988052acd9ccf69ee196810a7540804067267eedbfc9b040670dbfec9a04066f67aedbf98b04072cebaf98b04066bdbfec8a0406aaecfe98a0406a8dcfe98a0406a6665dbfe98a0406a466bdcbe98b0406a272066cdbae98b0406a06fecbae98b04063d668dbec98a040666edbf97b0406a4661dcbe97b0406a263fdcae97b04063ddcae87b04063bdceba7a04063cdbec97a04063adbec87a040638edbf96b040720e87f96b0406bba7fe96a0406b962fdcbe96b0406b762ddcae96b0406b5cbae96b0406b3629dc8e96b040098f006b05fe629db8e96b0406ae624dc7e96b0406ac625db7e96b0406aacb7e96b0406a8da7e96b0406a66e95bad87e96b0406a46e7c87e96b0405fbdbec96a0405f9dbec86a0405f7db7e95b0405f5dbec85a0406295f3dbe985a040631cbe975a0405efdbe875a0405eddbec65a0406725ebdbe965a040670 (cond (Nat.blt j 8) 0x54993a8c9829d4860175b632a05d6e10a8175b432a0454ee5e60f76eaa7dc86a053afb210864129db72128101ca32e3a4ec175b832a072dba4ec1cb4e93b0578a9f72da8176dcb4a05b8029d90a014e1008904e06c9ec296dd92810b74328043f2d960143556fcb6e94b042d90c2010026be20012d00fdcb40439439c18d46205fc0650641a60a27ef7b843a5c7d04b94983f7196016335c6acbb43190ca017d0b88c031d90a010cb8328052d16c9ac800e466f12700fdba4041f81a0385799f79df81810d0f901853a99d0ac8ff064fa3c29c8285303f729e01229f2e1a813fe630658432a0406b60e912a5f0019a448595e177969b3bf713959bcab4fdd0bd7c5eb45ecc4fb282883150ca01a75b94b06972e12811a40fda75804037294010fdca58043fb696010e11225e8003e514275e97a5405cc44f30c1d50ca01003dcf4255e77a3385c432e10e014f005432080432e18e014b65b475cb84a043fb1d6010fdc758043cc31d8ca0109bd005b3d75e94b043f5d4a012adfe93209075dba4ec1018c83a832e196015a97610cb864804021950413a50cb8538052a98d09c832e14a013f300e943507fa50c641471054310804a93fa4c4241637852931b04007c6e05c3f6e9a01483f6e92010fdba2805344490e902f802a59581457dd5fc9399cc03fb250100fdc9405bbcdceeb259281 0x4599f00a7324041882843e9cca01a7fdb5a049c4cad5028172b541a04372cca010a72108072fa50e8167c0068078818ff1377274c18611620621e72612656ed6bb38029948412c298842014158d0edd8a810fdb438049bc9ad7855956e45902a190e015244762624263b252b641a045f84e070670702f92211f70715afe86f94b055801c773fa1e810dc752805d75c843a05d231019c99c1189ae0bd18b03f6cca013a90018b310a995800063c4021d51c153833e53e66ca5b742a042948420101de05b86c1bd43d1c27b31bc51bc8ac4a5247127f00b75430418280fdb738056a48dc1870a7b843a05d6e10e8100b8434043f6d4e015650a732080449402e14c01985320904076e1641a61a776f0ea489c402a195816e64642200fe0fa582bc49c2d50ca010610a7508b4188f56700b852204d00b8652041cc3f6d96012240b64328053ed29528c3801bc5897ec69541200fe00b87500567f800ecb870721ba52c10dc8658044d0206552b0bd33d0be6c052b631a05a6405280ba33a652931b057005e1cf5cfc4d5f908803f6d4a0107200eb943043b81e01e83a898803aa50c10a943280402610dc1a5b864a047b003f72dc100fdcb505fd0026194c10f500ec943061d7252c10ea2310fec878043fb2ea01cb5e94b0570e900fdb74058b4467500b652205200cb6550400b843280402190dc1)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4066f53d4b542f3ef7bb217630a0404fd226569066a02e50ca011662fa50c424176f2d4990c681216430a043fffa50c241ec9430904ffc7d8bf4198023d006421205f9c1d9086010a86218050954c45e29dae52c16e00a7621804fdc01f5061d88e0b00e98460418e51ab1850e65e3008642304ff019727e084e432a05aec03a50dc1008c9edc6d19e58d41d801ef2312321751418e000964230559cbec2b1dc53bd5a46a46945d54fc6e9dd54e42c86c08d43fded5eaffa5082411876f21e71b75ac5ce23c583fb216014401eb7f522d22e1a61711a21720be0b92f80a976e4ec7419370a877c0065431054ed4c42ac6d83f42b1dc54d42b86b08c43ec2dd90a017b07a65325908241642931b07e59086411b039330036d51012662625a41fb18e24a854e93b04cd48ef73fa16810b76318048c5cdd9fcc54c863a04884044290c4201576a4b763a0401858215324ec11b6233188ac000b543304932d5712c313d3651b4100063dc863857024a328ec93109044ecd8c6c83721d601006d9d844f4025951416ea2a823613f0fdb42805cac182d42b761a0552dd8e8113e42b6315690ab42b630a05098c42810bb133007c5ee46bdfcc7c84d41f4af04e1cb803a5514106c73126b1691650a23c187100a87500402e9d44123b239178a75b84b048805d0026151416215390fdb7280418225e6432 0x1093c5384fdd2bc4a4057627f47b250424127437b0e4009e4aec8d019344664019f26a01341322fa6246a27b67b40a8653804afd9844b43c1ced94a81a7b652a0419a81300f00f52cab938cc009d4add1808c07ec1d8c82013418001d8c8812ba2350eb13706694192e460280194c84112e0a86528069ae14e81a7b853a05b997f80298c8810e800a7326054e0c95042812a40ebfe94109052e002ad7fb228439236001d41fdf0c7a41e51d10d10f120b7632804380abc02a926722207d07306d066cdfe1d1b31b67c4ec18681ed1fe1a570d1f2e4c82411be5bfa65b93b048fc6a83f6996011ab0c5cde1695a9864c93b0499d8e000094320056e80250c8815a753b06a0a643280498deb8ba6dc84a058cd7d4fa4d0a8136758432a0589058d5e83be96e10a8101f989f49f904521a74c6e14f10f01d8842013056a55bb5734eb4a946542500b86240402e1c8010b76308042bc9f8023653123a57d4371f11ed585ec181e9429d8ca015ec110e03e47dc9f296dd8a810e6586d7b250c64122d33407d0029d48201132526310a05244022f2717ba17b1c6b14c07a819c4f892764205ec1f10a75681b10f3065845d10c8029d49010fa7528042b09952a86c0026e22c1e7480190c8010a86328045d82a190a01e94210905bc508c516d1c1801d90ca0126e6aa1e9215430a05d6e50a81126) (cond (Nat.blt j 12) 0x12bc0659596334c2dd902011233c4507915bac865a04186100dba5404032b061cd562f1207eb2e6066bc6a4372d9601061c0b8cba4372e9201307dc18ad0628c606890183f060f4372d0a01360368cbe875a04ee65d50c6416302f90fd124dbfe85a049943fc0061b0e6282e31c7c8187e062a01a210f91302dd819e0372d4a01421630b044c05c46a14add86811e9537261015d9ab1ce1cd8187a061e2952e4ec11c372e960110be4006194762132132300db754043fb2d6011b1060bed7219281274b54c93b04795ab52fc02b52f706180be09c03842b48c96d8306d0065433058957eca803b0183b2fb5ff27617800accbd4183e2f60bf0ab2305b40e926e6ea400299504110299042010a54108058e58fc3a09f0bdc183727263d1740018b92af060e818ba2f12f20e50bb0a722c5b06e6308dc1a2e00eb94705afc4cd9e402e9084100a5426058204f9ac499c3f6e8e01764104e1099ab94809d418522a5bac943a0437218e011a23b016e489d4be14d03cc99d1d802a82eb060cc019504c14dab05196c0988721380f16b7ee269527641a04bb4c4b94eb00ba1aa83115c9de15b9cf9081bc84c92f002a42e741aa402e18c810fdb638056ac8f69ee18e8100b86340489c02e95041091b07595a9dd1bc04e002e127e2e02356a3a5b863a041964161188fcb906b98994a0988c9904281 0x10fecb78048e9f28b56c24036e99010dba628041cc36d90a0100a86220402a1940108189116112a49cc4af8afd4f55856ec18f512313700df44cc4d466f87beb64c93b04af1cbc68d4fd6e418f312113500decce419ac06a94a944bd70dba7280402a1c881562684bcdf9988b13113f007642407b2190e416f27b80086433072e990e412b575a642a0436dd4a012f0b75c84b06df21968113b250864166917752d2018e75ad1290f500193236f6744d99003250d411310fac94e93b07253f8ec100dc98605bf8aad4b0ab04063882e4029949011236351ab0dc862805698036812852b0752108047b04a1fa04bb21b8cac100197ccba754904afcb8018712310ee4ef66921ae6ddb24ec11f76f60f052400d8cd88c801a6c0628419b306c2f0065e4bd8dbc193b2fc0679c5d079018a90608c5a80321d481487802bc36e9d6012fc4ccf89c1261000ecb7104e26c1bc10d90d981941987d8a06730ae9c883a53a2ddba4ec1633274b76c94b054908a802690662f6103c04c82cd9853942f06f58cd8c6e9b252c17c7c88b49e49e83fc9c43ecaa53ea96e50a810f71aa00bdc6d8aec1a636720064324042dd9060122635b0db532804cc9d7ad71d9281b5c863a05abd5b5bdc9d09d42af1dba4ec100cc8187b2f07f32ee0dcb7580419b600a86520436e996012e333c13732d064a003726101)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x12fb4a000dc750043fb5d6011435d90a012ef1bc3f93cc9c8f9d9450a300fecb50543a7d7eba6a0407a05ba065f9e88187e4fa2ed00fc82c4bf1ad49bcbfc1931069ac89c1a630fc3a03a63ac1a81a606d3b2686a8afcbac6e1db41f4fd4cc9bb480cba758041acfa4eb432d90a012ff4b91cc808e03fb19601201f1cf8cc0eb64e93b050c7eba6a04d37fdcfeb6a0403eb3ec1a10766e657a6e276632b060b0fc8192a06990881a2ee44a8c63a72e90cb8428043729d601842931b04f89cdc32990a011803e617b061841a3f0b60e526426c29d6d90a815a66e4ecb643904182d77300dcb6604aba992e4ec10dc642804b9836990a01c64e93b076bfb1a81009f0369d4a012fe2a72fd2a501ac8bccbe4ca4ddcbf29ee50a81575109e41aaa1735f51f700ee8f80de4b8cb981ae3064a038cdcdaf802dd90c14442372f137448372dca010af36106a9caa5680bd4bd8bb40190c481577163002fcdbc1abf06490dd4e6ba1353bc3ba67856257873c2b46ac7646b02f3875e94b06ddba52c12402e9d9c117a2b547d06284187f27137c0dca658069b2e128136c0a000dcb76049c41876279c76e94b069b72d281dafec7a0449c014d9ddb2e1281061c773fade8137533b00ea01a7f062d418b10f63ab5351f067f1700dcba7804d8cafcad90880066dcd90e984e8ac01ab000fec96043fb2da01 0x4edc1a2e5ea1b814a06dd01b287e4187b074f424f9c186e7a86f86e86aaecbf98b04ac0f8c5a868cfe831b4663652941b052805804f804655e700b7632041b2400b943004372d0e014ea009743304193b1b14ed009643304efde80fe44f696dd8e81064c5a84eec5ec18adcb7e94b049d58a89cc0437067c564d0f44982801aab06c981aaf1418676f510f80ce4183f77576d72d6615f35e1066e46ae14a502c16bea7b852a049c40434067b93410e848c1aa8008754305bc4186377d73b241af47ed75b864a04a8d4814981ecfc4e9c4ecfac7060d0a0a76438056ec694369d4e016b82fa0c029d4d01001afd2a52641a026a062918e1cad906811a02fe010b10c8372dce0106bb01aee0fa3ea3a01343e41e2646008643505ed97c0aa1fb01b357b81212e82f22e9001a7d06a85ff418234a32e027d0dcb53804e8c02e14c817eb001a722b8069e84bcefc6f547a006cadec8d94186a2ad066c06cd4b018b02ed0109419ef3ea3e0063bc18f506394cf41ccc069f5b9db8ced0d81fa419735b16fb3270c03fb25413bb2f70108c18f306abc18f706b98cf0ce9047d2ef1e832e64c81b7fd69dc46e8ff0185c00efc1a324213e100cba740432e9ce010cba74804e078377063a402a1cc8100a87420402a1d48175a864a053cced8ed01abe008754105c89af0cc5ae0ea51d0c94ca107f41b1) (cond (Nat.blt j 16) 0x76ffb1e8117c675c86e93b041862011c018ef257ed7daec87a04a2d13004b046e065e4036e9d0100ba763041b21067b419f106cb5edc02950cc154a863a05529d8e81605e818e8060801ae2301a36064a87fec9309057ccf0ec8758048698c28123fb218e41bac862a0404636fa621930b04869d8281bac962a0436e88601010f81ab713fb24c6412776b63e942a761a047010eee9b24ec1ba4c93b050a98c6810c043726f3c1af836822406de419fe067d0fec36e90a012c50c19ad2a5062d5fb45e0a9cba0024c40c127e06390680617e075001af50c19b977f06ba419b54b54b111fcde851a91a09d49f49e52ac03fb2141369134010d8976700db65404a8019a800193b5eb17b543b91b043b2d4a0126f3b1063a55ed4adcc6810019b72666a52784ad0668c9ec18ab76116e4302be06a945bed725928116c011ed0b9de5cfd2ac9e419a1001a3406af819aa13b066b8bb90ad1c91e0f845bc63f126133a067c018b200642030418ad10fb1dcc9c84a51a003fb2cc116000fdcb0040061a8aa53e8d010983804d91b52d4192f064fc197116a3bc181ae513e06ae41a3306bf81afc7ad76b6fd6af1cf885c108042267ed3a57bf413acce0cdb6ffa1e812aa060e0aac5932fa19681005b4ff419a2322084881ba0060e018fc7ee34accac806237f13a030cd0abcb8c0468064e8196c421165 (cond (Nat.blt j 17) 0x1066b819b8066d819be066f14848d52998e29ee0ca814ea00a721207fa4842410aebac732a06eb20ca81635ec8f93b0419f2078c76e92b0404e7067c81ed92cc341f0fe4bfc2fc1b7c2f200a7624042c0036e94811fd0698036e94a0122a47b068ec029d48013fb07643206c06ac018b206606cf05189f01962061e9fd80190c0c10064313042912cc2e90c20146206842a551b162fa2fb0a40ac7004bb44fc419ea069807808a01b8dbdb887b418ac062c1491a6404be521067a41c81ccbd81841b372418e34002e9d0c100a76400436e99201684069bac863a0418bb5c1b634ec4e06e942407f2c29692e18e81012e036e8c60106311bc8196a012d9dccf32a760a0418c18404b4ba6c91b06e8f246c132a610a05d001b292e8061fd2b17a4e8002dd91013e1066e81a300ba4328043690ca01bac764a050e2eb2192814f0009643704b940258c8c1632910b04187d061e441a95cce31d3a4ec10dc742804187303b23e5ac1ec7f96b07fb2442414b4daec74a061d324ec1742c91b0419f0011f938419a94934ae4a206cadfedecddb7259086410a76108041851a95bc192d0673e60db4328050ee186812bd5710da4318040091f018e17ad73f2310689c1969625011dd2e419a22cc00621030419296b10dba3280419364713ad00dba76041aed4aeb258e81065989a88b1e99194ef44174469 0x5080053557706c911ac806fa88d81ca111be81aba062801be82a153152552b0c3a48e05dc1a6022517e75a863a050b47c41923064e41b217c1a2100cb41b22469181be8234071fc2dd4ca016fb06adc021d514127d52106ea85c098c4a5e42a5784ee22100a764405ccc29d0ca01064908bd02fb241a22063f01afc015c41afd46427a524071e81beb06f9433281002a1d44106ad13ac1ab0061e04fc4e9b90182e1f916b1ed1ff001be306fa41afb462070a018a7061dc4f45f4182d015b81be8094b44e11dc187c4a64f75291e7014a81b7d06ad55b15b4c901bed06f841be506f9d5c41af94602764fa06e8d4989cd08c7a47a939edf2596810dba74804dd05bc4c92063d436dd0a01432d908641063d4d8002d9514116eb7c864a0402e1958106bb11bd58c1aa4061b26150c64100dc856041a76189b2dd324ec1069dc1d0c4201dbfec5a05287153a4ec1014f81aeb4322684f200ec865053ac1b7400c963604d8c18f936b2f1ec8631904053a06a8c1bb506b9d0b89913b8bc11d4791fe47a85a41869014e41ab82ff1604b67201ec063b004f606b950b09893981b6f4f81b66f9063ac7d99ecb89d6a0ca814b21f8001ba506e8d3d019ff22a2200a8381c28065e418b90619dbd401908041071a81c680064211053d81c6300963220418e606ae0cc01abe00976370402618dc167a420))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x42d5fb7c832a06976dd2810db7218041ec85d0c281001b6542a0659e96d90a81001afb06dcc5b86e06d4006fa15d41ce1064741b66061c0186e5790c6f5e762129441aa026527b3391018b25771e322dfeb76490405b5573061b95dc1bec063b8da4da818ba335070d1b276196e898c50ecb758049e3fb25064135ef1cf1df0dc4cf549d8c68136d52d42211d9c056f06de81b79272070d0186a5731af061a10d05c84f53a4186643d62c37922206a808855ec006ff56c15b81c332a2063a4d90d941c7a065acb5818695721ae062d50c4cc01867071981abb069ec1a7932706ef55d9ce45c4aa0a27666f0ecba5804760dbc83b70c19ee3710b74318058b40069d8276c064f13ac4630002dd8860133636c3fb01ad5abc73fa068d4dacd30006388cf4c81cc81a723c186256b1a7070fd3a01922628479001bf55a8061855a8efec9439059995dc18e033b33c071c419620098635046901cb006bd418ab37b528064320805099a801c3b2538dac18818918a296dcca81461474fec843906610c424106784d88369486013f1a5dc84a041a2b3616a50db621806db20ca81012cd2f9cf80250c4c143b33c014e41ca506ca11bca954a54d41bb2301bee06af8823a06291c985062d018a01aa2fb06a981a66069915843b44c402e9d4c143106ff49b0980186f32622e0dc965804190c4201 0x4aec02e191814e406ee83c98b0036dd4812b40730ac141cba0098645041a66066c8e84e066c2610842412a56350bc0a20e3b7c842a041a41a006226235e006c3ba072841ad42a7072d0f80ad41bb50ed62732806cdc1bc1b652294b22e30fc1c2c86741bf95e4065d4193d062bdd9c032611c17d6b41b6e52e529327610a076bb21281069b84c50aa186811241a7017f57f96ec19ced41981bb00e862206a06d80890afa9ee192810ac0bb0b44ac06e0f600a8642043fcae4032dd8c10a0070c55d4e905c149c48c4deddb246c112013917c1651a2066e05fc1c3613512b5a9137521001be15b600ecb82041be8072ac18f8065c819a40668969fb2be62c12210ae220d7eca6a042d299324ec10a743180549d0c68127f64acc192e9f252c1017c41c6f6990ecb65804e9c1d4206de90fc1ced3726bc47f228585c49d005ef07406860e99706e842e57cdb2846bf47e7b3068bded4298ed03165b7c932a042b124c01018631464405ec5eb074bd53a3501b7e0b65f02f106c81807106d98856d07b25da01a66185880258c0c1421930b04ba6df250a8137e34183f217640a0405eb2a40a5141f805e6074a4f37d381b780b05ea2eb06be95955fd206b065e01974069a8a8dbb0506d80029d518156607454b863a042881a3e07b427631a0405e26ae47147006888cf41a6c0ec86580696e0ca81) (cond (Nat.blt j 21) 0x1428019c01be6069074853c10b4606ed14b840c2818c41a76065c9085d82c107306dfc3f8196b019b88f4aa419fa001bb5008654504193a060b819f862d067f8a9d7019ad5b57d15d01979019a589d9a93a01ecce8cecedc8e419f63fd072f8192c5f9065c95d81bfc2b3074e41832065803b2dd201073cc1cf50ecb738041d29074ac3b41c76071e98a4994ffcf9d3a0cb4032d91410b80ecba78055a10b41b323efdaecb7a0419b956c1dd6e4ca81525067a0f9419f2774064f9da825244b306002976d0a810a3b42c91b060ca442c117c013f4facfb0ff9ae4fb53ec2f4063d241d6706eb038c4141baa7a25ff071d03cc35675ba0b77ea659432a04ea8063c1c1d65b75c93b0401d4c88106e99df97ec1c700ef06ea01cb400cb76506d9724ec10f306dd8032dd5410bc06594cfd0e419612e606dad9ac5c406360bb072d01b7807f3ed07e06fa028819c480bccae98e8f33b401b6a1ce06ee8029d50415b60e40727ad0f306f77b067bc3b01aaf5f60db73280509d8c281427310a0418b0b73c91b045b4062f6305ed06ee81baa3f50b84218043508d52f84c8bbc28025f0068d5dcc18b306de40075bc1c645a83b713606af85a85e44d0007380192d7b12243a87f30087427056ec1ab6067b81ab006aa08d435d8ca0106fd7ec86a041b03fc0629071d41c8f801ca707168ab41cba3e6 0x14a84782eb365d7ecb6a040076f29772d28107c01af01d29072fd9e91c11c44dc5881d6300ba94504990ed1dd9d76e928156800a642205513300ba64504bc7e61086413a9068a08e599c388183877a7fa2e10fed6580578d96a0ca810e10772e01f2066ea90b246c10d64328075bb2928101ac5ac99bc1ce81374675612b82a112337207d62c233063a12a48d17ec8e806b166e6b0073c419eb0668c193d06163c4665602b71f21aa3717a35b8160765066b47881be10ef0688c3b8fb86d96f48e42cc8cc1aff6b90b10da73280406ae0d9c01ab57c1851901bbfc64210905dd006ac64e00a8654042a148601101dac09a7790a701aa41c3c12f0f30750f64612207e40096431045cc2fc489ab4ea02f50f806a7665378379072f84b41dab0087520041bb7061bc1d331200a376336c00a8422042a10ca0142422d5ee9642109050e431fa0bb063e97c086990281222018fc1ae23fd22752621a430a04197922030063d0042105041bf5124066b4196b77b060ec18610086525055f169d7fd8b41ebb2508241068cc1a2f06bec19777ed5fa76106865a842a045d54f0db568c35d48601360a6b842a05d769928100a6212076bb21a811f60f4bac842a040675073859d01beb0e640600b864206d908424106e42606f42742d430254c4363409e0a5068941835001ce65323f3065b00064a41973)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x5784021909c10b806e802f42acf9ca852847d91f47dc58806be2c1c7d066fce3c19f7072ac1e2a24a06eac8071fc1c77071bc69819ef0638c291b881ab106acc1ba706e941b7f00d9435043ae19724ec1060941dba5e606a5bd3f00b5a75d94b069ae0ca810b80feda78042943698860127a0a51ef1f0001ce26fa0788c4071d819b80b85328041c770728c1c6f17e57b25ab81d6d075c419bb009853504ae01ba26305f1062e9ff81aa6001c3f6f76f617c2c7075ac1d6f0c2b18c0b981b0add8801c37f985439040072f41c3d245075a41d6d075bc5e95ddaa8c81ad01ca362f066cc2e148601859432a0419e9092a91c819a913d1622b30a962a36876d001d3e6f20ed181c68177067c8df0ac819ec62a328062d03b833ab004e84e40072e01df11755726a5072a81c7e46d06a898f42edda81d64b75e94b041a232af072ec22eb522067cc4f91b806ad2ed363001cb5074e41c63077d83d81c7f072f5f53c3a60852108042d48420100a5324041de7077ac19fc0778da6ab0748190e5069d8e1c3062a81a7cba5c93b04301a941d384f95693a81316625b4002c89b002e9d40175a432a0406e3074c01de14c1a7047747813e0bf1692e1071d84d41fc4ac1878a5b432a0418ab066e4ea57958c1cf5194becc068c49919c8f9696e4ca810a55ee069c1fa1fc8400da750057a0ba81f41bad 0x46e13f9af0edc06fb73e201db232c067f01dae076d8d1e32bf67f00a8522048dccb019752b306995af81ae1079801c6d077a41e314f40764108041b7c3e6063aa1064c2c14f3068d46d12fdaddae019770ecb728043d69ee18a8172b841a055d00736737073a46079886f01c791a01221a34ee22173b43c3e4071ad1bc56f8075b4ab4ae0196d065bd3b02994b81cbbb7c964a04ba47b4b9909d8428152b861a0419ac01ccc2078f81a250a31a16b406a945c006ef1b7701cbc072c01cae067c01da264206789b85af53bc19fe067d019be5635b36f33f21640fd3468c07316ee73061b072b419ef076841cab072ec6d84076a55896c8fc45e83f13d81bb9063dd7808a86898e0c6f206cdc1a23066d41c7d061ec1bbf4e54ba06dadce53b0bba7c32b069ee4ca8106ec4182f01cb9badcb55601caa067b1b078dd6075f81cb8079c41ca81b35dc06ee0e285dc3e42dd486014f206ed418ed063cd4f96f0fb489836e9460117d63300a85120466ec067f661718ec1985c31b041bb7fec3109052f12c4182a06d89cc07e138c369c8601001bae063901d3c27c6a02a14ee01c91b89c94fd4fd819fb30f0728c6a81d792f4067a5b985f830639418eb5e30a64218042e8fa42fc07227236e01a8341ca1075dc19e76e417c2f23f33f4067e4a072b41ab506ea41ba7660060a5df57a870f5) (cond (Nat.blt j 25) 0x106c07aa08881ea60a8631804bfc02950c412ab0da532804ab76bb216812f201de1ddc1aa606fcbe58c42411b42eb072ac1caf7ab46b2b101dd5ccc1aa44664674214e3076b01941ea11fb52b0bd36d2fe08bdcbec457506fc00732066b57f54a9906816be26e01dc9cc01aa14634644ee2f64672e6072ac0074e9dc5dc9cbc7dcdbc185c077981af6079d41ca2077f85ec1d62074901e7d361069e81afe6f3525526444d5907984193a1eb294a58f8df01bb23fc06bb14a81a6c6b106fb0406be02d97c068cfd8fc835aea7b642a044b1bb8bd89acd001e3f066a836b0061f00074dddbddb9e079e9933e06bed48948c1de3069ddab81be9132581e3e1f4178074fc1a311796f006bcc1d21079e01cbd104a96893fcecd6ad8e419a972b631a044ddab8187a0db65280407296e926620029948812f0060b42c45d83b5d4a0101c987b8812c401e38064c47881d2500cb933052076f0cd81a26076e01a706e93655c1aec079ac1c78077d01de0079cc1e71072d81a6c0ff06bb81cea071b8f81db6e92812ec6e40608c0290c8812600e22af52a431a0491e3852910b054a8c428127f26f01d841d78301dbc441e6b072c079cb8c5090947dc6ed7a818ee4af01bf8406994b076d4cbc19ff076c41db940798b89a88523b2b7069a5b88cf81e6a072bc3b2dc2011c1e7e078bc19e2064a10c64c2c1 (cond (Nat.blt j 26) 0x137b003073fc0101e340030789c02e61581002069fc0074a1efc021950c1073fc4d007bd7be39df41a7c5f206ee025246f6779373437078e01e32767074898bc1aa03b62819683a873906c901a26001d25357c41bb7069eddf05c81bf106ca41aa976c25ac1399dd887783724e0436078ddf8d098ecc1e7e06ddc706ccc19690086535041bb00094323041c73060d41b6965b843a0696e10e8162c4b00a53108057b9a801c325f406b00db01e317bd3ad079e01b71420776430074941cb106dec1a3f5263aa1286a101bb5b841830001d7d63776a3756ec6e0060bc0101ebb00307bb40081eee001d797b107ae88d81cff074fc2804633075addc0ef0385d981e250dae81a73feb754904dc01d7c6e86e706cd8182a4280e33ac01eb9ebc20bf0788c1e2723406af4491b9c1cef36f0ba01eb41e01e2207898376f069f01a721236b7073bb26150e41001cf47ac7ab76907b076078801b3007abc1cbc078e01e2407adc8c41de26c01d95041074c41cef6b456206ae51ec481cd11f01ceb00dba72049805950d499a15258ec10b400a864605cdc2b5306cd042fe642930b0610a4c2c16ef12132e01e91d881d01ab30a865180401948441473474cba6219043dc1ce22275a418b2615a174a863a04c981b6332900a6320043ed0a8c42812e8842910b04aa8ae8073a77c06aac3c81cbd57f46d46e 0x41d7f22007bd890f26108641066801bfe073a018a66a15b4001c41ac2841ea96b227d7f27ffb25024127dec9fe4b04025900c1068f01bf606590196026f67d26706a809c8984006dc41a330728dfb81b6b27aa5b943a06df250e817ad1f8327640a04c9d0428106a96dd3246c13640019c18270610770748c1e7f6a8273060f41d3b4b13ee0086431041c260738802e191016b456607c881da96741df981e3b0f03b83b50ecb538044071d10c9842c17a553b842a0419f00a5071b800710698548436dd0e0106090006f06ce418e5068fc1cfd01b7fd7bb076f81b81e7662f4be387cba6419041d802a10c810dba4380423eb3e206fedd908241b35063841a3b073e405dedc1dba7f906a079c98ad2e9dd32e9d8641181a391c1cf906cf418bf63c06fe4055ed419dfdc1db8068079c18a52e01cfc0064215042a190601068e94b829d9060147d07585dbc037258c10dc9858041a7f06585df81bbf072a418690619d5dd9899981b73a5d862a0458dbe5fe807ae065e41b3706aa72e9d92417b157907898233933b524068888f400679c19eb067c52d08f002deac8781e665ff4ae060901d22075e9b853dde85ded3d1a91fe81e243a17685f506fc0ef95ddfac1b3406ec12e81a364b80047aa00dcba6040101dbb004075f000c1da5002076c07c40201e337e71ca0098655041e3e6fe6677a1)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x40063cc1b81d3d5385ad073ac010c404106c0a731080498098c0061c5ad41f2507350187607399fdd5fc1bb8002fc18710be0e106fac1c7372013c07db9fc5b81fcc1c41bc1ce1002c02fc186f061c03802a81ee86f12bc062981da4075981ab806ed9e06ff1acdbfc1c72077d04ed08c1b54edd0a81068941a3d0074203041aee072e8007ae4182a0bd0a70628c1da12c02610c410098433041c632e507cb81f2926607bdc03219001008643004021d0c0100a9430041de706906a9c1b6d7261281072daeb2612810620632b6064c419b7077a5f9c01d08041067e81a3206b901cb0001820061881e81f56a419eb076061e41d2107aed4cd4d01d3f0662b475a981ef63c1c6f06ea41afb06aac182407152d281d2b5b942642b06ba402d90c011797e44276b15a4072d8600cb94106d7250e813f052b741a054ae50681062f16c40077079cce2aa632940b041a3eb5c963a054ecfac007a0aa074060e81af27fb07991aeca98183e4fd2ca9cc06a981a3c070881970065b0322707da81bf406af81a6a0699019b0b5c973a0419ed7bb3e96a823912606aa40078072060ddfe41e6e6b92a4074f2df260e81b7c963a041a64069a09dd7a81a3e06a90a91a957c41aa827a269001d41bc18340a40a567806f8419bd0076430041d3607ab1ad4a801d2a074e1ee41838537642a0541c1a7756b 0x1071cc00f1079e84a03c81cac0d5b44141833060e9c81cb1d6ff324074881900062d83c018b70f8079e449c3c41f6a075bc1cab21bac1cb10dc8438055ac3210c2017332e606000cb843057e81afc060bd5f87ac183672845c8d93204646f8073f802dd4881064d5f741d57d41d270018b11220f3061bc3985c94b04187207b9db941cab5a15a2576060ac74a13fa06fdc1aad004801901ca60c1ef20b22af00c8647040062b43ac3a03f8186b06206bb01d66072901ca207c99afd5b95f95fc186f0bc07b901c2c14bfd5cc1828ba6c92b05bb41c2f43a762a042c81a1fd41ca6072b91f01bf2065a81aa86b33f506492eb210e810039c18670ea0e40e10fa062a4186b07ad01ee0781c7e064901c7c072801f2272b2f66bb56a063801dbe076b81f205f025d81b5742036d486015a70db520806d725d28106243a0053202041ca2072801ca8004320504a6f8b5c843a05b9cf80d40fec2941962062a018290018a30e00618038c2f418a207bc41eef0f35e907ae5407ab41ef9bac975a05ce018b8076d802e951c1541c75063ec1c73074e41c7707be5c88bb5ac95841da56ff2b25715724402590c816e3009764704026191c107cc41c7a071e1bc42e10c2010e51b47ff6ec432910b041ce83b8201f5e2e1d3246c1073bc02e99041a64b91b041868063ed6efb23e52c10db632806db210e81) (cond (Nat.blt j 30) 0x568d998ab5dac1fb5072b80063c818f3163078ec4b44cdcd93892e81daf33f6fc064c41e275fa4a30f00a34ed072dc0126133063c418f2162078e84b04c818dc981cec7418ef062062cc1f285e2561076a8b10a061ec1e3624d8c27354e1073d0cf9bec1930078997e52883bc2893b01cb6004a018f112a063c04944c85805844ac189c941ceb0ec8438057814fc900ca64304719e951e9c360137061e01e3376200b8432052cc032d9041072fc1da56018ea07e801cf1071e4ccdcc81ceb064c57070cc1d630c76438041871063b818f00ed542e81de2501c3657b63e2a576373b642a04012012b0629c4e9b6fe073904143c150639cff59073b8007aac3fc4a848c4e018a613969bf41ce30c40ef5018e657e156a4a9067cff16f50c81c751c1ae5201d3f24a06e2c1d330018e707aa83f84a44dc48818a513865bf01ce2a8c843a0402a10c010ec4418e357b00ca843056d56d81f01c7121694a81d6a10e815a9696e10b436e94e0106afd4e990a81074e01d4c820132a410a04196e93246c1074a400f7062f43fc4b44b818be0f807507dc41cbc071a81cb2064f81cbe072c0f6f2072e189197210e8124a34187e07bcc186673007884c32e773125ec6f94b0418f8181c22074c835d90e01061801a00371d9c1062f848c2ec1ff20c1ca00a8076c036dd4e010708cdb98ac9c9cc01f7a (cond (Nat.blt j 31) 0x48c418bf071468daec65a0594b246c100032e9d41062893e019e65eb063dc1df0004f4584590192617617716806390a1c1cf712d078077063a01f3107cf5cec1d215f75f8420421065061ecde0b0678d7b01870bac974a041cea074a01d22769072c85073e81dbe073e0197e985f94b05ea418b47a8060b018b80c6c96f96c5794cd0187f0da7438053d11cc19e200192217306381d981f39071a454f343f061f42a178c18c180017113f163138172064844f018bf14032a11c1073c449c1c81c418e207cdcdc8186a0748dd917d9f141ce55eb066f461c8a97c57c9799cd41cfb6350e246a627201afd06bec1c67fec8419053c0d80187a864c91b056fd0edc2e07c0063f44fc5b84d01ee013813b16d062ec1bdcc81cf85ee5ef06961a5b3063ed912434670dbc02a14c816315e2430cba42190530738089519402a109815bb00a8320041af65c1d7069b2bb701d64004c44c84e818f9169133201aa106a72d073cc19018f6281981a418ba07cbc032e50c15ec0ed2b37ae06285dac18ad4a3078f0607eac1cfc159b08bc187a06a89db0d92df210e810c2063ec187c66d0748c1bab06df58e41931766075ad7842e129c2e82e59a81975001dbe2e35b906ce8016507ea01cf3073e41c3b061e818f90f60e90018f316416312e072801cf863a06cf01c3a075a818790e2063e01dea701c3e 0x4192f007c0dc401ef0ecba680401ed6b900196f0649801eb4220079dacc01e93fb007959f40065a99b40065a59f401e53640019670dba7380401bf0dcb6380400658c390006691bac0065846a800668c2e190e010019a07e4006e899c01b65e8006e14b80064e91dc0065edba40064e1390006690361cca0100197772c006dc9fc0064cd3d40065d1cec01ae00fecb404007cd189c0064b87a00064b59940064b11a001ae7ef00196c63d001fb81a7001fb77fd006881cc017f069006a5df0007abd9cc007ab9dbc007ab4be8007dd159c00658d9f800658402a18d0100193f00a863204017b062005f5ee8017900a85260401771fe006a00250854100694010c40c1005ac18f2064d06941e7d176064d45bcf615074944ec29829418f607dac1ded11de01d3773e061fa17259281067b019722ef0ec8538041e67062f01cf74e6079dd38d48838cdfc0064c45cc6845b019321a2541d26066a9ed819ac3028c28818f307da1d981d2c678072f9ed43073e01b7a3b9061f01c7850bb44801d7c062ede941e280b7079d9f99ea43b21ce01073ac0064bc5c4680193016a4c1d24066a1ed1ecc03219041074cc2801d212c18be25d8c1d29066a45dc1de707f063c01f6567c1b6266062c5df82d04062e07062a9f95e8d1acdec24430019ec5f1063f41df60018b2665064c56e80063a468c18a4))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x4513a197908a92981c072018bd06dbc1ca10e80e37ad06dacd881be30719d1e82e0c82010819bd071f01a3c221425001d01bbf073ac1a717211fe7ad072f47ec18a60069c2c83b57067dc286c13913012206ef88ad0078182841f41f8850afec8409044dbfb2192415bf07de0021900c100864130418b613f06aa8da419b47a606ef0a0a422813d068d819b77a8073981df4072e1dd01a6c06285dd5bf07d5bf82d400e8226065edd941df70b700a532204046f241943ec37250e011280e50aa079329ee50e8107dc44071d41d73070b44bc7ec1e7707c8c025840c1063814c9842c10fb062881de5001c41d4385df81bb475b943a056801ec1ae787c943a044d01c6c0af004844a82fc1842905e08067a0283d0a706806d0e2065c0906afc1a650720f507cec5077ad6e81f6b0aa286dc1e8026676f008fe9fb2da81001a23066b00263c85e94b040261170009803b00067f97b40067f5cf8023c76b008edda40067e8b880067e696e18a81008ddcae14681009941c3f008c3fb255241008cffb215241008c41cac008fbfb108641008f19f4023b062bc023a075dc023a076c80239076cc0238076d00237076dc0236076e00235076e40234076e80233076f40232076f8023107784023007788022f0778c022e079c8022d079cc022c079d0022b079dc01f4061c001f0064b801f2635001974 0x418f006b8819f7003dc1ce31251ec0662864e8068f261710ec10b306bb829220b7074c8cfc1eec06ee84cf261042410bd074941a24072f42959a428b9076d450b7078ec1e396c207d4ba320063a01abb16d37e063b41abf067d0012a0fc065fd4aa10681069fdcc0fa15801bf10eb002822065a5dfc1a290031e60ff37e101801e2d281a360fdc98804995df41a27007903f4df02782c01bfb7bd067d41e35132077143881e2b072841a26068d138001e312b7590ee069f910ab601bbe081cba143f0337b007884a9c601b290b20f1060481db1063d400ad1b00a83208041bf9071f41876076ac3f8064286406484c0bd0689d20a51bf0f21350098525043dcdd8499430299306ee4484388806c942b83b428a30aa06fd47688f92e81fc18f1832940b0614a506c106ff41b7f53f00a8322043d43c002a084815b4821940b0457217f11019e20bc0120a0f418fa142d81a202c1f83e1cc46e0480e182803ec2f0dba6c43b04287c0a306fb82d02bc8b030ef7bc7ef2c1a6a06781bd5bcc2e9d698ca8101e981c767b70091b40fc38a06bec29038c03b2114107b0a0e018f50a1e01a6e0be736066b2e9710ec1068f8eec864190402594d41067843f721e01767067dc03fa5141074c86e43b04395df81c6e7af006b03d0600c9841041af207b0ba0a0c0283207706f882d82a8294287b23f92c1) (cond (Nat.blt j 35) 0x428ef065b158037258e01a7dc96a059e01d10a1dc01cc192a12b0089c4c81cfe1603bf541ce406d13c0e20650610a10f316f0f416a12b205a04e849819bd17d06c0ddbd5fc4a8b99a981cfa06af909ee9f10ec1064a03b81b29008944e05ec1a049018df07f0a7dc3e03df2e8c42416802a0c581069cca8ca074901aeeb24ca8100a8210044ec012b073dc4e41fff79a4ef07a2201342890f30f2581a702a01ca881d2186c932a044e9886502c10c02594941001d310760e81351fc0ef481a6c064f82982070d49004d07ec3b91069ac28e053106ba1dd01d439c1c32074c0182065527b073f03b7b27d0ec162087c932a041ffc26f4e1005bc1c3f060ac18f6072cc2bc0122073b941300b2541c438c1c2e1f712b667701f6806b905a83b214a01064bc3070bc4e01fa91794f3074f41cad069984b828bb064e018a17258e810019fe7f706ba43b8ea01ae532a27806306bd42ec00fe073a84b02b91341b42fc7cc4ec3804d83dc49c1de0076fa9ae50e81353b81a620a3841d39074b4867107394d981a2c0ba0e5241ef306bd41be11c4a834e21018f086e943a0457f307d8800a49c4c448c19a6241aa77383f06c18f20f3001a42ecd253ac1a3f074d8d8c1ef006ef83e81ce61281ef142dc1af20e2074a81a290a2f81dba282a84dc2f048cb992fcc9418eddae865a045c7259486413a1 (cond (Nat.blt j 36) 0x429e907ae81be40a1b81cac13c16513b06de829a83672c5d419c18701a6286368437065bc1ea60a0a8ed01b2406cc01ba24ed085ac59c18682a9064f08a9bd068804d748282b275bac643a041a782a706df85a36ffb1a810dc6528041ba601074f45306dd45c0188186b1a10da63280468c29e307ad06b05f85a45a81a213b0270bac743a0528c1e7f2a206dd44bbb21042417b11a507ef81e819b8069d9ba1d95da81fe06640190cb0728c4cc1b710a5fd96a10e8116b079b0780182333f7bb33e1670143525c9201e3b0e407dac76e5078dc6fc297d0c1eb7060fc18670a18c1e6b33e075310804cf08c45905a01a6e0122d0547101e39069e01af707da41d504201060803841e341b31b033700a6530045a829be0a18c283f16c06ec48e42a290618c1a6e069b41e7713c167060e01964065a003c824748d078d801d90d0107d942f81cf512c0b653c071ec1e2f07a0a0f41db9061841824060e41eb10050a4900184ac0184ac0181a7a00606aac0204ac0281be400906f940201db2007076cc0181e3000507bdc0105f800c5d80085d800aa0fc06e06a1050c1aa006dd54b0025904c100afc1e210fd13b005ec297706fe81c3a079f81bf20b706cb03cc01370748c1a459439c2988b05d03e45bc4c0581a182871075b41a6a069981d69a6b843a041d70985f43b041d656a9073f43f01a7a 0x10020c7ec0101884ac01054aeb254e81004241d7f0036c1da40030a617c0020610a55bb0020f80020ae078d801830a27960a86c21f1272075e418af07a9c18bd1fa062d418a007cb400a174d0a755a25166e06407cb05ec18b40608418bc075d818ae0020a8b000889400c6f800c8ac0101e0f06afc00cc1b2e948641001e550a414d0a21c81ad1a95af16f333075981d6e075d828ea076905a6146502c152e065f45aedf254e811e10031ba0042c18e200422000506d800181e41de300507a07bf801428af0070a0c001828310050a2900181dc1cf1005073b00141e00101d01cbe003072e400c19c5900085b0006c070065687941bf2101ef01ec3731a70a280287c0a0a0282606fb82a66076d81b32301eb40c5e45d418f5061d9cac1d723f3065a93eedf218e811ae35c8418a006ebc006e069081eee3711ed7069c1bf006aa58c01d2a1b2001b0c07bc429f6081875001b01ac1a819dd0680620602c1eee1ed1a507bc0282406fb8187c141aa706a90790ca9502811b90da6438046b90b4183cbac853a052c458c49800680660640677521af0a7bc1ee01c1eec07ff81b2a4f30a0801dae07ba81bea1bd17217116d12c12b723061d818770ea7328041961121a7ec86a041be41330db653806df214e811a372b941a05bd4187406e8c006250c1a9))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
