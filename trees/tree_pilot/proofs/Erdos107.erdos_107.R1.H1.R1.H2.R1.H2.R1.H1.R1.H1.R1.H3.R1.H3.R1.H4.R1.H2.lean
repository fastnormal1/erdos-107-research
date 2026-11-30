import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,false),(3567,false)],[(3038,false)],[(2237,false)],[(1694,false),(581,false)],[(1694,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x113600ba87304013c00ed96304013a00ec96604013800ec96304013600ec96104013400ea9630403c03e6194100d13000e98650402c0326194100907a00b9865040244a803a5d941002a002a1d9410029802a1d841002901fc0261d941002881f40261d8c100400db85704000000cf04036e15410018002a61581003c402e1d481001c80261d5c1001c00261d541003cc03a5958101f00b965204007400b765404007200a765404007000876500400e100b874204006200987470400600098745040068007654604006600765440400640076542040000003f0402a60d81002c802e1cc8101300987350400b600e9634040000006f0402e58d8101100876370403c021d8cc101200765360404001d94d010028402e1c88100000007c1009872504010021d89c100000003c100876230401001d949810000000bc1007652404007900b542304007700b542104007500a54230400730095425040071009542304006f008542304006d007542304006b0075421040069006542504006700654230400650065421040063005432604006100543240407c0150c84101d005421304064024c8541017009321304054024c8441013006321504044018c84c100f006321104034014c844100b004321304024010c844100000027c100b87020401000c8414100000023c1003210304000000ef04000037c1 (cond (Nat.blt j 2) 0x40276e932109040274c932109040272f832109040270983210904026ec63210904026c963210904026af532109040268e532109040266c53210904026495321090402628532109040260653210904023e54321090401a40fda98804012e0fe98580402330cb87580402390fe96580401bc0dc76580401ba0db76580401b80da76580401b60ba76580402270cb874804022d0fe96480402230b875480401ae0d765480401ac0c765480401aa0b765480401a80a765480400f20fe98380401640ba98380401f50cb87380401fb0fe96380400740fd96380401ef0b8753804017a0b765380401780a765380401e90b8743804017407654380401e50b875280401e30b8742804012e0a983280401bf0b8732804016a07653280401bb0b87518040166076541804016407653180401620765218040160076540804013e076530804013c076520804013a07651080401003fb714100000017c100fedc10403c03b6e9c100d00edba50402403b2e5c101d00dcb92040081ac0092002a0500edb850400950029400002fc100edb830400a200dcb870400a000dcb8204007e00dba8604007c00dba8404006700fe98404006500ed98604006300ec98304006100ec98104006300eb98404006107000db9840407c032e6101002b4032a6101002ac032a6001002a402ea610101900ea97304013800cb870040 0x47fbb7248641009808b3b6e4864100ab48abb6e0864100c8b261c864100a8b2618864100c8cbfa61d8864100bf261d48641009f26194864100be261d08641009e26190864100de3f950864100ddb2d50864100dd3e550864100dcba550864100dc26150864100dbb1950864100db25950864100da3fb0c864100d986ebb70c864100d93fa4c864100d8bb24c864100d807e36e4c864100cfbaa4c864100cf3b20c864100ceb260c864100ce32dcc864100cd8ad261cc864100cd3b18c864100ccba98c864100cc3e58c864100cbb258c864100cb08b2618c864100cabf94c864100ca3b14c864100c9be54c864100c93a54c864100c8b254c864100c82614c864100bfb194c864100bf2594c864100bea194c864100be2610c864100bda590c864100bd3d50c864100bcb950c864100bc3150c864100bbad50c864100bb2550c864100ba9950c8641004f3b72a4241005abb6ea42410099c98b261d8241004dbb7254241004d3b7214241008f3261d0241006f261950241004bbb724c241005c04f3b6e4c241006f44ebb6e0c241008dc8ca61d8c241006ca6194c24100493b7248241006ba6194824100aba59508241005884bbb6e44241008ac89a61d842410069a6194424100692618c42410088261c84241006826188424100a8195084241009f3f8c84241009ebb0c84241009e3e4c84241)) (cond (Nat.blt j 4) 0x403ba865910b0403b8862910b040434879320a040432879310a040430879210a0403b0869210a0404ae321850b0404ac321760b040432437650a040430427650a04042e327650a04042c217650a0404a2321650b0404a2542630b0404a0421530b04047c321520b04047a321510b04047a425310a0402eaedcba990403f73f2fc987690402e6edca9590402f4edba9590403f13ecc9876490402e0edca9390402eeedba939040368fc986390403e93e4f9876390403e73e2c9876390402b6edc95390402f82e4edb95390402b2edc85390403632e0edb85390403b8f9875390403b6c9875390402b6ed86539040334f986539040332c9865390403372b4edb843904032ef98643904032cc9864390403ad3a8987643904027cedca9290403a93a4c98762904032b2a8edb84290403a0f98742904037ec9874290403a137c98764290403fefec54290403fc27eedb54290403fafe954290403f8f9854290403f6c9854290403f437098754290403f2cb654290403f0f9654290403eec9654290403ec2ea986542904023cedca91904026aedba919040367362c987619040236edc9519040278264edb9519040232edc85190402e3260edb85190402bac98651904022cedc931904026e23aedb93190402b4c986319040335330987631904032e98753190402ae98653190402ac9864319040 (cond (Nat.blt j 5) 0x51db6e38cac1017cad5324ac1015b261f0cac1017bad530cac1017b19530cac1017aa952e4ac1017a152ea0a81012f179952e60a81016f579152e1ca810178952e18a810178152dd8a81016f952e4ca81016f152e0ca81016e952dcca81016e152d8ca81016d9d52a4ac1016d1952a4ac1016c952a58a81016c152a18a81016b9529d8a81016b152a4ca81016a952a0ca81016a15298ca810148a1d254ac1014954821da4cac1013fa1d64cac1011fa1964cac1013ea1d24cac1011ea1924cac1015ea1524cac1015e19524cac1013ca1e54ca81013c21e50ca81015c9d5218ac1013d90dd94a81015b951d8ca81015a94cae46c1015a10cae46c101598cad946810139e1daa46c10159150aa46c1015820caa46c1014f9ccaa46c1014f18caa46c1014e94caa46c1014e10ca946c1014d8caa54681010d2196546c1010ca192546c1010c218e546c1012b21ca546c1010b218a546c1014aa0ca546c1014a18ca546c1014990ca546c1010921964c6c10108a1924c6c1011fa1ca4c6c100ffa18a4c6c1013f950a4c6c1013ea0ca486c1013e0ca50c681013e1509d86c1013d14c9d86c1011e909d94681011e13c0c9d94681013b90c9946c1013b95098c6c1013a94c9886c1013a0c86e02c101398c86a42c100f92196542c101388c86542c100f821964c2c100efa18e4c2c100ef218a4c2c1 0x4062bdb8fe5b040622986f95b0405b85a4db9ec5b0406255a2db8ec5b04057cd86ec5b04056edcbe95b04056cdcae95b04057adbae95b040568dc8e95b0405f9576db8e95b040574db6e95b04056ed86e95b040570db7e65b04056edbea85a0405bc56cdbe985a04056adbea75a040568dbe875a040566dbea65a0406e3564dbe965a0406e1cbe965a0406bfdae965a0406bdcae965a0406bbc8e965a0406b9c7e965a0406b7a7e965a040536dbe865a04052e5b7b8d965a04052ca7d965a04062a987c65b040632bac765a0405af52cdb8e94b0404fadc8e54b0405ab528db8e54b040526dbea84a040524dbea64a0406a1522dbe964a04067fdae964a0404fedbe864a0404fcdbe954a0405f4987c54b040574986c54b0405794f6db8ec3b0404f4db6ec3b0404e2dcae93b0404e0dc8e93b0405714eedb8e93b0404bcdc7e93b0404eadb7e93b0404b8dc6e93b0404e6db6e93b0404e0d86e93b0405e1876e93b0404b0dc5e93b0404bedb5e93b0404bcdb4e93b0404aadc9e53b0404a8dc8e53b0405394b6db8e53b040633cbe963a0405b1876c93b0405aa987c63b0405a8987c53b040528986c53b0404fe54b983a0405ffa4b873a0405fd54b873a0405a3876a93b04057c874963b04057f57a876953b0404fa865953b040576874953b0404f6864953b0404ac478db9e32b0404f9))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x15ed34c4317632dbb83f725a01ba7c96b05cdd884029d91010a75408055cd58d952482c10a7420806eb21968156c0aa874c92b043f721e01002ec2a43f61d6014267380fd8748057857fdb803fb25a010fec9880539d0a4ec54dc5fc29d8ca01628a7fec6a0548c3e9d02010764328069ee192813e401a999cbb6ff26c101a936ffb2681019bb6ebb26c101bbd9b3b6fe62c101bb76ffb228101baf6ffaa28101adb73fa628101ad1b9f6ffa628101ac98cb72fa62c101ac18c372ba62c101ab98fb6eba62c101ab32eba62c101af58eb6fb2a28101aed8e36fb262810036740026a101be1add8d36faa628101aa373fa5e8101a9988372ba5ec101a918bb6eba5ec101a8b2eba5ec1018ab6fb29e81018a36fb21e81017db73aa1e81018936faa1e8101e8773fa5a8101dfe9ffa5a8101df57bb72fa5ac101ded7b372ba5ac101de57eb6eba5ac101ddf2eba5ac101dd579b723a5ac101dcd9dd7d36e3a5ac101dc76a3a5ac101dbf2a3a5ac101db6ea3a5ac101dad6f371fa5ac101da57ab6dfa5ac101d9f2dfa5ac101d9769fa5ac101d8f29fa5ac101d85b856fb61fa5ac101cfdaff21fa5ac101cf5af6a1fa5ac1016b372ba1ac1016eb6eba1ac1016e36fb29a810169b73ae9a81016d36fb21a81016cb6faa1a81016a9abea1f65ac101ab5aa261f29ac101aaea1f25ac101aa61f2a5a81 (cond (Nat.blt j 8) 0x112213b16d0760fdb758052a8288c8001611200f56af069074075465865a93b0400fd13f0fe7261256a116d0f51396730fda7580402a5d4817b90737ef6f56e16ab0650a96548042e9952011650fdb748043f6dce017f2202a1107d07213b06d0ed0671802194cc1062a65c93b051a418d7b69b215281854930b04056c7fc6e200763260568d03006ff6f900dc96305db00325954100fdc94043f7262010b46a843a27446c5706bc0763208055efb14c82410ba9538076a7b16c1004a43a1f6777116ad7bb07841af5adc186c5794fd0ba85380427fe0621407e016f0634254af87a953a04cf15cadf294e8117d0049bb6a14641da8e95b042ea186010ba8628042ea192010086511055a9af09e2df254e81dc95109041f0d818b81d884201003e82e1952016676ab7ab0065436049b90cbb6994e414250fd8648043f699201b7c954a0460fdca680699324ec15a84aa541930b04cfc1d904201002badf2a5a810a23f2b7ca86a06192a4ec1003ac3f42a82ad1c42e194e010ba8658043ac03f6a1010fda878041821ea5968146a2e053a12e4f87f50fdca88061d6a4ec1654a93b042ec2dd4ca01b7ca65a0400f20fdba58043f6e9e01282f003f721015162d0ec03fb250100fec9605bd803f7248187c965a04973f6396292d4b59524c2c10a75328055b61d724ec100aba7c86b050e989000e5 0x55a432d9520177a6fa0618032e18e010086531053d032e152010ab3b76775f1a65b93b041fd96ea4e810fdba680418274b61720cba87804017a0fdcb48043f72d6010fdcb78043f72ea010fdcb68043d9df05ec5adbdc1dd1485e532403faa5411c1d018bf53a5340725260ec4c18385019c6554d8eb98a3a9fe5ac1ea8f96b0418eb5e45e0063843c468bfaa48641b54c93b043b4199be08e8db002b90645bb5b93a933323f065005b46b8588698187673c72c1b80e10e20764ac53610f90f882a850a22261c8005b06b41bc91a500ca960045807061d1ce9ca838c6d82fc3801d12a94d2df298e810a53bf0630b86328041faa1ba56c186a953a07a54c8241005981a003f7290117d1eb07876c00edca10403b2a5c11671390635230fdb65804180036dd9014c237b196cc013f0ba9658048bd4a43f6d4e0152d729ce813353af006b818a74ee00b7644058fcdd402594d410b742080418b253f085dc2f43c03cc3bc00628d3a82dd90e010096545057c15f1fe93f02b830b7632804b94538f4f3016e19e2d3218e812802d0c90100dad5dc18352e126a1ba4ec166a1cc2cd004bc187a4e10fb764805fc93d029802dd8d01277b7fdc3a054a95d8fc0bc03f6d52011fb36557d5796652bb2ad0b42108043faa1e010ba8758042fd3985982dd50201b4c862a0551884281ea86219040)) (cond (Nat.blt j 10) 0x4372e9a01200372e98112e2240dcb748043fb2de0174ba83a05d2ea4e81ecba919051e400dca858040372990100ca833041997dbfec6a0436d95201b65c83b0596ea0e810fecb68047e0023f065c801d0c901166008653505a86197a4ec17ac2741261220da654804029950812740dba5480437295201389a29d320ec10feca480436e9d201a4c632a04680d80372e92010fecba8053a4b632a072dba4ec1c65e93b069f72da81dafec6a043f69d201003fb29e0147297a4ec174a532a0402271e71fd1b977d73f0677019418e2062956941a16b558d9f54edefdddddcc1984c01a5d22f6290f33ff0dc754805af98e18c839c1aa193a4ec1b65e93b04ca8186f4fe5dd72e0e8165cb83a041a1c8801d4c9010dc654804e07521080773fada815f2ebaf98b048ec18032994a0174a652a048cc3729d20100d0801f800fdcb40469c6a5db5cbd75418b2631061d55f5d8c7fc3f71d20115752a617e0fb9888bf1d32e0e810074326041d08420119bcc01f2498d9ca81870768062b432e186011a1062e5dfc395984a5a526f23d0f4fe5320905eb8cbbfa5442410cb8328050d001ed505fdcc5c94d0cb864804a061e8186a56a630572061f1dc1cf29f2e1a810fdca7804788329952011818b17770bd6390cb8538049998d0d885a3950c8241984320904ac832e10e01007906906e85d832e19601 (cond (Nat.blt j 11) 0x1b4c732a0508418be72b6c9f41934b4c963a041a2723667e72c06c063ec6d19854910b0429d273b1a42f5ec86219043721d6014f50f0308fc8d01d4c8201a7b865a06dfa99681b7ca85a07a98c82411402ea18412f30dba638076ffb2a81007b5d2a18e812a10b702dd720ec1c75e93b041bb6ffb1e8100b9818ab063a44f40218c801c86e93b043721960123818728b1fb2790ab0dba658052b2e9ba4ec100a81f805f166f217716fb4ca93a05994f00dc98404af00372a44116a232178546320a060ca442c1eda91090618aa46c11f100a8654049b802a1508107f01af1ae1ab14e8d98600c8742059cc62b30fec74806d71d8e8114db4aedbdc2b92dc07225e60e06b86b4536362283721520166f0db53280492ae76d7218e810646f3284ec92b9009b8ab88e1b8803214d4123d0098535040260c8c16b722f6b96bd7ab6fb0085320056f82c8291fe06c8ad01b99b05ac1bdbb9800b854204372d52012c19af0b60db7428042a6df2152816d300b6531050ad4c6810db632804372d0a01dbfe86a072fa15281fe8521904027e7ec2a8064c9f98021d4dc16b70db73280436dd52011a363d2252828c8ac1d4613bb75c93b072dfa4ec11ad427531a06a1720ec106621064028b74b532a072d7a4ec1009cc7f45efb2194e416a60668419a507a22206c674854a93b041fc290842014d20a80b3 0x10b900df9c901870062887d423d042e5787aa061d8b00ec6d321ca813057a857087a932a055843721d2013780ba874804bb8cbc58400b547c0b60002590d4107f4680db43280403746fa0096322047a82c02c4ba11dc02e95181b4c832a0436d0860100db54404036dd10100dba4404ff4fecddcd9cc8c7d82e98ca01ea6f93b04036a6f06b07ba2f42fa3fc512a8dd8025950c156345b85dd7217a4ec134186c061806fc7d3a1be4ec1479dbfe87a040066b0c94d9402e60d817b4069cc01950c41069d82e002614cc116a2f213c2ec0b806189dd9dd1db82d803a54d410b4654b83b04372d96010ae122584c040f374b632a05d2e18e817a101a881a6b0e4cb7e95b04d9c03b2dd412790db7648041c820b24f14a777301af81a672e236c3ea0a30e5cbe865a05ae43a002d4c901132a4b532a042d4842011222fc2ec23615d52a4ec1a75e93b04187a12ddbfea7a049b8bfc6800061c82e9d4a01cbea75a05c805f079cae8d900068f01a6000b5431046ec372d4e011e207601de81a3d0ed2b473e07e2ba07f0a07362ae738060a81a3933e00fecb4043fb2d2010fecb58042f03dad5320ec1b74c83b043fadd20106f0b51bb00a432406d314ca81ba4c93b050d43fae92011836d502010dc5408076ffb1681c54e93b0402bb2fb2ab0700717277fb1b22a532f76b068b86aad321ce81734)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x40068e4fd8ed47946ac3b803a60d0106ac8e94dfcde41821068c01b45ad7bc9b002a594812760ca965804e4a3065bac965a0429036d50601343fae96011c032a4cc1cba931905bd003724d41067a06d44b1fdcfcee9b0cac15ae54a621a058f403a95e426c06bd5781dc16c06c8e8018742ec863a90b05ae49c436d0820106c005f0dac1a2264372596010e00bf370067a53b0300b754604501f815c9592d726128157906ca1785ea402610dc163800f84dad1e51c47a4dc5d9cbe06ecd9419fc3f50730db543804036dd001061941f41ac1a6d3214e810c1a3c2035d0860112c062bc00680e37f6064900321d4810e70fec75804ee0226863e7fe7785be001a838538418f5c76e93b049956f003b73774bd00ea933046f8d99cf0bb46c01c8a00ed5cec02e195010b8532804196106b881c4cdcd8dee56b5f85efedd324ec14b80b74218041b4501cdadf259681b7c865a056a03adee803ad7fd06af0badccc02e0c8810dcb328055844901abe32f06798cd4efccedd2e0ca8113e0610a317950d0ded80258c8c15a322043946135b0f46803a87f806aec5ac1ab72e672e3323bc32c3382818595324ec10f207b0fec658048f56280321cd814a91fc0086326052b03d02c1f804d1c885fc52ee2e30b20b90cb9003298cc100e882d2d3298e8137913b3a50b40b500c9003b24cc11260b8125 (cond (Nat.blt j 14) 0x4fc4fbc18bb0619c18b517f0e816d26f1f20617bf2240680cb16c28c06e881a4d3818e1b2a4e81010fc99d084fb45adef48e90c4fbdd2e18a8110c948b0185098fd8df4d81d72a4e810637c0068b8ff10f1f889e8fb81b677ae2645cc4704ca1b54ee061898d81ba306e84186e061a019366cfb0fa89a87b4bcc5e838c5a07fcbadc0637ba17e781905a4b862a04032e910100ecba504fc50f4cec04387beec86209045880188400106ddcbc82e184201008631404e98916236c3773ea001a253f34337b9271068f0a00cb9330403b2e1c14653e307e06ca86a4032d50415e05e4ecb4219041861060ec192906dd0ef41b6016d13b54b863a05532a4e811bd1387ab3c79cba6a1b24ec137e36413a3e40dcba7804042a067cc1a657b02683bc060e18917e01952f1f8b727f8ec10dcb528046841b235b8cb4e32b059e418fb32d01099eb01cc480417e060896a81b6b060c01b372776820689de88dac193c00f8437261601060c97f004233e31f21b87a933a06cb9dd48ace2b94b37a7060a57f4187737e06da81b68060d41831060bc18fd06cc81d90c60107c3f43b02301b32b91601e51202b1864c93b041c048458cba03f6e9201dcafe9b06df7196813e43b433d06580c80436906598adc3b11983729d6010feca88050b000a2127874a93b05de0372a1e010ba754804ff29d724ec11ee 0x1503b418283b9063d81bb13e006eb5fd018a806fa4285312406af43ccf883d50b0288f951f10e04dce9090770a7012841bac7f30629c1be80a00609c3b8ee018f50ef06f9834d21232bf4332640eb22c0f0368001a724a04818263b7063d01baf183b43b8c9c026194012bd4312a742d1bd0c1bc4e06f0bd81c819a31f81c7bb2df996c1229010f51f4f06ea1fbc18a306f901f01823069e83fa1960127842c3b3063c01bab654e93b04398ee4c88c0fd1752302ec3315b10d3fceec888d88f9489c6a4aa4ef8197f4754312f213037dca6e93b041bc1fc04394792a143b42932f1dfdc9d1ffcec018ed2d6bc2d4c82014261b6061f81bbd2ff243e838c2d0edc2dd0ca013e26c3fb21e010781b30b8630804bb0018c8041065e1e225681d50e81e86a4043347343227b4214237f93aa0639c1ba22fa061e4406ab850be0e02419bb4ff17f00db754045816912f11f19d81d01bb1065d81d81862223a4b762a041c90dd09c19b332a4a14b907600ed4fac19aa7f4011bdfd4ab50841a780bc50032e51c11670fec948044061ed99d8ed3fc7987957fd9951e41aeb0dcb7580402e1d401011a8f1637f02a83fc069cd9099917f93f078c04294697ef2a738032e11c10fec848051ec02e194813f812800cb64504372d0e0100b643204032d91c100c6545044e8de09a41873061b4193b0669c197b)) (cond (Nat.blt j 16) 0x10c3d01aba06b5bf060fc1d0bdd1ac5ec4983d86bc6cc02e14c812a967206fdc18fc062a02ad9a81be74e4064a01b41b3606e012dc1a41a04e4183d0722f54691793ee064ac1be608ca02a86c418fb2a8671012d91d81a0484183c3ed064a81be53f406f841828062f01bfd0b506fec1838065e980671382f44682be22f3c80f23f506033e12258db15d17b1590ac872671a20b747c46c3b81818f4113b0c94dbc18340bf0e01a54a0dcfea7a052e4ac02f5d7298e814ac012cd1cc1943f818393ea0649c1be23f12f146522c3055418b906fe03bdd0ff369561065dcced306ef8182506fe82c95c4abd7a4426417f0b44693b50c18f1479067d4fc8480484183506406bb8aed28d4e53ecfc098c2e019fb4e31a153d0b73214ab4617298e81222011c52c52ec3f0ca0cf4d89885284006bfd1c12c018360620fb2ee4623e7064908a4900cb754051062d41bf40eb643ecd955b419733373d2e4cd802618dc16a87c4c01bb72b6066b819b296521090419a53243390b75218045997b96fb73fa1e81583fa1d601133060a1d720ca812a4001a794684a868182e3bf063f01bb7383ccf981bb37fa062b81bef0a732f6a2065b003ae4cc12e54392af52b754b93b0463fa2b400a75440419a9065f46ccbf01ec406ae08e9016fcbea65a052810f0784a804e4e987884e8cd773faa28101189288be43 (cond (Nat.blt j 17) 0x12be015894881bb13234e61e4b64c93b048842a01ab133006df12c53acbd86b11a40261954106ab80372190164d80026190c14734704723819362c19b812df214e81066b41aebb65c93b04cb8be8be401fb1f40b85308046a0014c804106997b21482413662fba74c93b05d2a14a8132dca8e95b04007b06fa01aa253e2ba00ba75204ce8bff29fa56c12660037190a010db642807193a4ec12eb001a7b53706ac41bbf0076430052b01b6550c8241438001aae06ef0800ec9530403254d4120372192010dc862805a812981a38432510b050accddda405244a806cfd2b81b2706b42c065a0800c985604037254c100dc8530437258e0155da3b2194641ec95109041abc012f13f41910941961642e14c601070fc5a92994c12b01a6a42f52600ca9530524a70ea8538043aa18e0100eca810403fb298100a865104c1c34ee061f8db2196a46c127a7750080dca638043721ce01ca6f95b04fb0193b00193472463a952a041877fe95219040372a1014437218e01003cd0061cdbfc04ea064b81a384f43f2520142ea18e01a86c95b0403aa194130192501398fb802194dc1068cd3bc1a6947b00ba8530436e9ce012af74a853a0402a1cc810db74380418fa3ed265954e93b06df218e81c86e95b0400e40ca8738052cc18f5331260012e818602f846c06c115a8223337056c0f4012e41a81af4 0x42c41b6c146cc032a1c811a1ea55281016ac3c92cc1b2f070f46ad4ac1abd4b1142b81b690a747f067bc38f2a19464186a954a046bbb2a546410169dfbdfc5facff92a21aa50e8117bca9e54b046a805a406fcd2b01941b28070d8b9c0372a1814700168958558002a5d081070b43a01c3506bbd6acc9dadc02dd4cc107198cd52cd1952a01b24070c94c14a9490a901ba35b406eed7009543504900e9530041b3200e5435041ce0402c0e07b30bdc62e057b064bd99c1a2b24021944c16f67fc076430804c8210e542c1b7c843a0405375784a043d0096533041b2b072e8196b071b56ac1ae55a106bec1c290a6066c4bf2df258e810edf2192810aa0706ef066e53d51a41aa707147b3a77b9015d321b94ec10753ea06cc5eece94073e1002a1d0811f8061bd6e4294007647d74a952a04ba4052e00ea9530403b2544174a953a051e02b0056a06ee54a93b87b13d0bfccad9c06d42c51c8b06ae15d08ab257a4ec15e70ad06d150f4bb9d217959b4d066e41af742a225391f4c9cc94c98733b2e3b7c654a04006ed949c1b6e5673362fc26066d1b20ae06fec1ab356f36246f201ab557106adc1bbc06ee8036e55c11f83fc4f64f04ea1e706da41ba11e8070b12d818cef401d8c881439007632404a84ba5b4682246035e06682019b406bc90950908811e111f43201f574a832a0419652bd))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x42e19f94b41aa45a028622053506f534103990b83901b2e06c801bae0ba8328053a72a3a4ec17805fd071b16cd7dc5914942f819ff067d42ea15201743a14adc016e97ec9a85881b7f528069fc5072941b6952e52306b0a74fd184fc4d01ba91a622006c9c720942928b016e96e57e85841b686244e2068c93855d49f09a509d3801ca40fdb718043f6dc2016d4ac98d4801b7c072a9a0f04fc525069f15e01d0c82012019c28d3e619724ec113a12f06e906847ec1b22532910b0729ba56c1eca9109050861f299281642a91b0405f0070fc1a283fd1374f80b106cf87c149419b47d4901d0c42012403fb150100ec53306df14c281b7c531a06df14ca81005310106614c424106bd02b1384fd860b41c8253dc05e7070d879d612e4ef0a80fe5328043f94c601068d41af10053103042a12f4fcbb21442410af642851b043fb29a010ba6428053bc05bf57e12606d8c18c1b2d5e94a7067dd2994e89848b8fb03f6dca01b7c932a06df259281067070852a81c75071dc1c664ef4e4071b81c3c00e95330403a550c100e6533052f50b161c18820bc06ddc2ec1943b9ccc19fd5394ad0b5016e01b3c071a9ff818200dc8328050bb23fa4e812f30fc8648043f218a0172e7f85344ba06b9805b30fec868044f480b86428052cc47f9642951b0509cef90a4694183e1b5eca95090405ae0f54b6 (cond (Nat.blt j 20) 0x41b74068911d81a68429ff6da8115bce9ed94a810a7210805cad4c681141a3206b801bfe0019ff32f1b14a165d2e54e81a7b954a047205a4066c06fc002150d4157351bad374b853a069ee1528172b651a0429cc82010a74328041b30162001cb412620f32538d06ad41bf3301b230fa720805cad4c281001cb1070d19886a41bb066c00dba750403f6e901528073e41a7a073ed1a003f72d41070d88bdd9559c4801baf5ed6330fa7328069ee18e8137aa7dc86a043f69ca01a7b532a04606aa818a0a7b853a0419e9cb8e95b069ee54e812f701cf05f41ba466006e990943c045a6071cc1c715b457b5b25ba06ea01a6c079a7b832a041cff0fa7218041a20018cd7c85e81ba13e856632c63d53b06e8cc2c2e9d0a010ba7438040369d08100ba74204fec036dd1814f53625be63e4355e24ee73006ad819b6064b15881bbc865a90b041863139063d418f306fac99836d0c201b4ca32a06d3294e8106191a890f005e862906fa45c01b7763300dba70043fb69e01072eceb5cf42a01ced3bc72d4ec52f06eac1cb90a64ef4ee56a073801cb1073887071893e15b03fb24e015a206db03fa4ca01068edbfc1963065d41b210b83208041aa406ec90cb254c82415a3c96421905df01c805e11685fb4e706dbd8ad3a41cba072f16dc1a394e826c06e941cb357c2a327042e2029003a54dc1 0x16a55ed1a6071a41d77cbea86a05da83faa1a010dcb62804372d8e010dcb648050f01c6e06cc01bec0ec64b853a05795863f62b851a058aea46811b9851a90b07b2ea4241001cac6ba67a6720728ccf0aa88857881c3e4e237a0bb13ecb8e54b0565bf4e7201b351b506e8c193b0b864380721b952c1144c418fb064856e06c832a50e01a86e54b07aa7d52c1232019cd3947216b8ad4aec06b2072919c82ccdc8a887e56e81d644ba6320b8432804182bc84e93b0461aa0dc8428046c44f210a546c1071b3aa5442410ca95380569cab8ad006ab66b6635ad1f25b34b36391548818f3632910b052f01c681b6ea8651907faa4424122601a9d99999d8fd6a43dd4805188942ea59201fea9519043d80071d9a91990294d918f09d0bbc7ac1c28074d92b01bb606ea18913edff8f856985f93f6a1b94ec1ecba959048802ea4ca01fea950904192e019fc7981bed6a9567074e01ab9566074a43881d694a7061071d9e941bef0708c1d317c181e2cbd01f0bd81acbd41951c91c03f6d8e0108cf907f606380e06ec17f997f85ff001c740666fdcbe953a069ed952815ef08ba5006e9cb019e81ce9074901d285a213b06ff802150c4106ba52d01c27501b3700b7433050ad4c281cb4e93b04fd40675073901d2906f8d9fcfec3d94f41d2e06abc01d4c981074bd4ec2dd5f04d41be406fe018ba)) (cond (Nat.blt j 22) 0x163326f074883d06fc1db51ec5ec5a3072e4a06dec38830a4237473064ec9cbea83a041a4e807064d00729065bd8c41cad0095103051b81ce613223406eb13802ea5520101b99c981fc646e0c4065001cf76e572526c52d0e70a72fb7215eb6bd2ed076e41c7372f4ab1a6077ad7b41dbe06cfd7cd7b01daf076cc1cfc2f5060acdc18b4de848849cdf0dec4a0186506c1b92690aa257995f41cb3070c5713162b533101f8546dcb6e95b0402e18881062009a41ca6076d14a8a816e87f05dd8dc1ba66a201b85c858a41ca5076cfa9be56c107922c42b651a051f94cbea64a041ba212e67e16e63301bf41d6c264072854942fc1823372373073d01c6b7275e5076d97901da7076ac1db14a317e0778c1b375eb07f2f30fa3742e56b50ff120060f419028802550c4100e9435043901cbb0f40f5da8e93b05bd97818886ec32a18e010ca8648041b3c5100cb63280403b2d941cb6e94b04606d96a17a4ec10728836a15201a65e93b0539018ea06bd13cd480906fabaa3e4ec1001ce70b9237071d01da24f833e5e906ff3e54c82414fdea8f95b041ae612f00b6422051b32fa5528106dc19b06fe993a4ec11bcdcfea6a0406e9074e01d7d070ddbcd1bc5a81daf5b1076881b235b75f11aa071b41d7b4657f7071dc3f6d8a010fdb648041b3706fcd78095ed6672878faa14424101b941d34 (cond (Nat.blt j 23) 0x106e801df4062f8193214a33c0f8066a019ac0dc721804ee84c40329c8813ba0f4062901c761f16e40ffa7c864a0418bd01c85d89bc8aa589d0887b01cf607a949d41cb076e5716f44f6077b0192e077c0372dce01077e81dfc66906cd41e3707394a8c18674734f33297650819a73b613e3b70a80628407206f0572073f89b02e13e1bb1a0bc01cfc1d316fe6ff2a6077cc1cad7694e51e0078944a8cbd99c1ce35671215f5627626074d81df8077a41dfa06de41ded62d0e13353276c19a51cffca8418b756c0dd8c2b41cfd26126b0b74f70ba96380580a50ba6322bc06e889cc02a4073844f8784ff5bd4c941b7762b077e01def63f275062dc02618c4106e81af18c01bb40a30ba8438072a3952c101ce41da86f92a0077b41ca77634bf1ba077fd8841df206dcd89c1df4070e58fd5843ec2eccbdbc5cd4c859f01d306203a46611fa072f41deb1ed1227b33c1da463b27106df58b51fc61670b24f100ca9340432a552010ac5ef4ee06eefaa0c824106e5636b6060564b64ca3b041801b3706613a1007340768dbb18d9cc09ed8f07d41cb80779819644ea56156206cd81b2c13917500a85370402a14d410ba530804306fec5a48b458dac590ea46c1001d260f86e772b073b42301b81c81cc1d01d406302750cb65180402d95101064d970693a2742c40075e81cfd6eb72b2fb272 0x10706a001de52ad4acb801ce77a5641e32078d14b41ee517667f06f01de0afc1ce67a4078b1e893f94947e41e3e49fb98078c41bb2099b04c81bbc2b013c73036e01490af81e2b07395e853f47e01e3d45fb497a35c1e30078c81cfb4bd070f4226d065fc2b0cd0077607794af41e2a07391e813f148c7dc1e3c7a241fb16078bc1bb0664078c48071d99f14a9fd19f88dc1e286f60cdb0253952112d06f980775077901ce37a152967d2365a306ddc4b5ba44c03f04b007740778c1d657342bb07389e814078b41e2f4ba071d01bae5287f22ee3bf67c23533c77072ccbae95b041819d54ac6843b018ed52a64ba93a05932a4e816fd57e0fec6480430a1073f938c076f076f8ad81e23072f5de53d47c01e3577b3c1e2806ea58f548c97ed061d59dc8c01cf3078841d2f3e416c3e63e50f418d945a1dadc9c5a58d4a9c5c41bb307611bbc2073f4ef53813ac1f82ad3b4307f07c07d0659c1b710719d5f4067006ef81c7a0a066757c06d986bc2c02902bc9836ffa9a810aa0a0005a49890ee0ca810a032801da81db9061c0efcf801cb87764fe3e1167281e2306e9057e867222b072e84d83b94a002d94cc1066073dd4f01bb90da7328044c00767726074e5bdcab81cb5773337061b41cb376f62c66f073ac1df94271681f1073ed5d81eaa6f927a0dcb7280464fa078c01dff077c01e21))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41bea00953230403a54d0100fe955041c213226e327c070ac1ea3074a5f9403a5cd010097323054f81e764316303e552f73d077d1d8c1dbc0fecb28055b49f1af094fb063d01c68063c81b66b7c832a04021940c1067d8036dc9010db7218041d8c4201069fce0db210806cb24c68101f901cfe7ba437239066914a807af077f8bd9adc9c1cfc1bbb0669c197d733077a9ce41cfd7b9073fc1e61071b41b7167853e0d5915f99bdbfc22a92aa066949101aa706a84a6b506884006b814a54a08b019a27f223e43657a764001dfc7ad2f46b567606b841c6b73d06ee4197f0758c9b819a55b5441cfb078fdee55841e37066849101a7f07642180429d086010668458dab4e85d8c0077e5ea81bb65b238bc41cf87b653e078d0197e065079d1ac99cc1abe06db09ac19a2065e01e3c6b05b80dd88e80589bf8029d090106a844e44067e406aa6a906e8019fa076420807fa4c4241069f807a57652ec6ad063ed6b494b7666ea86539054d9cc3b2ea4e41fea953907faa4c241fea9319041e82ea54a01067cd4864c2c15ac001d7213f72f72b5ac57701df01deb73c2e3073a859dea018a23e7078c1e99489a908f54a47f41e627967fa7f2714c01e3506ed99a8500a8653058f17cc1d2972706fac4c96a0308fc0fc44802b469c1ca76a15a907601de92b14b0b841ce87a6681e33078d54b81c7a (cond (Nat.blt j 26) 0x15fa076075d81ea4065b1dc81c70071a8bb818be13ca7b843a0462ec3e71c1a353b97a9244fc2e000778953e024cdc1d7407a88227e0cba81d22065a9dc0007785fbccd81d73273501db83bf074f5fe486b707aa01c2907ab1bdc1d3f5f7666324068dcbc44e49f01dad7e313d2f21b23281b36f17327a5001de0335074f1fe1ad81ea7070a1ad41e78065997ed7f019626bc6f4075c89c01db73be079f17d81c81d3e07a801c3227c6e21b32e82e90da7428041967068c5db41b7d07194ba468437210e0113a2ef3e2ec8421906a32552817a20ba84280407e807a94cbdbc01d6c079e9de1dc81bf4460066d98fda07ac01d766bc30d381c2e2752c26ee10b88b8c1962068b1da17e8b9007e77a72d7bc1accb81d357f357b079c4193f075ac1e79073b41cf97671a206585da0ef5dfdba5980594599dcc59faa7d4ec1001e347e5078a1dd41bf15c1d73257b41a4cb01d3321fc55e41e6f064f4fc54eca2c1c2b0648d0f01ea243d07ab5ae58f1bb4a9819bd066cc1d69079ddbad7cc20604c1a255f70768cb849a9d946801b79064fc5f44eceec07e47a476e0779d49c18fe5ec06832b074c9fc01fc1eae0dcb708041f2c0759c99c1e750095316041a32069f81a34172a7b862a04eddde44ddb88193b13f3e076176d009431307d50c424123912a12c001e210789def81e2d401d6c76e 0x1076d43fa55201072d1ec1d9418ae6380b45a90b50697382f1076f90398f81910c81c321e83ddcc8d00060bc1e7e7ef077e0dd81d7d060e41a1bd81eb96370b37372f007b841a270688c1a250730630a9076f51f479c1bf142506c9df9c2abb24c4241288cea1724ec16ee2cc42f001f63069f819fa73200182b077f58cc2bd6902c1706cecfecdc9ccc1d7b071dc1db906d956e8037219811ef32432562b081f61069f019f8730001e78060a5fa4dc1cc41db76f206fad8c42b56882b81881df407880ba81ebbecb93190486364c1c20a85b93b04284032ea10106bf8fb8287aa4c4241eca853905b95972a4e810dca86805090006085f84da1ca41daf6ea06cd41f34075bc182b6290a557a0a6688a81f6a06afc1dea6e807aadadc1db95e474b932a056b1d2e14a81070c41c2d070aed7724e81b5ca93a050901be33ff425a85c92b0453f23e47b422174ba82a0552084281eca82190401b8a74b93b046e17b00624281bf806fd86a87edce5eb000779dfd41dbe3e533c0758dffce6bd07ab81c2f6bc079fc8e01ebf07ac97f41e5bf41d65065a5a067c4196d6e3622181c3b073f5b6fb623074edfa46e0266c32a1b9068f4bdcfac1db37ad1632f832d32e001de67f4065a01dbd3e433b6fc070e1ba032642ee2652f686c953a041db12f6001de43e233907581ff1ae41e7c07a81ae81eab)) (cond (Nat.blt j 28) 0x41a397a67f9765724ca86539041b68467eca953907b2a4c2410e20e300183f7ff3a6076b418696670e35b80e407872607ba4a881f2907bf1d9cd7ed071ac34b7068cdad8a66d081ded068ec2d95c5c802f17c42f4ef42f83804e41ab3001e30060f9ff8e941dac061a01ddc941ee86667ec071a81a3200fe935041efa4b56b4219ac1a2b76326607e981af742d07981680a801f270e1077841eef0a10a2066d428c1ca3070dc19771819b77bd072e4ce40250c8c166e00e9434041a7d069e41a7f1eb76c07bfe94109050c1fc8ad1cec32a506011b71a63b70018386600bc2a81ae0064321050b47c9ee00060d9fd8df41da406181bf41ee0068a89e41f2063e0ba076e81ee8075a01d2a7b60c1e80394c8c1074ec19ad066bc7c1ed90adfb5cddab86cc6d0ecc6d41c0007a8c18347f437b73c068981dea2f5068b18f02e01ee6077881a30073c9bf41b2606da02a42a81a2a1ec42a7ec7366f50b10b23b20b30b40b60b70018330789508d8ec2dd6b02e0de9cec1ee57c2074fc1d2d077841cf15e206c94cb42a01a2900183207a841e247f263a0b65ab0b7781dfb42237907680183c06b6fa07bac1c6c6f9077f5ce8bcc1da2076d81ee42018b0062d0dd891f732c32d6330eb1cb101c64071801c3e0c1cb67b2767081ca21e91fa63f775660236070a913234340e200183107a80de01ee3 (cond (Nat.blt j 29) 0x1077ec1f29ec95309041ce27a327c073e9eadfd80061d4183440ef01de35d8a9ea1990187f67d0f95ee0fa0ae73c07bfcae01f3f77d077941f270698c1a692b977b6a3101e23069c41bb3070dc183107ac1f95ee0182b0dcd9406ded1e95eca9319045b81ae801dd5dd01a6906b943b41981b6b001872341a607783b907780187c67a0f65eb0f70ab2b507cf05081ab406ad8889dcc2c818287b50044d898ee01dbf061ed9e43d57a83d82a9ce42d5dd41df52f3301a3f77773807bec1a6527a07ee81b2b660077841c210c18277b47e122507ab83e9d0a017ee001df307c85dc5dc019e9070f5fbc182b36b37200182c060b4186e3b507c882a5d5201753932b041f320b01c1dba061d99d03c17943c4295ccc1ef6069819e81f294e46e339885dfc1df007bf95f9b95ac41b6c1e71ec181aac2bd0ba2bcca931090419e546ac54310907950c42410aaa86c54b04b8d1b4b9000619c18273ae76f1bb2e0078951b0af800609418663ad076d085fb779061c19b83a96fc3ac1fdcb41ef02a907cc01f23077a81ef8075e01d6a07581f99af440aa075b81d70066f819e02212f27e72f47a93f17fc768a86c53b051a8ae72a794ec14ea0018220618cea9dad9ac39d6f03a01d3d068d41df9076c455f8776632061b41f0a981f2d076cc1ef5077c41a3f06e841d217ff06cd41e7e0b87b3 0x100b8642041f3a074a8182806fb01864072d9be56881cba00b65420402d50d413ef073d81e346ea078f96c01d6c00ba91305ab44a4036d954100dcb6605a90285d901e7a07e068b552ea0e8146a06ac82a81a380a1066a12901cae0018a107bc1aa4494fa1ea4d881def062ac1df15fa1260ba76976807ce81cbb06363667070d19ed4407af01caf7f1b76c93b053bdf8ddb9ab418367a66ae3b87a2072881ce42a5774074769078e81e2e08b073b0dd0a9007a006b8de8d100187e0da984897dc48ca072a81de464f941dec062a02ddd941f2807cede981e2207cc047f97fa073801baa06ef01bee065e1dc81e2c6ac073f89f09f5ff82a190a01067dc0060f0187c6a41205f5121201ca8077881cae5cf8c1dea062982d5d8c1f267a4078801f2e73d078a830fec95805fd9fdc1ce906fac19756a9073ec9e9fecbac19f5001839061e9a883f97cc3fc6072981de054f841de8718bdeb418a40b376207ccc1cb476107c91e881dfe072a13a5a9daa032fc77e08ba8c98bacbb4df50941e3837c001838060e418793e0077f422fb141ca7501de70628da843f57c83f82c9d841f32072cde841cab73a07d85d9ddfc36d8b9eb01f3607cac19f32f17f94c1cf72f3001838061e0efc1de606289a803f17c43f42c5d801f31072c9cfda62d101ca64e76a57a0072a9ce41e26078c83f802ea18c1))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x167c1018b207cc54955a13b03b2dd20162356c00a7546045a80063cc1c79060a81e2307ff01bfb066dc1c2b061d719484241060f0e066d019a62ec001df5077cc907cb018ad075f41a3506ed41e7d001941dac06ff09062b1807caed7258a81b5c932a058864c2c1fec9309040063ac18f5079d41c7107fd01de70778c03260d41062981f25b5c963a041ded760775076941a2b521630b0418b43400639dc076e4282c07fe01c6d07fc02835071a41ae1654963b050e81f27077801de2076f81dea0da521804186d53f73c076c419f5283b21960100c863307b1be4ec1daec65a04aee9f6196810a7521805d6e0ca814302018e8062a82dd8c601067fc047b23e4ec1b5c832a0436d4860100fec85041976572001df563d601abb0082c9062dbb2fe62c1fecb83907fb2e024107bd01b3b529ecbf53b07b2fe0ec1076dc1daf078fc1a6706fb58a9ee41963070cc00c1e7b00207a980084c80081e6f0018ac07becfcc1e307b436d301c22067d81f2162406a902076b01da60698819b20018ab07be9acc4bcfc81dfb2c307cf41e2f074b4182b7b336c070841f2062306a8c406fbc1867072e4dad9f9bf16941cbb18fd01cfb078e452096ac072b41df9062d41e630b26b966e08186363d4a16ee0b50b46716a00e467f67d00186a062a81ef93f1078b8a7b236b070801eff62206a8802d95001 (cond (Nat.blt j 32) 0x1063dffb254e41069801e3406cb01ef0077e01fee07aa019646e00c69c85d4c28107095b801be906e002b4df2df254a8106c1ba0019360ab0a9063b01cbc078a168c186da8b865a04287a0799428665a32bd071d4d06b8c1ae106b941a7f00b8540041e24078d01aea068e81a32078b81e2a00fec35041b2106b9c1b2b06ad41e2706b95a077ac1fb1063bc1ab106abc193d821930b041be64e807ae002a1d40107db152e086814e50a0dc36e9d601b74c32b04187e0db741804372e9601417620a041ab30a5410804007c07de01929072bd5d81860078e55dda883301e2967e00986350419b077f67960007a0649da8018bd0b1072b402a194816655730a0bc02e14d8100b8634041dbe068a81a22500218c0c1077f41df9701afd06aa419b35330c032e95016ea53706b914e01df200192107406bec1ca7081b25079a41af10679418c18bd62f07cf13dd4c00073064801afa066c01aee072982829070b11062f151d8868107ce81e6752e06bbd3d41858b40063f81c41cc1ca4060d41e2e0a09c18b400ba833041ae56e5217066b59b8d1c1db9070a41c275818b906295906507ce019b13d4b0bdd3cc19bfa76b83b05e7d1b84078e8199dae0ca814029d88601380063e41c7f060c01e2966a0a08819233c1ae7282dd88601001a818f776ea5b832a041de8071f0185e881afa064801e3e 0x1fec910904830b0a1995c828687ae9724ec1ba8c91b05e21a530a0402a08401078da086542c107c9451bbbac953a040065d43a81ee3065fc187d06d9c1f310052101041e3e06fd1be428286fa3b86fb1e1701c60078c81c2007c8bfb2542411b7061dc0065c8394c33e74282407bd81ea4063c8187a07b882f43b2dca0107d0a0ec1ffb5e8078fc369c8601763081e7c07bf81e2e43507188bd87980065bc1ae906b9c18f032a001fb50e30e1065b99061d81b6007c901f7d218ac02ea4cc107ffc1ef1079fc18ed07aec19770648c1fa20b806ff47c086a4c281070e81c3841f8c2a1c86011b806ff441af079c41ae5ec9f53b04ee8eb8c421630b041d54fd78018ea1bf001fb70bd0bb065a0187042906ce81efe241ffa0b307bd81b640789818313c1c3a071f07486f54f81d01b3e063a45a86f8007ed819670ba0bc48186f42807fe418fd0b206a941a6d079bc1e6107bd41b39072941abd07894183007bf41923070e41c7b20e1bc4a464a852a041b3c0dba64804b0711671bb063994eee9b256c1101e41bf41e721a650a06eb254a8118007ec019610b40699c1e3b301ff3061a41a7f079a41eef077fc1c331b606cdd0881b3307bde61484241060a41c740ab181b05886d818e1536077e818f6bac932a06ea324ec10dba2180486a0c28100193b0b00618c1a790798c1ee906ac41c79)) (cond (Nat.blt j 34) 0x44065d52181f6906edc187c23afeca939048e832a54a0123c0019b8272a1942415ac07294182e00197612b066d81ebc107e87347c432a4ca0117fb2a56413a8060b41ca2060ac0065cc4a019b310c2c1eb33b5077941c6107abc18740ea07d84196f07afc186a3254e81065b09333327060affb2a4241060a0e941c7f001fff123251c44079c81f660710ba8528041d350a1841f3307b84192f062c41b2907aec1f3d079b41878072841ce322406e9592e14a8107aa01eaa2ef2bb473067c1db00066b4196d12218507ab4ebc02ea1981074c8187207da01ca006df81f3a076f81ea607aa01ea4061b4187606ac996e0ca81769067b419e72bb00feca504007fe01fa40a20a1901efd4e107cd41d33070a52d40066a01ff70a3d81cc18b04690c1ea8071a9bf428630085304041f333bf0709c1e710019a60fb0f90600aa071062b82838064f01b6e76e181ea2079f8507cd01e643b1071e07ed92e0ca812e646a763067943ac3515ecbbac832a04c06800283707bc419ad72972a1ed06b1f00019a20f70f5081c3007cb01e7e0b9064f90064e1c0a610506d07bc019ac062a81eae071e0d079b15e01c2245c9c18a60019a106c062a41b7307cf4e079ac1c2107cb42064f41cbf06b9c1f2f07aac0066803cc3d419366829002a0c8810dba328041b66766069062983a428ec442cc024c4041 (cond (Nat.blt j 35) 0x1006c003fb25410019f9062dc01a900cba910401ab17f00282700eba840401a500cba81040068c46ec0068c1d8801a400fec550400a0d0036e5541005f0032e54c10019e900ea955040067998d00068999cc00689578000a1cc026195c100287100986530400688002e1910100286d009864504016d5eb0019ba00a9634040067e43d80067e002e18c810028650ef0019f52f30030052102040067c82861066c859459c1ad5381929063e8192a07c8829212c3ac5301ef20690c1bec566078901eec07ba8193006be3b2be4ec16a706e9c1a7f76a7621391f5201841c7b00283f066bc58c19f0243a41ef00694c192807fac1872073d8276906e801ba63c1af607ba80164066b819ef069fd22c1a01927201fea061c41e79627128137071e41cf52402a18cc1feca639057e837299601b5ca62a06d728ca81621a90b041aeb241ee3200067a04ecb063fc1ef80a3dc183f5bb07bb1d84186f0f8069e1ce40066984f019e706684181c2968802e99581063f818ee0b86528041fe05baca86309041ee00fd06ef82e948601061941969073a41ffe0f886a932a041ba80b86218043b2952010f4a5c962a040066f8f08197817d201f6c072b01ee8060d45e80065f44c82391079fc1f7350183b203c81f6b26006ccc187e0a2f08f042a7004c4197c28d401e7e07dc81d621270ec93280419c1ac28a5 0x106cf41abe001b3ca9b863a04006ce93f8006ce696e18e81001b3775b863a04006cd692e18e81001b337f7001b32725001af054a963a04006d869361ca81001b2d36d001b2ca5b862a04006ca9bc0006ca5bb0006ca01cb8001ae60739c006c990ae18681004cd52884281004c41de2004c196484281004b819bb009cffb29da41009c45a40270feca85904026efeca65904026c13e009affb2d8e41009a7fb218e410099c6e4006ac4dc00265079900264feca919040262fec951904006aad19c023ffec931904006aa0da4023cfec531904023afec921904006a8c1933001aa2ea9521904023507ba00069fc1ef1008cc4b8023216b008c47c40230fec530904022e13e001a78431008a9ab402291ab008a19a80227776001a726e1001a71064d00224061fc0223061900069b832a59201001a6c428007fc1825001abd0d87548040069a0196e001aa8066c001fa367001a650ca96380400698cd9c01f6779001ab40d87538040068fc2a594e01001a7e066d40069f4f9801ef337007b8ee80068e42ea58a01001a370a965280401e97f5001a754e5001a330a96328040069c818e9001a710b86318040069bc2bc0069b82e194201001a6c0b862080400790d721080400773f8001d829884201001d021884201001c81969001c429484201001bc1862001b818f6001b5fbc006c061ac01b10b3)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1061910ad8c6815ae162005ec2ec3b04a189c01a50a6c06c85f41b7106cec1b6f0a7e81ee107adc0326154113112807ce01ff60a4e04b458dc901aa862b069d41a65073f01f7000652100429670a5843b7f14c8241420c953109041c21068a83c01901b3d069e02a3b74b952a041caa1740a0c16bc1b3013c06b9400a9b01fbb1750a3d41b3f06dae4fb24a814e70a7cc1eba07ac00324c84107cc41fef068e43b8293106edc1cad069d018700a8dc5c41ca75ac0a0b44e41b2d07bc40081fb817206da01ef607de85a800ab882ae417b0a698b07cd428ff101fe1077c41b670e7a86c92b041b6416f0bc0f30e03ae4742128c18f02429687330065311041ffd07d9c292712c069f5907cbc1fed0fa0a4b41dc282d5b3008072b82a77008632104021cc8415a36f6064ac28e42ac164077ab2a18864106cfc5a82dc3b82ecea6df2a4e810093103053e03d02d4c42015ae7f90a4c05981f6407ea03ec00729c18e90ab882ae013f1316f100a86350428be076c0a9801ae37400bc93b002ef2f22e900bc7b2be62c100bbfb2fe5ac100bb7b2be5ac100bafb23e5ac100ba7b1fe5ac100b941965001b3006a9002e5ec9fe5b04006cbbaa7f16c100b87b2be56c100affb23e56c100af7b1be56c100ae2e32a5681001b64061c8006c881a7e00adfb27d52c1001b204ad001b71bad874a040 (cond (Nat.blt j 38) 0x1682ab30a694296f17a06b9c4a591720aaac3e43bc2aaf1e54c786ca95a042ed3a83b218e0100b8546041ffc0a2887a55bba1be56c10086437041cf23cc00d1231e0fea86590402a1954113c12b725078b429b753e102afa07fdc287dfe94219053e41b780738002990d415670739c32800a6d19b87dc6885e81e78566089073a01cee667068a00843951b0610ea46c1068941ce1071c4187f43b851a0401ba16c4bb0a1d4187d5fb43ba91a0559c4e401b40f412516a078dc00acac6f829e90db4318057fc1ac018c40c113507880186c1770e742ba91a06186a42c10a1d0006fcc1e43edbd41dfd079a41a3f065b800ac846b44984f5d1f4685e9407fd880a8d41f6e07da81fee076985ac2a29068dc1a360710acbc2b2d1aa1ac0a0f01b700b54318041a760bf073fc4e0182906c9c3fb5d20106c975d7a4ec10c19363e9b5ca63a043d81df800036dd581071b01bb2062c01aff138001ce71760aac86c85c018fd0076320041875730006320205ed028fd065901b791a47660fd081fe5075f468c183613006bfcca40137069fc296c0c4bc1b848438d4caa42c1068d81ab90a09c1c800a5806847a05882a660b40a9a868036b20a0e0283407d0086436058d98cc1e250f1004cc1a7b0a5a06ac1aa00a9b05fc1b3a06bbc5985068cd79828241234bb06f863a91b057a41def072a6db294e81 0x1842931b041b6f06fe02a2000a84220479a1464c2c10dba42805cae14681bac954a047d869c4c400aad1d88206cf8d81de41d7a07dc01cae06c948b829ea0a288007dfc1db506fdc5a8022a0a8d4b26017c07d8018b2078a01e341e11ae1e91f80abb029be0a6a06cc1c64181bf40b67733f6ca8631904fe02b210a7cc29ed4a717f0a9fc531090403b25541a86ec5b041aaf06fc83a42a7b06f881afd0ab804b81d301fa0a2d98d41bb61e207de801fa13f16e0e50b707a846987a829f312d629310a047e01ea8642931b053f46fc8ac58c1dadfea510904183106ec81e6a47400a9436043c802200a8ac8843078a89f16c02ae20a6d06a41af606ed81f3007ee8aa01af10a9ac7d9cf019a60a6f81eb06324740a6f1ac81aa906cadaa08e46fc18b81b40abbc18a80aaf81e24076a01eb23c18ba1f406fa86ed642b931a0401fe0a8a429f5070c07e868c2b670a323a1e00a007a0a9a4283c16a06e0a1c8e06fa0032a18c1071d41ae6062d41fab28585d988a06c069900a28428f107ebc28330acf0187b0b84208042a6d0b71f0420a84c92b041bb312306e854e615324ec1101bf6069e419b000feba506dfb2168106494006fdc1cf5066b418690f1062d7ec85a0435d4ca01001c6c0ba8738042abe079a41e6b625a8c963a0400ace85d81d88b41cc6cc1b4282f0610a19479c2b381f21e6)) (cond (Nat.blt j 40) 0x41c650dba628041a76a6b953a04308cfcb1f7065841c40071881f2e0a499cc41d7e0a18077e901cb4adc8c6db2552812a0070a836d90e0100a643004506c1f267217c6622617a472b951a04297106ae59801d27009f02ae1101f2843a852a0428ff0a5bc36e90e0171e807b98f99b80077edab4192f335b4c953a047b08b4032e914133e32c00ba42204c8d0a9946813c296906794ca9442811e6ba5c91b040077d02b2a070e01c220ab841f780a1a81d76c984219041bfd246b028fb281ceb073bc1bfb636741df5a7d864a0692e54e812256730da4328059dc1d6c009d08ec2b7c0ac9c29ff0ac942b7e0adac8d4287d0a7ec7c029e50728419f1402aef00a953505df02070c82864075c01b771a77b3073a006ff0a88c8e4287b0a78c1c7f0a7e42b7c0ada48cc29fd0ac8c2b7a0ac942ab01b91a91260096513041eb85e70a2e8286e07bd01b7500a8624041db1074fc29ff067e01c2900a84200419c2b2d501eb800a8320059b8bd07077ac1eaf06fc41ba20a3b50ca542c1841950b044baeb250e81b7c943a046dc7c98e5cae10681225007dc7bd90a542c107bb0bf2eb2592811b3009b82afe1aa061e818e0141dbc00a9534041b3b307ac1be7c5432090428e242b0758aa7250e810708449000a1992a029f207e88282606cb41c2007de05ec6a45ccfcaa2e152810e507abc1eb7 (cond (Nat.blt j 41) 0x13ac0a39c8dc1c41cc29b9865c91b041c5fa0dc41d6abac853a0401fb2650b0bac654a06eb21528107cf828e81a31a1221074e019ea071c802990cc10720a4320805b8803699101daec64a076bb21a816f0063942a732716f1642c91b048b002a90a8c41ced068f42a332a70a394207cdc283b1fa075859ed4ed9f81c374f727c1b1064c99e85c89a029330c2a71007c4aa01ff20a8c01cec068f02a3206fbd9d899d4e99f41c364f60aeb09ec6c05c41f321f9082a7c0a9c060a4c81d60679002bab07cc48e828a37a607ee41a7f0a6b54f01def72b631a0400a58c293707d841bec4f63045a50a6a48e41c757bb0ade1c0a3e428d9e48a469801ed2a4065f01c3e0a9e02a6c0a5882936fe9530904292d06fa93d002a10c815a2074e89848d81c720add590a3d8280899a915d59d8416b7b82754c29a6519d41d3c002ae606527f0a3842a29073941a352340a8ac2a3f0af882baf2790a98c2b690af802b6b73d06ec450602a10672b132a06fa13c89808d42b740add828f52c1eff00862130428a40c1c3a0a4c885a0071c1707e2246a457367400a7324045a1ed49c900a68c1aeb459c81d390152a54e817390ad941e3164a953a041bb8071b002ea08c1069f4dc440a4b41f3700864310402a10c010a5f507af07766d1fd17a00d9101fc065981d802a727773306ec802a1888178021949c1 0x4c061c401d90c8106788197123e0ade89e47081ce56c1afb061b81a797bf0a5fc1af707c8c1b280a4f4ed400af8001d908810a9dc2b78070bc19b57320a1bc1f2300ca853041cb40a4e859c192c520d7ec86a05d214ca811e10a5d000a2bc2a77074cc19bc065ac9e82bb10a29c1aaf0a9cc2aad0aaedafc1f21854921b0428a20a5e02936264072c06b42ab6b75c92b04588ba35fb29a810a3e81bf006cb01bec06bc81d20002a6f0a9d42abd2eb0aebc1ef90a1cc28fb0087423042c3d0a4c82930072b06a02c6900843240428eb23fa84c93b041e28067881ae5065e41da01f0a83c92b05ae0296506adc2971067901cb70aabc1e2f06afdf986c35fb2da8113b6f174dba2a069d2e4ac106bdc9a0e901ae600a8540047e81a27ba2c91b0499000ac98be02c220b0802aa32bf0afbc2bab0aea429210a3f4ae42a7f0a9ac2a69274074941a750b4061081cb722a783748859720141cb10059c28380a5a02aa8002b242bd0aff82ba90aa842ba70b0802bed2b70a9f49c82a670748c1a730b20a9a428fb2bf22871b5c3073cc1caf06fec1bfa6fe0a3c45edce88c01c284ed074d58a14c6817ea218e81d7600984898af49c028f90abc8036e9c81ba8c95b04a068fc2dc1abd42a931a050aa1468122a0a29cde50a94c6810a2d3fa54c6410a9fc29616a864a853a05be8eb0029908816fb))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x41caa36d17500ba843042a10ca010aeec2bab2e90a3c81d2646b06abcc8c9c0ab0297633307da8297e3360a5f0900874370429a90aec01cf7069b4297f36b2bc1f60b1f8afcae41a3b23b248b01ea50a6cc1e79072e41a7106cfd952442c1270079f0adad8b246c1a4db62a04b10ae36bb2de8106398369d5201012cc1af0002c7b069982bf27f82b906cd08941cb206bbc32b807ad08d029a20a6b292dcca814b1079c40223072c02ba7073b82c75072dae9324ac1ba6c92b04036e90812fd0feda4804293207c981b2a078a01cb73e81ef075803694ca01067a36bb1d681072add5324ec12b5002b790640aea4cec2be60a3902aae19fa02af20b28429300a4c82c322fc0cab81cae09fb819e606ca81cf400293307ad42ca206c8000829320c2be62ad002ca02fe068e48c838c1f7f0a3ac00af8828b80a3802aa8075901ae00a4c01fb80aaf01f760a8901f3c0a3a89b83881c3e07306afc28241c1ff014a8800af8428b70a2fc2aa70758c1abf0aaa42b7454aa8187a00cb765049072a0aa060b1b41fb60a4b02a227bd07e901f3a0a3b09bc1abf06b8428fa7750ab9829a821c801c429cc420176327fb75c91b06dcf246c1327510a041ab900be42c782f6068c48a87fc6d429770a3b49a81b23a4b932a04293e067c81e60076c01af0a4b853a05fd829a10aafc00a2d82be20a9f81d3a (cond (Nat.blt j 44) 0x5bdc06ad0a6c42a376e6074cc1df56620629406ba0a7d832a196010a4dc2c630076436041ca407ad82bbd075b032a18a0137d0afe832a1d201063d029e83740ca860804ab01d673722eb0abec1ce12fe3c01d9098136a07fc0b81ad4dc029a462622e2e30acc02ba75ab0a4d82a36202b3a07f882077b81b2a18cc8d31ef82970074b018a806ef9bc41e2a6ef002b390acfc1d65370fea831905af42e0c42010a7cdf9aa3a54e8122b02db254e811ef069981dfe00292b0a59c1c6e0a1f43141de7181b6332b061a8007aa82b7f73706cec1b3a06990292e0a8b81e2273b0a7d3faa14e41853a91b042b3007790287a06d820c6a42c1061998ae0c681326002b7a07dcc1bac74ba92a0429aa06cd0292807a901fae067d401640afa0de828c2074e42be20a39c28790a3b4292133b073fc182d068942aed2f6074cc29330a2ec2901b6907ff41ffb0acac1a3c0630aca5b07b8dc0a7941dab077bd8d9d9401630a20af9c2bb73627ccbcbfcbd41cb447727c0a7c028fe0a6881f76074c81abb2b80b2bc2cab33f0a6a829a806cfd5073c8b603081ce623906da01ab22829e0002bbc0748c1cb3074c59691d81ababa6c93b0461552a18e8175a863a041b6046a073b41ce82230aae36bb21e810029ba07d80e06cf81d62073aca8c02e12e623f00ba7400429b874a632a0402f50a7982ca5139 0x13e5202d380a1a493b50b94ec06cc0b802a350098545042cf30a4f1d8002610d413260a6a41b350a29c1ce30a632080429d88201a76b93b041cccd803e83029610b1801b630a7b42d300b3f0b909b42d260a59c1da732707f8cec429f707bc41fa1283ad5a81da12623bf00b9542042d310a18802550dc13ad0b14e406ca0f94cd81f370a88c1fa107bccae02a2d07e8c1ef70b3b029357390085437042a382ff070e4296226c075c0eac29a207cb63c91b05d36d8a8107b2210a5d7ecb5a0478435d4420107c33007a064fc1eca85d698c68132d06a00efc30a4e02c3706ce81fba0a4f81d7e3a80a7b829e40b49c2cf332454ba93a04ea8ae81d7b10bcc98403bd1a70b0ac1902bed3ae075e9051ba52064993075f0e9429662bf2620a7e8e98bf8be42c720ad902b2e073d0cc4188e91537e0a09030a7b18e42a4c82010a6842b6d62307ce58901d3f06fc418bb00eb02c294419240a7e02beb075e8e9122bd075e0e8cbf0e0a5902b2c073c8cbc1802ce537f3a20a78032a152010aee0f23f2f60b1bc2b616e60a6d5237b0a084bccb0a59e14aa46c10a998296c6362f33bf6e40a8819341cb02c32a0ca0106cc86077f7faa146416ed328510a042a230a6dc1beb07ccea3a55281074e032a10e010a8bc00af8c1d7237c3a406cd018a8b6ca83a0592ea0e8133a074d018b006f99be41e32)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x419bd0a7acfc028b101354206dac1a3b06fd02cc1ff600c35310e501a3d3ba0778429b50758c1a2027306dcc1de50a2bcfc0fbffaa18e4132237b069f15d01e34077e81cb607de800829f900b3031892103c2d690b59cf98f90f88ca828ae3b80b3f0297207fd81f4aa81b2a0b4dc2cea070a01de40b5842a380a8d02a6233f36407f80032a48c107cc42fcdccde019a20b2c41d790a92e4076f4dc41b660e40020a5e00282d3200a37100c07acc02c1ee200a0acec024db8020db801cdd8018df8014e940102c7d0033f40023f800fd590a5b8bc42c6d3ec27a06dc0f0b4cc29b20a7e81ff00a5d02d3f0b4f4ef01db40a1c02d293be334401f660a8902a3207bf81fb007eb81f220acd9726f0f80e05773714f3076b81b370ced8ec8beaddb24ac10b4363361065c8ad01d6900fcd70a5b02c6b06db829f80b4ec2d272ef2780b4c42972076c8cc81fee3bc0a8881efc07eb150f6575076b09b4fa8d0b4f4286e38ee82f93c41b353f236307d902a3007eb81f202e50a8e81fb007c902cf90a589d98f0a998cb41c670a5c09e81d7e3b90a6c029e6182abc33e0aa40c442ad08c8c42d521f20ae3620ac065c5d4ae46c10ac00d752404ac4eaccf836e9ca0172a631a041e403ee4829670b1981b690a7cc2d360b488ba89cc2d2c0a5b41dad32d07fa4edc29fd07bdc1fa7403c55c01da7268 0x107be41bb4070b0a801e3b001901881801a81ac4382aa63270b1f428360a6c02a380a9b81dea0b6a42da74244250a54318041c2406cfc1cf033007ecccbc1a6832d07de41cf70aa84ec8ec4036e900106ac81a6f0ff070a01e26077d82ba2075e01cf9079b829be06f983dc1e3007bf01caf06cc00601981a0185d2c2aa30b1e82d3c3391c2a2737b00ba923041fe63a90fa161d2a4ac1076cc2a330b6902da20ba4318042d6d06ffc02950dc132a32b0e33293b00a9ed0b10aceb01b7a073d01aad0a79429b90a1c41be106eb01e2706eb4b98049c0624c18d807ff82c753340096213042a2107f84e901da93750b4d83d450a9f4bf82077bc29e3075c41ae10a19c286d06e84bdc1ea10a1942da03320aed42ba1077cc9cceb828b506c9ccf01baa068f49d81e31002c31a8dba4a041c2300a874004061e0b1c0f8840a98cdb0adc0258c4c10a2e0fe0fdc282832b3a40698c20b0bc1bfc42407fd8055c077a4293906aecbc41fa30adec2837017695142d613e10b1b50dc73a237d37ca54b93b04bb81d7b53e141e3b0e937d0b2ac19ac0a7c41da3081b760c04cfd01da40a2d029280abf005d43cc200194c8410b1a433782eb075e0df82078e0398de82ca80a5901db64330b4f419a90e537f0b2e0ef50e41af162f0a890ce42a3a0e43f107cd01f3c0ed06a9438c1b740e2376005401cb9) (cond (Nat.blt j 48) 0x42aa7077b519cd81d2a18a81071b80091800087375002281c6700214286000346d004077f80182c760060730a9a001429750040a69000c2a23003078077f00081e31001c01cc1dc1f42caf202d7b4380afe82a6c0b3c82a7606fb060abe85060bcce0ef81aa3081b230b1b41c3c785e0007207507c0711d0dc2d7a0afe42cf10a9d41beb3e83317c2cae078a429fd061e028a70c1a7b079ac22b006f90007007107507407a07b0760b2b464360b5e42bf80b3c02a74078a01877a8c965a041e2b07c9c1da90abec29fb0c2af708187b06fa41b2306bf4b0a29caa0db0ff01868001e41b81bc1cc44340b5dc2bf60b3b82a720b85438042af506f9c1b2106bec2caa076dc2bf76c2ab307f84cf42aaf06fa402dd0881078e8fe4be41cfc001c01d81ac1c590aac42ca83cc0b3dcef81abf281c35069f0ef4ce433e206ab81aff182af306be42bb506fcc1b6b1a6076d41e7743006bd01e6b073ec1bbf3f806ef90add8681182b34001d018ca0afb4d5c2aaf4730b2981aa60b1b0d901aa833a3e90b5e82950c2010a1c10dd882810acbc2921001c41ac1b019940aab02ca3069dcee0cd0cc02da53bd06aa42aee06d986850ac28e20acc09f54c9842c10a53108041bb7b53c91b055f4eb5ef0006606d0620c6402c7f077e8c9829ee06bb002e950010a1dcc841eab0a1bcee02bbf077f428bf 0x1003090a400d507db400d20a4900082ac2af90063d04882c2bc40b0d82c2c0afb801d48441527631a0428fe0a9c02a6046737636c16316407ce003c2982aca1ce07d9c29bb))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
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
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1694, v581]
      cases h 6 9 14 <;> cases h 2 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1694]
      cases h 6 9 14 <;> decide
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
