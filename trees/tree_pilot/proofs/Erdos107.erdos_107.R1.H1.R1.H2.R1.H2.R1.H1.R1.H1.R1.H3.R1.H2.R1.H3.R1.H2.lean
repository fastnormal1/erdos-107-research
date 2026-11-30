import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,true)],[(1692,false),(1110,false)],[(1692,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x106a0b100cb98404010036a61010000000fc100ca98404006700ca9760400a500db8740400a300db8720400f900a987104012c00fc9620400ab00fb9600400a900db96404012600ca9630400a500ba9660400a300ba96104007300db86604007100db86404006f00db86204007000cb86504006e00cb8630403c03e6194100d0f400c98650402c1cc02e6194100b00f9765040243b80325d94100800a87650401802a1d8410040b30098765040000000f042c00261d8c101600db85404050036e148101500cb8550404c032e14c1002980261d541002e403259481001ec035d9501001e4035d9401001dc029d9501001d4029d94010000002fc100db84404000000af04032e1141001d00261d141001c80261d0c100294032591810028c032591010000001bc100b964604007d00a654304007b00965450400790096543040077009654104007500865450400730086543040071008654104006f0076541040640261cd4101000765360403801d94c810019c01950dc10019401950d410018c01950cc100d009872504006000c9624040000002f0401d9488101a0065427040100261c54100000007c100987130404c019504c101500832120404c020c840101100732120403c014c848100d00532100402c010c848100900432100401c00c8408100000037c100000cf040000008f0400001fc1 0x402380da76580401e50db87480402700ec964804026e0dc96480401bf0db86480401bd0db85480400fc0dcb7380401b90db87380400f80dcb6380401b50db86380401b30db85380401bf0b965380402200d765380401fe0a765380401ab0db84380401a90db87280400ea0dc86280401a50db86280401a30db85280401f20a765280400e20dc842804017d0db84280401a90b964280401790db87180401770db86180401750db85180401e40d765180401e20a7651804016f0db841804016d0db83180401bc07653180401690db82180401b807652180401f50a832180401f30d732180401f10b732180401ef0a732180401ed0b632180401eb08632180401e907632180401e70b532180401e50a532180401e308532180401e107532180401bf06532180401bd0a432180401bb08432180401b907432180401b705432180401250db87080401740d765080401210db8308040170076530804016e07651080401ab0a321080401a907321080401a705321080401a50432108040000005f0403fb7141005fc03fb6d4100f00fdcb404017b00edba704017900edba5040240372e98101900fcb950405c03b2e44101500dcb910400e30e000dcb830400e10be00dcb810400bc00dba870400ba00dba850400b800dba800400b900cba860400b700cba8404006c00fc98204006c0b000db980040) (cond (Nat.blt j 3) 0x100dde61d5064100ea72d95064100e9fa595064100e96a595064100e8caf66195064100aefe618c64100dae61d4c641009932e50c64100d9e61d0c64100de65950c641007ebb7288641008f3f2e48641008ebb2e4864100ba32e18864100aa661948641008d32e50864100b8b2e10864100cd661d0864100a866190864100d96595086410079bfb72824100793fb7242410078bb72a424100d83b6ea4241006fbb7290241006f3b725024100abb2e19024100cd72995024100ccfa595024100cc6a595024100cbc9a66195024100be661d4c24100a8b2e10c241006b3b7288241006abb7248241007b3b2e48241008f661948241007a32e508241008e66190824100bf6595082410078b2e4c824100b9661cc8241005ebb7284241005e3b7244241006ebb2e44241008ae619442410099b2e10424100ae661d0424100bae595042410088e618c4241005abb7084241006b32e484241008eb2e08424100ab661c84241007e661884241006883fb662010069c3faa6201006943f6a62010068c372a62010068436ea6201005a0372e9e01008943f6e1e0100590372e9a0100ab83fb25a0100580372e9601004f8372dd601007ec36e1d601004e8372d960100a903b25960100a88372596010088436e59601004d037219601007bc36e19601008f83b5d9601008f0371d9601008e836dd9601 (cond (Nat.blt j 4) 0x1010e3b2e15241012afe61d5241012f7f2d95241012efb2d95241012e7f2995241012dfb2995241012d7ae995241012cf2e995241012c7fa595241012bfea595241012b7aa595241012ad08b2e195241012a4f8fe61952410129cf87a6195241012a3fb6d8e4100febb2e18e4100fe3b2e14e41011afa61d4e4100d93b2e50e4100fcb2e190e4100fc32e150e410118e61d50e41011d7e5950e41011cfa5950e41011c6a5950e41011bcea661950e4100bc3fb728a4100bbbfb724a41011b3fb6e4a4100babb72a4a41011a3b6ea4a410119bfb6d8a4100b93b7298a410118bb6e98a4100ed3b2e18a41010fbfb6d0a4100af3b7290a4100aebb7250a4100bf3f2e50a4100bebb2e50a4100ea3f2e10a4100e9bb2e10a41010c3b6d90a4100e8b2e190a4100d98fd661d90a4100dfb2e150a4100fc661d50a410108fb1950a41010872d950a4100fffa9950a4100ff729950a4100fefe5950a4100fe7a5950a4100fdea5950a4100fd4cbe61950a41009dbb728ca41009d3b724ca4100adbf2e4ca4100ad3b2e4ca4100d8bf2e0ca4100d83b2e0ca4100ecfe61cca4100ec7a61cca4100ceb2e18ca4100bf8eb661d8ca4100cdb2e14ca4100ea661d4ca4100bd66194ca4100a832e50ca4100cbb2e10ca4100e8661d0ca4100bb66190ca4100ec65950ca41008cbb72a464100c932e190641 0x1017961d650ec1014c619650ec1011e372790ac1015ab2e390ac101595936e0a810158e8f6e0a8101585cf6e0a810158ae1b28ac1012c2e5328ac1014fae1328ac1014f2e0f28ac1014eae1b24ac1014e2e1724ac1014dae1324ac1016f595324ac10128ae4f24ac1014c2e0f24ac1014bae1b10ac1014b2e1710ac1016d14aae3258a81016cadf258a810149ae3254a8101492e3290a810148ae3250a8101482e3190a81013fae3150a8101695952a4ac1015be1d658ac1015b61ce58ac1015ae1d650ac1012de19650ac10159e1ce50ac1012ce18e50ac10158e1e550a81013b2e0b286c1013aae0f246c1013a2e0b246c10139ae0f086c1015b5952a46c1015be1e8c8681014d61d6486c101286196486c101595952486c1014be1ce486c1011ee18e486c1014ae1e548681014a61e508681014fd49e1e4c8681014f5d60c8681014ed960c8681014e5520c8681014dd4cd518c8681014c5952a42c1013ee1d6502c1013e61ce502c1013de1d6482c10118e196482c10149d952482c1013c61ce442c1013be1e48428100e93fb72a6410148bfb6ea64101483fb6e9a41011cbfb2e1a4100df3fb729241013ebfb6e924100de3fb725241013dbfb6e524100dd3b72a5241013cbb6ea5241013c3fb6d9241013bbb6e9924101183f2e19241010fbb2e1924100da3b7295241010ebf2e15241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4262001cb99a9a92e1f25ac101cb19a2a1f25ac101a82e32a5a8101aa5992a1ee5ac1019e69f6e1681019eae329968101c8aeb25968101c819dae325968101bfadf259681019f69ee5968101bf3b6ff12c101bde597f12c1015e3b73e52c101bdbb6fe52c1019a32e3e52c101bbf997e52c1015c372bb12c101baed97b12c101ba7197a92c1015ab72ba52c101ba36eba52c1018eb2e3a52c101b87197a52c101afed97a52c101af6997a52c101aee597a52c1015b9d772d28101add9772528101ad5976e5281015a9acd97721281018969f6e12810188e9b6e128101885db6e1281017fe976e1281017f5d76e1281017eda9d976e1281017f2e1b292c1017eae17292c101a86d97292c1017dae1b252c1017d2e17252c1019eed97252c1019e6997252c1019de197252c1017b2e32a5281019d17aae3259281019cad7259281019be996e52c1019b596ea5281019ad96ea12810169a1daa52c10199e596a52c101996196a52c1018be1d6592c1019855ee196552c1016ce9f6e0e81016c61b6e0e81016bddb6e0e81016b6976e0e81016add76e0e81016a6936e0e810169dd36e0e81016a2e1b24ec10169ae1724ec101692e1324ec1018b168ae3258e81018aadf258e81015fae3290e81015f2e3250e81015821daa4ec101885952a4ec1017ae1d658ec1017a61d258ec1014e179e1da50ec1 (cond (Nat.blt j 7) 0x54d8842814ac4ec0a7543805d5218ac1054210804dec9421904096521090470a7521806dd724ac1003e04943fc4cdac59dd9cc8eee9724ec100c932507b24842412e82ec0db75180429d50601b75c94b04edfb250ca4167a00182eedbfcab0400f4dbfecaa0400e6dcafe9b0400f0dbafe9b0400609bb6ff26c101a93b73ea6c1001822edbfa9b040060836ebb26c101dcbb2fe62c101dc32ffa628101c97b7f2628101c8faff2628101c876bf2628101af7b7ea628101aefb3ea628101ae5d932fea628101be76bb2628101bdeebb2628101acdcfb2faa628101be7b7f25e8101bdf6bb25e81002d76bae1e810198bb73e5ac101f83b6fe5ac101ccb2e3e5ac1002936ffb1a810028b6ffa9a81002836ff29a81001fb6ffa5a8101ecbb7f25a8101ec01eb6ff25a81018c372ba5ac101ebb6eba5ac101c832e3a5ac1001bf2dfa5ac101ea36fb29a8101e91e9b6fb25a8101e8b6bb25a8101e82ebb25a8101dfb63b25a8101df2e3b25a8101deb5fb25a8101de1fb7ec96a040776a7ec96a0406edfaa1a810189a9f72da8101dc2eb725a8101dbaa3725a8101db29f725a8101af69f6e1a8101da2ea325ac101d9ae9f25ac100c4ed00d5e900d6a800d6b900c6ba00c6f200c6fd00c22200b72400a72500b4e500b5ef00dc876040292980252bc02139001d3bc0193f80154b401168000d7fc0 0x4f6ac067374006f06ec6e41871643921b04187c72e3e8061cbb6a5524163566f00eb8650521a206187a951a061ea486810095211072ea48241ba9c42b05bc4887a653a072e994a4100dba640436d94e014bf1f5075421807b1084241006a9c802801f01d4c4201eda9429050c6482c187a943a04063d0a86538042a190e010752374abec94209041d908201005dc5fc18686ee6f65fe1c186e4645229653209058dc1d0c82014ee874a93b05d2a18e811c5a001791725f9cba932904ad21d6a4ec1b75c93b040250c9c10dba87807b24c8241009421304581d6a18e811c183707541080401d50d010764218050d18a13811e1058c82810a8641804016b4290736ed074005c05a86117c9fb599833360701a200ba750041841ac181384016116a16416816916e5f00fecb7805500ba762043fb2ea0106a069b76c92b06e9f24ec10a7621805ab16e0bf21cf24ac166300c9425043fb21e01b76c94b06e9f252c100ec8650429d90a01ec6210904217210fe08b1af034ba14718013913f13a1d985ef1fcd796421090436dd52010a7421804fd2dd318ac16b70db7438052d0013513913362f7b66e76e56e34ab4ad2ed2095ed16b312dd3dcd39b3d0004e04c83fae96010feba68043fae9e011633b10ff00a7656058d98a904a64a8653942b0436dd4e010a753080429d4c6015e4653921b0476bd)) (cond (Nat.blt j 9) 0x12270e60c032508814300750b0008e72ea50a410e50b30ad0b256a0b00ac12e008dc18f16b51856418ff7ad0b80717a5063ec406f6ef0df941b438888c2cc1ad0d8842815f8008d88d41d50c201063e1ed1acb2ea48641063b72ea55241063a84d4506387b250c2410f000c94270590f24ac11210ab1fb0ba06e0aa0a006f4af0700a276f0a3071008bc8c88b9a8036dc86016e52e5b7c942a04b8091f80b787a543a06e97252c100dba5404a241fba508424176e9ba52c107a0dba658041e994ea4ac101af002a19501502a150e0107752eb54c92b0418720db54380401fd1f65750a87af121122007d48887f07e07c42e02cc7b036e9d60167b0a40b50fecb6805a8848036dd4a010ee0e33f53e53af5710a35294b77ab0a65ddec3f879eea3252c1875c94b042eaea324ac13720a675a864a05d6a10a810b675a821a04bad5d661084241ec821090418270a4b64c82b0436d90e01002a190a010064213042d56c1df1cea18a81007b07b61cea4ac187a642a05de02c40527471561075420805ff9ae9c3a22a00670079418af73573d4f50ed00ec9450423a00dae11b800e00a40bf0e800798788794791988ee82d8df0185dc86c1a06f875a94b061ea54a814f2ea50241461521940b05372052d9710ac101cb11994d9ac1be8ec0de01d8c420170c55082810018a372907543180424f8462 (cond (Nat.blt j 10) 0x1603b5c243faa1e0100ea8650451281601a50a80650638c2ea486010ba6538055f54b41a8032a194100ab4aa0acc18828d0c418d1e46cd7a578c8dc19adf2996810660675a000a90ac0ab0abcab51ec4f019710608d2f4196747b2a4ca41065903e04c03e61e9886810f9060a4032a48c100ca92507b2a48241576574415f1fa18abb2884241641920b042e9906010ec144c930fa13636b120eca6429043f8372996010fb653a21b056d83d87f802a32a100c9424042ea50a014751710ba0f5203c038494fb0f31fd00a84a889f0a809f9fd019664681a24ae064e3b2a55241061a96aedd7292c11a200eca45042f82ea19601142e039839c80e8ca9e42b051bc5adee43bff90842410e90baca9fe4b053cc3ac7d4027527427a26846017a17c008754104193d7e37eb06180775ba94a07b2a50a414b5853942b04b0da853807b2a15241009bc9a09cc025c84410623f00096213050f436dcc6013764b017afe96329047cf2a3a5ac10ba621804372a1e0153a00dca9506df298e8156263a942a040262063f9ffc3f83e48c83f03fb2d6010686e96e10660dba7380436e9d20106540b42f0e7064a5edc389ebc456f16707c0a407e6f9283816c41fc3b08b42f82a18c60106a1365680b8316420a04026126006499eb1ed11b9af02902941d8183900dba910436a486010da86580418670aa0ab 0x47d41a28062c018686a40f6225b7c543a0490ee20ee43d8707417248517612112200db654076ffb168127fc54e92b05b00bf44cc18ab0f6132ca6e94b0400f74a9185bc5c09d43d0db402fb2f82f12fc2fa06f1a2061c019b407e1391b20ff7a00ea1b90eb1754f01ec105ac513b576060e84f05b89d09e060a40a300be8bc0bf4be4bdcbeddfc88c712f0629c7f0183f06e1a11ec061bc19b307d1381b10fe6271ff875a64b044d84d03a5583b2a502414ed1e9067138b7c653a055c8183613816a270274c65e42b041fc1f802ee2f876c57a06073b2a4864106380180c066ec18691e60618450ac098c55ec4adf947e52b44bc0062fdea01e4032a19c10a856d573e965329047f818019200018b82e900dca85042a14c07eadf2a1a8156f6c9cc18019a347b36353b0d7a7fa5082411f212500bad28d4ea50a81060c2df294e8100afcbb0b98b898f9088ff03a81878060e05c80258c9c11eb1af1ea4e15a31a60619c6a050a0b5ca83a047caa0fa4ac1fe921090402b61c02ea18810ba86480418f76610f1b64c92b045c42e43b72a3a52c10ba84280402bb074a86c92b07a5884241758621a0402b32bd2b72b073153f14e0629928c6f4466d3f316116275ba93a0419e216c5fa1e67f8168072fe96529055ec1c1e06e00ac0abcae81a42a90e01a818a372e53cb7ca96a04197d060ac1823)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41a2900a9645041a380639818bea96532904a0609402194c812310618850f33fe1a7728541a055161122b7ca42a041dffa9082413b500da8db9d8999002a500c1963a42b055b91c836dcc201001a2e062d018bc5ee17e060e03ae18e90ac163f00da83fae1e017e91fb1fd2306c03fb2901483fc192f00feca6047d83fc59803b2a44100fea950578729fa5ac100ca870047f48181a25062cc18ab099ed7945d4182f2630e04f717900cf0d816f9fc81ac7fc3d6df2a16810f56bf62757d2e1853a92b042b4182e067c04d93a14816a01c18d8980fc05cdce15068106e0ee3ab06400cd8cbd1c87847b19e87a03c97f17d83c42ff2a3e5ac100cd4ce8cd1023a13c2291fe0feb758054f53fc1a2b46f5f10ae06e062d403b2a0412f46b2fe94329043b2196a4ac11fd37e2b87ea3e020524032332833032f3351e92819ac7e33677e90fec658059c8a2341362231f81334325385344e06a65ec063f42ea18e0173b729062fc18af07347f3e36ad0e8076758643a047e41d07cea58842412b300ca626049b7ca64a0428d90ea4ac100becc80cb4c9c78439c4b9ebde848009865105ee8cf9f819a836dd420122b1fa12a429758630a053c10e818f3230ea963090432a5960187a965a041c1c00bf0be4c84c80c98c88bfdde86e838049dea019ba5a806e0bf22c07706a40f1a61aa138062801878 (cond (Nat.blt j 13) 0x4ed8eecef0ee8ee01d8183e1bd1762702722a50b00770636019e607912d0b607a26087a930a0539c1a71639064b4aa84ee1ea54e814cc20032a50c10bf163ea9fe4b040250c0015a92a556b063bc8901961531940b058b82e44ec7d837298e012b413963a921a0403ae3b33a63ad3b03af1419bd0ad63112423706494a88c233064b5cc469418351ed388a87d8ad81f519f297a52c100dca540437150e011c51e2064e803af3ab0651605b9873a91b07b2a4424100eb0dfce9ce98ea8e9419b60a60fd22c06499ca87bc8c09ec18fe87a964a04182d087d02b4aa83903e82ac7f069c2a86a02a400ff0b40094203047fc6f87f49ec7e42c0bfdad403a43a23a53a813e7786705e632a873a90b046e47861ea50a810f570193067e0a843a00e8cdece855a419e90609dff43b5b86ddb28ec1063b853b63edd728ec166146b23f063d418ff59187ca43a050c07ca1f194e8118bdcf9c03a037637a0e87f80762a01a226f264875a40b055954bdbc61d690ec163646a1b8772064a818fab76ca4b04727c1bfa90ca4122906bb86ea4b042e019ad1a700df0de8dd0dc147fc22e23026306e545ec197c066068b93065d819730dca9780438590a919ac58dc8d418f5a96432904327817a26753e5286ea0671b0064908d50a2a5084241276066a489068c2d00370634092b088889803723713756ad6ff 0x418f10638578c1aeb7677a167b06594192127d063f5a875ff2da810fd7538042234220064c51dc027b538421a052bdca403f642406bb01972065e8dc1ab1dd1be8eb8e310e01928063e00214c841853962b05db05a0193c0a86218054e188681008631204bd09dd0dcc6188281e96310904187dea9620907fa5882410ba963805f1cca0a94073312a0854218042ad9a818ec00fa8fdcfe01a3166f3a166367f363224064852dd19caf87c14e190a812282818ea064f90a99a19f19e1fd849c861502813ff321269301933061d54d4fecba869045f4226507367017e372006b09f848803ec3f33f23f633e59537e66a06581213e441aac06aa99d1df9cb02d0d065a0b9448c032dd541649948a4a808a89981a273750a4e96410907a590824163b0638dca190681738642a058fc784197b064d42a150601cb7e42b045d29ed94e81c95fe4b041869ba8c95b0403b2e941243d09c803e03e43bd141a7e3726a60659ba590ca4143decb764904873a4fe0b7065d09b98c06f419fa2751f4ecb64290403b43e63e036e0bb3f8061e8b987a0ad5ae15c9ce04a4197212800efcf97aa58ca416664f43f62b300ee4ed8ef4f8cefcf83b2dd8e41064b0032dd941635369067ac4c930bb87a963a04993b2dcca416f5433963e42b0419302ad065a03afb2dd524122a22d22e6353371b21626058c03be3af)) (cond (Nat.blt j 15) 0x175ba84a04ebe10ea4ac116e065f13c0047d47974c064a530659c1937763067fdffd6e5cd465631019b50a7643805961086817a77a12c047647347a7e26a9d6e4ec100ba76704706ac01962064c9cf819fa7fa2aa5b47307f0068a91929dae52c10da7518043f69d60166106394ca02d6992e4ac106d0da643804047246b4675ae2fe7ea06890a849b4197e4e400299086013234f6a76b84b043f699601064c36bf2de8100666a067e0046d46446b008753105bf8197e5a01a67e2067f0ee01aa67626fc3f6066e3a58c82412211b10acecb6329046c41a91d057b4518320a0429d44201a75b63b0418e70a10741bc2ef1b02f2375011915e8186c066815881a035d4420106900531000404634354613af066e5b067d419f17b15f52c18fb7396af3ed0862108041dbfa588641ea9621904417147413e0ba965804192936d985432904ba4c062f91d8cd9db14b8ce050018f53e706ca42a594e010a964380418fa5908641010f10e50ad10679d7c5ce59a5fe5e9c1b692b1066bce941af9060f5dddb85ec5aacccc1a6f0678419332ad064b7aa50864100543000614e442c14206ae4fc061d802ea44c1853a91b047cbae98b07b2ea42410dba858053e610ea42c133e064b3fa50864147f0018b2062b93ca9cee4ac10da6538043f69ce01dafcb6a0403fc06bc41977065fc6068fc18fb (cond (Nat.blt j 16) 0x1069c819e40dc6538042f9a4b353b063dc369d4e012a9d6e52c10bd33c0bb2f4069d404bd4b906abd391028b065b03d41970681afe00dc8660419ad065f5ea41a650619437190e017c19ee008432104182b6819630659ce06a989feb932904183806f068069c81a345bc0feda580444ab06906a06b3726ab061fc7f81b3193a4ac106cdafec6a0404b14b34ae2003fb2d0100fecb60419620eb065990065d1e801a3c069fc03fae5415819b74c6a419a3060ec648193f57f065ede7e5c76e94b041a76bfb1e81da6e94b041a404ae4aa4ac4b1064f4481ff439819614cb06bb4197f065bd239dedd8c02e610410678019b2064e81936068d8fc002150c01355e418351a32e538196352900eb765044061683476dafeb7a0560647bd537062012c019726dc699f05363061c1e7404a34a4065a5fbc1a27060a41a39067b419ab066a429a14e482c147ad7feb6a076bfada81062f02a02902a4288aec1a3c012b92b5e8d0dc184021d88410a90762108041a397f963d3e506b011fcfd81ae0065c8196276e736068a8f901e0182a2ba1419a60098431046177cb6e94b04193657056e27f2ea4a41012911e0196e06da1be0197a064f9cc8f81da81a267a84f61745e05e2067f019e22350a20780128c192f3f10637395bf64193d76906894cd7aa50ca41231572181924072ecba9290436ea1a01 0x172006af018be068f81b7c3ba060a81aee241941a2e070a01f460735fc5fe068e81a3600ba632041e4db041f363362b0e4064ed6cd086a42c163ba42a04053412d06bc16068015994cc3fb61e01068a01c22d85e94b0419f7068c41c2706ab5be41ab5062dc1a3706dd4ecc182306b9c0150c081758c140095417041a375270feda78053d929003b251810630da84280451c025440c11240d85108041a2c2e85e8cba8519055f55066cd000793250842414ccf00068981bfc06a89bb818fa06da819ec06aa818ac3a806af019fc06fd81ae273da82a05cf610a81d8ec94a0650b286c114ea85b94b072ea086412be538210a040009421504025041c100a9405072a50864100a91010419a30658c0ca942090650a842c1066801960017c57a42890e404f50618018ea32f00842130419fd5ad06abe10e442c1192e880fed75805cf594a815a80638801d50901075210804049120d5b36bdd7ecb6a059803fb5ce01013a81b2e36c06a8019ea6b2067801bba066c0e065c8036a50c15e50fda868050f803fb2541fec9429043996a96b36a3a52c10679f6bb2da810bd00fda64043f698e01fec9109043f594e0163a842a0610b246c156c01c8d08c19a3775001ab34bf4bc4bd065c01aad50e3d00f9065d1e06c8819a20650611818287ae5419f406798196e065a81a6a581896b86e05069801862))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x419b763d00a9203041abe851920b04057c0698818e8064e81a72071b01a7c06ab01be00e1071c81b2006be0192276406b981aa406a88ff95d01bdc17f655913c82b1546900c94230534a3005421004ff41ae863275da84a0402194841381a2a14fa8fae614c4241fec4209041a78334634cba8529057a428419ff07f001a3a063811f01a74774638421a04032484c16eccba84290419eb07d00dca250402a50941067e72a484241001a6d06ba5cd41a33062e402e50941066b019e83bf76c3be001a6b06b9dccc1a31062dd8f6996e4ac1066a819e63bd76a3bc001a2f06bb418ef0ae069a41c3f06b95cc41bad3eb069c5585c245b0193d298ec006dbc1a2e06bb018ee069b8553000fed74043f9d4e010ab069981c3c06b89cb81baa3e8069b94f99185a418b211d7b252816373e818006dad5901a2a06ba018ea0a9069901c3a06b81cb01ba83e6069b14f171059c1a6a06ab81afa062c01a3a070d02a01fc032e50c1627629635069941e040e207316d3e6fec920905b917e800a552107e07c627015cd5d15801a26069801c3606af1ca01ae4063981a6606e90f88183206bd9106d0a5069a14e1306793b6508641076064cdfe41a35070bce067c4800eb942044f8d942c81e36bfa628122994ec92a0549003250841071fec4219055b85ec4b044c81a3b0019ea067f81a38070b81ab4 (cond (Nat.blt j 19) 0x10bc13d2f97a577f72506c9c5ae10f246c10f5dba52c11304ba36a018998897e0197e06ee01a7613e59700d76340538819310d73108041af206ac36bb2de815c1ae5d6ec84a05856806a9002e9cc81fa9210905ce9086811a2ba4c92b05db2a128175ba43a07b2be62c1a43c92b075bb29281017e17d01b2a610f80218c44106bac1e53071e03fb596010fa06f065b81ba87ea069981a6eed92109041aaf062ec150c420106be01a6a06da1299cc01abe06dd8197606100dc926056be975d8e810d762180435d90e010d76308044c418fb0064302055814e03590860106abf5bb25281a76b92b07f250c641943ca2b041a6b06e0699dd42976ba94a054811d41b14d036a10e014b9067c549f5bae1281017b1795e064f41b77069fc18ab47706d9c3f82a1b8d9c5eac1963fec210905d7610e81d84ec2b0405e35e106b941b310086321041a7a062981b6265bf0193c47217706ad01bf80f9068b029d8c6010d763180436d8c6015a90a4143579243841a3f00da752043e005b4fec93290446e006bb800f20f1735b63c92b05ad83842f005ab06afec921904e7a406d8805b55ae5a939bc51841a6f061ed19c1b37069fc1c7906fb41a2d00edc91055c13f82e1ac9d76a0e8163f75dc94a05c8b2ea0ca41064bf250c4241658431a041b3b0db6518042b94ca943290402a50cc1068ab7290ca41 0x117c64f3851710aa1720a933351da5ee41aef06ddc2a1086011e806fb81b7a06de07b1cf01ae47be46b1fca94320905cc41e8789ac41a39066432a90b04066663f63806be4192506f84a066f41b290678552c196b0730b877b4eb066dc1bb306fc45e04881ab70ac0d48041a1126a5d843a058a01b76060b07903841f41ec006ad42a9aec1c81a0063c63563006c981af6064881bbe066f92202d5de13a01d20c943209041cc40c3842bc2c01ab90b1067e41a676ed00a9213042c41b6e060a02c81be6018d5ca41c86e95c4063806c881af2063f81bba066e8e102c5dd019b45aa06be87881aba0c19b65a2072069801cfc12c0bc0da8518046f47b01be306db47d828c063662f06c801af0063f01bb8066e0c00764340419610690ae066b41ba900a5434041be64e6770063805b41aac06cc9b89af9b81af1f17606ee81b6a06f061801822069e01801aa41f21030a15f20695a6062fc94329041ac1af55730b819494c841ab157f0ba1b51b6018c98ad8b989019aa06f901aa200b932504193d0651690780e4b76c93b0610f24ac106aecd381af1575a76b93b04f06ac002e9d4811b075a421a0503d24544c062b06cbc29019a306ef41aa106dfdd9c1c6306bd41ae5063c41bad066b50f418b706bfc1b3d16416306dec1b01ad1c587ff542b4024840c10092105041941caa12d512137)) (cond (Nat.blt j 21) 0x43e41c371af067f59855e81d242894e54345325bd01a901b36141db273a343070d81bfc1727e000943250406a4071ddce01b345763365311706ae070c85f61aea52815b947152e4b901a801db0068e01a687bc57406fe004b45680698c1c2f73d862a04066b06bfc1a6d0d7542804306fd03a9d4e0156f1b70698c067a076a01a30067c9ed81da6070b019f60d752180558aa1ae52c1758642a04067666f66b06bb81b7a06d801b30064f01bf8067e03bc19ee7b2528070a01bea52206bb018d45251644a532606b98e0c38c396977252811791b76315e75bf0a50a606cdc2bc2add06bdd1f8067666967466d6700ed067b01c267b05204948d28c1ba03247340fb1ad281b7e2c1b2e764064e94985891f9cc81ae446f068a81da006ed81aa606de01aea06fa08ac2ec2e87061c9fc1dc9dc05e035d482011b5336bb21e810a206cd1daa10a810a776ba92a054b41af206bf11e47c5b801a6875ba42a044b8066766366e06ca0193406fc039c19e607080c47d06de81cf8cb421090402d0c9411a57a84f8f942109041b75ec8f94b04be9ce80210c941137727464067fc1d7506eac1a71072841bf506e841b7f0bc228635d7ec86a05cc02a04bc5b29dad0ec176a843a045d82d01ae8ba8c93b04799ad41a3d65ba42a0448c066566363c63f06bf4192906f942f1dfc19bf4ef1fa06cb419e5 (cond (Nat.blt j 22) 0x40061fe0f250a81070d01df801ba14881bff7b51803e59141182a01c32061f006e652006ff4010840c106cd81ede980219058106fe41d2d2284829be58842410a40086210041877070b406f36ed6ee225224481c75fb2d681077ec1aa50075436041c626c7e09075074a06b418a4738542a0492bd7a177f1ad074f01bbf2f64436d50a012deb3e590864101badba1b98c1ff5c7d01c52071d818f8061e84c418380690d86208047bcbb43075fdedf5fa5968106901b8dba5ba1b94f071c41b87f14063d44b81835656071cc1987b403fb24c1061f3f2508641777696841aa9071cc1a395b6065ace00db861046077b81df0073f9bf96431905bafb23e5ac143706d3b74f61f9187e9d6e9928106cfc036e99415694e86aa01abc1aab985421905bc01ba60036150a0175dc35fb2168106eb614f24ac101aa9ad5aa4180193f1c03619501147b538c1be077657d39da81ab21e3fec9439053c1485902c17ee16d0d85218041c29060c51881ba701addac1b064e85cc1b7606d899a99a036194a01181d32073ec1b716230feda380434e2764085f16b418645ae01ab41937141c3f070ec1a250d68c1a715a6013855d41a70070ea8f618a8101ac5ac1aa95064d05b598836194e0106cec1a7906dbc1b210f6076dc1db96696731705f34711836190e010d8642806a590c6410096433055b876b1 0x157757b7325f101d941d7727c0b42710ee067b4ca978819e76ed081be5731067957c16d807640ed067b0fdc1c380a8075f827fc7fa37b07a072b00764074f1d8dce89e82c829c18ff18032e54c10eb075f0726f063e81cf0072aa9ee54e8137800953270495a107280076073e73273573173f079b41af7074072d41e232760ae0a3063effb25524107726a079a839c19e6075e01c41cec072995ac1c687fe625006432504cfec9409049a7b27e92c1821940b053a7e9084241071dc1c2d062f5db55e819bb5b562b071e6d9724ac1965a42b04db9d841bb7723096a129d789afc073b26d1f7a65c92b0596a50a816ffb2a524101cddcc5c95ca41941ce053f070f1fc97e41841b760bb2690a1177060d01c7e075b05e41c76d7eb63a041c79078fc1ae90660729c1d42d01a88f47c9f95fa4cf158c1841c257657e70628c19b3d7e963a051a9ed7ec83a05b64c8438cef5086442c17ec2602c1c6c062e818b8ec5f94b07b1be52c1d7ec53a075fb19681653c92b04d835f994e8106ea1db1bd003fad9415f7411ddf84e3fb2be52c11e353ca42a04072932f06fe1ce14d82b48ec7941e28078988619028132f00852120418e283c642a057f9fd75fae0e81fec6409040194c9411e3eb8f96b076a3b1ac13335ec1e3ba8e94b04446b06be418fdd8eca6a07fb2a424101be1a8019765a3569))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x57a54c019237bb06f06394e9d9e41c5db4ef9ec436a086010709aea310ac1097d93d58c1da407a92bb265071a65c42b041c42a807a37a17a277477807ac01b3a0b7073e0ae43c4398193e0650bb12b3820672af068064e94c41d30071d81a41a9ed81ce0674064993c978c1ce206d06c7ac01e99e81e84d0632a907abc1b390b6073dc2e83944a8ae0988183509ed418371c2dc1929673074bc1cbf4f13ad060ec1ba30668c2a1eac2a4077f77307ab81b380b5073d81eac0e41d5b56e4a901ca4071d0eac5074b8a9418e673dc92a04021484c1065801bbc27f642910b041c79060f4076f5a966307298183c01e81dec2d01ea70bf005432504ac48edeb81aee060c01e322e60d85438042bc1c750749d9804b509c2e990a01060d93bc24e8060c81fc2801cc8d4197a063f8e901cb601df0ab88e01bd5ccb7a706c00ca64304077a774075b9de5da1727d00db732043f418e400cb923041ea106cac2a01ce90b70a7542804aa43849f82bc1e7e2330769002ea590100ba92304c0730681dea01e286620ae060905364073f95f58dd9b44901c7a50dec1df8a7b643a041c6300cb6410418e00630bcd8ec65a04076c00da732041cb37790a106084076873c075f01bea16811df91a1df01c3e3694f90a87fe37557d32a6f25f50dba53805cd54ea18a81001dff067a58e5bbc295feee9b252c1 (cond (Nat.blt j 25) 0x418fa07498f409f4196001fbdfa9fa5f805d01b6107acc1d3906ced5dc18a1072fd740187f0864218040299094100a6423041af6005432005b85ae8d9cbf98955d19c81bbd06ad590aa42c1621a90b057852f0d982190c60107380363c141abe562a64c92b049d18f46063c41cfd01ed05acbe4f8e14e486c1064c48a807b5431a90b0418eb073e60c6482c1318420a049b8193101f85eedee9f80594bcc9f44ac3e43d4e568062b090fa061c01872072c0606cc8f9c76afa964219043f5f9729908641642a91b04383fb2a464101ed41ee30759c1d2d712a81ec07b57ad076bded1ee9ea0bb449436631ff064077a019819c4fc7ec18b8215883cc3d0186c072a802194c0106494186906decb84bac1b2b3e06a869aec1d61072841b0bbcbb9aa46c4e80aa4498b9c18f9065dc07b97b57b37b47b27a67aa19580bac48c3e019700770ed2e007b804f41a3c077b89d44c0196c063b81d62073f01d2a563072a1fa0186a061901a366a60795efec9fe4b072908424107926b53b073c019365f3073c97d01f0fa763aa5a817bb070c6a5790ac1357b5481ce007ae7b07a77b27a17af2e60fe0f3065ac1c83a0aec1ebd06d9c4e01de90e407494e00c9524041ea21f700ec9230403b2494100982110419bb6380095213054f803a509011e4065854e14a81ce900fe94504031084c1073bc1c7b06d 0x1172074ec1d21710d41937066c4a80ba2152486c1841920b05b9007dc0c1de6080060941bb53f60619c1cfd001836060c0183206ea0035d4d01075d419e371907bfc035d51010d753180580d7540804a0731b7063881941f277210818384e0522061881b41d220018243642721b6078ec032a4cc1064f989c2068e019fa2bd065f0ac44001861060fcfb41cf7073fc1c2173ba62a041a41980060a01c717260d74108046b9d218868145d6e98a8106206ff00060a81829060901a99e86b818b9701efe0087641041e3e062f01eec075c81b746f7072a0b941ce8072d1ee9ed01ee006d805ed49403255141060b450dba64805ce0218a2c1ba4067c01db46ff2a71a83001aa06667606cf4182b329187075fc1ba36685ee62266a54ba92a04a941dae5eb1a106f880060906a01919d01caf06cec18292e07b50738c1ee7075b41b6f00a7640045d7ec95a04c943fb5d20174d863a041d7906df53c99897a1990a801da95e617c06ef407fe072a9bb435d50e010d75418041b7a679067981daa72e27d6f575ba92a045f407fa7f406db1ba45fc02ea19c1681c6b06c8c4dc35508601148ff57b252812600fed53804035d4c8101fb9fc9fbdf955f018a60739150679818e00096427041afd25ba45e018a3181b6507adc1d3d06cfcc98543b7f94e347ca96420904d2c02190c01665073a6a50c4241)) (cond (Nat.blt j 27) 0x4dfcf6f63b0a62c91b0435fb095c42e418a7071c40078a95067881a3e001d7100a96520594ea46c156d00ca911041e26441a36066f80061a4b80ca02dc56ef00187b061d028536bd1ff07ac0192e24a06fb01c82edbac192a3ad33707cb81cac06ec81bae06280872500421000442be3266be1ec0dbb5dad7941a2306eaffb2a4a4117b0018686ed0b6066841dad007ec19e25e9201a2066d301ee3075d836d50601209072067941c67075b42b50e18868100186d06188e987e01eab0b407a6e406e9c6c01bab061e4c63c07aa4192700ba656042e950e01681be30690054316041a3a2b55e3a54c92b0419f9666141ebc075bc1d3f66c0085421046cc2a552e98a8106a066f46c41c3f07594dc42950e084281369077d8de819ae068a80061b0df8ca01b73061dc3bfb2be5ac1d8eca5a04006188183b44dec1bba06f0602a90a96b91ed063e01ec1f3d07cb01db207a801f32481df6077881de0065a81ee9075f0e06e801b7c6e6761061b86959065d8d241cac18036dd0010658dd2e98e81066f298f24ac143f061c42e14860100183e0646069dd2148681854c92b0419af0749c0281db8065881d74076e9bac02150481418320a0615324ec1066cc6841939780060aca84ba41a2611b9c0060d81835060b81829060a8db89f01db3064f41d6f06eb41eff07694d8c1db5065b57b4186b (cond (Nat.blt j 28) 0x588419ea6b306e981cae0f4632a90b044078f419b383a920a042fcd9d521886810689400629c27630a007b365068b80062941f81ab12fc068b40062dc18b6062c018a90f706db9c9dde88ec1fa206da86078a01e6207ee82f8dcc1d62061a01b740d864180418bb11d7618e81070801dfe06ac1cfdd8b2a4c8241066fd7e1ce9f940062c81d3e7760b7234069f0ccc1a3c0b86a97e40018b2062bc18a7062c418ab074c50d03c81aa323606cd4f90db81c2307dd5e801dfb06ff4f3ba074f418631fd22353f062dc306da41ec1e3f078ac2cc2c8186707ca82d82d01a7b66d3327e30a586ba92a040062bc18b0062b418a92343e20f006a84d3b8074ec1b3336c061848854f418b507085df82dc1e2b181bb91ed7a50c889d76192815a107c32f7a00018ab062b818a723207dc41df706fe4da8183f0d86318041b301fe0ed069f81bb0536421a05bfd9a4e8c895b95ef5cc80062a018ab0629018a042d06ff001d50c010ba7438048b41b2c3653bb0e9069e863b1060e87bc4b01d341fa536062b803619481060cc036d95811f2060e81f3307da81df006fc81d2607d99bdc2a59bdccc1bae06eab5fae16811f8643920b04281ed9bbd9ec1a2e00187d061c4187206fd43908a0ed8ed42a9bd01ec1b1c6e666c2818b307bc01da3075cda81647e5c9067bd9fc19f31b3075ece9e610c4241 0x4af69bae5281071ad185458c82814b306b913637d84e92b040063e818f60c1f2a1a813d06bb81eeb0eba87805b81cd40063ec18f413b27f3b7075b04881a81ea6079b01a30541e767a61c19e62cd8418ac2063f8062c03075c8192000dca450568819a326c0018f3063b818f8063c81c727bf36673277f060a9a84cadfe0035d910106af4f37874ba92a040063d818ef0759c1941e67068ad0079c7b650ca4114cec037251813b006295dfc9e03ed098199d7710e81065f3fb10ca41064cc1d6933f26b72b0608dde00063b818e3063a818f006007988b77c066f01e6c2750f813106b8908ccc4fe419a05bf579063d8385dd1ddc300db752048b58d17881bb90018e1063b018ee063a09cde07980977a066e81e6a42112f06b80fdc197e5bd577063d01f26f964329048a81e3d32e067b41dfb0f53eb1d981780322b07795fb41a3d758421a0400639818eb07195ec91a0add19f5fb21281075c035d08601b74c92b0400638418b532c37406ab4ce51fc00638018b9581e38067d97f01e36079c89acfe41b7e2913270679019e6067a01e2e076b01dfa1c2dc03b2a501063ad6d6a58c8241341e66066f00218c0810e8963a20b04afeca209041a250018b3062e818e0401e3206de1e91d6e98e812643f228c8019bd0789c0298c941078b802150c41066fc1df1066f41da30e575ba83a041e68))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x10aa381eb80818a2720141b281637e907edc18f413f160072a9fb01d720ac29ef81900064f8d07acd33fa063bcb881be10feda4804ff693618e816c1ca7060f01b3700192d064d4193b2bf06ef8fdc18ec2a107798a98a07ba018332a4076901841f681e6061b01eb406580eec02a4c9417b97e0a85b92b04c885e4e7a900543240418eb076a4df81f7d00da86306a1ae4ec1063f418f90da8548044d81db00da7548041be9134a75b92b042b8ad00064c8fb818e32b61721c1ff17be070d4a91e881bb5278601f3f1bd0618c18e5077c419370fb0054321046d018247736f9134070e10775078802b0fc50d01874daeb85a05bc436950e01081eb86f52ab073b003ae075dd7c2952e4ac14f8076c018f4001929064b019252b006ebcfa018bd27d076dc5b01afd07d841c3506f8c182107a9c307ee81ca1074e4ebb2d90ca41069801a3e075d09f41e747fc070b9df9ba01c7607f00192a0649019234018b938ab81bad10186d6eb063c41da506f841ea50728c18750da7438041de4169070c9ff8f9418ba2ab4ac43e07b4ad42606bb818be075c92a74b92b05f0019280649c192006ef81ea2167070c0295086017fb2aa06ea4f8818b707f32a2770d865180418b85be075d8dad180f9403b699812a9a5d864a0419a6a7d865a041c25071e52b01ddfc81c73068dc1e6f071dcb8697618e81 (cond (Nat.blt j 31) 0x41af077a13022e4a1e950681fec6429041df80608eea3192c100197b065a06edfad00681818252ff06ff9cf12b5d4a20a107ea019a007fa41e7a079a81e60204b490da541804306b941ae9101ead063f50618828157a00196a065d419664aa1b806da5a4a03b842413f07aac1a790bb0608dee83f4007dac881ba41ad4077e9588193e0019632fa06fe5cdd2a1847d07eac1f0032e984158ee41ae0101fe3078e8036a1581854962b042e94b818f6063d0d001964065bc197207d98196d4a45133b61fb1c6c8bd81b6347a0688469028663b207807f8819a1069c41abf76d0729c1db507b8418f5b53c92b049764065144e92e1d881e683a47f706b81dcdce108681077ac369cc601a7b543a04007d84193f065a8196d0659cbc41bf072e00da876046b11f81b3d391d019fb17e0a1801c81f79065c4eb04f0707be41ee506191fac4a9fc8369d0601064ca9d2e4ec10779400658dd944c81ef607b88186174db53a044984f00064e4196407cec19342eb06d07dd0196c4792483ab6b91f01a706ce11bc19f61790a0ece9c032e4cc107df661504241854a92b054bc192b0779c1dbf6124e5065dd60dca548041eb4071d84b294f24ac127e07bbc1ebb74da53a0418390fe2e200192d06ca4498196f078940064fc1931064e4b8c1941f6c065905fc1be23fb077a818f0063b9407ff9fac1c62 0x1066a819a51c1eb71a107d966148424133b4e90793f706ad01efe4be079f215258ec176707cac1f2f1f6060985d40321d54106c8018d407fb0183f0fc0fe2e106ab81ab02f107917233dda8e96b04cd4285d6a18a810019a4066bc19ac447c818223364e406e8c1d12e81a611e40a298fc92e419e106ac42867fe9542904d06bf89077d060084214041aff07a9d3dc5e41f3d062a05b82a1486010a74108076a3a56c1068a91b40065f819a90669c19bb101def07ff07b1ff087a72c1f764be06df41b92d0fb01ebf0a84108041aac06be9eb41f22701e261747ed78010c40c1200065ec1f6d066901ff91e97f915e9019b8076e8800dca80041ffa00ca857041cae07db41f714b90693e71c5a19a81eba06aa01af607bf8cfc5c09a8b543a04407b8c7941afb07aec0065dc19a2066812dc19c19b40a0e898c28381e57f5072b0407dbcca41b764ad068d06dc1fba068e0f94fa50c45a41b7006607ae16d41aa6a8db65a056e01efb072941dff16d7e67e812d2310a73108040065d0197f06688197d1e27f232607edc2a0e4b406dcc1912a81a37068d4f881c2543e5dd8c1bcd201ff2066c41aa1072a41cb7072d54c836150601162664064904dc4e01eb40da841805206a841ef71697e208f910b04a5fcc18715b27ec077ec18260659c0065fc197c1bf3234b106dc018529c1a2e1b143b)) (cond (Nat.blt j 33) 0x10097541040067d5e880067a95b4007fb4a880067a4026108410019e8063cc00679cef800679818790019e626400f2217fd07ba4196306d84bf8c94210842010019ef3418b674db62a0449c3b5d0e01edfcb7a04006794907abc28a500a8753041ca207d981ab6070e83b69d6014feedaf98b05addea99c43f019ee064f01bf6edfcbaa05df019af6ad061b818eb0024f800307dd40081f770019e1066f819bd4f636807fec1ff922406ed43a82993ad3b01a731f6201ced071ec1aaf7e7062e42fc1f3f1f11c1d3d0659c67e3101ba90f842806ccc1b2f07aec1a690699dc98ebd3853fcbc32d8842412ff0f90fa36ba74b62b042e80066ec19be0678019ae066e834f322106ec828d3a45768069c81eb007bb81c7807cf01cea0bc06ab0d941a704f2063815955d418e23b84324fc46d069901b305b8062c41d326af07cba590c824106ad55cc1b35001fb3066e019bc3630e507fb019e44f11ff06ec028539d89837f8069b87c53981aaafe96429041961061911a53cdf8c1e3906694007f4ef301eac090841981f818670019a91fc060b0b07a841a81ebb16e0a0a1b4ee07e4e33604ed06c9c1b2b07acc4062bdff9ee019e51687b747c577daecb5a0480ad54a862a040066ac19b3066988079f9833d4eb07b3f906ad81f204e01a2101f3276a081dfa075062e419e247906f1818390019b1 (cond (Nat.blt j 34) 0x106ba8193b001ae906590006b981bfc001ae507084006b91ee4006af01c3d001ae2875a92b04006b8818f8001ae206480006b85cfc006b8018f6001ab0171001abd071bc006ab9aec006ae41c6f001aba071c8006aac1868001ab9071d0006addce194a81001ab56e9001ab606484006ad41829001ab0071f0006a8cbc4006a8e10e486c1001ab007288006abc1ca3001aaa7f3001aaa2a5001aa80729000eb072ec00ea072f000e9072f400e80738000e70738400e60738800e50738c00e4feda9490400e036e003841ce500383fb699241002fbfb5d9241002e8cf40069dc1ced002e81d26001a75074cc00b8074f000b7074f400b6074f800b50758c00b4075a800b157e001a6e075f80069981db3001a65fca93290400698c18f3001a6b076dc0069a01de0001a680779c0069981df0001a65077ec0069941dfe002952b800698c1e2e002941e33002901e34001a38fc93209040068d81e77001a3e079e00068f81eaf001a2e0ab001a2e061a000790ecba78040068f01920001a3b064a8007600fec970400689403f724c1001a2d00dca70040068d0036e9c01001a3300ed874040068c43980068c402ea1d81001a2f00ba871040068856b800689018400688c02a1d44100286f0098653040067cdbe8007fe4032e51c1001ff74ae0019f700b7643040067e87e00067b4026150410019ec 0x41e7b501ce572006fd400a3981a653028b80b7081df8070901e780ed4ae06cd8ba819ed00282706ce41ee70a1a401690f80a3b828c49c5e45d06a0739c9c0150408117e59042412a40a76418042981b33069803a14e19068107080283e003c459068c036a1d016c800a7512043b6946010a0b829a006406af843b00fd00a75340428ad0ac0b12b2d9086413000a0ac297d0ed0a38c3d098cdea976d928123d0628c19e00ee06ca000a0a4297b1670eb0a3843e41d83c82c070ed0fd06c9c1b2906bc419bf00a76440590e50ac123a2771c1ab7101a39068a01fadfc9210905a385d9d36e4a8100e983cc498661747a0698800b20a08c39428bb0f316100764360428a807aa8297406f072a81cb40af070b828a20a107e0a6061ec5b819f927206ac9875db64a069f6d92810ce883bc4883b5d4e01068f520038028b60ee0e7068c019ff17916c005d4a8c01745e6005d41a3b005d05c001730698401720698801710698c017016b005bbaebe62c1005b41a67005b01a6c005a41a6d005abb6be5ec1005a04fc0167069cc0166069e00165069e40164edaf96b040161ebaf96b040160ed7f96b04013eedfcb6a04013c069f0013bedfa96a0401365fe001af0061880137edfcb5a04006bc5fc4013406cb0013306cbc013206cc0006ba419b0001ae8525001aeb064ac006ba81bbc001aea065bc0)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1081a30181b79078cc70a6901bbb00283012f0a190953100ba94305bac3942831081a3c0a49c1b7d068fc012d0a1894bc59c1e81aa275db94a053b41fc0068ac3941b740eda8780400c2a2d17b06dd29d7252c1128004d0292a0a8b5d07ca940a7b8c0a368609cb41b7406dc81c3e127005f880a28c31260a0ed4a02160682941e428633800aac0293806a999d03b801828ad070ec2e428a90a0fd9074f4293753b16d07fec2e028b1069902a2f06fa54e4289db6d0a810a180007c946734068d81c291028bb0a1fcbfc1a7a0bf07bfe9b6e5281074570070e29b7252810a0ec4bdc9c1cf7005c41b6aa76c94b043f8007aa81ea872306da801290a3fd207bfc907d066bc2a221270a0fc6edae1ca0a07207e1360ee0e572b0a4bc50c1a3007a9c70a0dc02a594c117c01ad82dc1ef70a0f4b56907906d0a0dddb6e5281005d94bc58418290a2959881c3906ef43cc1a8193406da72a3e52c1065f81a0007f9c29fc724173065d15ac3c8282364ba92a0428d7f401210a3dca07bdc29fa0ac0a5fd290616c0a0ddac1c80369d4a0112d0b00e50bc0a4981ef056207f91952a070a829ae0a6b0036a198106695c8430689818b67200a08c02e9948100295bec1ffd5650029d1fc297a0fc0a3c8507bc829f50fa0650eda658046b421280ab0a48468d4f54941c250a0a41b3b0a29dbd01d3d6f5 (cond (Nat.blt j 37) 0x11330a48c29a70a3ac296f00b8641042a3207a801e62072985801aea17a173467069d41a6c0a1d01bbe066a0e1f012c12f0a1e01e781c29b51740e61775b30c4182938068e401740a2a468429771af0be0a5941b888088828bf068842a3106ef4f6d1844f84fc1ae90a69428eb0669c1e670729c5c82873347bc4ac4b82877178079dc60a6d03945dbf2a55241fca94090403f29141079b836a54a01068d0506e8429330699c1a35007cd69028700699436e98e01067801a31069958ea54a81068c42930068cbf10842410fe00fc94505976d0a810f40ed65380407c19a40bafca8549041bb60b8069d40166060067cc1baf13d069e820a19cc069d01bb51b0742e1c8c1ee7005e01b780a2c05c829680fd0b60c187556206fc96d003f2a541002d04fc28ae0a88048419f61b0b64ca2b041972170fca9429042860004dc1aa2173069d05d01abd16d0a58c5ec2a81f6307fdc1eeb0764318057c428b40a1e81b7c101cfe5ae6310b20e9068983b590e01076cd936e4a810a0b800a2c45c02aa90a3ec2a59941a24441a230af076c428801b60f20a0f819a7013ec20b9001fa24fa6a80ac0a5b0e1730a6001fa74058c40a7cc28ad067075d42b81fa14f96a70eda738042a829685dce990a8100036e98811610a4dc4fc1e3f00b8645041f2607cc830a91395ee00a86410401312403b69d01 0x10f657113706ec44843f800600af00a7543048e9dc428b7068b878429b71ef0fe0a6941fb7073ad9982a6d0a4e429290a3bd9d81df1601d2516b30b0a584293f5ed073d46bc372a1a0100ca84704306aa41fad0a6ac51b2bf25281068ec489ecc0073ac02e995c1073e029221ab6ee06af5d981a39001abe0a78429a75e50f475a843a042dea0f24ac1068d83f436ea0e01001ff51f3072dc29bd1e407e943dc1aa11370739403458058418bd1b60a6b01fac501ce00a9881a3c0a3901ac28c8bdd9828ac1b41bd06c981abd38b104cc362b0ef0b5065b46944c41ab7cbaf98b040077d85ed9ec2926073881f2c12f01122c1b30a6a41fa9072f428e113e2818ba1ba06c8c1aba202a3f068e402d908c11b7284f028fa63706707f7620a2a08cc1cbe0a3f07803bc03b5d941067105d81df3077e45dc51c1a6b0a58c1ca165db43a072d0c4241001d660a1d01ec28726230650ad0f417d0e706abc1d78068b41cae068c03b5d4601003d04a81ca00620ed6518041881ded0a1bc0201cb40a2e01cbc1aa0a6806e039c296e0a3c81dba07e802a36068c18bdf2231b1061b0287c1be1ab181afa06ac4021908c16c1d6b0a3ec8ac5c3ea50ca41921ca0b041b630ee64dc92a04485c03ea508641062a03c83b029aa5b106c1b10e40068c29791b10e00a59c8888905d828ab0d7748ac89c5801db3)) (cond (Nat.blt j 39) 0x10acec29e10a7a532771f52790ea742af476c0b70a0e42d81d277fb0a4ac28f307fac1a6a0a5ac1ae7067061002b3a0a78029e80e90abcd200a7643041f7b2771f91e51428ef182d01fe93eb06bf0292906ba41ebb074941fe11ee101a37068c802a18c81163068c83b698e010a284a0ec13f001c34070e83884f40347984ec680b0aa0a3a40107a429640a6a07f41b661e0309dc2a2b0a3a82bc60a8b44f05cc3c4285bc81ef406ba403619401070c4036a14810a00090a5841cef0a6949d01cff76dc94a04293c1f4061901dbc0070a4fc7b029a326d2721e4fc94209041b251290a81b607bb81eb006b8c1c2c067d81f001ed141d2f06bc04e49ac1dff0688429370eba638041eec07ab81cf80b106b844cc1c30002b2b0a6c429b90c9a49b87b86f81cf1073cc29350a3ec2937077f618f28ac107ee81dac0a5f8293a073a01a01dae060f800b817626c069264073dddec29350a384a0abfc1a6b063d01c2d241af2145f029b7102a6d13f133f96532907ea590a4116d060841aea1b8001987085e48a01b64143128139002d0194981ddc28bd181a67070a429251e70a6f45c818ea5b73750719dabc6d45c41ae8067d84ac192700406bb450a4902a761e60a6f05c7f2d90a4106ecc1a6b37300206bac30a4882a740626a71221e6065ec00829210a9cc9901841cef0a4b45b928c6841864 (cond (Nat.blt j 40) 0x147c075990066bc1b220758819ed06abc1960072e02142b230a4b01b39061f829a20c1975069f00067b42aa02bf246ac310292b06ce020a3ec1a7b0a8ec7b00451e81af32645e11f9069d01afb0102bd1c9d898d7802a210a9f8a8419eb08292906cd81a6a53c06a9c7a87e01aa60a8e55945b81b2006aac03c888af09896fc2a20223178065d01a6313f2a486414aa06a947a01afe0689c2a3706afb29be52c163c00c47506bb88fd6f07d01b7dfca9209041afe06c800281fbd5b206be98e56f42a331f10036a1920106ad05d83a801c1af706a888b859550742108041a6c74a862a042862002ab50a4dc1af307fdc00c99c0082b610089829fc0f30abf5c106d81ff60609028fc0c1fc1d661af1f506c9c20a4d81d2212107fe05b01b59a01aa3003c82afc6c89429fb0c6d41ff50608c28fb223081f81d651ae1f406c981c45dc5d999c6b402240a7e821b407fd1a17116c26d0ff0a4d00649f47ec9fca88a902b610a7bc29e72040a9982a641f2167346b07801e331e15c2a270a5ac196b0a5b42ea14e010a3d02ab207b881cac0aeca9fc4b0428828c1b690a91b706ae01aeb06ae429b70050acf829e40a7b1627c27f2a10a8d441bd078c06f82a240a5a0296a0aac01efe07b801d2a072a82f01b68061ad25ec06bcc02a1940100da867042a89b028f407bd028c00a8c828ef0a3c42 0x41afc078e09d0297a0aad41aa827e1bc0eba75804aa81b7a081b2e06da01b750a0dc1ee706de41b76001ac18ba0a5981cb206be802e188c12730abfc1e352710a6ac1af606ce81ff700db65204297627a0ba2b522b76b07db0287e0c4001aa212a072c46c80062d82962072b81b6006bd81b2b078c869400660a5e41ced06ab81b282ae1b71b11e80740ed86580403b5950106a961b6e52810ed5438046c01b3b684901b2606cc9536e4a810a4a82a6a06a9c1af00a1f8006006cbc1fed075cc1b305f91ab1e2074e43c007c28342ec2725ef0a8c02af40a5c81ff80a0c81b2f097e06a87841d380ef01e2715ee0a8bc2af30a5c428314a706ec42b3a071ec2af70a0ccbac2242bc0742af20a6802b7a075b829bc0a5c01ff606cb4293c0a4e01d7c062b46dc3fc41bd0ed074d01d36277265062ac2a6627d66c421c90b0429f71e765dc42a04006d882873062a42a6327b6690a6fc1cf7018642b6c0a0b8b992881bac0acd49b17a42a2a06bec5ec2abe0aaf01fec5e107541a801b29f9431090599c1b270759c1b6006bdc2a61075ac29a5071f4286500fcb620428700a80a4d82932075d818a60629c3e45fc05562691780a7fd7982a270abac29a10a4fc6d8032e99410a5a1db01fee0a0a18e950a8106c903901aa6074ec1d2b0a1dc6802c81d7d07d0abdc04c2aa10ad98b8099978c2a24))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1073d429bf0a7cd4d81d3933e0ac882aee1fd2340e075db93a05976e4a8106d06ea02aa10ed5418041bfc54db93a05ec01a40074d01fb00ad889ed00aea41f283ee1028b20a1e057af0cad07ac29ee073c02afd0aba41cac0bb06506bb81a01c684f60fda748042aa506eb002790054216040255084107c9028740054211042c2300642140428a80acf028ac3e80abbc03254941079c41a627681029a106b841ced064e81ba636d3780a9fc36e95201079c93b8032e95410adc01b2006bfc00a3079b9e94b0a9981d2a07e982b38182b7f32f074d81cec5b00aed81e82b3c1fc071d819ff6e9f6d8e811ec0eda748045c0ee2a36d92810a9e5ae13a41e6f06d881ae806bf1b0a7dd2b01e8cf889d536d8a8178007e32a2f50ba754804fa83a9d520106fbc1bfc2ed07eed3941ef73bd0a6bc2aa90a1a440a8fc6cc1deba7db93a04029d8d012af1e5072cc2bff1b81e136c0799c29bf001dc1e41f7c0acb82ae123b23823e30980d57906acc1b690a09840a6981d28074a81d2c2b32a00a7e029be06fe41e642b946006fc9895887242c11f0071add7718a811ed200242ba906fb81b47bc1c690c2b72a7db65a04e001c81d02b2900a7544041bf306fb0ed029363660c6c41e3e06fb47a4475db62a0498ccc000711e81bc0ed754805d76e4a81001b41d7d07fc5ed41b7a001b418bc0a5a01cb4 (cond (Nat.blt j 43) 0x10acc41bf20aae97f57f02075f01d7632b003a032e0077dc2b3007accdc01acdcc1e6506fc42ab95fc5fb0adf41feb06f82d9724ec106ca02be30afe848c2ba0260072e88d41cc28019c1b7606f9c2af00ab80653006406cfc00e636e0693710798c1bef0aadc1fe906c9c2a194a0106ef42be107ac02b2d0a89829f2074a04841c320adf81cb806ffc8cc1f81df406506dd01b7106f942aee06ed42abe070f553724a8152d61606cf09ac036b06b0aa981989e81d6a0ade01d2a0a6f81d76063902ab4083c41fb4072d819750ff00388da81949e429bd0638c2ab3075d41a82aa50c2b7736d078fc2aa97a40aa841d690ac88ae8aec1df5077c69ee50e81065ccdb98fc3f41c3923a072d08ac6c0ef8ecc1eae0a8c16f4196706ec5f069f400e00add4dac1e3d0aa9de88da018c1eab56736e42124372486010a9e0ae0adc1eba077f81ee2077b81aee06f9c193a06ebc1d260a78829ba433075ca9ee486813e50afc42d403699501236237703b69c601002ed4fc2bb30075412041be407584be41fbd742bb62e10a79c1cfd0da721804fbc81f70db921804ac440b08d4841ff107fac2ab1072ac8d83983b5d060106f941bb774dc93a0428a12f106f8c00b50a78829f607ee01be006ddc2aa606de430708a9ee50a8106eb029af073ec00a78029f4074e81982a81bac0729838400b2542bae 0x44886bcac01ff908b80ae82b271a85e80acd8bd499cbe1cd069469069c2ab906ee800a4f82f800fb0fc0a0bc2c670709c2aed078acbd02a290a1fc1c28081ab66f2071a4c9c0183e83ec1ffe0aec113220a8f02a28401bf33c2bb4274073b81d3e08282e078a8287e0b1981c2707099bd42aec071a0a6b40b30b6005183e81ffd3c1b3b40c842a2706fc8e0aecc9a075a127600eba720403b69d810ad801b3306cc829f3074ec9c540a8e42bad06fc41c260f006fa028a50b0255841bf40ac942af10708428e307dcc1c227de07094188c80cd5d36e4e810020afc800f5071a01c7507853e4360a6f82b22003cc1ff7241b3528bec2a2106fb080aeb49881ce726d402b3c0aea42bf0074dc2b41d070065321041c60cb653290428bd0aa06fc82aeb53b0c1801beb0abec287506e8401d909010a4b818e2003c01b3806ec862f70a7f41ff3141be8101ce30aea42a310ae972d90c24106ecc2bfd0aa22d0abe01b3506df8292c003b82af90aafca8c18ef06fdcdeccac28b90a107da41bfc06fe01bfb003b4282612906fe02abe003b022f30a7e42a2d075cc2ba10aec41d330fa074bc29e72f907ef41fb1072fd0e418ed0e30aaf4ab81c390aabc197e002b3307fb82ba037306e0af9c3074c890a7982af4075f90e4ac0193a061ad8bfe5948641263072f41d828c037106c374079981eb4)) (cond (Nat.blt j 45) 0x4ba4e881b6c0708428be070803a41c3d0b294d8c5006521304be41c2c06e9c18b006e9829f9ba6c92b049b49e8ac43bc3b03b8012e141bfe0a3941db3321402c612fd125501ae80af8cc889dc78ccf01a731e606d88e2bf0ac9ddd43f0012c12d101bfd0a3901db2320070e42ca10cf0b180bf04902be20a2e81aa94c1ae706cf0232127633b120069c96a41b6106ea4af95d82b26004b04ac3070e02ca00096525041b3a06fec28e2076c02c3e0af8028b806fe838c1aa72fa35137c0ade42a24070c4197606d98cec1b6f06dd0af0af81c272e54680ac901ba70acd02a700a7d0fa42bfb0fc0ad2ad0ea0e8004a4c401ae40ade02bbf0b2c4d89ba57bc01d909811c1c3135806a95aec50acc818fa2e82f026106ed03076b820b0f0481bf83ec2a22070bc1b722e300ac41965070b8bf00068d3ea5886410a8cc9c80070b475ea0b2b0b06afc186c366734068b98942aaa078f82aac066ac18256ad0a9d01b7c076d022f90f71400adc81c2a06de8b858e801220b2b0ce49942aec6e22e7157a090adc42bb83b02e52e60acb02a72076c81c7006fc81e36078c0be57b429fa081c292b52bf07ff86b402f92f626b7380ba9438046a069c2abc0ba9528041bbc003f8506ae42b690adb428220aed02c3c0a0c81e2e078a01fe400b86430428a13a07632f42fb070a82ae70a7d43068b01bed (cond (Nat.blt j 46) 0x12eb00ba866045b89902a7d0e208006455e3058c5a4030181635740f0b2c41ebf0a9fc207b84dd01ca61429bf0648018e73e11e906fc805c950c58b4cafa941090418f4074fcbac18ea0db9438045a0015a54c1c83942530acdc18b30a9ec18e91ed63a852a04beceec3b594a010b4941ea1079cc1c390a8e4b958ea1068173206fec00c2ae30043818e8003359101e8008c0a6d8011607ea401130a59800d616f0030ace800c2b610020b2c80205b81c790070ada001c5b01c2000616b063a80145a81c3a005169071cc020286d0070a29801828ff0050a5c0010efc0102ca000606d0769c0142a740040aa8c00c2aac0020afbc00637ca0af901d682b62aa202c720b1c04d003e595410a0eccf8bf81de10ad94032a54c10c2af6f95210905b2f532e07180018ac84077c1b0b1b04c0ca0bec2b621e60af80a982838076f81b422eb2f5632335075880142bbf2a50c2837076f4cacac41b02b2b78283b070f819e132d2a1075841b23fca65290400ccfc3b4ce82afb0aef4a8dc0aa9c1de53c2aa5fa9632904ba41eb80ac982aea2f53c3066c419b3070a0013313468b071801c240c2a630a9841de334a84cec2a7917107bfcbc81e6f3fea5882410ab993e90ec1c3d004c890708980ae8050a8ac1c383622e30acac24a2004c04c57101c370a8a82b7f20c802be63612e20aca84841b7a 0x1003081a41ef20032800c2c6a0030aa9400c6002401ee301149006738188f067cc1b6e))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692, v1110]
      cases h 6 9 12 <;> cases h 4 5 6 <;> decide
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
