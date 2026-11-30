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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,true)],[(1692,true)],[(1110,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10a5321804013d085321804013b075321804013906532180401370843218040135074321804013306432180400be0db87080400fb0f807654080400ba0db83080400f407653080400e007643080400f007652080400bc07642080400ba07641080401210b321080400ff0a321080400fd08321080400fb07321080400f90432108040000005f0403fb7141003cc03fb6d4100b00fdcb40400ef00edba50404403f2e4c100f00ecb9104007400ecb8304007207500dcb8304007007300dcb8104007100dba8504006c00cba840406c1b4036e600101906800cb98404006900db87404006700db87204007c00ec96004048036e590101000ba9660403802ea58c101d00db8660406c036e190101900db86204050032e194100806c00c98650401800001bc100b98650401002a1d94100000003c106f00987650402c036e150100900db85204010032e15410000002bc100cb85304000000bf04036e1101001840261d14101c00865440406802195081018008654004059300765440405110076542040540261cd4100d00765360402c01d94d0100f009872504000000cf04032589010040076526040000002f0401d9490100000037c10065426040000001f040261c541010008321404038020c840100c005321204028014c8401008004321204018010c84010040032102040000008f0400001fc1 0x6614c4241002c2594c4241005f7b7084241006cf2e484241007e32e084241008ee61c84241002926148424100292594842410039bd508424100393950842410038b150842410038295084241002fa55084241005f43fb662010080fea988040183b2a62010040dca988040000003f0436ea6201005a8372e9e01006f03f6e1e0100598372e9a01007bc3fb25a01006d836e1d20100580372d9201007a43b259201004f837219201006b836e19201004e0372d5201006a836e15201006d03f5d5201006c83b5d5201006c036dd5201006b82e1d5201006fc3b595201006f43b195201006ec37195201006e436d95201006dc36995201006d42e99520100316700986570401b11610b965480401af0d865480401ad0b865480401ab0a865480401a91a60d765480401a71a40b765480401a51a20a765480401640db87380400ee0dcb6380401770dc963804013e0db863804013c0db853804013a0db843804017717407654380401360db87280401340db86280401320db85280401300db842804016d16a076542804012c0db871804012a0db86180401280db841804016516207654180401240db831804013e076531804012a07643180400fe0db82180401380765218040124076421804016b0d832180401690a832180401670d732180401650b732180401630a73218040161076321804013f) (cond (Nat.blt j 3) 0x1fedc9290403abfedb9290402b5edca9290403a7edba9290403a5edba6290403a3fedb5290402adedca5290402abedc95290402e1ecb9529040326fcb8529040324ecb85290401b4fe965290401b2fa965290401b0ea965290402fccb865290402f0f9865290402f8ecb84290402f6cb86429040275edca3290402abecb93290402f0fcb83290402eeecb8329040331e9873290402eacb863290402e8cb8532904032b9875329040176f965329040174e965329040172a9653290402b498653290402bccb843290402ff98743290402ae98643290401a2fe543290401a0ec5432904017ecb5432904017cea5432904017af954329040178e954329040176c954329040174a95432904017213698543290402f9edba9190402a2ecb84190402e598753190402e398743190402729864319040166c954319040164a9543190401621269854319040274cb85219040124f965219040122e965219040120a96521904026298652190401ebfedca090401e9fedc9090402bbedba9090401e5edca5090401aa262cb8540904023698643090401f7fcb92090401f5ecb92090401f3cb95209040238cb852090400e8f9652090400e6e9652090400e4a96520904022698652090401afedc32090401e5cb9320904022acb832090400ba965320904026b98741090401fa98641090401200b298541090400b0 (cond (Nat.blt j 4) 0x4047173db82a04046cb85ca2b04046ab83ca2b040468b85c92b040466b84c92b040464b83c92b04032e543c92b040460b86c52b04043eb84c52b04043cb83c52b040474b7c962a040438b8c942a04032c54ba82a04032a854a92b0402fe543a92b040475873962b040473874952b040422864952b04046f873952b0403fe863952b040426b83c91b040424b82c91b040422b83c21b0402ec543c21b0402ea543a21b0402fa54a921a04043f874921b0403ee864921b0402f42a6854921b040439873921b0403e8863921b0402bc543921b040433879521a040431879421a04046042f879321a04043e748321a04043c648321a04043a2e2548321a04037bb92ca0b040425874920b04032626e854920b0402a8543920b0402b8541920b040320268854910b0402a2543910b0403f9879520a0403f7879210a04027c431520b0402ac415320a040278435210a04032bfedca990403fdfedba990403fbfedba69040325fedca59040323fedc9590403f5edba95904037efecb8590402fdfedc6590403effedb65904022afea9659040376fcb8659040374ecb86590403e7edba949040370ecb86490402effedca390402edfedc9390402ebedca539040368fcb8539040366ecb85390401f6fe965390401f4ea965390403a5f9874390403a3e9874390402281ecf9854390402bbfedca290402b9 0x1016f2e3b25a81016e90eb5fb25a81010e35fb21a81010db5fae1a81010d35faa1a81016caa3725a81016c10d29f725a81015dd0ca9f6e1a81016b2ea325ac1016a90bae9f25ac10084f300857200957d0095a20091a10085ad0093e800a3af0093b40083e700742400643100543a0044a70034fb0024fc015e14d54fae1f25ac1015d94cea1f25ac1014eae32a5a8100fd2df2a5a8100fcadf2a1a81014994aea1ee5ac10169fb6ff16c101697b6fe56c1014bb2e3e56c1014b32e3b16c1014ab2e3a96c1012a772ba56c1015ef6eba56c1014932e3a56c1015df6dba56c1014832e3996c1013fae1b256c1013f2e32a5681013eb2e3d52c1011e772b952c1013db2e3952c1014db63995281014d35f995281013ce9f6e1281014c29f595281013b2e1b212c1013aae1b152c1014893a2e325928101482df25928101392e32952810138ae325528101489382e319528101482df195281013faa2d95281013f29ed95281013ea1e995281012e69f6e0e81012dcdb9db6e0e81012d5d76e0e81012cdd36e0e81012bae1728ec1012b2e1b24ec100d9addb24ec1012a2e1724ec10129ae1324ec1012f9292e3258e81012f2df258e8101282e3254e8100da952ea0e81011cd3861da54ec1012fe1d254ec1011ba19254ec1011db2e3a4ac100d8150fa4ac1011d5976e0a81011ce8f6e0a81))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1004b04c84a1aa94a57bd6cc1807e0025884c127b2770095327041813a436dd0601060062b74c93b055d538fb24c82410086523049d32ea14a415be74a853a04af0e8800ff1231290fecb78040324c9411bd57c4fe0fecba8043fb2da013bf3ab2234be0db7438043fb1520100b8651047e85f2d9724ac11d5a003254941162ba8c95b06df2552816264b324e996e436d90e01491d6d9314ac15650190e54ac12320a86438053f85bc00f24ef37e11aa96cc1d0c420173a852a04ff8f89694aa8ce968d2acee800ef66137b0076436055a53afb24842410096211042a188601113d92988a48fcde4025484c10763108054c94d89fcffc0332b86ec5b047b54d3b1484241019ffb6ff2ac10038b6ffb2a81002e772bfa6c1002fb6ebfa6c1019dfb6ff26c1019d7b6fea6c1019cf6ebb26c1017f3b2fe62c1017eb2ffa62810179f2bf26281010e97db2fea62810178f6bb26281010d97cb2faa6281010d32baa6281002a36ebf9ac101987b6fe5ac1017ab2e3e5ac10128bb5fe5ac1002836ffb1a81011fb5ffb1a81011f35ffada81011eb5ff2da81001e36ffa9a81001db6ff29a81001d36ffa5a81011da9ffa5a81017c3b7f25a81014d772ba5ac10189f6eba5ac1016c32e3a5ac1011b369fa5ac10119b5fb2da81017ff6fb29a81017897f76fb25a81017836bb25a81016fb63b25a81 0x4dcc01be1e232e5d8ac0299090153300942130729b952c163a942a06df298e8100fa8300ee5372f630006c1af08d02ea586011e128032a48c13e455d2ea4e810dca878058dc388032a1941ca8e96b050e964329042e990e01006c46bc69c6ac6b02a8bdc28c8cc2b54f01c050e25f83f31b9eca932904eeca9529041c535d8a97c15ec65329055dc4a001ad1a31ab1aa1a71a906c2f307f2272f90db7318049a93d836dc860107c2fdb7c952a05e27026e06762b5ff0bf0b1ea9632905e1b1ca9e52b07f9484241ca9fe5b0430abeca6429042a44a40eca9209058d17b0025080c14f400a9424072a7952c1005d45e45e85f548436ea1e01201821d6a4ec15f819c5dd60036ea44167c565cb65329056f0322ea7b16c12ec0af005cc5d5e7cba418c28c016e1724facba93290595f867b87a964a047f8293aa4842411b2ea54a4107566e9b256c14eb6c36e992015bb643a92b04a075005b45b13c89baea7152c187a942a041d61ea54a8187a643a072ea54241ba6c54b05086542c1456c81b6d9324ac10059534e91aea714ac110032548812b700ec955041e4013916113d13f4e587a921a072ea48241eda9329061d2a4ec187a931a0479bb6a54a4106e87a954a061ea54e815a22abcba652904190036e9901ec93109054c6482c1520578b65c93b0401341315f02e3873a92b07b6a48641) (cond (Nat.blt j 8) 0x135b8054f35b74f29ba56c16a70770f70ee162b7c643a046dc78f193a4ac15c02312352392371352f16b013e12013c3fbeca950904eb05843bc36a30f30b613e07e1bc1bea63e52b042d02cc05aa0f00b90ba942804022c22e2362305b20e2130b75c93b05ac1888188badaa83faa1e011c36dd0a01130365748653a044cc9d1ce98dd7efaa18ca4113123b67857de952109042ea14a014c022b22e2245ff1282e46a35780a420cd0aa0485abd3a0cb1a1c03a5954100e9625041e9380707b12f16612d07713200a8647041df2a3952c1a64c92b055ed9c8022522833664a895c81fadf2a4a8117fa484241162160071281cd2e84b02ea5520100a95250402202231ff27d56d079181b88b491af4ffa86e92b041dedf298a81621a50b05ce188681032a3a56c106a00e95250448802e7066b7ca84a0498803aa1141b7ca43a0690fa4ac1007c87c07d84b83bd684d88d80cf01ac2ea152010e72b30656da1cce44c4614fc468d78994ea4ac100a6533059b0fa7b2a14e417401ee1ed1f11eb3370e3335b7ca54a042ea4860112b3af3bd4e933b0642ad5390652f50bf76367a66c664eca530907fa58ca4117b0ba621804b119b4ac9d2e94e81fe953290489001e31e95b632f0bb263118b7ca64a043bfb2994a410f862e00788798cc9b07664a952a041858a03d8962c63a921a0594aa42c10f5 (cond (Nat.blt j 9) 0x469c3fad92017280db7408046902810c842f47fa748652a059a97fcea5d214868101eddad19e218ea4ac11aefea920905bd2dbaa5681a9521090402a42a037017b4ac1a61a30dba86804acc02ea18811f8cafe98a047bdebc2c828bf248424166f0ab1a60aa6ed0785f2009ec6809d46845f98c1ddc9cc36e9d2013050dc945cdd2a18e8117a17d33733b7ab6b466c5ef1a36ea009fca889e45eca5ec0f83a817d2706792727742d8b45e86c06b85c8026184411b16ba1b4009f09e8a81ad49b99df2ea14e411751a1ba8ec5b04021d4c416f6172ec9532905fb9cadb8cd89bc7b25482411b06fc17800c542504bd0680027827517426976b0dba7380499988dcd5ccd0994c85c0eb8ea0025885c16301a016d179350017c83fb2ce0116e62049cc94bc284d00ea963049f030feca88046ac9dc3d802714200fb2a48641009a89c09b0989cb53d85b5c95cacdf84f6cf2a4a810a00c5c948548f72be56c10720b9009a5ca0e8d28c600dca9504214842010b6eca852904026526326963a7264ef1662e372437f742dd3f5bd85b0ff7b25486410098dc88ddc54771f51a30a6210807fa588641009849917804fc5804f57bd6b82e8da83981bc3c040c02ea59011f117f61e008e08fc8f88f09898cc4ed6b02e16f83b9c36800a96250402a4c9415eb16e17813c62d2c3ac4b61d2a4ac11216b0 0x56e02f7fa548641ea9521904e8079c3f9cac8f86972eba62c16a6a7b954a04369d0e010fa743804ba8a993a97b90e194a8100bf8bd8be0bf0bd1f6a71f50a81f72ec00dba7005f0feda78041d829418037b77b55b45a04301261f70a9374b7ca95a04c856c561fc7a60b24ad00be8bd4bc818642f82f46c7ccba1c0740a3787d07c5a8d9885b8ff9a5b257e1242251f576d3724c024841412253f5392fc03faa54117806a2fe0f14240eb3e20f91272a41770fd320ca5e92b05b8a10ea4ac106700a652305bf1be1ce8fb4da4816213515cf1ce190a8166a7631f51361f313563a952a046a7faa5424100bacbbc7ac7a2590842411a7738421a04316200b98bb15c87a4d987cc5f02f44942bc01ef0af2650b000b9cb90ba8b999d47e15c079cd91691a8d8d05813b8ea95a059a438cbc568402a484c1921a50b0441ea1978c7a03e0ff58f5ce1cc02ac68081eb2610018322e02e22e61bf56c1e33601f373b0620711e2671432484ecf3a46662ee963a52b06a590ca414f87270a80f542663adca210907fa88424172bb64ca2b07193a8ac11e423a00b84ae4afcad43fae1e011b92ae0feba7805906800feca60403fb29011b71b4666061a5cf1c912207a50846b46badd328ec100ec93304500eca91064faa4a8163700a9321054880446c06c59804dc38002aa2b42ae37a1a51ae16d1b536a)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x12f133bea8210905cbd1f908897ef6fd6f95f659761928036d3690618dbf81e1784b841c1b7f67f457557343926468187d061edda0cfc0372198173b7392418aa7a372b6be4f44ee4bc29ee436d486016735e11fdfcb652904ad8ff1080a77116b7e5372d7a4ac1b63e92b07197a4ac13337242eb35ca10bcfef2ebe62c17e76f56f15ee38f411dafec6a0405a63a623f13b7b100cfcd8ddf90061c5cc8cd5cf95acadd6dc021509414ea4e44b26b466c5ba1f47af3f8865a92b0596ea4a81472ecb6529043fb5d2016f32e432a6ff3f27bf5e61419036ea160164ba83a049faa0fa4ac113c01ba5b96996e4ac1a74b93b0436994e010fda748076bf2da8100cd14a9498ba818a41296f35b85347b301dd8cdcccca9d7cdbc95d4dd57b4b005421105dfd2a82a48b55e95c002e1950172e33d2e7575663187f04cc9cc6eaa2e552813240a8421805ae95f567700a741080506148281015a869002ea54c134032ea48100ca4187b32b3223215e96e83635bb3655bf36b5e35b523c7a436f309f499048119610e54ac14667a17377333a63783aa5ec3ac060e8af85f08d1a816e00210840177600fe6550403fa5541dcafe5b07727f96c122e6a92f32f1a7b643a048b0f0da821805ab01aeea314ac100ecba50469c9849dc4845d0680684aa403202fe2727e17bf5be5aa57843a6bd53c5603600ba 0x137e060e5483fb254a413839c6f4c282cdf80dcb6521905ae8fb88c4ad437f1468466652c91b055c41a003b9061f41aa10e442c1438210a04195480032a44c14b3652a91b043fb68e017ae37336f0e32644673af7660019018cdd13063f8afd088ff9f95dd516683a22e44adb25528167100ee93d0d72c738652a0407f90a5438521a04361086017e34b400ed4ebceccc4b177fb24ca414707f70085312044ec1929060b19e58f51f519c1967061d0aa3fb254e410730d742180441251a47236f712600431020435d042010054aa063c162a73f47f97b7f9521090618f24ac1ec8f95b04dc4049d9d4c14a8240d4aa7ed01d9818f500b865504de02cdc9999818694f6ed9210905bc4182c52700edc9104da8bd80372498106643974da83a051faa0ee4ac11003728941ca9210905c9407b573d63e06185bc1fad48018ec83ba92a05d2e50fb01ecdced8f0183f6ee7e9062f018ea00d86550418a776a0608948d4a4513fb244241fec9209052e49fd0bcccdc01580b89cdd68803777b23707280619cb147061a41e840649dba5eb8ee7ae3f96c11b316d1f646200e542505ff0f941b9e900370378061a9c94800fecb4041d8b9c1863feb93290403fae54100fecb605ef53a16d0c9818a0061f9dacd88573f5bc35cf402d948c172e62f4f74f14bf7f66775e52211704253c743f25272c7ba) (cond (Nat.blt j 13) 0x45643c92b05bb9fed2a05a8186f4e6560ec6f95b042b363b19281010fd5c439c2d819a10b54018ac53b0819762f81b6541868367065bcbf00060cd5c08d8f062ac7061ad2f94f11e84b8021908c1008421204aaf6a3952c17f47f213900ca86704196a2362f72ad3623ec47c2e1a8b652a040064d09062954843c92b0402190c814ae00c8645041961daec86a04cf036990e0164a852a06992e4ac17be3372b846f1004277ac9842109052c418660192ea4a8164ba52a05ca92010c02cc8064dc19356a500864300418374aa4acecaf95b05e9763b29a81061d4890042c4210648d0a10ad09c1f948c021d484106694032e48c10ad0724e11ad065ec187e6c3fb61e0153e06c06012633946a069060ddef4fd0e6b000da73204e4f973d852a0418b3331a73b92b05ea8c9c80a65610086213041d8842011791fed8ea95a0403aa48c12ee24a910edbedcee94a81521a90b0403f15a8691f0182701fb8fe4ff4e061f93ec1c0284025948c176a6f06ec6ee5018b70e67f3422064a099552e91c3fb5ce0100db73205ceea4a810c9f0f9ddf91fc29d0c2014c1821478476496881e406e97651b16b37e4580464d7ec54a07f9948641fec52190403fb194100c652305ed803e63ea7e13ec061c418d3a01d194a817406588186500fec95041c80361d0410ed743804035d0d010d743080435d0c601 (cond (Nat.blt j 14) 0x10e20a9064e418ef304cbfb24864100ec925060c6482c163b5f95f3fec210904ef829cc42015f9062c019b7197ee10e486c15ea062cd5520522528643920b04d9838514966355fb4d9fec52090418f15fc5aa3ad597705d06852b8182d75f781f699314ac12f633c43532a00ec03cd4d83d0047b4a10638928c18e40f81290ee53d229067dc18fa0b757d0ed06498c16e063b17dc8ec2a1486016e23790bc067a85b819b03a429f1dca03a819e53ae0db431804c61482817b00a743180529d49cba818261ae43ba92a04e8836ea120142d779061b0af4047f063943c55d84881dc18a70084312053f438bfb194a41640477061903b818be062062913e55d5d8dcb459d2fd3fcb916a41b4ba8cc10a4bf8047047646d0e2063ed5e019230ed0fe0e35321fe067b018ef0ac07e070064d418ed5241a148defb27e96c1fec9509056c05afe9484241061f018a00084302053b13b95c190e542c10d86438044062f4583fa590a411a59294ac14780119a086542c1062d5f80ca3b27d52c1577011bd1911b11a83843c82dd4987c819e00638d6981873065e819c18b75e2327fec942904599fcaea3252c10ffb2a56410602632ba3203f92ee0119ca98bf8ae4bb4fe0043c061f830095425044ed3981871011a10f518dd0648940ba0eb0b04ff1eb066e418bc0790601653780b71bd2624ab5332b0 0x1065b81a8817b5f5008632304196300d863404021cc841065a41981a7e064ec0218c84100b8624041961066b44996c0ca0196d27912c07c07d5ba66607e0a4065d48c079d3e818fd00a8434042995acfe804e84ec4e516517613b5aa065ac9089dc4a96e07941973013c93b53ad39d3905d4189813a216ac192c841920b0419a36380629419fc6361bd5601f706000843130448458969c9cc1a61065916acc8c19687ed0e85af5310639818e2da8e96b0436a152010cee15cc18723ef08be920e276d4d3cc04e6062e55d11e8dbc04e5064b0ae8ed4fd404eb4e04e94e616e6d16780fc13d1335a226e068f0193f5a62fe0658c5b438c021d0c41065a018f256144192c0d8431804210c42010a8431804199db8fb488c03619101531061e83f53af63b2da8100ed8650763aa5a815a2b64c93b04eaf63ad928106484eafb594ca41fe653290418a756456253000feb650418621e422133f46b062a8baa99724ec1feca929051c401e43019735b6012e92bd2e12dd2d54c4a575009632704025880c10093203044e83a04a43fd5b88e81a28064acba82bd99189990e486c15333720ed75e6616275ed7c194e062e87c418fe5b95b5067852ecee82a0c82010d8620806a2d90e810690680a730c84d9d180cd404b0068dd7bd6b43118fc6012c52992912a928d2bd2b92b048c4d03e55a08d01a22))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x11ad52023d4a206a150e018bf0818222dba8187c014d96062bc6b13fc8f13bc4b93c41928577063a877bd0ff353d44ec6a01a711303c19f0cb5210904486992d4ac1065f005331a54cd11fa95d93a84ad3b819255740639dee90d8a4f2138084b419ed0ff1ae065ed21222aa474014c819b81a448c0dfa55d44a93b4192457306399ee419be060e5ff4015080416e4067846b0e014c14944a104eb064895c418e41c688182d062a46993e48d91ec18d3bc7b06cc1abd067b019b0065e087a75e106ae490cd189e818adfeca329040523a85b92b06a16e4ec1061c4183f6736bd066f8052b5205221232f63b2568117c4e91e6066a9d3614e817a006ac836148601066881ab5065c019e44e3063e95a418bc0ec95480419fa106899b819b96b86acca9320904f95d6ea4e8100417685ba92a06192a4ac1463279013d819f84fc4fa1731a413216900cb933056dca8c1978069c419740705bb33306f06a9ce065906857ecb065b19dcc00a8534046560116e00210c8c1064e0197e2ec060d5df5060c82815221e93651bf3290628513fe013f13c53dc5fca17d06c06b06a8c196016e1645b327f069b419705f71c80689c19b40c3a019643b453d06984197412d5bb332065996dccbc3d0197a0649003610d0157a5787ac0b60b70b50a03fe538013d93bd3d53cd3dd3b05b05f45896c49f41a6b (cond (Nat.blt j 17) 0x16b06b26ae068d4197f0678d7c018ee015e819e0068a01af617207a5353049818d4060fc18f31f05632a04e553923600da742045f87f0187e061952ca1b049e21ae55281068c45d018fb066bdcf6a0a810086211072ea0864110a952a10b0418f0feca10904057116907152c0c3f5a2c183686a954a04dacb9d2c4056f570568609060d01bc18e81e55382754ba16752a0658418ff060caa590c6414819220da8648055c94a9ec0abc19fb061cbf2548241ca9520906a1ae56c136542eebafc9b043aea1e01015810067063dc19a92c2066b4f06be01a234707ec0159833c19818f6066a0a46600c9213041af4066b46dc1862062f86ed4b89ad2c01e04f548019374397a8638063e5fb01a21062a818a8646fc18818e41e0015915894ed4e4d1b60618419018bd1ba52d26a4af07713c4ff064d818f46f10dc9218040324c8411c1af10669019aa18a066a10d9e9418f66296a90618419f4004310007254c424106681f8402194cc1066e526f05f0068c9c0a9061c0ff803728d416818bd64053253642d463622066f4053c53a6e9134713dc18ec0a70e80819607a55b10669018af014ed4e54d81aa66a600743130519819ae6e70c4c9a4f5064b19c5a9f2548424146a065fdba01868014e04c184f3064a92579063b097bf065e826a7014dc4bd74f2064a55e018eb21ef819e31a9060d018b0 0x4006ad41ac1b2b060a41aef274066b01aed066b92e8506106595972a4a81062e9fa9ae2d9728ac1065f1d95cb5d87ea48424152c52215206694006406c9c182506ba419aa5ad0609d2d952c1a747290649ca33c6b96bd4e1067a0197a575062ac2065f8192166f068881a3c0618c006606ac93a84ec55b0ba8c92b049d0cf3b7f2da8174a821a0419a006495aac07c1965065849fa9d2e0ec1066983b69d201daecb6a040795893d8197b200756c5c5b206bf5fec1abf0668098dfa419bc0639d2b018f5063c418f3065c01af36affeb8529055e819730ed7418048060bc183706c9c19f60ccc1c8d39dd946067e1d36d4e81060f01a3501953d4f1065d83b59060165db92a0418f76ff4e3761cb531090419f364db53a040068a5d818f018e40168d30085321040214c981067e1c9dc941a2207f065902fc02a15081068f598bfb6a0e4173b0eda5480418bcfc9320906976e4e814e400b069e41aeb7e906ab4196e1850c19272604bb221fca920905bb1ca81a37009579069dc1ae973b42d2fb23d864a93b047f819e56f20074cdf4be5ce40190b7f2a54a41064852d400888400c1a3c002068f8057c063d45d07b8187907c1f2537565065b8a8939c2bc1959381a28128091f03601afb061bd1c1cbd9bc18e1062fc1c07d81e418fb1f7015d01ae657b57617307b5363449d5060f129c19ef)) (cond (Nat.blt j 19) 0x1067dc1aaf0819b04b14bb4f3002ccd067881b397e55634290af065066b41ac1833001b780b0067f58982c8c067854e41aa1062881aad06cb17916815b0990d062f9aa81a351ff330f96432904186b4b60ba9648052b5f8800af4af0629419f257d018888062b81ae50819ff3f75f60c7007066f19a4186b0f0069b800ac5fc6207e0067cd4f019b913f2994e417bbfca93290479d3991bc00a906db419bc066e019a36297f50628dad41a7c017e17f019a44a54ac4e4017f019f20a706d9dc069a01bad06ead4c818e106dcc1a76303a89c4ddc196d6631ee00f9655058c01a3106ca01a255ec069a55e01b3c6326640ed7b627c00b532505936d4a81371487062981a7f06b0ed742804210fbcdd525330028819a1269d2d4ec1062001aec5ea4fc37774a852a04007e4fc0ed643805685a3724b0017c57c01f11068f41ba2062d81b68069ad49c1aa500952030418fb06cec1ba706ac81ab0062bc187b066b93fc18fd3486211d8dd784bdc6065e8bd818a7627edfcbaa043b6a1e010eda738053f47baa36e56817fb001ae25e04f23794fb001d418f5062d4294952d001d018a80669d8c9e901b3406b88f801b818a0062918c019f310d84372a1a01365ca8f95b0548800714abfca921904196c520001bc1a78063bc1a3006287ea5486410db95480549c006cb018ba081aa377a061b81a73 (cond (Nat.blt j 20) 0x10062c216300606ec40181ae900606bd00181ae500506cb001c1aa10097330086687340086697a300766a7be00666a7f700563f00985210400c1a7d22100263d538019803a83b01981bb0067ec19ff06dc83060c018a0060f99e16f0a06afcad818e206ab50d4bdc1ae7068bc18f85fe649f819eb0dc9548046061b4063e0ea064067e41b7006eb819fd281b380716700720818ea06c85e068ed0cd8b1c060e01abd6fc003a4907006cdd9bc1c419e806306eb419fc06dfc19f806dbc1ae4063c48068e98ac193b061ac182173b1c8c0406aa8d9cacd487242c1069ad9c9d92a36d528132d001a6b63c0e6301abb6158019ae068a69ed94e816e5738521a056c86f86d019687ee018e438c1af83f32a1064ac9d96c41a2601c067c59f818a0581aeb06fb81b959806c19f050267d061fd506ba81bed06d565001a65068ac381a067bc1b664c606ad52069ec1abb06e9019f3068c58a1198f3418f2063b018f0063b99f99a90b9fc05bd3a057f257006fca6f95b0529037299201093a01bc2d5380063306b914edeec2d089d4901aa006bc819af001a61634631632067ac1b620075431041ab0341a7606ad81b7f067b81b71066dd2e139064f4875a92b05391484206bbc1a7b221121069f577400b9067f01bb326c533075210805b3ad065e1936e4a8156f013c32ea486414b7018a07068957f03 0x1003081b2b00307c7f5003070068d000c18179c0081b01ac1e418d79007458da952081bb10ea6e90eb01aa82005841d9ae0356f0ba9528054f41872001844fc1a4706c881a2f735061d41a39068a4606dfd7bffb6a5641ca9f54b07f2a542410da9428055b406b1064081afd068a01a3653756656a56756c004dd106e53fb190a4106ec079c9a42012156d420111366d40650604d6d7f14842416bd00fc955042c58e02e0013344a6818ce504c41bad665061cd7b55a88108993f1acc89c98d98c0504c5c2594cf6c4c819c4c0d06dd17d9bc803fae5c1fa963290419fa4be6b006bcff2d90a413a25ad068b8186ffcba8690403f2e94123e1bc23d00ba653058f13d7f2990a4100406a9c01050dc64380401449c183f0056c594014494186300506ea801566fb0046f40036fb003069fc00c1aa20054dec0015266a36a)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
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
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 6 9 12 <;> cases h 4 5 6 <;> decide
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
