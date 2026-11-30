import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,true)],[(3567,true)],[(1930,false),(2765,false)],[(1930,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10a9842804013e0a874280400bf0b9642804012807654280401380a873280400b90b9632804012207653280401320ca87180400b30b964180400fc07653180400af0b962180400f807652180401280ca87080400f40b765080400f20765408040000009f042e1cc201003b41d94c201003f42a1c4201003a41d94420100d00000bf0403fb6d010023002418c03b72d410021800f106000edca50400ef7803b728c10000002bc100edba40400ea00dcba40405c03b72541003980372a541003900372a1c1003880372a141003800372a0c100a00ea98404020036a608100600da98004010032a61010000000fc100ca980040000005f0403b71dc100f00da97404034036a5c81002b4036a1c81002ac036a1c01002a4032a1d010029c032a1c81001b803a61d41001b028c02a61c4100280037299c10000001bc100ba9660401403a6194100300c9861040101840261d94100000003c1780261d8c1001cc02a1d48101a00987550407402dd950101b00b765004064029d950101200987450405401d9518101300765440404401d950810018003728cc101f00a8732040180261cd410090076532040000001f040261c9410040076526040000002f0401d9488100e00a321304030024c84c100a005321504020014c84c1006004321304010010c844100000023c1003210304000000df04000033c1 0x401fd98652090402711e0edca10904017feda91090401f7e9861090401f598651090401f398641090401f19863109040265dca210904022d98721090401eb986210904023dfe3210904023bea32109040239f932109040237e932109040235a932109040233e832109040231983210904022fe63210904022da63210904022b9632109040229e532109040227a53210904022595321090402236532109040221e4321090401ffa4321090401fd94321090401fb64321090401f954321090401230fed9880400c4900372dc81004a83fc3fb6de01003f43fb65e01005c03faa5e01005b83f6a5e01005b03f2a5e01003d43fb61e01003a83c83fae1e01003a03f03b6e1e01003983c8372e1e01007903faa1e01007883f6a1e01007803f2a1e010030ea00dcb620400f00e50fedb6804013d0e60dcb9680400c3900372d481003a82fc3fb6d601002f03fadd601006c832a1d601005f8371d96010030ba00dcb420400e00b50fedb480400b20feb7480401a80ca87480400ae0feb5480400a40b875480401a20a875480401230b9654804016c0c7654804016a0b765480401680a765480401780ca87380401760a875380400f70b965380401600b765380401700a874380400f10b9643804013a076543804016a0ca87280401680ba87280401660a875280400e70b965280401300b765280400ab) (cond (Nat.blt j 3) 0x100ad7b6a0c64100db7a61cc64100cafa618c64100cb0da661d8c64100d9e61d4c64100d9661d0c64100c8e6190c64100ddcb9bb728864100b93b724864100a8fb6a4864100b83b7208641009ffb6a0864100cdfa61c864100bd7a618864100cce61d4864100bc66194864100cbe61d0864100bb66190864100cfffa8c864100cf49c7b28c864100ceccf7728c864100ce7fa4c864100cdfb64c864100cd7b24c864100ccfaa4c864100cc72a4c864100cbfaa0c864100cb7a60c864100cacbde61cc864100ca7a98c864100c9fa58c864100c96a58c864100c8cabe618c864100c87f94c864100bfc5af2d4c864100bf7a94c864100befa54c864100be7254c864100bdea54c864100bd6614c864100bcf994c864100bc6994c864100bbe594c864100bb7f90c864100bac5872d0c864100ba7a90c864100b9fa50c864100b97650c864100b8ea50c864100b86610c864100afe1d0c864100af7990c864100aee990c864100ae6590c864100adf950c864100ad6950c864100ace550c864100ac5950c864100ac4883b72a424100abc7fbb729c24100ab47f3b7298241007ebb7218241008d89cfa61d824100a9c7dbb7290241008c89be61d90241009b661d50241008ae61950241009fc7bbb728c2410089fa618c241008a099661d8c2410098e61d4c2410098661d0c241008ffa61c8241 0x1012d5093b72952410108bb725524101083b721524100effb6a15241011dfa61d524100febb7195241010cfa61952410129cfdbb72a4e4101294fd3b72a0e410128cfcbb7298e4100fc3b7258e4100ebfb6a58e4100fb3b7218e41010a1197a61d8e41011e4fa3b7294e4100f9bb7254e4100e97b6a54e4100f8bb7214e4100e87b6a14e4100dffb69d4e41010dfa61d4e4100eebb7194e4100fcfa6194e410119cedbb7290e4100ed3b7250e4100dcfb6a50e4100ec3b7210e4100dbfb6a10e4100db7b69d0e4101097a61d0e410108f661d0e4100e9bb7190e4100effa6190e4100f80ff661d90e4100e83b7150e4100fe661d50e4100ede61950e41010acdebb72a0a41010a4de3b729ca4100ddbb7218a4100ec8fbfa61d8a410108cdcbb7294a4100cc7b6a14a4100fa7a61d4a4100f9f661d4a4100fecdabb7290a4100da3b7250a4100d9bb7210a4100c97b6a10a4100ef7a61d0a4100eee61d50a4100de661950a4100fb4cf3b72a464100faccebb729864100ce3b725864100bdfb6a5864100cd3b721864100dc0eb7a61d864100f84cc3b729464100cbbb725464100bb7b6a1464100e97a61d464100ca3b719464100d87a619464100ed4c93b729064100c8bb725064100cefa619064100cf0de661d9064100dde61d5064100eacbebb728c64100be3b724c64100bdbb720c641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100fc6df290a8100fbedf210a81010b6d7210a8100ff6e3190a8100fa6df190a8100f9edf150a8101096d728ca81010b6d320ca81016861d650ac1015fe1d64cac1015f61d24cac1014ee1924cac1015e61e550a81015de1e58ca81015d61e54ca81015ce1e50ca81016958caa46c10168d4caa46c1016850caa46c1015fd0ca986c1015f50ca946c1015ed4ca906c1015e64ca8c6c1015dccaa18681015d4ca9d8681014fe1ca586c1015c60ca586c1014ee1ca546c1015b60ca546c1014de1ca506c1015a54ca506c1014ce1ca4c6c1014c61e50c681014be1e54868101584ca194681014fd0c9d86c1014f50c9d46c1014b109d94681014a94e4c9d94681014dd0c9946c1014d54c9906c1014ccc86a42c1014c4c86982c1014bcc86842c1012e6196442c1013de1e4c8281013d61e4c4281013ce1e48428101494c85d82c10148cc85942c101484c85502c1014851c3b72a5a41013fd1bbb72a1a41013f51b3b729da41012a11abb721da410129938ffa61da4101291387b661da41012892ffb261da41013cd18bb72a5641013c5183b72a1641013bd0fbb729d641013b50f3b7299641010ebb7259641010e3b721964100fdfb6a19641013950d3b72a52410138d0cbb72a1241013850c3b729d241012fd0bbb7299241010b3b7259241010abb721924100fa7b6a1924101191287a61d9241 0x6d5364ec1015aed7724e8101bf72b660e81018aaeb660e8101496df658e810158ed7618e81015aed3618e81013fedf654e81013f6df610e81014eed7610e81014a6e1b28ec1013d6ddb28ec1013cedd728ec1013c6dd328ec101486e1b24ec1013b6ddb24ec1013aedd724ec1013a6df2a4e810149ed72a4e81014bed32a4e810138edf2a0e8101486d72a0e8101786eb260e810149ed3260e81016f6eb21ce81013e6d7298e8101486d3298e81016deeb258e81016d6eb218e81012c6df294e81013e6d3294e81012b6df254e81012aedf214e81013ced3214e810129edf194e81013bed3194e810128edf290e8101386d7290e81011fedf250e81012f6d7210e81018ee1d658ec1018e61d258ec1018de1d254ec1017d619254ec1017d98ce1da50ec1018c61d650ec1017be19650ec1018b61e550e81018ae61f94ac1018ff2a764ac1011a6df658a810119edf618a8101296d7618a81012b6d3618a8101186df594a81012a6d3594a81011f6d7610a81010eedf590a81010deddb24ac1010d6dd724ac1014d6e9f0cac1010c6df2a4a81011e6d32a4a81010b6df2a0a81011aed72a0a81011ced32a0a810119ed721ca81011bed321ca810108edf258a810148eeb218a8100ffedf218a81010f6d7218a8101196d3218a8100fe6df254a8100fdedf214a81010fed3214a8100fcedf194a81) (cond (Nat.blt j 7) 0x40060d772bf92c10018337a2dcae94b0407a0dc8e94b04073fda8e94b040060b5df372b992c101deb723992c101ce769f992c101fc661f992c101cd7697992c1001823772dcae54b040770dc8e54b04072fda8e54b0407e7987e54b040635b86d94b040625b76d94b040623b75d64b040621b7dc84a04063fb5dc84a0405fdb7d964a040629b8d864a0405f9b7d864a040637b5d864a040623b8da54a040621b8d954a0405f1b7d954a0405fdb8d654a0405edb7d654a0405fbb86ca4b0405e7b76ca4b0405e5b75ca4b0405f5b86c94b0405e1b76c94b0405bfb75c94b0405bdb75c84b0405bbb75c64b0405b9b7ca94a0405f1b6ca94a0405f5b5ca94a0405b3b7ca84a0405f1b5ca84a0405efb5c984a0405edb5ca74a0406adbac874a0405e9b5c874a0405b9b8ca64a0405a5b7ca64a0405e3b5ca64a0405b3b8c964a04057fb7c964a0405afb8c864a04057bb7c864a0405b9b5c864a0405a9b8ca54a040575b7ca54a0405a5b8c954a040571b7c654a04072f875964b040763dcafe3b0406b0dc9ea3b04073f6aedcae93b04066dda8e93b040725987e93b0407396a8dcae83b0407376a6dcae63b040665da8e63b0406fd987e63b040661da8e53b0406f9987e53b04072d67cdcae43b04063bda8e43b0406f3987e43b040561b86d93b040531b75d93b04052fb74d93b04056d 0x172a831a040510e91d90f83f21d201565131212ed1f42a18ca010a8643805c959dc1d0842010a8432807a61086414f20fc842804047a52c0fc8628043f2192015e44fa0762108041d90ca0172a00192bdcafe9b040061d7abea6281001873cafa98a040064941874dcae98b040061bc1872dcea98a040061b41833caea98a040063ff2b72628100187c061b373aa5e810018fc061ab73aa1e810018e398dc87a040063e01823baca87a040063d772bf9ac100187fd97fe6b040063c772be5ac101fe6dffb5a8100183cdc9ea6b040060eb723a9ac10018e9060e372ba5ac1001836dc8e96b0407f5da8e96b040060cb71fa5ac101be6e3aa5a8101fbaea365ac101ba6df725a8101b9edf6a5a8101b96df721a8101f8ee9f21ac101f86eb2a5a8101bbee32a5a8101aeedf2a5a8101ae6df2a1a810018addcaf95b0406e3b86ea5b040062a5fe372ba56c101fdb723a56c101ed76a3a56c10018a37f2dcae65b0407f0dc8e65b0407afda8e65b0400619e61f996c101ad6e1b656c101a96df72568101a8edf721681001875cad975a04067fb7da65a04067db7d965a04067bb7d865a0406a9b86ca5b0406a7b86c95b0406a5b8ca95a040671b7ca95a04066fb7ca85a04076fbac875a04066bb7ca65a04067bb8c965a040667b7c965a040677b8c865a040663b7c865a04006099986df1d9681))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x403f2888141cc16d93c1388029c800100fa72004186406c0a7643805d9f98fdcac13e03be0e80b42108042d48420142a831a054a9d86810fca428043f294a011a85201321606f60a543280799508641e9754390429d50a0101fc56942ad6ac28d995559794e0672792a34b14bf4ed52b0750610fca7580402a1c80107506706100a875005d6a0ca8136b072065901e0193c12f07521080797f28a813b5072078e9852190721bf96c10a8420804ee82a195201e654209053d02a150a0101f901f97812915e1942c42a6744a67360659c673a610a0418a10018b2062c1f881f16f803b6a5c14a900eca97052a8c0c19632ea06584d0fca7380509d28407be57207857807063200a8620043f298a014f80a82108058a51fd9ad000c832004709bb8e441931015cc1ad8b53f4bbce8dbed7dde0a7630805ca98c6810bf0fba7280407b506f4bd4f97a76e34754ef43f0fba32804a27826623c6647707620670a7632805c53d4756f54f50a86428048803f29d201421630b05d2a0ca810b742180407ad56106763d00a8320043f28ca0123346b4a746f6bf4ed4af5157390858daad7294a4006446a4a600a87400479c3ee9d2010fba4280403ee910133c42a860a043ed082010a7210804d9d7d407a2711f8ee984319052ed5b5494c0a74328041d0c4201311f7a60c42413780fca728042dc84201 0x1e964219051a0ac01cd4e82a595201015b16a1de819a8067fd3f018ec2fa2f42f006081fe1fc83dc18ee5ee716885427631a0418e52251fbe54210907990842410639c2c1484186f5b35732091e32805a47764f8063a0bb1fb82dd8ca01060bc18e957f16d5770668c19fa5cbbdfcc18eb2e37e52f57fb567060f4193a07642180592a4ca810fda64804197b5b0195f82a18c6014fb061cc18696275ad56d0ae0b75328041d50ca012b11bbe96543904076d4ef062fcb9dfac18e3065ec19f22e37e506384f0065313056b14f8bb1fc83a57815e86f0a982dd4c6010b542180569951d8ca81061bc0064801c93e81832060915b13c83b1d815d94e81c424bc0a82e42ba2b87ee7e07bc0e50a00bb5bc4f47745740a10a20a32a00a40a50018310eb5eb4f152d56b5e54f50e36a50ba8628041d2ebf6628107462306c0a52f16bf2c24f10b307f0610a70a16a10669879c2e82d02f0fe50a54cd6b42e42edcbc0060b83a0cf19a97897a0381a881c81cd8881ac290ad94d95c81969065c818204ec0668c187400a763404029d89010a7631804f0a73108042a3a58c4241fe63109059e8cf03d0fb0fa97f8e3d0aa5868152a961a050446e14c05885c1c9924d4540060942fdad56e56fc2dd9e41a41a97e41881ecab58e54b55a5884196053f4e900ba324042e8842010ba3108059a82943f288201) (cond (Nat.blt j 11) 0x43d8214842010e70075324051cd9f402d4c90147c4360ca854804f95cb5dad520842810b7540805d520cac10622f263a26a758432a05ebc0062d819b357c067f19c81d45a9cb16069bc150842011620bd005432405a8802d0c9014794a3063b4f85ffdc9dabd7dd6ad7bd68d5d5d9401c840010a86108044f160a86538052e019757686eac8d963a042a0c4201ed961090470e40a5210805d6a18a816690ca75480432950201547210a04056d46d6fb007521104021d4501067d87a614a586c1e653109051e42a14c6015f00018179d9fc18a1065f959ce5b5542761b0419ef063f018b01fe0fda758055f55842e950a01244a870a7527631a05af552a18e81093f1df818ee236004a42d50ca012b82b65fe0fc527431a04000b542404ad4acc8bc499de51d44957dc063212a6ec5a06a657c527641a0518c1f804c1874065c418b467a6360ab1d3d818e623822e77c776063a818e85780c2dd50e01016a819b81fa1f600dc865055dfb6595241e965219056943ec5c519c18e90f66e30018ae1b2066fd8a8d1226e4578061b8196b123617eba6150e410c32a18a0153c0aa07b0a86765644f02bc063c075f2015d448019bc298b42882906bc19b1061ac1968060f54b4036a18c10649018e20629032a14a0100dc86705481af17b8036a14c15f16b50ee0b7432804037215c13ff4675f5525 0x419bd067fc032e9c41065901a61064d819625fc7b00a67bc0ba7528041a03f5acd9d4a949fc3fc021d4c410087541041abc70b067bdd214ca815760b85328044a002194cc11eb6aa2b62e45fe0ee2386b4143f0b880399514116c7356615a90a964380478c183e560085432805bac0e965319043adca14c6815301bf0019e777300873110419667ae06b887a819a07ea065c01a3306bac18227fa0669819a44aaa8d953a0499d8ac01d0c981ed95219043a98b48bc025948c10eb11673a0053103051d42dcc4201006f019a7067d90a194681728651a07b65442410ca8428046c8bb53a548d3cc02dd090177c660ed9621904be42e084201065f990a546c1060bd49c6f1ac40064989889a1b99ca819707ba06aac18f86d0b95e15d00214c8010fb7328042dcc82016fde65320904ca144281065c42a594e01fe95109048c6dffa5a81e965109057dd5ec0064b1dd01a6d063b818fc0ca8518042cc32a14e01060276008521105f8c3882dd4820100b752405da51c59a614a442c10053202045f12dc03f69c8100fda740418650fb00fea76043f5d4a019854219043f9d4a010b75428040150808167f2032a0ca0175ca83a0403b1d481067e35d7a52c17e1070008432004c8b6a10824100193e722528310a04406c2ff667277728431a07a50c424101483a50c824100a8436049c80063bc1a76)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x15a91621b43f10679d9ec0062b018a6067e819f81336a8001aa406a89a859948fc03f6a1410c19f84dae81afb77072833c22f2310819fe6b616c13006290ca88b9aa0012c22d0628c8bdc8488d5fc4a46a8023c73c2347f66e6662670069fc6067b001d50c417250c1a2354a862a0448c3a9ef84f80069f198cbec19bd239342e9502011a40f55627f001cdc8bdfc41aec73d2bf1b21b40c68d5ad5c59cdba43b02a14ca0106198006ba84b46dcaf5cd48b5fbda8c6a06d5e8dbc59c41a605ff5fd0689d58d597a61442410688819fc1781ff42a6fe33c7e272a851a041835061fc0329c801d86fe5b048a831d0ca010fdc72805bff1f619281008b5dbc1a70637066c4bbc3c83d0022c76e069bd8d819e23b25f00f7001a3f064fc6c4196f069b18d4406aa1c9d9bd8cc8addb5ad59e44b85d47bdf8d4d54cc5dc5e03f05e9a8c3c03f694a012ec0f154a763a04ca4186f1f00f46f33af001a3c068f8196c069a4193c1af6381ae0b7228066d819a6065f01af12018fa0a13fc4223f83f006488192a063f018f4067e819f857a5786ac1446bc67e38f48bc83f0999b8ba594c241136067ccf950854c2c11bf00197906ae8484b9440c0065e019b206bb418f607d3ec063c15d0fe018fe06ae4bb0ba82dd4860126614842416b60fe00192f068dc1a35064d469c6a18c42c08841975065fc19af 0x1a86e93b041d8c4201fe93109040068adeb41b6e06984c4c07a8069061e0cb0501e9c1a29069c478c6811d50950cc48faa10864127f111a819c021908c13290b7642804006a7392ef06b06c1ef054310804006b941b7f2a722a0678c8d9afce0a507106cb8f0688c1a6b067c5e94d7a70ca865804a0cdb8ddbaa1486417e963d2785e506d3317a12205f5001a6e068a8186c068801b614448c6ad9121542631b05585509842c1134ea8610906a3a59681062907980194c8413c6d1d4e186c101df6595086411b30fb2e2370001ab9066dc8a9acc3f72620107806406880186206c843f721e01068f419e32c1a2b0689cbddaefaa1886417802e1c84126a0bc63b060cdfec032188010fdc62804600b7544045ec95325342832ba0c8654804b441a6d280068801a66189069b0298a425310a04a1b74b94c0067f81a2200e65440418374bb2403a5908142600e9657045d02dd0820152a52c004320207a54c8241069901fbaa194e41342e1952011ae4b0280623ea8643904633a4220c8642807aa194641a86e95b043edd0a0116b069d42c42c00009643505bc1a90a99ca18c68107fe96431904691ec81d4c42010b43108053b81c0007e5733f31372a11647315a900182206bdc1aec7626b07fa36a3607686ba2ea23a22d1bd7fc0b007d5721bf13657a00dc85504223a16f72f7355a7) (cond (Nat.blt j 15) 0x106fa00261904106b99a9802590dc1069f41a21119e46ddd618ca81067d2a13a4ec106e4a507a37d1f206ac5ffc006cf01ae26a206db4ab41bf6182e4bfc87e6ec94309041b64216430a06532a4e811002a50c4146a7e0007e8ddc19e50b7621804006ef8197f46d46f06b8c3f5485902c1001a7b06ee81aab063d41a71064fc32a10e01069181a260688819fe06ad96e80219504119dbc3dfaa150241a85e43b05bec3214ca0101d841aa5063bc1a6b0c01d4c981062c96d098c19326383ea001ab106f949c0bb420760d89418672e06ad0019cda818b206ae0006a8418eb0699ccea8640906a1b952c1064b4193d5af5a106aac4cfaa1952410c8653804eed4c9902c11fb001b23268068849d1bf41b038c2bc1aa9068bd9a5eb472e60864328040190c88106ea90e47cd0ec1aaf061c44e0197d526431a05498c4281705aea1ba52c1001afd067ec9b9bdc1982f42a41aa36637a70699418a706d9819c1a294d93e14822b212262746350006be81afc141a3a7bc0699018a606d941981aa2067e89b5bd81949b01a286766a206088186211db8c9028003a590c14751e407257b57d07317b658c64106037864006d8818c32a19201314901a7e67e068d9ee01a60062891d87841e41bd5e81c0457809ee9e3ae5c00699c1a003a594c1001a2700cb76104494c803f71d20174c863a07aa18c641 (cond (Nat.blt j 16) 0x1065a9206ae0190193a2eb22706bf01b2806df818c1ae03a806bd060c3c5dd01876062d01bc8b93f01a56fea9109052bcdfc006bc019382e906106af8e981af2101b2a065d01888941b7a77806c981b7c071b8f865a92b06196842c1061c818b0701a2e06b22a37c512b0006c9c19717c8881aed0a463706cd4021d08410e666c4c39c186e0c19b806a76ca94a0418af001b24065b82841aea6e6061f81aa206588a06ac08912d84ea3b07613a4ec1fea32090403fa8cc1064f002a4c8c100fa9340403faa5c10174cde01ae406ac01afc065981e41ae26be061d81a7a064ea1d764ec106a9d3064a4ae87d81b6b76906bac1af72c187b385071a87f57546432a061928cac1864ca3b04193001ae41c26064a7b61086414e10b286c10075426055f0187e067e8183c066a16b8150c8201932a10b040317d4032191410086437043721960106580d889a01930fea921905db2a4e81864a92b0418751c8001aea064d001d4c84106abc18f72a81e40665f96ab06ee81ae506e88192b5a3061ccd1e92003a50d4106490cd02e9ff99f060adea864290402a1914106421080610aa46c100182d061ac61e54b30a2001b6a06dec192457c5a2064a003b2a1c106af41b3306cc86e94b04294182a061a1960c828100b5434047812b81f4367200196b6b14215bd0087f2fe93209043f721a01326001aa9 0x164ce09d0407b735b5ea93a056c003faa541066cc006dd819e00ae06cf019a43352710f3738063c01af4066d01f01b2267c072cc19b0066b0400ea9370403aa4c013e81853440bf067900341b73066f42ac1b3906684cc89b83c1cd418ed06bc419b107906bfd9e41cb000e9635050818e8a066d0f9840c18763aa5a810bc0678405f06ae067884003721920142c0630219728ec128b546320a0618b286c1079069c00065dcca188c18f37390b4d86ea3b05a983003e10bdc02196a4ec1862a91b0436195201546210a04006d8419ab0be06c9dc8c1c7c06a941aa1069fc1a7d22c57924ef4371d520175ca32a05d72a4e817a006890006cf419a70ba06c8dbfc18b706aec197b5af06c8418c1ae966366d072981d4196b06cb41c6c071e082380fb532804bec1aa006ad01aa69842109041a7b069e41a772262780a600a9435041cc9572ea8f93b06d7ea52815244e43b4fa921090419fd06bfdde470a9201b4006cd819a006e0054326042c81afb6f7062bc1ab3065cd69c1af96c1ae163b665071f81e1497faa10a413b006bf08236069f81a74069cbb648424107e5ed06cd86e93b055a99a819f84be77476ca32a0420a306700aac01908481b76e94b0428404fd06cb419770aa06bcdbbc18a706aac196b4c1ab906bf41a97062dd2c579ce84196f001b2c065d82a41af26ee062981aaa))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1073a08c4a3600698461c69c1a390085427048d86dc3074c41d2f0b7431805ba41b2f068e4df52b4b8dac4006dc0032ea041741bef073901a3d0ba85380403aa1541068cc1bab073a819ed17a0dc7428044c41a6e32b6e474ca53a041a334a7018278072a403721d010dc7528046a0c341c6f06e981be406fa1af0a8819fc0086326040219080148f14fc4fdc91e0327ea9631907fa58c6410ca964804ff40408801ba0072fc1bbe06b901d801d08581005421004ee401d504c11a40032a18e0100ea86504a06ef1ac080b86328041c6200ea963051b01a6e4360ca6328041b77748632a0419a026606ed0f8cfa46c85958c6a42c157375ca84a0468c9b45f80067bc19f175ca63a050c00070a4806cd41b2737a181c7206e841b67067ac19af7630fe0b9073a819e306785a9d8dc53606c9f18ed7e4192b0668c3085ccfb419bd404e90bc3b19a5dc40061e90c03ac19ee001b7f067a42dc1b65066b4333e27a63f067941ce367aa194a411767221713e875ba09f01cc9f5698af8006d8c1b7d0679c3e9a8dab5cfc1abb06bd41ae70e50e812e136001c2406c88dd5ff81c3b070c5fd0fb8fd01a6a060f1fe8790fa06c1fb01bbc5ea5e006bc01ae23e73bd062f81876069d8021908812fd3a40023f03ec11fe0006de41b3f0678c19a773b063cc3d82c41af7066dd7add063857bc9dc1b6b 0x51d001d0c9017f46a4069b802e132a4e814f406dba1324ca81141a81d7406d9c187106cfd98c1af74e784ca63a0659328ac106dcd6c41c6dd96ea3b04006c841a6366963d5c1b6f06d856bd1d96e32b0418fc071d213298a81621a30b04006bac18f50619d206206d8d8f40191e12d02bbfaa50e41fe96439057a98901878063e212a58e81001ca6076070801a6a06fc01ce1072e41dcfe1100dc98404197f381d70783210c6015ec1300eb66a1398ec1a84e53b04021d90410a162126300b764404d80627d43d06d801ac1b6606cca1298ca815bd070f769bf8ec107542180419234fb627ea654290406fd6696a5063ac1a33068bd7de12a4ca81964a32b0418e34b9001bac0c1cab06806f881d21072068902e06c451695e25e006a98cbcd8c6b9be869c1812e0206107c43e178012852946a18001c78071d81ca93e83e906606706f801cff07384789a401cf9241a221af842931b050a18c681545956f01aa244cfc1c326f6006531705b17cec96319052c93c92981ab2438066ebfa59464147974ca63a0548019ba994c6411f767f001c6e072e46e81ca13e079f06fa01a3206ee01d3700843240465b5569a84e32b06a13a8ec10c9a10a01aff06bf61328ca815f8018dd9cc1a215f77a706bed0980074c41d333ed11d6ea068b81a3006cb11c0e81ab0b98006dcc1cb22c1bb1141841bf3) (cond (Nat.blt j 20) 0x1072b01dbd0fe072c09f443c1b323ef4de99ea00260c841188b040e90f5083a8a001c6c076ac1f41a01aae27b842910b04c06cbd03ec7a50095323041cbe071e8021d8c417a1009632304fc81c664f40bf0ab0aa0f80e3070b01caa122fea963907faa4c64116c0e553c0a352406cf03cc2b5200a6313043c41a617527234ca8c0072e03aa4ca0152900a931306a5908641541a3d6a3655ddbfd827f001c240ea8438046b210a842c116406dd13885e837210e01001cf2073d01b5c074a41bea06aa81c3c601a7e26b070e83b01dae075ec4c92d90e53a02cc1fc2dc1c20071f8ef5dd1dd87ec0258c9c1009532704900eca93041b2f067cc3ce10aa42c1fe9621907fa5486410e34f453407d0aefea6319043841837072a4db7ea65a05ad994ea46c127100ecddb1da81a7426126226b0750e2071d1d32a4e8106a8fea4c824116f16200a9531052cc1b65069d403a94d4116a5e237b06698706abaa58c42410b5529748653a040194c8c10dab55849a6a594c64100c88ee08cc1a3302dfea5a810ca9658041d3f070c8bfc8940072ec1cbd585074801be106fa41c25076901bc59c02190c010d0fce941cdfe02bdcf003b298c1075f01b7d06a8cfc4cddad5bf438c1823167066f5e940072e02e01c22601da106c071e01da30618803b6a0c1073b81baf06f941cf2074897fd8dd83888d6cc3 0x4b9002a59541175a953109041d29001cae06bc0519a06aa9db8af41c41be41ea27d071c81ded0f00f8214e84941f81a54c987687e80779d7b96f95f01b3c00c85450618f286c107480021508811702a32be001caa077a41e2906db88c41a3c279076941c661e56c1801ac0072e41b2333c0739c1df8503cc18a742a6a70da84680506efc2387954b58ec06a6068e81d75070d85068d12076a53ec4a41bf8077859c90cc187e6be066c8aa98e82a80068e41da20718d1137077e41a610669c193b1f40e484a953a053e41c2622812706fd01cfa1a51725be01a8c1a37075c81c333c1b270bd066a402a108c1068c01cb4077bc02618c4100ca9450454f5123063e01dbb66e5e866c5780bc654a32b050b02fc1ca9637d96e53b07b6594e4106fec1cf3019f01841a30075ac1c2c075e41c3a201cbc077b49071f81dbd12e077c05d09b7b650864127aa508641479071801a7852022b62e0e906b885958d8021909c106afe18a842c10764208042dd88201626001d2d072d41de600984210429c1d81c3a075c41d63070c81c240721b10b9259d078e10a8c6c1842a61b041a2e069c01a3066c734fea9429053dd8946bc1ba95840bd0743208046d01dc4a18b18ca842c11310738d1230627001c70076bc1ca006ba81b34004320305c94ccc0074901a82c41c6e076b42c01ab007f06e074ec1bfc)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x107916b53c6ff7e107a07b00ca9340403c1d3d079b82a81df01af13106ab430075420044e10c1bc05fc05a1077b84bcd073f41d01d41837074b41e680a707b1ad074fd0c01ab3078f83094e018f1101b6f4803129c1cfc073074069a81caa6fa13313800bc17cc1a750749c057e063b81b6c079cc1a24079b034f7075e0debaa48424122166700606fb81ab2863a90b044071dd4858c2c1075a9d2194a811e1015b938878418aa017a5efc3b81d394279652109053800073c41a01a41a3f071fc1d2106dad6842e9cca0100a7431041a2f060a41e41b71078e81b41e2e077c05fc1b311e51314ec27e708e9bb4694bf82953747573067e4244adcd072cc7d40070bbaa4c42412e500a963504bd17886e01be20759ba54c4241531a90b057a0c885895d858402f82eb1631ac160280329050106ff8029040c100a9103042dd0420100ca9140618ea46c153f14ab8028c40c172a74ca31a04006d88e55098c4281ed9310905cf8510016d073fd46bd42a068d533b600a8545057f8040acc52ee001e2172200da93104a921b2a4e8153400717c5ad074c41d2b069c7e54c4241062e16c21b294e81001cb4077cc3d81af62cc7ee0fe781b36164073d8e2a3060071e15801ab012b7740a42e306f07753806fa87c19a10841a2c1ceb425aa100072fd0f55098c2c106ef8076b76d57f189ecaa41cb9 0x46a01eaf387065c818b0073c81cf8067e81daa068c841ff63666c0c8632805b8c1c6b067de196a42c1015071dc1eb4e965409041dae073f97b53ce59394ec17a3018406881cf000a9535041de36af0086535041a30067d1af18b836b8068e01a74076e81da817e4f6073e03210ca016e90259790ec13e7073bcfa02a50ca01076e01aac4fb73c4fa00707a8839c1a7307e6b763f235067f41dbd86a953a041ce8008182e9d0a01007079f00201bbe00707ab801d026d00b3cff40297c00241d35008074f801c1d6d006075e80141db1004076e800c1e2a002078e40141e26077f019fb066fd6f56e41df84ee0a84218041c340689819e45b626a5b23ae37a066d9085d82c1076941d7f7b36b5072e52f56c15b01aa7002075f00077ac300eca83056d079c19e05b0266007841ea3078c81d310bb06ecc2a02a4186b069fc1cbf0614cccc03721c81073b1000764200419234801d509c10064324041b7b4607ad4c806e84193906dfc1c7d23f06ca41ce34fb06dcc7d82079999b59957ec1bbb1f2076840061f01b7e073888f81b72071f14a43edd4a01439101b6b075c4187f5e3d6ea95a07597a8ec106edc1d7d00193406c901c780d86538049a87ac0063ea192a4ec11e806e06fec1abf5a13c1b7100e95350488d8881c01926075e07c1063c0b8651804e8c01948441347bd3c01872011078) (cond (Nat.blt j 24) 0x1fea951907a9be56c1fea6549061aa55281f954219041e2e01fd432190e0153f0065430041a2b141cf9001f81fc2902841e47b81e7b3fd66006aa14c81a7a67c728641a051d52948841ba9dcfe98a049d018e437047e432510b041df5e9654190402595141075410807a5904241001f01f81e565b13631e6078a019b02a006625bd9c89bd01abe06a801b3452a67406db81af0852a91b0470d88019e53ef06dc5bf402594d414605723f0001e41fd9c59b56b878c1973065ac196f72d6b7529fe6521905be803fa9941dc8fe6b041a78364077a01c76001d41bc1b01c86fc18e3061cce06acc1bab3ed067ad7e8007406f07906e07607a396a46f91ed1f14ed7e418ec101c72071c01c6a007543605c85fb5d7210e81071d8894b636336001cc1a01ac1b94e018bf338077f49d4306c84fc4ec0ee068423b106acd9a4f955a400720674a13a73a037f073a15a18d07a01da0001c41a41d710670639c9f8cd93d1e8c1b6118032e18410c8652805ef41be90a1006432004cf48b210ea46c10e15ccf5be529c0067064007543405f8c1a6d373758643a04006706906107bc46c4ff4c84a00b875104ff8852d426072b018be062d01ab23fb074981ae00b30c8542804c8616a59281854a93b057da59084241215430a041d7a590c2413ae63801a641cf7067ec18b1071ed3acdf81d234f801e6d95fa (cond (Nat.blt j 25) 0x41b7f06ed4025084c11ab2b77f8070e0ae01dea6b22e0077fbfa50864177b067a5db210a815f33a6076b02ad4d15c5d6190a817ff0ff073e59fa10ea42c17f23a13a5003a43982f83ac3bc38da948cc28d7f8ec01b8e499b81a3b068dd406fd4f4e51cb00a864305fb8eb01de46ac77faa5064127a7c1cf1078ed5cd506fe5d72a52810b8653804c073cc1a6d641a90b0400b70e30b80bd0e90be0ba0e02094bf22d068e41bf9072ac0150c801754842b050810a15e81931064cc1c250728dbe4192174c853a050dc9bc1c5a901e223ba6bc002d02e44152ec306996590c8241060e15a9e073a81d32077f8ff81cac6c00b20ba0b76c01d4c8c100b7534052dc1e2d581ab16b34ad7cc950428106fb1599a0065431052ec1e25002e02e82b02b42f82bdd072801c97b4dfc1f6266a22200b73240419b1062dc18f577506ea5bd4af01ca1066841e23063e41abb56506aac1aeb42f078ace981cbd002d82cc2e02b42b9cf81f276c1c17acdf59c88801a20068a01a2406eb01be27387e07be072901e774c032a198173b7331c9d9ac5b8c9901ba706abc1aa1865a91b0419ee865a94b041e271018213803219101423068e01f92cd5ac597fa54c2412616e7003908663072e800af0aa0a40b10b5501c7d1f906ebc1a5790dd99ac03aa59c100e9655041c6f063fc18e94a91c385980dc41da9 0x1181fef06bda994842410065403041d760d8652807b6190241004c81a69483fc1b2f7ad003d97ec01341381351281303e42e50798c4f01e2754b999a0fe8c064cccf81f5ae01aa506a84a00a94150402a504c100a9511041c3a070b8207e841e7e4395f7071801ab80049c4904a4182f064bd4ac906cbdcd5cf61b29528100a9637041d3507a86197292c106800a653505ea57c96dc1ab3070f41da10720002a5914136d737432004803f449402a1904106c9c1f2006fe41b2106bcc1a63864a91b041f81d30079e80299504107306cbc4081aad068fc184193d060ac1bc1c316aa069dc00fe065f01eb05eb65a943a05e840073e81cf87e67aed86e94b05d75ca43a05dc01aa85e7003d04843e4f90dfc1c752f9065dd898cb958a1b2a52813aa06fc000fe0f70ff071e4f2af078b5b8c1de34370b220206894bfcce86e44c5f8dac000f90fe068c8cad8c4f8c4c1abc1f7707dd4d801a81ef5074a81bee6b006dd818260608948caf02e194a01526430a045c0faffa50c2413eb431a90b05e903290ca01003dc3cc3e01a2c32520aa01e26081fa03b012a6a93b233a06dc01eef003ec3d83bc3b43dc72a70789437210a01067f14f325084241e942109048b5df81d20421a90b04876ca42a04ea8491a8ce9dfe0eac00ef0e40e60f50f10e90e72396ab1ced0d9019f7071941967064f41869)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x10620b86438041ef5060841d6f07bbc707bdc1da9060fc27280ed0668c19e9071d41abf005fc5dc1da8060f81af00c1f7b076c01c74072881abe7f6067a15d15f9946a42c1121005d45f41aee06681fe1eb95f002a544c10ff071f6a59442417f0570005c85e81d6907ba41e41ba71802a54c01066d03995e1c843e847aaa96410906a59506410e1001da7071ac2d830e0005b45d41d01ba2162074f01aec7f07be072901da6071a818a206ac9952a46c1066bc3e83842d1bf03d4017117717016b1734b02e44c5fc1e6a07c881aaa305801eea2c912f0d86438050e98f01d4c820100ed86505aa1eedf7eb7f1075a41da1071949e5fff597a52c1432a90b0594aa46c185ca43a0419f95366f4005a01ee2075c81d70063a0029951415f97eb005985845a40150c8c107afc1a7f070fdd841aa9101d6b075bdff6597992c10639019b095ca43a057d42cdebdfadbb81c3f06acc016273e06da01ef407ae84842e990e0100a9643058b5dc01f3f6fa06da3fa594e417e7004f84e45985841e24078a01e260788019bc07ae01eb60b764380418f542840032a4c014f8101eee069d8e00c9535041b617377a785a643a044b81b625207e0001ff4077e41afb07aafe59502411a5a96540905cac32994a0176a654a90b041d69004ec4c84d01b058c1e2e072d9406ce9e201dfa077f819b207ab877b8 0x17c1b2a07fb41c6e06f801e224e312a0ba64280590ea42c164a953a041ea907df442c20728418fb1b15a901ae1952a4ec1620061b4007dd01a568c5007bc79c7a0828906eac1bb9077ec3fc2d184e607dc41967064dcf6a61b22fa14025951c116e0a954280418968194ea42c101a96dfa596816542109057e001e71e10c032a59c10f74ff7790ac412d0cb01f69064bdcd99f88068d401ea1e61e51be1bf0f64fe77806e881fbd0ab3d7ed7dd2cc1cb807081ee9eb802a18c4132a07dcc1f67064f401908441fe6421905aa4b8c18730eb2c8766fe6210905cc5085942c1fe9630907fa594241068b552a58e8107ce19d4193000e652505fdc01b71b206c914b8d072c0dc50e98428106484c842e10c201001b7507ec01aaf069f5ac41cad006dc6c46f06cc021909813234ef072086210805f241de6072a01bb47aa06bc8307c99206f7e007eb5da01bb6fe9641904ad44c41a797380069c6bc1db200643230418630759c19f70fb5ad736432610b041afa961a60b07fa5842410ca963805d8401a1075f8406cc81dae7c18f0076e002dd0d8107bbc1eeb0ca6548056984a8d29ee01db8006901eab17e1a61a3183b90a4bdc1efb1c19c18c507ff16c43bc02e194c172d5a457a126081db4634072e83bce0e57b6076d8007bec1ee700a654404498919ed01db4006801ea717a00cba6105e2f2) (cond (Nat.blt j 29) 0x106db5c959b828ae062ec186b0f1ea6543906a5950e41062a418bded9643904182c07ef818a0642a30b0655328ec1079e0022e2322312346f0072f41efd06aa41aa757e526341b6d4f0072bc1c6f065adaf01ce72001950dc10c1b6666700a95450418ad001f3a22e286071c01c6c00cba91055aa995086415620ba96580418af33d077a4d84cfc023222d2312271802a58c41071ad5d98914a01c6707ed41f7307dbc298183d12700a9657041fb2077d01fba33da965309055bd788ce5ec96841ba327d009310304022822222c13d3bd3ba0f207606d850e82333064edb90022b22c2272242210f113c0754f906d8148d5902823078e01cfc06fd9ef81ca406754f643a91b0402990d416190aa46c1071bc2190820113c0b8642804187924707f841fab00542010550aa46c10dea17e01af3065dffa548241060e001fe1fc078bd7cc9006531604cb4f91e880006542304f007dc7e81cad0649d4a1894f85e895c41b73067dc1d33007f87f48887cc7d07d87644b94d9ec01be8073b81e2a0e30674f53ae3ab129064f81960065882e1082010b84328057bdacd9fcab4cdddfc1caa06cc83328082b8b061e14a8ca8ef800700c007ee41fa416806cc8182e3a8007d01f7d07fc01b6d074b41ce907894fecbf55894e419f13bb56b0130e990842411b4064e4907cac01f107bd87b910711260bb 0x1073f428b20a2c01f6d0a2d81f7512f61da578018f92c282b5f4236065bc6101bb107542080419255298ec1072ec006d7ab063f018ba075c819f2542a61b04007e881c81cb406a0a2f4282207ef02e995201d96ea5b041c6cea542190419bd067b590a946c1075d8027227606d072bcf94f9818a5081c2b36e076ac1a6f069adfe55e4f56e06594027827127306c072b8f90f9418a456f3a2101c41ffa0721dd2018e4072f1c067a81ffca5421090550a8c2c17f907ad17a01a66001a41941caf066dcdad90a8c6c1ea6421904193f4303b007db46001ff406c817964a53b07aa590e41d64ea3b0418bb072cc1f3bfea3109052067801ff2542a31b0402640605230738819e4073e8196e4fca96431906a590c24136057317e2d9c00262261536741c7f72006ae440608c1df133607fcc2181cf71dbb0197b001faa07e981874ea9653904023b23f26169bf41ab4581ca006ad96ad8e54cc1c7c3840c1fea07ea01fa40bb061c97078a81ff0373616997e4dc1fa41bba5b833b931a10b041d7707ac4bac023923d61bec1ab2501c7e073a01f285a9071e8d3c6008e08f08cc8f88ec1b77072f5be81ce30a1d81f350739c1f27076941ea906ac58d8ebd74fa072e419bb073c419656e656c064d440619436a58a01438569009642104bf0023823b33636a174697d87f9f8c1bb45b22b9067d8023a)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x46bc1ee40a0c1da06c41dee1f8223071901f320032b5142c41cf30a0a57901deb0718de881b330094323041eb4079913f8187c07fa800a29c03b6a54107df828bb00ab8ac97078cc2b41cef15ab17f9dc01b2907bfcf841cfd1035e00758c2d90ca013819e800ae8ab4ac8abd7f46bc1cb556606fad5b81d2d073b418e3066dc1868068061c418bb5261a807bd41de928188eb01bbf0a0ec1e41c2b66d07594183a27500ae4ac4abc2a8276d06c98ef81cfa06fa95b41d2c515950073b02925066e019220638819b677c07a0619c283a067061c018ba5251a7077a01a802b82b02b50a906fa55b01d2b4d590f078bc1ceb182924066dc192b0648418e30638419b577b07906198dcc283906c9e19294ec15b7a954219041cf707eb419ab06897b654c641d95ea3b041957c419002b32b02a82ab0a40739819be06f9159c1d263819ae078a94fd7b4292b074f94906074e81df45b35b75b907ea818be062f3faa59241061a418b31a24fe1b307bb64ca8c2c1931a30b061928c2c106ed01c206b2662060bd59c02a6241e2523e07f06efd5881d21060f019ab0a09ddac1de90d985ac15e95eea50c424100a84aa41baf4e4a9421090402a227f06eed4dc1b003658d4100d9645041836078a7b650c6410a3ec19a406eb019a60a0818e95cc027c27e06edc1dc1cb93ef5706cfc019b1065cc18af 0x100cd1e8803360729c0336072c00335072c4033372800cc8acc03316a800cc81ce5001e8fb000790f800ca81de0001dfb6594641001d7b659064100c941e3d001c81eb000cb81f2500c8c1f26001bfb6594241001b7b658c241001adbd8032363c00c9c3610860100c943210860100c8c2e10860100bc8186e00bbdbd802ff084210804007ff439402f646000bd8bf802ec1ee00bb918402f85fa00b988ec02e55b500bd0b9cbc4ba4b90bc0bb17643941d275a0079ac7a41cef482960065dc1967065b418ff063f47981cf507ba4292206d9c1b6507f8c01d8c981418a018f41c60a1e81c2217b06da0790193ed86ea4b041ee1965a43b04193a065b81cee064c86901f24065d98ca902c107aec2875d96e43b04007abc1eb51402e5073b828fb07ef01fac07bc01eee061e86ef61b952c1077945a618a946c1070d01b6a061ac02e134b8828310a0e41b611a777416c061dc40639e597292c1077b86d258a906c1070d41b65061a002b72bf281cee06bf88b1af81867229070d3b6504241077b419a5865c94b047f001cb90afcb842d41cf7082930063b55c09429061ed5f5307eec018b8c1fe02b82b32bb2e02e4078e95bc80b4073d845bb063b06d41eb806cd968c6ade94891b99ae81863070a01c30070b002a585411ad1ae0779c1dbb0829230638c18bf061e56847dc1fb900ad819bc) (cond (Nat.blt j 33) 0x106f9c1a27073c41f7507ae41b7b06fd418c1fa30029c292207ed81fb4069a8407ec89a48b0300b7434041bf306c841ced07aac00a4802f02cc193132c2260740770aa067c000a3ac28ff0a4bc28fd0064321041d3007d881f08b41b7032a0b100286d26b0a3f400a9842c02b82190c6010a0f49a4283b1390a39c1a750a1062075841a80075902c8287a0a50a4c81a8807723c502b82a82b0219086014f7069d5b908cc19fd181a73142827954a32b041afa069f1d0a0c820730a4b81b829200a03e7025728ca8106206bf8282201864292b069ec283112300ba01c13d819ee0a088598ec01a7c001d3d07e0819f706198182b71e541d4e1c4c94e81fc286d7373c05b270188da05a830633018666370a60054212041df50a0941aa17dcd400a3c0021951410a49c29c286f07a07307dd402190d815c1861227067a88a03067f020a3b08cc1d7c067e0627000283b22c22e002a4bfd29c2b5bb8283607db129018add65ea4b04192a59486410708018fb0190a48419bb065dc20678c2a82c81ded00607da08b01fac067f82a81f640a3f90002ec2f400ba12900dcd6d80372620002df65ba92c1002d7657a92c100d941ae5002c92a400b10bb002c365798ec1002b8ffc00ad07c00cf81bbc00cfc1bbf00cf0bec00a9d95e32b040339071a4033b071c0033a071c40339071c803355ee (cond (Nat.blt j 34) 0x14029c014c0cb0b20073c890018400654330401428fa00507aa40102a750030a9d80144282ac0187062f00143e00102aae0040d9e80101df50041260031220020ff011066b491e707f078a41f7b0fb0bf1429630a70ba9648041981ff06543209042b4187ba95e64b041a6600507b3419a91e307ddc4d02a81e250f807fc41def26b067e7aa590641a96e54b041ff10a4ffaa5952410a4d81a6c075c818b10090f40aa882aa00f10ed0eb0ef0650b206306cd41e67069dc1aa7069f41877067842c003a50cc100e6435041e6f00e54370428740a1e829700a5c81e24078e81b3006cf82d802590941006542707a5884241006521305de81af0068c018aa062ac00ef0a6f03803b428bf0a2d4e3419ef0a6e81fef077e41dad065d46dc8b03a439439dd6b000b8644041ab026e25ccd49c2872066d81b2200a6423047bc18a30a1dc2d828630a194296b64a532a041b76da5f93b07597a4ec1d64e93b042841ab106ae4029509c1521a90b05dc41aa1068dc18a11eb001b81b20062801dac077db727f9ac10a3dc7f3f9950e4106ca019f2009cd4902ec6ac18c1ded07ee55b400e2082a250a3e1af548c2e81892b01fe006a0618000b238200b06028507ef820a4909941fe407a9819a8073c0884007ef41bc1d6f26c2ad076ec20e10b8064d81f42948dcbe029c8e0183d067fc007db802dd4d81 0x4008407a880113199690ca81003301b2b002481aa400311ef400829ba003))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2765]
      cases h 7 8 10 <;> cases h 10 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
