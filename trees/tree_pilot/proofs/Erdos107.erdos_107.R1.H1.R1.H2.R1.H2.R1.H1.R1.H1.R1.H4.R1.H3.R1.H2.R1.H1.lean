import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,true)],[(18,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004d8294c4201004d01d4c4201004c8290c4201004c0210c4201004b81d0c4201004b0150c4201004ac2e484201004a42a4842010049c2a084201004942dc842010048c25c842010048421c84201003fc31884201003f425884201003ec21884201003e41d884201003dc25484201003d421484201003cc1d484201003c425084201003bc21084201003b41d084201003ac19084201003a4150842010039c3a828c84201003943a024c842010038c39820c84201003843901cc84201002fc38818c84201002f438014c84201002ec2f810c84201002842ec03fb7141002100281f803b72d4100800edcb00401803b6e90101e00cba91040000009f0403b6e10100400ca980040000003f0402ea6101001c403261d41001bc02a61c41001a803b7194100900cba610402c03f25941001b0036e5941001a8036e58c1001a0600cb9650400cc002440064000008f04032e58c10018402ea59c101f00ba9620403c0366184100d00c98610402d900b98610402c0365d84100900c97610401c02a5d84100600a876304010a0098765040000000f0470098763040000005f0403b7154100000007c1009875304024031d94010000001bc100b96470401001d949810000000bc100765220403401cc840100800621000401801484001004004210004000000cf044003210204000000bf0400002bc1 0x48b88d261d8ca41006af6a54ca41006a72a54ca410069f25d4ca41006948b261d4ca410068ff194ca4100687e994ca41005ff2994ca41005ff25d0ca41005f488a61d0ca41005eff190ca41005e72550ca41005df1d50ca41005d65d50ca41005cf1950ca41007cc8b7fb728641007c48affb718641008a7fb658641007a72a5d8641007a32a1d8641007a488ffb714641007bc6b72e594641007947fffb7106410058ffb18c641007a469f2e58c641006fc7e7fb708641007dffb688641004effb288641005ff2e5c8641006eb261c8641007bffb588641006ec5e72e588641006d261d48641005c32d948641005cf2e508641006ac797fb728241006a478ffb7182410069c787fb708241006b45af2e5882410069a61d48241006846effb7042410069c5972e584241006dffb5442410049c3b6ea201003ec3b2ea2010048c3b6e6201004983b6a6201004903b2a620100488372a6201003ec3b6e9e01003e43b6e1e01003dc3b6e9601003d43b6e1601003e02ea61601003c43b6dd601003bc3b6e9201003c82ea61201003c02a615201003a43b6e8e01002f8372e8e01003943b6e0e01002e8372e0e01003982ea60e01002fc3b6dce01002f43b6d4e01003802a614e01002f82a610e01004e01d950e01002d43b6e0a01002e02a60c201004c81d944201004e821cc4201004e01d8c4201) (cond (Nat.blt j 3) 0x6d8b706c100c8ae53186c100beed8b146c100d80bfae5b086c100ce61ca586c100cc4cde1da486c100cfd0dd9468100bc6d93042c100bbed8b042c100d925f08428100d8a5708428100d81d708428100cf9d308428100cf0c9e1e48428100cea1648428100ce1d648428100cda1248428100cd14e48428100cc90e48428100cc10e08428100cb94dc8428100cb10dc8428100ca95188428100ca14d88428100c990d48428100bb0c9bfb729a4100abcba8c93fb725a4100c8bfb6a5a4100aa4b98c83fb721a4100aa0b90bfbfb71da4100bf3fb69da4100af0bebfb65da4100ae88fbfb25da4100ae3f2a5da4100adb2ea5da4100ad4bcbfb61da4100acf2ea1da4100ac4adff261da4100427e0032a300326d00226e00213800aa8ac09cf2e61da4100aacb97fb72964100aa4b8ffb71964100b87fb69964100afffb65964100a8caf7fb72924100a84aeffb71924100ae7fb69924100adffb659241009df2a5d9241009db2a1d9241009dcac7fb715241009d4abffb728a41009ccab7fb718a4100aaffb698a4100aa7fb658a41009d7f6e58a410099f2a5d8a410099aea1d8a410099ca87fb714a41009fffb614a41009f7fb594a4100787fb194a410099c8972e594a41008f49dffb710a41009d7fb590a41009847ff2e590a41006ac9c7fb64ca4100322f0098633040081cc0084c801ab 0x401e3b65dc2b0403ec953dc2b0403ea753dc2b0403ea543dc2b0403bcba3d62b04047042eb96ca2b0403e2753ca2b04046c42ab96c72b040428b97c62b040463987c62b040424b95c62b0403b2b83c62b0403b0a83c62b0403ae983c62b0403b2753c62b0403b2843c62b0403b0743c62b0404383f6b96c42b0403aa753c42b0403a2a83b62b0403a6a53b62b0403a6a43b62b04037c83ba92a04037c73ba92a040176374a3b982a04037683ba72a040370a3b972a04037283b972a04036ca3b872a04036e83ba62a040368a3b952a04036a83b952a040364a3b852a040362a3b752a040360a3b652a04033ea3b942a04036083b942a04033aa3b742a040338a3b642a040360853a62b040360843a62b04037133c53a982a04033483a972a04033853a972a04033843a972a04032e83a962a04033253a962a04032a83a952a04032883a942a04032683a642a0403b1875962b0403af874962b0403223ad873962b040324853962b040322753962b040322843962b040320743962b0402fe543962b04037b3a1876942b0402f2839752a04037d879652a0402ee839652a0402ec839742a040377879642a0402e8839642a0402e6839542a0402e6739542a0402ea438752a0402e6538742a0402e6543762b0403732e4437652a0402e0537642a04036a0b5b96dc1b04033d876dc1b0400af)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014c41c4ca8bf0bd03e42ec2a5d0e010098751042a5d520116800a8754048c43bc2a150e01015d96c3b73faac1016bbb6bf26c1016b3b7f2a281016abb7f2628100a96eb7262810169bb7f29e81013b6a372de81009feeb725e81009f6e3725e81009eea3725e81015f3b6bf1ac100ac95ebb67f1ac10159bae7f1ac101590abf6e7f1ac100aa55d3b63f1ac1014a3ae3f1ac100a995c3b5ff1ac1014d15bbb73e9ac100a915b3b67e9ac1009fd5abb63e9ac1009f95a3b5fe9ac1014a09fee5f71ac10149aa5f71ac101496e1f71ac10148ea1f71ac10148549e61f71ac1014a89d6e7729a81013f139ae5f29ac1013eee1f29ac1013f14dbb73d96c1014d3b63d96c1014809aee5b716c1008b6e3725681008aedf725681008a61f725681008b6eb71d681008aea771d681008a6e371d6810089ea371d681008966371d681008e6e7719681013b12aae5b296c1012a2e5f196c10138e61f196c101292e7299681013908bee5b712c1008b6e57592c1013808aee5b552c1007b61f725281007add7725281007b697721281007b6a371d281007ae6371d281007a69771d2810079e1771d281012c11bae5b292c10128e1db292c1011aae5f192c10129661f192c10119ae57192c101299192e5b152c10118ae7195281007ba96e61281011ee1d6592c1011e61e595281011f079ee5b70ac1 0x52d0bd404220a8740805006532d437610a046a028612594e8184dc63a051b450ec654806a371968133c0a85408040630653c21b041ed4b82a1d5201421017b17b4d8ccfc032588c127e4c031d88c12254363a637e7c37260e0106d06e0b62a227e07d06f0aa2283e1cb186c11c9dc922f1a52b510300a8744056073330005b49dd956e00025d084156823500874240461a40029d20a8530804ca000087524055844a930150b186c1f654219041f03f4033232e42726e0a87308043721ce014f352d0a87208047ee5cb186c10097213043725ce010dc9748043725d6010aa06a26e26a4b70a87438042a1d4e01138874dc2b043ec8fd4e001d08081531942c61b0654b186c12201f60670260b186c11a84f900a8724040984c62b044dd4b8f0050fc5275402ff00875400545928d50f186c1985c62b0548d12744b30084302066319528198dc54a07d950c2410e000bc53e90a068c9948fc372612010dc9858048d48c43b614e0118699d0b186c109743080549615258ac1206754c62b04b986004a448c2a10c20114031d5141752c61b0421d50e012e100ba8371d52010e3265580442a5d4e01485e45d498c4843854003b61c2010ed873804a907f8213400af4037249013e700c92130403fb3b33232fb26812487c654a05ce504281739541a048cfd9508241541c60b0428e1f715281) (cond (Nat.blt j 7) 0x528d1ac8915bc6f8db980ba970804ecd4809ae1d770ac1975dc2b0421d4c2010b875380403b65d011b20ed753805680accd203b6a5e011760c021d510112968fa40c97542905d7699281623ca64219040a95dc2b042ea54e01953c10b04ecd4baa4b706c1010906a4600ed9840448db3cef96840319514165c5fa00f80e0baca9752904e53843400fe4fe91dcfe0ef8ffc5f11c403b6594143842a4221674578819d2813c8184180036d88c13da0fd60019485c1464063fc65109057a579cbd8f0b70875108045f436a14e01a85b62b054981810243b190e01006543004ec421d0c2012fc0ba9748042b65d728ac1ca97519065d6886c14bf527019d0facfa91a0fc05b44e51c930b9753804fecfcd184036e4cc1409556f1d6590a810097643051e0607643080578ce9bf1950a4156800b9a1f7192815bcfc642190402f72f500b9830054e54d4d16653127400ef823e812d46618f917dd0a05956c0b2f52f3538273314c0043b3bd3bc43500d963704036d8cc112a46300b6530054e0f902a594e01007653004fe075384783be0b000db85104eb8361d4e012b75aa852961b07f19486412712eb52652eba9dc6b04042c3b813d008653004ae10e43b6616010ff0190b042c127714cb403ad3b31383bf1a00ed9838051d8b8d94b106c100b95ca590281064002fc1a9a753c10b054dd84281 (cond (Nat.blt j 8) 0x4031884c10ff5a15e52ee3342908885bf012c5ae82e0b00dba910403b6a5417684fe4b42390b21b47610085325040219484167e678752961b056ad69d6ecfe0ed04916e41fc8d194f042c10eda838043c6a2d94e81cba9619056f406f94710737600ae0740ac0723c1f0b63807d10e07a678652ca1b05d4b706c15605b25e20a506e0a4011b9cf53cd2a48b82ac29c6a403721c010745a0875c42b056a55c53cc031080c1125875dc4b05d881a81d504201654c21b05884ad90f82bc06ef06a72f3a52e5009753304ad92d55ad6e50813f42ea5420101bb10f919028419403725c0106e13607e6b60657324e847e06606f0087534041ac1b0021d4c816221fd739651a057ed7ad6ec02e1484100ba83204bf0900dca67056c065ac07057a562651c20b0654f082c107d070009751306a57086c1012ad1f46e802a5884136b0b937906f01c952ed1c47d81cc381bf9d7698a812d7b85ac1bc198466685b642a04e99bf89c08f15ad1d54ccde87da98b106c1636012f5ce590681107cc18e993086c1663535754dc2b0404ff47d642ca1b05d5328ac163f01acdabc032d95c13402150d414f84f2008754604369952010ba954804453f4f7653ca0b06d4b286c110fe81ac05761e5ca952190538cfe1d2594e8106801aa1b0097523050e86fdc604e82a4032595c14e1975c42b041992db25d48641 0x15ba3690ec2fd463006421704352d27200a9651045c50ec052238195eedbc5bdd4a4ab84ac49c8a45e110e8251b10e8ae97a698b146c1a64c51b04ee21f6992816760b8743804a98057a2ab63c1260710da96380487ded5bad7e5089aa5bc548caa048488c5c9ec1a872a595241121433170169ca65219050e09d09a03b5d4a0187da65a065f6996811f90ed9738043cc2c405744f54fc2a10fe0fa16716b2797a922b444b82e5d520145247c13e33e3765ab5e557d52f56733033626e2666332a22e86bf1644321ed342ea5d60127962e26100dba610490b70854308042e150e01b8ed75a043fae0e013a23a6ca9721904029884c16b34a85bf17d4a5d368ac10079a176992816e80e7013a93bc9d03c44e87f830ba8758049c57f1dec9ac346f5b832369b1363bf06001595de93b49a82e5d420146d5b63211350eb9758043f44b95b48d83b43b65d60126fbaed98a06a2e5d6810feba38045ccdc91e84ee5cb706c15ee012a9de54bd3949a839c38c795e0ed984804985919590efc2c17a99c17a16b9dfdc77d435163875c21b042e5d0e01144ed0dd442811291b95efa8b974a04051dcd2fddb0a10f8978d6d4bd1de1a9d6a50c11802a5842010a87508044953f57ac04b70be2095264bc2610ba1780aa06123f1ae00da85204d096c5a8d1d13ec3f57a448c000c6525052e59f616a58a81)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x51f8607d06f87ba95a0402550c015f90046fc17d57e3231a01ed4b50720700736b20a30ba06f1eb06e3af146943c10b05306b76da94dc2b04077f6f917a0a00b720957b32017d1ea4b2769675060b5d8d9c476a306c1e806b3ac0754308041d508201643c10b04e0a9643805dac6fd1d1a948caa1ed96c101de41e82c401d4c941007543005bc5d8478d8dc6e8b815ccbe05d47892a819c1941a05c4182573b6691bc2654724be6a14b706c14002a1cc010e32f40ba8738043aa1ce0122b22a0a73a046c0eba7380429d50e01761ba7d65b0719508641642dc1b05ad928cce5084ff654b706c1a7ed95a06a3b656810fea738049e3abf6e281b85dc4b04006807f7f572b6395634343e01ab6710019c1f9cc1588b9c5906c51cd8f05801fdfd1ca98e119c3b610e012be5f50a9654804dcc61a86ac66e3eba8b654a04036a10812362e11f9465437520a053c83b65d201341dd99005ef53b3cd419bcae81801ddfb5c8d8c5ca45a118859d72bc6ab3be1198c4dd94b706c14e9a9d654a04701e95d07472630a359b04817983e36a5486412150f042c1439520a06a77152810ba94380401841d999706e1e0087520805bc594b042c11e763812c01406b7e16f752f5f900dc624041e00481a5bed4b4ac84bc5f178d4ac28cbc90f8077952712e079078441a1ef9bd1be94b0ac45ec3d0acc95e0 0x4dc9d8405e95eb061d16bdb5ea060840372a5412371d380372a0e014e17784ed204e8db4183e0f672ab8dc65a04313a3223346a75f95e2301dcca13d19e41f83a6a1f192c10160d2f13aaeb7196810c4f1036d3b307b32501bb4ff818a26b312c53a00186c5e236d0097623053992e92e14a03ae94e010eda538044dc2e950e01367a5dc64a041d03ed7bccb01b59bc05a12c9ed6b4bdd6dcacf6bb262812fc853961b0436a1ce010ba8538061ea5968185a974a042e1d52010e54fc0050608c032d94c100306094032594c1016d8cec6e089424e7243f800a90a70aa5b533a1b70f20ba0f10619ddf5aad2e9d946ccad48919dcd994b19d579d490f813b020731273382704b21ee7a91c0365119d9ce0183b6e06745b43391b60f10b90f006199df1aa92e5d914ac2a02982a5ba06c8ad028a50f146c13a61bf0af562334a92d51b05c890d405b13361b32205e33bc4e86710a50a30a66e55aa77192817a0642c51b0407fb5ae0a20a00a36e232d0b30ea77c3331b01fd1764bf1fc00c6521047d17bc1b037150e0100c95470510ba972804d6b20c2e1d4a0107832a42c6f901c996a0cb46a87dd2fc1f01e81f5af02b4390183a77067e4a73b90b7543804775e4e0a95d64b0471a00eb87380402e1cc813bd2f5b7ed95a043fadce0101e942982f4e3c1d41cc1d9ad41833769677775771) (cond (Nat.blt j 12) 0x53a8b854e8182d32f5642e300c961305998fd4bc0bf96c53c519d5dcb98b94be4b917cccd80062a588018a6062a97f19ccafd391bd4bf8cb94f8af8032d88c1061edff9cc11edde92edf994ecbc0afc032d84c12f72e653e753b61b04afcbd1df93a4184036e1c414e462a36632b018cd8c828c284ef419818677a477677276625cf1cb99d19c92c51f51b418f10608003f6e9011742a22356a372133a6770fda87804cd908c031c84c15e05bc5aa20b803b6102010ed850804aa616590e816bc26b7e4643c21b04062c07b3f33ad7f434ec418637a077033000b983204787dc65a054bcc8053b11a00eda858052aaa2e54e8116557752f7341fa5a7539620a040062b81d57a4fb402e6140152a0633a64b42a92e533a2b456a52c2b533b2e385b974a04bf4d972c41b05ffdbaf25d086413f3214f49cbf190824172d36e16013c0018a806f5e367c52378e852bcea5d812ce96e1ce8100ba871041fd679de2df7196814ba4fc0671f0255894914d84acaec42c01d90c010fc4fd7f423a36f36932026b5212caad4dd08281309adc9c05bd37b4a9b7dc64a05b85dc64a052f42950c2014f82b65b06edfc9721904bacccd3ecbb005bc5f34f82ad6253e62646bd4fa872c41b04a8c06a33663602f72624f80b8530804a840150c081872dc1b041f5bf0078a23b2d39939002e94d010c02ea0c01 (cond (Nat.blt j 13) 0x418785b30ba7538047d216a50a812b6a75dc2b059a999003b69d013a3279754962b051f0187f3660018f20f166506f59fd19d6ea7196c16bb3286ad73d062d82dccfc02a5d4013a33b433a4f75e556f4630b70b41f6a85c64b05fcd9a86b6e369d681019f02ea10e017fc06941fb99bdad9ce07b018bb062d99d4d965d718ac14ee3b4061c4df87c53c91e10f8dc83896f80679063a418ea063ad8f43a419ce7ec67166d6b432057d063b818bf00ca62304c81df4032180c1734062b42b87a0021d0c015a05624f05a236b00ba844043aea12010dca84804cc59b518539ccb8eb56d47a959d594025d494100da87304dd02e90c2010b16660ed854806ebb61681543860b051a42bc0062f418ba062f82e18c02f1a9cbcd5c1fdc18b0060cdd959e4032d90c154bcdca164f752b4af5336b6061fded9eb9ea9df9af93c69ced86c14ec7fd0eda738047809a87d62b06a1f596c100da87104ec2a1f592c13a9060a98eedcf186c12ff7bf4f400db971051b50bd8c4cddfa8bb0adcca8cbd6a6dd7192c152032d7e15a632b7e34765f806d0018b36256290af4ed67c2e86fe259b8c9cba8cd8cdd5ad59c37214e01255801833852c61b053ec6364061dc036e1cc100db85304fd53c4fc4c896d53d51ad5ec213e53f475060d8bcc00087433057d4b98ce00062b17f82a93999d5bdcc80cc0336e426 0x1005060e80101865003064a0008196101ba4193a064ec4e48e82dde99c91bd8dc4dc17b41f8183a085fd0a5b8d2dd3d4ebd08cdb8ea8ea56dd8bd5855944a929d3ac4ac0064e4193a6ac0b607d060edaf0193d064b9c8c1c4dbde94031d84c1063f43f8f313062b0537a0750075213056c8187b0d50dd86c16a53fa2f606c5f13a30019366ac6a8064e4192a0b26ff06d063e83ecc250062a6a1f18ac10dca858056b028c1c1dfc032984c100874260610a986c1062f215318ac136d073060c5ac8d94ef87b1d67837d3f1974c62b0406bc6a0064b9a902a9ba41c4182f58032590c16f6362778063c43c88b21ea592810f46a0103c855b63bf36601ae59f4192b1291276a10a706e060b1a6f4360776063bc3c08aaa1f196c15b812100dca80043bc18aa67d00eda84056c0eecded1c806b56791250a306a060a1ab5d6c186a6a96e2772063ac3b0898d0a9752804836f975c64b0568e12a5ca81087542804ec43a418a837fa8c654a04d9918b25fd96c1a8dc54a04fa089406ad063fc3f59dd9c44a818a007b6e8062060806061a8ed5ae8739ff8cd1da87f8fccfd418220e253b5a35a75a9a72c61b059c8dc403729c010dc95480485b81b03aa4a426636e0629c06a9063ed9b5107779ff1a84192e6e4ba9c62b0418653b06b5ba9c64b05fe0cb9d901bc7e0c37d5ad0ef1d6bce1fc3653ed))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x14b23a50658c0067b81e01ec19b71b507a07707d5d9dc182600ca97504032a59c106f6691ab064b068819a706081df9dc0183ca62c61b042dea5f192c167940a1c1938064da1369ca81a94c62b05cac8c81878101930064baa5758ac132366c26d26c85ba92a05bc5301c981d10ed0f93f1a88926b293f92062c57900725542761b04015084c143b438001b41c001d50881064d19d4021509010b85428050b4e064990cc2ea546014f600952110418a8256ec0854a62b054d4192e42901be1f0611a0718d0fa419bf0796300648ce4aa1156f2061b45a03a97c65b057fc00627419a07dbd9bc85f85f018c199a6323e762e06484c4a8fa652190526ef061a9cea1d7192c17e90f47b1062f41d58d818e13e85cfa98e2a4b186c15b35b50628818a6b87c65b048ad8b15881923110bd398efa54f186c1667328a95c64b0406ef79c0710724636ed1069adf6a5681fca954904f6633bb00b30d3805d26eb722685cd3c40372600106b06c62c062dd898eec37194e010dc6548043e10940361cd01322064dd1f41a90ec036e0cc17bd72f7a76e400b8730054ce1f299681061dc03729941120060e05e950e586c1f6543190436a55201ca9f65b0401664e41223b14347b33fb0ee00197e0659c025d89c100c9625054b4ebcff5f880206a02ea1c2015f567b52b3f900513e626006065c80181835 0x16ec0d4994911f422b51bf063ed8e084656ae28df0d8d7002e11fc6bc19a236301db02e47d01a2d7680b70b01e36ea08291ebd6a9b81d994c8183f6aa165060b476ac463198d818fb0cacc447e2819a1001a2c76b0b806081d9c2d9eb96a5afdd954c42bdaa459078818604fd10fadaac182c4622ae43e6e9635063eae32996812b185ca64a051ec7065f807644fa76252e060ec1c42b0dd14c018f7632972ca1b050f5aac247f37718ec000b37680dc753805cfd4aced1ea168dae5d72992810fbfa64219041978002adcf93d0183773a6a806e0f156a43f634002c41a82952061b90d4aac02ea5d812a43aa6a06a436c0f308183543306e4e0620063b40067a42a879c2bc2b02b828d9f41a19fcf85db51b8da8dad553f4fda7dc65a0418eb062ed7f98c0afca921904183e5676b120ce0e98573b083d11d5cd5a8ccf81f80065c4390dc033b3169d7192c13694b5013a92f8da0db401e10a906207d6793654f7063997e418aa0ef20dc8d9ccd8187e67f4710f075dc64a04215082013e10019e00a30a11be0a6a92c41b04183653f6a94752e16ea52812a11761c19693abca94219052dc18a4a9dc65a04dacda41877539420a04eec0067c41f019ba0a01b807b181d19b99c869c791deda73a4a422d43f113a93b002e5c9015f937e272062801922062f1ac5ab51bc6809d89f05c615370ac1) (cond (Nat.blt j 17) 0x16730c19be066e9bad8ed3acef82e550e0106d0649c38038ddf0fa40068edec43e819f21210fe38f4706ed4a2065b13a02f51f11ec3b80254c9416a27aa26f5f606494aedc982a91d819bd47747c003d81a397af34b0f80ff0fc27a46e6eb4a01251af065a819a000dcb8006e1f58ac100cb877042e1cc2012653b72e4007530204193d875c62b042d9b8c19b400b75240419b90b4b7ca65a055e5e8654f182c1063ecef42e02dd38dbf11c8010197e003065fc00819a0003a48a83c83982ad1063dc188032a1d411d2e435a56e10ab062007543704c13334198189f9400ea0ed0ec14e063d1f2038daf47fdba43061d1fc9f92a1718ac16281390669c192b2e54b5578003ac3903b48943a0c063c8b84b9c375fa9584385aec7f54dd4e4fb199c18ee6ff064a87b8b932a150a41137066c4fcd4a14812acba400e60e70e20eb2818f06c18760a40bf6bd065a1ae43bc361d52017a82774a908af8af41b94d000e70e50e02210e90bd6bf3760a22018ee6418746bb065983b47f0032ea001069b028802a5d4410ba973804f802ea5c6016b90097211056061a5f9e5cf186c15fd4f30648000be1fa76e07b0b66b4064fc186576c538202ad5c852b51f54aa3a253a6b8a65431904192012097ca65a0598a54b286c14657676b33b8001a2f0b90bb1f676a77011ec56b1b89da14d018610b26ac1e5 (cond (Nat.blt j 18) 0x1241cdfd5fc45944f819f65b95657314e687ca62a07fa98864126a7715b9336090f1cdd3a50c029019fe0ff00607113b0707e47ea0e87438045903f61fa996814bb003068c80150c941004e1fa41a81ac1b0d5394e414186067108fa0ccd2d1efc5a4da4006a7ec13c06913730cc04060fea5f18ac106581f954dc8060c21f190a8157c25ca078d3f028819ff0a8004e41a04d0932d21c9d68d6950e0193a7b9144064f96b4183476b093ec8accd819fe56d460004cc4e019819c3064f5688832c5343e332e4af7baca9742904d8c07e27e6136131064065196810d5ed8ca857240d85308054c43721d6014bb062dc18350609d891d981e0efcca92adeda5d328ac133f0018f56600679c1833060f4193700f115fc33ed0b8750805c81e998c948002677f65a10f51ef060d93f0fe80266129704b8c5be0f65e207f066bc1a2e065ac193b4fb67e6b01ee4f62066fc6fe1754ed1713e90dcc17f17a01821062fc1867064cc2aaa5710ac17a73f401ef9b684b099019f12128c7b0021d49810be3e60774303b0068ec193057f00fca95042941fde90192b3f10a90018ec66f62b7af0618818e03e45e31e6759643a04023f5567ee97dc65a050b01fd1f401d084c1067a85b0182c6273e24f50ed750805de80068f5ed448c1a2f063c018a806099fe15951c819b26f3063901bc50688c19604f0 0x400c51021d5020100421fec011a063d401019c00cab04f400c5ccd9c0101875004060003064cc0081aa94be001abf07c07d07b485b89d5d91df0fec87f8065cc7113a45c4025d48417f5a95c62b05194186f7605b643933f0059ca8c1e45ac417400984230447f4065bc1ae1130124063bc186d4640f473e3253334637e687ba92a0449c006ae45905a09f8c13f2a02827f2065b5cf8fd5ce819e526f776732668428068a44e05e44b84e818ed56c4e4535001ab87f716327d2dce419e47334e826e7750999d09c29c4d0006adc9f81d01d4a26d7745bc339096a96a018582f84e173a16943f7ee001ab6)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
