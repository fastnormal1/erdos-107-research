import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,true)],[(294,true)],[(667,false),(838,false)],[(667,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x13c0366184100f00a97610400b100d87650400af00b87610400ad00a87650400ab00a87630400a900a87610400a706400987650400a5062009876304050032e948101500a98560404c02a6148101a0098757040600261d54100290029d950100288029d940100280025d9401001f8021d940100000017c100cba42040000003f0402a610810080098747040180261d1410019c021d91c100000007c1009873704006d007653604006b007653404006900765320400e700a64310400e500964330400e300864310400e100764310400bf00654370400bd00654320400bb00654300400ba00ba9230400b800b96270400b600b96250400b400b962004018021d89c10040087625040000000f04021d88c1002ac02e549c1002a402e5494100600765260401001d949010000000bc100765220400a000b942504007e00b932704007c00b93250400790064327040077006432504007500643230400730064317040071006431504058029884810140096212040480218848101000762140403801d8848100c0076210040280194858100800652130401801948441004006421304000000af0401908441016009321204050024c8401012005321404040014c848100e005321004030010c850100a004321204020010c840100800643050401000c8418100000027c1003210204000000cf0400002fc1 0x401fb07654180401f9076531804017d0cba2180402760cb921804023a0cb62180402380ca62180402360d962180402340b962180402320a962180402300c8621804022e0b8621804022c0a8621804022a0d762180402280c762180402260b762180402240a762180401bb07652180402370b932180402350a932180402330c832180402310a8321804022f0c7321804022d0a7321804022b08732180402290a632180402270963218040225086321804022307632180402210c532180401ff0a532180401fd08532180401fb07532180401f906532180401f70c432180401f50a432180401f308432180401f107432180401ef05432180400f50cba6080400f30cba50804016b0765308040169076520804016707651080401ac0b621080401aa08621080401a807621080401bd043210804007100fedb304006f00fedb10400c03f72c41001ac18003b72d0101e00edca404006700edba50400b700fcba40400b500fcba204015600edc9404006800fdb950400667403b6e54100190036ea44100e00edc840405c03b6e1c101500edb850400a500cba860400a300cba820400a400ca984040000004f0403b71d0100a00edb7504007a00cba7604007800cba720400a200f9875040000007f0403b6d9c1001c4032e9981001bc032e990100400db967040000008f04036e58c101100e9865040) (cond (Nat.blt j 3) 0x1001e7b6a4c241008a7b654c2410089ffb64824100987b6d882410088fb6588241009e3e618824100bf0ae661d88241007f7b6548241009ca6194824100ace61d08241007dfb64c824100abe61cc8241009aa618c824100de6590c8241007bfb658424100ba8a9e61d8424100a9661d0424100a8e61cc4241008fa618c424100db7d90c424100dae590c424100787b6484241006ef72484241009de61c84241007b03fb72a01007a83fb72201007a03b72a2010098c3f2ea2010031b50022a2009888fc32ea6201007803fb71e01006f83b729e01008e43f2e9e01006e83b721e01008d432ea1e01006d83fb71601006d03b729601008bc3f2e9601006c03b721601008ac32ea1601006b03b71d6010089c32e9d6010089432e99601009f432dd9601009ec329d9601006883fb71201006803b729201007ec3f2e9201005f03b721201007dc32ea1201005e03b71d201007cc32e9d201007c432e99201005c83b715201007b432e95201007b82a6152010098c35d952010098431d95201008fc2dd95201008f429d95201007843f2e8e01006fc32ea0e01006f432e9ce01006ec32e98e01006e432e94e01008c429d94e01006d432e90e01006d82a610e01006c432e9ca01006bc32e94a010089c31d94a010089429d94a01006a432e9c601004a83b7146010069432e946010068c32e90601 (cond (Nat.blt j 4) 0x1010eb721d8e41010e0fd7e61d8e4100ce7fb654e4100697b6a54e4100cd7b6594e4100dbfb6e90e4100fafe61d0e4100fa7a61d0e41012d4da7b6d90e41012cfb6990e41012c4ca7b6590e41012bcdfbe6190e41012b5088efe61d90e4100ef661d50e4100de261950e4100ceffb6d8a4100ce7b6e98a4100beffb658a4100cd7b6e18a4100dc3fa5d8a4100db8bd7b65d8a4100fc3b61d8a4100fb8eafe61d8a4100fb0ea7a61d8a4100ca7fb6d4a4100c9fb6e94a4100ba7fb654a4100c8fb6e14a4100b97b65d4a4100df7a61d4a4100bf7b6d94a4100ac772d94a4100af7b6594a4100ccbe6194a4100cc3a6194a4100bcffb6d0a4100bc7b6e90a4100acfb65d0a4100dafe61d0a4100da661d50a4100c9261950a4100aaffb64ca4100aa7b65cca4100d87e61cca4100b87b6d8ca4100a8fb658ca4100be3e618ca4100bdba618ca4100de8cde61d8ca41009efb654ca4100cce61d4ca4100bba6194ca41009d7b650ca4100cb661d0ca4100fe7f990ca4100fdfb590ca4100fd7e590ca4100fcfa590ca4100fc4b826190ca4100ab0a8ffb6e464100a87b6d9464100bf661d5064100a989f7b6e4c64100be661d0c64100f97f990c64100f8fb590c641008e7fb64864100bc7e61c8641009e89c7fb6e42410028c9bfb6ea4241009d89b7b6e58241001f7b6a58241009c89a7b6e4c241 0x405bc527879621a0405ba859621a0405b8759621a0405b6849621a0405b4749621a0405b2549621a0405b0839621a0405ae739621a0405ac539621a0405aa439621a0405bf4f3879321a0405bd859321a0405bb759321a0405b9659321a0405b7849321a0405b5649321a0405b3549321a04057a758621a040578748621a040576548621a040574738621a040572538621a040570438621a0405a5648321a0405a3548321a04056a547621a040568537621a040566437621a040564543621b040579546321a0404ee876b90b04057863b920a04023c51a920a040573643960b040460862930b0404ef417650a04056d431620b040532546210a040530569436210a04022f3fbfedba990404223f9fedb969040229feda9690402293f5edba9690403f3fedb8690403f1edba8690403efedba7690400c88402ea5cc1010a0fd0fafb6e5da41012abfb61da41012a0f9fb6e1da410129bb6a1da410129372a1da41012890fce97b661da41012810f4fa36e61da4100f98ef7fb6e5641007bceefb6ea564100ee7fb6e164100edfb6ea164100ed7b6e9d64100ecffb6d964100ec7b6e9964100ee0ebfb6e5964100dc7b65d5241010a7e61d524100ea7b6d9524100dafb659524100eb8e97fb6e4e41006dce8fb6ea4e4100ea8e87b6e58e41006c7b6a58e4100df7b6dd8e41010f3b61d8e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x100fd21d6a4ac100fca1d2a4ac100fc2192a4ac100fba152a4ac100fb1d52a4ac100faa1cea4ac100fa214ea4ac100f99d4ea4ac100f9194ea4ac100f8a10ea4ac100f81d0ea4ac100ef9bdd90ea4ac100ef150ea4ac1018961d658ac10188e1d258ac1018861ce58ac1017fe1d254ac1016ea19254ac1016e218e54ac101b9d90e54ac1018e97de1da4cac1017d61d64cac1016c21964cac1017c61d24cac1016b21924cac1017b61e594a81017ae1e590a81018dd0dd94a81019f2a3588681019ea8f58868101acaa2e4868101ac29ee4868101aba96e4868101ab196e4868101aaa92e4868101aa212e4868101a99d2e4868101a928ee4868101a8a0ee4868101a818ee48681019f94ee486810198aa2d88681019829ed88681018fa96d88681018f28ed88681018e90ed88681019be9ecc8681019b69acc868100cd21ea4868100cca16a4868100cc1d6a4868100cb996a4868100cb212a4868100ca9d2a4868100ca192a4868100c9952a4868100c920ea4868100c89cea4868100c814ea4868100bf90ea48681017f216988681017e9d6988681017e212988681017d9d2988681017d20e988681017c9ce988681017c14e988681017b90e9886810188d968c8681015e14d61da486c1014ce1d6486c1014c61d2486c1013b2192486c1014b61ce486c1013a218e486c1017dd90e486c1 (cond (Nat.blt j 7) 0x101be76dba56c101aef65ba56c101bd76eb996c101bcf6fa5d68101a9f2e3656c101a972db656c101a8f2e7596c101a872f6e168100ca72b661681019f72f65968100beea2e5d68101ebea2dd968101cfe61fd92c101a8f65f992c1019cf2e7592c100bef2b66128100be71766128100bde97661281019af2f65928100dcf175d928100bce9ee6128100b96a2e5d28100b8e96e5d28100afe16a5d28101c9e1d6592c101c961e59528101fc593dd4e810199f65f98ec100b8713660e8101bc5d32e8e8101cfa1dae4ec100af692e60e8100abea2e5ce8100ab692e5ce8100aa612a5ce8100a9d52a5ce8101bbe1d658ec101bb61d258ec101cb9bae1da54ec101ba61d254ec101b9e1e594e81018af65b94ac1017ef2db64ac101ec2a1ee4ac101ebaa1ae4ac101eb29dae4ac101ea9bfa1dae4ac101ea2a16e4ac101e9a9d6e4ac101e921d6e4ac101e8a996e4ac101e82196e4ac101dfaa12e4ac101df29d2e4ac101dea1d2e4ac101de2992e4ac101dda192e4ac101dd2952e4ac101dca152e4ac101dc1d52e4ac101db9952e4ac101db2a0ee4ac101daa9cee4ac101da21cee4ac101d9a98ee4ac101d9218ee4ac101d8a94ee4ac101d8214ee4ac101cf994ee4ac101cf290ee4ac101cea10ee4ac101ce1d0ee4ac101cd9cd590ee4ac101cd150ee4ac1007eea2e5ca8100fd9a921daa4ac1 0x47f43fad92017e353a281a418760065435072b594e812c600d965704361d0e0100fd953048fc4e7e54842414e66f001e8403b65941532ca7d64b0418040631afed87429043fae1e017a300e989b82a10c6014bf849653a0405e8060811c43ec4b4029d5101507063d5d89ca8c5b8ca4d93b04c2ff062fc29d44201308f08b1680d061a82a594601a4b963a05458c82814f1017851a849829d50e010a75428040150c841062846f53dc18bb0a75318042a108601849652a0418b40a752180488402a589415680a96538042a595201531620b04dcc290c4201010f402a594c100d96550529d0bc1fc2a5906010619dc89ac1bc018b072a566ed521090429d0860100d5325047ef29354ec10a8743805bbc8bc04ae43a0a5420805bce96e192814f20029d502010a7541804dd5952486c15760048e9ee58e810a743080429d0c60137236e5720a7310804afc0dca8439072a3592c16e24e0015f76ebfa6c101d9fb6fe62c100e972ff6628101d8f6eba62c101dab6e7f9ac1015c76a7f9ac101cf7b6fe5ac101cef6eba5ac101ce76e3a5ac101cb2a3b71a8101fdb21f69ac101ba72e365ac101b9f2df65ac101fc321f65ac101fbaa1f65ac101fb2a1f25ac101dedfaa1f2e9a8101fa2a1ee5ac101cbb6e7f96c101c8fb6fe56c101b9765bb56c101b8f65bad6c101bf76eba56c101bef6e3a56c1)) (cond (Nat.blt j 9) 0x5a908b1be801d9090162f006420304192f2306ac6e067267ecad965a041d43c02f03d42ec3cc99d0e65950ca41c76d92b043f2d96015ac7ba00cb7610692dd8e8101484187e67b6a56b97fd4fd24d007642604025d88c127d221231063dd200a874605bba96e592810fca548041a43f2902016c029500812fe43c63e019cdfd43f29c6010fca74804cae9ee59281063b00469064ec2a5c86017647e06787f039df066382f40c3f29460101fd81dc5a8bdca543907297592c17ac5a6000365894100d9627040365c94100d632504b94b8f29f58ec1149768cad973a0519ca9cebd401fb11a1ce3729d8e4176f063ec19375697b306c63766167f6b97e362b2f12eb2e30fca318046151902ecc555f003f6610106b0aa0c1bcfcc2b47e4a841b418bd5e77ef0b506c0fd87380407e70687bf6337af6272bf0fca818042dd1819e8b983f29060116763b843921b05a843962b0610e54ac15418b6009521305372f069525a7b965a0401617757711ad1a5ca4d63b041ac2a1d0601ed632090418b037637e0a84108042a1cc601417320a049cc062e66c062ec6e06f1c0607becad875a053940063a019220a542180419c88c02950d8122835fbc2950b84d8ced653290729f596c1ca8d65b0590a87538042a1d52013b7543762b04294c42010a85318042950c6013e7853962b056a00771062ec18f5 (cond (Nat.blt j 10) 0x5a94197b06557f7675a112a6ef7255c192400dca51047f02a003b695410f31677f55eb0065203044fce3a60e2182b53d039c0329d1010fdba88042e86eaa2e592810609c4ad8843d03d696e58e810e44aa0f50f60f84be01bc0197713813a065cddfc3f6e9e015b61e856e00a7521041831087520804a87a965a05bdea2e596811760a8543807a6150a4101e95dcc3f6e920100a54120402950c814e41be4a4732e654329057cc182b74a963a04007d0fca528041ccdb8ef03f6e96015754bf6f975a964a041d5086010754108040295084141a620a056e1de006b10619418636eb00feba604748e062b15894f81b95142064f09881a81d41ac06b573737d3770fda318043f6a060106301ad158818bf53e00da9670418ae060fc03f6e9816b06e46f8060f1806580188af899002190841064dc1c83f6a1e014c9b8189e56a06300da637042a803618cc10fca4380692e18e8101aa5af418356a3062845ccc0fea87804c00eda8705dfc22ff23b569065a4c56339c122357cdfcc06b0060c818227a60df06037236a334065999e842327f014ab806af060c59fc61d51418217a5ca7d96b05d78dc0da0cc81964678a74b93b048bdfb43f2d92012aa019ec3fb68e010feda8804f060ac58c3f2a1e01ca8d96b05dd5ac4bd48c4193f0b50fdb87804183653853e0d10f7a54b93b0579df9c052a 0x403f6e9010b00a10b768ad29d6d92c10fda758056095d88d02e019f042c0018e9063c57d4193f0e20a87528043881a231019f2067b8036d88c112a0fb00d652104d0691646280002a1d5010a85418042f02f50a43f6946010818ae068a01a621b7140063a7b6950e411c9a04fa15258ec15b5671061dc056200a9756042a550601062f018be0a6081a2c141824002d02d418e35e70678c3f9bb43bc3295060113a262466150ca410610019650ea060a0e9150e58ac1306bd9ed3d7697992c1160003c3b69d0e412819bc061f81a246787fc2405e31b100754120421d50601126007641606a1ed96c1066dc19b557f0689c2a1c8601126067f8fc8ec8de8ac1fd83f69c601068b46881877cb9fe6b0769f992c166f01cb16e8193706289bf91901e96d1df002e988c1067ddfbd6d42e819e0066dc2edafd7bccdc02dd884100b762304021d0841066b9cd01fc02e9c981a84b72b069d6dcac17a10b76108046c01f1ba1f5e4a4b961a043fc9a44f45fc32904201541620b04072125ff8187a063d1698a067f819a81696ae066916a9be0192d226cafed5a042c45c43f5ffd7d4c16a6510b84ff0f20fda748045c4deda763904794d060cc1d18b41d44f018610d2ec4883290c601120136002950c20113c437620a057f45bc3d44b80062a9be1be418726ea7f6063b15f802d90901067d4197f160)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x419326ec3660a9741805bd4cdc79418c032e854a63b05d0e58ac1064c800854108041bcca94d00065ddf959bc18a513366d060d41d01d81967066e59ac1e41e82bccade0638c3a418fb06a9c1ae32387dfcd139bd41807e04f02805d86ec8ec4f42856847f49062cc9cc8101c828c3f6952016761f98ec125b1bd014c0be3176e9281c5d974a046c0192a0649315358ec13371b66e91b9001986d8bd14a807be2260698ddb48f11063a429504201ed87329041806d0150c4201317620a04000a8743047b04a003b6a1410018b30b9063ac1a7706acc8a1b94193b186c4361d4e010ca8758055b419730ca53180423fc068e05cdd894001d8036a1c41062b82d018e66e01a6226695b03f1506015dc00fca540505d882814952a1ce81ca9fe6b05cecfdc18b71a5da7e63b07f98c82410019b1066cdea58d803fb68c17b500feda104192c6300098643041a331357393fb3b13373351ee068ac5983f036e1d6010a764080429d906010fa63c66217e0671fb060a86069a0fa1ac8430a340190404153a761a05d9802ff1fd1ff220c5d873a055c15b1dc0c4a00018f90639ddbd52a58e816ac00d963505cdd058c82810c541080429d04201c5d874a052cc000c5434043150c6010c5310805584056c0b57ac572065e4187000ba864058d47f40063b818f00b8065916d96e17d97e81fc03f6e881 0x14a1ea50e81517320a050ca582c10019f40618999018636ec3a800c8754041cdac4197306c8c1b3f068d5dbd8e4186f0628caa969df95b9c3d448c4906bdba418b10f00679c9d03aa1c6010ae1b82e30a327818acd2a8321d060107e0ec1270fd06684369506013ac0b34aa238235832960b072a358ec1065900379a74b63b048a819a2001a62060e81b2d0c87218041b26063f832a4860157d00986230419bc7ae5f25ae7ac5e8ca9d64b04d9c321d0e0185a943a069ee50e81063811f01868064f8a96a1ed8ac147d1250da8718048a71769ce81da8e64b042f09d0c5d08281842960b040060b0dc418650c5b84154cc0060a8182b6b41786b2061e82e4dc02901824141864c8dba7a045b0321d460100a9627054bc0066e01826628060a0280182006399ac05d1ab818760b50b7066a0db019fa6ac2390ba0e80bb0e900eda75043bc1f8197f0648c4a4193b06b9cfedcd41b2306162f0fda838043f6a12010fda85804900ba9630418ef84a963a0616a592811e07af06595045fc4893b5d50a41c8dba5a053ed012e5eb2230c83108056db235d4e8101fed7f01abc06be01d1fd01aa02a800a96200497715b576f0a9743806169d0e813271802a15041c85d64b042f83214c6010fda5380549400c4187017ccb06acc1aef26427220215086010c85418042150c601754962b042d72365d681) (cond (Nat.blt j 14) 0x59f02c4ad02cd9a02d00068fc18ad062b9abc1aa17337371fb735063f44f028c584196d13e068bcfcc1a332e02f60a7060c5bf419bf06dbd28c1bab302a5d46010da7518042a1d4601008751205bac2f4025d5141754963b045c5acc32a146010b5067c0be6a16d92c10bc7e91c19270af0b15b30b200c853404c55082810a8001a340628c1aab06289a91bc819b406d901ba0069d9ec07c1ca818f247867a062c018e42eb06d72c131078069fd0c81e4cc81826728136164165068a0ad57b1863c5d400a974604bd02a5086014ea06cf0763c5f87f66320a92f63b0742960b05aadaa42d032a10e010ab0a8062d10f2a2e50e81c5da83a04812a318420a040066b01b3c06de0bb5390becb0679019e0066f0fa17b03a84b63b042a418af0019aa063882ece884d04e0df84f4fd17b076a4a87b63b0432a106010ca83180419a3465732960b05060c8281009a09ad2fb21f58ec126b268009d42a428c3f4ed0e9818a62603b02a8010bd608742180419b6c87d64b05ec40067f8186d66e061b1bd86e9bd018bc0fb062069a4ff0ad56d82a5d4e016256bb065f41b2d06da51841b39541b3f663061e402ea584106bb8184be9fb81901a3e6f00fe12c12d064a83ec19ec3b0067c09f4a4c1f01dd224fd818b4062815c01e828828432144201133066cc01d0c4810da731805eac321cc601438 (cond (Nat.blt j 15) 0x1061ddd8c1be3067958ec1a274730bf066edbbc1bb7068cf1f6e968106fc8bd08e32a7596c13f5c87d65b0615258ac14b91b40b31ad542960b054e91c0bc81a380ca8718046dea1ee56c187a543a04196f00c87340429d7a83c43800063b500639512301b90c7541804d9819aa732063b9dd03a819b80b96408042e5906012bb1fe061e05a01be806680196c063d018ac22c00a871205cea586811fd660c7da85a046844c3b6150a4109fd05a85ac18a001b942a5d520106bd51806881d50c6016af0c73108041d4c4201c7d853a0614e586c101ac9dd019aa0018bb069842c86765229763064ac5a90842c4f066accb02a590a0106d809ec186a77206ee89cc18e832d0dfa80190c841067bc1a2372f0790eb0bb063bce8449c572d17707c13d53552f2af16312d161001ae1062e1d88c32906ee0899d8019281670ae066a01b3e27132b7700639818682790a96408041aab73d16b068f42b803f728413fc13218df84932bfb62810c22ea2b113717a064f499c0065d19c8ca99c01b624664647741312b013e76e17913c13f32d134064f0187a1350019a376b06385cf41b3926c33443308abc4f45e05804e0073c06ce09acccd0c8aa1dc83d800a7066841b3726a32206ec41933063ec18e7062f42c82ce16a58e814bc067d83843883ac19ec2b50b4c8da75a0448d2a43882ae0e9d0681 0x15ad4e306a8d4fcdb8900a87550402a6144100a853604da48cc1f1ae178819fa070f02a5486010a85218041bf3852960b069ee54e816c1a6a3b15aa5a83373b40626fa5976b04ac00193d064f81aef37006b8c1a5ab41c2b127068b5eb52ec1a7b067069bc1bff070ec1b31061adcdd006385a8caadf9419ad0a2064dcd141ac1b0cfd70f806f0669e1ea54e815a8618c94ca582c10fd68cd432104201001aeb73b0a97318041f4193236b06cb0ce12f81a663310f3087310805ce594a81061804b83a13c01828648990c5482c1065fceda12994e81749653a053c8d974a04006b8c1b3c064c802a1d441578701a207a0069881bf2070b80150850106ad41bfd0f9dca9659041bb6067d99f84d8af81cc197036163e6a2066c894a423b5950a414750e013b6a1d6411fcc4da83a05ffc1a6d4c006af01b352ba06ff81bc196c33d1fb3a05aa6e634e0a8310804310c420167a476001bf5067b59b50a4ca5a6400649c19ec0f006b0648019a8065c019326244a01d4428327561ea55281a7b954a04329d0e0100c874405af83210c601001ab2722333069981864065063e8035951414670b21c1bf9ed6520904c5d482810843108044850dd48681c8d973a0448dfe806fb749652a055f0484006ddc2a550e012f610006a9dbdc18f6069eda063bc18f9328066d41b716d43078878c1b282c1b7b))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x43c019a53be06dfc1c7933b176069edbc5bec5d5d8dcdc192f7fb07e7a50ea068841abd6f3071b418b9072a419cebca2097b77b51a313d13e126681d0b1374c19f50c18790611c1aed0074321057a97d81d01d90ac2a878c1e4078021d4881072c41ca20085325041c8021d4d8106ad0006cdc1bae06ec1e9c19a6071cc1b2b16f069d41e02c4cd5cf43901b797f506adc18b30613a9170731067edbb5ec4481bd4192900875440421d50e017ad0e8065f5df4321d520117a3b5071901ca0134135441adba0021cc40112d2419eb677537061bd70ca7548044283415320a04dd84b0d901aab0089c195bb01b40008753406129d4e8106506b8403210c810660693fb1b30048ea16d8ec106a981ab4063753962b041c71087531806a2dd4e8129bac02dd48c1a8b953a041c24001b24065cddd01c6013c069881942dc19b43a56e6088d02814a0a9c1d41e81ab806ad13b01a019bc4e801b95aec01d4c4010698019b200a9657043071ac1c690065315041d81ab406ac1b064066e13900070ec1967066bc21d4860130183a752960b041bfec4d973a041c443eb00874320550ec16ea8b954a0599819ea001b7206aa4bddc8c68018160675a7066c53ed2f4c61482810f2001b70065981b6e068d5ed41a770709c1c630711306f1066ec1c33661066e41aeb12f6018e92f5070e5ad5aac2a819a7 (cond (Nat.blt j 18) 0x127c7b5171069ac329502013a93277e6cafe98a0499019e7062c5185acd3c43bb136d4e8100fdc1c57fd2edec48ec1a3d0f81f40019f31c3f81a10ec1cab063a10f5ec8192243c06688ecc1c78137068d0187c0709d4e15c0ca001d4c481067f50f4ca0f7af2b10ea0a854080436a152017bf23a06787b61d4a4172ec4d873a040067b43e01890d41ca5063890ddeb018fc065f0bb10d8eb41c72131067c01876381c2153256a322062f01b2a067e11e0c8cd068e8036e9c8132a00da870041b320074316043fb61e010c741080457a52ad0743108071f615281431ed8532904fac0075430804be9ed2152486c1066cc03b343f42546242c0019e07e10a80eb550a01c78062d50a9dfc18ef429065bc1c6506d94306ca41b2706c94990bf87801a33068b41a292f043e4a706bad184f8c18e942b13922ecad975a040066f81be60e94d0981c76062cd0a1df418ed00986330418660096424041cb90ad0075421041c6006d80ff91221ea58e8187b963a05d0da875804eec8d001d4c4c122176e0054316047ec1c6323a3b1061bc1a29224a5b863a040066d090658c2fcff0ff9dcc018c80c106388ac8ff0dcc1c380f7066b0183c3ab07c5be47a87a964a0400c8400177e3fc768067e821d0420106685a1b06650afc8db74a07235d528106dcbb5d4ca41001b3d06ed81bb4066b1eb42dc1b31 0x11c1be217f101c0fcd2b41b283fb3ba0d4885181a2c6ec081930062e14c94a01b3a072a8f4ac06dc1aa104b04796be06df80068ec1b27067a4fe8606f845f8ee4036ea08106388da14808e15f83fb69e0106d0feda4804036e9081068b52810a12c51bccd4cd00070fc1a35179068e018be1600aa0097627051f01cb93f40678c1e41d31125681ce800975240401d5094106eac1c640688c1c5015347b47c367074adfc41a3d4790c7521804196036742375a963a045ac1b41a7d06db49e9fb4db81a831d0c60147a06a43506b001c36068bcc501ce206e9c1d21062dc28c1cb33419bd5b53ee1722a947d0648c18ab5254fd4fb06cb41c7d06df7a548424147e341b62066da58f54ac100feb5504d06ee8dc92d0e0cb864804e86b952a041afe141a342f90609a1ee54a8133a0cb87380432e1d2013be4a3013b002a1d4c10e833206cc4183d241aa7001a240783e3241cb706df019f406c8018ac072a032e59201066c56a4cd82d8ae01e8cb81d2a3f3fe52109053a01e802594901067f41eb65bf96c1cb9fe5b041b2b06eb402ea54c173a952a04ca81a7f7fb0019fa067ec1c019aa3bb0728118c498da018a2069a81ba013f067d01a28068f018a4072cc18f04644657ba064a8f2487b22a96261f02680643b3265062e8fd840ca543805bd4eac19eb06a85fac9ec3150c2012a20018bb)) (cond (Nat.blt j 20) 0x153b2e10688d0d12f06073bc5074e419a3069ac1ab5063f616e5928108ce11dd5e01f0039e06fe46d8fc5a073dd4e51d07203074dc19a13a2063ed08c1a21069a51e41e4183f46dcadb85a051d81c2a060a81930001a70063f4c701bf71b43ef60519a6c1a67063e41d7e06ecc44b8073d53810854dd2b91b4ca91cc197f2f5007654004182e3332b332a5742f5854932b041a29001a6d641bf41b15d806ec17817901bb6075ec93ec543fb6960100dba52041a62070f81d3806ce81b387bc23413d062e01b7c065e2952d8ec146708c915cc3c47d41875001c733f81ad06980206080cb4c915b85e00106b01a3f46b00875420418720ca854804006991106fb06a4f90d3d03b200dba62041a3b063b41c37071e16a49281ce9062c418a3074c41b755e106ca41d25065c41ba1075851b0306eb41ba75bb7b712b56513da4b953a051a5ee00071b018eb5a71c8062bc1b730748c1d3f0739daa4fc418a1381be91a63e128c341a39070d598455a91f40b81696ad064cea2d9528133000a8436052d50e1fec4d8d932b595281001bef071c818e75a30c40738c18ab06dbc1cff074ece845b41d2b06c8da94a06f94688ef461c1cc1a354700065427044c01d3653e1364a42f837443d7ac7fa13936136a00806f8c6805071187075c81bb706ed4182d63b5eb07a4a806ae5fe40063905cc1d3a (cond (Nat.blt j 21) 0x101927a0ca7418055dc6d01ab106cec19217b7875b93b041bf46b032587ca53a0594e486c117e3418a23803925002a5808106ff81bb266c6be070b0025881c1009210504025881412a816456f66506aa41b3306bf418f97af7a706ec4484024c80c13ae1300d965480401d4c8416a6009650505b8c3294c2010065305045cdd2994e81061d821d0c60100706dc80181c3300dc963040101c7900306a88036a58c1001c3206a841c744b3064987941b41a78070a01a90802d81a5d072f52075981d640679019ae075f8600a865404ce96a47ec4a18b418ab56718ac01bbb075bc32a08601074901a20062f88c5aa0ac84a18f8698db03f04a41d787ee7f413300975210402a54941074bc4c04a81ce72287ee001c2d07298d074fc1d794ae066fc1a01c231e03fb064452548075a50ac1b697e1729060cc19fd1cd8055b35bd7e7106b47d889aa1f592c163822d518420a047ec0070a81ca3141941c201bd38f490a0183010cf56e9f996c01d667260ca5108041b65067e49074ec1d75501a6f4aa0628d3e87b91b52f5b849b145d08281001c270728073c242547a3ad074e41d734a8066e46e81a6d57b4341a5473001922069d4e1c1cf0181d3a06691106106ff06e4fd1d069b01ab64bd073e90d41a2453c2e208cc0eb0182c1ee064c81f82dc0064841a74401801bfb1b83f3701cf9 0x400a90ac072a01f81fc2801c7c06e8802994081060a428c487b965a05bb021d4420106d95ff4007485ca74a04df4d9000a9065c81c2a068c01c7c7b8074b528d2c00329d501cadb65a0487f8066e96e01c60007510204c0ca7108041c741df98014c404106e9c7b41823002801f428428c1c41c6e6bc72e071f01c81cc1d0ad41d2747d073a57a81b6c0617c18032dd460144e4a90770610096523041db310b881a9781b801afa06e90196a060801c22068a329764ec1070e4587a653a041dc7a01e018ec001e01f9e073071dc1b41b9fcc1bc184dc41b6b1fb1e4062e47f16f41af70659c1881c3b0c1c6d1ea0095305048846fcd901900f96532905be16b036d94201001e41c724ea521d60b0612e54a81064a01af05b6c84d52b04adc6f0da4007207306f720071b8190194e5bc06cf8032a55412e12a54a814e4001bc1c81bad2a400a541504029d51c14a16b700ba5450401d504016ad062d50c402e9d1812ae0874308056adbbc1ae5070d41935754b93b04006406706806a601c3506fa5a8c32e582010ca960804032a55c100cb95305bc57517620a04329d460151a960a041b7e5aa06cb01c3c4937b83a70ed40fe1946582c100965070402544141009540504774a651a04cc41b2b1bb1a4061e46f15f41ab70649e9d6e4ec106fe9ad8cae13294e810095315046fc5f4c88329cc601))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41d251227ad079d41da64fc075a032dc860100b7421041a7b00dcb430419b01a306bf002ea40c1065c402a59481071d01c76073d99901c7c006542005486a42c15002d5094100cb540041bea4418f654842415a8ca6d95b0598803e59541070fc0372d44174db52a07b5fe5ac14dd32d4a810ed7408043b5d0e0106eec01d900017f2c7dba6a06992e42c1072c9d88a0eda64804a2fb6be56c106ec8c87da52a058a4cc8006b981c68521b90b04197930029d91c106ed03b29d20126306ed4f7e973b13a576072af29ba56c1ba6f95b058bc1c2d84ca63a07b7eea281a6db52a041ba80ed8748057e61f6d4a81327002ec2e02f81b3f0bc073e44e4bc1da41e3106ce41d624b80ca7218041d2362406e981cb60ae0ac0ab84a960a042b01ca70cb840804182a28021d09813225f906db41b33065ac4f88078076077641a456f3072ac025480c1a7b952a05d2a54a8106e9000b30b00b6074e92c1d8429c1c81cc197f070dc1a3d0659c1caf0a50a65fd06dfc2070d41b51892f570ab075071bd96c1fc1db561bd42b81bb90af060d48847fc00b3078c01e2e57261d2994a8107d002cc2b5cf81cac0a20a3074dd2b41ca60609852df802f000b00ac0af0b25f906dedcf41cab0a10a20609dffc2801c7d00d960204288b8c1d354ab641c306ea3cba037be0ba289060881b2a317c0321c4201 0x4f84f94bdceea1e994a81066ccbdc1801ef1060dcb9212a54e81075813394b018243c79c1d34c7da65a05909aa40172173060801ee6741d3e44c52a96532090418211e42e4074d5aec1c3d075b5488c81359fb769fa56c1c4da53a071369ce811c1af697a4ac1da6e92b061294868173a521a04acce9d79a1ce98ac10018e006388ac41c385e47bc009a0ea419a13fb0059859c1be96b0070c81e2a4fe7f6875a93b04606dbc1969652930b04ab505d482810058c1be53e6854a93b04196700a93250407ed005432007fa54ca417f3088f8dfc19773f1004f5ef13d1fb3a594ca411aedbfe96a071f6d9681004e04eda881c247e6072d01d3407ab01eae67c076fd806ff01bbe06ed14e99e8e8ce9c3f21d2012b837b065d4ae401d904017f8073e8a079c41cb80c87528041ee0985210905d4e14ac10788c1ceb1819f37ab4e4c4da63a0769ba56c1eda65090469c197e1ac27967c062f06cf69b94ac101ef01caa074a81db50c1901bfe06cc019e407b5c6941c626a2004c01ba966f06ecc1bf1077a1da5dac02e9d941076801bfe06206ff018a806cb819fa74a931a05946a42c1751a90b041afd0c865180432d946013a2c8fed6a041a7a0f3c8fdb6a041ce562d7e5fe921090713594e81d65e92b0407af071f41b21067b4197706595bd41cb90dcf59a5700c8742041bee003fc4801ba3) (cond (Nat.blt j 25) 0x478c7841a41f3c061b81f360799d6f449dca81cac2f7576ca5d92b043076acafc1867061dd6911c81ba785db64a05bc80071847801981f392f406aa402ea4cc107c754a63b051b94ac20768da853060ec6c581646ef001c3e1bb06ee8381506a42c1072bd0f068418352bd2096ed2801b81bb1b906a91eb01d7006107cd01bb8078fd6d41e2172207290186607cb028c181be81df0072881c6e0fc341d78075da1d698ec13aa85ca63a061729ce812ec2c02150c41206641960065883b6106010728dfac5ccfcbe58c8241632b90b05b96136d8e81001bbd06eac02588041064a05b41c7e16e7e6001821401c7d06ea41927006bc1bac078cd6a41df5060e922e31a3186896d82101d741743c182806ee81cea067d002ab1019e585cb74a04c2c0630067a4ab0695f84186d071e402a843d0678819e62882401aa076b4182706e9c1e2e5a4077c018351306bb00dcb630436d946010db654805946482c106ec46075ac182b5ae85cb64a050dc19e00cb743805d06e42c12a000541020419b9002fe1329ce81ca6d92b05fc0192a071b0017c7fb53387db65a0448dab8017917a06995db41d310065327041ef46e20719018263e70792f9066d81c662fa060e81d645d2530060a05947ac1d387f81210606ac005dc5e85e002a59581070d1b801c62060901eea07bb1ae81c3a06ff01bf25786b8 (cond (Nat.blt j 26) 0x5fe81dbe061f81ac18b407888014840c107ab18881fbc0763108041f6e0ac766078f01cee072e85a0188cec5f06062fa1f298e81008743404bed0dcc8281077b4010c40010e04bd068e8c8c1974066a81c740a5008881b2f5c1cbd061950d01ea65fc062b4dac4077a47ecdfc1861074941cbb066c500a40ca654806172992810754b02fd062d401ff368076b01ea35f9062a81a3a007431704e881fc1bc01fd1fa764073981ea15f7062a01dec36917f17a14e84de81a38001b291f91fc42e763073941ea05f60629d107ab03881cb70a306fe41ae57ed076c418712c1eed18da05f8329d4e01077801da80c1ce837800ca74204182f061ac1a35063f41ce51e137e07dccdf49a85182fdcac01f90ca65380436594e0107bd81bf4060d85907bc1cfa1f0141e419a6360362652b90b07e59482410db653805c94006ff81bec063065c81a6033c001c731f206aedf8c1da706fbc3d6146a42c1423079d57ad72e20087412050c46e4361d060172e060b81a74072d81cf2072a03b614601649301bf906f9de065b420629c18a92e82f83376b9001afa1e7071b47b47a8ffc182c072981ab6075b81b74734072d81e715e7061e01d90860100964210402a5094107dc01da70768c014c408175a943a045a50c6482c1207801db0062a00077cc1aaf0759c1b6d00dc933061d724ec10670768401e0 0x5ebded428c1efe073c41ce766d7ad381d2987a654a0418b03cb12b401e34063c81c2a070d31f6d928177f5fa1302528c0214410100c8756053b52a49c85d94b04021d40c1c75d94b059bd3dc01d44001425062b46dc1a292ed87a521a041cb60a40019e9066cc3d84f80263078d81a62068fb23659681479009841ce17a26600739019f6eda6519046c7da64a061d2a4ec1064841e25001b6a23d23b072f41e7807207afc18ee2b4063a01db6078d81cb82b81a0062078c01fb4061e07073f81ce0072d8391df058419b0067cb72994641061d448c1a3b00a9327041eaa074a85b81f7a063f81e24077f03e1952a4ec10f10c865480432d95201222130070941df5131063d5cf44cc4c84d0006d908dc18e2078c1046907aed8c41b01b20134060a01cf2077b018ac6cf1b429dd81e6c073f81cea17807236b1ac0875308042073bc3061d47fc0063c0c077c01f40234078dc1b6123122e062fc1fa707ae18b81e7a13400b7521041b7800dcb53041ceb332061c49901a693af1a90cb54180469c1a6c4e354b963a04025880c10a4070e81df40af0c0062e41f7f46f0b30f6008b41af6076b81bb4070a818b8078981eb16273abc84d93b045a81e6116d0671a10c1ce532c061ac1a631f54e6008541205a901d81dc1e1cf01e40065ec19b1071ec2b00072a81b3622943b78498d073901af2))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x46079d41971064cc19a1073bc1c75075f41c018cac9f850a58f05cbfa50ca4100e9545045e4181ad1d064fd9bc85240c875380539c1ae40658838d3941cfa007431004006ed81d2907d8c1938701934078882f81b018ac061e002ea4c4116606dcc1ba307f941aa706a946ed08c19f3a64b32b04029944014fe06aae1d6992c1077817a59a018ec001bb127e2a407491f8c19335c2e42e82ed38c18e1d6a52c16660c1e6a066062985841b7e654932b04ff41de106a9c027e27f2a107484181f80dc1fa01da2064b01e7a065901926065d01c68075c018d62a57b43fc62f524165063a3fa550a4116d51aa10fd0ccc9c1cef0698d0d003299501073c148c4841a2c001cff07a849f0192d44db41b670e00610799419230718debc3d93281d350749cc3446331376610c84218041e3a064c0207df0e063e8d001e7f27a073f49e5f8c1d6506d942f9f0798c193b06484dac1c617ad0f4201d25c8db64a04fe8193e075a81b2c2ff3f6071e01926079d25950c641f95432904d7e41b6062c86e01df80ed8438046c6136d4a81001cf7079e49d0192524d941e6907fb4806cfc2e19078f41939063ec1c3b07595e9c18af0ee2ca87cb64a041d2c00b6545041cfd00c875205d72d9281c8db65a058998d19e419240c8543804006df09b09b41cef26f063e81e680680798818fe0c7421804cf41f63 (cond (Nat.blt j 29) 0x41da0073e857e24ff008432104d065aced949c0214c40143596531090449449849c182b00bd8197e6a8064d81cbe07d060a81fc02f8066ec1de7064c41f3307384dbc197dc7d964a042b01cbc072f81828071a0182cc7db84a0419774f83366fe5a837d075941ab90786774b6cafe96a071f550e811eed54e92b04000c874104d8c1d50e148681064b53c802ec0a0baa16e4ec107aa5a9002ea14c1064801ba407ad01eb207ab818f0a84b93b04e3c1ca34f6182865008652305d21486812cacc19671ad2701776e507a37f67c7fb1ae076ac1d6d3331abda8e95b071f6a128143d3a1064dd3d40079985b4cec8060eb21b656c1381e37340218c841064a81934245076c0006fc4282307ea83e4032151010c85218055b92f8198283d0a0ec1e67063fcfd019314e41c1ea974ca83a0418e4748653a041dab00b9535040254c9c118cc85060c41923c7db86a040072950e194a8172b0ca8648041feca86b95b04006f94ad8ae01d3307bcc3b41f3c0658dfe5ac8282b07c3a70659c1acb0636c1d65074ec1d316b77f75491bc66dc7d965a041d720cb8758054b8c00c75460418f82712bf06bbb17699281eda62090590a4c2c10ea068e41cb7074841d6b874b93b048079e09e01cf2064893b402ad2ae2b0074c0032a1441481d287ee7f06ae074c8193a0a088193e007421604184df41fa37f5 0x41de22e9f2d92810759c9e0186b060f09ec19ab3e4738521a05fe4a8818b4276001f6b365363067b4d1e00f4077c43b8185e0da843806a36d96810f30a18c18a900a875604036a154100da75105fe81828074881fa0065d99f418c287707cf01dcb501d6006fd01bf834e2ed072b18077a29f259281a7c843a0418330c1eb64c1ee07f127aed7f95b0418ab27126d00196ca86d95b041b6b748652a04183e1684a800cdcce4cf1549fcc1821067fc1e2b074941f79070a8c965a04e063d00259514187b964a042836281bee06fd0186a071b036e192010db84380436e1ce0100ba6530612d94a81160069ec02e188c106d8002a1958147d060cdcce9f2d0e81076d80330241f6d0658c1db30769da7311438c1ea5067f402194841075901f2000ca41f6b06584187166838286207c9c1cf3068841af1060fc1d7f0769403654941ca8d95b04032832b07cb819b0073d01f6800a864406a32d92816b872a1a1073b81da0060e80070d4c88c944f44f82863071076cd9892e432a1d2010ca873804032a1c8100ca87405c9002ea1541a85b94b04193559ae0021d48c106be81fe7076a96c428350a180196807be81e7a50021d4c4107fb41eb5752073a419a5067064b4286f06cb4c883079fc196a2d94a815216ae064f028c19f20a5373061d000739c194192b0a1b402148581072f16b42876306)) (cond (Nat.blt j 31) 0x10a90718418f307fb419e36ea0b00a3902923720543901c650db8748050a01cf80a4079c8286d00a8742041e7b06a0a1901c77541f630a1d81dc1a250e107da56076ac36a1d20107e981cd7401a01a2a07bba93194e81181fe1079ccbb4032e1081081f2a060ecb9018f62ed00e941da70a3063b4f00a874405ff83aa1d20107f9419bb6e20a80be1b33a9263062fdffca06aec1da100e9c1da406398037219412a4a4c873a041e70067e01f2ec7db63a044063bf1f6d4e8100b5325041abf2bb077cc1f21100060c7e54c424107bfc5eb19764ac106ae81d78001c39062be92d94e8132300df0ddc1f7f075062fd80a0c81fb90649c18b90b034188907d8c1f3f065fc7078fc1e21077cc032e9c01071901c30071d0cfe9dae4ec10ea00dcb83041f3607cb88a7cb86a041e21067be93218e810b20b8067d0bf449c18a80372a14e4106a07cc01d2c00dd0283a06d07ec418ff062c419a7074cca067d5f9002e1d14100cb870041dfb081de977306707b9c1da706407d8c036c06a062d1aac032a14c100dc853040361d44107eac19a106e0a2881f670a2075ac1c23072dc0372e041062077ca9f2e1281060f8186c07d7fc2a53418b727d27900d981f6e064061074a819f007ea0197e062b9a941ac287f07b881f6407f0608901e30f7077d03c44074c01a3e076e81b2e076f1f060063a01df0 (cond (Nat.blt j 32) 0x12bf53a852a0402a54d8107dd841364670a5a8297d525079a857f40a86538041c2b0a2fc1fa70a5941f277ec3364eb07c941e7507acc1fb907ecc607afc1829216f41965d86e95b044d57069a0044fa828783f0401e6747128292607fa41f6f2ba0ca852805fc01f640a5e41c280a2f01fa40a5881f247e93330a5dd3a1f9d0cc28ec07f801e7207ac002550d411c1fb507ebdd2a14e81067c313654e8107ae41823078869ee14a815b633406af11411af2e3f96c1064cd1972bf6e281071c003e20a1c0828fa11a4026195c10a3f41fe007d98ac41fb806ba9591d2a14a811790f0c7d954a041ab8077e8008f84192b003079e00082870003100081ced1f500296f0a4f8292800ef8ee42dc1ffb0648419f16f807a0be0a1d028f207edc18c18b3445079fc1e357bf0b37b806907ccdfd419bf0b0ca8fe5b056a01f7207eb81f3c06b810f41df207dfb61b94ac106ab713618e8100ed41fe70b307fdc19ed063f5bd02e828ee7c18af06fd4292d72a0ee0a0076dc1c6b071bcc4330748c037254c10ae079f050096533061ee54e81a4c953a04182e07de418a253906ae478478878c18e700ec1a0ae07fc83a41c6a1c1db2067a018f86ef0b50a3a418aa06fc179c2928007521604292507a009653704407dd8187f06ad92a41a26060ac01d8c4014e2535f963109042e06f018e21be001fb33ab 0x400a28c9bc00bf00ca854040074b002e61481001cfc00a97520400b600a87520400b700a86550400a3f42bc00a1dcdd80073d002a5d081002b83900075f4029d9101001d7b00a76400400ac00a85440400aa00a8542040075d51e800a1d0a8c007b9caa000a200a87320400a300a85340400a2060c00075b4186e0028128c007af8bf00437009632104007af002ea44c1001d97c8007a5a9001e401508401001eb6338010b889804331295b007bc81dfc145f4307bb1618031d5101071bd290042e073061a41a60069c01df80a0a87903fa5960132a13b06fcc1ab10639c006f07112507bb81df80f6060dc1df67e60a29c64ba0ca0c7543805107b9c1a3d069b428271e132813906fc41aaf06394006f069d802e151410542108041aac325063881bee001b0c00fca7404c75a863a043f1d4e017eac7db85a041a6f0109419c1941e7c060981e7e00dca81041ded29bb8283d0fed858043fb61a015ed46b00db86204036e14810fca758041a3a75a864a069f6596810a8654805efc182406995ecc03f50a28da3fb6dd079c81e7e0a5c8293147c07de81f3007fd1fcd50a69429a32e57f5070d14b483428e825ff01fb007df8a304f91bc186c079b07077901aa006bf95e161aec7d864a046bca863d92b04196ecbfed8a0432e18e0100b86530403f53ef0a1f54541f740a4ac1fee0a5f51d8f)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x1076d8572507ed8d941cf43e7001fbb49b845a81c270a0cc1b7d07cb41fe71c5af1f618e810af5b50c74308041ba1076cc286507fec3f859420a8fcd8859c1f796ad722074841cf107eccf9000086545049c7d865a04013a07ed4c0a2cdaec1f2716407f87b6194a41d86e92b045844a81e755b3a7b864a041ff407f884f82b04448881963e965429057e1be429b2076ac1cfdcbfe98a050cc012b127075d56a801775f4014d8192e005cc1a60014d01a6f014cc1934014c85c2ea365ac1014c01a6d014bc1929014b81a6d014b41ab4014b01933014ac9d40527065f0052647d014a31765928101485d725928101484193c0148f13658e81004fea1ae4ec1013f019bd013ecbbc013d131004e81b29004e41b38004ec1b3f004dc1b68004e10ea14a81004dc1be5004d81bf2004d192a14681004cfb6190a41004b5ef4012c1e9004b83aa15201004b15f4012b526001d6b6a800498196c013a12ec01270ca853804007599be8007595db00120066e00122061e400fe67200481ae800fc064d00077adef000fd7f8003e41934003ec1961001f3a723003e57e400fa0ca42180400f8065ec00f7268003d819a6003d431508601003cc192e003c81873001dbc07641080400a2c00372e1c10028ae00dcb850400a2b04c400e51a500390032a1c010038c02ea1dc10028a62fb0038002ea18c1 (cond (Nat.blt j 35) 0x10a2b028a007ed81ee606ed01de0066ac1bd7f81dc1e03f2d520100ca54404186f069064941a6c07081be57b01fd0c17affa58ca41dae965a040141ff5201f3d0b006c070fc286b0074323041bee1a30a0f8283c066d0192a564077f01bac076e01a21064859f41bfc06ec81d17a019a55e71a207bd81fb4628720fe9652905bd369fa5ac142b004070ec28670a09c20a0e41927077e41ba9076d418a6063f8183906fe400c1f380b80087547041f6107fbc282506a0a3d41ba95f31ea0650a6c41eb70628419f3062918817fc1de9069c04001f6007fc01a81fee7e3243c01a41942a2d0a3d028741280a3b04e01ba8069dc1a7607ec32b6e1e81076cc1de70a6bc1eaf068dc1eb55ed081a6e069b17f419f1001fec0670a1c81db20a3c81eb806107ea003729cc10a084287b0a0956a9c5a97ef081d37073d41b4187e001fea0650a3c02a7e07fa01fa60a0801fe446dca7d92b075dba4ac153a721a041b2b061e8006fd01f3807fc81ffc202942c02a43c4280ad8021950010a889d073062cc1d75075f57d54ac606ccc18a10a98c1faf07cd588c1f2b5b7328da8e96b0431d4c6010c75108041c26518320a04292107276e002e9206ec1bd406e50a50a8b05b81c2b0a0dc1ba107cc42aad07efc1feb5859050a8fc1bbfed8632904d16e0a1a8282000c7434056e0516998431090419b3 0x10041252079028350a1ac2961076dc3a81cb3072df72a4c2411a50fd0a3d02ac29320a86418047841e25076fc1dfb0b50b90638d69418af0029700aaa050a1e980a69029b60a0f82b3f0acf4282c07eb05f8d262c76d93b071d764ec10a1c828b2754a93b041df776e0140a5e0297e0a6c828300aa0a0b8283a0a1e02a7729d0e410a4cc3e448c1be70610a7bc1ef5669243062f06062f92d31d364ac1075c0282600282b12d0a20a4a4298293106f95f07bb429ed44297d0a2c41ee507bdc29750a5dc29af0a1d41f693ca2c9066a01b81d75cad865a0419e5cafed7a058f41892b000a0a028723829720a30a4b81be27029ea07bc19904072983d028ae0a5e829ac0a0f81df0062dd9a818b8062eb15364ec1075ac0364c9410a08000a00a4ac1ca307fa41febca7d93b04293800282307e0a4a41fbf0a2d44069dd907bbc1e17dd7d818272429750a2a41ebd12507a0a4841bbd5c1ee51428710740a3a4296d0a69c286d1c29d8c60154a763a05a07fd4287d065952919d81aa6061e01fc00a081607b0a4981eec0755f45f30609060a5c828a607ae84881dc28fe06ee9407b8832e196010a1b41c028350619c28690a5a429e107b9d8ec29a30acd0010c4081062b81de607cf3135d8e8100a763405506a991fc1d64001ffb0a1942ae9381f632c1c690054323041c2a0a1d81bfc181d42920)) (cond (Nat.blt j 37) 0x1001bc2b7e06c446d82b317028b10a6cc29b90a1a428b3067b41c215bb068a4283906394490381ef42967ed86209042a6f2376a40a0c0283a069a96e01c6200f681b429b10a6dc2b7c1f60ada44e028670a1cc28b10a4bc28e912917c081f69070ac40bc33406a5230a8a41f3b070a42d02a6e2366a30a0bc28396f15b707eac29315e83828bd3401f40086542042f0490013f5c699bb428e6306c42b2c06a0a6b829b40a7a07cc28640a19828700a2b81f66dc86529042e13fc1c253ec00ca866044076a0283c751b71d364ec16a3075d428b7068856b99d72bfb5a810a69938c1fa44e54e4007b8286b0a3841f610b44fb07084fa01c2332c0a8842b121a16e81c6b02b270650a6a429e30a0fc28a963f1ef00d864205a803fb59201082837067bd1a02c41d710ae0a2cd3816a938829a34e107e8400a29818829a61eb0a1a028be07080ca429fe0a90a98d9e08ac2b3e12d07cc03f85c4f17e6e5106a42b2407de81da4076981d3c5ac3bf0a2ca9ee14e8198531090569c29240a6801f7e00c0a8a0287f0a2847a028650a5dc29750065321041eb21c40ac809a01bb20e10a2b83074e19e420a48028ba1e6202941ffc6e213367a075f87a00282a260a1f4297507ac430abfc1bb100db870059ddc0a6a0688287e2660a1e080a5c82fc2aac0a1881ef0077f819a37751c2841ffa0ee063944 (cond (Nat.blt j 38) 0x41805a028e61250029ff72c07fd5ac41c67072a41e7117b063f018fd0121ad12200cb867042a6d06cec036e19c107ae01f7407cf81f2a07ed01ae10a6c01e6ea5c864a0429e70a3841fe312454d863a069ee18e81063d97dc18f70021e90022c1fb50070a6b801879c0187c40187d80181e7c00507ae40101ef000307fc400828220028b10a10a7fc29ed0631e8541f35385d85071ec40a8ec2f83064ac1d717619281075077802874001fc29eb4c1f330a2941843071e43ae196010a8e02ec38c1e81fb40ed2c28e20a788794790fa028bc071d93b429fc1c31f00a3b828a86b66ba0e966a076b01d784fb4b3001f429e70a1dc70828ed304943b81e2b136001a456ff1e807c0a7a1007cc1e1e30acf829e00a79829fa2250ade059c28a20a38019fa0f65e3070d29ee19681068d43941afa0a6ed9b82a7606ccc7e41c67071e44d313614e817e86a8d85e92b053d80681e029e41bf1be30f8828b6071c019428ba43e078c828b4070a80101dc29e30a1c419be062f9d5218ec154a863a044a43980586ec2b361ba0740a6f829e00a1b8287a1828e40a2c05cc69c5f41801efa0aaa438c036e9d0161ab840b074a863a0438c4ac5de615042417aa064e1e8019f7001c029ba0828e00f70adfc1b428ac1790aa9510a6f121b71b670407c9029b40a1d828b40b52397a90a80a0c9bd01cae 0x108f881cb8071a031b50a8b0193b062073b818001e3070ec1fa5078e41841b76001ca6072d819681b70019819c1b81c01c4182a0a4ac7846e029b33ce342af416500cb7560518c6073ea15324ec107e85d5364ec11740a8d029241a23bc164072881cb2071886cc2a26065901ce845a0a79818b313f00da7560429332ec0738c29fb06ba52f12f41ba1a7db63a04006b06a1c1ee91752210a4f46ec2a37764072fc30a28533829b7086c06b0c07aa41af5006e8282c072b81b6d3b86e7070c81e7a0a2f01b6e006e571aa7e906db01cad874d92b043d81eb83b66e500dc8760428f906dac1fed079dc6eb21b64ac16000e16bf07de428310a8c400641bf13406db829ba07ea01fe80a1e06a4193a0018c6cc29a5064a835504201065b490a6b831bd1bb1320a9f81b6c1380a6e01eea07e981f3c07f9a9721d2810a1d41af20a7841e7f0a7e428f307fd44d8d558ac192a064ac07c6c050a8b02ba80a0b1ae81cba086841e6c3310c1c6c280782a2b0a0adae4d0a0841ce50a1d45d029bd862b90b044c829b6a5cb74a044b828ef011481f702480b80a3b81cb6ca6d93b0429ed0196971f00a4b06a819b2a62b90b041f6f0719480c21c1f6d07dac2d4e9c1cb3070b429f1002b340a88829f00a0901cb26b20171a726407ad430a88c5072fc5e1ede972d9281071e828e80e400a07d9e95324ec1))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x11f41ac0a58c9cc8f46ac1b7506ef81d3f3730022a6002c42d02e570ac9029752362640a5944125075c419310aa948a828a10a2941d6106fb4afc8eb176d92811e046a0a7d01ee200c75120400b60b40ac0b550297223f0adac2b210a4f829a62a32211fd0a7e08a81a25069f4186f008542104283d07487e6150a411bd06ef836e196010db8538041c382b06e51bc4a50abd819f90ed7418041cfb0a6eca074ed50ee46c11b60a9e84b5d36e0e81831b90b0450bd0f60ca8658041d27ca8d93b0419b50a8da0cae42c10029c2a42a86b45ec2a60062dc18b81b5062e93e53e81bbe74db63a0400a70a5e08e42b6f0abcc2930007543405da018690b0f019a9861b90b042061a81ef6165069062ac29fe177001eb753a861a046b000a00a30a794606a8468c1ce50a9b47c81d2b0a1ad0cc1bb722400db654050e8cf036d506010a4ec292900ca752041d2a4325fd00ba755047cdca41ce9001f879429e01ee289682b2107bf05c8032dd481107c41b7b067b01ce9a7db85a04369d0601001bc1e9d5324ec175ca74a045d81ce60a9900329d5c11ea073fc283f06206eac7e000761f11ef4c1ba016c068f41f3c427001d4794182e1428a30a1c499421f01ee165482ab106dfc5ac193c07bf41fb907dbc1ff9541b260a7d42a2d0a49c1eb30a0a45a81841a4193e63f064fc00711e40a6d90 (cond (Nat.blt j 41) 0x5d32e0e81165076882aae5270770a9a01e996a0c681a65b93b0418260abe029f4277851b90b048c400fd0f51200ff2a1d324ec10a6ac021d0d410a5a91c4c0a9d8fbc283427f0c918a6e8a4cb63a0429e31ab003c81903e41d76c86d93b042ab307cf53982bed865b93b0400f81c4a040eda7480440ad003d03dc3d89c850a9bc2be27753e3074ac1ceb3e80ba0aabc282d067841d7127823f0a86318041d6c631b90b042aa174cb63a04dd029e201b0f02751fb1e30b08c1f2107cb48b1322e1e40a6e4297b0acf86082abd0aae41af11019fe23c07bfc1d717710aacdb800683c47e81f202aa14010c40c106eac2c2107cac8b09cc785127e390e828b31780b1b5dbc8f01d2b0759d5061dc8e400ef0ec0f0182bb1731a4cb53a04dcc9cc1c3d0160ea0ed0ee1f607bf089c6fc29b40aebc89872701be3a906e42c10eda4180480aac9cb47c44075a88d54c6e42c136fa4db53a041c380039910e80e91f107bdca8c887fb6a1a410eda548047a82a7d0aa8dfad4d94dc1bfba5db63a040343907b42bf507bfc88099c6d41ef3142077ac28a70b1848a9d8c8c01cff2568c03039038038c9986d07b02c360cb8218041ef127b23100b84210428602721fb1b30a5a832e1520122326e2221e550c4241060b90c6e42c187b954a0614ae42c13b073a2280a9ac2c39738652a0400c78c1ee9 0x10a2fcac42b39a4b852a07e6148241005881c02aba32526b102b2854a88a8c2c29081c6c073c980a6c81bfc0058030ac9d40a4b41bc2ab932426a2bc42d12407ec41bfb06ba01c64077972b6e12813f80a7a001390a713f06d0aadcc889a0928b5d3401a428630c9a418036a1920160013a1370a513d13c541ac2ab53202661c8251382b019d2c01a3c0afd05f82aa10b3d947ff0a6cc5b4ac836e14a016290aaf8292e07dd099cadc2a83e050a3e82a3c0a8dbfb5d8a41a76c92b042afa1c29e275db83a0550ac53c241d750a8ac01351320a0137138401982ab02fb26100a8432050c6a42c1005431404918291f4a8068d02bec1760a9e428c28f30abd4ac03c4c1652aa0a49c1f6d2600a0e42ab50aac4f851f029bd0ade42a23443b5d520145d76a0e815360a6369b6e168164a831a059a40130782aa82a70adb01c3a226fed86290428730a0a428330a58d8c02ae7067e429fd0a38c9dc7c028bd0aaec012e702aa60a3c06d58070e028720a2f02962276067e0012d0abdc9b401d50c410afcc9afe610ca410af801c35069cc36e15201004a41c04a170aa842ce22b007f84a9020abcc3c81bef2353360769d7d83b09c82aab06fdc1d6733b001bc4a03f84941c049c1fe02a3075d0980984abd20a0b3b6be62c12038c2a270a88e9f6e1a813b246d3c29ae0a7d08b41ef2b6e1a81)) (cond (Nat.blt j 43) 0x14f4c7da86a041dea0acb9ba01c3f00f9855041cf90a5a7db52a042cc00c6a06a50d49f81e230779c2a6f0acad0d9b941c3c86cb52a041cf632c001981c76060322081fe50a5f41dbb0609400650ee1a21a67c2b6c078b81c75282a2e0a8902bf147f2f4101fb407ee8ba11cc1fe67330a3c83460a7b654a041d270018c22e574bd03077a01ca847207ed0017f0620eb1a31c2a2b2e40ada4296f711bc1e2b071c8aadff91d028b932453243d0a8bcbcc029d0d81072901de6072981ff606a851c01f640a5d0297e13d0ceaa9f21968107f841c65005fc680b841de4076f82b226bc070cc1ceeb86f95b05abfb7ee1e816b200af960832ed063f41de122b003902af407ea89b4ad40685dc5e85ec5e438c2b610a59d44670788c2c710aa8c1c6a2a37f646c00b862505391d0a2c002e989c1cadb64a069f6d92812e30ca4308041fea821b90b06886e42c1281b83b690e010eda75804bedd52886c10b09850abcc1daf379654b91b041fb06ed23d7faca8d92b0552a08681005b05b5aa41c20a4db52a041cba002cc2c80150c4410aedc28ae073e81fa407e981d362a400f9757042bfe06ff02d82aeb2ab0a38c1fa93710071680b00af0acb82934070dc2a762bf0ae90282007f981c720aaf828ac681fa207e98037218c12a12a80aff028eb0b42b72a9a7c864a041fa60a7b85ef2b619281 (cond (Nat.blt j 44) 0x100806f32932e0e810060b2d001c1b02f001cd074ac020cac0202a770070aad001c412d0063a40053210052ba0071310a08c01c1b40184bc1ff50050acf00102b3d0030aef80082cf3006ec6dc6fc284788784ba8d375301cec33d1dd0ea46c107a947c29d324ec12e70e253323d0aef82a680a9b01abf3350e50b1dd2b05f02f01fa007fd82abc5e30a6f0bac0214c9c15266ac0aab42b610bc522077ec02e0c9410700aac01a992a08681001ec6f04906d561bb181ce63371cb902ba6061e46941ea2078f81f6207dc8fa432a18e010aab42c7c00ba7450429b60610aa802a7606c63f754a91b050ea086810640aed0282c0b3c41879077d01ff85bb01108da02c7e36a37a2e00a10a2ec2b42ba1006d83f901b20b3882aa60ccb42bf20a0d01ce00a80b08c28fa0a2c029b40700aec82b3607fc02b6e2f00a5a803e5d5414620a9ecaa818b86fc1bb7210a4bc1c680acdc00c2006bc72e1060b91fc01b01b10fa1b230cb4ddc1ff406316e0b4b82c35078b128c5d4a9828e806cd0ccc1abd1420779919109c9802a3e07dc02a780a6b90fc5b400f92c6c4ae42a18c2010acc01fea2a52eb0a9da1f2d968143c0b30a8ec5a81ff50a6f400f60a9f82a705b8077802a7c07fa19d818b1060841de6006a86b06b4ca02a7d2b50aab42aa92e93b5076fd0dccf02d230aea42b65156ddbd02a7b 0x400833b90030670ae1660032330768400d04b400306e5c1ce400222f06d76c0020aec4011e3c2a018418072c8b02daa4b3073e129a9f2d9681653b91b040088ac2a27002581f660030e80668c00cea400cfa001060a0226512b000d907a8c00c38c19e80020af8c0107fd37ef00348bf00091078e80096061f4009d0a0a8010206ca001071f906fe80107c95840102e49dc00c2e018b60061f4072060e401960a0ac0202c61))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v667 : CC8.value h 667 = h 2 9 11 := CC8.value_turn h 2 9 11
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v667, v838]
      cases h 2 9 11 <;> cases h 3 4 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v667]
      cases h 2 9 11 <;> decide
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
