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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,true)],[(294,true)],[(667,false),(838,false)],[(667,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400a300edb8504030032ea18100a00cba840400b400ca98404007b00edb7704010032e9d8100000017c100cba7404007400edb650400b900db9670400b700db9650400b500db9630405403a6194101300d98610404402e6184100f00a98610403c02a5d841002e802e1d8c1002e002e1d841002d802a1d941002d002a1d8c1002c802a1d841002c01d00261d941002b81c80261d8c101400edb5504006900a985604006700a985204006a009875704006800987550400a900c76540400a700a76540400a500976500400a30087650040000007f0403b6d14100198036e514101400a98420405c0261d1c1015009874504006f008764704006d008764504006b0087643040070007654604006e007654404006c0076542040000003f0402a60c810040098737040000001f040261ccc10018801d94d810018001d94d0101e00765320407c400db92504074000023c100db92304068032e48c101800b98260405802e6090101400b97260404802e5c90101000b96240403802e5884100000003c100876230402402e5498100700b9524040000002f0401d9490100000033c100b94240402002588501006006521604010019484c10000002bc1006421304048024c8501010006321404038014c850100c005321204028014c8401008004321404018010c84810040043210040000009f0400c84081 0x45a032ea16010059832e9d6010059032e99601008d832dd9601008d0329d9601008c82e9d9601003fc3fb71201004e83f2e9201004e032ea1201004d832e9d201004d032e99201004c832e952010089029d95201004b83f2e8e01004b032ea0e01004a832e9ce01004a032e94e01006c82a614e01007e031d94e01007d829d94e010048032e90e01007c81d950e01007c029d94a01007b81d950a01003e032e9c601003d832e94601007a031d946010079829d94601007901d950601003b832e8c601005e02a60c601006f81d94c601007a02a588601007982e188601007902a1886010078831d886010078029d88601006c81d948601007bc2a4c8601007b42a0c8601007ac31cc8601007a429cc86010079c21cc860100794298c86010078c258c860100784218c8601006fc1d8c8601006f4294c8601006ec214c8601006e41d4c8601006dc310c8601006d4290c8601006cc210c8601006c41d0c8601006bc190c8601006b4150c8601001e032e9c201005a829d94201005a01d950201005981d94c201005901d948201005881d944201005b025884201005a81d884201005ec14c84201005e410c8420100700fedc40401003f72c410021400b4000004f0403b72d01002c403b72c41002bc03b6e8c101800fcba40400f20ab00edb950400f00a900edb930400ee00dba9104040032ea581) (cond (Nat.blt j 3) 0x4023ddcb95290402eeedb8529040239dcb85290402eaedb752904023eed97529040322e9875290402e4edb6529040238ed965290402a9f9865290402a7e9865290403232bcedb94290400effda94290400ededa94290400eceba9429040221dcb8429040228ed974290402ece9874290402aeedb64290401f9dcb6429040220ed96429040271f98642904026fe9864290402fc2e098764290401f8ed954290402bc987542904026798654290402e3fdb93290402e127aedb93290400adeda93290400aceba9329040274edb83290401bfdcb83290401e6ed973290402aae98732904026cedb63290401b7dcb63290401beed9632904022fe9863290402bc2a098763290401b8ed9532904027c987532904022798653290401b2ed94329040276987432904022198643290402ae272987641904006aeba9319040232edb63190401a6ed9631904026a98753190401a2ed943190402ac27122aedb921904017eed963090402a826d226edb9209040224edb620904016fdcb620904027823c98762090401feedb4209040172ed96109040170ed9310904023cfdb210904023a1f6edb21090401620fedca80401600fedc8804017b0fcba880402250fca9880400859802221760cba9880401370fedc780401720fcba780401700cba87804016e0cba86804012f0fedc5804016a0fcba58040 (cond (Nat.blt j 4) 0x1011a508bb6e59641008dbaea5964100ffbb6ea124100ff3b6e9924101184febb6e5924100d9772e5924100fdbb6e1924100d8772e19241002e772a1924100fc3b6dd9241002d7729d924100edcd8bb65d92410118bb61d9241011802c3721d9241010faea1d9241010f1083a61d9241010a4f8bb6e5524100cdbb65d52410029b721d524100fe3a61d524100cc3b6595241007b8ee3b6ea4e4100edbb6e98e4100feced3b6e58e4100bff72e58e41001df72a58e4100ebbb6e18e41001cf72a18e41001c7729d8e4101083f61d8e4100ffbb61d8e4100ff01b3721d8e4100fe8efba61d8e4100e83b6e94e4100dfbb6dd4e4100bcbb65d4e410018b721d4e4100bbbb6594e4100ddbb6e90e4100eecdd3b6e50e4100aff72e50e4100697b6a50e4100693aea50e4100db3b6dd0e4100b83b65d0e41010dc874390403a2e9874390403bc3a098764390402b8ed954390402372150e4100dea61d50e4100c9661950e410071670061680051700041770031a600227d00ed8deccd3fb6e4a41005a0ccbb6ea4a4100cc3b6e98a4100dd7f6e58a4100dcccb3b6e58a41009df72e58a41004f7b6a58a41004f3aea58a4100c93b6e18a41009bf72e18a4100c83b6dd8a4100ba49d3b65d8a4100dd3b61d8a4100dcb721d8a4100dc36a1d8a4100db8ccba61d8a4100bd3b6e94a4100ce4bcbb6e54a41 0x1016c54dd94681016bd0dd94681016e551d88681016dd4dd88681016d50dd88681016cd50d886c101791518c868100bfe1ea4828100bf5c6a4828100becc6a4828100be55d94ea1da482c100bdd4e21d6482c100bd538e196482c100bcd4d21d2482c100bc52fe192482c100bbe152482c100bb5952482c100bad4b21ce482c100ba52de18e482c100b9d94e482c100b9590e482c100b8d50e482c100b854ca482c100afd4821c6482c100af52ae186482c100aee146482c100ae5d46482c100add946482c100ad6106482c100acdd06482c100ac5906482c100abd506482c100ab60c6482c100aadcc6482c100aa58c6482c100a9d4c6482c100a950c6482c1013921e50c2810138a1e508281009ed3821e484281009e5d2484281009dd8e484281009d54e484281009cd0e484281001c50c6082c101b418720a04064c61c8281017541720b040554c5c82c1013431720b0404ed417650a0404eb317650a0404f5546210a04027efeba96904027c466edba969040464edba869040462edba769040208dc025c84c10062390097203040149c802ea5cc10034a90024aa0108d1fd0e3b6e5da41012b90dbb6e1da41012b0e8772e1da41012a83e772a1da41012a3aea1da41012991a8e93b661da41006223009821304010894026080c1003473002474011f91891b76e61da4101093b6ea1641))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4023d5b1cb8d52b0406e45afcb9d42b0402395adcb8d42b0406b6876a92b040678875962b040676874962b040674873962b0406ae672876952b0405fd863952b0406aa66e876942b04066c875942b0405f7865942b040668873942b0405f3863942b0406a0664876932b0405ef865932b040660874932b0405eb864932b04063c879652a04063a879642a040638879542a040679437652a0403e8edd868101a86a2d8868100b84a761a040254e9d868100f9e1ea4868100f95cea48681019dd0e98868100f8598989a1da486c100efd8921d6486c100ef56be196486c100eed8821d2486c100ee56ae192486c100ede152486c100ed5d52486c100ecd952486c100ec57da1ce486c100ebd68618e486c100eb614e486c100eadd4e486c100ea594e486c100e9e10e486c100e95d0e486c100e8d90e486c100e8550e486c1017921e50c681018c578a1e588681018be16588681018b5d6588681018ae12588681018a5d25886810189d52588681018960e5886810188dce588681018858e588681017fd4e588681017f50e588681016b21e548681016aa1e508681018a96a21e4c8681018a14ce1a4c86810189a164c868101891964c86810188a124c868101881d24c8681017f9924c8681017f1524c8681004c550e086c101795521886810178d4e188681017850e188681003d550dc86c1 0x51871f59528101fba1dae52c1016aaa56d92c100ceea2e5d28100ce696e5d28100cde16e5d2810168aa6e5528101682a6d9528101f821daa52c100cae16a5d28101ef1e821da612c101dfa1d6592c101ee1df21da552c101dea1e59528101e8dcf36e798ec101ceb6df98ec101abb65f98ec101ab365798ec100fef2a364ec100fe729b64ec100feb15364ec100fd72a758ec100fcf2a358ec100fcb21f58ec100fbf29358ec100fbb21358ec100fbb15358ec100faf1f6e0e8100bccf9f2b660e8100bc4fa317660e8100bbcf9f13660e8100f971369ce8100f832365ce8100f831765ce8100eff1365ce8100ee72b61ce8100eeb1761ce8100ee71361ce8100edb17698e8100ed713698e8100ec323658e8100ebf1f658e8100ebb17658e8100eb713658e8100ea71f618e8100ea317618e8100e9f13618e8100e8b23654e8100e871f614e8100dfb235d4e8100df71f594e8100deb235d0e8101ca21dae4ec1009dea2e5ce81009d696e5ce81009ce16e5ce81009c692e5ce81009be12e5ce81012eaa6d94e8101bea1daa4ec10099612a5ce810098d52a5ce8101ae21d658ec101ada1d258ec101bc1ad21da54ec101aca1d254ec1018f619254ec101ba9aba1da50ec101ab21d650ec101aaa1e594e8101aa21e590e8101bb1ac59ab6e794ac101ba9abd9a36e790ac101ba16cf2e754ac1) (cond (Nat.blt j 8) 0x40062b36eb996c10018f1062ab6e7996c10018a8db7e65b0407fcd97e65b0407f1cb8d95b040569ca8d95b040567ca7d95b040566c87d95b0407e9cb9d65b040561ca9d65b04053fca8d65b0407e3cb7d65b04053bca7d65b04053ac87d65b040539c7dba5a040535cadb85a040535c7da85a04043d531cad985a04043bbad985a04052dcad975a04052cc8d975a040529cad875a040529c7db65a040527c7da65a040523cad965a040522c8d965a040521c7d965a0404ffc7d865a04042fa7b985a0403fba8b975a040061df6e7f92c101deb2dfb52c1001868987ed4b0407a0d96ed4b040061bc1828db9e64b04063bda9e64b040060936d7992c10018690608b6e7952c1001820db8e54b040774d97e54b040774b9e964a040767cb8d94b0404bfca7d94b0404bec87d94b0404bdc76d94b0404bac85d94b0404b9c75d94b0404b5ca9d64b040739cb8d64b0404b1ca8d64b040735cb7d64b0404adca7d64b0404acc87d64b0404aac85d64b0403b34a7cad984a0403b14a8c5d984a0404a4c8da74a0404a4c5da74a04047fcad974a04047ec8d974a04047ec5d974a040479cad874a04047ac5d874a040478c5da64a040473cad964a040473c7d964a040472c5d964a04046dcad864a04046dc7d864a04046cc5d864a040467cad954a040467c7d854a040464c8d754a040462c8d654a040 (cond (Nat.blt j 9) 0x41adf316420a05bad5581b01ac056e7a976e63b063a418b500ed965043f2e62013307ab7e30679002ea58c13e92e58e81301865061e7721cca410a8731804c5d882810a43108051882a1d0e011751a700ed94507b590ca41ed42109048076421805af4062c760062e5de1dfca2cc3e03ac2ec0096203058e772a58a41a7b963a04183860cdcc076420805ae02a590e01a7b964a057580375626739625063d5de019370649418fb060a9fe029d8420106094182173e66433632c7626320fc8718043f21ce010fc8748043f21d601009320304025080c187b961a04df4dbc3f2e1e010fdb8780429d44201632062c5458c8281516420a07b618ca416e9007642105ab29ee18e812b5dca74290429d90e010a731080429d0c601431620b0405f5dbfed8a0405f3cbfed8a0405f1cafed8a0400648b6eba62c1017a3236e9e81017972b6e1e81001963db9fe6b0405e7cafed6a040064fc18f8db9ed6b0400618b2e7b5ac10018f4db8e96b040063cb6dfa5ac100183dcb8db6b0405b5ca8db6b040065916d321f6dac1016c729f69ac1001835cb8d96b0405adca8d96b040060c72df65ac1016a729f65ac10019385a8c87d96b040064daa1f65ac1016971f6e9a810168f1f6e1a81001863064c21f2e9a8100192e87cb96a040064b2a1ee5ac10018f9db9fe5b0407fccb9ed5b040063aa61fa56c1 0x42bc38838c3b429d042010a00a74208048a419720ec53bed87429068ee1068148c8405ec063b428418220659418c19a26e85fa0fc7a846c54de018ff1418e90639ce981d4029d0d010a900a8712048a83f29c601017a019b85b45b55b23b400b7424053d418d19c192c07c3ab7fd061a819600677733402e5cc010a9731804cf43f2dce01408886f16e028c2a1c42010a3007410005cebb5908241ed6410904c5d08281a3b641a042a0c42010ca3108051a0b8803a9469739642a041cdccaa1ed92c1016e16941b5ad0f7ee064c480087434041cc18b45ab5c3f2a06010fca83805d84f96a2e4c68132c7b8462319620a0421cc4201015f96c4199ab50c4b0e1062c9f9c1828064a92b475a3a4b871a042e1d0601a8b874a043f2906014354c7cc7ee10e58ac1432062eda2aa32a59d89900197b5755ab5780607ea062b0032e5941766a74b63b0402a5d1816a400976210528c2a50c60163a5b40097643042d4193d7bb063f803f2e1010fcb8480419002e6100142824025cc84136f72d155d43f2a1201234a84b93b05d0e58ac1062bc000a87440550a84318050a4bec0061dc9d8021d0d81a87b63b07b58c8241a84b63b042a1d0601417320a042a10420101dc81970064d01863060c4183b37067c66c0602a61e61363b006506673008bf807ac77154186c0b963180419e84863bc36a)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x15e5141d9042014b6010c5e9c79d49fb548424101cf0186f0a86438043f219201643952b0772194a4100952030419ab02196e52c19654329042a194e010754318052e57841d4c4201006a418aa066f01a61064d018e44377ad143804d04c21d6e52c187b965a0429d506014aa011edcb04a168c18fe064c01a3d645f419e2a5b861a05da0c22222847c5a8131018f51e5ca83c81aab066d8187531acc192600c962105ac0187b0628c18b37fa00c632404196006a81ba402a59481a7b965a043f2996010fca7580403298dc16b20ff0fe061802ce92e58681a5b961a04e0a80fca5180419b60e2018c81a226ff0e73f6061a01871061e418a9066ac19c6903d83a450e37447c66910aea5b964a05b0ed2a51c809cf5cec9066d0b00186b6fd0650e6066a4186f0f40fca738041876a5b963a043f294e015418a40e4064f10e5dc42a59520174b963a043f2dd201061805f02f5498032e1d810a54318040372e041543762b079950ca41066a02a1d5201d87e65b0406ee00964350402d90c010fdb438041a2377b0f729d8a41636065942f82f407fd7f9063b818ac3f10ec0094213042b94d9086810a5310804013d1e3062a002594d410018327f73a34393002e58c810fdb6380419a7065b8186c0ac0fca438048e81923069b02d82a81833061dc2a5902010b987b964a042e49b001908041 0x6a2e596810b05c2a1506010ec7d4dd79cabdfdc006af032e196010fdb868040261954152b0608c1a2e0cb8518058c00063a5ba4192c066d9cb41b6a0a0068a9facc29f2c90098651057d13a01c4182c0688c187406bfc19a9065ec8b01a2196e4ec163956300954350419ad07566052a0763108041d0c42010ca8648054c5d2a18e812418006e1066b9f8c3f6e160100b985204192200dba85054546c01a7e0669dee01b02a19460100a8654041dc32a19601cafdb8a04f2438c1d15e98914b818660a85108050bc19be18184c85b631a052d07f01872060882883f6d9601a75b94b0596e50e81581b4062c52207121d6a18e8152d07d1f7066906b529cd8dff4007a27c07c0a00a60fca548047d402a144810a3ba543290419a056d4a3060edfe5094cfc29d8c6011a862652805431080400fdba78043f6e9601065cde901a3e7ee00d96450432e59601070061c91b01c90f019ad0619818620a96318041e829806a606299dcc19ff0639418bc13b0756fa1f80fca878041a479419720631e90fca708043f29d20106d0bb00a8702045a41a82e58914f0182ea76b93b069d6e4ec1a74b93b0419a4066c8f06c829ee552815419bf00865210470fa0fcb8680491570fc8658053bf7218ca415c2a18c6015f1011c117e2009a46d5ec69ee19681a7b851a052d56ec19b8001aab064d42a195201) (cond (Nat.blt j 13) 0x69ed94e8187b631a05799ba84bc0066c81e818657355a7068a8321c42016740019aa065ac196f77b06fc04981ab00095213050062c818ea484b819bb0ca87580421d486012be075730776066ddd6990a810019667760e600fca8404aec1c8183d0a92108059a83f21c2012b52ad2b77713630638d4ac02a190c12250864218040065fddc07e8032ea0010aa2a37250b800197d76272a0a30a40fdb8380402e60c8123206cb1e9002ea54c10096540041b5800a96500429c19aa06bbc1881bb93567310a47b727d141a60063ed5941bec110843f41d508601060d818e05e6854962b04afc1b4073a7220a87208055841be807b00a87520402a1d5010a87538044cc4818c18b82a14c60106785b963a0616590e813eb060b47c56ecdcc6fc29d086014fe0019aa065c9a06095bc5bd610ea4ac187a964a061ea59681066d419a9065e46d9599d0ea4ac175a964a045ec21d0c601087543805950c424101ca002e594010692818217795a75b35a9068a032a1c6010ca83180432a14601062faa1ed96c1a8b953a04bdaa16d8ec15b3068a821d4c601753962b04030f0ca85480406fb7e800986210772a18a4100a862305fcdfbc4a03f6ea2010ca8748049a40063d81ae473a06ddc2b41a3706af81ab60678c1939066fc1e9fc097f8387a17009864306a2e5928185b964a04025951c14002a15001 (cond (Nat.blt j 14) 0x12b55ea063c819780fdb74804fa54b93b05274b961a044e46a819f33b363300186432c06bb419a601f9c4a53c418ab122060ac79d4ac02594dc127d854963b041b7900d96570418be0bd37266e0f60018353350ed323060f419a106b980068943ac1bae7a601a068d04dc1a3a0717a184a963a04186232606b94197e00b06bd018a106bc9bb4187d56b061fc6dc18310cb74080418780fdb75804300a7644041b0cb8b805132017f41af2061fc1c790ca7418042a47acd816f1cb0196617b754b93b040070c01c7606bb4187a27806bac9fc4e819646720096321059f56ec2c81aba0a864180418300019b57f9070d85b01af60e006e84c7a50cb87480432e1ce010cb871804032e1c810cb875804197c6e666a6300606ba064f018aa00ba86305dc6a1ae4ec100db86504afc48c1ab0063bc32f12cc17512e06ae1be96532904023b065a40066a82d41b767ee070ac5841aeb27c0697b606706170bc0bb9a00ba8650402ea1dc12fa0a30ca8708042c432a1ce016998019726bc87b963a061ee54e816ae164064c0329cc2010ca7508061d6e4ec106ab0ecafdb6a047063a83ae9ee50e8112996e4ec15f20ca6548044e84ddbe44e400698c56f6a65b94b042e01a2e5f7001c206fa653942b041ba00668432994e01a65b42b040065d899418e023ba76b94b04062e064813a81a79062d8192e 0x41a3700183a0e60ca7318040329cd0177c3202aba5b873a040294c481a3b871a05cf5e94329d4e010ca7108047ac0060f17f8c94c8001d909010084201050ba1028106e9003b611c12fb00192806ca18848d41be2066f4187d4fd33f0fdba68046c46c0a6b021e067b002e10c0123b070f421e1300070a0025d8dc16a57af0a8630804cba96e18e817bb3302392f4739421a042fc006ce01b325e7a6b843a041a2c43e01ce41c62067f419b3068840190c40132c1b80c1b355e40638819fa0bc43e0ca7608040067c18a86842e400c1c64063bc01950cc1001a2b061bc1cac1e206db1d06ec81bb036b103f6e92017686a61a532a076431804918032c06f8818ac065c01b2d1b6067a3a5950e4154a863a06eb65968106a90000a6431041b320ca430804af41b21067c1289de8be06a80063b81bef67d07384b85306e98d841aee33f0098637047ea92e18e81062bdcdd9b45d85d4b60a1db9ddc419ab1ae17f66306c904ee9ee19281008632105dc40329d101066ba92e0c6810ca410804006ae832950601063880329d5011a200d1419a25fa0019f506b981a760a764180429d8c2015f1637066d4b8696e192816f2416320a0429504201018adb06c981b2406c801afe06bf018b3441bfe701bb37bf0fdb848044bce3402ea11c100ba857046060f8a33e12a549e04cc5a8dc8506af41a6d))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x400e606299cd002e1c5013f167922e3b3063941ce6074068bf2e3f9ac15418f6074c5cd03b85e068002e1440106fa002d50901fe64329043f6d46014b0011fc9d69d6d92c1066985c5cd85c81a300b85418050b40071e018a6241c6806dd41d8e88021880c106e902271234067b5ed4fb41863063001ae333e0ca060f080670a9653804fac19eb0019720b03ea2a9067a8d802e594e0133e17b61cca41151a18b80071c402618cc1072801c6e06dcc1b3106dbc1aa8066b14c5882c10668c29d4c60106c62a0ca53180518c006ae41a7e065ac187e0b000cb984041bfe1f837d2770708818e1073f88d01bbe13f063cc7070e419e1068ec1a7bed86529049c45801ba106dfc1b7b77c06ba58c018f6063d018ec064b87cc7c889c4006310005fdc20a7064f41841bb0001d200b31261250a44828c29406b53620a86108047e1cd01a24001a771f20a937763d06ff01bfe062ec1cf822e06ee0edced41b641fb06b06eb9d60614dec1c31067dc1a3722a00a8642047fba590ca4106bc9fb6eb659281065a87a01b256ae001a7306ea98e47b8dcc1bf83b33b16540064321041a3406cfc021908410678c18e3073a4ccc18630fdba380479c798818536b6bc00b8732043f6dce01081b3f1c29c0065dc19735a167b2b2001c3c59f89f9061bf3b000d8e9ee10e816b81a67f6001ba0262061078 (cond (Nat.blt j 17) 0x1fe9652907fa590a412e45e00a7543804006be818fa063e418f812c07284f389c418ec00b872405907d064f41d7a2b0070e8025949411fe075c002e1890106494db9bfc1a71076981ad865a004a01c7d2ca26d0ed401e418e8584069b07a5b874a041db107090010c40813ab125067b9df8006bcc19e01256b926e3f3064d42d01a73076881c7a20726a0639532ed064dc1d742aa070d031d086011e15740f500db867050bc1a69068d41a6d0653b8493067ad4001a200699801d0c8413ab06a9dfae92e1ce813a900fc418b1067f41bbe001ae8066e41bc3f818be071ccc6b22e6064c01d6d17f070941b6706cdc9889ac81b53f0063b8186e6784e60739919019360a85218041bfe3aae954329046bc1a220b8543807a6150a41001ae706a0f9062e41c6e1c988f9dab46066ec18a73eb063bdfb41bb0067dc192906ea8ea41bb80a8bad963a0418aa069881b613ac00a874205d2a58e813e1073c41bf736ae984329040066bc1ae20650f4062d01c6900ba873048f0f85a9caec1925075889e01c222382377d83ff3f7063cc1a25073d02881d70068e5500a87560429d4820108e8419b93a32b206ee980018aa0f0067881d3a239341841bbf062c1cf9da1aa296e1c68100b8712047b82e1d46010b87538043f6dc6017b31a5191d5b0ca5108041d1a9802dcc901517320a0568bf98c8241 0x100dba65041aab00b865104206fa4cf4bd81aac064a92b87e004e1068009654304d885881c79071dc1b2484b963a05bc45e06c81935001958a8afc1ceb064d9ca9c99190290495706ab87201d36304069e02e550e01081bbe2b907f467064952f41aab0688cbc41c7633f0018dc91ca18a0af518848d506ab05181d342802594841069d42e550601064c81ce50739c1a3a0741372e3081d3e32806a91ea92812901c2d2ee1a71652e4061b0ba818f812016706288ec40074bdc84181c95894ae90fc481206aa402e550010fdb548041d2f1460097647041ab8009654104025d504106eec747e001dbc070b01ca02ea0190779429d48601141d37069ec025951410097543041bb60ca7548051e0006ccc1b6e064c41933067fc18fd5002a5d5810a95438042a5506010a95408042cc1cb06f55f52aa42f0f000964210772a50a4100a954004029d5181063f5373506894f84fb4c8029c1829060ad505882c133b76c00b8742044fc1a65242a42a54c601101c370ca4318040150c8415ac06ba8006c941ae7067fcf9e92dd8e813bb068a81ae2547620a0519432dd5201001ae323d3bc76f1233b843f06afc006c8018ec27b065901da12b7071844c81ca7063c9b9908018028da5540b10f72772f2ffa62811819f93e33b62f23fa3ba32676b77b0b10b20b300b762405fe019344321e90bf)) (cond (Nat.blt j 19) 0x1849653a0692d94e8162d0e10019b3066b819b20e730f078f819ea2ae7ec079cc18662e1075bdfc01caf06698cf13d1180d87b5950a415710b60b50a952180418bc06be0f8432e552013667ad577cb9fe6b0402dd49010ab00c871207f9950e4156f57100cb716054f01bc032e054112500b871004006fd802ea5541070e402a55081001bb8774074cc19b8066801ab2078c82e4ccc1d41901e63078ec0259490100b6524041cf7072a41c6b073e41cfd071009520104db01e6d00e521507f948424106f8c1c6a51e950a040254c941078cb2dbf96c100b52130403b655c173ccb9fe5b041d41cb20cb9848053f29f2e5a810cb964805df0321c82012390cb863806a1ed4ac100ba867057a63b52b04385cd41cb8843952b04ce432e10e010cb6438042474066c87d96a01afa348f800a2667065c402ea1c0100fdb8404b883f618e0100fdba4043f698e011a19354ac1a64d52b06d9354ac132c0ca6438052c07e4bd00437222e542109041dfc57a001bb0481a6f42b076541aa9593a5b954a0462ea27d2f74e6a8b954a044081ab7368061c4187346f3f906cc4f6ff1a61e00658c00734b84b636a0718c1bf306f841a78372bf6de8153b2e1006dcbb9ec86f49e819602b7001baa0703c1aa334c069a50941de9067d54b41aa1071d8026150c100a6521040194c8410cb85480402e98881 (cond (Nat.blt j 20) 0x5407ae8becfc00254c84100a9536041be334b2b487a653a0418e806fe94e590a8106d5bd07b90e2fa072c3ae950a4174a531a061e950e810c87418061ea55281874a93b0550e58ac1075840070b418bb07ab8f901ea5069fdedc1d38068e5bc41cf6067b41d2a474541ebc5335b52f2181bf106ec5384b953a040067e419f500a97300519519877b00097530041cb01c87ed074eae9f996c1076cc82403f9954171dedcd5dcc9298bd398b2ec0f706eac05019f4067c01e7e076f01cf906da14c01a2a075ac1a6a5a257a7bf994824179ef5e9c1d36073e81bb12d18118432e5ce010feb73804c5d482817e6076b4210c42010c8310805577472e0a974380403b5d1416264bdfe543290425508601072bc5009073e01d2c0739019bb079cd49418a9739542a041bb00c87318051a3f9950a414fe072ae9ed95281431520b053c83210c6014786650020758c00f46420019bf067c9b079a81cbb076a01a64067f819f6066c81cf32fb06eb04132067991ec19e2073bcac8cccacc187e2eb2ee06c99da8025d4841739652a041e7d06cc8a94bb80066dc19bb066f43c15601cb8066bcbe07981e67067cc19fb069841da536a2b77f77f5079f81e7c06cc4a078a1addaaea2d952813eb4aa47a0a9421805eddddd0dd48681061d01b36301cf747200b97400432e5d201220255a3f994ca41 0x10075400041de30c8740804a001cae06ad01d7706e07cbd1941def06fc97d01aa40749c1b4029950815c1f58074b1d2994e81067e99073064821294c681001caa073dc1ab0075cc1a81f2b461077ac1bee5f0074f418f41754880042100040072a01a7637b43f077a41bec5ee06b079c81d777c1eeb076cc1dad071070e1d065eba6329050066874a63b04de002a1d0c1076e10fc307c0a2074b01869ba7ed4b055563001c7f063b41981e6d2419f3092a04501d2a002c0186007ca12678fe42109040072815bc1bf073e6d5941d50c201eba64290419ba73a641a061e990e810a400010840c10754108049501be900321d0e0106700c8744041972417620a04284321042012b584a653a061298c6810639819ea42f00be48f9c07902e9fa5ac1eba754907a5950a41332001e3600ba765056d41d2406cfc18a1065bcbf00068d01bae5b0361d6a4ec17ffeba7539041c3a06fe01ab60094313041aff073896c41f27875a94b0402a5d081eba652904ca41928654932b05387a654a04006f7fd06dd56d44841831074d01da80af001c3c7fc06e0769422f30ae07b856d0006d071e81c3f07adc1ab17e9075a81a6b723068cc1de4062fcab81d28067fd5a41df5060a41da400a8753041d310c75218041b7f5f300ba65104ce81ce1072d43faea201079d81e64eba53290418e60638032e10601))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x10709418334019f9065d432950e015e14ea3612c1da3064f14ea1868176f068f43150c201437610a04006af81af206b801fac381fa307ba84cc1c2a22c00852030419693bd0a9753804efc1eec065902a14c201299cc54bb06fb41aff6210669418bd063ededfb594c641a7b953a041fa03b66a33b72ab423065fc3c0197b0608d1d060ca7438044940073bc192d07e94707df019631b928029d4d01062e018e45b006fa16f49b8d4ae536420a057a17d41c6f064e41e704eb06094310c4201067a87c80150c0817af0719c1a2762f5e5003e019280065325041f7612100e9652057c803fa59414a74af1b10ca7518041c265eedbfe98a04000a8532041d6c0b96548041d69074f402a1cc8174a853a04192c3fd0c731080419bd00c753404182c0a8543805aafb6150a41070e0295086014ab0023ad06ee81a7807b001cb906a8c18f707a8c1abf076881e41f3a470077e8406284806eb41d6000a973204407562207ad01d750c75108041a21001cb6075fc1d81f3757806ab01d2f077f4f001cb5072c41abb081d7e07507cd91b01df606fe57ec34ba062a54077f00072d01d7d07407cd55d81aaa074b41dfd076fcd06c062c81c64001cb3069f41d2006ae41d7c07307cd11a81df406fdd7e55d419bd06aa41d2c079f45a01c79063356881c2306e28307273ae9d8a41074b41b850019e546b 0x41c3c47e0c531080419af062a7b6190a41180150c4c100c543405e9819b40a8430804267d7bb4f0066dc0065e01cb80759988c1981b40075d819bb070d57c419f50739d2bd1e01c09a12f55b0197d0d52a58e8133537800029505010ca5408041a2f547310a041c6006688186e001aef06abcbbc194047006906688187e001a29066bc1912d80074c81afc441de13fd7c1f2a30ab81faa0f207ecd3a41e73071d99d81f75078dcdf01cbe0e8075cca4ae42d3ac43c3ad069d01ab4069801a68065f8bc8329d02013af4b44b306106aad1b81cc19ad0628c1de41c4067a421508601071eaa16e52c1001d2a063b04f0025084410ada7b941a05c880167ba65429058d8ecc006fd59a772a14a41077d52b0006bbc1af43ef075a01ebd070841b3306cad8d568419a7063c4192f7eb064b50881fb63ec071a4fb418bfa8b653a056fc36b4ed6520904584491fb55a578419b106884182f68006bc41aec06c8018bc5bd3ec064a81fb157e23a0684001950d411227eb5675bf066bc19ff060b58002340065d41d6243206fed8bc19a140ff1abc006ba01aed073f01bec3e8073e019fa007531304197106acee9d4c6413b24fb0087621055dc1c25063c4196907cd90901bf76bd522523071fd4dd90681065812bc24ff064c01da54f05fe0709818344419fa065d834ec001ae8064dd5d41bf54e55fd) (cond (Nat.blt j 24) 0x1079b41fb9165081d3c064990c01eb5140066b41a7113b13c013a612a54e8117e1b9138001eb7079cd006b990bddd21299468100eda6507b698ca41183e41835168136179417530a0400769c1fff1670a0a14f81ee856f073adbb41df813d3675d0e0d841a6166b0b7074cc1aff06c8549d0528641e6e07ab01db32c1d6142a76d350ac187b87a631a042420001df613b079b04068fc1d314280a0fcf068f41cef068941c7f0d4850e52bd0801aaf074ac1ab306aed0901d508d4995b549cfb909c1eb056206c855841814fc1833429ed6532905ac00071d0283d34021c4101068e81cec068881c7c068f01d2e06c901db2362079a41ea70feca78048a75b21b054855a2e9d50a410075310041ea953b0c7531804fc9698cdc1d65ca8e96b041af43fe52a381af8074d94e1d89952e4ec10019b6071981b64071b01dbb33a067e81c74a7b961a041a33074969ee4c6810a0c8015084c1068bc1ce1079a801950841073e01e7b0779cadc2c498ce81580029d45812ab0076510059d802150841066cf72a10a414401cc40c1075f56b4cac186307ebd8d4fcc1e6806b941d2f06ba41aeda7b831a05ac29ed8c681547631a053d8d981d2237706a9999128bae18ca41864b93b072bfae281a5d864a05fb9fb3fad8ca410feda5804315042010c743180769fadac1417630a05398369d06010019e2 (cond (Nat.blt j 25) 0x50d01a25074841b6b0640be128eda7629069cec86c1063f400c87548040321d50106e8032150601001bb906ed81dec07fd59982864069c81c3e6fa07bb431761bc17706ba01a741791f80ca9748041971069e47cc19b96786b967507b8018e3007e01bb2078941cbc077a8286200ba967041f7f26106fd419f10758402e990c107ac41ba86f206fb01c3a069a019b4065d018b007becb06ef18c0d07db41e3100dba82042590c60143507ef17338069a1f980399514145981d85ad01daf87b954a046dd6802150c601875a64b05fd8321d46010c851080545d08281001bab07eb01ba60a0d81c30065a81ef1068f91bc1aec5fd066a88d81bea067993a9bb18e17d52e41e777fa67c5fe5ff065e19dc86201bf069a818e607e538641a041ab7079a12a02f02dc006e901a70066a0283407dc88d01be8067901d34068f11b41bb062407d841e6142b07fdc1a68141af2065da1ee50e81007310007990c42417b7001ba006e881db82300a0c01be406781b987800321cd01069946e032a5ce015f86a55f687a942a05fb4007cbc1ba2067c971bc0a1b81ea7079ec6904fd8f0207da19a01cf8073d95d12c81cae070981e2d066881a3c064f81fbd1eb07afc1a3a445f0585cf86a59841af4001ffe077b41db3072944f868c1abd00d962404036a58c107da5be59cd291c8c3fb6a20106be81e29 0x1001e3d72b6e707cc81935001c3826407122c1e7068a81eb56e54f00dba4020c80c16e507cc81935003d079c18a206b800074ac1a75078e41cab0a2c5bed507484287206c8c28f9ba8543905ea802a1d4010da8758041ea136a00dba5204036a15c13850a18c8911c801d9040142e081df5072cc306ccc18a97210ed068c46fc006da81f370e50ef7280ec062d80077cc1cb106cc518418a70eb001e30072881a72077f11e53fd9851dc1a324696fe5a343d460077c80063951996841dbb06bcc7fc19bbba87439041a30072811dd3f40070b0286607ab10d81af906cb54cc1def0749c3818801ba5021525cec1066cdf9c1eaa3ad066940070881cfc341af4704fccdc5069d95321ce810658438c1a6f06c8403661481074c83fb61601001e61241af03336001d50cc17200f00073102052d41abe06a901db0073f802ea4cc1854b93b05d52a4ec1854a93b041e6b079a5689b918c41a6243e07bb426f83fb074883a9ee0006cdc1a6d3a553b3a7001be6078e41beb06fa01cea2760087524048b41d314bf0c875380428633828353c021d504100c854404b085410804321502010c85438046901aef068fc1af706ba59c41cff00a97500432a5d6017b5076dc1cef07981ae02a02079b9495d9c1e745654a90f66f7377073fd7a01b6d0e012a06984192d001ce60a0b41bb0078900210c501678))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1072841b43150c6012b85a83a76a77210a975480402a610015ac07c8d6a06956ac0194c4c1001ae40a4801cb40630a2cdcadbf422b00bd06989cb93001ae3071c41ee2075cc1c6f0a3fc2fc283d073e41fa807984180184258c42017b4072a81cb20616e20a3901b32401a600e107e8dcfcaddbb41c7a0a4cc1dfedca642905686a2d90e8107bb616990e8107eb095a520318ab801d480c117e537060d80315420a041d5082015a00658c007cc428f67ac754962b04ae55d01831001c640a4ad16bc4018be001ab70719428f37a90729d60a97518043007531104006ad01c624dad01ef107b842b4286e081a3256607dd47078b8183a000190c4c173456c062e00071881d62009742107721d0a410779c1dbd569060d41b270c853180616e50e81001aac0a1801c3d07aac1c38070e9c842a01f710a0981e2a241c7c064d01d6a6ea77e009763304488a06b06d85d5258ec1669067e8292e07dfc21d086010074203051102a5d0601008741205bd81d26070f8182c341f9bd4707acc006a941ea4070cc1f6a6fa777075342841fff0788c02e98cc10ca6318041d61007631005a89d258c6810c3fc1b418ad062de15298ec106ba81dfa07ab5bac0070b41c30074bdaf59fc7bf7298824107991bbc1a30077e1bec18b4060901c360c54208041d615298ac107aa5baea1ed8ac10ca8418041bec (cond (Nat.blt j 28) 0x106d1790638d5a8182907af418e50b0060ecbf4ad429762be07a843ce1d2e4ec12e6008743104036e1c0107ccc3fb61e017737e70b4679060c402fe077841cba0a5a01fb90a2981d62073d1ff9fe81cb007fc41eaa7c28270a08c28210a1069f0a0a3ec1b78749653a041b752bf087410805de9fd01ce27660feca88042c14d0032a5d010b0101ff784a753a04c8f29f996c1001cb37c1d755eb087541805400bd41f22072c41db90a4fc1d39581ffe078741b6b0a2fc1ffa069cc3fc287d07fa01ea10a007ec01ca77f17f5073ac1f43f42aca06ad41a7f7747c9064d419374ee274a4b631a049d4036e908107cf83fb6920176d0a875180436a1d201069b01fed853962b04be56b76a3996c1001d69060fc1fea2f7001afa2ec07be41ca8072ac1daa076bc2936074c01fbf7ec0f40a2341ff506f0740075412041ff0069a4021d5001481fed0f40a1c81e760750767e60738029650096310041d9bdc28f907ee1dd0b8c2e1cc60173a2eb079c01cacdca9329042966077ef72994a41064a0db83fb21201141f3084a931a0499098ce415320a056dcbb56db21f996c1001ca00729c1cb7072fc28695b15ac5680779cb8c0071fc1aee071e81c7c0a4a8286806d6ee0a3c01b3e72c2c02a5d1010a97408041982a5d0a012b100742010401d0c4413bf06ae41a7b0798c1def766063fc18fd 0x1dbaf98b041820061f4187b00dba72042c428b3a6b953a0531ba07add2d03698c60107f87b6990a413380a643180479c1abe066b8006d9c1df7701e257bc0a5b8283007ba418712eb0a6b028362f407adc60e63428c1ef31af063e41c65101b6d00754100468cad41b742b76b8061a95a18d01fa32bf2b95addca6329056b4006d901f2807c901dfa0a5ad40a0cd907889ee4282d07b982806b018f657d060f16c01e7272d7f707bc018f80096531041eeb0e2259e9580988186d2e70a6a0bc01eb30c7631805988bd81c341d7acc1468c03b619410a2dc28a85418eb00db872061f6552811a907f91ac41c750618dd885f4e90ae0b896980073b01f220a594282d07ba81e869818f24c1dfc7b30a09c1ee0063c16a9fc41e6c395dc1836061a0bc83202e0292d63e2e20a68dae4c341c6e0c7410804aa419af06dac006cf01f3b077c8282b441dfa7b10a58c282507af81e069018ee5a8079a87315d4183407ba018f00bb007531604186513f67253823a2ba6be12566a07d80e1f100dba7004e062e03fb69e017f3da8e96b05a900073941b3707cd81ded00ba943042d4b077d1eac1fff07ae018603227360a4e18d81c6e0a4bdefdad81c760a516087a943a04807ce89a8b943a046e57d1aac183800282a3221b26b106694007cc41b32077a029390b76318042820181def7a607fe81eb3)) (cond (Nat.blt j 30) 0x10bc07dfc1d3913f673774a85b93b05e84484286d74a851a041c35603c55d81a7300ff838003fd063b403fb063b803fb063dc03fa0678803f907b8c007ad818ad001eb56f0001eb507bd0007accb80007acb729d4a41001eb1dc8752904007ab84ac03ef07dac03ee07fb8006ded0b4006df0cf8007abc8b8007ab43c0007ab42fc007ab03a8007aac9c8007aa86c8007aa43fb61201001ea60fec74804007684fa80075f07a0007a8c3fb55201001d7d0b97548040075dc48c0075d8ae40075d4eb40075d04c40075dc2e5cc601001d717e3001d6e3fe001be10c761080403b100fdb85040079bc03729c41001d690b40028f900ed9670400a3dc1830001fb61b3001fb5060c0007ed18ec00758802a5d48100296400986570400a588026194c1001fad079001d3b32d0029607ec001faa16d001d382b7001d6c673001d397e6001d3837b001b2600e65220400a6cc03650901001d650098421040074c43c4006dfc7c0006df801d8c541001b7c0fb001f3b5f2001f3a763001f3d7ff001d384b4001f3b6f2001d220b9001f39060a0007ce01826001cff007320304006dc41cff07dc0d8c1f350789c198bd429b66ec0a1d97dc1e2f7e60f07710a5cc29780a0e99c5007bcc1ca9061ed3a8cf4b07ff01caf87a953a049901f7507ebd8cdd2a54e8162f061cdbb9aec1e7906cae1ae54e81 (cond (Nat.blt j 31) 0x4a065dc1d50e4f989c49908d08c890a5a08005432604aec025508410075323041fb007de3b69cca41273076a589468a992e4ec1075a01a7806a90a90674a631a049b0fecf07fdc03c1fb60bc13b07c90197c0a1cc3d8f8818bb06eb8292f07fa0197022d22b0a5842c616a592810a9c0490ef9ab08f09a43a90c41dfd0a6b99e81df900dba80041b1d902aea0a0e029fe0a7c83b0926985a631a0698ed0ac127e00b4213043f6996010c54218061650868107db81a7a06b804aae990ca41075f57e40201d6806fd08bddb150a810a807da41a6b0a1a81aaf265ba74329041d7a517430a057d41d39004b41ef6065b828650a7c818ad0e00a3c41bfa181cba079a82921236079f81bb006007ab80250c8c107ac42aa10a4c838c407b861524cac123b17c517620a04ed08e400aaa84a41ef2062a40258c8c10a3f01bab3b10aadc1e79081f8ba07e8ed5ba800b70e22f81273b60a9dc2f0293707e07bc01f429330a2dc28a97eb0a107ce81d28064f07e42077a8193e3ae0a5eda07e901cb0072d81cbe6650a4e4f9c98c00e11263b50a9d82ec293607bbc1f1fa81f39064ec29320a00749c7e030a0d827a3064d5be5bc04072bd500380494ed02a750ba0a4d41eee07b7e907ce0193a0a4c41fc1d261f707ee8021d4cc10a8b018a40a1d18b029a04f2079ed38028b40a8a81c3306fcc2936 0x112f001ee73f043506ab41b3b06aecadc287107b8c1ee507fc616e4c6810e20ad00db85204048407281cac28ad6f61734220ab8d407eb04a029a32ed07f901f3c063cc28240a081df9ed57dc19a267b6e47ea060b01dbe065918e819380829791b70a0c01ae60110c1c7f060f9cac28232f477377d12d17207cec18f207ffd7d8029d4c417297b367966a234066981a81fec4200ab8449829a12eb07f8828a122867700606a07f9c5c0ffc2ae01250a680ba84ac480f063e0a0a2801f39063c001d4408108751080419303a70b7510804187a07f881a2c07b901cf612507fa01adaf1ef419f616b13f0a30a22fd081ffa064c81a2a7e43f016100b0a1f0198293e074edab8f8da999ac016b3fa0aaec480297b2e507ef01941fe20fc2e428287b12607cd018eb205e0282007b981fe02c01d50d8108293c074e44c10a48a828f2061c01cf312207f94192d6ac77d0060af0a8c01d7e00865160448c3e07063c0021d4c410a1dc18459c1f300639c3e81ff806007fd1ea41fe266f0653717337a77b7065d828f10a2c5de99b5d2a18681075fc19ff0688d8f8031d510152b1340031640f70f1071c5b6e70aabc1c3106b0fc7bb0649c1d6b07fd545d8c281003f4588fc42ab20f70a5c81f2b063882e03c829fb0789419a366a0a6d8287a5eb581fbd0e33e906ed5a88293676d12c078841fef)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x429313f9c7eba6a07b6994a41a63b21b041bbd0080a6cc2b3c0a3ac4a42a780a3ec29390a38418b75bc769074e81d20070b01f680a0b11801df80a1daa1ae56c15ac066fdd2194e8142607391e88df82b4214c4201004073a800c4e80082b2e004e86a81f73064a85941a428ba064c819132c283b0a30a0dc2825066fc2a02a150a011401d50c4100543250401d90dc10accdce8eec8f5ab00160135064064b5f0a2d46941f6e06494607e0a08028c28367b00a0c829ab00754340440c28be0fc73c0a9ac1cb1070a41def0a0f59ac1aa90a184ef5d6a19281076e019b276f0021a207dac19220c28337e46aa0a0bdeb58981ec1ffd2c1844f5fc8eb0183b072bdc9419b1065cdfe41967071b44e41fbb2316f306bd41ded0a0fd9a4008283216b06013c0aa8c1ff206a88283a07099c91ce41ea40a2edfe198c025f0a2c029740708c1f210abd44dc4c87c450a6997f8283972b064bc1aa5a86b94b041aa00a4ac3a81963076c8018c40813b7077a5d6a1868163c0a2dc0141bff07bf42af11330a54208047b02150820112c07bad90a2a84d42ab017a07d8c18fa2650065431041f3007ca9cc48c028b323a0170721784270aba04b429a812907d8418f812b2f12f207fa4e241ca56fb7307310a2c9ebc60a5b0296a4fc0759c1ee90076436041ee02685c8dc2a754366b108c80fc99d81c64 0x41de4428061d01c2c66b001a8296c102aad425074c4297e063f029fe061903aa18e010a49c74a40ad946a82a2507ef86a01e620758950d882c14ee422061c50942827070a5af19a06d111290054a20ad8c6a02a2316a07ef029691750ac80293d17218025d0cc100984310402550cc106de4193a076f4ff828230689419ff469512c15b429200029390a5dc29a7074f81e7e063d419e464bcc00650a4a05982ab554f005432304293716c0ab9c296316f0a5d428a6341e34078c81e380096437040365900128dd5ec01b3606d881afc4e2101d3a07580bbc02a1c40100a84140407c1e2f0a4f85a82af5078ac5ec1fb147713e0ace21ea58e8117c0a3dc29f7079e2a2e58e8107fe46983aa0c6016307e50fa00eda87058cddffb614ca410058419345ee07eac4e000a3ec4e42aa8226150ca411428790a4a84fc2aba081d270a1ec84af3e44215eb078cc90f001fac1d62074901dac074a81fa846e3ed4ec00d9540044d41c6d0fd57507fc419f3067b50dc32a10e0147d53a0a3b400a4c8ab8021d5181066c0307df818f47a0073881e26063e404428f41320a7d029bc0a6e829b60a2e4a0c22bb2a023c0788403c2923067b819ae0a1981e685e500e3c292200a87470402ea1d413ec0a7f0afc19ab0e92ba07e8d195bbdb99de02b260a0cc1dfd16b43d4770a798186200c8742041cf80f0) (cond (Nat.blt j 35) 0x41fc2978163372079e53fd0d12b41c3b07e0029870aba81ee24b40ac806ac1e2a074f802a194c100a8655041f200a8fc0194c401077bc2b733ea4bba87b95b042b7b3341e013e0a8ec014840010780a4a41a350793e73e5070d50b800aae029e107fc92e02b791be0a8e42077d8297943706298283c074e01a3c3e6001f41f01fdbc8c0a7902ab70a7812dc2b781bd0a8e0187b13100a8546041ff00a5d42abe065f05060cd88cf8c1835727119ec18b1062901d60062f83063f4014c4081063a019e80a3ac1d33068ecbb003f53f3001ec2a7613d067d43061c418635af72c0a3a4297406af41d3d001dc1e82ab20a6ec1fec6ed0a5c41e6a063956b83142a7513c00db842040078079a02ab00a6e52c02b711b60a8c595258ec10a0cc18f80a5c0187d0a6d81a33077eceec00760aab829b707fa01e66066c829e94ae0adbc6d02a2f0a6ec6cc2ab6062d99a999d9b829bf66f67007fe01c7806ac800720a9f029680a4e05d82ae5406c41fe74ad0adb86cc2a2e302ab50a6e8183b060b032a18e0156d061c029f70cb75380429fe1257430a0bd99d0a89077a418e70c74308041827069a01b7266a1f97b613164006e0712036a18e010a58c18270a4acb4a80ada46b82a296e11b912e00eda8504206091afce881e3f0639c1b63001ac20a5b450aab90981d32252982b671ac0a89c1e62 (cond (Nat.blt j 36) 0x46ac00e00aec05b01a7e1bd171ed6310907f98c4241070d81c244e326e2ba078b81af836a00282f16c06a9ddd829ae002ab9202bf4067d01a7a0a2c01a6e16d06831d0ac801ef80a99402150c410085433040210c48153153d076064b032e14e010a70a7d41bba1a4060981d3c0aef5f94798286e0a1901ba0060a419b326236a1f46b0174060c403b69d41ed753290400611560abe42be9078ac2e11b01bf50ab8c2827068ec7887842a72078a41dfd5b71a3067a52dc19770aef01db507c84b84289d2594a810a2802bb90a1b94d94fd0f429b183a741a0427e01f2536065e94b01db9070e4007bf85bc6f81dfa076993b41abe26142653553052b070e00482af50aca46d01f2d0ae853a42baa1b11ef0a9a8286d069bc1a69069b44075ec1d7914cb8707694fdc1d673f8062b13e81e73410e92d029a2437510a043210c2010acc01d7d002b42b8f0abc81f2a0adf93982ba71ec0a99c286a069a81a6c7700a2c829ed064bc1e7e2fd0638c1e300629de940141e6f381f290adf53942ba61eb0a9982869069941a6b1ad1b00ac9480abc52ec014c40c1075e01d76075d018615244390a98c32a14e010a60719cfc9d84297c3764b107aae996c86c1163002a4a07c942b794e10ae8879c2a620a1941a610699c6a440abb52dc6fc2a6400865120460065317041df333f1dff0fb8292f181a67 0x106a4032360a1b07e4193a43963f77c43c670003e01ab71f623b067ec2a6e071b400f838032a1dc106aa4296306ad47d018dd9c28c19c8641c71181bb10619419e77b608557b701bb9003d81ab41f3601c6a0a9ac2be62220abec032e1c0107cf4806a9c69930aead5f81dfb0afe828af7272bba73b62b0510a5b81e384f8426003cc907f06a94293f7dd8c1ab11f011500d6435041bac0618019e27b1077c86e02be217e541c340730acd9480c8c18829e3482b73073c018eb5a3077e0186b00d653505c8c1ee306bcd1e40715a023c19b70a7841df6073b800ef14032a1c0107a06f0acc93f01aa00a4e8bfda00875340419eea75b63b04c003a83ac1aa90a4847a05f0794306580182d078ec187577f06bfddb10a952a1ce81179076b81c3e07788c06680cfc00e80e907506a0acb40329d9411e01e24f6069e829342f9502c20068801aa61e52e50a3f85e42aa707cd002ea1c4107cbcc2c2bb7173087d82a325391a1003983941aa40a3f0780a076f82bb61f207cc878cc881a780a4c82beb0a281fcc5e460679c19e93210087410041de3077941ba51030adec1deb2ab0db854805de01e280acd0fd8be8007cbc1a751741b5072cc19f5060dc293d07bacbf4046f066a41c64077a01de6072c8197e005c82bf90a6c829a20ad889bc1cbf2f6076fc1e3342a09998194d841a2c078c41dbd))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x41ff00b0b49c82aed076901da023d07ee02c2427023307fa82bbf0a9cdca0196707fe01fe0073a818a70f75b40c1a665ad009b8b075fc2af2001c7007fb82c2b2700abac292c0aef419b00a8e43076881e62839421a0419640af901fbd0a8b818a407fa400a4a828f2060cc8dc2a2f071993a0012c12d07f9429290b73108053a01aa13a300b7634041ceb00a763404183507ee82267060bc19aa2a70c7a800b0a41d77078ec6e02aea1e6001c6807f982c232680ab8c2bb50a3b028f0070c81c602b10a78c7a44d5c9c193d009907902c271b6004a04981dbe0a5c1dc41d360075317041efb0a5e53841bb100c76340400c2a300020aacc0082bb20a0f5dc000ae0a30ad981c830a1d088419626f6081ea4061b5fe429decdbec1d240048420a1cc880437c37e37007cb41ef14607b50a7e01b35065b1bec01200ff0ac0700c7cc1d7e22d22c0afc01e283ad0acb81aa60a7c4296c0a2e8237b3aa37d07990dd01e7207490db4cf41e26003fc2bef06a941e27077dc2b710748418750aa891c418722b70a43f40618c1b25001a82c360aa06e1af06af01ab00aaf47ec50adc0283e1b306bf81b2a0a088183b0a3ebb5950e4100ed653042a7f4b3070f019694ab0a1b86a0186a46e074b0a995b878c6d8032a59410a99828b51b246f061c429ec5215735795721eb003e4206ae029301ab0a6 (cond (Nat.blt j 39) 0x157657707e897e0d841a61070d0012e06dcc1d50802a640030a5d80109e00141b40250c8410030a4c0008ab4068e0692a10b1a89f5adca37806f881bee2c2c3c1272670ade09a87e0293c7363fda7b643a042abe0c8f5df41a290a5e42a2c3610abb020aaa8dc91801ba506dd418e5764018067301a080b1a01be06b50b0e87d9cd01d7c081a3127d0cfdc1bec265367076d81ebc3632373650172c19c727a202b750a4e5ad09f02a1086013f50b1981bea26336527d374076d01e6e06888507ae88d41e64363095420804d841c710a09c2825062a868c1ced0689d465082815bf0a98e0ea546810018466af0b0d0988025908c127400d9644042b6e0a4c8fcc2c6006ee07b9cb04f91e8ce01ce20a88c1e66337067f800dd0065427040342069dc013e3099c293807fd01ff007f882c2e23d27a10eec2bfd066f03076a8b0aa9dd6a58e8107fb42a20069e5dbc1a6f7a2475073940284f04e4293607fc823b90afec19ba0af9c9f028fe0699898c1c64474071c81825061f479c1fe60a7fc1ff006ab01cea06abc1e20004ec90a4d54089ec1a65065c0d066e41dff0a988c004e884c2abd077c02bac071e01ff60b0cc9d098c1fbe2390b0a81ff00a4d214e50ac1181da757567b1596a58e81066d819b9061f0196d4330d8531804197706df402a195815b60f8004d510d8e508681079901c72 0x11fd06c8918c01ac06f0aa2028fe2e80abac1f7c068b41b76064d418f0142c6427e061fcc5d9028106af41f330b1fc292b23b85d973a0419b526b06bfc292c3770074310041c770798c01a806b06a1a51028fa07de05b01b722e40ab9c1a290b0f81f7607dd01ab9063f0187c0c206bf41dba06be8297c06d901bee06d81ee9290196e06b902a6b001a8294a99fdc19bb06bec19ff063d01ae60a9a801a60a407dd81fb4076a8dcc186b071d08c5dec01a56028c2882c7506cac39d0073e42afa241de90c207fc438c2c3b0a6cc1ea9063e4c981f79372063cc1c6f06a8000a20a106ae01aa107ec8dc41aa2071901a710068c28470ab882c7322f0e6281b772c2ba20a9902bf1079f419320c025d4dc1075d8ea41bbc0a5b89c01cba07ec10e00406841fc1f85077942c7106c9c38cc073d42af60ab801f7118722d0e4201b75241ce93c18fa0a6bc207dd4db818ef071ac1a7c0100adfc2a610afb81e7a064bc025d0c4100974360483a20abfc18f801f305f41ad107a342c6d06c8c2fc8073c42af20aaf01f6d00b96300402d94d412270be00e6535041b6e0b95318041ce11c18f20ae9c53a5068cc1c21070cc9ac29bb06abc1a370a69dd6590e810a8e41bb285a943a04df80601cca242c660ae90025909411304220a99820afe81db9069881a2f069cc99c1f69068cc186f0aba00072071)) (cond (Nat.blt j 41) 0x100b96400402d9514110c8c29390b96438041bb0065bdee81b3b5a216b065b02ae50aaa55f8b9c1eaa0b0d81eb05a007ab95ec02e14d0126f075840103881e01dcbc4bc05fc3981f3607ca819332b10649cf8028301f413a52e0030e100543120400bf0744819ad4f90758440aa8820a4cc1eed07b94d881a7d006fc2f82b830aa851067d479819ac181eb2073f10882aa376c4f84fb072d829f6068fc1a2b06ea81aff06bf10903aa1d601064981b3227f1a507a8c1d6d069a8296106bcc1f33002f0f1621ba144066a93d93e41eb0072d0aefb590c641071e51d82c2b22da85d64b041eb60a4c89e000b907e06b07d1bb306dc02150d014f2066981d90c2010c764380430a9e42a710b098eb818818fe0a8a81fba0a6b2a17652c10a8fc1b752735e43231af075a400b41b30790651b607806ca074ee075d819eb1bc1b213a066888f440a2802a240619c1ba0082a28071915e01e6c3f80638819f806db81b30067853bc01b21b50780650770c287f06dfc1b27061982a23193b41d75067a81de375a943a0418e0067d81b6c06cb819bf4ed001d418c19844eb074cc1d6d00964300429a60ca943804cc81aef069b49801eb5006c02b41c81fa030bb029222af0c2a71142b210074323041d672429a306c901aed006b81c02b0a0a480ab4ba82aed07df81a2f85a963a04ed01bf10a6841aeb (cond (Nat.blt j 42) 0x41a6e2bc00181d601b44ac384c401ef12c20a5fcce92e81f3107ccc1f7f6a62fa076cd0a028eb4270157c4a81b03b920fa74b3c28684be2e8069b01a647aa1caf41bea07df81f7c0a880029d4c810ea75380419b00acac03b69dc1572069c7b5d50a4183a541a041def6a0001983a4c54d0644a34a14b15a3066b01d3e0c85308041fed07bd54dd0428162607af802c2d8c583fc18c39500b35002ea1d8114283e4b42be00ba7670418ff0b1e41ee37640a3941eed07bac1bbf0da6538051f5388db18cd9e58820e99068107f9c079c38b0ae0fa0a0a81ff237e0d2ad1ed9f82970068d98c41faa317540a0400b00fa0bc7028282e93f506ee8fdc29b83380a5b9fc1fd0008d164004681ee20050b0dc0182c3c0060b19401c2ca90071f26e60070aab40182aae0050aacc0102ae20030abb40082bee002c0c0b11eb382842f03a860a1c829e207b801bb806d801baa0c5cc2cad0086530041824534066c058c192a06e9429ed0688000ae282bc2b01fcc0ba0e81ec101ebe54287006ed829e00abacbdd6902ca207ac020a1994f14d95901bae067814d54e81db65a607ef01fb81b0065800242b47a01fcb0e70aab8bb02c3b07acc30a1bc1bb50aba968c1eaf07732707af429bf1610da8538041ba2067d429e02733332a817c523076a1690f8df8829ea067f4007c0e51c39c90ab0b772c 0x400837066670032dba800c4ac53b50050752daac010e0729c010a0a0b8010c840103dc58019620083998c0201d53d001c30708c019206ef80182cb300707e07ca80184e5e800144e01efe0050b0a80144e031d50e010040651419a30030645f60020e6063669004cc31420f7066910066881bf30a8a4008ccc00829a50041ed0030abd00082b2f01706212b703881bc1b4f38192d48306bd96a59ca1e9d4e814ec07be81f3a))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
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
