import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,true)],[(854,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013800eba8404013600dba8204013400dba8004013200cba8404013000cba8204013000dcb730400ee00a987004012c00dcb6504012800ba86604012600ba86404012400ba8620404402a6180101100e97640403c0365d90100d00c97640402c02e5d90100a00c87600402002e1d80100600a8760040102d00261d90100000003c10b100987620400ef00dcb530400ad00987560400ab00987540400e900dcb450400e700dcb430400e300ba8460400e000ea7450400be00da7450400bc00ba7450400ba00ba7430400b800ba7410400b600a8747040077009874604007500987440400b000a76410400ae00a75410400b300b65430400b100b65410400af00965430400ad00965410400ab00865410400a900765410400a600ba93204006100987360407c0261cd01001d803194d01001d003194c81001c802d94d01001c002d94c81001b802d94c01001b002594d01001a802594c81001a002594c01001a8029d0cc100500964340401002550c010021007c1a801950d4101d0065430040000001f040261c90101c00a742704068029d08c101800a741704058029d04c101b006541304058024c8481014007321204048018c8501010006321204038014c840100800a740304000000af040194c0810070032102040000009f04000023c10000001fc1000006f040000005f04000013c1 0x1009a43f194e010099c3b194e010099437194e010098c3ad94e010098436d94e01008fc32d94e01008f42e994e01008ec3a594e01008e436594e01008dc32594e01008d42e594e01008cc59c26194e01008c45a021d94e01007d8261d0e01007b836d90e01007b032d90e01007a832590e01007a02e590e010021a6007944e026190e010031790031760021a3007804d821d90e01004d0790261d8a0100788261d4a0100780261d0a01004b86f8261d8601006f0261d4601006e8261d0601006e0261cc6010048c2618c601007b43194c601007ac2d94c601007a42594c601006b8261c8601003e426188601007ac324c8601007a4260c86010079c31cc86010079425cc86010078c318c8601007842d8c8601006fc258c8601006f4218c8601006ec6cc194c8601006e45cc150c8601003985d8261d8201005d0261d0201002fc2618c201006a43194c2010069c2d94c201006942594c201005a8261c4201002d426184201005fc194c4201004fc150c42010068c30c84201006842cc84201005fc24c84201005f420c84201005ec18c84201005e003f72d41005d803f72c41005d003b72d41005c803b72cc1005c00372e9c1005b80372e8c1005b00372e5c1005a80372e541005a00372e4c1005a4036ea5010059c032ea48100594032ea401005800372e1c1004f80372e141004f00372e0c1) (cond (Nat.blt j 3) 0x4e9bb72d024100e9372e90241003c77261024100e8372dd024100deffa9d024100de7f69d024100ddfb69d024100dd7729d024100dcfee9d024100dc7ae9d024100dbf6e9d0241002dfea1d0241002d7aa1d0241002cf6a1d024100db84c6a195024100da3b72c824100d9b72e88241002abea108241002a3aa1082410029b6a10824100ceee9d082410028ea1d08241004c2a190824100ce3f72c424100cdb72e8424100cd372d04241001e36a104241001dea1d04241001d2a10c424100ca69d0c4241001c6a1c84241001baa108424100c8e9d08424100c883faea20100c803b6ea20100bf83f2ea20100bf03b2ea20100be83aea1a0100be036ea1a0100bd832ea1a01008943fa5da010088c3b65da01008843f25da01007fc3b25da01007f43725da01007ec36e5da01007e432e5da01007e03b61da01007d83b21da01007d03721da01007c83ae1da01007c036e1da01007b832e1da010031af002223007a8ae02ea1da01007a09e03e61da01007989d83a61da01007909d03661da01007889c83261da01007809c02e61da01006f89b82a61da0100abc36ea560100aa03aea160100a9836ea160100a9032ea160100a8836ea0e0100a8032ea0e0100a8c2ea58e01009f02ea18e01006b08f0261d8e01009f42ea54e01009d82ea14e01008d8261d4e01009b43f594e01009ac3b594e01 (cond (Nat.blt j 4) 0x404b5eba74290404b3dba74290401fbfa874290401f9ea874290401f7da874290402a81f5a8754290404b0dc654290404aeb9654290404ac26fd8654290404aa26da8654290404a826da7654290401f1dc983290401e7ea873290401e5da87329040221ea763290401ffba763290402bf478dcb53290402bddba53290402bbeb953290402b9ea853290402b7fe753290402b5ed753290402b3db753290402b1fa753290402afea753290402adda753290402ab1aba8753290402abfea43290402a9eda43290402a7eba43290402a5dba43290402a3ed743290402a1db7432904027f433fa7432904027d431ea7432904027b42fda7432904027942dba74329040277175a87432904042cedcba1904042aedcb419040428dcba419040175dc98419040424dcb74190403ffeda74190403fddba7419040165da874190401f6163a8754190403fe1e1d8654190403fc1bfa8654190403fa1bfa765419040179da763190403f2fdcb2190403f0dcba21904013ddc98219040133fa87219040131ea8721904012fda8721904012da8752190401abc8652190401a9a8652190401a9a7652190403bedcb4219040122fa84219040120ea842190400feda842190403b3fa742190403b1ea742190403afda742190403adba742190400f5a8742190401a2a8642190403ae17376542190403a8edcba09040 0x772e992410179bb72d524100ef3fb69524100eebb729524100ee3fae9524100edbf6e9524100ed3b6e9524100ec96eb72e95241016e372e5524100eafb721524100ea7b6e1524100e9d6cb72e1524100e94beffa61524100e8cbf7b261524100e84bef7261524100e93b71d524100e8bb6dd524100e8169b72dd524100dfbf69d524100df3b69d524100debb29d524100de3729d524100ddbee9d524100dd3ae9d524100dcb6e9d524100dc3725d524100dbbae5d524100db36e5d524100dabf61d524100da3b61d524100d9bb21d524100d93721d524100d8bae1d524100d836e1d524100cf8aafea1d524100cf0aa7aa1d524100ce8a9f6a1d52410158bb719524101583b6d95241014f94eb72d95241014f3fa995241014ebb6995241014e3b2995241014db72995241014d36e995241014cb72595241014c3ae595241014bb6e595241014b36a595241014a8bb7b6195241014a0bafb219524101498ba77219524101490b9fae19524101488b976e19524101480b8fea195241013f8b87aa195241013f0aff6a195241013e8af72a195241013e0af771d95241013d8aef6dd95241013d0ae7e9d95241013bbb72e8a41008cff6a1ca41013abb72d0a41013a372e90a410139b72e10a41008abb6a10a41008c772610a41012f7fa9d0a41012eff69d0a41012e7b69d0a41012dfee9d0a41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1953a42b040563853a42b040561753a42b04043f87a752a0406fa654982b0406b4659872a0406b2639872a0406b0537539872a040535539842a040533539742a0404ed76b531a04046d763a41b04042d872a41b04042b875a21b040429874a21b040427873a21b040463763a21b0406b9743a21b0404bd76a531a0404bb76a521a0404b976a421a0406b54b776a321a040479652871b040479652741b0406b2477654721b040431637521a04042f637421a0406a942d637321a0404ed532b40b0403eb875a40b040427763a40b0403e7872a40b0404e5532a40b0403e3874a20b0403e0841a20b040675743a10b0403bd872a10b0403ba842a10b0404bd76a310a04066d74a210a040437652740b0403f1631740b040467621740b0403ed637520a040469617420a040467617320a0403e7637410a0403e5637210a0403affedb9890403ad63cedcb98904063afdcba49040638edcba49040636fdcb84904037afeda849040378edca84904037dfed984904037dfec984904037bedc984904037b62adcb9849040628fdcb749040623feda749040621feca7490405ffedca7490405fdfeba7490405fbfdba7490405f9edba7490405f75fadcba7490405f8dcb874904033dfea874904033bfda8749040339eda8749040337dca87490405eeedcb6490403e5edca6490403e3edba6490403e15e8 (cond (Nat.blt j 7) 0x65976d2c10018345f7865db4b040060bb2e3692c1015ef263692c100182acb7da4b040060a32db692c1001826cb5da4b0405fec75da4b0405fcb75da4b0405fa875da4b0400608b197692c1001820b65da4b0407fe965da4b0407fc5bf865da4b0407f6cb5d74b0407f865dba4a0407f665db84a0407f465db74a0405e8975cb4b0405e6875cb4b0407ee965cb4b0407ec5af865cb4b0407ea965ca4b0407e85ab865ca4b0407e65ab765ca4b0405b9a6cba4a0405b976cba4a0407e065cba4a0407be65cb94a0407bc65cb84a0407ba65cb74a0407b865c874a0405a7523985ba4b0405aa975ba4b0405a8875ba4b0407b0965ba4b0407ae571865ba4b0407ac571765ba4b0405a0875b74b0407a8965b74b04057c875b54b0407a465b874a04073e7a2659874a04077ccb6d43b040773c9d653a0404fd76ca53a04076f96c653a0404bba87e42b040772cb7da2b040770cbad42b04076ecb8d42b0404bbc98d42b0404b1a87d42b040768cb5d42b0405adb53d42b0405ab853d42b0404b3984ba2b040764654ba2b0405a5753ba2b0405a5843ba2b0404bf763b42b04057fa53b42b04057d753b42b04073263ba82a04057953ba72a0404a198ba42a04057553ba42a040471975a42b040471875a42b0404ef865a42b0404ef765a42b040469973a42b040469873a42b0404a5763a42b040565 0x7b67ea2c101ab7b27ea2c101aaf27fb628101a97a7f7228101a9f27fae28101a87a7f6e28101a8f27f6e28101a8727faa281019efa7f6a28100192cedfba8a040064abb3eea281001928dcfba8a040679cb9ed8b0400649b72faa2c1019cf727aa2c1019cf6e7aa2c1019bf27b6e281019b727b6a2810018fadceba8a040063e199f67aea2810018f6667c9eba8a040667063db2e76a2c10018f2663c9dba8a040063cb72fa9ec10018f0cb8da7b040063bb72fa9ac10018eccb9da6b040063ab2f6a1a810018e8cbdb76a0400639b2f69da8101fd018e4cbd876a0407f2c9d876a0407f0b9d876a04062998edb5a040062f32e75d6c10018bacbda85a04067f86db75a040062db2f69d6810018b4cbd875a04067986cba5a04067786cb75a04067586ca75a040062aa5aea1681019c61ae9d6810018a8dcbfe4b0405f5c98fe4b0400628769ff92c100187fba7fe4b0406755e9985fe4b040061efa9ff52c10178ea1ff52c100187adcbfa4b0405e7c98ed4b040061cf29fb52c1016eea1fb52c10199d6f6617b52c1019aa5d7b52c1001872c65ed4b040061c2597b52c100186adcbea4b0405b5d98ea4b0405b5c98ea4b040061a3597a92c1001866c65ea4b04006192d97a92c1018d21bae9281018c72176d2c1018bd69e6176d2c1018cb1d76d2c1018c25d76d2c1018ba1d76d2c1001836)) (cond (Nat.blt j 9) 0x5ed991225b212656e27206b1c197b95b874a043f2d4e010954218047a5ba64ed50a81061c006ed3f33f53fb0f70650660fcb958053884b12065e5ff1598182e19dd82e9d4e011eb46948bad36003690941315420a0441c258c420132a00fd4d5614bd7f71271c1508420106f52a874da2b06e769d681eda210905d4e886c10018270075325052d81834632071141862764edd0a81756ec6d4be54dd04281eda41090404b2065a5ff8faae76a1a810fb1ee769da812baeda420907a90842411e0d87ea4b043fb61a010018f463beda42190562ac3806f90fedb88052d03f2e1a010629ddb43fb6e60100feda4043fb69a010feda78043fb6a20178036a1c415794b346b7750fea86805ea1cd0ee93e8ec98f84d90243f2e5a010fcb938051f9ff1ee1110a2c25948601a65d42b04046572f0609d4dc8428193b872a056ec037807a4803b61d417655334790e5721098421804ac9372606099485d02c1ed42109042e548601a95d42b0407e143b7790075321053f1e89c918e9788c5d08281537421a05fc800fecb58043fb2da010fecb98053f10e82c0da81f802d94d817e500da877051e90c9ec9581bf1cf0e89388e82e72a1a81537420a043fb6a60173362f467639842a05bb80065b372ffaac100196adcbfdab040065a372fb6ac1001969dceba9a0406b5db9fe8b0406b1ec9fd8b0406ad (cond (Nat.blt j 10) 0x425d48601060802f83f43ff6e1cca41063bc187d0fd015d9a4e865db801084141061cc21b30b8061c54954b41b9ed407e476c061c92805f1ea1480036a614165a060ac9d5fb6da95a0403b691410bc0f2371373b97d42b04025d4d81062a4dace062b6db61ce81b6d853a0430667ad254976e1d02411818680ec1005cdb5d8c18694fbed874090418667f20ea36e098521806db69d681b85d42b0761790ac10cb853807f9084241cbfda8a046f4036eb63d42b05cd432d8c601639721a0400fedc98052bc3fb70e010638018be5b835ff8af11a1ab0591dc032e58e0100cb9640539802618c01365639742a058e5d4a817efb97da4b06db6a16810a02cca4cdc036a18817bcb6d875a042614c20107b0aded87219040062d019247ea4f8524162066f432e54e01410ec1cee76a1681081ccb32c4c1e5f988c00061fc18ab062c4196a6294a907800a87510618e90ac13217b30cb8638040259490106acbfed8a04258842010694ff862a41b06cf618a81005881a72ff69e815a5321fda421904a228fea4219041a81a40066e13d01872005430204187b673061a5ff5f9da8c19e0669066c01901a8886e57692c17b6009542404032dd901cbfed6a0425484201cbfea7a058dffa90c241c3d652a046c400634f6063a9ec03fb6de015210640fcb768041881812f06060f9fc9ef09d19e019a5 0x15ba069fc1a7d00b76510402e1944100b86530419650648418ad0fdb5380419320feb758043f6e160100cb864048ac03b6ddc100edb85055fd79c18776b6faa1a811ea6660fdb958043f6e4e0100b95330491b7cbfea8a043f254e010f814280d066131384a85c0f08b844ac4d113bf493063f4066077c93b540a043e03f24c20106598f12d0bc0018e3062b5aa72575d2c12ec0f40f57bc065900069edba418ef0054312045062a81a737b467edb5ea4b049ee4ed506813640c93108040061d87e15b818665b6063a8192e0698c1d7b61d0641684954c5d02c10fd1630b6310807fa9042410ba863a41b04ebf27618e8193b652a0418eb01fe803aa1d415b967f1e9061f538400fedca8043fb6ce010fedb68042f43f84816f42f02003123cbfedaa056d5ed405ae0668818680725205766430800c39988d7f43d890019f5061d0cb04ac1a3d068e4186e5e666a1be0f007e6240af0bc012dc6cdefd4dce1dab59957ed4ed1097531804025d4c810097534042e0798789107a06e37c0ab0ee0bd0be0e4097310804f94f85a639751a0419c04b113b61d0a410800711bd060ec006398187e127060a86a9ed825d0860112806c063e418ad0985318041b01b8e8bb61cca410e5062944940063895f81972060e159839c1dc036a18016a12a37bd0cb86180401508401533db87429061a908681)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x1763072db8ea7b04fb01b80064ec19bb2a15ab07e4402e98c8100a863705dec1dd90fdb618056d9798d0fa12c008532105bbc906cedba429058e90868183a421a043e11c8197809831080402e184810ef86ba53a054c6902c100efcef43fae1a01065e0192a00edb8704a943997e47c018f100192c66c06a07d301bc3f6d8e01061849c41bdedd41a72818735ef0c19c6c8ef4eeccecf745d36dfa92c12c59818a607d001e969e4ee94a812159a4ee90a8170036e91416830628182b6466063a802e1d4c1716dc3a896d09419e50019240624626605aa00b8632051135065fc00730fdb9680488cc22763b063f569fb6e1d24106988eba4ee14a8196b875a043f6dda01dba421907b6e90641852a41b050a96b02dd486010018f8065e16063f81aa54419b4065a003254d011b27f6da811fcc9fdb5a0403258d0157a07096b853a045d90c40065c9680b0098536041963066b48dd4bd5bd5060e56d497c5d83f6e0e01061a83f6e1a013312f983ba52a04df89f85d7b6d08641edba409050b1486902c1062bc2c21d6d0ac100196900953230418305ac0b6064f81aed0fc92180419a300421030419360fae908641168373169063848f40063917e01a402a195415714210f53fbc9da42a041fc193ec9d873a044fc1aa85ad96ba75a0418a4753a41b0400638018be22400edba50403b6d941 (cond (Nat.blt j 13) 0x6e5f90ac11ad001a2e2292f40f25f6066a8c981b8a234232769da814e7017a83b50e840e1001a352f10ef0605e90698c988b2b0f61ca810c19a60eb438753a40b042f800698019ee068c8bb83b17c1799ad01a0400a4215043a52e4cdc6ec1e86f41ec6f9aef0f618a8100bac2ad0d41e3276e1a81078dbfea8a0489c48c49888002e84f60a8432430075065f81d8be86b8006cf819f9065ac1a2b063bf276e5a81146506953a0aa3ae5d0641b97ea4b053c87ec4840063f58ac495af59d41869741961065e5dbc2f83fae5a010db963804d2c823e081b38067cd38c97eb2320018fa284899c8193e76c00eda8004ac6da75a071b61d68132d081a3722e4bf1a3019b819ae23216f16aa85e42b040066e84c4573c0018f34bb4390fb66b064ddd95fcc9805b0ca4c9f2769d6810e60019fb17cc6da85a05ce00667064cdcd52e71b6e56817be43406cac19f8066d01938225067988c403f25901061fc5988e8c840063b0a9098803aa1cc10f366300fe87505dc0192e734065bb6e79d6c15b16f12ad062e45dff6e5d2414b600ab42ac2a819392d6bc52ab27f00db9650418b66ee065cbb6e5d24106bd92cfb6e5524117200aa429c29819351d6ad95b3063241aa700ba86007276a1a8100ba760041c8193c0640613ee0635f22dcd91c25add4e8163b752a0419ba0019e306584fdc1b6c 0x569d4cd4bc1b419f51425d482011fe1fa0fc963804491c95294be41a67104b1ba614a902c1065c83e19f80065d5233b6bb47f6b90feb938043e8193c00c9734043e8bd41a636e50f5065bd9ec0065c81b3a066d8f5303381360ac0a7065803009765605addad5bf41d81939243fcbcd9e5b8c196d001970068d19f819b4354b802614d01069853fccd44cd8b48fda9c6906d01a65527087d54a47063019b01aae0699896b86ba509cc196886db83a051e448048848c0067fccc84c1f9819b00075423042942801939519a59e49800150848157a068b893620c963180450b426b23a47397ba43a07f688424117a23917d615871b61ce8100196500a8755054893d06846a456aa96ba53a041a00066981f0ca1981ab1ab880b62e0064f02d4192a46e0b26a6fdba429054e908681173001a3f32512362766d007532305ed062a1069c81a2417b3fa06f0687b84fc0a926085ba43a049ff1b6e1681067f803f6e141fd873290407af2ff5f700fdba5043f01b5881c00dcb910599463f306806123e4f54f71e23670600aa061ddfbcdb42ac8d1bac8d42068cc6e4c066cca077069bd3a521eb1ee1ed001a361e1231081a7626d4fe1e2009c46b86a46b361f90ac1c6d853a053ec1a2b00be03d819c192006dbc1a3c067e0197c068a880639056be1c19976121b727feb9740904d944c86a8318c4201)) (cond (Nat.blt j 15) 0x4da03fb65a0100db8620419b000da960053dcfddcaffae906416fe5a60775b8963a41b042e41bc000eda4304b9d294ba003a81a600fedb1043d819af00edba30403fae941070f018eb0639dee418e30074213041972feba42904b909e53e7ae7e9ec106bd13b11f81c25068e03ae54e010b82e03b30af1202674f595b872a041a2e27d27c062d10c0a800066e41c2d37f17d0f306bf43b8806afc1a79069cc1a3d4f5071a018f907098183f070881ae7068d45b8036a1d41060c9d2763b00f84ea4e847a061e9fb3276dda810b42bcdbfea7a043ec9ed3c0a801a2a0954108049d4a849dc01d040c1065a10abb61c424106bac9d89e56ec03781760ec0e7066801af6060f950074326041c2e064bc18bd7b90fc1234e14bb00db964041a3c0b50b6123068881be1eb9732907ae5d0a41122eb8742904025d0c011e5066a036e50e0117e7a52818210b5069c442ee53a8ac1414e50868138010d539741a055ffb6e886411d4809ec0eb9542906e7a9d68127827c100067986d46d9eb89d072771b82003a90941fea2109055e15e98e5d0681681c003641626660b80b3065b019c1ae263c0a20600678860e94ae4a84aa0f10c97538046c419790f10db9538045bdba0dd01a26067e01bad4aa0a1b95ea4b048dc6dd0c97da4b040065e4cfc4f58dc9a5ac419bd582cc2b81967063529201c225ab (cond (Nat.blt j 16) 0x107b073168068841d003fb2c4107106bb01910a81aae0fec96804800eba43041b92914e94f93b13c04d81c6d06ce81a01b282b537dc97ea4b0765fa92c1067802c81b66365379c3d972a059ce5cae86c1feba109040710881aa63f01ee07206a13f0f406b06c7282e64c1a6e5ba18ab03883258c2015376371be064072e041bf67996ba52a0432588601001b3e6a00fd5fa001a253eb0660672e1069a56d43887a41944e819f37330c1b65075210804aa8c52e1ab7c00688c1b232bf0699c3817856cd63e91e73819f5138067c5c85cc46f8d809f08985c63d42b043c02f41cab2795ba0b327606be14b25ee94e811b600a5325046d80068f4031d8c4106bd81af22a4196d94a06941ae01b362c0a90ef317520a040070e43194860106bcea1484241639852a040067dc1af8067e0ad002a108c13bd1bb00eda4704fb81a7206791ad02e4186c5b65ae1201b70b106c801abc0fc06bb96f8d8c02a1c941064b418a9008740304021d04c11f42f00e41f65e732a27133097ba42a0558069d8e608681821a40b040069c4ed46cdadd73c4902e5045ab5bf4c00fea4504aa847a22611ee73a06a981a325ae00a765504226f1ae06bec1a692ea12d0e157f2f32a106c94a8c3a0a907c00738068c02dd6a83f41c2906bd81ae45b42780b93232650019f13b130b1af6bb06985dbdaa403b661411b82ef 0x4db8006cd81b3906dfc4e401d90841087421805ac42590860176806d904e0dcc182c1e0c96da4b041b693313a1371001a7d06b2a83e22a72fe4642622ff06c0e60be1b3069b02fdcf1df1eb01ce55ba060a9d981b819418890ba7218044f42e0029d08410a66ac18efc4f54e10868106afcdac4b01ec1abd62b7b37bf0c97318041f1ce908681c6da73a04006cf4ad06a18d4006dd81b29072f56c9d69a88ae10f08e82d86ac5801822241aea7f4069902dc2e16a16996802e90860100db76004036e1801073b83fb5da013772b73b3104a0ab9a882063a0ed41ba606ce14b85f0dd0ac0ed01b34001ab52a40f52a67bd063fea4209043c0d883c4a985859a84ac04352330af1a4139072d9fec032e598106b896a818fa0af0b000874230419eb2a606194606ac4a803c4a881879dc9742904cf8a88413dc6d743a0449b5d3a8ac16640eb001cb05a50eb2e76612c3a80072bd69019e622c0a817d068d82a42a818be172072941b7206cb87067c83feba2090578483390e913800029c80c16a5531720b058e610681134001cb6320072a55f818ee004310104cf84c98e4afc2f038a5d2e8ac1c97ea2b04325d0e010001d08481067b0021d0941015d8cbc210842010042102041864061997f018300984108041a7b06d841923008741704db4021c8441008f8de08f4ad0fe87e0ad43fb71a01))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x43210820106107080fbc1cf7edc8419043fc006fc01b723eb76e701c6875ea1ac04913f0181f074dd2b81bec15dc81ab20cba76804e85a841a3500c863205089142a061a81c2a93c652a040075a41ba60cba42805e067f61d2e82c101d9c1c615865bf5bd601d3006fdd29c1be5eba4209057e0406e88021d0981069ec19ed0708f723a9ec1600763070f52dca4219056e935bc0fdc768041dd41cf9b71fa92c1b87ea4b058f1d0a81dceb86a043f718e01001bf93f493c742a04eeb87219061cad06c1dc7eb4b07b71d064122bfeb410904ed0006ed81ab606ad4ec5cd0032e4c81070b43f72a60176c73c00eca8004aecb061ccae81869064e41925069d41b270fdc868041b3696ca75a05ccfb721d241067f01bbe0cecc1bec3e793c872a04197f0196e90a812273e106fa4fa4006ab01aab25ca81c240feca980403b729c106fc1ce11c1180ff9da0ac803aa1141061a41821064bc1a6b06d841aed06cb5cac18fb77176d067d47a43ac1b3306c9478c1cba26a1beedc9549046b84066a19d0fd44b41be83ab3e495ba42a0432548601001aa506e95ff41b3d3e6062fc1b672ad064ac1b29062b41ae93e03e8067f41bb93e7001aa42ae32507232446a3e82ad2680ec0e40e50e61b916e0711c1cef326129081d2106288187e0e80ed5b45b206c811f079068418b82721e93702bd (cond (Nat.blt j 19) 0x52a419f0ec87429041be901f881cbc0b1060c83f725a010fdc938043f72560100cb9620523020739881c1b3c06ed13f81c42bc9636001db37bd06cbc19ed064adf859b41c2933a4a2120075882ed3cc1b3b874ba2b041be206791d0ee86c152566195cb74a041baa428dcea86a04196f0067b8072c829c1828072801ce006bf0032e998106cd4196d06eb50b90941a8183b7290a412a300ba425041c18ac8071941c214304a20dba75804193801ecc1cad0a27ed06de48067cc1961062b4a37742a4e9063b53cc1b31073d418756610737b70619419c31d4c6010c75218065b1d4e81736875ba2b041abae88424142272c423001b2f7ad0729c1f1f9ca06dcc329d4e011eb062993881b2a63a7b01dbb03060c93b25b214e81061b41c297db9c0062913801b286387ae7aa072901e418240fdc858041b2100c8751057e21f2e9681060e418f96ab06766b0018a04bc06c918d1e981ca007542f0652e45e26204e600dc87604194006c941a367a4071f81cc1c6c0714ba3c4c0021084c106adc1881c615fb93c542a064f2e0a81072edb821905380af870954208044623c5db84a041d3f0fdc53804006bf5d904a0ae98b86eb84209043cc9c0095cb84a06572e9281842ba1b0419a7001bfa06e9c1af4776071c01940210c9410cb84380402e190417e106da4648d5eb5e900421070426108201 0x40060d01d2e12c12d07355b98197656a3a2070a91a41bb230a4681d1c81dad62663063cb42a043fb18e0162c0708b73a9da810f5dcfeb6a04197ceb8fa7b040072c09cc1bac141c720cb421804032e11015fe1c4fd3a41db30714f14f0073880070b41cad270065b55841ba9873b42b041c6e060a81d241221230692daf0de0da802e90981068841d7a4a60065321041cea072981df9077c46bc1dbb6e66b86a86ac06d00cb960041abb00b8423045e02fd390ff05091904e53ad3a81cbc017ef257a92c17720dc953804076285ba42a04fec007289c98a067e01d7147d076841d77060918060d06060981bb606d91d89d816b032e9d6013f93be6c1ae7060ed3904531dcfeb8a056e0193a433432073812f0fe4fd2e1790ac1001c7e075f402dd08c1067cc1d6c3ba4e07214783037214e01072f12e0fc321790ac185cb42a04fcd6b007f7073c43bcc06cdd4ed4dc5a41b6f286075e0182b09bf45401c7507780006cb81a74feb4219059a514b21fad2c106a801c3001be44001d6f5f06723c03b2198106efc0075c48060910915f037218e01014b81b665321600fec958041b2d0668c1a3106dfdfb41ce70e500ecba10419e4070b01d3d3b043a3e2075075b418201c1aa2064f802e900c175b421a0402e908c11f696cb75a05bf025948201014a84e18e98e03fb21a01070c723ae9e81)) (cond (Nat.blt j 21) 0x1074a01ca60984318041b3d0e55e9725005f4187e075e05d85dc5d42f419c1be256e096d03001bff4270638c1b3b074940072c01cfe07098b841bfa07317b061f01d761741751730bb06506f815b01aac07d4c1c740669140b807406fb95078dc1cf07a20e4071b1c801dd2edc832904032e0d81281b41812e0032e1d81721dc8ea4b059c84e9bf8032610c106607a7e563c842a041d01d38073d3e908424196c873a07adfe92c11e5c9eb75a040073cc1bef681bb506c941871075ac5a45a82c01c81a69077893b8ad81e707b373ba42a04b072b1ef002e1d0c112806d0628c47b996cb73a041d301e052cc9ea85a0518c1b0007280307190186c075985905942ac1bb053c065c16e81c62077a51c0a3af2c48cc340073b41c7f16a162502cc1c3b06fa4186b0759458c5902a81b002e99141071881bae53a065b96e01c74077e418e0071801a7a06bf8197200ca860042941841de606eecaba5ced0ac10788c1cbc4e5074e01be0381e677aa77683ba42a061ee90a8107288032d4d0100cb83205ec03f49ac58067ae4680dc963804e9b27aa1a810f90fec93804032e4c01001ce1068dc1db04bc074841cbd4fd96dc83a050d0365486011f77367aa168100e479076d321fa92c15a4071d9b81d0ae86c1001838074c84c04c41dd96ea065e95b8032e18811373faa28152600dc86405ad41c25 (cond (Nat.blt j 22) 0x432e94a017fa060912bc1daa4200079818e7077846fc7806f84983c41a81a3973b123081ac65fd016d82070a81a28001d675b532a0b0578070f42c4372186010f6441cb4074a1d90406b881eb3073a8488242217f5a95a8075e804a94f7201da5001d64071901c60068d1cd83f818e2076f06e86ec4843b01aba078ccc9ca541c78070981a7845d8803ae914100ba4270403ae88c13460e10698fae9cca4100a8733041d210dff53a91f168bad084241075f8c4f00bf0ee0041765a057f075c40074f01ab807aa41ce000feba1041ab12fe7fbfba4219045cd4bcaed4cc1d6e103721d6010baeb8732904ab01cfa57a03b21cca410f2073e15e00063bc9e42d5fd4006fd8b072a01c30079c41d3e073e81ca2074b01f83082d45d818ee26f6643f6001aaf07a801cb7070bc19ed2a74e657e4e516c001e2d7620cba438042c45cc1aa906a85aac284280006881c887072901c2c062b81da81a61a70ed075f819fc062c88760141c7e17200dc966040372590100db96205dc41e780a90ef4e907891a9c1ec1f019f707d001d2c070a0bbc19f8873ba2b041ced067edbf4032e1981071f9e9002e9080100cba47041ab606ce9ca9e9870eb093d15ac5074f01cf27a056a6fc1b91f80a20019f76f90e14e3421ba0b044b99f81ac1d660730dc873804e30053f567842ba0b041d37565001e27 0x41d6b076e81f216d307888d381eb9301a7c5e9501e2000fedc6041977065cd9e4bc40372580196dba5a065b2d4e817a616d00b5325041be906a95b9c18018e9060e4183786a753a0418819ec96da73a069ced0ac1064a01de44f686a521a054a81800075851241df807abffb2dd2411c1f2c00ba54107fb2d5241071bc753f0619c1db5075c46fc1f3e062f4196766b0728c4f5dfdadc1e7e06f85d4ed02c1edc421904e073be1d710ac1063e818b8075e15500071ac183b069ad6e01ce12803fb7101077c003fb2d410779c1de50778c19484201538061801dae1b80648019606666640fed938044d5dddabc1b35752b41b069cad06c183a752a064f69ca81066e40072807f418fe077e07d87dc7d41c6c13d601ce45019f8066e98d01c7c7b47ac7b8064881974071890070d99818f8ae01c76067b9db85e03fb20e0113906ecc1b2f069bdac4182100b7403050d44d07076f81dbc27b060e20f2d4a81a52b41b07fad48641220f294a81dcaeb5b040063a01d6686cb52a05486d02c1062901d3a86ca53a0549c196d075c43729da0196da53a041877061d769790ac14eb001c71067a58941c6d77d063cc19e31419b11a3061dc40f20719c19bf73f12b06e941a61125127062a41875060ac1d79076c61b2e8e81ba3e42b05a853a00071b802a1d4c1066b45fc1967feba40904ac25f2e9681))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1075801e62078f99b90c41c2e098fc3e41e30077998f8182a2ad0f076e334001f01d018c766906ea4197d060ac1e630750fd6af073dc523d075a41ae77fd061e43e81e61067b41d71069f5b9c1d6f069e4aa58819b419796221252235b7078ed7fc3d9eb86a05db01d74667060a15f00078d41e81c85065ec18599c3edab41cf5060941d3d06e9c1d4cc507b9872ba1b041e2662f03fae1d241166075e81b7a001da7076741b81e7b073c4512a06085fcdfbc032e9901074e01d62dceca6a041d670e200feca5040072cc1b2507206a078e41ad95469ccd41ae16b16af7e306d3290739c4ecb69efd7d9f841d35077fca078b57998a290ae86c117a105c10753a10b04600ba103046071c0006ddc1bf7075c58e361fad2c1a42b10b064f61ca81071b21cb2c6c1001a4184c17e06ae01e3006232c6a67ba1326a832045ee01f2f077901db2072f9ed81d2c00dc862057b05dc3fb656011b0072a01afa3ae90842415b1628107dc1b6f071841d695b7216e01c37863a21b06886c82c1001d642f606c896ef63ae9e8100ba213065761d28106e9e1d32cac1001d6e076f5e581e2541107af0f071fc1a7d673072a41a7f5ec5c5077fd5381dbb076e41db507c901efa068e4413d1ef061f418e1074841c003b6e84167c67a2f4072c8519d91ea87fdb4219041bef6ed1c183d53406606906a062f40 (cond (Nat.blt j 25) 0x1fb87429055e89201d7ffedba2905ff0034186500eb864041da42a8074b36908424113db87da4b06e1fe92c10edb86807b7ee1a81edbfa4b041d7665db42a05fcc4a3fb6e824100307f9000000fc1002a82002841c01e70079b81e6a0a25019fa67a070e81bb606bd019aa678676075f90f4183812a06aa9af9af1bd01d24075f0183406a981de0075b0ad98b5226a075d8182a0629849c8fc93403f690c115d9d8ac406233f3c037254810fa7e66621e863a12165cb42a040078902941f41b106721266b8074801bb2066981834079b01f8e266075c81af00609818a212313414913076400fea43047981c3523a060bc1dbb6640f9077941d67061fdae41e69079959d50e0a775d9eb75a041d7c0ff060c08a90a018ee66f17e079883f58fa572d0a81163002841e41a0c66e1226b4073f01c3206eb819a2060c01e6807a289881d6e06bb01822061f83fc8dc182c076e01828079981e62672435139063a8e949e831c1d7a060b909818e8079818f15d05885fb67ae1681001fc1dc198a66c1206b2073e81c3006eb019a0060b81e66078209801d6c06ba81820061f03f48d4182a076d819f0075d01aa06ea075c81e64079819c10cc1e8cd8036e4c810f1270060ac0077f01f41d4190866a0fe6b0073e01ae806ea8197e060b01e64076188f81d6a7fe061e83ec6fc1828076d18f43c81dbe 0x41f3b7a377d061a7fb61d241064f81df8cbed86a046d5bcb61fe92c1ecfd86a0400a0079c81eae07107ca018ba07e8c1fef334070076901da207c90f077b19e01bb406c881afe06be12075f13101d26259e8197e67b06690306f061801ad8edd4681067001b019dbb41abc068001f41f21077a41af5075e41aff06ec41e6f07fb02dd08601066d19dd9d8306bfda4209041a4195ba80060e818320cb753804007fd01e01f26cba2109041efb06bbc1d7306be41bab07a94d8c1ead63d1c1e6907f981cfd6716721019bfb688641060e0cb65da2b05dcc1df10018803b6a1016e2075b5d671435001fee07207bd81ea033e079981ea86380074305041df10798c1fe007f881bef57a6bc66c58021d084106df81ba2581b6cedbfa8b043b6dda01490060e0e1445b067f61d0a4166b06eafa7f61a8115980818006b2c0288414107dac1dea07ca81fbb077912063b18edc868163d1bfb68824142a95eda4a07a7f69e810fe9538040b74da2b0418b30cb7438040065958ee886812c801f398e0d6ae250841b636600eda758040741bbb07b87721d0a410ec8758041b6d07ba48d01cb7064ec193f6600668d8ee106810edb6380442070eda76805a9c1b3cecfda8a04007cddff1cc81db20150ecb758057f72fb6a281076bffb690a417f80018653ad075f59f00401868074c01864075f0467b1fb)) (cond (Nat.blt j 27) 0x1077f8ca5f6bd4557800f70f90edc86804193007cb828692ba1039d65e47bc0e6603c5a077f321fb52c16c192bdb87219041e6273500906eec1d2d6bd0a198c062bc1e710dee42bc03fb25010b0003cc1d27064ac192d079dc1f290a19003fb69416b60c1df633a3727ae1a81553003c018b6062a01e7407c98286107dd818a40a206c0a3c9edb6a041d9172e76295cb72a047068f08003ac3b41d2107cc41927079c41f23594d5f942f03b724e010edc958041e67c87da4b0418a293cb72a04d101ded077ac187d065073bc1ec1f01c1ca1cf2dcb686c1068dbfb6842410039818fe063e82f41e320bf725fedba19043d800e2077ac3901f3e07d90b329063893981e6807be82835681bae06d981a7206ac81ca800da423041dad076a41e2f00edba705b9ffb5086417200edb93804182e072e9bf9be48941aaa5eb0ec9538043b2e1a0195c872a07b2ff6ac122927e001e750b90bb07cec3b72a60107ba01aac1f7078e01eac6fe6f60ab6d8a933c2c0cd81974078d83b2a1a010eda868041f6e06a985727cbeda6a072faa1a816f306093fb50824100196e141e28c65d42b0597290a811bb2bf52c103b3ea1a81ecfda6a05fd1baff5084241001db307598036a1141b8eda4a0450cb84280400a8068d81a64081f9acc32f0076b003230658c1e237a3002981d60061c0183a65b842a041e21 (cond (Nat.blt j 28) 0x106fa01f6607af028a907eb032765a006100edc9404335dccbdc414c004d81faa060881f6c07d91207de8196e0a2941f3a0a29c1bfc7b80ed953804b7712f56f10075213041d30007520305bc45081e37078d41fb70e50745b57731226f6604843e5e883f4013207e981afc0750cb862805bb0a85bc1baca6f406f5fd7f507607112a2772f36f6e1c82413aa004b5fec1faf07607d94b0758c1f730659c196907acc037290c1064b17065081a4494ea14cc18c012d078c41e2f0bf0e006e73163b76d0639418f3069e517c3ed4273067065066004a84b01f62201d6007dc0196607ac01d55d0184e816b9cc03ec18e40630643a60748819c1a78078b81982f81942fc007b944a44ac1f3907d841fa50711c1d3f07dbc9a01ea90a1e81f2f07abcb6f6074a594a906c1074a81a3c074993077d01df2073bb721d0641079d41c95c4182177cfeda41905d07a9018ee3a2652ba1b0418818c1db3078ac3bc1a75062ed8ee10a81002828722074210804fd41c62071801c38070d82e90420133d7fb079bc28aa079fdd88029c8441066901cf4001ebf0ff0a1c92b8e8c1f7b07e841a01939064ec1f37074e41d353666e93a895b742a0418fe95dba4a0656d90a811db11db43b2dda01060062d41ae76e046c0e7077e41b75dc87219041e6873b003e443c1be1074cdb8c1f310a1b0377fecbfa8b05c 0x12e1863d42b0418e90bb001fe2069a81ebc0a0901fec06db01cac7e206ff01ee6074f81b68071901fbc07ef82f41b6463b872a05ee43b2d8e01601c2007fc01b307ea07eb01efe77d070b01c32659842a041e270ec96380402d94901ecfda9a042d8842010fecb38058a610681b3c962a04007be41f2d079fc1f7d07e941ac1da33f607bd42835009765104183a441fea2c1870301c2e19eb55527210a041eb90097526065edd0a8197b642a05284ca81be2064b01c01e6672d7b9134001f27079e418353061c1c2907bbddc41fe50a2e9bfc1f7707dfc1941d7d3f0076841fad0668423290688c1d6973473106a06c73006f0ac201b33001e7a16807ba8282a060d0b1403725dc1070d41f7507bb418690e45aa00db985041f7c06207ea9406ae9c89c907081930064b01ee26740e4180079d4594183100dcb90040372614107ba5dac1f797c1fa7065ec28b207d9d20799c213106bfc4c9db01a2500182e7b10ecb9380578de85c901984ac1e3d00580286307fb8df819662e8079901eb437cda75209044d8512e7220608c72a5004f04f81f6c07dd1a075c828ad0a3e9ce41fa20a1841ee20a08828af1c1e2837c065925f2e928106584ddc1c2307ac4025d0901074a9ef803b1d901097210804640be8dd8806f060a0c1296fd7feecfda7a049fc007bc84d89d41eb6060901fb807f))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x1077b0032a4c8143b069bd0071e4917a201a7fdb75219041f323a506ab81da46af06d981bae07aaa4f2e8a810cba638072dfb52c163a210a04aba2d41b0401e0fedba49045ca4e9d4a8193b752a041b370709c1bf93f70e10f506f941d77cbaed4b06dcb506c163c52a410a07fb504241006e0196807ff01ffe07bd81e780dba76807fb6dd241fedb419065b6dd68123a23993ca72a048e81bf7006c019e8963b42b043076d58f819a9061fcc006b86c019f407790187c07aa1ceccc1ce912dcf658e90ac1061f58f0217e772061cc1ea14a70730f4006b8187c067c81de273b060c1cf41964065d83b6e5a010608803b6590113e0e83bc07bf0197c00187707fcc28770a1941e750f40628d7d01f271dea02735141e7d06cfc182f060801db1001b72067819cffb2e9241cba4219041a700ac441ef406f901a605f300694c9dcc43b725a01100072f41a271bfb2e8a410068c1feb069cc1db773053207c6f7069fc38c1ab25f50ac1001ea91a10a0ad3c81c6b0708c1b6f072cc1ff3079ac1f6107bb41f9fa41b73073f43a43075ec19f97e006e0e107edc89018ed066dcfe4b06ce418eb0ecb968051e0394007a981ea717f0a0ac2821070fc1cb107c071a41e6900da873043ec1b6c0f407f881fe6066d81a6e1438c1838360728066d01f2208b90fc8fe18802a02f82f0017d07b8727b61a81 (cond (Nat.blt j 31) 0x10a2a41c428770c1a65068adee42a820028419e4078d018a3008ac8b5be41bbb06f069941fb1085898c99d46fc1cf3008b05a01bb00a5f429a55aa942ba1b05bdc1bb907c8428a522806d0a1bd40bd974ba0b04025d09810f01428f50c1feb0074206043f40227078ccdd45edfa76a0419f807dd80225073ac1e3b1b7241f2723646447f07f9c1e31373dc8fa7b07b6fe9ec1c6db74a0419f400fdc64041f6f008807f828640a1d01ee807b8018ee074f003fb6d411347fc6c1e3527fae8864193c642a0430688f1bae928107dc000a5dc7e47ec18e91300a0fc286f0a2ad207b8c1d377f8460067ec3b71da0107ae9600ba42105ad419a393c752a04029084c1260fedb21905ef028fd2e5062a81ef0875db2b041f61060d04fedb109048c9d0ec42c1061981f7f0789c01f00a19828a2250dc19f00fb0638049e90b6c6c1872db1b051a849f236e9e8107dec1da1007b81cb4061c01d2a7eb072e028ac0a0d9f06891d10197e099eceb01eae6aa007ac7b41cb3061bc28350a2ac1d297ea072dde703066d41ca50688c1a310a0c5e9c1ffd06dbc2068078062ec18b13c39818af12e06ba41cb1060b5ea01bb7001f7407c807a87b028347a607ff01b6e06a989bc1aae072c8186e0a2a81d287e9072d9d6c3b658e01068a41a21062dc1cb70edca8804032a614100a865304282c071f019e00fd 0x107da87b0d9018b00a0c000a1b49948d068c29e8408b81df52c1ff10a0e42074bc1ce7074ec1d7707cbc282507ec418ad074fc18ae062c018a8076a428a10a0dc283506ff4282f069ec1ced062bcf943986c46a819af53d00990286c23322d00dba77041d3372f1ac341b7b0a0bc5074f76e90824147c06ef81cac0a1f0add8b418addba732904287d86a731a0418aa008fc28677a322e0648c1f31064ac1f370a788a228141b737a9077bc1feb069dc1a711232387ac0a38418a8101cb7dc8732907721d024107ea428271a3062a01a730a1e5fa0ef42f818a75351e31a2008f028640a6fc722b225da72109041b6f7a50649c1f33069b5ea018a4063fc1f2d77f0ff069cc1b730a09c7801deb07f9c1f370c1f3f17e072dded1ea41fa71a10a09418a696c875a042876532062905fc78000a4f03ae9da011a10649032261bb13c0b92ad079e81a6e1e70019232200779c1fe37230758c1d3b471074c41a6f2300a2e5e887f01f3b07ccc89488418a6008d818330a42108044c94981d73075c41eff07bf41d2f18222417e1fe0759c1de507f84007fbc1f3b075c01efe075c801d509410a7bc28711a91fe063fc1fad07cac1ab5078941b3906e941fbf0e506ccc1a6909741080429b6e5d0a41008c088dbf07fc2060b41d6e06ac87ec1faa008bc8b428a1122068bd6067b41a2d13806ecc1f25)) (cond (Nat.blt j 33) 0x41f6f075ac192707dcd18cc07d953068c41e6f0a6801973120069f428bb0a62e97ef7f20a1ddea01de107cec187f0a0c4607cae90ac82c1064e018effedb209041f7d07fbc2bc02a02a2251801f6240297d065c03f41a7a0a2e028cb981a7c1ab068a028740a7c41d7c07db01dbe07ef91d05061f4187ca85310907ee9082410ec8538041935009f02979065b03e41a760a7b428a2069e069c1bb60d2e01e3007698282a064d321f6d2c107de40077901ba00aefba2109041f77064c4027a2780a2881d7407d901d6407990292807df81f3e43846c07881966272700dba430429ee0647e3268542825dba210904193c06df01f6a111069c81a6c1a17e50638430a18821418e207f9028b40638c07e223c3c1f730197e407dc8e001f3f076c428f34f356d18186f0a19c1b7d141de1009d01d6e0a4881f7807ce10c81bac26322207db86f41db00658028f4064e1f068881cf0fedb429041f333c1df9498ec1bef0a2b4a4f156b10186d0a1961a94c68196cba5a041dbd009c0186b06f825b290e8196cba3a07293b4ac1ba3d21b07fb48424103b3f6e281fecb429041f64068f802670a1bdeac8d830a4cc1d31064ac1f39064cc1f3f078cdec5ccc1aa1069e44ac7e9ed018b00818b207ecc1a7b07dac8d47ac3a01a7d009988d4192a064c828a20a0e02836069f01cee3e60e753e2341ab0e3 (cond (Nat.blt j 34) 0x137032200dbc19f100db81a2200db45ac036ced9fa7b04036aed8fa7b04036836200d9fb6bf52c100d94d800364073a003631a500d881cf400d846b00360073f0033f2bc00cfbfb6d524100cf01d3a00ceccb8033a0e800ce4ca0033827400cdc68c033622f00cd4b80033427400ccccc00332fedb409040330feda40904032e2e700cb49e4032c26600cac5cc032827100c9c690032623100c948f003240edc8380403220edc63804032200fedb30402fe00edc920400a0b18f400a0bc6e000a0c04d000a08c03ea1d4100282166a00282017b001fff00a875704007ff5ae8007ff0ec000a1ec036195410028797b700287812900287962b0028781a1001ff400fa84504007fc898400a28c02e951410028a13630029b5009863404007fb57e400a28801d94841001fe95f400287a00a54230400a1e801d509c100287b00763210400a38ccbc00a38978c00a3840254c8410028bf0648000a2f90d400a2fc0350c9410028bd00a43250400a8b00190c581002a2a00643120400a8a5ec000a8a0187200aa428ff07dcc19790779c784187f4ba00aa8aa11f11a01da407dd1107da819780ac604947817d829a506a8829f90a3802acbb891818a506f882064f81db2403d01bae00aa41be107794187d068ec29a407e8c3b618e01068d8bb41ff42ee4691a5721d281874db2b0400a884a8ca941d7f 0x4192a376065e419e3077907b08e81fea066b01fb86f3069e899c00a7ac1a73064f41fbf0aaa01b71069e430a5a41be9065e41fb30a48d6bc1aa5069fc1b610a0bde93b642a04c9099800fc0a4ac29e906efcce01b65208dc2aa6069dc1a7106ef4df82a270a1941fb917e1c207fdc9e819ae5c6271001fb817d0aa941a7606db829e80a4982a660a4a83ec1bbe0a9c01e76649c057e706a981b6a3706ff61d02410a3ec1b3bb9ed86a07aff61a8106695cd800799801c8410107ecc29e30a48c1bb927307dfc9fc196a00293e1e206d80afc1aa0001a690a0dc28393730a4fc1b312f8278066e4d94da01b630af0a3e69d484241069e8293c06cf800abb83b43c81bb306ed45981cb30bd0f120cb8dd0307ab418e60699c287f064942a2906ec4b841ce107fdc2071fccec4dc0072c83c41bb237306394287e0a8a02f01eac06998594b801ce007fd829fc33f0a1d99981f2e06ed0cb4c9c188198cc0197806d801a780a3d800f00ef16406ec42aa60a4941bbd066f01f2907c941c7f07c8c28fd0a107f12206994b064bc9945065b49065ac1a6b2bc08aec1a3d1fe06106d8c05655a6cbeda7a06e1368ac1062003b03ac1eb306fdc4c4d8028ef003a82ae706eb917a206ea828f60a8d9a7430a4801f20560209069b898028f095db74a041bf50659c007a814f430a1d000a3f4eec1efd200)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x44cc1fa30ac983cf6e5cca411be064e5dac25d0c6010a3c432e50e013ba0b4066cc19a2182e02fc1cec074c8276e0a8a00319740a050c6882c11ae7690e8102e4f68ac1b94da2b0432e4c601764319420a0429ff004e41bfa0adcc50acc41c2606fe01f7610eec8d82a38dc963290421ac073e5ab41ef3064b01eef07bc41aad0a39428b9262067ecba018bc1b16b96ac6a1004dc30acbc1bf6088d01c240adc5807fd01aac065b428b8065bced819a31f3480136082b2e06fd41c230adc01f02a390a2d56a02dc1aad0a5062ac1b829c1cf71b2002b6f1350acc4191606aa8196806fd029f40c21af1bf01506aa44d01bf50a1e53bc297f0f106e0a2fc1bf13b50a5f41d8c8c292d5fc06eac2ac0504cc1bf406fd8dbced550a38020a1e0ec8297e3b3004c828bf06fbc29270a5ec1bf3062bc293700db87104bf429f012f0a4f9207fc829fe26c067e419332e50a5f029660ace81fea07f9b6dd086410748c2608420106fdb8fa7b04806e841b7d23c0c1b7b06f8c2d01858f2e0a810ab1800abf02929ecfdb6a053e83fb14e015b95b8c5eda4a06e0b686c10a60049c1be80678828b42019730780fda86806e3f69e81065c01a72b8eda7a041fe306ee418280a487aff69e81ecfb86a071badd2814f01ae004802c42fc1f3937f0a4d48a400ff06f80e842a2a06f881a743029ec08196b070 (cond (Nat.blt j 37) 0x10a598296496ca85a041b3f0a19c39caa81d6b27d26e2a10fd72107284197e06bb4c65c82810e9065b9da73a0401441df944e429f8065cc1a71072f829720030a79c01458c0102ba800316200216f005dc1c3a7c5c02bab0c2b6f0a7c819fb1740aef028b60a6b02065a8a068f0e84fc41d660a1c8fc029240a4882aae0b10a1f0ecc2b019fa0a2981a6b3a401e082b6e067e82bbb0a88c2b7006406301d1750acd41c62070d0f101d81aea0a3d979c3d81aec0c7c41bb4142a660a2e14c01cf2132066d02c019e52ea2720ec0af0ba5210a482576d0a81070c58f1a8029bd069840081d0fc819bf22f06e001c3f07ebc5c81c310acc9a16b0ae981c331710659450a3cd7909f060f31667290708c407cb428a10cfd09bc19661eb0a3fcf3e90e3c95da4b0419e167d066c058940e60ed073e81d6041df02a36002fc2a005c5a02ba3065885bc1c3c0828f0070a81965162070b97843c05b81fac064f06c9e9c1bae0669de901a3b26c0698c2f83982a3411a9c54fd0698828ac1828760a9001daf06b8c1a3a07ca41a3f004e85b45b01c3a07ea81c2c0a3b96fc1c280ee14193a1b07a506eb019a57a2068e49a81a610bc0e40a8ca5cee8ac16a40074312053e41a3e0a2a036e10e010a1c42900169168070a01c36089982e02840070d4287707c8c5a01c272720a3a500b96318040258c8c1 0x1073884b02a3e3e8a72d41b0429e565ba72a064ee9ca8106a8c2aab06aac0067074b82930072e01e2e0ac890fc1b3e3af0a78849c19e342e63ba72a058ee9c681425130182968b87da2b06e1f506c10af882a360a9e9c86902c100a7103042aa40a91356660b001b073b41e29072ccb9d8ee08681074e9ddc1a7d01e0afd02af943616907afc1cf507ae41b353a60a5844881e6d00cb857045068dc1d72063ae4f214a811c2a7f423076cc18f90cb621806db694a8101917c073e02a220afbc1dae764066f5fac40154d6601d6f0616eb0758dfd82a230a4bce1740a7dcd066902d94860116207a981ebe066ec57ff0c28f62aa07a819c01e3e0a1d018ae73e7fc42f0a8d02a3a068c41eb2073d8293a0a8801e6676263b852a05fa004934550c1a770f30a489fccb066841be0075b02a2011ba03c83dc3ec28fc06c882b2753b421a0419ed12b4a60a8dc044f4c1a750f10a481fc49065fc1bbe182d5086016e51829fb073c430ef0f41200a3e436d4c601075b0197c076b82a6a00d3901829ef13b073d42e14c601078f8293207aa9fb401d4850100753100429f6073b029d486010758c29f7074ddafc28eb424079d42ae7665065dc1e330a1a42a650628c1da9075bc01882c5502aaa121077f029221f56f60a7f9af85d01ce0073881cea0abfc29760a7d01a756ba0a998196f069d01cf0)) (cond (Nat.blt j 39) 0x6e5750ac1001a42aa10afa01f270ab9d116c3f32e43ef06bb4006da8f9c1a3413f069f4007e0aa842ae50ace51d86a41eff074d41ef9076ec1d6306da4f9829a10a5d45881ead064ccbc41eed067a8865d4281064e832e48601b9da52a04007507a0a58c1e610acd51c829390abac1e6b082a7d0a9ec2be80af881c41f21074fd7e4192f065881ea907584297d0a7941ef5001e41d018829380aba81e6a1870a5882b342ea141f2c00dc965041b77062fc2aad13907be41e652fb0a8dc29e30c2abb06ad828712fe2bc2ef1645bdc93d42b0400710767c29350ab9c1e670a7ec1ae70a4fc28b30b0b02b2f0a7ccef429b906ae4606ac4f896edba4a001c01d429340ab981e6600ca86404032a58012e40a4f028b00b0a4282c0acb91acee82aea0aba05b18ececc7085f81ef4074a81eee06da8eec297613707a89b069b41da80648418fc782ab643a077a8193065a001c81b4293b0a0ac2bfa078e42b2b0a7bc29b50acb42a310a6f41b7f074e44cc193a06df42aa7132069d8ee81e3f082ab506ac0b0a1ac92f81672b601a0a2b82c2700cba43041ab306aac30a7ac02d948c1073a04ecf88accef81abd001a41b970ac8cee81abc2b23eb13a2f301606d0680a4d828aa0b08c28260afd41e340a6c03b2d4e010cb530804abc4dcbc0e0a8a829b6074c81a6f065cc1933160069945173172 (cond (Nat.blt j 40) 0x106500a9657042c2700ba532041d7f07d8c193400cb967058e84423064881a2e1b41a7074d8036dd54100b7532041da0066842c270abb82abc06acc1abd0731ae002e02cc28402e54c01068079f81f380aeb42a22065b81d7e0aac0197f0b0942aec0aae81ab10868cbecfe41b2507a810981af442a00286f0b0f81f370a8841aba1bd079f41d650b08828f3b83d42b041d2c07600b8537042aa70ecb858041a8bdc6a0007b0ad0a5ec28ef0b1a0032e91410a2d0286a079e02b6c4a90a5c08e02a34287186e41f32079f85c82a700c5f41d28076801d7e068e802e58c8106da4ce0cd81f3706bcc1e800ab0a8c828ec0b194bcccbc1e6606c8cce029f033900c9632041f6733a62233c07085eeecf194a8106bc02aee001d4fd03067fc5e000ab0a8b81f62065cc1be02fa3eb075c9ea829f607588193f078901f260aa88183d0a6b8193407ae800aa06dd429a1068ccbf41d7907be419fe076941a37539721a041d602c29f4075c000a30a817f0a8ac29710a3942c3e079bc29670abe41e793ef0abbc2aa90afc01f2f2c2a670a7cc1aeb075bc19702fb241cfd0ca075e54e6086811e27bf002842a370aef81e73073f42a79075dc19429ed0cfa81e6332607abc1aeb95ca72a041aeb3e6331001fc5ec1eb9067fea1750ac10a7b01d20073e81d741ab16406bc1de81b3cc9ed85a041a37724 0x10a5a01f621b922556d86a752a041bbb0afb8286d068801b3b066bc196d069ccb0c1a751e446b33500fda4505ad5fb938032786a5002fc29b90c7891a4ccdad1fb4ab7b2ff52c12766a30082a30708dfac7b0aaf21750ac1274003c82ec29b122207e8c1dab0aebc2bf8076cc1aab363064e88ac2b210aaf5290b0adfc2a3132e72b06ab01eb50a58428b307cec1fb506dfc1b7d0799c1e711fe63a752a041bb2062883fa58e01065976e9042410a8e82864101b3206caa0e94868127d0718ee9750ac11b9003b02b7906a981faf1fc07df4ca029af2250ab942afb076942b2f2fe32a06a9c1aa906aa8307eac1bfd1e632983cba2a04780ca801e4f218a812a062e003a01aa12210ab842ab30abdc29a71f807de41da9064c01eef07abc28a10a49441eb0a7a41ba90edb8380436e18e01426066801bfd0b0901dad0a8c41d7d065a41dfb07c8419a33e90aca41e6733d32662b003803941fae06ec02ba2336069b81a7e0aac01da6075f82b6607ea01fa4069fc196a0ec8638041ead4ab18206bfc1df9065b81d7b001ef20b1e41fac06eb87c81971065b02b26078e81b26066802ab80ba75280618a902c14631a51a10a806ef032d88201001baa37e3ff4ac06b9c5fc00b90a70be0a5f49942b2f07abc2b790addc29a742506b0ae9d2d82a3b07b941ea50a1dc28fb4700b198d06c))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x107fc01e24070a81e220a8d81af406e0b3c42ba60ad882b340ba62180402a1894100a962704f0a5e41874921a40b04380607db803b2a50106ff41bfb0bb1fe1fa0819ef3ad07ea41b380e00788419f70aa941aa6077c4007da01ab60cb8218041ab3b8da52a0419f4004d8907bf41e41942b390b2901fff070849941dfb0a89c2067ac19fe07d941dfd0a8e42aa107ec41ded52e0c06fd3b5060b0eb001340fd1c297107aec1f3b0770630b3982b290acdc2b390adec2ce4263077e41ffd0a7ccaee1ae94a81066a819f0066ac1a7f0063102041f7d0adac8a61ad4868172c087f52901ca26c29fc06f880076a56881dab070ce5fb6d68106aa829fa741bb6003dc4b81c5d0acc42c7c0a7b419b00add76d0842410b2fc2b220acc8ad09942c330aee82a3049d99ad032e9ca01077cc2a770778c1fa706fb429fd0c1f2ffdba409057a57a019e8069dc012a0f30a7ec2bb70a8b41fa5077841e370a7b42b2d0b1e02b710b2f01bb50a7d4e36e8f50ac100ba325047d11ecac01c7dcb5ed4b05100a521304029c84c10e96218043f694a010abd8036e95c1db52109065b2d4a8187cb52a05fd829fa2b6002bab0a8841f790ac842b232b05b67f51f62b507dd429f9003981e26069a56e81c6e447a400fc0e522b077842ba9069ec29bf00a8635048ac2bb87c1dbe07f901ebe00dba7304036e9d41 (cond (Nat.blt j 43) 0x1005e06081ffe0a7c82b3c06f800165149f1e0719c1c3f23c089b08d444ef005e85dc5ec1db452d074c01d3ac9da43a041e6d0adc41b2f067ed2e81b6006de02cb21fe0acb47f001626c1c640a9c01daa070f08f42068ec9e4abc2d2f601a3606ef152bf0ace02b7c064f81eb63ec0fd0ff0fe005cc5e09e1a00ba424042bbe3f60ba2108041e3763ba42a041c3826053c00da420054f89908f90005cd5078983b6d4e0118c101c352322624ebb5da42a044ec32d486010b2881d2b005a85bc9dc1f3c0ed077988c02ab8079809c41dec0aad90e89f03b8fcdfc42af27f006ed41e3c00db95204fe84e03ac1ff5004d85a05a45b40369088123800d8422052f81abe072e003b61141072cc03f61141070b01e3c06fa0283207fa81ba16ad0aad01cac0abb01e30c9ea75a04fc5fa84c9fa41fef06bf41bb5070840167130162068a460a8982bb807ce09ace267241d7e53f11e902c691428c2aaa3ec0c9bc1dbe2280ace81e363eb1260aaa02aea0bd965a72b04ee44c03841fed005947075f14f42c670a100ba422042ec19ab0ba004f84b058858cab81a2500a4105042a210aecc1f3326624988477f0ad942b6396ba43a0725b50ec107694ecc2ec1c2b0708c2a37220075c4187606ab01df70aaac1e2706cf81af5078c42e01e3b004e84fc29fe0aec01f302630a20aff09bc9b828280a3 0x49a9597ee9c864127742400dca730401b50aff09c82a7c06db82be407cd81e6e63707288ab81e763fe0abc82cbb2740afe02bfa2710b0b82c342ab075981cbe27e63963a63b42207fe001af1b40afec1e750afdc9c02c2d0eba428050c81a344f1060989ccab1be019ae0c2b36006c86b41d01de95430afe42bf5431079cc1a33071f53c818256f7082b370f406ee41b6c06dac01ac3e3426013072282006a820a0c02a240adb81bf2006b46b820779569870aac41c791060b1e41ca54f606e0c2bb15756801a80a0a829fe0adb01bf0009c15d89f02d62069a41f23173172006a86ac1c760778968c40aab82c2c0a1a82cad0a1c0306b0aeb9706d915c82079b03a15d43a94b49ec9d439c01a5071d48b81bed2bb0b580db42aa557427a56c5770a7bc1bf857301dc50a418a04af0068c1dbb06c802b6706fac01a7281a41e3a581e38076d81b22141c720a9f81db806bcc1e3e0abc81e6e101be2171076f02cb976f3fa427061f98898b5da82a05608ad4286b72a4ac013b449c9d43fc18bd006901e3d4fd4ec264005f82a620afd01f740a09029f80ad8820afe82bf84e83f6076e0017e1a216b0a1ad3a4407ce41bf3079d42b350ac9d38c2cba0a0d41fab061e41be7c95d42b0657290a814f34ef005fc5e828200acf829f407db1ef13901db40a0c8ffc18764e3001801dad1c2301af9)) (cond (Nat.blt j 45) 0x4b98c9cac42ce10b18962ab0b1a02c6e2e507ac02bf20b4f5984df81de63340b3a429f200edb4504af01e772ba6a096ca53a041ef6ca5d42b0401eb6922a70b1902d790aa881eaa07af02d2d06e802be4414b0d2a80aca01cb82e2182baa6710871aa4347a607ab0ae42bee0b3942d390778801ea2a60b18c2c692e00a0b510aa841ebb06dfcf52b30a9c1cb72e10aac42cf02a90b5e070dba72804a0a0b82bec27b06e882ae2361075d8add9cdc86d02c107cfe1b6dca810aef001af1e654d0a9f41eb72a20b0fc1b7b2d49c82a3072ccaf42aad079fc2cec2a50b1dc2c390b5d01aa8079f42b3107ab5db6e9c8424100a732504306ffc1dbb7a20a9c5d4ed06c1007889fc2c35079e42b2d07aa5da41caf2b90aaa42ce82a1249f82c3b0b184ae01c25b752109042a2a0a8b01cea96ca73a049c82be333806de401bf1ba189ec2c380b0f8ad4af43ee90a013061003f6e9c14fb2aa0adf02b2807ea89f41ea4688067ccad0183406fe148917fb26d0aaf801bc1b70caf01ca5072a53e89e4aa49f0183d082b7b0ac9c1ea3067c8183e401bff26c7fa0aaf400a0e01dee26b0aaf001ba1a32760aabc2c330b0841e7b0c80dba4280418ef193dcea91fcae49e4a8c19b407ad02b3c07aa01dee06d8801b80affc1e790afec9d02c310b0dcab89d42c610a9fc1ca542106dc4ac42be707ce44330 (cond (Nat.blt j 46) 0x56b86e01baf0eda858046f0be81f2b23307dec9d88c80082c2200223807bdc00ce8000d64a90050afd0019c075a40142b6e00433b00333c00233f00222f07bd0009906dc800828620023230084d622b2950b3b88881ef006dbc2d210a0f0cdc1ee20abd8287408186412f00d407cd42921c8a9522107bbc1b6e0b48029a70075312042bf207ba07ec28380acb028a4621075e0bd41d2c07a901f2000b875104286352b075a41ba80cb5318072d790ac10f60b0fc1fa37a5078ec282d0a98c2e94c60107da00087fc1ff50020b1d00082ae1005247a8c2212e31f107ad0af82c740ace82b360aba01cee07b981ee42f806d940254c5013af077dc2cf40769c025d44c10a888bb47cc1ea807ce82be83ad07af82c3807df001428a50040b4bc0102d320040b6d80142be90040afa800c2c330020b6ac01f60652b20b1bc2aeb3022ed0738cacc192c605b94dc1bab6c01f50c1eac0ad801ebc3262d384190ac42c6e7bd090f81abd2b206b801c302b556e006f47d0207aac2b3f2938018db06ad82cf807eecacc2abd0b2941ead070bc1deb7b20aa852006f07cc90af98189a2af0b1b02c722e90aec81ebc64cacac0ad42c660aae81ce00b394ba85060b0283800ba75504a902aeb87db52a041d7e2b710afc1e7a2bd6a307c982bbc06ea82bf4663154c6d02c1142fd99c2c29007bc6e0ab01cbc 0x4008323133400307106a11274790010706a16000306919b800096075ac0081b9d00226207bd400c500235380006423b06a07fd8286807cc82e54c60100528b2260634c18019cf38c201982a7a731a40b042b33071d52f32ebf52c14b2))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v854]
      cases h 3 5 6 <;> decide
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
