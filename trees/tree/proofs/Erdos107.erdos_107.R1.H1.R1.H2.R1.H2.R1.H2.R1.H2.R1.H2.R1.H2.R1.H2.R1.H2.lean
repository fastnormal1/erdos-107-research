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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,true)],[(854,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004dc036ea081004d4032ea101004cc032ea081004cc0372ddc1004c40372dcc10038c02a61c01004b40372d8c1004b802ea58810049c02ea188100d00b9860040340365d80100b00c97640402402a5d801001a802e1d901001a002e1d801001982bc0261d901001902b40261d881003d402ea1481002a40261d5810029c0261d501003c40372d0c1003b402ea1181003a803e9d141003a003a9d141003980369d141003900369d0c1003880329d1410038002e9d141002f802e9d0c1002f002a1d1c1001c40261d181001bc0261d101002d8029d904100000003c100876460400b100a75410400b600c65410400b400b65450400b200965410400b000765410400aa00dcb330400a600ba836040680261cd81018009873404006b00c6531040069009653304006700965310400650086533040063007653104007500a743704007300a743504007100a74330406c01950c41001c00372c8c100000007c1009872604006800a742704006600a742504006400a74230400690065425040300194c94100a006532304070029d054100184019505c101f006541504000000af040194c54101700a32120405401cc8481013005321404044014c848100f005321004034010c848100b004321004014029d00c10070032102040000009f04000023c10000001fc1000006f040000005f04000013c1 0x1006e888c3261da01006e08842e61da01009a432ea1601009b02ea59601009942ea19601006c07e4261d96010031b00031aa0021b6006ac7d0261d9201008f032ea0e010021e3006987bc261d8e01007b4261d0e01004f426190e01008cc32ea0a01005f879c261d8a0100794261d4a01004d426194a0100784261d0a01004c426190a01005d06f4261d8601006ec261d4601004ac26194601006dc261d06010049c26190601006cc261cc6010048c2618c601006bc261c8601003fc26188601007e02e8c8601007d8324c8601007d02e0c8601007c8260c8601007c02dcc8601007b825cc8601007b021cc8601007a8318c8601007a02d8c860100798258c860100790314c8601007882d4c860100780254c8601006f8214c8601006f0350c8601006e8310c8601006e0250c8601006d8210c8601006d01d0c8601006c8190c8601006c0150c8601003e0584261d8201002c426194201004f4261d0201004ec261cc2010069830c842010069024c842010068818c842010068014c84201005f810c84201005ec03f72d41005e403f72c41005dc03b72d41005d403b72c41005cc0372e9c1005c40372e941005bc0372e8c1005b40372e5c1005ac0372e541005a40372e4c1005a8036ea401005a0032ea50100598032ea401005840372e1c1004fc0372e141004f40372e0c1004e4036ea101) (cond (Nat.blt j 3) 0x100e9772e88641004b7ea1c864100dfba9d08641004a6a1d0864100e844e5d950864100defb72e824100de7b72d024100ddf72e9024100dd772e1024100dcf72dd024100dbbb69d024100db3729d024100dabae9d024100da36e9d0241003cfea1d0241003c7aa1d0241003bf6a1d024100d8f72e8c24100ca83f69d94c24100cffb72c824100cf772e8824100cef72dc82410038baa108241003836a10824100ccba9d08241002f6a1d08241002eea1cc8241002e2a10c824100cb772e842410039e9d94424100c9be9d0424100c93a9d0424100c8b69d0424100c82e9d04241002aea1d0424100c8c2edd95042410029ea1cc424100b902ddd94c42410028aa10c424100bd29d0c424100bd772c84241001f6a1c84241002fe9d884241002add9484241001daa108424100ba29d08424100b9c3faea20100b943f6ea20100b8c3b6ea20100b843f2ea20100afc3b2ea20100b8836ea5a0100b8032ea5a0100ae43aea1a0100adc36ea1a0100ad432ea1a01006f43fa5da01006ec3b65da01006e43f25da01006dc3b25da01006d43725da01006cc36e5da01006c432e5da01007c83fa1da01007c03b61da01007b83b21da01007b03721da01007a83ae1da01007a036e1da010079832e1da0100316b0021ba007889d42ea1da01007808a43e61da01006f889c3a61da01006f08943661da01 (cond (Nat.blt j 4) 0x7729d0e41012d3ee9d0e41012cbae9d0e41012c36e9d0e41008efaa1d0e41008e76a1d0e41012b772d50e41009ac8d6a1d50e41012b771950e41012af6d950e41012a725950e410129ea5950e4101296e1950e410128ea1950e41012848e79d950e41011fc8df5d950e41011f48d69d950e41011dfb72e8a41008a51d772e60a41011cfb72dca41011c7b72d0a41011bf72e90a41011b772e10a41007f772610a41011a772dd0a4101193fa9d0a410118bf69d0a4101183b69d0a41010fb729d0a41010f3ee9d0a41010ebae9d0a41010e36e9d0a410078fea1d0a4100787aa1d0a41006ff6a1d0a41010dea1950a41010d47b69d950a41010bfb72cca41010b772e8ca41010af72e0ca41006ef7260ca41006ef6e60ca410109772dcca41006b7ea1cca41006afaa1cca41006a76a1cca4100ff772d4ca4100783a9d4ca41006f868ea1d4ca4100f82e194ca4100efaa194ca4100ef06bf9d94ca4100ee86b75d94ca4100ee06aedd94ca4100ed86a69d94ca4100faf72d0ca41005cbea10ca41005c3aa10ca41005bb6a10ca4100f83e9d0ca4100efba9d0ca4100ef369d0ca4100eeae9d0ca4100596a1d0ca41005ea9d90ca4100eec5cdd950ca4100ed7b72e864100ec3b69d064100deaa194c64100de05ae9d94c64100eaba9d0c641004d6a1d0c64100eb4595d950c64100e9fb72c8641 0x1657320a0403a5657410a0403a3657310a0403a1657210a0405ac536420a0405aa536210a040373fedb9890403715bdedcb9890405bbedcb8790405b9edcba490405b7edcb849040367fec9849040365edc98490403655b1dcb98490405afedcb7490405aafeda7490405a8feca7490405a6edca7490405a4feba7490405a2fdba7490405a0edba74904057e5a1dcba749040327eda9749040325dca974904057bdcb8749040323fea8749040321fda87490402ffeda87490402fddca8749040330edba64904032e56fdcba64904056ddcb964904056bdcb8649040327569dcba54904056bcb86549040565edcba39040563edcb8390402f5561dcb983904053fedcb7390402e7fea87390402e5eda8739040539edcb639040537dcb95390402e7dc985390402f8edb75390402f6eda75390402f4db975390402f2dc875390402f0db875390402ee2b3ea875390402ec2b1da875390404eeedb65390404ec523dcb65390404eaeda65390404e8dc965390404e6db965390404e4ea865390404e2da865390404e02b3ed765390404be2b1dc765390404bc2afdb765390404ba2adfa765390404b82abea765390404b62a9da765390404b42a7ca765390404b22a5ba765390404e7dcba4390404e5dcb8439040275dc98439040275db984390404bfdcb74390404bafea74390404b8eda74390404b6))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1654873b0404a7a87e42b0404b7765e42b0406f9cb4da2b0406e0653da2b0406f2a74d72b0406f3cbad42b0406f1cb7d42b0404ab765ba2b0406f1654ba2b04047f983ba2b0406b2653ba2b0406e586ba82a04046f875a42b04047f765a42b04046b873a42b040469874a32b0406a6653972b04066f659872a04066d649872a04066b549872a040669639872a040667539872a040665439872a0406b3654872b040676653872b040674653842b040672465653742b0406a86a7cbd321a0406a6b9d321a0406a0a74b21b04043d765a21b040429874a21b0406a1654a21b040425873a21b040422843a21b040674743a21b04067646d76a321a04067485a321a04067275a321a04067065a321a04066e66a74a321a04066c658321a040632425653741b04066b423654721b04062e421653721b040424643721b0403fd657431a0403fb657421a04063e3f9657321a040624536421a04063a63d546321a040634a74b20b0403be842a30b0403ef765a20b0403bb874a20b0403b8843a20b0403b7872a20b0403b4842a20b040626741a20b0403e6641a20b040622743a10b04062074a210a0405ea3bd653740b0403e5632740b0403b9651740b0403e1631740b0403e7621740b0405e03b3653720b0403b6641720b0403b9631720b0405f53ad654710b0403ab657430a0403a9657420a0403a7 (cond (Nat.blt j 7) 0x10018355ed765db4b040060bf2e3692c1016ff263692c1016fee63692c1001829cb7da4b0400609f2db692c101796dd7692c10178e1d7692c1001825c65da4b0400608ed97692c1001821965da4b0407ff865da4b0407fd5b5765da4b0407fbc65d84b0407f965db74a0405b3875cb4b0407f5965cb4b0407f35ab765cb4b04057f985ca4b0405ab875ca4b0407ed965ca4b0407eb865ca4b0407e95a1765ca4b0407e765cb84a0407e565cb74a04057f975ba4b04057d875ba4b0407bf965ba4b0407bd865ba4b0407bb573765ba4b0407b9965b84b0407b765b874a0407657b5659874a040561c98e43b0407adcb5da3b040570875da3b0407a9cbad43b0407a7cb8d43b040537c98d43b0407a3cb7d43b04052ba87d43b04077fcb6d43b04077dcb5d43b040764c65d43b040762b65d43b040760a65d43b04073e865d43b04073c52f765d43b04073a865cb3b040534975ba3b040736965ba3b040734865ba3b040732525765ba3b04076b654ba3b04072e965b43b04076195ba83a04073f72a65ba83a04072865ba73a04072665b873a04072465ba43a04072265b843a04072065b743a0406fe865a73b0404f84bd875a43b0406fa965a43b0406f8865a43b0406f64e9765a43b04072f654983b04072d654973b0406bb6f0659873a0406b9549873a0406ec659843a0406ea659743a040723 0x122e0f0a83d42b05cdfb50842412fc001939dcbfeab0406e7ed9fa8b0406e7ec9fa8b0406e7db9fa8b0406e3c9fed8a0406e3b9fed8a0406e1b9fec8a0406b9e9fdc8a0406bbc9fdb8a0406b9c9fea8a0406b3e9fda8a04006487b7eea2810018ffecfba8a040063f773eea2810018fb6abe9fba8a040063e5aaf67eea28101ab72e7b62c10018f7dcbea8b0406a7dc9ea8b0406a7db9ea8b0406a5cb9ea8b0406a1c9edb8a04067fc9eda8a04067fb9eca8a0400639f73aea2810018e5677d9eba8a0400638d9df27aea281019dc18e3cb9da8b040062fd9cf276ea2810018bfdcbfa7b040062f772fa9ec10018bbcb8da7b040060932fe1da810018b7dcbe76b040062d72e75dac10018b3cbda96a040062c72f6a1a810018afcbda76a0407f8062b72f61da8101fdb2761da8101fd2e761da810018a7cbdb95a04066176db95a04063f76cb95a0400628772ff92c100187cda7fe4b040061eae9ff92c1001878ea7fd4b040061db29ff52c1001874ba7fd4b0405ffa87fd4b0405ff98fed4a040623c98ed4b040061b369fb52c100186aca7ed4b040061a2e9fb52c1017cea1fb52c1001864da7eb4b0400618ae9fad2c1001863dcbea4b0405f1d98ea4b0400618ed97a92c100183aca7db4b040060e2e9f6d2c1017e69d76d2c1017de1d76d2c1001839a65db4b040060de1976d2c1)) (cond (Nat.blt j 9) 0x55007532104ce54ee9ca81db95329057856adf85e9c196a6210640618c254c420106c37a01dc5d9dd98032e614147c42c0fa0e47ec3d4616c93c1e064d567e6383f2d52010fcb51804032e554100b9542042060f0183a5fa3307a05a401d80800a84350402a10dc12752b30658802d9448176c77c5a06704603763bc0feda98041e82e588601a96d42b04073a0c1d9c0777d9e81897c9488180880ab018d6c8f98073900da87504889600da3230407357360620fecb18041ac1a43fb2e2010673244a80fe53646a3fa0e80697ba00da843052f55fc19227b306500feca205c46e729da81256ac1acf060a402a0c94100ed845076a08424107600fb964043ee596010fb6518059660868101d9002dd4c417be7b05ae2f65a00fed768055a4aa5dfdd9419285bfda731090418200b5310807b5c8424133601c8c032a1d4157c1fc72d729ce817f900d4327076a0c824100a732705bda72109042610860132c63c116d1390150c820176f4e566d0b541080407bd7375ab53b26d3a30b965080406f63bd0fedc88043fb72a010629d4ad2cf2bfb5e810fe00ca84104b85edd1cf7210ca417ea7a80b42661ec0b96518040350c9413283400fecb98042883fb2da010b700da877051d9089dc83fb2d6010fca76804187c5f25204a87b82b87ae3ee7e27a0dca4329043fb2a201b5ca83a043f2a1a01 (cond (Nat.blt j 10) 0x6db6a1681327ed87329043ec1957c819c49c2614420185a421a0400665fb1ef065d568c18ab06f312f4ed4187b062fd44213ff071eda42190448c02a1cc4130cd432e5960106496ba73a04cac18752618e90ac1cbfed8a072ff6a281c5d863a046df61b90ac1fe421090403aa062d018fc77c324060b832e196013f3b86d42b043dc07b90a25631018a75fb4bb3a71c1a20062c5f95de45098521806a1750ac15351e30f4060a4fbc05606bc6e21032e9da0101ed018e6168cbfedaa041f12d5ae418a101ec9ec4187c0fedb78054d43fb6e6010fcb7680464e547516312d069060d4036a1cc107707c00ed875041fdad578c2954b401d90041061e8de85b82e5902014af0628c197406b0720680e501ea9cf92803f2e46010fcb958043f2e5a01379521141c13dd207f7f70658d4f46adc5e96b9061a4187f060fcff53402a3b50c82410e33be68014c4001517320a041fd7f1ff000feda8806e76a1a810800819a353c118a95f81838061a0520601ee801d50c41061885b9da76a0589cb9c18351402550d01b95da4b040064a16bbb690ca413672e1060c5fae56e9ce813b2eda73290407767d3981b9f98b061b8182eb95d43b041d837bf53d132dfb52c10b107919ad00773716856d656dd0e817e6066818a9b901d8183a3a2db95439042550420100e9d45d08281096510804076c4bc7b2 0x10ad23e0ee0f406f6fa66e5f83ba48025944810659c19370f7062bd195fef50fa8ac128b3bfa8842413219368ac1d8fea7a049cbfd86a0400b6060dd634b9cb8458c03b5d14100d743204d4a1db97329041a372470a30eab96da4b05bbd0ec7064f7b68842410cb643805fbed9368ac109642180403263ac6fc064a0063d6fd0649c00fed4380462251d8ec03590c8106491be800fed418041a7406f00d6412072ffb5a8100ed6450400a30fedc6804184187f11200eda45061ffb52812ab1f10680108018e607f46c46a0cdf317690e810b506c06e3e73a1011a801d0c9c11519cff41927061e41f1ff42dc0290c94156e1f692c118e8c182906a06d1fb200061c119801d0c8014633f9069c8019485010648801d90841061d418731f31f13733bd0b1ea4210906e1b692c1d87ea4b04032e190106500fc818bc063f1fc87069bc5844d4c88c802c1900c65140432e5460100cb96604032584c1009651004056606680fb01a65067061c0021949c10974218076e5d0e41b97da4b0418be0a236433e7c788186a3ccdadb69d68162175a421a0407f70760647e553f065e43fb726011ac0fedc580419a300da87605f6285b053a1fc3e2062e002a1d4c1063ac18a907b0618d1c6d76a0e81061c174fa3018640ba651804ce559c036a1801c9da86a046d43fb61a010c965180432d9460133c2ea)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x5dd819a4171674690d818e81977a8710b0800a856fd08deacc39c0c95438048e070fea768076e3a9ec195b874a05085e8d1f509fb6e90a41db7ea4b05085501de8e064888d0973a3fe001a3f063fc48002619581062c0f98197e0ed2785b663400db7610580f64fb554063372769da81dbea76a04032595013ddd08b001d90c41063ec1efb6e1d241edb6429043065cc3254c2014a856e7fc0018b516295b873a07fa9cca4172dcbfea8a040062d589c32d94a010e926a31cf98f0ff91a01d92a819ac00ea875044ec1c41c36dba92c1071fea4329042a88841c43f259601c96da4b0403c4c98d804e70b82635a1142e43e1b844dd48d1ec2614c2010669019640658216e9ce81529134207064a4d0e50018b4061e019660b526057e00edba5042d4032dd90126e3a0064e060f36bc12f52047600b98570429890c5320804197e0fdb858057c5da83a054882f81922009af2ff69e8172c62a3ec064fda4329041939db9ea7b04bc03f6e560195b643a0400a82331a90fedb58043fb6da010fedb88043ac3a439c18685e2067f03883e4290036e9cc1064db974290460b5249983d83f0193400cb954041d9eb5c857fcf8592432d4c201065b83f818b646cb5d643a04182145255429331e2f593a8ac1200061856ec19f50098650057b0ce0fa1300cb96405cb5b84193947d6610a6003bc80bd (cond (Nat.blt j 13) 0x11802ea58013f84a2edba4390404aa063a8029cc8c17af0652bd4630fdb96804006acd11231620639d8f5e301aa10af4818e507640d185fc45710ab53f063465467064067fc1b49a1ffdf85afd2843e54b41b01ba0068bc19ef1bf065dc1981c06f0a941a450a806a0c95218042a03d818e227306adb7ed4b040066983985a1c16675cb11f1ed819fc1bc067b3257692c11b8009298991a82a8e3c28c606dc019a444799c80ea0014c4081067e43f86e7b50c424100a7431051dc21d0c601160630018851958cc02e994810a45665341b6601b50e90f1fd1ed91d83b94885f819f406dd41a241b4383a448c1f8de8f0ec4018b8001a754802e5948100cb9650402e5940100fedb3043cc4c90f418b75fb07f00fedb10418b406789088fe0b066b018ba00fcb940403f2d901eda832904fc41d03f1946010fc6528044cd0bf276dda8153a1a717259ea91a83893d819f81a80fc6438042f01c4db719368ac10be65b742a0418a9001a781396c49cac8591a00db965043f6d960107c10196c0ac12ec9fdb6a044ac3f25460177a2019b0001a731222ad3e9065f50b402a0c8c1edba3290508c3f6dda014c19b006c52e06829df99f10f82d818604ea067b019ac17c0e7064d001484041edba2190725750ec10c95208045248f83f6e1a01060864ba2b041802b8187a0e795b742a0490018ec7ac 0x41bab061d0186054150c420106a8d532dce816c315042015b70019b871be002dd94410fdb75805b064d19e07c1ad81a240e663e1e1065c9f43c06c9802dd94c10fb07e064c41f41a7f06fa81a7b068f41a3b1850fc703f2dce011b7707a8c91fe032a522c543d438c19fe1240f30eb2f0edb8729040064c19d01ba12290f6066f84883f1f8072240e55b84fc065f0790784de000669d56f106f982d948601068d81a76064b99c87a9ac019fe0e06381bb065b01aa266c0f67a23c037261412ffedc953904506df489419ba17b1f50feedc8749059f5eec4b76e79dac11fe00cb876056c53d46e86f4dc407ee067c01a7006ef419280f000a8730049e8887a9cc424100a83270480e8065ea821090419f00f60c951080656e0868100b8721040068a01a68069b01a7a283ca5729ce812721f9ea7210904cd819ea0fcb6580402e1c8c10b40018fb63f0e30699c1c928ce0645474c7d41dd1e51ec1e01a33edb73290421b60a076a113e01a220d8c8c912a818200019697f36f1068842dcc8cbae572dce810fdc95804063a624306c92c000668018f563906c47d20f0075323041bab096521804262107e1af4f70018f263606947a155f07d819b43019ea67a067b91e10890801bc1d1a9bb6e1ce410cb751804193c1bd6742e006793aa0c82410018ee6640b64ae67a2f2064b05067a3b6e5ce41)) (cond (Nat.blt j 15) 0x54f5de5dec029d94c1401af006cf1d9803f2d8c100edb65041b802e994c100fba6404036dd90116600fdba707b6fe9ec1dbeda7a076ffa9e813a31691f5439c5d643a045ac02e1904100db64004794036e11011771ba5bb065c45e42d9086011710019e30bd065cc4ec1e4d287b82061b5f85dad4b46941a7b06aac4c49ac4bcd9d0cc5945980301e1cd019726b613a081a6e5fc6fe068d07dc5d0dd8ea0ea8785ee89a41aaa0019e10771230bb207b0b065c44e44061956bc183d06fbdfd5fc418b7c9da75a04aa4ea048543741310c95318047f0cb4cbd68c19818357c5844a0006ce819f0065b9ac81d1cc1a6c1d402e9cd81068f43fc2dc41e91e81c3f1b1350b8065ac1abf06ad41a75069c430711f222a225131066ac7e84c03fb1769ce8113e12d2bf12432a06f701a38001a6f069cc1a7506acc4d0e8c18e126506aa58e49904c5af41a3913d13736f1382321ba1f516d0019ec101c1cb165c1ab6081c41c86540067f401d8c8415f2069a07b5bd80066dd49c1e802a1ccc10019e7067c01a23067c419656a92217b506b0f766f0668dc9d1481beb072060e568fb6d8ca4106b37406f8bb6dd0a41063d418a90cb63180401d8c44119ed402e5c8c156a1ed5c4ca54ee8ac10c9a1a316420a041baf0f40f216c0019e95bf5e90600f306a9c5ac18630f10032dd06010cb74380418fa (cond (Nat.blt j 16) 0x106da419f76735bb61fdc03ea1d41061b81b382322c00000fc13afedbfa8b041ac3b6596010699d08c5b85f3fb6e82410c962180432590e0196db74a041a41aa706a6a1459edbfa4b065b6d0a81001a6c0699818f006cf81d1fc0cbcfe8a8cf27b63c1fa061901b2e5b01b66a07ee1b43ea00db95204036615c143400cb950050d48948841af733d0670fed85804fc81a1306ab19e836dd0a0123c067ac726dc5db73a071761ce8173b842a061cee8ac1db8ea4b041a36001a65068ec1a6d63d5a500a43270418e406ccbe9084241060dc1b213e979f8cc88fb49d802e595c10b61b2066f9f806987e8ee8ee11b16068d2e1fa92c10feb85807adfe92c1d9eb76a0470d9621805c96cb42a04192e421ba0b040068c01b761f2069c1ee05f818ba06ca1ed819bcd74ea2b04723b3b13af2c1a2b0d96438047bad93a8ac11600feb6580767ae1a81eb8fa7b040062cc1abd0609c03150d0106bc3176dd281c5d743a046001a257ad1730608c1aed0edc95804372596013a396cb74a0419fe743ba2b061d2e8ac1068f80067fde9c5b5ff41ae7062a41af71e156900feda505636e0fed958045b8eb43fbae90ca41eba2109042d4ce773fa9e81dcfea8a065b2e928100dc7640419ed0dc6438061f2e928164cba2a041a3e1b4066800067cc1a2577d2bc3a71b5068cdfc41abb061f41aa706aac1aeb 0x106cd91801aa80fe96580465c1cec5a5bb6928197eda4a04a8cba21932cac1874db2b05d6dc001af2065a81bb81135156b6374001af106afd8a418bd06e9c186b0edca7804fd8186406f061988b0196806dd81bb66e0061b0029d954100fea86050b3b6ffaac1edfea7a042f41aaa06a801be2c9dba7a0403b61c0100cba46042d2572e8e8195cb43a0402e8c94100ba32307b6d0ca41fedb329053c41c7e06c847a43db2b07fb6c824100ba20306886c82c1751a20b05a88d800069ec9b41aeb064d41b63062a4cc0183986eda4a061fb692810fe8658065721d2815adc8dba7a043b721a01001aa406ad81cfa0b2060b8db50e0b84182c1f242806fe82cc02a595c10e106c4774730617c484ae0036a54416780c2e8fc82907cc3fb696011a24c1f8006a981aa00ae060a8da50d0af41a4ad59d818281ee4247003659401711bdd26123d06afc187d06d9c192906ddd7a41825060b47bc8ccf00dba740403b6dd410b31b9db7ea2b046ac281b0fed658052c480689c1b4e83613a8ac108a990d0ff0fe81d81a7606d23a06e1ad06f07007100192306cb4187707206d848ec18210b2074c5d843a048941934843b72b048de5ae1d281c5db84a046b80063f81b6c067e9ff01abe0cb7428065add0a8126d42c209f50f8006a8c1a710739c1fdfecce9094ab9a2a66670ef7f91bf3f54613c18fb))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x5ca11e1288b9b6e8842412a1b73ea2b044a04c03fadda0112106db5d9cca81ab90f70f195b842a043cbae3e92c106c94006cb01c72066d81c2406ac9cb99d83cc18b20bd064a81bf42ee46c0bf0e006c9821294e2238183858e88b4d8038838c3904b01b6a12d7640f40fc0e50e6019d4192906fcc18b706e4635bd0edc7680419b406f88ebdcb078e572dd28178ec7fb68ca410ffb6e8a41441c2f07906006806206ddd1ed7cc1af9001b26062b02dc2e41b207286700ed064901bee066c01bbe06ff81cc4981c41b64070b849c2ec776073e00b7325043a43b43d5c86e82c195c873a042f31f6d0a8106df80321c8c1001b3206c8018a60b10b306be819e8075a4025d94410975218061d6e8ac106db50f418fb06f9419a706ed599cabcec43b6546011ec731ba0b041b730bf378fa43209050cae82c10b295db43a040073f9be59842f819a106ebc18f537c06efc1bef0629419bf00cba2504036e894138f42e90c8241edfba7a051b519cf06b9559c1b631419af4dcace9c78cdc2e90c4241873db2b0401d0c48106da00073d8ac41b2f065e41ba7063b4dd01bb7061f41b2d069743db2b041a65bb5d2810692ad30006bb018ea06ed18d8e23c2ae06cb1bb82cc18763b5065d81ba437106f90187a26400eda840403b6918106fc81abc00edb4505495cba4a054a15ba4210907ee90ca41 (cond (Nat.blt j 19) 0x1070c819783ff071881c72064a001d944417b376f0ba33606917f06ac54a549f73ae9e81a43cb2b045ec1b6d0fdc768065771d28195dca4a06576e9281873cb2b07f7288641743ca2b042aa5761ce8106eb5e9e1d368ac1001b7f06db418f52bb6d3b41b69072cc1a35076d81bc1c1dbdadc4d019f707094196b3f2070d41c650ba07106ef462260650b816d069a41bab16e0d085e94d984f568402d0c9410b8001b6b063ccae53ac1b674ed06cd41969070cdad41a3323b07106f8c4bc1bf53e8ea43209041c95fa5f2d0e81001b68076f85d81a30076c4899bc0032dd801543e5ac41965070bc18f158fbd79518418ef2b54e706d8d3a45941cad0e432932506e9c19f1070fdda418ed1a5071a40325940122000dc95204372546011682f695ba21a04594bdcacc03a8c941184885841aee13313532257a27513813900fecb50773fada810fec658045ab193a8ac1001b3d57173f6a712400ba4250418e42aa4bc06ce019e6070d01ae206ee8193a070904f01b7a13d126774124244a765ba8ec113100eb745044981beceb421090773fae281863ba2b061b2d0a810dc8638040066f81c2c06ae8bd849c4884f448c1a30124001b330b073567d0fa062eca8419bd06f9c193112c06facee01bfb070ac19fb075f018bd203fb69e0133d33e3ba4e812c0f35b022023e42c1fd6602333662a376c 0x50065a85d41a6e071e01cbc72e0edc968055e4ced1ad8b725f692c17360fc975804325d46010084325041b27414bc1b6900b874704cb9fd81bb800edb85045c3b610ca410fed96804f9ce9d8ef65fa92c10c65108071765ce81435973ba2b04006ed8196047f56a06e90de01bf6069801c6a066d06bc1c6e43b071f81cae720064f0193e1f41e4374133547b07b47b90f8c98bc919402e5d0c100743230401d0c941069bc1d6d26a06cfcbb52e0bb0f31ea4dc0d9c4e0a00fedc404ef4ef8a804f83fb25601843ba2b0402e108c1138db4ea2b044d7176d0e813e04f3b43ea2b04d84bf725bad2c136b001baa068d01ca206cd8db01bea064c8be01c62066a10bc193056452c2620a21a606617d36a1ae17e2bd64cb72a045fc6d06801a80069c01df1266068c81c60064c01bfa33a3bc865ba2b07276e1a813b106356023f001bb706eec19a3071b44881a2f070f446ef1e3064b46f4bd4b850d01a610087545041bf4064c849c3a0acfb6e882417790f8437001ba2077e1e91bb05a4192a2f0068b01c3a0668109c1c6a064b01930072901c04d14901c50a962402e8c8410668419a7067a4706fccccd0d57f5a9de3b40ba0bc0ae1a64fd52fd8eba7a043f65460106dd51623c8eba7a041bee0fec868042f8febfb2c82412c0077c41be977d6e516200ba4210419a0622064904b01a41a24)) (cond (Nat.blt j 21) 0x1001da32da0c1a2706f9d1cc19ff76f0668c1dbb073bdba43b42b0400768490c18bd0ff074cc1be35bb074e419fd76d0630edca98041cec53c6b2001d7f071c5ba47589841d2147042e3ef5b9065ec18f73320a142346f7fb7a700764110432d906010c1e6c073a41ce70738c19ef067b5db7b6d90e41066d01c70069b9494182c061b0d0687304b332c7b8001bff075ec1bfe496d418f346b00edba3048f01cfc0098652041df8064fd19403f6e941064891a41bea76c00a873505b841ab7771edb974904b00a843305cf5cfddb41c692be0689598d7f4036e59017e400fda45041ceffd4210905961086810db651805cc0cbc1af47aa0d1c60ca902c146e071e5b94042a690af1b6a168101ad81aac7665a63682b64786a863a3d999d9117ee060e01826517430a057001c2006fb84c819ec065e81978065d9fc1ce01cb64b733c1b55a206ef196b406aa9d904075084c54999f0c5a43662fa0e82fd06c4766f63ba7e435990f5858c00798dacc1aa976317f56f067b419f306edd9cc600dc962047c5257c001beb079856067a41cb36b106a9dd84197333956f065d52d15fdfb5cd46c84e02c1bd4718517d56d56b441bb50fdc968065f2e128197cba4a05499933873c5fe001be7065bccd55ad27e91346f100db9620419704af57a00cb962041bb36ed0678c1cad6ab06a85cee5d2e8ac1 (cond (Nat.blt j 22) 0x4ef419a15f9070cc2c5f0ffb6e92417a04ec6ae7b806bc82d47dc29c1c3e001dbf729401aff7b975ecc1d6b3bb065fd7dc1c310a0060c41eaa2ddac59819c1e3e541d69064f4d0a106694193b301db5073dc1ea82a10b246f42f53d0a90fec968048f4fec918cc81bbc0cdf5df93a9ab0285ed828c325cc60106ea42ad2f80071801d680664337f67f277c072c36ebf92c106cfd2f3f90c824106c726073900723281af97b35deb4ed419795f1070ac1e8182b074d41901e340a57396b3c6db95a055b539256e90e8157837606a001dc1828073b81d32061d018720a47f04330a30a101bfc606bd5ebc1d613b1064c4036a5881076a8a074f8193200ca962041d4d8c772506daeeb5d0e81079dd0894c159cfbd84b100a3200040076c0639be98079fc1cfc073e01cf6068a01a2606881e801a2c067f019fa06fb81bec07207291f803b6a1a01dbea86a0419e6060f819ee5377dd88cfbfb6e8e4106d9418377e93fd061cf1b69d6814e3078009063a41bfd081cf70688ddf41be9079065849ddcfc007a901c2d063a01bfc1e021bd1df81841aea7a400b9745054074f53c4455dcde841be700b98410418ea063b21ee90e810709c007a8018e41bc77a0d2c81dbe6e66a447606607008196406ae95a1df818418ee0018e3a43ba2b05b90191bb81ae477e5aa5a806fc9f06056607937877c63e 0x10798402e90cc11fb6f206ce06e479cac42951fc1b66066801dea071b01cb806200a865105bbdbb465331fc0feda680461e0fedb219047edb9c3b6186014d986a751a0500b953b01c0b94f2065e98f01ce407a941c6606db01b28075f81d3e078e87809636071a81e340eda76805a073d4d078fc65390b752258353700a42030564af63206ef01c7a133001c6d974cb2b065d36cac106ee47cd2b0006c881d782418b843d974da2b040073da9cec86c1ba73109041bfe36c530062d21d32cac10dc8738045e18a09dc006bec1d31075c41b3f6290709c852d062ce196886c1062c00288414100ba213048feb2109055bc9e75d3acac195d743a0403621a109843180428d3b818b9a43b20b04247b5fe06ea01c660ff03fb6882415e2873da2b041c3f01bc1b801c62070f97e97811dc00779c1f81bc1958081c2b4b77b3077fc19007305c1b267e070191ee81d72075c0f8819a65fe070e02d829c1838075881cfe09ec018d6893c9c89be1b902a1ad02a5ef82a82ac1afa06be02b01bb20bb5ba06fd02b4ee818a2071902b87f42bd1d90d82c1ba82c42c82cd39c2d0072f581b257bf0637b9075c4f8419a55fd070dc2981837075841c01961075bc19632a706e6c1db54d8b41c829c50db6528051f418a206281ff81bf2fda42190596610a816b001772b481b217bb075ac193f3c28ded41d6d))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1064e04cd5b01bba074f819f46b607ad81e6007989a52b2fd2c7fa57290e812c1e6500dca4304b3b73100edc83804707a8dcde0f2d0a813ae00b421307ed084241072edafb4b069cf6cac1074004a958c19eb6ad2f4381f27063941daf07ab548bfb6dd241078f0ebc1cb6060060f81d68064c018ac07ba41d7c078da572e0e8100b83230402dcc9c1078d4d077ac1de3064ac1d3522b187229ced02c1075b8e9002a1c841ca7d42b0403089ffb6d0241fed421905c86d02c1c87d42b041d67001e6607d803f54d81ba4072a94060c81d3c064801db6060b81d28066f9a801e28079f81e2a073981e2c0a042907bd8f7402e9c8c106c8c1b2164d27b63dfedb429048e81803b72a2012e40ed8658041e6c00b7203041925062e5bfc1965063cd0e86c87db4b04306580c074fa1b6d0e8100197257b873b21b046fc0064803b72160123b85ca73a045062065b80079c41d2f401af766d00ba423041da84e72e053b66a06b881af0072c8b06206fd01bac063f018b0063a83065b15d41825769ce81001936431b20b041d3386cb43a040073cc1ce90ea52306dc4fec1cf7073d419ab66d079ad2a8af07c8b0087651041da2074a0193e063b019e90ec86c1201bad14dedb2109052fc1908420166106fac7c837219601001eb81f15c3b61d6010dc87580588d8f52e80061f018e6076987a000e04f9 (cond (Nat.blt j 25) 0x100a432004187c954ba3b041f775a0066944fedb87904bf652e1ce8106ef40068801d34381e7026217b4e0068c9cc04e0187857d066886c81f39077ba532d8e812fc07a841d6194cb83a04ca81ce5321ce81062f402d8c9c100dc871052621ba0b06192e8ec1076fc1db717e9c8424123d376ed8fa7b061b6dca81079001db9065b61cae82c15ed066f8016e073ed69c1a2f6f1241e350788c1dff06ccc1f3c06bec1dad065d4029cc941a73b32b06e9c84241065a035633356ac2a8074a81f25874db3b044076ad7a01cab001fac06be1b98ba1b901b7e33a074b07ca1d32cec1954cb3b041da85e5072a0007abc1fa916657f0689dba41e6f079c41ee9073cc1d3f075b01e750e947207d061ec1da50db865804196c06907d8818e806480196a07c941e22078a81dea076e10f532e4067e96c4c070c002dd00c1060066bc19ab076bd5a4527c3ea3e322d067fc1983f72a2011dc995d2e8f90ac1da7e42b05af81d0cc803e71e97233315716bd22e9f90ac1067f003ae9d411f485a721a041e7adc8424186cb72a04007df4ae41d79065841ebb0cf8478ccadadc19f7070c5ce419a51ef076947c81d99fc7c1c86e1b90ac156a001f7b2b71c9c46e87b4b00eba450772bad2c173306fcdacc3729da01326a73cb2b0419c0073801a81868075c8193a5c18b607bcc1da607cc018ee076e01df8 0x4da8db4da01a35071ac1ce5077d40069b81ee407ac01eae069a01c764ed0c1db0369066072a832e54e01065e40076d019a207a07af0184ab923b5065e01df2071a0ed0d94faa576dd2816f30ed953804007cb47901dc1ab900ba760041eb8528069e9de09a8a9c1a6807af9d3652aa1664ef4f3713c43b724e010edc948041841c6e098543805d0769d83e3edfa76a041ef2481df6077a8eb0182e2a40618a172dd28100ed654058bc2550c2010954318043b7196010e90ed5438041e3e0749b1b6dd281c8da76a058f419b6872ba1b04196d072181e7793c642a064f218a814b4862ba1b041de0436210a040074a89ec2550860154db72a040076b463b107b841841ea3138068cc1ea91cb075d41835077ac4c49f40325d50100dc97104632e27337a2019670669c1e3113f43256c0c1e23066cd8b57d8a80a84cca5f6d0e81001965078bc1e6f741e7f32c27112d33b273077bc9d49d09f41df346727762b066bccfcd9ccc09d80701e7e133068b81ea400cb952045075bc182f07797fb6e864132926e12a07bf81c28076c8dd402e1d0c1874ba1b04196007d066801e6a078a81eb813842b56527933a066a98991897bc9e0cd81dea001d71fedb84904c8cc841bfe0709256e10e81076b41e2706eb4193d001a26079f0032e50811a04c1e754e5068ddcd44f41ded0799c1e35078cc1e2d)) (cond (Nat.blt j 27) 0x107c919cd98d8c83b04067d01a3e07ae8fa361f90ac16206695fecbafe4b05400021d0dc107f8802190cc13b8286dd5c9d9c1a33564463079f41e7943f07bfd9b98f97b58b439c1af7234071841d65ed8742905dc0ac8f8b1b61ce81070bd08c314c420107ab367a9da81103658c60163a49cc6882c1074d40069f91b41a64964ba2b041d33001e66077e01df70be07c815c06b88ac1ab01b506b881841a0accfd41c94e58b032594a010c96508041a30061075f9384f141a263ac0c9541804534196707af433a600fa845041ca83bc078c81a2c070c80079846a41aab702e41efb1b0007621104ea25ae90a81079b5894e98badcc4e90e941deb4a60b6fedb7290423f1068a0f80ee0ea8ea4007adc1e63078b401d084413ee06a3a60c6421804e900190c8410688258ee8ac14630c96318041a6e002bc1ef12e33ad070f41de337c001de817e0ae07bc15801ab21fb5295fc068886e01e6837d075b0b94021cc941101eaf07c064e41ff30a83783fd72795db72a043b655201002a81eec3792e1075a14f01aae1f752517a069f0d06ae819aa30a7243780ed9438046078b41e21075bc02dd0941071d8fe3276dd28194db72a0432508601002901ee637306c874ba0b043a01a3b96db72a04dc80076ecdb01c6f07c077e65ae9ca81073a0dc01a38001db916f069c436e59601076ca5ae1ca81 (cond (Nat.blt j 28) 0x107de8a95c077d96dc72109041a31516d17882ddedded4fdca7329044dc0329c981522721a40b04029c84c100cba230569363a9da81fdba409057f85077d8a0c54218042825c5d864a05db590e1cac13ee3fe3f2068956801aa33f34a92b8068acfc01efb001eb0068d001d0848107be509d983b61d024163d06b881d0fe801f94a107d841b1ac1a819bc4a41f6b5bb06ce428646a107a8403258d010087425041ee3068bc1ef5c5db93a052964ee9ca8110007ee801c841410a0c01ee307ba47cd1ec1f3b0666aa67a07cfc48c807d955f1a959a59a09896d41b3327057e66f0758c1d21071c5b9fb69c8241060d01aba0074210041a2967983ba72a041eb867e07bb81eecc5db83a0618e9cac127c67a67b001fb307b8c1f390fd00ecba3041f3e1ec57547407cd1f67e66123b5ae06cb09a42e9c8601095d999c1c696bf128060b4197767907a9c1a6d001ea2069981eb006307ab01efc1ea47207cc9d6a16716600fa2673eafdb962904e07fbc1e710a0d01ce9575182828581ee1076cd90c54318041d6cc5db64a0419d90ee8ac1067006431204026107bd81ce45660a0bd71e457f77407a991b01f2c67b66b63a6390f44273f0c5db94a0761fa8ac1ed87209056fc1a2b4a31bb06abd1062075965ae1ce81943ba2b049e95883250c601c9db84a040079d0f1bc57776c54ef18e81ea2464 0x54881d2d26d0e06e217d07efd8bdd857e18a018276215f9401ae95fa4f90e646d0e26eb00da76205ec0183a069b17c41f324f407ed1c8dbcdb881d725fa06bb11b4a47a07ac8907da92c7176d8e81141b3f0087421052981cbe66863ba21a041ab10ea96b843a040077d7b690824106ba018f8078ea5ae10a81001a7c141df2001efb075fc1de706aa53f41b3d0e4431a20b065ae90e810028e00e04fc0b20e14664fd4ae0ad0aec5d963a0400a3ac1e2c0e2001ee307dbc8f53941fa50b06f46e46b216d07ebd7fcae81f7f069d428b5072ed7a02c81b396c1d79081d63075fd7ac7d50f82bc023c0af6b12b916c07eb97f81f7e069d01cba5e70b106ce17ddfb17a41f7807db8b4e407e91bcc1ee4074f1cc3d862a043341a6f069a43c57b16fc0150c08106ce8186006bd9ba90125007075f41f6b07b841d3907dd48e53841fa10ac6f06e066f6af205a41fab2b695d874a04bc6d874a05294b00c542204031909810a306bc43188420124a2c007d941ebb074cc58c1f75069ac28ab2330a66a82b007e957d41cb15be0a806cbd1075bd7b9f8d2ec1f7b6ea6ba074854901f6f6a90fedc3804150842011e9954ba2b041a3a0a2436ed87219050c11f71761d28107c0c54308070f658a8106ba03e3b6e84241962ba1b04007bfc1f3b2294b107dc41f1b81ac03fb71e0167e13806da01f78))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x11e0069a5dd85a9ea81e710168c1e6006c81e84007bbd8f41d65072d41da55a207d8c1fb706bfc1e3f06985e80007bb842a44ec722631061c01b2863c07590207ce01f2c0a3f01da407fa01fb65a1069801afe0fa001eec0ca8d3ac186f00ea84505c801ba67291b206ea81d2c077f01aba06c901fe46e506da83f1288007c981eff1b107fcd98ca84bf94a41fe90f47386f62dbddca120a3c1db86076e41dab0739428ec0729c1c7b0a4e01fe507ea55c98b076ff63c0a3dc1b25201d3524a141a3d1a1064078c41d614a706bec183b4ef6350efc5d964a0713658e8156306ce5058c8281078883f8007bec1f2207cd43c1bc8be86b41fef63f39da81ca36280a3b09f54941fe57347246fb06c8402950cc1071d81db40a4cc2e9086010a3c4029cc841074ba592e8ec10c9641804b8428fa625076881fbc0ec079a96b58cc182807e803fb712010cb954804590325502010eb06d941afd06bbc029c40c1079895c41a81aa095b872a041aa50730f4061e713618e81863ba1b05c8400e36e51a007f898c89c0bb41fa2081af40d7c5cfd7f41f725fb06aa01cee00283507eec5fc2901fe126f5f84f707edc389c85b91c998c41baf2ec66b6ed6b85fa6eb760001eb848199106ba948c1fa00e16e46e317e07f818c09b8badd897e58a5ff9bbc207bd81852c429c2ec1e38001f2507adc1ef32ea (cond (Nat.blt j 31) 0x41fee07fa17d17a0307cc818b6070d018745f0dc9e76b059d81ab1064b5de400a6a8ba81a81bee7711fa070a85ec19c1e304e617867906eca576e0e8107ec54854de1ae9ca810db863804eb03e97af67aa1a81061b81c2e0029a507dac1f2f06da4a07db41ff36730620a28c7d41941e2b074bd384d899f418e94b727a9ec1062b94e41f2a0a3cd4bc5c81afc06d981bac07f993f8f8c307ea90ad0aa5b2dca815e64fb3e91315310029a207cb01ff61f2062078a13f19e818ac07ca1f06fa92f8cfc7c61ee90a81007620105c8c193edc5ea4b053e11d4037254010d96208054ac4ac00a5f191ec701c3807e98af01be0763078881d264b80a0b99f8ce4292707389be0182966707ac98062981f224ea1c1a7807fb81dbc52606380ff9494f89b994a84ec4a84f04ad3e4036591010d9421804207e801b381e957c06ea0007a9d0801ae994cb72a0437250e0100287c0a5d9bc87996074801c3207e8029210608d2062801efc52107dd13901eac4cccc2828678072f19841dfc4b22b663f0a3a4372552011a36bf0a4c41aa907a9dda10661062e773a9da8163700db6520403719581301ea03f906b90fe2572dca8154cb72a06172dca8173f96cb73a04365486010dc5438040372140107e9c03659501076d12ccef83e01fb40aa94d863a043fb65201006dc7077b41cf106c8c6d41f67624 0x4e90c9dac08dc29d48c1c2b075c41e3307cfc29130a1ac28690a1941e31077d41b3f06bfc794193174032d94810cb6508041c21972ba1b042977098210804e063b41f6956e1eb07eac1b3706cc41e2356d7b30dc953804192606f6a51e256b46400dc6540436550e011e207607752916e1200fed9380403724c8193d862a064f6e0a8193c872a0479802e084c1dc8ea7b04258842011e4078c8ac40259090107e85280007d80283806cb8283a6ae076801df607df800a6d428bb07cfc286122512a0a19cbd59f95f4283d0754f17a71c297d0a5ec1fb17f30a6a0015040815fc0c1f3a06ff818be6ac072b01cba07ab81fae064901fb2773075f996e10a817f0079ec010297a2f27f062c07206fd9bb9cec8881bfa07eb819fa06f078e01c6e074f028646b436f06fe019f673807eb1dc41a6c06ba81a780a0901ff47e40a3a99f4fe425d481fac1fb4070911897d4007dfc1b88841c41e375a47b807fb4fc918e5b2d0e81065b801ff06f06fdc1d3906dcd407ddcb0a394407ed4207cd54e8f06dc5cc800c1fb406dc9307dd81ac1b95d87f8286033d36b0a1c018b8edc8729041dad075dc1c3506ac41b2506dbc187577b07fbc192f4356785f100806dc1107dd01b01bf007c907f01d363a00a49c1fbc0692ec7730a0f01c245740a0f8cec1c2c36907ae97a43d87f43f41b2406db9dd0297d)) (cond (Nat.blt j 33) 0x1079dc1e73062a0cec19a7065ed5c019730713dff01c71763ecbfa8b041862688cd90edb938041b3d6f793b872a05bcc8d327b59681070b43fb24e01065661cb686c1065b6d874a048e9dd800650a2bc1e6106e941df30608c907aa4c0a3bc1efb077e7721d0a413c196a07ea81fa43f30974108043065f41e790779c6ecfda8a0418e7001841fef0620630a2ac1ba107aacc842a240a2b41e7362b079fdbdc1df5078f41def7ff141ea506d857203ae9da017700ecb65805dc1cd72fb6a2813001028a706df429bd0a6fc2a200a2a41e6f62716300a4213041c2206eb01c600842108044cc287b0a1e41db7077c41def06bac19737c071a0a2901e3606de81de87f8078d03b6dda0107e9c55ac239db87429041eee079f3f6dd0a416bb0042100041ba0078a01c360a1d00541fb15d606188287f078c41b750778dfcc29bb0a1ec287d0a28429630a1d41fe5069b41bfb078fdf901e79323065bc182b06cd46f5fe03b6e56012bfb6886415f714b064b483f60ec9638040259484131b901881bf51f53a4f2d8a8138007df41e2bb8da76a06e1f68ac17e506da40382876078a02878078c81b2c0edb658076fe9da81078d019642f8077e829200edb8480419236f73ec0ec95380614ee8ac1098430806572d8a816ec06fa41c2dfeda10906d8b686c10020a1e000c1f250020a1c800a3b429e7 (cond (Nat.blt j 34) 0x428bf624573002d02d82d428220a3d01f321c1f08060ec1c603ba0aa06bb2d9368ec11420a3b428e506ddc1b7d062d8186b0718c29818419ad2bf109e1d9800a0e82c930a08128429a80a1881ee407ae09e02a420a50a6286f800650b30b20a1b41faf06ba419ab77f0ec965804b7632a65ff3000a0dc2bc2c018c2c50841ffd0a3bc1f2d00ba762041d8036e1c41060d01c393b3b73da2b04d06e0a20a1c81c28061a81e680a1a01faa47b0a68829ba07dd81f6c07280261506010a285cb64a04cf89e4a07e8070a3906d832e192010ec8648041efb3f6e28106685dd51a6152e8ac195cb64a049ec00a6854ba3b041b6d0edb85804183a0750028428c036e88c10a1b81c260746a72b73a2078065e81f2efecba09051883fb2520194cb73a0428af001f41f900a0e01e2200edba6041ab306684182a07de4282b0a18419a906ac55e01c5a841fdd00cb6540418217ac060b5dc01c2600feda7041da520186f06625c941f63070e49bc7dc025504810cb541804df1cb097a8c9ea76a041f6c7a63e80ec9418041bfb26007a9d52e1ce810a2981f2c2a00ffb63da2b0407a6070a1e88ddde8c007314282d07dbc3b6e520175bf0998187306fc81f6613b54b872a049e432d50e010a2801ea0001b41fbf06e06f0a2e428b70a2cc1e7f079a41bad077ece060ad4441eb106db418c907ff41aa5 0x54a09b9f27a0029c3d43cc3d028610a2bc1e790a8841ff1065a828b9071bc293307dc41b2b0a28c19802e9d901062c018e80ba07ab818b506653d40f0a8adce41b740a4b01ef8326281cc1bf206fb88d428fc2e80a2904636e3e9ec195cb84a05806bd98fd97a30615f9689a94909d9b0028c3bc3c03c41c0287f07bd4292f07db41882dc28b5071ad4e8d0a2ac1e750a7f41fed065981b270e7067a43b6e1a014b14b27ddccfc03a41bbe7a1060801cb263d63f0eb95c843a056ac19f7c84da2b06d0f686c1066a65bb6d281578001f43ac28a50a2bc1c6507a941b6b0a48c01d0c8415330a1e02a3b06c81fdcfb41c3a070d01ca82b36b20fd260063b828b265b731a0596e88681141eaa067803b2dd20152f1929c00e40780e60a4901f625c2b028740a2a81c600629d4bedd368ec10b0062841e7f0a0c4287f079a42a360a98c294186a071bc57f23e81e9070d41ca30719418e62eb6ad23b0a2b57e6e1f68ec100b873307fb2e8a41066e81ea44a252a0028670730bf0e10e20b50a0b428ff07cf520a74c18a20a7b4287b07ef419364ae0a6d41af70a1bcc0a3ddfbc1ee500db64505fbc2d4bcad0f68ac1071ac98dfbc2614c60122e1368ac196cb84a0432e10e012a10f68ac1ecfdb9a071bb612814ea001a42d42dc2d960a78c287107ecc192c06bb42b419af7a3479182bc1ba5768)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x41e2f068e41a610f67bf0ecb9580401331301321310e507a84296b0a3842aa6066ec1b3557adc7432905506d883e130a3b0282e07ba0c981864078b01b68441a2c0a1201822067d16f82061890141ca257201a825bb1d28127b3f69e81066cc00a1eae3f69e810a2f5ec12195d53b47ecfb86a05aa54004ac28b01290bd0a2e41e790a58c2a7e381b3b0f130183d0a2ec28e50a09c1ee12ff078941a2506d8403699141181c7056afda21090419eb5b55b6060e5eb0ecbeda7a055c13a3b2ff6ac1ecfda6a05a8ce00183707cf41b3b0a2cc19290e9651805d916c41ff409643180400a2a028a40b412206ce01a26062bc28b00a9d53bc28e20a5396d81e70060d0293a060c018fa08182f071a019260629d79c1aea4257f8002cc3fc48048428af079bc29390a9d0406cc439f6dd0ca41063e018320a2c01efa0a4a01df60a40a8b028ba07ff0197506cd81fc20f6067e117f74e14e206f7a34200f906fb81830073899bdf883ec1a2866d496f135019bc556b000fd0ff0b10fe07e0a1ac28ad0a9c81e6d0a4df6e90ca4106cb83901c01ff40a3b028b807fe81eb42f2060c01df40a8a8197306cd2e1b68ac10ef0612c18b30ecb8680428e82c1881b2006ba1fc36dc8424166806232d141a92edef7b2fe9ec1060a938818290ec643807b3f6da81002867077b57e01829c9ed86a0419a85fd (cond (Nat.blt j 37) 0x1078b9ce07201ee2181aa2061f02072c01cba0a4b01a01b78665062d81a76003ec5a05a4a30506a84187b0a3e41eb70a6841f630a5c41e3f06a8c1a6d0a3dc2abc0a48c28650c3b41961061d81b296f6060f0186e58183dcbed86a04de800a3a459c5943e569c8281e2b7330edb7580429fa0a3d02069f81eb40a5f950a0f02934061e028f6078f1cd0182f0a480286206df1f4819a306b2dfa5e061d81a28617c970028e71630f70a4a41cbf1880a68c1fe1078a5ccc02e9d98100cba64041efd0699c28fd0ab8428f10a98c1f7707dac19b70a09419320a5ec1ce306593fb5d0e4107ab8da32fb5da8138013e0a2c03c828fa0aaf82924072e8297e07ef028ee065e41e3a07da019b40a08818fc0a5e01ce0173065841efa06f801c220b65108041f27073a4013c0f00a3e02abc0a4881cb80a5f01fba0a3b01a62741a380818fa42a07be01f6607b8019b20a0802976072f8193f06ef8d903f8ce984fe003bc4ec4f04f41b73701a370ac0a3ac2ab00a3dc283907bcc1eab078dc1e33061bc28333310a5d428ed061ac292b06006db448de2428a92c2f02581b635a56ac3274fd061b4186c7b07e006506e06606b003b84e828f60aaf0036909410a3fc1cb5ba3da2b042e4283606dc03b2dda017803b2e101069801bb47bb0ec8658041867c86da2b0578c19f25e20039c28ef0a0c41eeb329 0x5dbc18ec0b906ed8296a073b97a1be41d306e0db421090495e295cb42a041c15983f807028f51a3070fc1ef30a6f42a01bb5079fc19be06aa41fb107dfc29ad06d07206d8c19a401b0a3d06881c3e07bc829bc0a706ed01e7e066f41aa807ec01f7e0a6b0197c081b01c41b620668c01a11a21356868c1c3d07bc429bb065ec49c2981bb316907ebc1cf56ba07df429ab0a6b41fbb0acf018775ec6f62018633d1074b41ce9062c03d8716e066881b61b74da2b06172dce817aa074a50cdef0287b6b9c87da4b0578f6dfe92c10a38f2e3a92c10a3a818e2069d83d94f8017b0a3b428f7504bc1e77066d81aa100dba33048064a41b6a073b81c366b3079c99f41f760a69018ae00dcb9004036e614106ae018a6c95da3b0418bd00d8743055ed9fc28e4074804adac14e3b5fe92c1c9ed76a0403028e5175079bc19ae069e428b307b8c29ad07e841bef070ec3b6e5a01063ac00a3d428e3171173281ee10a6ac1c2d065ac1d8293506e8429018b70a2fc1b2b10282b07dfc021d0c0106e884e01b34079b019ab069d81f6c0a5e81faa626061d0197606385ec819710a0f01b300cb731805e898d8193e4740e40028e00a3a802e610c1079a419a8069cc1f690a5dc1c33371061c418be00516b0778801028f30087541040082a7b005a028ec0a6a029240a3e01ba007f982aea2c1a6e3418f7)) (cond (Nat.blt j 39) 0x400ad00874350400ab00874330400a5f818a600297500a54370400a62ff00294021d08c10029a0064d000a200874130400a69d4e0007c00854170400a691e9800a68cd9001760042103040079078b82a6a00c8745041e7b0698029a11c2072941c63077dc9001cc29740a6881eae0eca868041a3f12e0638419e3078e4192e061e01fa707095de019ac0a784dfd43209065b290e81ecafd4b0400720a98c1e750a5ec1e270a5f41abf4f90a80c1c73061d01c3d246066fc19a800292a1b81b707116c1b907fc81fb407ca01eb4074b01c740a78829f2067cdbc42f41a6207f981abe06fa81bbc6213418aa20c069f07068f428829c3b2e5a010ab176066e01be50a3f41f3706ed41d610a5e4297b062ec19bd06ee43fa546017f806695a9257b1ce81dc873290771cc42410a5f401b21b10a4905986d01ac1d26071b9bac7181f220a7b3690c82410628c1ead067b1006ab428eb068ec2d81fad0a6ec5d028ff06ef4297310297506f841bb30e417a064a14f02b569d5cd38b23b69e8106ec188019b6db8732904197e006b858819c1d22071a9b9c3da42109041cf5074dd7bdc8000a3f86b86b01945801c6807bf029e60b106ef85d01fba07aa0b00eda74043b5d0e0100db7470419e406a941fa50a6cc19a00a2842979073f5b881fe30ad9257b692810e9521804516a0a2cbeda4a0428f4 (cond (Nat.blt j 40) 0x113f06ce001ae071a401adc87ed4b0401ab071c801a9b86dc4b0402ef071f401a6b86db4b0401a516f006901a31006881a36005fc1ce5006861d2e8ec100b9ae9f50ac100b92e8f50ac1005ec1835005e81deb005e53840178475009c8f8c0176079d40270621840b04026e07aa802b907bf40171fed874904016f07c90016e07c9c016d07ca0016b07cc402b207fa0016adc87439040168db8743904016607f9c02ac0a0e801642680058c9cc01620a0f402a8dba73290402a506cc002a51aa004f428b2004eea190ca41004e828bf00a8028fe004e36e1d0241004d82921004d42932004d02963004caa1904241008b3fb484241008a8197c008a45bc02282746b60089c5ec02260a5a00225a8621090402230a5a402225eb008841afc0088371084241007f839801fd066d001fc0bc007ec2963007e829640099819e2009981a2700994193c003dc1aed0098c1939009883bc02611720098089800a60fda7680400a45290028c3b29da01002847e400a0067d402377a5008dc88802361b3008d48a402335f3008c803b72481008c403b6e1010029a700ec9850400a69c2d000a6981a37008a4036e9d41001c0fa800abd15f000a5d8036a114100297f0b7002ec2b400ba00b87450400b83ff002dc02e1d041002aec00976460400a5d802e60cc100296a7b5002968068a800a59d5c000ae366 0x107e94499c0b3e83ddbc42b2107efc2c291200a818e068a01ae4077941de9301ded0718cc801cf70a9f48001e7c0ad985cc2b2007ef82c280ff0afb81fa4125101ab3069b916c30b00b916b27a07188bfc2b760a183fb68c2410a9ec2879141eef06acc2afd06cfc3f01d6f002bec07e8848c1e7a0ad902dd08601170069ace602afd07eec2c250fc00db745041aaf0a30adb910a9e090688c1abf077801de41cbec3073f01cf206ac4196b0b84218041de70f80a7c41d6b06af41b3d06cec19fb06c981ef512263c06588ab0006cc0d069d7fb690241077ac1e3d342af70acc4036d0cc1075dae5f50ec10aca43d1acc1db706c881b39001f41dbe0af901f7a0fb442936075e81de22b2e3b52c1002be207de03e4f07ea81ab207b0abd01cf006cbc8075d803690cc1076842b29077a432f2cbeda6a041d7606ad41dba001e84071941e3506ad01db9002af007eb82bf80771f60a0d81cec00cb745042b610a4a4406ec07e83e850679bfb690a41069a41e32fed4329042b23075bc007d801c2e07e901b7f06e8829ba0030708ffb25924107ce8292a06ab01dec001c02ae91660a9ac26652e4076fc19f7001fe60a4a02ae6167077a81da807cf05b802b73ee00c90c8c19f800c881b3e006d7aff2a28100c801bf8006c81bfb00594a9c0164070d40163066b4016206bbc01adb9ca86a040))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1078b41e210aa942aa10a7972ebb52c107ee81c41dfc06ab87d43b042b3b078cdcc6902c106dd819b20060aaf44c42949d83102cff0ea0eb061069846fc2c7513813906e26b06708d066c41b75078d41d6f0739da800142abc0a0b02b300830eb6707f1073982b3867f1e0075b81b3d06dd00102abb0acc42ba70ae8c28b50bf12f005dc30aae85b02b30db843290439c4b41d7b002b2e0aff01fec0b0d84b490aa17f0e20a49828e6071c02aaa185d4207289aa81af1077b02ba40e706d905077f01d2e074d040a3a87ac197d12a069959bc4ac1f24075f9bb81b70005175173203841c6f0aaa45f828e51240acb41feb0b0d44b02bfb0a4f428b30adcc2ba30e60e7102dd0c60109743180499d00a39dbd81a627029f312412832a07c841d7b481b6d074adbac197a002142f81c6c0aa982cf607ad82a360f3066a1bd41b6c078b80105e828e10bd0aca42cf50b84318041df406bac8a01a81c7c066982c64077fb690c4241002b2607f902c2e1250ad07a882b6c1c2d210b3fc3f0389bd8522c10b0748980fb0a5801aa7077f030aa881be7231131077a019fd079a8d0acf9c009743404598007de01a41e2606f8800ac8c5881b6013d22e078941c6506f84282f0680030b3ec3e1bc82cfd0be079f82b680afc01fa6127742161077c01b3f13c06b941e24071e81a620a706abc1c2e002bef (cond (Nat.blt j 43) 0x11690f1fecb749058817f858c006006117e12907bd02bbe07cf84b45cddd81871066e03c41d30168001801e690b2a46942af71b21a00b1f4282d1ad1760b1a40371d1c12021ed06cf07a81f7e07cc82d732f70a890a00282b1ab0a0c41e670b29c69c5f45f82d216e9468164321ba01a7740014c404101a0a0a06a09e05c45ec2ca016c0b10a4a3fb2e9241702d2f06ce1dbd8cc1eedb73d42b042bb6066dc0617079842ca10b1ac1e650ad944f41b6607fce16e9ca810f81a10b1d06b0292a0a8801eea07cd01f760aed84fc1b34069ca16e90e81a73c42b04032e90c10a7e45b83aa16dc8681079f84e84e551ed070ac04520a80b1bc69c2c6712207cb46dc2cf612006ba84840290c4c10fd0bc076d81db4076c80294c5c116d1660af84bd0c06cb4907e9430829230758c1f2d13c005949b03002bab06eb01ee107c946d44c0016d13e0a3132ebb4ac12e0128761b73d21b0419a900a242f216e8868107c984d42c7c1600a31281672f10669c01c2cec0f416516813917d0a9a59462431a10b04afc2c7a074e82a263741600a1062c02ba43771650ad92dcf686c106690014413b17a07d90029440c10bb0b90a7b42a330a88c9842e02d818ad2f907bdc1eb70ad85ce419b90ae8419a2db73109040081f21002b382020b0d01da4078b83c001ca0ab842b370b48c4d49e81ae106be85 0x4e072881d20b5c873a0429e30049c3a01cf04bc06e9c00a4445886c81f370b6c01b600086525042bfe0b0806c1ea879985c5cc1f7e071e619750ac1079841a77068c880870c3941d6d060e9c88784b008c84ec68c5e01f224aa073e87801ba306f98007f1ae07ccc2bfd232073dc50f2fed41090421be201eb407ae01efa076c06ac05f5729076ae90f506c1001f06a81f2f0b6a01b381a90c1c770a09c1cf50f86fc13b070982b6f101c27001e84e42ce80a5a02a6207bd84cc1eb006aa42b6e1ba1003b2e501071d41cf30f613907093b3f6a681070900073bc3a820708818f3074acbe04d000ada81c22b96d42b041b78073bf2fb6a681135001d01cc6881f270b6801b30073ac920282f1a916407dbc6f82b352ee0fd16900db873048e03945fc4b41ea812f865a42b041b7413fb50c64166a078e0bc418ecb87d42b055f15942bb10a8d449800f1071c9ea86a0558c18e9001b02c720abc86a81b78139079d0006b06c0b2a490f60f20efdb86519044d4580036e1d4122f07d9c49028b30b4885d85d02bad0aed41b2207afe1ae90a8106dd402a0c84116f16e086944074e41cbf004a01a4a903b2e16013c00ab806885074a8307281fd4a9000640b2846e42c770ba1a40b2a53079b41e710b2b450aafc6843fc3a46bc4e04b03f81fa307d842ba706d845b81f2d10cc4a8dfd3b2ff52c1)) (cond (Nat.blt j 45) 0x44a81fb00a7c81b81b428741f5242cf81ef0b38829201a907ed04acfbcf8419a11230a1a03fb1da017ed077944c58a460c2d76070d82c2f0abec2af707aec9a07e419ec3b9b6da43a05cbd3c400b607ec6571d0e8162cc74ea2b041f771b2002cc1f6607ec02c301e062a7ba002c420670661e707b9c9dc1f2d0a7bc29eb0adcc297f074ac1e337b326f7363ba002c4198194684307eb82da617c0a5f81d2a0ad90207bb01e3206bfc79400b0081fad2371b207e9c7cc2da517b073fc1d27074a571220fa1a02340a6a44a8192c0b4f81a63066dc8e01947945e82b710a5fc2cef1e65a006ec81ffd12b1ef0709189ca901fbd728001906f41f620b0b061fd0ae901bba16d089805a44806981abd074a01cfe1ee06ec42a7a12a002b46f01f610b0a47d42bf1081d270c29eb1b51b413012e12d073e49072d41ca9002b02bf016b1bb07d802c2a074907c1406ebc3fc3064a049449c2cfe0a0f06e0f8c1f28a86d42b041aba1b31b206fa84b81d6d06af000aa1691b907cf82c281b81d389a901db8546dc7a81f2606ae400aa0a91b807cf42db606d986dc7b45e81fa52170c28ed07ac41eb71ad0748c1cf906fe7b690c641123076d81db806491381ca41bab002a029d51660a8b46d81f3b0b0941bf20b6d01b640b08c6d47bc51af1ae12ac95ed4b041d72127126681a37727072b87064883 (cond (Nat.blt j 46) 0x40188dc0148d40141d710051aa0052760041b70031bb0050f206eb80102c7b0030b1f00082c7d003b83bdf788075a06e82a2c07e881fec0b1b021f61f5184076f8182416d062c81ca916f073f801c1d671e51a80b0c42cbf79d3b2063c96d42b045a41c77003b05075948ec6dc1fe91f81e31a671b3b00c287d2a616a96ca42a041c75001d631b507df42c670a3bc8d06a02ba71612240feb958041dac13d0039d807d07c106cc69c2a2507dec2c65086981af663932a7fd3370039c3982a240b5fc2c321b207de82c6407f90699707c07b1fc00cb86204d80cd5fec182f6b7062a461661ed00391406f9c1e81e428a0221207e860b6e81f6007de02c62082ba60c5b801a206bc888cc984fcfe828730038838c2db807dd82def06dfc1f3e0b5ec2c2e0b1801fe00780770a1f87fc64d23a71f806fb81c9dd81bbaedafd4b048807a1acee0f50ac1003801d47d420ae845a46a87b01fbd002fce06f841d01cc287a1fb087d02cba1431eb07ef06a02b781291f83f50a6d81cb73f1008804c04c400bd17b5790b0d01ebc1fe34c3a10721f20b2e06b41fb82610b4c01dea1651361f613713806d807b07ec7f018a02c2c06d4273506d84ef819f5067c400b4bc4d45cd3d81ffd1819f0002e81c07c02cb60b3e86ac8dc9ec2b740cbe01cb31fd3edfda7329044cc7ccfbc4901ebf077b400b90b8 0x10030819986b0003541caa0032720031c8b000c71ac00310009e0a6c0031c5c66c99d1902a2507499180070f5dd2829ae063ac698fb9fc800993967093dd35efc1db7071c418ea26b3ed6a77f107288ae48940094070b400db07cec00c2be20032a2003587a8010a0a8dc00c2d220032650030af90015307bdc01101ad00607fd401c18802050a8b40203f0021cc8c100616c))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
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
