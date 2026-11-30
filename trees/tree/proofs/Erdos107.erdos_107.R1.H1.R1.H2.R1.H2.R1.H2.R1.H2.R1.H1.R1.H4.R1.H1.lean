import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,true)],[(3021,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f209875380400f009874380400bb09864380400bf0dcb9280400bd0dcb6280400b80e809876280400b90dcb5280400e409875280400e209874280400e009873280400ab09863280400bc09875180400ba09874180400b809874080400ff0a921080400fd09821080400fb0a721080400f90b621080400f70a621080400f509621080400f30b521080400f10a521080400ef09521080400ed065210804007500fdcb404007300edcb404007100edcb004006f00dcba604006d00dcba404006b00dcba204006900dcb9404006c00eba9504006a00dba9304006800cba9504006600cba9304006400cba9104006200ba98504006000ba98304006300db87004006100ba873040540372d88101800ba9670401402ea18c100c00c876004029700b876404021500b87620401802a1d801004500261d90100000003c1440261d8810000002bc100dcb520401002ea55c100000017c100ba9550401002e1d48100000027c100b8744040000001f040261d10100800a654104018025950410040086541040000004f0401d95041001800210c84101700c4315040540250c4410130084315040440210c4c100f00843110403401d0c54100b00743110402c0210854100900742150403401cc844100b005321304024800432150401c600432130400c0108400100000023c1000007f0400000bc1 0x1009ac9ab210c8641009a49a2e10c86410099c99bdd0c8641009949939d0c86410098c98b5d0c8641009849831d0c8641008fc8fa1d0c86410021f8002124008ec8e83d5d90c8641008e48e07dd950c86410038fb6e602410038878baea60241003807836ea60241002f86fb2ea60241002afb6e10241002e86eaea610241008ab710c8241008a39d0c82410089b5d0c8241002c86caea604241002872e104241002baa610424101fcb741090401f5fe431090401f3fd431090401f1f7431090401efc74310904017d0fedcb804017b0fdcba80401790edcba80401770fdcb980401750edcb980401730edcb680401710dcba6804016f0dcb9680401630fdb7680401610edb76804013f1690dcb7680400670eda7680400650dca7680400630fba7680400610eba7680407c36e9da01004e43b65da01004dc3725da01004d436e5da01004cc36a5da01004c83b61da01004c03b21da01004b83721da01004b04e43ae1da01004a84dc36e1da01004a04d432e1da0100498a0da87680401242032a1da01004884c83661da01004804c03261da010030f90030ea0020ef0030e20020e3003e44a42a61da01003e83b72d601003e0372e9601003d8372e5601003d0372d9601003bc3fc261d9601002125003b03f0261d9201003b4372e8e01003ac372d8e01003983d8261d8e010039c372d4e01) (cond (Nat.blt j 3) 0x1008cb2e5d5241008c0c92ea5d5241008bbfa1d5241008b3f21d5241008abb21d5241008a3721d524100cafb6d9524100ca7b2d9524100c9ffa99524100c97b699524100c8f6e99524100c872e99524100bff2e59524100bf7f219524100bef72195241007a0ba3aea60a4100798b9b2ea60a41006f7fb26064100787f6e60641006ffb6e60641006f7b2e60641006f3b6a60641006e8aebaea60641006e0ae36ea60641006d8adb2ea606410059ffb2dc64100acb2ea50641005ffb6e10641005ffb2e10641006b0ab2ea61064100aaaea5d0641006d321d5064100adee99506410068baea0c64100bbffb10864100bb7b710864100bafb6d0864100ba72e90864100b9f2e50864100b97fa10864100b8ff210864100b87b210864100aff7210864100af7f9d0864100aef21d0864100ae49f45d9d950864100af7b6cc864100aef2e8c864100ae72e4c864100adff20c864100ad7b20c864100acc3cf2dcc864100ac725cc864100abf21cc864100ab7258c864100aaee94c864100aa7214c864100a9e1d4c864100a944f1d94c864100a8ca8bf90c864100a84a83f50c8641009fc9fbb50c8641009f49f3f10c8641009ec9ebb10c8641009e49e3710c8641009dc9dbad0c8641009d49d36d0c8641009cc9cb2d0c8641009c49c3e10c8641009bc9bba10c8641009b49b3610c8641 0x1012acca9d068100d89d52606c101195952606c1011fdd0a606c1011f590a606c101285cca606c1011fd8ca606c1011f54ca606c1011ed1e90ca606c1010b99261c681010b15261c681010a94e61c681010a14a61c681010991ad0a61c681010911bcca61c681003a58a614681011acca5d4681011a4ca6106810119cca5d0681011951910ca1c6c10118dcca106c1011854ca106c100bd9949d06c1010f4bf58c9d06c1010ed4c9d06c100c9d89d4c681010d90cb042c100fa90661c281010c90ca1c2c1010c10ca042c100b99949d02c100bb58c9d02c100bad8c9c42c1010a10c9c42c100bd589d4c28100af195cc828100ae995d0428100bbd89d0428100bb589cc428100fecad195c84281009f7fb72a241009fffb72624100a8ffb6e624100a8bfb6a624100a83fb2a6241009fbb72a6241009f0df3faea6241009e8debb6ea6241009e0de3b2ea624100997fb6e124100997fb2e1241009a7fb661241009bfb6e61241009b7b2e61241009b3b6a61241009a8dab6ea61241009a0da32ea61241007e7fb2dd24100d932ea5d241005ebb721924100d836ea5524100cfb2ea55241005cffb615241005c7fb215241005bfb7215241005b488ffae15241005ac88fb6e15241005a48c8ccaea615241008f3b71d5241008e8787b2dd5241008e3b29d5241008db6e9d5241008d32e9d5241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1011b2a631d2c1015ee9971d2c1015a2a5ee12c10159aa56e12c1015d6996e12c1015ce596e12c101181582a62dd2c1015be996dd2c1015b596e9d281015ad96e5d281014f69ae1d281014ee5ae1d281014e696e1d281014de56e1d281014d558596e1d281014fd96a5d281010a256a1d281010994ed96a1d281014c14e59661d28100fd76e390ec100edf2df90ec10148aea710ec101082a6310ec100fbee1710ec100ebedd710ec100fe93eaa62d0ec1013e2a5ed0ec1013daa56d0ec1013e53d2a6e1ce81013de9ae1ce81013d65ae1ce81013ce96e1ce81013c596e1ce81013aaa6e14e81013a2a6e10e81013b99661ce8101392ea760ac100f8aa6350ac101382ea710ac100efaa6310ac1013852f2a6e1ca81012fe9ae1ca81012f696e1ca81012ee56e1ca81012e68ee1ca81012caa6dd4a81009968ed50a81012baa6dcca8100eb26298ca81012c99661ca8100ddee13706c1013ce10b706c100cdedd3206c100cd6dcb206c1013b650b206c1013c53c10cb206c1013bd8cb1c6c1013b53b10cb1c6c100caedd3106c100ca6dcf106c100c9edcb106c1013960cb106c10138dccb106c1013854cb106c1012fe8cae06c1012f58cae06c1012ed2e90cae06c1012e68cadc6c1012de8cad06c10119d4ae1c681012cccad8c68100ce94aa1c68100ce12bccaa1c681012b4caa10681 0x1bafdc9a04067fbaedc9a04067dbaecb9a04067667bbadcb9a040572dc9fe8b040577677ba9fe8b040574eb9fd8b040562edbfc8b040564edafc8b040566ed9fc8b04056ceb9fc8b04056adb9fc8b040538dbfec8a040567a9fec8a040532ebfdc8a040563a9fdc8a040561661ba9ed8b04053edb9ec8b04053dda9ec8b04053b63bba9ec8b040539a9edc8a040537637ba9dc8b040635ba9e87b040633ba9d87b040631ba9c87b040627edf876a040625dbe876a040623cbe876a040621cae876a0405ffbae876a0405fdbad876a0405fbbac876a0405f9b9c876a040098ac00d0dc2a590e01017d18857f2a6e1da81017d69b72d681017f57e2a6e1d681017ee9ae1d681017e65ae1d681012ffae3f12c10128f2dfe12c10109ba1bdd2c10109321bdd2c1012e76e3b12c1013a2a63b12c10179aea7a12c1011df2dfa12c100feb21b9d2c1012b6e3b71281012faa63712c1013a2dd7712c10139a9d7712c1013925d7712c10138a1d7712c101796997712c10178e597712c1017869976d2c1016baea7612c1012e31d7612c1012da9d7612c1012d25d7612c1016de997612c100ef321b5d2c1015f56cd9772d281016c5976a5281015faea7212c1012a10bedd7212c10129a9d7212c1012925d7212c10128a1d7212c101696d97212c10168e997212c101686597212c1015fd1e1d97212c1) (cond (Nat.blt j 7) 0x436e58a010ec1f21ff92c1c96e43b05494013666c1fe5620db96580725b9d2c1dbfec9a0405fa278ba5c43b05abc294c8201362ec87419059955dcddc5afb21c42410dc865804290012e6b05aa3e2203f7212010f20e65310fdba680403ea59010fa9658050d83e994e01659843a0401251275a76bf3a51968c19028bb7259241101e41b81e8cc0c988b98e87e81c15b02a594e01bac965a041c13b891c05370600a83bd6eb0615a36bb3a10620fdca58055f91a0bd83ecb727314c8a1acba5c84b045fc2e994e010a94308053a42e94ca01a5c743a0697210e81dc7e84b07fa10c241014b560745750e45796b1377603c82e990e01a6c874a0549c2a5d0e01edc9749041e8ebdaf5300edc83043f728e013a700c87460403b210c15bb71d064100fe84504bd4c852ec2e98ca01dc9e43b0771f90ec100ca631069b25ce81a6c932a0771b90ec1739841a058f43f718a0162c731a04037e6ac0fdc76804ebd4fcfe58cd156367b3610fdca680490bb0fba628043ee99601a6c752a045a699720ac1a6c875a07b721064163c752841b04037b721ce4134b8cae49e47857b43ee8ca010a93208053f6eb210e81dc8e74b0400b43ea624edc821904db43fae96010feba6806eb219681ba5c82b042a18afb721c641edc87490594a1c6c11a00a965280406a5bafed9a0406a3bafec9a0406a1 0x5bc25b21d2815e342107813e1e9fe87109044bcdd0b6f8006e46dd68cb0ac12c1214b912ddc8fe7b04f88ed8eb8de0bb8ba06f1be9bb09f959036e8ca0112d6ba756fc28448f6e79d2c112195c843a05ad0f0fec9580696e50a81cb6e74b041f5cb94ad9068106e1266ef134cbe865a046f806a31ac1af1ad069675200321d1410dc84280437210e010fec84805afc9fc9d5ee56aced429c1a1ab159725ba12c107b57407318fc01ac4079ba5c83b04067c6741a81a51a666e0625ac1da9d8b83fb2ea0100ecb85052906b040c1883f018cfe0198ba9c88ed81d9ae89c16c1a9c1c403b2e541006b01f58b10c801a34a16b507f109dcedc1cc01a26687366c1f89d92c040770fdb968052b44f82994ca0147e0703b46b2019cc5f05fd807b2735a34330984308050f1cc99918636131754991f01b95c996610a816afba7c43b05bf0ec02a54ca01065320806e5710ec12c36e94a010661da539841a04d0a531080436e54a010dc95280449418325790ec169794000431010490a7310805ad07011b5adc01d4844138ab802a5480152a731a054a610681ec8731904c6ae327410a04063c1651684263fc6fc56c62e00dc985054c418002a594010a96508042edc0dc96580436e996013b50f800ec84507b21c86415352a36b7383f6e96012503ac372ec84109042a58ca01629841a06e5b10ec1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x17e000b953205de46009875005deb2fa1d68147b0a7ec97419047a43725d6010018a853262c2dd4a606c12e76ff1e653d23477d76f62b541a058edd4a81cb5e84b04298c8201fe8410904c9504281008f1381b894a81b91a91b91c29ae14e810fe76d0a97538040298c90196c853a05d66106817ad62b751a043e9dc037258a012261b852f012e1ae990b5006532404bac8e5ecd8e56845e5d6610e8150023112d3251a54f56e91240ab0fecb68055d95993914908a47ede80036e99010dba6280436e98e0117b0db65380402a5888100a963206e9f20ac12b1b65c82b06db21d6813f7779edc8409045ad77a60db6328058a610281729841a057bc5a6db214e810db62080772390ec10a97528050b6db25ca81975c83b0429d4ca01001b418c2009181d003fb2d0153f4ad1f21e41663ed0f20b76b900edba0057e196a50e81da9e84b0406bd2e93003ae11c15f45ec0ed965b43b052859ec01f25bc0e500a96520459c2bc7a9bc01ac5217c4b136dc8fe4b04021d04c15bb3ff2e776b3a96dcca812fc3fa0188d5f4ae4ad5bc002950d0100a5424046f02e9d9d0008897e803a1d14165b743a046e5bac06b31e51e700cb843056c002a5950106b13ba5b843a05065b843a042c80294c9013db95cf86ccfc87fe8741907a1d0424116307d96c843a07b25906410a1326410a0401bc1ba132 0x152b5b75b30ba620805dd8fa6c952a048e85bc02e01bc3b46f02342ab1eb4aa2b94a8061d94f9dc96912c802a54c81096bcd84c2240f14ed4f1547c802be1ba3b22322b71bf2a96ee061d14f1dc15882bd68852231cda02e9d4e010ba74380494f0eca74190404e836e7214e8100ae1bb0186e5360dca538046cceac8acac078018bc1b853b0a81fcba7c84b04d80cf86d837298e010feca680402d94d010fba538058e9d0a81ca5e84b042d8c8201234073072003812d12f138138802e4c8810ac1e007400b6326069b214e810757ff0dca628058a9d468100aa1c885edd803fb6ea0156f0f90ad1a337b07757500ba7530460d71402ea5c4100a917d14c82d92c9cb12da5ae14e81166005d424cb01495c9d5bc2984881bc2d94ca010d6532804cdca95ffd68cbe4032e10415ec1e47b80af753841b069add4a8100b75220599dfc5ee72d790ec162b531a0402784fc6fe56617436c53c16b0c2a92992a92b1e13b0607aa96b753a04181fb5bfc4ec30635711fa009d818ba4fa6fc17236a1695e41bb33032e32a3226fe216d32e7a1ec143d2c2b4c7eb1025d04201629741a0567c7d800b20b31f55837258e014d18402704f46f616c3645341637555be1b532a3282fc6f800a6534043fb25a01096b0026a5375bb3276f5ecb9549053c1bc8c9018b036067c17743443e652981b0402994901) (cond (Nat.blt j 11) 0x42a5cca0100cb5bdd6bc3fb6da01063b8606485e9818b8063896a8bc57999c14816f8ea8ed04d8180522564a89a6c18a653c08c949fca853a89f5e22f23101cfe9b210e81062d818e05a82ef7662337c8f48b55b88bdc4e827d008710304bd08cc7739208d05b4a01cf1e8818b4062f9699c5aa0fedb58059ad3ecbb1d8dc9d4c49e8c80bc88c02e994a012670ba6508048bc9f15ddcd48c365fa12c12958bb7204241a64c81b0447be369b250e81234533165741980b040974c81b065cb206c152db5d972a041876009565b5d973a053a002f672d773072062958f56ad6d4af89e818af57d4ed5770ea55b8c5fd03773a11233456f952326c2f22e4222388e888f29ba12c11fb2717283888c9c97e84b07727a12c17b200bd4bcc18ab57330dcc3fc96bf579347a07b8586d7210e8126a1610b532080402d4c901061b1488506099bf14e06f46bc7bc9d77279d2c11f4a5c943a0437294a01152b4b884d80062915b0372996015710be3752612e600ba656048b47bc9c47c44b03fb296012be00ba95b83fb2d6011bc00dc8450438dbb08b48d03e5af87853b9bc9ad0f883e08f88c9ff08f0021d00c10f92e05294f72281aa06184982d724ca811ae1fa1a300b94187b5637775690b61b81e13b92392be2b0182cc1985ac186536d0bf0e06e922a0f622b539840a045e9ac03982cc29d4c201 0x10651b4db9e43b05d26aa5db72a04de83fb6960144037d5ab062060d418fd2f30db6528048c89d45d8032d95416752e1b52c41b04300cba64059b4d905f85ec5a007ac3755a45a60a00db643807fb2d92416c3c0d0975328059b418350682af2418eba6b952a069ad4ca81edb9549076d790ec1060be9b6d4a816660feda68076bb2e6810168ed8b106c1531840b045ad6ec00ee13946a0653108045ac2e5d4a014b20db7528043b1cc6102c146adb9e87b0418b3db7e43b0418ba92b731a058a5cc681061e88a0cf40361573224182ec4cd98ccc36db90ec133900ba653058e402e58c41060f41870a5b932a055c418b91be56d2362b300ce4cf1ed88bc18e87786a05ee5be5f83214418fe308e10c0ac0c9cb062f040bd1e23e41361377602a116d0791e61f22a272813e12b07a572630062c1fc2db654a812b2d95e43b040339208d50b4ab4cc88e8c9109d48418ef5b7085ada27e0fd3e13e30a70a50ab1305290018ee5b65fc26556a26b081dc2bd698f882b87e959803375691fa56b063b56d5fa57ec4b4427c3b93bf07b00b65240428418aa62a741a040562639841a047dc4c93bc18a70a800cc88b84803a0197600cc5eac18bd0639d6bd6ccb2f65e322415cd49d89f45888a9cedbf45847b4a9c18650655a32a516312f32a2fc563561272264062acaa29b21ce81554f365f90ec1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x57e97f018ac0b31685fe33436420032e59411fb141e5c6e57418ad0e0074973b41b0420659019627803eb962b41b05881f0a063a005b53a428428c5b8290298193f62b731a04006294186f51af41cc025d488116a4e627216b26e064f18a54c6810018b0062b8f90183e0a9065b0372a5a010fc73f521064cccc4ca0cbdfb418f71f53372b61f47af7b900dc84304036e11c17def5dadf946f03a4bb9c6a513b061e5d5e7edb410905d6818fa0638c7066901866061a002e594816b34b94fb3aa26300a932204193e228274bac873a06eb214e812705e85ea2650af1e1bac875a04c1aa32107400ee97b17801e86d89f41fc4d1a8802e98dc15711179c30087537053a0ef88e403b75e33579c532d2b0005f04d00298c98100b962204192a2780018613b02695bf07812d0bb5e12343b94716ad2f966906a7c2dd4ca016aa00cb7550418710a460bac5064a419270deb97c43b05f061b80074129060dc1881865ad4ca817de00eb578c9c418c2a5882015fc00eac1c0494192b064a4192722f65b732a04998a00b9650041992857eee5720ac15306ca2c0061cdeece9c18212ec2f37b1062ec6e56e42bcad003fb21417aa2791b77722fa5ac0661a2402fc26104201edc410905de8032e11c177f72d17e6670680fd3868adb21ce815ae188996c86c88f836a59601063f48fd7ccde94a418a0 0x41e01827068f5bbdb9d4c4ebc5d49b418e1063e59b4bf8d4361b900b9633055981972064ed9a03ed9989336006532604b8118419b937f1440b66a7328410a042b65ae0ca81001930063903cc3c02999904f9e6be068e09a018324dd0bd1006615a300b97330419a21270f272c0ef3005b90f00ed5330bf0e772b066ac19a9063cc29404326642f5066d862605382ee3a867e6726620af0a952080419ad95b732a041883b4042f069d41a312616612f2063b5b8c18b506094182b062dcbe5c94280d63f2c2b0010c40c11c6009653106996d0ec15622b455ce1042812b7529730a0400e1100060e8021504c16351eb1ed1e9002c8a9c6a90b002ef0638c18ad0760c182100cb413043001a670668c7c5453962f0018e0062a9be0036e59010688c8cd8cdad418a76310a618d9dc2adb95c41b04462e1e61681e231890ca544281751840b0400629418bb6f360aa4a94b8c2a571a1065c5901b99ac018a2067f88b8192e4221f663027d0985328054ac20018f43fa6266280bf1746a6062e1ab818a012200b984305a841933063f0862930dbc19613fd3ff4212ac27f1b00a652080418a0065cb9721904196d06827f0097320042d4a8836e4ca010b0b93c41b054a4c4281002dc5b19f818b0065c8196e0690af12596d0ac1659732a04187806100fbcaac1bd9859fd5dc1c81c403ee061f01928) (cond (Nat.blt j 15) 0x50abfb61d24100ed845072761ce81473061e9adb25f50ec117c012a0197c1e1061f81b41b01b8192621ae8ff80194c8416b70688cb98dd4192936a36c68adc19f1068b573f64a02af436fdc874907fb21d241c87fd4b05a00ec9850418712725b50ec100197547f0660650689c182b0e000c9847047066d15d1598021d0981062ac18a7212dc8f74b049067e90e5788fb4a994ec9f74b0725b5d2c10ec96580407de060063e01a200b94cab0193e47327fb2106414342a13e9011e06c4186e75c7818f657272c0b73ee159f8cb8aa9a3e200a932404cac19ab062fc187f4efed8f74b04f9d0c43ae94a01011d11c8dc0183e2a406ac1961a063c9ee819711ad061a82cff721064137fb61064142d0eba658051aae9b10ec127721cc6410668d4d54cc3ae596010a641080598c96b333c17b22f57b63d3bcb5c963a07aff72681dc9641904046946638d3c18e76fd1a2060fc186d2091dff4cdd189dd4a76906794197b306dc874190772104241065ed4ed4bcd8c29504201060c18f8cd7721c42416ab0119018682482818e26f80edba6805dbc3b6e8e017f617b060e03b6e960132f00a53260419bc439760065c8353a6663aa272065d14d018a83b64b8652841b04ec0043e66e6723b42bf337004886dc0064a0192643c175060c81ec1f02e8183806781c91ee8cbdc808dce87fb72124126c 0x41a20068c9c88e98dd400b20b10b3065ade841877060371069b41b429418f17f74e60b07ed067fc04ec0b10b00b2065a9e8018767cdc01a6c3a2501b1bf8ebc1970069c889418e23b0069881a602b407d43c2f41c21b97207ae067f819b07ec013a1ed42c02bc2c4196977f061d5e36f069adea4196d065bc89018e112a0f1371373251c803f61141fd852190418b7b6c852a0721750ec10138d398e1ff062f02ac2a82b019640666f8068f0ab81dd0d9de8187064da81a3a1b106998df05066a018ea3bf3a9068c1e901968065a83b614e013c0361d5416f22be36a7cdb0db83ae54a0117b07947238180193701eb13881e8a065e1ed029c2982a15009865005fcc1aa90edc76804193e774061a8d901a600606f23a3068a81964063903fde815fed8409041b8900dc871052d529d966102810eba6280403ae99012b10eb65080469cad0afd080aa4af004b64b907e07d07f064dddb4186330cf41a39062f4ec996eb37c0688c1c41a6b7337ef068a5ddc193d0f8474436779fed821904d3819c037214c15ef4ae4a00629cdb4ee0fa8237b1872096e53fd33d2b93612a66ed001a2e068a868edb254a8133bc95d43b04037700a9620043b698a01a6d853a069b61d6811233f527e168012b8e067e01981cc1c81d0192c762066ac3b4da9091c81be9af81a01a286b42ac1e9b5c972a046468)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x41bad064ccbec2994c20100a632205de43062854a6042812fc16f0019750688c36e54e0150025d0c81539742a0436e50e01742810b0418e2539420a040068a8de57e019e6632065b8efc8659743a06e5f212c1067e81876db9e84b05cbd9014e818ea0fe3f64361ba7ac7a606493fa1c864100a5320040294c88136d3745ff7750659de8696dd0e81063cb6dfa12c1a5db73a046dc1874da9e87b04799c850fa96e5ce81cb97419040068914b9106306b91ed14a453a306991890193c0e311b0feba3805bbccdc8fec8719043902b02cc2d0052d52b39498c0669c180e818850a418f706b86e5b212c10bf069801a7800dc8730418716ffba6c84b06eb250e81474064adccff721c6410e4fed87190401d0404176cb9ed84a0727b612810b83f30aaa5b943a042e91c82e4057fb721e414741e672b6e136b46c00193452006d9819b64c19a64290b00eba63804194193d061955f49a81b245f12f66f332900a94340402a50c813fd3706ed0e50eb6538043ae90e010a70eba538053941a7a5a200a95300579d4a9d0681065f1ba87e4dfc3ac6c00294c4c1103ae8ca01461ba3c81b05ccc7cc01d5c8187400a942604183900a932004ca904281329810a06e93206c11ed001b344ee227063c818e40b3069d02c82d0196c7a206e0613e75819a437309343e2e42f60c2a01d838419b237f7ee0a0 0x4032e04c108fdd6989cceb19e58fcae01ae337b769379001aa26363f17e87ea37806ba036dd4e01379062bd690ea98f41aef62b841a058add068137607f012fde901bc182a2ba22d0e500c841404abc1841b0dd4dcdf8d8ee54a813f006af15fd8e0e9405ac06a8c38819d00098414043067e1d785c818ea069b01a81cccec0069e41aa10e03e8667068d5a8419bd07e068ac1c41c81a6b0c032604c1063a1b170001a7f069dc2f8f999941a3367f066ec1bc1c01a693129019ab3e3066a5407c068a41aaa06985dfca2a90d5e81c596e50e810a822f16b36006c98072767d00f8745041a3416c00dba7104e7fd5743d97710e8106988029cc9810ed6528041af633a2a806c8296e5ca81001a76069b81a78653981b05dd42d0ef18ec1a29675066c41941981a3f00c9843051e4197e066801bb6071067f81a7f0a1638008310305ef5966042814290da6508041b01ec0369d90176a0620a73208044ffb73e12c1269f710e816f7001a68069901a26575069067d92941a7706a882acecc1e58c0032a10c100ba32305cb1c99b89afa8ee10a8173700cb71504032e0441271fedc81904021040c12791351ec062e41923063d76d7a12c15d9918a819a03a8067e14fc8a3b952a046067e4fbc3f6d96010fdb538059062a4036e4d4100b953004e91cf4fb00068d959ce9589019f2b95c84b058f4c) (cond (Nat.blt j 19) 0x1b6c874a057b836d90a01001ae95fa068cd7f419ad5fb0ee06bf1b950cc1b797d3e419e74324ec1304386b34a3069ed2e918fb721c24156f060e1fe11a12a40066ac1a315fb5f906cbdd4f7067943b01afa6e34304ea061850c41b776e706bf81a23068941a7952806e9d142127612e4be08cad2e11850f55b81825017e97e13d819e40ec943804c00fec9504fd3a5bdd2c15e6dbe965a050f436d4ca017afb5c943a041b32017cc1abf5f006b9c1a275f10687e776b42e6a94ef066f51e41a2343342c202f97881af606bd13889f6d93206c10e74bc068a8ab82e5d0e01009741304bccbc41aac434edc941904faedb250e81017b41ab95ea5eb0c4810a1a8cf4e9066dd1cc2f81a6b061941f12ddd95acc38819fd06bba56dd0e81001ab75e9070c57acd4e7066d42f01a6906ba83b03f86bc1861381e83ad2a1576900c9645050c2593206c177d765067e43b6d0e0115d80ca6b743a042c86e92d8298c420142a963c81b052a005e4060e92854e9fd9fd129c1b6042643206788036e504106aed9f84b065b710e810ed965804006aad6f01a02c01a3d0f23fa0e06776b366b6790699c1dd337146007822b06cd517a72ae1e82068c1835fedc809041a7a3aa36e6627ae3a03a209fc8db0e959c80067b5d07202c1f87410904371d0e01edcf87b04006a91ea81d53943ac1830067c0b808cc7 0x41fc6d01afa972d81b040062f0394dc81a3c335018f432a5960153846c06f8018be4624fa062e18d403b2e801001b2663a63816d47512b06f981b3906ae159c1f13d96c14d8ae818ac068901c1180ad45071e8186c061a818a64fd06ed91e696e10a81a5b742a051d41c76066f018ee068d83a04919901aa2336060b1ed9ec84d8ae83f94884b4bacaec2ffb7f2e681077078018d849c1ab456307853206f881b10f0ac45a41a960a63340e6403008741504332d004941ab206da18068f8d90006b858cc1ab152f06efd0e419fd2b34ef06cc81a63473241aef4f0180325d0c1fec74190403b2dd4108186e061d11c93cc04fe061e43e819eb067b440fe0fc0f42b22e2018b81afa62b62c4696e452a067e12d0ab93a9e5392ea0fc4f82b112306cbe56e10e81062061afb6dd06414fb061d83e419e8018ac1bb526906aa5ddc9e87b042a5042016aa725d281001af362462762513a1c1dc1c3f0f806a94c942a40321058153306852206ec9c42c2a14616bc067c12b01b2574032504811ab4e2070dc193dfec9319041bb27f8b95c93b04032e50c127a12006c953c52b557fc2fa0619883fe4625f1018841af5068dc19b15ff0f2069fd4b818d3f41bad5d09c9f019eb06c804d01d9fd5fb4f06cd5bb5ba41a2b068a41b244364374f006df418671403b724c133024a2cc341b3e7ba573467)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x172c0b97538040101b419261b93ae36b00fecb5041b3d0603f0061a429d042014ee1345ef072e0006dbc1ab71b606fb53d81ce306a0648d2f9d73d06cac1c3b10192500fedb5041b3a3aa063f81a19ecfb56ad581969d0a81072981c215a11aa52a001b6c06ad06cd2eda73a06ca01c3806fa93cc18b2072e819d8ec1c2626400edba205a6c1c316fd67866a7418f95a85b25aa7fd072905915fd1063d41b3b723466062cd688270189e001b6a67b1b14b97345247019419e0061c818f40dc943805fe41b390e0070bc18f706cb5fed29d96a50a8152306ff0d141a7a123124a5dc43a0481a426e9f712c1242e9cca01531025f210e81a5d843a042e5cca010eda528054b14aa50681941c80b04006d943c81ca55274bd4fe001b640f1069c844bc5264fd001b3f06285689662a064bc19b10618c6883e41af36f721be51e43b729a013ef33d06288ce41be2100361054162a841a04187a1bc1bd001afb6e16bd1bb0ca753804cdb29f612c1001b3c3d7941b65061e95ec19aa060f05ec3a55a4d8cd905561061e018ba201a6a069981be22429c6f01b2228066717a06ec52e8187907284e066a4183b6224775235bd30b9c18b9061dc7841be13762c1bed22b00ecba20418e0fed8109058f98c03b69960100dc813055d95b9f869b710e81a6d943a04406cf96f8db81a63068ff25f612c1 0x41a819c1ac9841c7206e6e30a7071f9da8196606df0e437081d2006bb8192a17c73e064e10c0fa019204f6573001bbf6eb0b2065ac1981a81c710a61fe350d81b41c7d065941b7b6a616c0cd9c193727a5a773da7d843a0578d0b81c818fe5a2571007f018fb0b0065a41901a01ac1c336a423e6e05fc3e0071bc2918d01c7b0658c19c5e41d270cf90ff418f900edca5041c6206f952001bb36e406edc7e85c41945dc18a90ae068a41d313c1967062066071b42889432074841a41c316a223c6b05f2299985fdd95489df56881b196a10681071984064e8193c06de03728ca01075767642e54c60142865d01e0aa0658c1881941c75064f47d81c6907e761073f41c2d67e2386ac5ee6ba0668c1841b6707576b00d8514042d944201008510304006ecc1af30a6064fda781c6507a1f2061070a59e88d1ad97a01ce45bf63e073e5aa17a86901a2175d2604281071c0193873c063c17c419f2070b889dfd8197e073f84fdb63a741a0429d0820116c419810a0402104041429810a041cf7073b5890ec0900edca7041bb506cf2d7210a8136db210e81070c01c2a0b631080418e562a941a044d8ebc89088a9b61ce810087313040073941cef061d43b28ca010eca658043b298a01a3c841a0523790ba3108041c2c070806d6db210a810eca528041b2e5af064802e94c60106d954c5d02c1) (cond (Nat.blt j 23) 0x1260320201ba74353f22f16a00a906f9436e90e010f00e7477bac874a0418f37246f606cecb997a58d98ad4d418f50dba5180436e94e013e100a5311054e9d0a815ae065948d10955c48cc072306ce81c340ed072d81b26b95e84b041c260699c18f973b60192f06c9db8019a52387b30a41ff065fc29dbf1bb81bb562e777198c07a8506ea499887750076531054a41fadb1d4e816240759c18e97794e14e7398e9d4a81474016065dc6c01bbd42400025d0cc106cbdfb4c0bc001d6406cc88c41ba27a60e567b7ac23f06fec197e07d072902e484690a0064a1ae47e1bd589db9c1a60063c81afe7344419782f14d8a418e834747f5283fa0bb18193c0baa64d81b071d3606c1560b6c743a058b819e98f606c10109c19631c18e701be01ae206b817d17e51989a818e00d2f11a11a806f70be065dc1d81e419216b21f16ee068e418eb06bddcb4a065c48a8306b841abf5f35f82697eb062fc3b698e0106c992e93b50ec18e6191a01b7a46477e001b290bc065d41d01dc18ff6b01ef6ec5fe068dc18e906bd5cac8065bc1ba56be2874ff3f10b2a6d874a041b245ff439202c01932422064f818e2101bf1671b5c973a07725d0641006065946801ba3a74c81b0400b6068c418e306bbdc9436a50e01065a01b7e0daa55d51bc192c7ae0aaa74d81b0400b3068b818e06a7065b07fc1c36 0x419bf7202f47b3201aa7064e5681fed8815bdeec192d4e607052953c4b7064d40070c1d841daa06de19b47337509dc4071851c42d4c4201104a819e30e20e5073d419bd6fe2f257e7f9120664a6d843a041b2c6755e847006699698193c43a0660fe004a019e1083801ce70fc6fc2f026106173a72c060bd9b0e001c34070b1cf41b740c49c1d7806ae1000a84300419bf06a849c95e9fd47801bb94674243230bb503e9aa88f96a5ce048c9b19a18e17981d64064c58fd285700e0731256f96ff06de0f43fed8410904346542240ee018fd5205a7bae843a04073b73907012206dd50f1906602c129bd419ba26d0b9073802f03d41cec7a8066d037257235ad239fed870904182d070d9ad81973635466101b23468636072cd8f039c39039807387360ff066e02dc2e81cea066c81cbe0f3209ac182666318182c63406c885731ba6d84b048d81c346b4464c96d84b051958cc1cb063952a641a04380388073406da04008743304182762f06bf43e819b30b20b50739419ad072e43b81ce9069d419276ee26663c00ba65405363522c0bd0bf063c01cac46143f070bc19b023246663c001b650660f8069cc19256ec066c41b6b06cc4193b7670641401d040c1431ed871090420ae066a42c5c99be18e18e9001bbd0d8fccea55d5c8dbd57b1ff00075cc3d01a6f064841b2d763231064dc19ad))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x44074dd5e019237e706787dc85a049852c41b04006aa01c81dfc662074f9a881ae5b71ce8106b96dc75a041968065a9d4b106c1073fcf841cfb873c41b061d710ec142d001a41aa2077e8021c8401074a4021cc501a7b852a061f714e81062c819623ba001adecc18c929dd9c899bdca41a250678d8074bc18f7001ca4072a5ebdec9ec01df01c02a1d101076c01ce50629418a306284197317906efdc9c7c9b074b4dccf6376670ed86580543a00ed952804e064be57718e8101eb41941c7f0617ab071bc03b661417003fae9010fea96805db5be5be81bac00dc842041bf700c8413041bf4841c10b061071c2c154183e3ffb71c2417eb063ec1cb716d07484da321d04241072e0187806ec87965b71d28101e89dfc1ce8665470526310a041bf706fe7b73dd2c195dc74a061b710e81fedc7190418ff010872c41b061cb706c100c410307fb70424101ddc1b6100a5321059c802994981061a41ceb5a76390669c3b658a016377be96dc53a07fb7106410648001019f10f30f0003070a0011dbceb4019ccc0141c33004070f00372a141002070f9890027c13072407e103210420157a071f01b7008e2f3001c3727a1f10819295c4b819e746f42c0e35b11226b201d904b5c8419e62470e52f50e808373d40980be8193c001c31762765549e0506fa42c1fb4612c0679439039c1cf7 0x106ca597ba702e9d068bc0073d8182c0e40e0068f9bbd1b01c26064b819b60983208046068e41a3f0dc8538065b614e81074ec1b2555ed81ce30b697d853a041a2a629751a05706bfd64fa001cf0060981af00ba068d9df11981c20064a01c2842c0c1d66074e0182c96d875a050b8fa1a981aaf0b25c193b641b1a002e0406c441a3a002d02ddad81b41d750087514041b80321d541063002d01820079901da0075f18fc1964064b81be000c8735058cadf710e810ad0a4066a01a701dae800739dff41c2f073bc2bc2d41d5a0ad0730747e06c03fb7141edfebaa043b6a5a0176a43a06fd018fc06f072f01cb406e401dfc062a8182e060e18b1406fb81b74fec4109058067064dc1d69101d793f7659832a065f720e810668407f60ae0aa06b801a286b91d77a1d7106c15de07a064dc1d6b365068ae14f106c13fa0668828a9b714e810600a05b5074dc19f5327510a06147102c1002a02901a20074c01d227f6581a245a73f9559c41d6607d064998a60c68187dc83a055831c40b0549cc4281001bfe0a306ff41cbd7eb7c1e29072b418018c807b0610627ae2403219041fedc64905ce1ce41beb600321d0415fafedc7490419f96aa559ac1d6708182d073e5fb4ea807e606fe01e81f81e2466a0759802610901074d40321504107469b7a7fedc54905ccc1bb9072fedc40904032100c1) (cond (Nat.blt j 27) 0x43f403f21141061fbb6ff12c10fc060891ed0cd0c419e923b077bdf0f00659c1939426001d3c075b01872061d81da4079bc1c744b2078c03b6dd60100db744043b61d60106b9ffb6d024106bd1d06d02c1131074ad1d41a7f06a84c7306f32c985cddbe51adc8c0124120061a8f503903072ebf21042417fa7f4343a0193f064c4ff80074d01c7d122071f03f83f4d0e20a70a80a10a248182100fedc7052a43072e43981925075f41c713f4edbf74b042dd0a000fb0619c186b075e43dc1c69076c41a7b3e36ed0c03b6e981201b418a4001865069ddca0182206baffb6dd2410748a5ae10e8123797b843a0402e5d0c172b6ed43f529741a040074a43c91fc1c39065841c613ff3fd0602c007594183e0f218021d514106ce418a30ba7ec7e87e6073fc1a6f064073a44846720061ec187d070bc1a630a50eb93280579ae7710e810edb9680400748c3c418390ed0e907a8d1e41c33064ec1c3b0af7a97a81b87c2c01ce50607fc79d3af0fd06be4f93b63f12c1fed4209041c3f070a41971075ac1da73b36693ac601a677ad101877061d418a10f21d4864106cc96edf8c1dac0e36fa001d67060ecfe00073f818340ec0e806991ea81a666f700db853042a9fd83881c910b9065d41da90fea6280470dc8328065b720e81a6ec83a0510087320057c01964081d60060d01a626af00384d 0x41aea77b075c9cb40372104196d843a04192a16367d664a97dc4b04016c062d01d32061dca06f8003aa5901c865219043a994a010058859c4060e41d3c2819ac07bd01e300b167e0edc9680659710ec1004fc1b771611651cfb54722066a41ba9070cc1bbd07aa83081e290ae275741b33001b7616416013f06ea018b0076f8606680806b81cc818b4074d1cd137210e53ec06ef03b721a010e5077cdcf86091a43067b41e21005884f81da406e981dbc06af9bfc1b2206cc01d687364b26e706906b760779064f81815f5d88013b13c062a41d7b13d076ec1abd066944e419119c2c018af51ca8036610c106cc818e6066f84dc39c2a82e428c00629c4fc4edb8dd8dff4506be4186a13f21c8641067a81e22241ab6fc8741904013613c062901de0138062883aa5960106199dfc1c6d7f96bf065fc1830060b0b901d2f0a4181ab3120874c41b044c4b89d9401d8c8410718419af77006b8db961d3042c1964dc1b044a00061f8187c132141e7d076c819726bb072b01ca67f477a0ff071a1c91db657710e8106b8c3060a83bcaf81a790fb00c871304480012f133062ac576d7f0004c81878061e84b81c7e06a9003210c4196dc84a05bac1e81dac065b019a67742b9071881825767fc87109041abd004a81de00626e9071e80074fc4b41d6f128129061cdd071dc3b52d5810a07a941c67)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x100cb431041ac1d78071c019204ef0fa1623c193a1a913c0c3881be06e0a6b852a043d81e6f001f3e06f893adaf16c13f849401aa077c06ac69d29d2d419e906dbc1b7d06281da81db5381c7d07306b073ec2d996a10a8107bb92881e767a252a841a042d82ac19a97ad5e80069c6a06901d38073981b2c092912c819e6061f44001d271a7063cc1dbd00a64340419b6765c87fc4b041cf5061f29ae10e810f700db84304192b064b41ec5e15ac1a63001dba1a11a2063b81e3876156c073a819f0073c81b200e46b01003210c010738c1ca5061e018760f4075e52ac192b064b419f7a6b753a041cac06c801b367737a87e5005f81de417b101ee53f2077a92ad8b41c3147c06dc41abd47b00ba84305dc596a10e81001bb217b17c062719428061c41d744a6067c95072a03a82dcc8201069c43a85d8017e17906ec05e81cb006042668186f4a45d3061c41d76061cc1da0066e81c7406d73b0656f8175070d8db81930064a8b08db01ca6067c07c5aa0192e10dfc0179066e4ac4589aa41c3906ab41df7074bd4c9c42c15bc018e5d0a81639842a041c33974dc1b05a9c5a54dd08281842c10b040171061a819b167473e66f078cc1ca30c4e9c6a116c67f0649c1c7f0ed9638040062ec18660e2061a01aed06bbddf99f59fc40670a316a06e84186a962c41b058e03ae58a01005c018b8 0x448c1bf6007b419331e9074e41b3f0be7a8079a41a2906decdd82fc18e2001e62064d07b01f7a5cc0a2063dc706db06f41d2634e7f76fc07aa8fb8b3b007a990065c83e98ca01060a5ea038018e00c837407e963dc1b042f8db549401e9064c5e982f818be09fb4dc81b7d07c0bd001dea065d0197a060a46f5ec5af81b64a97fc4b05bd801e6078f0192e1e244721fc5bd81ea43e814ea81ea0181f018f128196c10206889e841d320c182706d89ebc01e00a707c953b41e2e06e95fc9fdc0060941a1eb40078c078c1e39064ac6fc6f9fb8e6f307a84f94029d8c413a6079f03a98ca01077063b05183698ca0100da964041e3900a753205cac1c7a066b01c221fe0616ea074a818b30b206f001e2a1bd074dc1925078cc6e46f0029d9441181cfa1b31a5163161074a0031504c11a9074ac1e370a20c1b33101879220078d448c1bff12f0670a7510805bb84c81b24006d06e01ea1079fc1c81a730699d385ef81e2206de41a1f99f9c01b81b4064801dfa073d85a0037211011a00749c1e331381391ae07e0748c1b2f4e2061d549c1dc1ba5001d3206fa01e2c1b234b212bc19e2077f41d7c074b9dc44dc2941e01c81bc4e0ce10f818a90629c22bb6b02bd1fb7f71ad166071b81aa20764e0079d1ad40076ac1de71b12874ae077f01c418a6076a4290e3c1a2700c873304032dcdc1) (cond (Nat.blt j 31) 0x100b22528890d06995f901d754ed7a31ee073841cbd061a81aa5142b4199bcc1a29077dc036e9881622064bc19ec0da9328041cb9329410a040065a88847189069853a4192a078addfc1cb90689c1df543d7e0075c41aa10688c1cbd061984073ec18b77f472f0748d0b29b6e4e810da9538057f4192a007f840c1a3e4e60649c1e28073e01b7c77c072d81a24077c8a43a0a9002070c40114b000d9bc0081de00060801f81f7070b81dc34a4068e1edc1cf20e0776075a018f1063bc18ed072d01dfe077d1491488183d7eb07ea01d2807f0b1074e819a6066b819a800a7536042a0fa41d23069b5c949b828419ab3fc0019621f91f51f60658030751f27727fe060f9ffd3c81bac074b01d22060c41a6c069c1c914881d2406ee818eb0db9638042f41a2700193e1f31f80658018cc7b5181b7206e8840c2f81923081e74068981d6e060a81bb85200ba074c81ae20ed1e4063b46f8e840064fc7dc7cc193d2c506dc41ba10620c20bd064882ec6f038018ec7a31e83a00e1001a324d9e01da000193d06dbddb4607900653220401ee1f0078cc1e36075b4193b1f31ef1dec05e1e00a86360402a60cc16a572d06aa52441ea94c29c1bb3063f04f86769072bc1a2b064fc02994d4165a632a0419ad067a4197fa6dc85a041c3c1744b2070c81eb6170074b07945d5f0638c6bc2d45841df8 (cond (Nat.blt j 32) 0x1527410a05a068002a02982bc1c41aec6ca07ad97801f780c1c2c7bc07ca81f01881dbe4d7501ea0073b9fe8206b0f1066dc60aa001aeb68907ad42b81c16079fc1ced062f429c1e01dd57bf07db5e947c458d7067002b56f81f760a606f06ba99201eb4070061ddddda0c1a41d81a62068f819f806ab819fc077b01f9d06463f0605fa07c062ec1de207cb8f5e2096fc1c645e0074001ec1de10ac06e06ba581df5f9062e81bd8f82942841fc1df107406606467c185002902ac1ae80a007e077c01df85c19b3073f01eb40ed073b01af86a0082981b28241de8381aee067e81e7a001bfb0097322041caa741e7806bf000ad0aa5bf002b188c00a8066b000a8ec8f74b0400a5067f80067a53800067a01ab00019e606acc00a106af8027b22f001f81af8001f65ee14e81001edea4007a760009d47b40274227009cc994027207853a001d81cbf001d89c12bc0075563001cc1d260019b7cb9641904026b1a2009a81d76009a41bffb21c241001b01df3001b06e8006c62e001a57c4026322c001a998000696300019ac62c0019ab0629c02627ff0019a9063fc0066a0186b001c715ad008f8372106010019a40618000668d7e00079b9ff40234480066801e8023200dba5204023117d00197c7b801500fec450405003b710c1001e635f5001e7057e008a5fa0007a889c40079e801d504c1 0x4008307cc400c7003100081d001d00a7060f81f60063078d018f67de0023c6101f418818f5741dc1c41c670a200c1c9071d018f907506cc81b38065d02b01c2a07e06f067a4014184ff42d41e2d00c06f0818f2681d01b81c6407f01d06f078ac186b1e50a00081c528407dc01c38071c81c360b206907f07e881e2a6019e5063c01e87902a1b06da81d41a00088062ac0101dee005071d40181dc0141dc0101e000c1f000828c006bc4180f07aec2d01d82b421818a47bf070c41f2f0a10778d87190659c1ea52c1cf37e4002b01af07ce07ae82a02981df8078802a418f50096533041b31060a42981d6b072bc1981ea3401ea1077bd7c1566c0628c1f3b62c5f90629d8914a5cc681))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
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
