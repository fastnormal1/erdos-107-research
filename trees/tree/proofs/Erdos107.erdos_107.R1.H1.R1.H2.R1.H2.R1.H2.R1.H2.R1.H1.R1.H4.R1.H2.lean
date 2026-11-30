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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,false),(3021,false)],[(1931,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42cc26190e01002d03a0261d8a0100398261d0a0100390261cca01002b8388261d860100380261d0601002f8261d02010029426188201004b02a484201004a826084201004a029c842010049831884201004902d88420100488298842010048025884201003f831484201003f02d484201003e829484201003e025484201003d819484201003c403f72c41003bc03b72d41003b403b72cc1003ac0372e5c1003a40372e5410039c0372e4c1001b403aea5410038c0372e141003840372e0c10019c02ea61410019402ea60c1002f002ea1cc10018402ea59c100b00ba8630404402e5d90101000d8762040380361d80100c00c8760040282b802e1d9010080ac00b87620401802a1d801004600261d90100000003c1540261d88100a00ba9570402002ea554100600ba95304007c00dcb43040000005f0402ea50c1001e002e1d181001d802e1d1010040098746040000001f040261d10100c00c654104028029950c100800a654104018025950410040086541040000004f0401d95041001940210c9410018c0210c8c10018401d0c8c101f00743210406802e1c50100d00843150402c01d0c54100900743110402402108541007007421504048014c84c10103c010c854100e34010c84c100b00432030402001484081006004210004000000af04000027c100000023c1000007f0400000bc1 (cond (Nat.blt j 2) 0x40268267ed43219040266265eb43219040264263db43219040262261cb4321904026023fd94321904023e23db94321904023c23bf84321904023a239e843219040238237d843219040236235b843219040234233f743219040232231e74321904023022fd74321904022e22d974321904022c22b8743219040087800083b002282270e376432190402262251bf65432190400aafedb8090400a91fdedcb8090400b51fbdcb98090400b4dca98090400a31f7dcb84090400b017dba984090401f7fe432090401f5fd432090401f3ed432090401f1e7432090400771ebdcb81090400a4171ba981090401e7dcb41090401bbfe431090401b9cb431090401370feb7680401350fdb7680401330edb7680401310ecb76804006f0eda76804006d0fca76804006b0eca7680400690dca7680400670cba76804012b0ed97680401290ec97680401270db97680401250cb97680401230ea97680401210da97680400ff0ca97680400fe0fe87680400fc0fd87680400fa0ed87680400f80ec87680400f617a0eb87680400c2d40082d800f21760cb87680400f02836a1da01003b880ca87680400ec1200d987680400ea0fe0c987680400c38c00c2c00082cc00c2a80082ac00e30f70a987680400e10f50987658040083fc00be0f209876480400bc0f009876380400ee09875380400ec0987438040 0x1008cb725d5241008c36e5d5241008b8bdeea5d5241008b3fa1d5241008abf61d5241008a3b61d5241008987c7721d524100c8fb6d9524100c84d8f72d9524100bff7299524100bf7ae99524100bef6e99524100be77259524100bdf6e59524100bd7b6195241007c372a60e4100ccf72dd4e41006f3fb6e0641006effb2e0641006e4cb7b72e064100794caf72e606410079372a6064100788abfaea6064100780ab76ea6064100c8f72e5c64100c87b72d064100bff72e5064100a976ea5064100697b721064100694be772e106410069f72a10641006c09f6ea61064100bcf72dd0641009e6ea5d0641005e7721d0641003abf6190641005dcbaf72e0c641009c6ea5cc641005ccb9f72e08641005bf721c8641009aeea54864100ae7fad0864100adfb6d0864100ad4af772d0864100acf6e50864100ac4986ea50864100abffa10864100ab7b610864100aac4ff2e10864100aa7f9d0864100a9ff5d0864100a97b5d0864100a8fadd0864100a86e5d08641009fea5d08641009f7e1d08641009efa1d08641009e761d08641009dc8f44f1d950864100a8bae4c864100a83b60c8641009fb6dcc8641009f2e9cc8641009eba1cc8641009e361cc8641009d84cf5d8c8641009d3294c8641009cb614c8641009c21d4c8641009b8499d94c8641009b09aff90c8641009a89a7f50c8641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40435529871a0404334a7329871a0404a5329751a0404a3329841a0404a1632871b04047f47e432871b040470742841b04047b732841b040479632841b040477532841b04032d653741b04032b652741b04047132e632741b04046f532741b040325652731b040330627531a040468432980b0403f3419870a040464432870b04023b642810b040460432810b04043d658210a0402f5652740b0402f8632740b0402f1651740b0402f4632710b040434432710b0402f8627530a0402e9657320a0402e7657410a0402f2627410a0402e3657310a0402ee627310a0404252bf657210a0402bafedb9890402b83feedcb9890402b7feda9890402b5feca9890402b3fdca9890402b1edca9890402af37cedba9890400898802ac3793f1dcba98904027afedb849040279fecb8490402773ebedcb8490402a33e9dcb98490402a2eda98490402a0dca984904027e36beba984904027c369dba98490403bfdcb9749040365eba9749040363dba97490403b9edcb6490403b7dcb96490401b2fed86490401b023dedc86490403b1edcb5490403afdcb9549040335eba9549040333dba95490401a5fed85490400c98002ea14c1006848c4e9772e15241005fc8f8caeea61524100983fb5d5241008fbb6dd5241008f0df772dd5241008eb729d5241008e3ae9d5241008db6e9d5241008d3b65d5241 0x1016de96e1d281016d656e1d281016cd5c196e1d281015b996a5d2810119656a1d2810118d5a996a1d281014ed5a19661d281016a32e750ec1010c969b2e350ec1016932df50ec1006c6e9f50ec1016832db50ec1015fb2d750ec1010dd492a62d0ec10148aa5ed0ec101482a56d0ec1015dd3faa6e1ce81015d69ae1ce81015ce5ae1ce81015c696e1ce81015be56e1ce81015b596e1ce81013caa6e54e81005de9ee54e81007893baa6e14e81007805ce9ee14e81006fa9ae14e81006f25ae14e810139aa6e10e81005ae9ee10e8100fc596a1ce81013a59661ce81012faa56e0ac100fbd2f2a62d0ac1012eaa5ed0ac1014c69ae1ca81014be96e1ca81004ee9ee54a81012caa6dd4a81004de9ee10a81004d69ee4ca81011f94e618a810149d4990cb606c100eb14832e3506c10129aa52e06c1004ae9d2e06c1012e1952e06c101282a4ee06c1004969cee06c1013b250ae06c1013a9d0ae06c1013d64cae06c1013cdccae06c1013c58cae06c1013bd4cae06c1013b53b10cae06c1011baa56d06c1011b2a4ed06c10139e8cad06c1013953910caa06c100dd54aa1c68100dcd384caa1c681012fcca9d0681011d9952606c1012b9d0a606c1012b190a606c1012ddcca606c1012d58ca606c1012cd4ca606c1012c52c10ca606c1011a19525c6c1010e59261c681010dd8a61c681) (cond (Nat.blt j 6) 0x12bb0e3ed8710906eb619681652871b0400a36160fcb968043ea596013ac015bdb8f72ffa2c1015d7b27fa2c1015e76e7fa2c1015df2e7fa2c1015db2a7fa2c101597b2ff62c1015afb27f62c1015bf2e7f62c1014ff2ffb6281015b2a7fb6281015a72e7b62c1015a32a7b62c1015998ceea7b62c101aa772fa1ec1018beea7a1ec101a972e761ec1018aeea761ec1017fbb7e1da81017f373a1da81017eb6fa1da81017e36ba1da81017db2ba1da81017d2eba1da81017cb27a1da81010cada96a0405e7cadb76a0405ec66fcbd876a0405eacad876a0405e8bad876a0405e6b9d876a0400988000d1902a590e01017859957b2a6e1da810198b2f659681019832f619681018fd79aa6e1d681018f69ae1d681018ee5ae1d6810138f6e3f92c10138b2e3f92c1010c761bdd2c1012fb2e3b52c1013aea63b52c1013b61d7b52c1018b372fa12c1016caea7a12c10109761b9d2c1017931976d2c1018932e7612c1016aaea7612c1018832df612c1008b6e9f612c1017f32db612c1012e6dd7612c1012de5d7612c1016d3197612c1016cad97612c1017cb2e75d2c1016bb1975d2c1016b2997212c1007f16a9972e9281016a19729d281015c2a5ee12c1015baa56e12c10128c7ce9d6e12c1012865d6e12c1015fa996e12c1015f2596e12c1015ea996dd2c1016ee9ae1d281016e65ae1d281 0x55a89073282a5d4a0129d4a106c12b65f90ec10740782c013500b6534046915941c58a9d468107962a731a041c080a75328041add6610e81b6d975a07b65d0641ed97319041bc2a5cca0101490c95042810a975380429cc8201ed9751904ae6db65ce8100488ef8d4642bd3a807665a943a0403610cc1165003fc488dd558c4802cceed1857281d81e01d4b3644fd3032e94a010780cb53280402a54881233664198a06ac6a54d9000a643405dd96e74b06d7658e812b00a6320804cbc1d8aecae5998d003dcdb43e8ecc02a594010cba658042a41b0ce81bc8b18f41ac032e950106c37a067ed87409041bcc3222ee3304f70cb5208042a58ca014ae5b50ec1ba6d43b058639841a0432e59601b5d962a04298c420107d3765b90ec1595b000e933f0ec07d3e75f33a536f1a67019761fb52c14fc47a2e54ec098430805b659842a042a54ca011aa0653208059638b95d43b04fb432e98a0100a9622044ed841090481cacbfed9a040004310104c9d042810a73108057bd6014a610681629841a0432e54a015fd069b6d952a0761ff92c1d95e43b052d003290fedba804ce03fb6e6010fcba58043f2e9a013b90ab40eb56e4516c00d874504a4e22ab659843a042994ca01002b82a5942010a96528042a594e012ed4a6ed87219047817dca98a83b61cc641ed87419045f16c4294c82014fe))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10fdb628043f6d8e0100b863004da65b43b049912fc790982996d0ac1edb74190589d495cacec82903298ca01a6b752a0432dd4a012a7a6b753a05bec9d9d4e106c162b731a04194c4201731840b04067f1b12635421263cd1a84304ac12a1226b81233ab019f908d465b842a0596e0ca814f957737e06a2a600d873504dec69196dcca816c32994201edb7319076df90ec100fcba404f9989c6d806751a700db847056acfd8b4a516d20766700ca9640432a5960126e0ca65280432994e01659732a04ab55c0066e1a03f0151fc02e994411660d4b96c0ff8a47a6a6083d08e43c03e03c4de4066c17e17b17c00edb8504fb43f6e9601182d0de0dc83c83d03d55dc9c1a948b03294ca015b20fdb958072b65968100edb95041f001776e86e40af2ad0eb0ee3b9005ac5b40361d1010cb65080432d94a010fca65804ed03effa1c8641fe87419071761ca813656b800f805acf845b83fb6d6010fedb68042e42e12acfbd0e50942dc3f41adbf45945844b43fb5da010a70cba638041cc7f802a58c810715a42fd2f50cb632806db5d0e8100ed7450559c8a01880194c9816b6486d6db61d681097fc28c541a9c0436db9741906e5f50ec129958b53a07f07b0a3004f4d1b000ed84304fd039803fa114153b18bd14dedb654e8157b654864142b274b6d972a05667a729841a04bb01e134401a9 0x12e8167012c08ed5e86b5dc9d98bdcbd4ba4186e6741660db9658046d0580784cb060d0986dd1c09162c5d963a04fbc04ad1aa76316eba10e811832e8ca0146c3e01b30069dd8199979317610e81c5d842a04314c820177d4683ba1af008c57e08c031a373c2ed2e32e166a6c19403b6e5c10ba13601c89bfc8b99c92908c41acabc9fc036a10c12252275003299581060a5230acc5ac3983fae9a010e656beba541906e97a12c13e063bc6d843a0418c318c820100c6324042bc3f294e010ff7693be62a841a0432a54e01fe84109046b806f26654e300b86500477fd2b166075a99c0b20790a10a20db7438050b17f5d5bb57f0a863162f36596e0ac1203fae5a0127c25b85aed4eca3b865b943a0406ec63f0ca643805fdcaad8e976a007f0ab342b17e028d5a5b743a058ad8a56d4700b965105965d0a810feb958049d6e5fa12c16b96b3533cb9f84b04ebc501b907d87d10398941cd4c72bfae6813adb96e84b0696e50e8112423301b811899dc1dd140c2762d30c58879c7a432d94e01117b001ed5b51ee4600756f92aa2a027e6270770ca5428041e01dc3cc062f27200cba6104032995010cb6438041c76dba12c1a5b843a057e006b600db843049e58904dc6f819996e10e8165b743a057d36dfa12c101ac50cc3f6e9a016674a7066757cc03b611415705e65665e227f6c3f6d9601) (cond (Nat.blt j 10) 0x146cc6d953a071b6e4e81c6d973a045f3b6e552415a51fd0c8bc6a49d42e5d0a01012b818c6b14ec05262b35252b0063a864a54ab4ad0098530043e9ee4ed16b45f07b82947bd4cd5f55a47e0029d49010ac7f27f0585e05eb1b65ca8157f00abccd57e8021d04c14a04a63b21bb01decab4aa93f43fb71a010fedc58043fb72a010636bb4c1856b44958bdabdcb42e44b9207d32e2b20f06f75f52b65a57fb6a7174114a4e3cd1e3173cafed9a04f17a7360a75308055c402a77680ca9628055ec25d4ca01009752205d4e102c1b75e43b0432a54a010ea36d0ca6208058a54c281009ec9f9bad3f772a55241ca9d87b046d45954e610281345b02a5882014b001d9d3ac9d93b09e4cc402a594810fc62713a6a97f74f956352f57d0671e91b01681b11b4586c9fa45a46d71b65d6812c3f4032a55012256e10e81c6db95a047e44dd9c46f84fc51b21372a5d24123009741080448c03251661641b3006d46d837b1016e89ec6d06d59b1ec06e71b654a8100297ae94c641ba5e43b049dc2e5ba804bd060b851b1b6e9681196993a8ffc6e8701cf5ce5cd89952ec1ddeec3b0036610c160284ad4b955060a459c32e94e010feba58041b402a54c815a14cfe8ff03194ca011c8e8316065a843a049f19c406a24b4261065105a83c08bae9ba12c166fa6b843a046c029c2f10dc7a03c004b12f6 0x1064b11145ecbd95f89c09cc9d15849d90cc1864265606a03fb6560158036a54013a900dba52041bc6993c8056e73c7ea064a08903fc5c45e46a82f94f41b93cd3c458c18643eb0bd4e900cb84504c99c85bdca0d5e41c81fc7847bf1765ca811e400be1ee45d4f885e007e556a2f706d06e12606c17b0b01727281376a66fc6f86888192695462ee1a31751a606a4ef4ed22413f06190f9c2e5394c8dbd2e9b90ec10b2095d5edc5ccf805d802f54bb266a5b932a045c4ec0480896e5b90ec101f81ccc48451760c3d82d49ac8ed3a9bbc4eb61f90ec13e101ef9cc0bc0bb8021904c10fe00fdb85045c85ab29b50ec156cca9d43b052c88f402a4c88126000a632604182f2300c5cc2e72b6e5a81061a0dd42949885cd2fc02e823d089848c53812f9b947d418311fc0c02e572a53a7f03716fe1eb16fc5d962a0432950e01060b8dcd4a9906811e4014d9ec4b8cb8402a59581166107ec8d07adbcd8c58b48802908cc1b88d84fc3a93f17f42c432b923b7eb36c6f90a64108047951f48f13d42b879c29d1d4062b62f2320f50a016607c0f800afdae88d44f8de4ad96e88e1f992e407ac2be5312bb513541dc4e5b8ce985899b5bbd4b818b60673765e10087423041d11063d0f0be0ac2d8b18a98a07ed4e610a8133a3e43e23600b71730af5f763a842a042bc6c82a4c82011b30b16a1)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4073372530f88015080810c652080407a830025d0c81006532404025948c116f065fdba5cad94ae06c1dc65219043adefc3194c2011600ca943805d0a042c16ee539420a040060bc182c5b47a236106b702e02dd6c47949a828cacc18dac1ab151651761b71bf1f01241e777e303060886f8ef5965d0e8101e80cf458c489dc0abddb9df16842d82d5ea99e82dc3913df65ba12c13365fa12c11c6969ae50e8137c7f70ded55904a55d31765ce814ed025cae06c1974b81b041814b818a1014bd3ac70fd12453f21ec0901ddccd84e83e5dcca9c3e05b86cc36a5960117d69e819c14b541e6da9e87b04bf42a5d0e01c5da63a05d06602c10fe326410a054fa992e06c1749810a05e9c07fb32d3d9f06c42901bc9fc28c227e1ca8807fa32c32a1a86673231b0064c5cf53d9bd49f329b612c12a6ca6d83b041861060ccf90ed801d0404153d0ee0690f622f1b2ed96419052f03b8057a7f57f23273254403fae1411aa07d2fd00ed8730403fa1d411a063f2f5199bd9cc1989d88b41e95d09d43989e15989ec5061c4186d43a00c53240480ee0feda580498003b6a54153b27a060c0182a3ab6b40612254bd0e727c4b553522701fb8bf9d8d5cc6913d89e4182f060a4eb1acc3946a48906a1c3ae2204a627b5340ed2260e64b4015c9fb5cfcbfcbf468c1d81849c48a1e07512e495bc1932 0x4ad92f93801a5ab4029cc9812f9063f0ab0a9018fe12e018bcef16d0ba5688ac4025cc9815a94ab4ad2f70652f806632116d063f0bd04b16d5aa8acc062d677062a418a8062f08f81e8189b9c196d2701316bd0631301e912f62a6af6d0d85a1cb4384036e114106099fb1da9c90f9401d504c15b07bf73f7b52714a24e84eadb6e43b0418f47341d6c56a4025d4c01062f52d06c5ac41a0025cc8015795a3751840b071b61ce811aa2aa329510a04d53000ec56a43064884b04e84b5544f131009752004300ebc4e09ac8bd2e55f4066b5994a106c1277529731a04ed0036e98010feda680589f1b6a5681167792cd5f549d042811f70c5310807f6d04241529310a07176a4e8152400ea52c51bc7bc18f2629531a049b018e31c03a10fc2f22b92e713f063c818e213918726b3a7017cd8f4186e3a037d67522406021ab419332360f76a3250e1ef44a42a83d57c0d0611b067f5818f1303f04f8ef84e0fb803b6d0c17b000feb4505def5d790ec1103e033a33fb6e82e3267062fb1b5d4a81004983ec884b806cdb9806373775ed37a1234327b76c02a194016a6064b08bd9f0032e99811a83841363e6063a450fc0fd2b16732f13a03a21272b400db96004ad4ad03fb65a011272e0000261d0410c20f966f2ed061ed5b80370105b9af8fc40528539742a05fb04015894d91b832a4ca01) (cond (Nat.blt j 14) 0x1010ad9cc18e8764edc7419043d4433d4b8963b81b04186833ea6c743a0404e30ea061980425064950a1cfc02e604c15bf6a04a5063a0032a58810ca963804a883886952843f725a015b84be56a06184394325d0e012bf33ddc9e87b04197300e8745054a5d0681060bfa1d04241525329410a042c003fa6703fd068d99b45c85d049c2f469819018be4b1061a1ce06856a5376a76847d4a14a300dba6404acc298ad029d6c0e183b0bbc010c40c12690cbac6e5d4e606c11a4016bcbc06d8900a7536040063959a8fdc18b873276247b2ae2af5ab76424accccd1dc68168d9d89ec85f12ef0ca753804029d4d016e414bb0ccd18f29f612c100c6524058a9d0681064cc01e82ea13b5a30018bb73b4700eb2e01ae42e43e072060841ccb85fb45e8401ca969c6b8bb01820ca9d84b0404a10b12b81e965a973a04b84cb8c980062e418b60639d8f8facfa05892062b05bd9a82adbb81d128c5d03d43985847e85809bc19fe13e659841a04c8978832d94601064e88c5ba0400ba843051b11b9490c901c819273251e20732af179064a7657a12c11382aa6b67e42bf3315e132000f8c18a76655ac16a067e4bf8193732b00a95240402a4c801067c4cd44ddbccfc1f849009873005ce6106810f214680bef1b61d681539841a04aa8aa458cac44e029d4c601061b1aa006311311305b85b0068 0x51a2972d0e810feca5804047747830fedb8019356f34f87b15f616324ecc60723ab526062dccac1e10d41e5f0dc96580402dd04c14677bb0fec95806572d0e8100197247347511eb16f5aec193013e1cfd81bd8b5c75c81bb8facf9c8cd4bd3e54a53bcc99edcae87b0450dca96804300196f46f4726b8064b5ea44ec43f306c62a6467256eb060062e4186d6285ec3e812052c4f85fe062bcc8dc16042d626ca9e87b0560feca6805414d9cdd80065b11b11bdad5e981a589d60dc89ba1d062d88061a98957a4f943f54a53d57edaf418ac64b62310dd4d9824c1c5442a011b8196b46b7a51d7a1ad01a1899500b954105c81b99b6230fb6bb269b2d4e810619cf893c9662000a63220468819b00cb96280419254ec664629741a04d85394006595199be419fd0fdc76805ab5df81857fce3dbc9b8150606b50fdca58043f729a01393a4edcb1c1a74065e843763b6061d0195742a65c743a043f719601011898e8dbc1a776bb4e896b843a04ed818706374c19aea5c742a040064f10f418a600b980305a904b9d06e02c154db93a4187a7c32dd0e013f7001938069d10ed0e5ad1a85dc955f30cb94380402e590416e400cba60052f0ea9e14c3650cb9638056be592e06c1a5cb63a04498ebc0069b419316ad00b9843042610420177b6189831d042010a531080771fa12c1a5c843a04183d)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x654ee02c1063e1487697a12c106d0da53080404e34e66bc110ec815cfd5901a3b7365620be0e74380da9528055a46c8036e988113b0019e04e04e31403fb710172873b437568079068dd2a4197d5645607f90bc6786bc0da953804ee54f46b81e44e01a2613700a6524055900732066f12f12fc3fb2ea013710e27f57377240b8065e59d95802941c9dc41c10fc195ad8306bd418b96386b8190d019e53b65647b553a07506e07606f0688c1cc0298c901012e419b94ba063067c41b90f5c89fcc2d99d028c291d9c197773553a0aa3f579142e1743f606ad15801a2d0a506d0c2f018eb2682908c4c5087fa1cc6412b7067b0ff40066ddccc206c43b720065d42a1fc41a834f2063a499884213af3ff3fc2b6012d94dc197a2395350ba0019b443953a0f1634724068065a4e869f2d0e811837294a01ca5e84b072ba1d6810638cdfa5ee10e812af3a83f5014aa1068152a731a054a9d0681973b81b0729fa12c13a22a93ef0019a97255324da9019e179bc8196707a7e36283fd0a4062ec18b9528b97f84b042ad38cad0196cdcfb96a0772bee6c165cb43a06a72d0e812a80dc63280437194a010fec658071bae4e81679c6eb43a057d819ef0609596a4ca81a5cb42a043191ac047c47f199dceb019b445be13f5ed97edb94e9cfd0bf0ec19d5badf067b037299601062b40294c90107d4b5 0x14eb6e40bd0f50f40db99aa909c1c10d87f439469c03729881001a2b52e06d9c1c01b5dd019e90619471f7126065d57a0196b7d2bcefd3a43cc3c84d0df19d8329d0e010ba0bb6a90b6061c029c1aa23741fb1276e57a65ad3fd47f467753b81b069b6dd6811a21f80da94380436a4ca0166f12c014954a01a819de8569994a976e068f5c810d427720c4a1ffc1937068bc772247a1e0461069e4ad0f46f5a41290149c1b3c067a0e901bd68c1a7832e001a230659d4981a01953ac706bf1bf90cc183d76c1206be0ed6766a277f64c06cf41a77069ccf882a85064d54f88181fc2aca0a90dc651804890ab996a50a8161965d0681067895fc0067fddec3c1da11cc3890cc00658818c18139837190e0106bd8183767c538dc5e84b042929b2d0e8100dca50043698ca011fb4e50019f84fb75a4e07740e9060c99ddbc51c01dd958246d46c074064a94cc0067dd3ddc65d8019b5060c5dcd5f0f8c01d484c11e10a97208041a6f00fecb5041b261e5feb9749055d10bc90e40f0069add981aee57a4c5b4d43b952b81b076bae56810da532804342d00732020449da9004d0737066b003fb71814717690818ff2ec790c8f940067b019ae065f803b728c1734060943a1a982d419a966a064d549b6a7a12c15c1c98794aa506817e506e02c13e042d0139dd8d5a01821666730064c4fb10c55276) (cond (Nat.blt j 18) 0x41d96ad8dc19e87270ea965806a7b71e814fe00765210402a595014e04244fb069b81a6c57c32c5a20edca5805677e77c4b306f941af506bcd9e25add0e810a95108044a04a41b6c102068ac00707f8edbf84b0458819af001b9f8ffb6dd2415cc77b63d06c165b810a04021040c1732810b0403e104810ecb6580656e106812003f611c15aa065dffb504241637b72d41b04401adedcb606c1a5cb72a056dd8cd2c656dcca8176001e066bb71d04241f87410906971d0e810f206aedd4ae06c114db256dd0e81edbf87b043b6e5601016db74109044b03b6dd601066b0006dfd59959134ba16c7a022f06cdc4d418b1311cc44775f212613c0668c197776e4794b613d068b71d3606c1fed810904006df158ded95852dddf45a4bb11b01abe52228032e5d410a5062cc64ef0ec96580725b5d2c1dc96319041978472a6b743a04053bfd87419041a655e677027c15be00068e14e5eb84d5bbc8b1db5bdc4991b01ab64facb9e87b0772590641fd87109041ec3b258e014e400306de400000fc1001d82014cd4c41c8190186a7794b46af067b8c1fc112a4ec07fd190192e0f577f5bf0fe065c0f904c48853b84c88803e02ec8c82f003729481061d42de5b2d0e814ab43e222001a2d52d07206f0619c9678776067ac7e44a9ba03dc391f8dea56b81852c419775ea5b66bc065b4f843e87f84 0x5590fe8193a52d06d907d14e0180193e1f66f92a5002f418655f206ed93c93d01801b4185ab03b2a5a0117737637f57c066d0fe02d81b621f20018625f0068cd7b8186348de55911b53e468112d5a8182800a5434042068b19ed9f5481e0b6002ec2e4806bdc711b8819bf7bc06ad4dcffb610641068631a5cb73a040060f82d99681985c4dc3fb2dd241575a6cb73a042b93bdf840060ec2cc1af10ab3ed4ee5977e006316e36d5730ad002d019b273d069b818fa0018385e653b20606fc41a3f72a008710305fb5fe5fdc1aee4f20c1a6e081b327bb2c19360a30614f6005a030178c2c14dc2a93d068c192e5f533606d7fd01788183506ac41bff7e87ea536060914dc1a6b12545be0a6b63fa065841a419d306aad0dd76a2067840060cc2b17841abe5bf060d0da90f85c43b2996015d85340608802ea5c411b976f07a2c1b3a061b15f829802e594812ba12134194306cac5886a5b963a05dc405bc5ba5317b2007410304806b9019f4067c01f01ed5a02917ad4e03b6196010296d90a81a5b632a05bb57fd9ec1936067a01a2a06a82db210e812c05b35b5060a14a5fdd4a9399984bd87410905491eb1ea819e54e106c845d1a9819a510032e94810ecba58044e01829001aa007e00cb84305b9a96dcca81064ba1cb506c1069dd85e0068dc3fb2e60166dec8fd4b0419ff001ab85a9)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x40062b849d8f04a419313b807e6b83eaa97cb4b0418e006aa01a6e0669818b00b60edca68041a61067841828a5cb93a05c8dda52e4a3785ab0a65208043a994a011785705a8965b43b0403aa590106de99a47b03b6e5a01068d4a56f4a357b2b0009852006e4f506c1528410a042ec00fd6ac6fa065edff825cc8201092bc1ba0062e018a4401a7c47463747b4f947d0d1f800fb0628c1ab5064fce06adc1aa366000187f0fa62d062d9aa418a2381bc18b2a6cb75a051d5d981b7106d9d8a5cc6810ea962804786a5fb52c1064d01a2a0edb92805ba24adcc68101898187906bd43cce6fa5c18fb3a2583f2a5a014a1111f83062b9a84cb01a72065c0187a637633068b1fcc1aac181a2606888cb8506dd928d8b53bcdfc3add4a010188c18766204c03b2e90137d6bc068fd09c7e8ae95d14f01b731c1aa9102ec3f088c6e8196d6343a206d9c1a23062ed8a2dd750ec10edba68053a91a40070e01bf02251ee3ae46d065abf6dd0641dba531905a850f000e95f906984192f061c694ee02c16790f50a95308046f8400186b0e629acc1a3600ba757041bbc5311c6a045b918192b061b59d03c87c14c820aa0b00ae3f7001af4070c07c5ebcad1cf47f47e9194aa40254c4c176200186806b8c1aea1841a506ee53d53ddabcbc419b856547900d9847041a250edba580419fc061d8187c2b0 0x40063c85b12dc8fc3b96c18f98d3fb61ce41001baa67d16a063c01ca606eb09f41aac0076321056a419f13ef52d06d9419e700fed850403fb214123a1bd5ab62f0018eb06d919e57ac30bb7337a5271279069a1bd419ec063f803ae11c106b94186c069edd8818d3e08bd3d86e53d01bbd741b89a539c0063a59dc196c3f30b90a8487ec70ea532804714ed57a00299498100ea95405e809b01bb9a97eb4b05bbc19e6063e01a7606b801867789908a93881a400639019330659cfb8d00a75310402a5ccc11f406ef57a81e02842614ca010b14f100a653304196f0c8dcf6760087537040062f84dd9a418bf0719071f006ee53c81f5c982b93ca5d84b041a7c09ba5b9dbbd690fd8b3f71fb3f01325b21fc26c5f6130004dc18bd667153c018bf08a06b0638419231fb3f51fa004d01b3406cb003ae10c152b06994193d3e40d789b066cc1ab5071813b8fca5db4b041a6c1eb06ed19bd4c52c019063e11f70018b8131062e41b81ddc801aa3064ecf882a1ce91ac02e5d1c1069c01807d4a0097436048f0bf02d94ca015b557d06ed0196410a1f40eca62804f9d6c81a7347a066b55062e43b2e9a016694aa52b004b418b32296b66e466806ab419ab062d53064f52b14a9506ca52b92a5de92bc1ba506ded6081ab506acd9c82d468c012c875d43b05bf81b255fd6018f91f55ee5b616c1) (cond (Nat.blt j 22) 0x10ad0a6071c51991ac1a55a99ec2cd8b5884006ec06c9df4b941b81ae86ed52a875e43b05be97f81b3500fed45040064d019356e206c1244215eb6345fb06a63653f0c1ab17c1ce90097434041a3c7ab0a7063fc1b62006b5af9b801933073e58d019226357b87b07b6657c52941c3b067e59fffb6e5e41061bca5ec5e52754a8099d08884b859849c1c2c062d4490b9468d7c99b06845fc06be1ab067dc18766320648003fb60c1549ed8fd7b058cc1bf106fac1be5063801a711a006bc5cb818be2aeb610e8196d843a043a03b6596016bb7efed9f74b056e41c25b5d943a04a2406b61a36b4064a41c3162a063e018ae341bbf76006bbc1aeb728177176281965fed8709058b3fb61c641ed8f74b04187d061bc183b061ecfcd1f002194d41bad863a0418b36b50bf5b27e7b5d843a041bfd0edb528054ae506810019206621f00fc63063a7a16bd6270ed86380418be061d3fa1c4241005dc18fdfed87490419fe53a63e06dc901ec01a99aa01b7317573477a5b5069ec18a05393a3392c01b6fb9ed76a040361d0c1fed7419040063d81bb16a26a41715215f95f8383981a73072b49649732a0418bb06ec96c0a8c1ab21c18bd061e41bf02271418f8116d036b506a904b56c5f9f2bb6e6810ee0018f40a00be0ed06be806a067e16d063cd7d018e2064b58fc38c36351e30ef1270e8 0x531a2341afc0d8b402994d81060a1ea818f8069c40680194c8415c3071a49a099418267a8532840b041b7001c89bfc7bd706bf59e1ef01b3f474668069b44d9dfae57612c12b90ee06d981a34061ad7e06ccb946dd48007201ed06fb819f50097536052501afa6757b94710775a30ec2462e92b600cb9640445b700ba6370425f416a063dcb07091de438cc069a01b7a06bd198c187f7ff071890d000ee62206bb5fb00063cc4069b80065b01be86fa6f71e73c1af56707b446c07257e0e7101c730688c1d4d13c066bc197fa6b953a0471661be0755f0197fd8e5d0a810019696f76f4301af266d139db954190418b00cb9538041a360019666f40659c906bbd9a9eb91984d8af86f866a123700196506f85bcc7801966201aee6697ad46506b5770e0071b019fc184d418eb063b41bfa00d8755040361d4c1067a81ae8066d1fcc8d41c362a90ec962804a9d9f72e7b5ec123201bb819611bb0c1ae96647a8242b86072fc206606ac4df8df1a949fd9e419e71b306fd418e80019601b81ba06fa85072f880b409ab91c83b8dec1a200628cb9c06ec067851a01d8b4757a406ab48155f44093ccbb41c3d00193e1b61b80750678119ca1c406789bc5891e8fa1ff52c106ba450b10aa46a46f10189f819fd8c401b6065c9d943a8193e001bb31b53e306e4bb6a100193a1b21b406ed4032e9881))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1072b002e58881bad853a058c9ac45b01cb0a6b972a04055da48d9d9819bc06d91afc1823301c240658cb0e173e57966106e9819fe06194029d0c010cba438041c20066ac1bee43535eddecdec43b6d8a0106fec32dd4e01fed954905ea002e9d04162b741a0418ec0729d4ae9add0a81bad953a0458402c19b2072e98dc1a3006fd81c6607099bd01a382a26ec01cf88aca06ce5ad1fe01b7b42c4b0084ac1a71066cd09df80193863601cf4906ce1acdfdc1b7a42b068c17f18d4193701cf01c39229201b376b27f606de50a92b8cd81a75069bc1bf7129068bd7ed8d01936001af6063a41bf6069d00081be5003226066840101bf500306fd80081bf70019a773573222217706a06cc1aadfbd29c1b72101af806bd0192106ff1bd05a42061544881a681eb0629d4d0006699cd01c3122106906cbc19daa9fb8347806b95ee02994c20106dc01af03ea17506bd9bc8be929418e932d06eb81a663f11203f206af000670689c33e20097532041aa4064ac006508ef8a01cbc1c2c06db87f01881901b2a6a57e94a1068901d202fd06df81a7e066a81aa206690021504c106480b943b2e5a016419250649c3e8182f73f070d18cc9c58901c721b7629751a06e57506c1378875d41b04de41bf10cb93280419e4b9d853a040065e5c9c7c9a701b2267d7e1479169201bee6fc6e64ac5372f12be 0x5ed2db610e815f01e86735f27344ab067a2d93606c14ac276001d6f072cc1a2b2c1bf87b62a506fe41cf1067d0806c9c021909c1076e818f700a862205bc81b21060e9ca1c9c02e1888106184183f6e657a4f5074c019f9065c49f41c09d431227aab6d874a057a8006899da03b618a012f506ca5cfc05243a00769000c1a71009853204064201ea9b981863060ac1af85200819e9401ce6001dc9dc1d41e1ea49e576e5060a81a21411069841c67069fc5e40254c90100975230401d4c80167ea9edb5a04e06ea54b05bc1cf7a95cb4b041c24231973b41b0418eab52d41b04596b532a0658ae06c1061a41ce8a6cb52a040069881b5df9e84c6ba7ff06fb850097533044c81ce7527065f819e0531840b04006706a77b26b77e25addff019f300a9754042e54ca01068c41c37069bc5a6a57b52c106df0183906b98254c8201328410a058a10428196b832a053f80776062773067a498c1b716ec060c13a01bb34646c1922641c31070bc1bbf068ac19ba074f14cd4c484e946666d0a541080450ed1a976a5a5ba5d84b05f905d43b6d8e0107b00b9632059e0192601d067901cec06eb90ff725d06410709c1c377252352b36fd01dbddb08f019e2481c2a0689002e54d01061a01c27066c819e906da5b9018284e0065981968401a290e6763627186881960064d2db614e814a3062ac8536) (cond (Nat.blt j 26) 0x106d8c5d88c9fcdaad881dc1ce19b018a21ff0ab0cba518040294c4410cae41a2432a810a045857900069b6e93606c1ba3d81b04ca9042815e0001e2f073cdfd81a41a69066b019ae25da82e1042013e33fb0a74108045072bc4061e1d98029940817640679c32e942010708cf8c1832620001a642be1b11f27a6060dc89407f00bc3431bd764062a81c2d4be069d6e5f612c10f2070819f0b001e277ee073ac1841d212bb0b50ba762062a01c2b4bc2cfd01b21068c8fa0196a0729c036e59010668d2d836d9420100764110435904201181bf7ed6f84b049a03b59420165db43a069f6d0e817207297283396bb002c4ccd881ae9bfdc9c07e20b02b17e4075cc1870070852c8206bdc1a394ad061a819fe73801f842bdf8c1d72061bc1c204b1141c6a00db745041be7141b2d061a1cd819fc4ab070ec26a101efc2b5f842b142ac0619dcd402ea5801061901d6f061b01bfd4ae00b9743042884f89d95ac1bf022072f0608ded88e819e7739067dc7d07e407bc077ddef8f9018a60983108041b36075b02801869094c019819f75647310671a80656f7001bfc3c2a0aa46073d41dbf067e0c06c9d5a0506fe52a82075ad2959ec1aef273001d72072d81a2e381bfb0a706ff0aa0406fe12a41cf4067dcb06ca85076f818fb19bdc1b26060fdcb5cb076ec5a006bd01ac19ff1331ef0767b0 0x112b07280cb01f08b01db806b4650638dec5031ecddc0a881a79072a01b780edb658041a3e2474802994c41770101d6652b0ed1aa271060c99cc32fa0a5b63d81b054b5bd400698d4b82881a696f400183a060e01c7b7ae069d01dddac1c77071ccbecbe82060bc29d9c0032606ab041a62fd7ee7e637c00491b2c02a5d10100183400874150419f1062fd5d40079b41d314018b87a607122106042243a063b9e950b0d0087417041c64072b81cac065067ad94e606c14c1ced423659410a045001e69074b4c0fc062d1e88ff81b50d9ea85072ac1ca9067a11069a81a6e065e0197e00a97460450a94108055d419f0081ce973f4f7426001aa02fa06dc98ec9f08edf88182617a008069f83e01a7f2f97a60691f91c1a66069901bf900a9736055c819ed2670a9710804025d044109ce81b6206db819e16372782377be060885d80103159660428123506d980060982069e5de940d5001e03a819bb003c018be071853c9dd9dd41c35068b1677e072fc1b3d0619019bc632001cff0608c3bcbb81d83b81a752f0069d84071f16777062f41c604f13d0f04f9cb078c8907a90d41b3806d88ed019b9393d9ee9cf76e9d064132a740a048d41a295ea167001e39060803b01cfd073f01ccbb41a734ddd018ba070f53b8c4263fa00ba8130419b7066ac19b50668c2ac2e4a00974130539c1cb90ae)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41a75077b16981ca6065ac1e6e073b0021d00c106aa82a5482010a96518041aac2f96256b60758c1d61061c418776bc1fb3262bd0678018732fc2f7001d6a061ec3b859859cd98da18074881e68334069cdea01e6a072e15a56881cf8070881ca206f98f00db971055fed97490402e58d4100b96550418a1965b42b041ba100b95310654ed06c1077947ce54ad06c173d074883b654a0173b00d9751065d6d0ec100b975104036dd5c14b0069b01b3506cdc1db3073dc8d418a0071bcbe019340ea0ed001d3c061a83801a41ae0574071d0193906ee01bfe072801d2806ba01b224ae7be7a57bf076f9ec82e54820176e76c129ae5d681a6b952a05cec1daf069a0006af01abb33606513506b901c7c072d81e3822926a7fe06cd8785ce6eb61d681739752840b05cc000b91320b7062233078d41ca353406ec41aeb13a061e01c677a17267ad73b068d019721fa7b84fe061b81db72677ab06ba40081ea600cc44bc4b4186432f0b71300600a10c1e3306ebc1ab95b7433231069f81abf06b8c18787b8073fc8ac1c6577f724a6cb95a05ce1ed41a31065bc032f12e07f081b7506a981d41cfb627069f14ac18fc530071fc0079e81d3d06ad0cb0186112d12c74cb91e81f919c8b8317c76a2212627c8a17a818f547306e81968c4281069e9a6ff5fe77a073ec18b87f50672fd001e786c183f 0x1001db54f2001db54a6004a802594dc1002c50e400b056c001db04ad001daf17e1250ae06f17d0c196c073bd6811064e09fd2801d6d1a60e40738d8f818237f9060915a81c01e237f77f0fd84109041868060f1188017c062c018ae17b37d06d37b3c1d3763906090182506bc88075adf85700b964504193b073b15f765d0424100d97430402e5d04106a901aa27b9077ec1df946c065f81eb9072f4cc2e5b612c100d8747048a4d841d712eb36706284cd8c940062a418a706506bf01982958c9ec88078901cf206cd990a602c12eb182075bc183d3eb32f2ed077d50b0bc5b8018f0072e400629418a706be81ce81730640a36307b0141b342ea06a06f801a3f073c1ff060c187c6bd0f4073915d55dc1a7d077d10ae96e10a816b4070d418e6001af8372062942858b9eb837fb1f22285a17f80699c19731f00edba38057adec479c006bd8dc0bc8ac41838061f07ec7c01dac069b41a2b072e19b07c47a407c5b818a206bd4dbc1d29079c41e6f06fb41cbf33b570218adfd9fddeac1ae4069e01def0c1afd06c9dda696e5ca812f02af060d8187a1f90018a036d745ac1af30749c1e6d33919fd41a76077b5fd01ae2069e1eb41beb079bdec41972069b81ab8087e0bc018372ee2ef42606bdc0075b41d6e0f2061fc5a8db1c36a15fcc1bea074981e6c338069ddeb01971069b41ab77f4) (cond (Nat.blt j 30) 0x10650a346107ad51e41f81f1df2976d0e81075c018c009506bd80082ac00c2940081f3700d481fc206d075536075edc8c18003ce07e071079c81b3507b105dc50a907aa81b330790ed65280418ad6c1d6900f87450404ca2cee1a061ac1d67062ac02122c1ec5ec18c1b3107c869b6d0e814bd7a006b064ac00ce6c008d7000c90db9438040181aeb006077ac0141eae00507900506aac0101f00195005540117003600081b40079067881dc1c6106b8064c18fd1419680de0690a672a7367b6074652981b041e7400207ccc1d43065981ef0070fc1abe077067801d63741d6f342941efe066a818233271360731b3079dc1811e00081d819bf07589c074075b8c0a406e061d819819a932626b065ac1881aaf001d419be08f0a3066901901b01b41d35441cb37f5061d4183c7c1941e75066a1fb91d0c95e0bd001c81d019bd0a206c077a818b8061cd5074d019a7061d019003ef0639403ee3a0007ad4cc0063f419ab005c5aa800b9942b80b0400b8431002dd7a803e606cf403e506db403e437800f8c9b803e2070a003e132800f801d38002bee5d0424100eecadc006d88abc03b9369006d43b699601001b3e7f4006d96e001b10eda52804006ce9f9c01b27af0018e5060e8006cddab400638dfc000be768002f5ec400bc060c801ab0a97418040076add840062f19940076a0037210c1 0x100309f2018b300407af801418036e54a01004242356f0011e612dc00dd06b0037c1d00081d770080ab066ec1d8201d5993ce1c62fa)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
        exists_eq_left, v1931, v3021]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
