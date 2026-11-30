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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,false),(3021,false)],[(1931,false)],[(1144,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1127db87109040125cb871090400a6ba871090400bd0ca87680400bb0f809876580401200dc87480400fe0ca87480400fc0f20d987480400fa0f00c987480400f80ee0a98748040082d80082f400838800ac0e909876480400a909865380400ef0e509874380400a509864380400a309865280400838c00e80be098742804007e098632804007c09865180400839000e10b709874180400bf0b509874080400b309871080400e90a921080400e709821080400e50a621080400e309621080400e10c521080400bf0b521080400bd0a521080400bb095210804006900dba9104006700cba910405403ae614101300db98504044032e614100f7c02ea61c100f00cb97504007a00eb87504007800db87104007600cb87504007400cb87304007200cb87104006907000b987204006706e00b98700403402ea59c100b00ba9650400c02e6180100000003c1780261d90100400ba957040000005f0402ea55410170098754040140366100100300b98400406d1009874404064021d514100600c6541040100259504100000013c10076541040180261cd0100b00b8723040000001f040261c90101800843230405801d0c8410000002bc100b871304000000bf04021d0581009007421104034014c84c100b005321104024800432150401c600432130400c0148408100000023c1000007f0400000bc1 0x1edcb8790400f8fed86490401fdecb65490401351eadba9819040227feb8719040225fdb8719040223edb8719040221fcb87190401ffecb87190401fddcb87190401bcba964190401ebdb65419040139fec7219040137fdb7219040135edb7219040133ecb7219040131dcb721904012f1eddb872190401f8dba42190401f61aaba942190401f4ed842190401f2ec842190401f0db842190401eeba642190401ec0aab8642190401ea1af0bf76542190401eeec832190401eceb832190401eadb832190401e8cb832190401e60eeed732190401e40ecdc732190401e20eaeb732190401e00e8db732190401be0e6cb73219040085f401bb0e31a8b8732190401b9b9632190401b7b8632190401b50a476532190401b31b2dc432190401b11b0db432190401af1aecb432190401ad1acb9432190401ab1aad8432190401a91a8c8432190401a71a6b8432190400c28c03dd91410068c688297dd0c864100507f00e76450400c1f0039d5141005f45f01ff9d0c864100507900d76450400c1d8035d5141005dc5d81e75d0c864100507300c76450400c1c0031d5141005c45c01cf1d0c864100506d00b76450400c1a802dd5141005ac5a81b6dd0c864100206d005a059c199d90c86410030610985438040164163123654321904012fedb870904012ddcb870904012bfb87109040129eb87109040) (cond (Nat.blt j 3) 0x4022495cb74a04022232b65cb74a04033aa6c874a04033896c874a04033632565c874a0401fa2f2a96b74b0401f81fa2b2a86b74b0401f62eea95b74b0401f41f92aea85b74b0401f22fba65b74b0401f02f9865b74b0403282f765a874a0403262fc2f5659874a0401edb9d643a0401eb95d643a040176a5c873a0401e7a5c643a0402baa95b83b0402b8a96b73b0402b6a95b73b0402b4a96b43b0402b2a9b853a0402b0a9b653a0402aea9b843a0401b72aca9b643a04016295a873a0401b395a643a0402a6a96b72b0402a4a95b72b0402ba2f3439872a0402ec642db1b0402ea842c71b0402ee832c71b0402ec2eb432c71b0401a2864b71b0402e8932b71b0402e6632b71b0402e42e3432b71b040270a9b831a0402ba642981b0402a4649871a0402a22b4439871a0402a0629871a04027e529871a04027c2b0429871a04027a2b4329871a040268639841a04026f654871b0402a8166642871b0402ac632871b0402aa532871b0402a82a7432871b0402a6532641b0402a3432c70b04026f871b70b04026d871b10b040264649870a040262539870a040260429870a040130641870b040275178432710b04016dfeda98904016bfeca989040169edca9890401671fcedba9890401651faecba9890401631f8dcba9890401e8fedb979040233fedb879040231fecb87904022f 0x4c837279d2c100bfb6e79d2c100bf36a79d2c100beb7239d2c100be36e39d2c100bdb2e39d2c100bd371b9d2c100bcb6db9d2c100bc32db9d2c100bbb65b9d2c100bb325b9d2c100baae5b9d2c100ba0bf361b9d2c100b98beb21b9d2c100b90be2e1b9d2c100b8b7179d2c100b836d79d2c100afb2d79d2c100af0bcf6179d2c100ae8bc72179d2c100ae0bbee179d2c100ad8fc71979d2c100ad0fbed979d2c100ae323b5d28100af2e7b1d28100aeae3b1d28100afb73add28100af323add28100aeb1badd28100ab32e75d2c100aa8ebaea75d2c100aa32e35d2c100a9b2db5d2c100a92e9b5d2c100a8b25b5d2c100a82e5b5d2c1009f8ab321b5d2c1009f0aaae1b5d2c1009eb2d75d2c1009e32575d2c1009dae575d2c1009d0a972175d2c1009c8a8ee175d2c1009c0e971975d2c1009b8e8ed975d2c1009b0e861975d2c1009e21b72d281009bae371d281009b25b71d281009a89ca1b71d281009a29771d2810099a5771d28100990dcd9771d281009a3236dd2810099b1b6dd281009929b6dd2810098a5b6dd2810098098a1b6dd281008f8d9d976dd281008d8cd2ea71d2c1008d2e5b1d2c1008c88eae1b1d2c1008c2e971d2c1008b88e6e171d2c1008b0ceed971d2c1008a8ce61971d2c100cdd972e1281008b29b2dd281008aa5b2dd281008a08aa1b2dd2810089a972dd281)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x404a9a9feb8a04052ccb9ed8b0404a5ca9ed8b0404a3538ba9ed8b040526db9ec8b04047fda9ec8b04047d532ba9ec8b040479dc9eb8b040479da9eb8b040477ca9eb8b0404fab9edc8a040473a9edc8a040471a9edb8a04046f524ba9dc8b04046dca9db8b04046ba9dcb8a0403ecedbf76b0403eaecbf76b0403e8edaf76b0403e6ecaf76b0403e4dcaf76b0403e2ed9f76b0403e4dcbe76b0403e2dcae76b0403e0dc9e76b0403bedb9e76b0403bccb9e76b0403bada9e76b0403b84e6ba9e76b0403bccaed76a0403e6daeb76a0403e4caeb76a0404b9dae876a0403b4ca9d76b0403b24baba9d76b0403b6a9dc76a0403bacadb76a0403b8c9db76a0403b04b2ba9c76b0403b4a9cb76a0403a2dcae75b0403a0da9e75b0403a4cb9d75b0403a2ca9d75b0403a04a6ba9d75b0401e1cbd965a0401bfcad965a0403a04a0ba9c75b0403a4a9cb75a0401b9bac965a04047aa9b865a040368edcf74b040366edbf74b040364ecbf74b040362dcbf74b040360edaf74b04033eed9f74b04033cec9f74b04033aed8f74b040338ec8f74b040336dc8f74b040334eb8f74b040332db8f74b040330cb8f74b04032eed6f74b04032cec6f74b04032aeb6f74b040328db6f74b040326cb6f74b04032433ee86f74b04032233cd86f74b04032033ac86f74b0402fe338b86f74b040322dcbe74b040 0x58d50d03d963267402590d011637ff6dc424132e3f25677c258c82014b2412c0314c82014317618e813692217f2bfb6281013e1780cb4fd5443d0fdba5805890db8948d2fe3a400b98570402ea54410fdb95804c3b90fdb85804c00edb950478d3ec7ce96e50e813e01680ca53080404ef2f82d895090c0fdb86804394f8cbfd4e104a44b72a1c641095320805133b00c80eb865f12f23782f60ca9658042a594e013ae0a95328042fe56e10e811be013993a4bbc3f6dd201563edb710904dece9d0a530c964380448032a4ca0132f32d1bf1b90fdb65807276e1a812f15300ca86580594adc6c1cafdb8a055ac3f2a5601331012bd2f8bc0ef03fb5d20143f0fedb58043fb6e2010fedb98043fb6ea014213e52211290f532d0fa94380402a50c8100a9650042a590e010670cba4380432e9960122533b1b73fd221ba6d73b0432e5960100a64240402a509810a642080558c7d14bd2d8f98df0de0db8d88cf0ce002a4c8010a641080432e8ca01bad863a06eb610e81365ed84109042a58ca0133d30032e95010cba5180432e94a010fcba58054699028152a631a072ffb66810cb51080402d4850117cb5d962a0402ae0b80a9652806eb619681a5b942a0594a1c6c1521012d7727fa2c1012cfb27f62c1012bfb67f22c1012b7b67ee2c1012bea7fb6281012b6a7fb2281012aea7f72281) (cond (Nat.blt j 7) 0x489772bae2c12b000ed44c373ae1a815b201694edc40b900ca95204ea03f7256010be1ab00ed11e83f7296010d7a02d8ebc796a72e1a81692980576483f71d2015310b4382e94ca010fa532804294c820100fa954051b04c3b71c424126b3f50fdc43804ae036ab5a4feb7109044bc03a843642695c843a0437254a0117c13a0c96528047b49ec3f0d0cb8658051e005753a31002950d013aa3a836826820d126243ea54a011b33ff25a88a01398e81ac5aadaa57dc259442010065314040294c90100a542404e90e88d889883f719601183fc3ea596011ac0fdcba8048c7b72dc64165cb43a04fa40236edc87190597210e81422012e4dcd585594181d79f43f0a471084fd5100edb85048d0990ea01f002a4c8811ad1790a95438042a42a83901ccae02b13c43254ca01a6b843a041cc0298c9815bc3e91978978002d50901c5d962a049948dc036e54010fed9580403e24343e60bf00a95220432e54a01cad865a042c09e43294ca017c036353053130fc56b0d38f0745c49436e10e0106400b864104ccc7b41a85c41b51bd033d3ad5a357c00654110443363a00c95418056e3276d968106c00cf54accc47203fdf32f06606933906a241b91196985b4c3e50096424056b618adc6c1201ac32a54a0134ee08b16b717618a8100ce1498cb03fb726010fedca8043fb72e01066243fb71601 (cond (Nat.blt j 8) 0x13f1271179003b01edc682edbb5bac700cb7130421fd605cd4f4000dc87507f721c641fdc710905a8800e659456e47a66d5b92a213c0b552c6e70757394aa4e64b80dcb43805200edc8504ad3b721c2413270af00cb841044e4372e5601213b52c402e548816af0ec0ad0dcb528053dc1acbac6a6d7250e8144032e50412bf0db5308042806876fa1968116301a8da842c002d4c901b5c843a0696e10e810fecb5804372e96014f1012a12d02d040db865804795b13b2f92e71a743b0fa93280403f75f04235696385a4284c018002e191413b62f85b11b606918567b6790630a63f8286e8f0feca580697210e812e058bd0c2c790ae09a5cb43a051c403f25eb3fe2f41b20dc96580402e190c13b00fecb8804b944a01898c15f036a196016355cb0fe0dca9580471bf72dc6411bc00dcb84043f6a5601336bfb22812e901788ed88a04b806f44651214710dcb658041b4aaa572d0e8100f90fa178802a194010dca65804ae188d5bc3ed8a5ac0f9110ee4ae243fb2a6011f100eca8504b8037219601dcfeb8a041889d03e294adc6c1caeb65a0437294a01008b05ecb7109043cc052a3e43863ba228141b18f52e06d840fdca98048a6a72d9681441acef83c17f405b33e15273b52cedc0255090163900a9654059e0ee402550d011f41b200ca6500432994e010ca6528041854f02ed1ec30e8 0x12290b9632805de4af8280ae92e8d1a03a43aa12f0f41ea1402994c810e0660088d9ce04801a12d44e439c1a41f41a8cfc000a65220448c3dcaac04b800a65360402a54d810ca6328041a72bae1a8100eca6505cc0cdceec8b832d94a010643bcdcfeb6a0402e653a536562693a96a0e00a93240458c2b4372e4a01a9dcb6a05bf02a64ad506815a800a532604eadc981fc89802d9488101ae5cc99ed2b41c11a4188eb44ec1849b437214e010dc863805d0af1e1714e54b54dd4d437210e0144ee97a0d2402ea10c14bf65a843a0436a4ca010dba65806a7721a81a6b842a046f87e07b1bccdc87ec552011bee96e58a810f501289dacd98cf8189a012865ae10e81078605d76ffb2681011f91e82ed73360c6807982ae5b2d0e810a64ef011f1b814a832e10e010965328051d89e03a4600b7215053ac48c71f06f20095324052e02a02803fb256015727ae1a812f6011d51c43909cdbe06cdcb11bc3b2e1a015e86bd0b00ec43e4837194a010a607b1eaa6cb73a065698ca816ea019f17a91c18f9342c00dc8640437190e0122e1a400dc985041c59cc3fb21a014680fa0a976dec87109055ad4adbb0260c82010db9658056c4956d0dcb868041c50c90a81d437194e010fec6580468036590e015e63772631655b947395dc83a041b03f373faea81d9eb86a054f8062f0fecb98043fb2ea01)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x575805327206ad7b14dfa54b0780b984d94b85ed91cebbfb21c64145f894853fdb804f8037194810ec483fb596010ee4b5bae12811e6494c9422e4fa5ee16172e1750ca87380406a652c6fa4a00fed8680403b6e0414e6526060ac6e059c71330e37285ea0e117e22a678a5db83a06576e0e810feda58046fcadf67b21a810da9658043853dc05246f26f61b252016d0b77f33fc7a315eed3f8ae04a13813984c438060e31c6f36bb21a812094eb4e3166136223dcaec8b05789ca9c8805216ef1af16a0b47f03f97a00eb965805edd3e8ad04901dc6b1ec53b84b42f00372a4010be0feda98046db6bae1a8100dc9500436990e011754e71fb12e5bb1626fb6fd01afdb85ba13e86a04dc3fb1d2010bc4f506d37735fe8695ea9ea13a403b2dd0100cb764042c935f7259e046a60c3fae1a0113f2aa0a90fa4280a116e0a05b61701f6019bdb8d3d5bbd6d42b0316412222f0f94806e24f477b2321311b37f10d7c0216312122e0f83e44804f31f510bc406e013bc6eb84a0429005ec6ea63a0ae5b00f81f04fa004b02a432d94e011373f45ea6804ed4e9195dc02194d410cb8638047b82e594e0100cb843042a4b8d601ad93a15a15d849470ec1f11643a227c23f006532105cf2d7250a810bf00edcb704206b0ba5b901391eb4d90e8373fae68107b3b301abd8a15915c12f83fe5b210e81 0x17f51b61b4015bdfd8ac156295fd0f55b143d07e0a22291b83877b02a81771b159bf11c50c4fe40372e1815c787b2bee2c1a9c843a04685ab10a03b2a56013818395b70da532805fbc5dc6b86c00575201c4182e56f3d88d7dc3bd6acdcc1e01f053f54a100eb84505871a8003b2d08100cb723044fcfb81c1c19b2e95b27eb015c5cfdadd5b41b558c4b4182a56b0742c1d44c003699501108a0b9c036a54017e85651b0015b9cf1ce5ad01a95804a81827568217f17c03a16901c41d47f1353848fb8456a07212d1b70da652804894037195012e30717e55341ad015adce5cd94fdcf455f95ed0e55a107240f3eb06753d274178060915941b97cded07e49e061b2205f85ccfed4ac182ddae865a04695a642a0436950e0136a7e152e1e01a21a0014fd4ed59c1b87d4a17977c2746e825aad0f4bec6b85ac5e8652b1745270ec8658041a05b836990a015a100fec850419cda8993fa1c4241623014d844f6145a418630691f017f16bfecb71904c976bb2e2810630021ed17c13b1bc63f7ee2751262ff01ca5ae14f81947b05ed4e93e8a7e746063a7386b200fecb5057f43b2dd2010ecb858043c9fb1aa4488b2fb2ed2710feba680403fae90163953311ae86b48e515674c3faa56012e8a9ec86a053014d88e431146405354a92d4c5ed0c59fb14bc46b62380da653806a76e1a81) (cond (Nat.blt j 12) 0x14b50db9528046c46c822f83a23374602341e300207b66f0e836f7b507e43d67b4711b81b41b501781f26e58d00dca92041e59859b43987f16ed5ed994b3363330b9652804fa02b04e88b4bd1281ec90f1ac9ac0ed97d04b836e4ca0112b0a93208055dae7210e810609836d94a0112d0ecb928052846a44aa4ad906811af4b26760db532804c950428101fe5bed6d54a42ad5c56c498cb00edca5042b803729481481b4021c8541062b1ffd8c9981fec7bc18e3062f418bb060a48d08d48d88de97250a810e61b2a5d843a055d94b91a98e91c1bb05e06d0dc04b05d0b98036e94812f7621a5b842a044c91c119a976e0a81166b82c71b0407795ab281958958b58e42c88e47a053e333b3613a74692e44272ad2e52ff2ae0d9c51ddcb08ec6f8423f7fa62708c883801822060818d48bcbf4bccaf83ad9cc6bc90e81c4c468d9fc69407785aa06462c624251a002a50d012390b03394256373e12e22373a52ab66f1bca6c843a048f1fdd890aadca403b6a5412e147306443762700a942404cf11f088dd67a0be445f869c680782eb210e8100a95200436e8ca0162166b7f82b62f501dbd5d9c6246300a92301bf7fd0a50fc2b75b846420032a180100c8643055914f0db0db90a1ed469c5f1c854d0184fc0da0181ac97ca1b2d0e81229a9cb43a05efb6bb196811d7b48060fd6f6972d8e81 (cond (Nat.blt j 13) 0x407fc060943b71d20100dcb71056fd6f4dbc32990a014684622c062706c0618d8ac02ea140100b98500539d8b48e01a418667b23af061b019326a3952b71b04cf89a018790ed9528043b694a0195db43a06976d0e813302e9267cadb65a043b72a60101fd9fd1dbc188ba4c7a1597fd8dc9a818a22c788372e16016240618c183d7a93286e813b7f2e2814b5fcb7109048d4cd00060d5e060e9e982614ca014720ed8658056bd5e567aa852b71b06176d0e810ed85280407ea76560c5f5260061e0372dd20177662c00fedb5051f4f8d6d56c4b4a10eb8538043ae196017a21018fc7f939aed6a4beddf036d94e010ed6538056cc5017e113be4666a436f17f7d976d0e815b10ed652807b7f2da8101f897d0d6e21ac4626e4296a0032e11414770db863805de460e032c5a4edfcb9a043b65960157a96db43a07fb6dc641336063bd9e005ed183a443ffedfcbaa0405bf10690ebd79d2843b6a56011f1edafb8b04072e2762250a2060c59d819de54389625ff5da42060fc9b09b47a56b95992a06c0ea18b86b0bf9a6d8e92a87a87912815f0eb005e721ff1da018220662757542428418302246651434a91e357b4bd3ab37b00edcb304ee07a88847ccba87bc7d0006427322200edcb504be8ea0e903f118807b011fe1d909c59402f5107d6656712201e22a21695f942d6b71e02e73632e8 0x4f88193b67e0695f85bc3645be5484fe52607b3a600dca67059d52b57cceb081818ecdcb710907fb5c424108fe018fa2e267766912b22b4002e60ec6528047a91fd7c4accb00186967e061b02ddfe0036e10c14f737f66f3a6c9ed86a053f8c0edb74805fc4197f061df6e10424173a2317e61cde832a54e017fa66f2be0ec653804255042011aacaed86a05e80aabb3f6da81019d0dd91f9a8a572e0e810fd1fdecfdbaa040060f81836671060fc2a9fb0182033107576173f4bf4f1229064a19ac1a400000fc100edcb1056a40372e0c100dcb43058441cc032e18810edc86804807e5d7bd8d43b7196015f014184db0d63c0ca643804ab8abcdc9ead7c5fa8dd4e2cb8e57190a8136806385ca0efc1860061a028036a1ce0100182b060d1eb19981fd1490a09ccd36f2e20c96538058ac9997bdf98ba8ae41d818bc7253e33bc060f4066406595ad9b9846741e83663b82684263bbc9db43a04a062ea9724ca810018a507006589bac7a43258ca013a836c2af0edc9580562aacadb86a059f8a9018b73b5018c58f41d9cac7d418f46374234ab72d7a16394f3061c8990eedef81d41b83b699601181bddb0193d6ae6be1018b5062cd9f0b801cc8faa76d0e810edca5804d90ff0062d072064e818a26ab4ef635260071061b9ee8edc18741dadc1e0b063e4d27133d309d0e40bdb2b6e1681))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x6e372d2812e656c06c2ad22c57007000db941055a44901dd5b51fcecc036d904157806d06f56666a1ddf89e49183e14f03c06b55c8fd97f98d11fec710904f73b53d86dc43a0657710e81a5b863a04380dc9db019650019310ec85380419ed2746a8008653705189dd4401ba848d0f83d53f0dc872b253673465dc43a040060b81961064fdca0db43fc34fa2641403b720c10018b46e642042e6241c3b72e6010edcba8043b7216016756795611e40feba5807aff72681003e54b3fb71c64196dc43a05ca00062b418aa0f60648418ab6bd06d401854dd906189ff54fd8acdf402e15041066941b58897c17d97d0032e14013f92683380cb85380419713098819bb766261114a8d903090c419332636fa2ea16407c3293f45fa5f845201b22406562b01ae1df019cee93880063edadc18a5066e08fdac4cd18ac3fb2160111180184ee0bf1aa1bd10b4efc1927064bdba62b71b0657298a8123e01acc3b018fc3307e9066b419202e72b332242742a064aa97210a81a5cb82a056e6e0b5c6c14000e8061f5abdfd579ccb08f019785e33ed7c3b6e1a01494a14c072fd4383e84223b15ee060bc42ae09db818aa350959d019253330018272643217f9a5cb83a0406ab16becfdb9a04adc3b259601001875064b418736a8061d8385fb9838036dc4c100ba84704036e114100dba41053e0196d5b8 0x489d4807844956c297218a81eafdc8a059f80064a0a3fb67539cdc1976469103b2d96015aa00192420c67d7350e90bf4280b81dbf47d000649419682dcd0196d062e44d43a19f03b6e1601065c8fddea44d9196172d0e810edb658043b214a015e0ecfdb8a040063f5c99cc818ff3f266c0e2159d93c03aa5960172d0659818b243ecaedb8a04196b067ac2d818a62f036400feca40558c7e0186373d76f42f066a1fbcda8016772e061d02f82842c9a996a018a04ba07200edcb004600fedc50403fb2d012eb2ed06a22c16e2626e1ba5c73b0539018ab3af37e66c06685faaeb2196814a0064940063cc58418f6728067c42e01ec1b152fa2e126012b0ac5a24b46a0062c568028052ec06a0640656b853a0ea9438051850a938d995ae418a800dc8470569089c18a90666300655ae9710ec17e53790018ef066a5c904f41a0af48f16802d01dd69803f72c01067b01fd157913407e0a057767b6710a9061e41a247a53d9bc86bf2790b97ad56ffedc7090419018cfc9ed11a8b1ec27e0ea9328044d43b6a460173272e7741e14f1c6c10953108060c71c2c100192c1350ac219a12f03b6e9601067f0196406e07f5754a7064c0485594187c57b6270f81e32c03214d411e37647624b656685dc43a06e3710e810f9a5b832a0614b1c6c1065b40065e818e26f512e067d8193e066f82941a19) (cond (Nat.blt j 17) 0x5dfc6e09061ac4c01aa8067e019f63e04237754b818197b065dc1833065fc1835069edfb86a053f3fb6dc241137fedb109043b590e011ac1b37bf1601650111b3060a1ff10e4c81ec0dc90a8186a4a400cba52043b2e960107e4bc061a92f8de17c9488006588e064f018bd1b077717a0dcb848041a27065d018247f87f64357ac061981d81a871610b30edcb58054c418e75a76e16b7478063d84067b019ea3f93fa36b2b006c36cb5c863a04037210c17fd068e97b57a53fc6902c82b81a43ad7ac025dc86ad6911d418f34e65b67f406081ea0bb018347f04e942c06a1653e40eba528047893f57ac01a91ddc1fc9ff9e98ba90bc1860420fedc879054bc1d4d9cb8419e67ed08e94bad39938c00819601a75ba72a6220668d6e13a818ef3ff4721606ee0a00b07b8004064e8db000c193c00b854504076a065e819b11a3064d43e9d062b9d99bf9ab8197f52800edb84053063a9916716673b6e509642080401d080410c3e16cc1982a45a85f6dcb1c2c17b032a7a606e066fc59c5940739765064c03d43ac18bb61aa548d5771761065e818e64725876f91033418254653b9435773063907bc8b949d5e44b0dba97218e8125a98076373759bdc3b72e201068ac18eb0f26a652070187c49cd002590981066c819e20edb93805cf11b510ea865805ec5eb5095f1419b8066da56a18a811e8 (cond (Nat.blt j 18) 0x53bd3d818f50019be0a0066dc28c894d2cde50bc5c86069dc18ea103736095d8588fb0007f0a22419b630891fac19b9171069d83141937063a4196146873f4ed1787bd1704f4002848066d488dfa8b066e01f81a6d52846773e170069d7fb61c641b9ed86a043b6e1201064cc18e5064f4db419720edb958043fae5601b96d84b0418e04fe4ed43336f171003064f4de800c1ae3005062840101a290030689801d04041007d819c5b9500edc860426b01c00721f435c061a51e818ab741839060d41943654ca011ac4bf6305aa3a95fa0edb5280432d4ca01b5d943a04006d7b61ef20cf4e6305c183806191fb0c901a210b64e04750629818150b95328052e525efa9c865a06a7b6d681653871b058e07b5d843a05ece4ad4c6811c00661e87af1dab418a5401831060f5f94bf419fa1f40af64cd419a546e061fc1930060ec19e44b22e6060d6a7b6da81cb9d86b047e1bfc32e4ca01061a8afee7614e816e50edb928047cc074197b0602ca0609c18374c18751019be5f31a7064a90e92b58ed2b91900372e5415306f036a0ec952805484075e987060a018347bc0a621be93f6a7b61a814f901b7a432b0609818327ba0a465d843a0657610e81a9ed65a052940554063ec196e7a01b9284c4197c065e0183406680183606a0d3f8413a77e1461b11b87e416516a0018e5513063e8196d 0x40083311a801091c7840106532bb6da81003073064c00089a819210030e4407cc011e840109225004506d8011333f005402fd1e8010385fa000c2f4032e1901003068064b40088fc6dc0067c02f070640662890cc23e2280b04ad16206ad8fa419273ec1673a17a70eda938048b018382307be00223c5ed00324bbc00884660037fa00463100306adc00dee400dff13fc0081a30002065ec06419eb067902c186819e72324f943c7ef247f0290ef418fb22d094cd8ad8944d84ec06170678c1a222317f864317e06a8d000ed985048a168c71fa3bb46b771065a44e44cc4d1ea43b8be04d81a76063cc0517067a02b42a9fd96067908bd3d90e5fb14bc60a1063e08a818b81bb0659018e6063912d49f69b6e0e812e33ad06688298c820152e065c65b7212817a50ed96380488804419e3488a82a029537f1066fd3c50d11951c068818f77afa5cb84a06572e12811a61b61b11018bfc6db84a056c13e831904201)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
