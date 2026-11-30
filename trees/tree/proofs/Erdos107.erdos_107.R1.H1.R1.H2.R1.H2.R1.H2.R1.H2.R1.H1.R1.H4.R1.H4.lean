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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,false),(3021,false)],[(1931,false)],[(1144,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4032e614101f07f00ba98704006100db9750407c036e5c4101d00cb9750406c1dc02ea5dc1003f803ee1d41003f003ae1d41003e803ae1cc1003e0036e1d41003d8036e1cc1003d0036e1c41003c8032e1d41003c0032e1cc1003b8032e1c4101c00c9870040683a802e61c810027800828005839802e61c0101b00ba9670406402ea594100d00c9860040340325d90100b00a97640400a800c87640400a600c87600400a400b87600400a2100261d90100280000007c100987620400af00b87550400ad00b8753040000005f0402ea51c10019c03ee11410019403ae11410018c036e114100184036e10c101f00db84104074032e114101b00cb84304064032e104101c00fb7450406803add14101800db74504058036dd0c101400db74104048032dd14101000cb74304038032dd04100c00b974704006b00d874304006900c874304006706200b87450401080032c02dd504100189d00b874304006000a87430401802dd90410032400c600234064000003c1008764404058021d9041014008754104018025950c10040096541040000004f0401d9504100600b87350401002e1ccc10000002bc100b87230405402d0c8c10000002fc10087413040240310c54100900b42150403401cc844100b005321304024800432150401c6004321304010010c814100000023c1000007f0400000bc1 0x1fb4321904026d26ceb4321904026b26adb43219040269268cb43219040267266169ba43219040265264168b9432190402632621ebb84321904026126022f874321904023f23e1f5764321904023d23c1ff654321904007ffe765090402270fbba87409040236fe43209040234dc43209040075173ba98109040171ba971090401b7fb841090401b5eb841090401b3db841090401b1cb841090400e9ba841090401f31eeb87410904013b0ed97680401390dc97680401370fa97680401350ea97680401330da97680401310ca97680401ae0fd87680401ac0ed87680401aa0fc87680401a80ec87680401a60dc87680401a40ea87680401a20da87680401a00ca876804017e1200f9876804017c0fe0e9876804017a0fc0d987680401780fa0c987680401760f80a987680401740f609876580401720f409876380400f209875380400ed098653804016c0ee09876280400ec09875280400e709865280400e809873280400e309863280400e409873180400bf09865080400e009873080401a309821080401a1097210804017f0f6210804017d0d6210804017b0c621080401790a6210804017709621080401750c521080401730a52108040171095210804016f06521080400af00dba930400ad00cba930400ab00cba910402c03aea14100900cba8504006500eb98504006300db985040061) (cond (Nat.blt j 3) 0x6e9d9524100aef2ea54a41009f372e50641006e4adeea61064100c8bfadd064100c83f6dd064100bfbb6dd064100bf3f2dd064100bebb2dd064100be372dd064100aa6ea5d064100cd7b61d064100ccfb21d064100cc7721d064100cbccabee1d064100cb4ca3ae1d064100cacc9b6e1d064100ca4c932e1d064100c9c7eeea1d0641009deea590641009d6ea55064100ba0bf2e1d5064100bcf2995064100bc6e995064100bbf2595064100bb6e595064100baee195064100ba45aedd95064100bbbee1cc64100bb3ae1cc64100bab6e1cc64100786ea1cc64100b9bae1c864100b936e1c864100b8b2e1c8641006e6ea1c8641008d6ea548641006f6e9d4864100aeae1d48641004cf5d948641004c71d948641004bedd94864100b8fb710864100b87b6d0864100aff72d0864100af49afae10864100aec9a76e10864100312b00764210402b72ab2a6b8742190402b527d0ff76542190402b9edb32190402b71f7ba932190402b5ed732190402b3fb732190402b1eb732190402afdb732190402ad276b8732190402abba632190402a9b8632190402a70edb7632190402a5dc532190402a3d7532190402a1c75321904027fb75321904027d0e1765321904027b27afe43219040279278fd43219040277276ed43219040275274fc43219040273272ec43219040271270dc4321904026f26e 0x40436fdcb749040434edcb7490403e5eba97490403e3dba97490403e1cba974904046dfed874904046bfec8749040469fdc8749040467edc8749040465460feb874904046343efdb874904046143cedb874904043f43afcb874904043d438ecb874904043b436dcb8749040439fea8749040437eda8749040435dca8749040433327fba8749040431325eba874904042f323dba874904042d321cba87490403e7edcb6490403efedc86490403e4fedb5490403e2fecb5490403e0fdcb5490403beedcb549040371eba954904036fdba954904036dcba95490403beedc85490403bc26b369ba985490403bcedc75490403bafeb75490403b8fdb75490403b6edb75490403b4fcb75490403b2ecb75490403b0dcb75490403aeed975490403ac337ba975490403aaed875490403a8ec875490403a6dc875490403a43b8fb875490403a23b6eb875490403a03b4db8754904037e3b2cb8754904037c2a9ba875490403a7fed65490403a5edb65490403a3eca65490403a1dba654904037fcba654904037ddc9654904037b2f9ba96549040379ec86549040377dc86549040375fb86549040373eb86549040371db8654904036fcb8654904036d26dba8654904036b1eded765490403691ebdc765490403671e9fb765490403651e7eb765490403631e5db765490403611e3cb7654904033f1e1267)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100c86569d0a8100bfd969d0a8100bee56990a81013c19661ca8100be5965d0a8100bdd8e5d0a8100bd54e5d0a81014f2dd3706c1015ee1d3706c100faf2636c6c1015de1d36c6c1015c2e1f506c1015ff10b506c100f96a632c6c1014badd32c6c1015b61d32c6c1015f55f10cb2c6c101592e1f106c10149add3106c1015ddccb106c1012d6a5ed06c1010d6a1ed06c1014ea1d6d06c1012bea4ed06c1014da1ced06c1014d21cad06c100ed5d8ad06c10159e0cad06c101595ccad06c10158d4cad06c1014bd4aa1d2cc6c1014b54a21d2c86c1013fd952606c1014ed8ca606c1014e54ca606c1013e59525c6c1013dd952506c1011b14a61c681004a58a614681014bcca5d4681014b4ca610681013b59521c6c1014a54ca106c100dad949d06c101494dad8c9d06c10148d4c9d06c100db589d4c681013f90cb042c10139a1c6d02c100cfdd96c42c10139d38a1d2c42c1011fe10ac42c1013d10cac42c100cdd949d02c100cdd8c9d02c100cd58c9c42c100ab549d0c281008bd4dd0828100cb595cc828100cad95d042810138cca595c8428100c97f72a624100c8fb72a624100c84fffb6ea624100bfcff772ea624100befb726124100befb6a6124100be772a6124100bdcfd7eea6124100bd4fcfaea6124100bccfc76ea6124100bc4fbf2ea61241010ebfb6dd241010e3fb2dd241 0x1014dea636d2c101b8721f6d2c101afea1f6d2c101a929d76d2c101a8a5d76d2c101a821d76d2c101aaf1976d2c101aa69976d2c101a9e5976d2c101a961976d2c101a8d495d976d2c101a869975d2c1013ee6372d281019a2df72d28101a9e1f72d281019e59772d281013dea632d2c101a86a1f2d2c10199a9d72d2c1019925d72d2c10198a1d72d2c1019b69972d2c1019ae5972d2c1019a61972d2c10199d3a5d972d2c101996997212c101786ea790ec1019a2e1f90ec101385d9790ec101992e1f50ec1012f5d9750ec1010c65f690e81010be1f690e81010b65b690e81010ae57690e81010a597690e81010ad97610e81012bdd972cec1016a6ea710ec1012a6a6310ec1018bae1f10ec10129dd9710ec100fee5b290e8100fe61b290e8100fde57290e8100fd597290e8100fde9b210e8100fd65b210e8100fce97210e8100fc597210e8100fc6a71d0e8100fbe571d0e81011bd5b6a62d0ec1015aea5ed0ec1013aea1ed0ec10159ea5ad0ec10139ea1ad0ec10158ea56d0ec10138ea16d0ec1017a21d6d0ec101185d96d0ec100ee65aa10e8100ede56a10e8100ed596a10e81014b99661ce8100ec596610e8100ec5965d0e81010cdd9750ac1010bea6310ac100cbe971d0a8100cb6571d0a81010a549ea62d0ac101496a5ed0ac10148ea5ad0ac101486a56d0ac10108dd96d0ac1) (cond (Nat.blt j 7) 0x5daeea7b62c1019af6a7b22c10199f727ae2c101c976e7ae2c1019976a7ae2c10198f2a7ae2c101986a7b72281018f727b6e281018f6a7b6e281018df67b2e281018e6a7b2e281018d727b6a281018c767b2a281018cf2a7722c1018c5cbeea7722c1018bf2a76e2c1018b6a772e28101e83b7e1da8101c9eea79dac1011a767a9da8101deb6ba1da8101c86ea75dac10118f2769da8101dd32b61da8101dcb2761da8101dc2a761da8101bdeea71dac101db2a721da8101bceea75d6c1017bf663f92c101cf36dff92c101ceb2dff92c101de761ff92c101ddddcae1ff92c101cd3adff52c101ccb2dff52c101dc5db2e1ff52c101cbbadff12c101cb36dff12c101dadd9ae1ff12c101da7a1fed2c101d9f61fed2c101d9721fed2c101d8ea1fed2c101ca21d7ed2c101ccd97fb5281016a663fb128101cbd97fb1281016af263b52c1016aea63b52c101bd32dfb52c101ccf21fb52c101cc5cb2e1fb52c101bd721bb52c1015f7663b12c1015fea63b12c101ba36dfb12c101c9f61fb12c101c95c82e1fb12c101c8ea1fb12c1015c7663ad2c101bff61fad2c101bf721fad2c101bedbdae1fad2c101be6a1fad2c101afa9d7ad2c101af21d7ad2c101b9e197ad2c101596a63712c101bbdbaae1f712c101bb6a1f712c101aca1d7712c101af6997712c101aee197712c1014df2636d2c1 (cond (Nat.blt j 8) 0x1103f6dd6010fdb76805990472a313f0e6fa015c5384ef4efe1add4e81734017e4bf5d9d9d4ae58e4ddc258c82012cc9504281011a803f6e1016e56e34e50975328042594ca01070875d43b05481c983f2a5a01752b41b072bf6e281edb410905bb15f2a1f50ec106b72500700edb450591f101dc03fb6d2014d2554060a5fe59954bd5cd3951bcffceadbdc32a1d6010fa875804eac19da3d8dc03b5d14100ed845045a44eea3fb5281cbfed4a051071cafed8a043fae1a010f65328053e0ad0ac1bd83ea596010fca658056daa72dda81a6cb43a05cc03f2a560195a632a0400fedb88055892d1b98df03fb6de017730fedba8043fb6e6011803b61d410fed768041bc8843fae9a010a65328052e401fc6ec061a95f1ba14e92b1af8dd0dc8f993b97882d8035d4d411438c718a24a8cafcb31c94d399ac05384aa6bc3723703e477012e0e8cbfed7a057f57e53ac7e75d790ec10b26e86e40e00a963280418655bd0a9532806e5b50ec1dc8721906e575cec10cb96580432e54a012792b5065320805be8c9d04281529841a058f8052b3636bb0fcb868043f2dda01b86d43b043f97b806a3ec9fd8b04067fed9fb8b04067fdc9fb8b04067dec9fa8b04067bc9fed8a04067ba9fed8a040679a9fec8a040677a9fdc8a040673c9feb8a040673a9feb8a04066fc9fdb8a04066fca9ed8b04066d 0x10aa0b0014fddbda84e8df95bf4026194015ae5ac0b000ca9640431330bf54c07b07477d0fc652805fd18b15f8cf057b27ac7b66e60af0fb0b10fc0018316255776677b17ab3ad4617f30ca652807add48641c6db75a055a65b43b04db43a12b40583fb71a012672754ca6f170500c965304da83f194e014003f259011285fc56e4387a20032a596013320c49818265fa5b6434603258ca01013500258c88155abc0060d9bd16e08f818a8061e003ae9141cafeb7a044832bfae28100feba405b7680fea768069ffad2815f623e2260fa7538050ada0c6532805833a16e2805af0fedca8043fb726010fca7680403f2a5010fca938042981c329f6d2c166f56d3690fc9328043f2596017b1c9db43a045a3276dda816376b57711f123f1405a46ba4624ae06651ca83f69da010628c1b9aa4d061d4822d23575e6b372d767c8feb4a047b9a803fb61a0123b76d6337ab00953240440fca438041ec032a104132201ae43f6d0e016ac061b81932bf6de8172f0ca74380489b69fad2c10feda880404eb4351d28506a962d199de196d0ec12f629d8912f25a20fda85804fb4fadd95dfea1b50ec13300ca8658041bdb013998a10c003f6e90147b283f6e1601736562865b42b0578c3f6a1a0177a182614ca0144280ea85d43b054c06495e147200ca8528055852b41b05ce1307e011cc3f6e1a01)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x45dc25cc4201060c3b61cc64112b13613001a919d04bcfb04d42c59db1b61d68100196f7e26f43f6060e1dc0ec1791cd87103f801d504c16a56710ca9538050a0020700c6536041ddce1ff97c1789fb84bc04b142366d01ec04852c91a9ff17b9191fb18a5d468112c060dd6ff1b61ca8100318c82010973208071b61ce8172201d8d4ec1d837317f70c96538041842b1a903b8076d7f73a50f33af0ab0a90c96438041d05c19d001d8c8414a56fd7a5663326410a071761ce810c532080407ad00fedb4054b86814c803fb6d81063e403b6dcc16325a21f47386bc47e062fdca0ef9fd9fa9206080df92801968feb721905fcc1969141a83a4decefc1ac3901829584e580ee7f10b3862b41b051e8182e060a8f8317618a810ffd86e43b043dc05757330b537d7ef52b5e53a93e70e70ca9628041c44cc182c3b1b6e56811330e8853b41b042d654ad06c10b30ca9528043c4ddb61790ec1629531a071b614a817f9015b03fb72e0152706a06b0fedc880560e35201a677a0732818e86225721e47286ac062bdbe0eb9eeb6df90ec17ef46f064dff6dc86410a87e2064e0dc045b837c3ba0ba065127060831b6e1681127b85e43b042ede0a90a8011a5f84da560b53675f276e1a81b86e43b06196dcec17ba07c46469fe03a8ea800604f717d06134c6ff0d244d8c03258d0106866236c 0x1edcb419046bc2a5942011fe56e5ba4e895c872a040061c1fc8037261415752295b7065cc18fd6f16637e36ad52b061dc4bd4b42983e419ee429edc95490419d0b0656e0fdca68043f729601a6c875a046d50e5e6549559c18b772fa5c872a0402236eb63d061c549c196d7bd76756f060c43c82c8ffd0dd96610a811bf062e14a5d06811e0edc974905fe8325cca011bd0018707e60fedc580439c3ec3e82c56dc3fb2e2010af07f5b0236060a81f9733a0f80c1e9df13f81b9dd8489ff980790fc9638059a5bac79c1d81e9aede941f01ec05ae23435e900194c841061a403194d0100c652404cec1b818a1121081c898cccdadc18654fb0018246266640a11418640c9753805ba725f6d2c113e629741a05fd404f6532710b05fcdf9c4ed38407be630532740b04183d00bf96888a03a50882f41a819bf7a873c0c325942010bd52f3f90c56bb060ac02382342e216b060a819a13220fe0ff00fdf25b6cec1ca8db4b043b432594a01060986d13a1be0af81878c5d872a0407f45f613c7a27763e2060066a58d04d832a58e010705d21323ed4022891a201e81fc97d04c4fb018383e000c9651042f83254ca013f43e673c071659732a0418770c65208054a5cc681527410a051e04c405bb066ec18317790fb3e313376dc65d43b0480a3c6da85a040194c901061c04ac4b4010c40c1) (cond (Nat.blt j 12) 0x16fd310c41f0a207f42061a41fd2e45dc6e8e1740658d6bc02419f8181e8e47a4ec063b03f71960106584ea56b773aa1a8106489ca005f100ca962052a91c01864dcaeb4b0400c18321002594d0101dd1db818e41805a75a91ee063cc2d9afc18e3140068ddbc81862078edcb4290528c64e74e95a5064c419371ec5615a3cadb76a0459c5a87c16982cc18f006381af372bae2c1001a330a3219d01dd822a0632c182a142a594e013fd07300b7413055896825b2d4e81233001826063b17f18d8bbaa72e1a811ff6297791e306300dcb4304fe8006b0fdcb78046f5c8005f706b1fb535019681e41b419461e461d894f03f72e201edcb319050c0187b71d0641067fd1acb948a802a59501019bc6bc1d01a091fb1326bf3ef0fda96804182e408802dc2d94ca0106495acc65c985afc187726d67f0feda68046ec036e9801a6db75a051d1ad818e00fdcba8046f1f001843f725a013e70609c196100dcb86058d17d80372e041edcb40904197e96c875a065b2e1681853b40b05046b6630c75308040475965c43b04be1fd000fdca980403f729011ab2018f153d062cc2a594a01096520804ab4014c80815e80fdc86804ee619710ec17f6060a91880372d14117c2401a434516147411fd1fc0ee371fad2c10fdc768040283f72560143c95cb43a050d45d83f6a560100fdcb406a76dda81 0x437214a01dafec8a0721790ec1019dd2f57e436a4ca0101bec481e8ca38c065ad8842bdd8459019b32ba3e9062c5ac419e123b5ff065dc1a79069b4ce5ad52fee1b10ec14c3fb2e6010fecba804197200db86006a76e16816702b62222afed8410906e5710ec12b50db95280406c9fc372dda0132b067d5a840068d5cb9be09ec00610835f5064fc1a3472d6f727a01ee9e989e406ed22d0f27d20b20e90ea2c2f829c2cc19eb5f11c28091b00af27f2703a90628c300edc85059f1c803a804039c2d4c95cf49e0bada85bcc2829b2dd681a6db85a059aee1710ec107600c0ac0699418a576f33b26d4e96776691bb3212bb07f2740fa932804ed1298187c002b09a42f179cad4ae58a4197b675ed87219042f00064ac18ad066c41a6300d97470403b725410bb62f2e300ed945059c1ea9bf19c8187206790cd02f81930066c02a590e015e5269edc9649049c19d13d03e47903d1780ae18881972177a5cb72a04006799af01a3a061e8036e904100edca505889700eda45041977063a4186b1403b72d4163a66e6e07fa1ee153f0cc96f8193e061987e05c45c032ba66a173174c9db85a05c9c3e02dd2f404d7f819740fdcb98058dc32dd4e015ba06e0a5365b2dd68195cb72a0419e2222065a2996dcec143d5b3dcae76b045dc00b40a80690a0659ec032e58014419bc5f61c032a5481)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x403b729c1eda954904dfdba4cc9cacce930a756e5790ec1dcfeb9a040776066f81af417b7fe0a5062e1df82a429c19e667c2b667a067c8193406ba02a01b247261700666f800dcb770771ff92c1064888b01b626832dcc6010cb732806172dce810fec868041b6c07100edc8007b21c8641edb721905232596cb73a0550fec968055fd6f4bf4ca81a230a2a6dc85a04ca83fb29a010fe0752be2ac12a77216816b832132995cb73a0430019300a806cb419741837254a010da95280727ae1681eca954905ce9bd05400066ac58cc898dfb2a5d24100a9843057d4372a5a01edca84904197d0019a4660066e21b2dce8134037219011347aa2e053ca9dc86a04372596012a822c75972dce8126e4bf0dc6528058e019ec57e0a50dca958043fb25601dcfebaa0727ae1a816e4004d9ee4180ffc18e76e7067dc1aaf061cd9ec19018819a1637063bd8d419ad53524a8436e596014f614e8996ea36e2499c19a80dc86580436a19601630067915d84849a903a8c86e43b0418bb00b9036a59601b96c43b04da126e401ca44b9ec583f7062fc1aa70639c7b1de4353d2604ed0dcb86804072712c7af58fd418bd67106a9418e5698065dd8b499d4bd8ac19a352b069e41a251702e6066fcd0ba00da96404988036a180137f062cc4231d87e43b04197e2e4409e4826734372e16016bd0036a14a01 0x46d93cd1fd3af73fa1a81202ef723ad2c15e5001a66325066a8a4e6066b95c019a8fb8653904186bed8fb4b056a0a42cedfa86a07b7f21a814a047e47c068a03721d60143d00da84307b73ee2c10edca98057e10c8ab40068f419a352b52d0669559c197f0618c19f900ed86404bc01b705344740ed652807b5fed2c1000003f055ec3b721a01edafb4b053d560eda868050c868d3d819fe1f85f02a5caed76a0403729941513f3b3f61a810ec65280400a45f73ee1a81066a90e0006baf27b6de813e206ad36e194e410a447b0659d59453fdc9ed86a04d85cf803780cb86580619750ec1001f9dd8fc819f0065fb72bfa2c100fe8750400bf1b206cac1aab060d4380196b6b1068a56c42f819fd6b30bc063bd806b941ab106abc03721c8100cb8660438003f72141428064e098829d806e9839cd06ae9fe8ff96b0be83fb2a6010d96328054d01c89c8f3eada9e76b0456a9068f57bc036a54810720fed958041cdcdc49f67ae1a812be2bb0019fb0cb6528041b49a4ae6d9790ec1caeb86a0773fada8173101df8196806a88d73406990193c067b9a90af9699a881af00e033606d9535025b25f033033d068d85f0cf84582a8bcc19ac79b75691dd81846fc1b05e5cc191202e12e0001981b8dfee5b90ec172e180065942f41b62069fca067ada859f45896bccb4ce85e4ced30a7) (cond (Nat.blt j 16) 0x1071998a60c6815fe2b50673b5fdb410907fb6d024172a831b40b0549cc42810299710ec13340edca68041b7942100a96520402594c4167d66d7bf7b92f80edba68041a76fedb4190598dc84aa4006806e801bbe0790d880288006706dfc1abd67722a06dcc432a32d1b3067fc1fc19b953bedfb76a059761ce8107f001a28401919d089c7a01ec1ae20074302041ab900cb864042f43b2e1a0106de41ab5cadb86a052a06f5fc1f9819b61c49828c40acb65d43b047ecfdb6a042c80fed43090419e84fe4be0b9ecfb86a042bc07b44f80ae067a32bb61a810a5017e83b72e2010edcba8057d92919987e40541b6d07116112a06edffb71d24134806e65dc73a04465dc43a057cbfb71064106a9dafc00679019e0534edbfc4b043b6e1a01001bbb18036d904130485f801b6406a80186c2bb5bf12c100d86530419ba06325ec0606c90036dd901001bb6201b6013406ea019e40fd7bc00db64505976d0e810db652805fedfb86a07b7f2da814abb65c43b0419b2001a75334066f419bb066e4423863356152f4f35690edc968043fb65a016c0069c8cc419ba57c066d95e878564f246846a343fb6a6012f90c1a37da8eb4b058a8610846c4f20019b3066dc1a6f061d53d55b45b8372a1a010e11705e4001ba7069b419b14f900eb6450419b4576066b8aec36994a01dcaeb6b050e36bb21a81 (cond (Nat.blt j 17) 0x41b35303062211dca981e5bd41b8a85b9436e58a0110000fedc404b84006c945f5aec1afb0729dadc1b7317f060a45f89d58bff72d0641189dd0b5dd81a68664089c49bd3801ae81776b82fe001801841b6706e06a06d002f01bf406ed82d02e056c1a6406fa019285286ba3a22f30e042337f0e6526524daeb86a04edc19a15a966127b069b41aa967b0ba00fec45046bc8f84bb72ff92c10fd7c00b806fc1706db02915061c01b7c07747707200cb760043b71da0128183c06f06ec01a6c580372dc410699420673785d8653f41b3f0ec750dc006bf91061b01b8806d069a9ac01aee75ae81b266ac060e81c7c06de1ff02802d02bea36d0e810ed00d652404359482010ae06cdc19b1062fb8310905d62a831a05b0cba6280593742713712324f60e500a0619419c1abd63d0c1a670698c3943ac9c03b6a5a016be5bc0080618c1942ad1a81b6f077281b3f24c00fcb430597ed0e810fb4308041e403f6d0c1343d94820100f65240573e60e806ca4da0762f341a48a400700a407d06d075001aed31aa41af506f0a30065327041b3606d98189185c00fcb47061f6d0e81068c123630ea652804029949010a65208041b277b5148842d1e627068a418438003b2994165cb43a043bfb2ff52c1001ae30718401d94c4167e06ba99c01e08ec03aa59016a9965b43b054c819240cb9628041a23 0x1071a01b3c27e08b8c6fdcc99c000687c4941b3906aec1c7f06adc3fc1c3722a062c524a112312712472d0019de0fe070d81b720c1aba06ad99f01c761abdceb76a057cc7901b336ef12b001948a890fc070d1c227062b8d0f806a903dc1b0b842070a0f3e21201260625ea06ab83ed7062c87c4a80a845c028858000708c80f60fd6528041e52b8af65b6d0e8172972b0a400fd964041ce2079061b95b002e5cdc1547f01aa1cb9e43b04372e5a01001b3e0f4741c2c507fc18a6143c063fc06ed81cc1f41aae6fa06d9885e006a983cc41643c18aa1e9092a0adc2a9c91c981fcac9bd935800f3701c2b4c7f818a5103bc714fed6fc1aa50f20ce062a47a08841aad07206ffdbc49dcee50e859ced81e04dc1e719790ec1681ae0003c5a070a511fc0628c036e19010ec10036e18813f75bb06a843b81aa9581a791e86ff2b206feea76e1a813b40f20f8506061f05001b3707606a9dbcc1b3f58d0ed06c06f9c1bb51834a12b00a36fd6ff07896d875a05bb8b0ee5b2069f8aadab0e1e1003ac1c2306f9438c39d406fdd4dcec43bc3d51061e56e403fb2d41069f36bb2da810e8003a01c2006f883803901af606a881c36441a701f6d8fec4a041a790e60fecb6804187c1bb00dcb7304306cedbd4aa0aa41bf15312692aa3ab0e91390efdaeb76a044a01a381aa001b2d06ef41bab06c6e9))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x52acdc81b7d1459c990c18196b7d308806095ffd826f501935540067a81bae44372d0e01a9cb43a05ae9ae0c85106dd932c03305ab4a56790075a0065998f0407526c241b74065c1ad803b2a1411b1ecb4109052f9fe00064ed20787f7001ceb6419a60096524041be5152941bad066bd3811f41a35066b419b10792b007194ae81b39068952841b734a006adc1ab306ad4ca9613ddaecb8a0419f02644ba32a2f96b66b20dc86380458773fae2810730679800739819a14a10752ac071841c6d2600639c1a04e4326308ad81b35067fc19fb22a07b07845abc1a2b491f41aaf47c0019bc073b41c600668128020ce801834060d91ec1ba047c065c0196c2292b84b207a1a81d0065e050019bb0dca76804d06df81a24065b8196a0f22274b007806480e2c18324790da6328051e440dca62805aaa9b2d4e8125fc4062a741a0698ad06c1dcb410907fad0424167e43a0da7538040072e4aa41b28fecb419051bda851b8406a840060a01aac06c9819f0067b03981b018a00da6538048e019fb0dca638051b01a7e46b001933067841b6f060940122070e81ac1888b418b451342a0fe143081c2e5583e81265ee12c06ad01a048418b0699001b6b0aa09c9c1b73381c7b06a121070e41848b018b306f8c2812d4b9090b77317330ac1237230605e706accb81b8418c7d8006906006af01ab8126 0x5a06f883b618a016b986dc53a07fb710241532c40b040067a41c6b067ac1be90679c1cee178066dd4bc790932a067841925066bc1be1681848840067a01c6a067a81be80679821770a272406f817f078d7d1b984e93f418192200019e71e706bfcb410904032d04c147b710424106ee1ac00074e0706fcc19e306fec1a210a6067cd3cc1847981cb332806e9d3bd3b81b2506c8491021712b327c068f4183306c8cf17755acc0074dd1067901be2067807881a605281bd00dca87041a6706ee4c891068dd2647e40067881be0066f832994e010eca63805b80f13a001be90a0067b53b5b0096532041cac06fd018a206c981b2206c901ba0069a81a68193a139c1afa0eda63805446208406bec9d0c8c5806ec6d80069a0fac36a54e014ff5b7068dc006f9002dd954106994586db75a04bdc8edfcb8a041a2f0dcb7580491b41af001d28069841c350698c1bb3068fc02dd0541073c81c70fedb719041a272c18fbcaedb8a043b618e0186dc75a0403b71d4113c068aea72dd68186cb75a0478c3b218e01ecfdb8a040068e01ba4068d0bfdac819fefed741907abf6e281a6ed75a043fa98e0100206ecc1869068cc1a2b06e8430019a4065f01ba0edafb8b040066c0c06fc018d2c1d881c7006ee019be0a42bb16b4019bc066e819b8069813ad2a0b0619018664ab43406ec036dd4e01) (cond (Nat.blt j 21) 0x69b21ca81a6c852a0460b200fdb45041ba60f21750ec1068b54d41c65426008d4c067a0197486cb53a04ca818b9566562071a5ff40067c81c2e0ea852805091fe54c40077c019ac0ea1370ee43a00ecb84050e81c27087070ac1a317ef070fc1c69063d56bd6b800689b721cc641070f41c67063cd6b56b00076843bcdc084b007784dc41abc06ae81ab806ad81c281ba5f419da9dc84ccdd46a17e83faa5a0100feca407abf72281fec8419041aae070800075f01b3506abd6bc1ab51b5076f01a7906acc1beb36c0ea36b16d16f579145d485335f52868cdc1cadd9c3b658e011eb062d0a0619018f8200076881da006ccc3a01c3d4350085413041ae406b881ae006ae818e2062e018b006af01ab206ac01a762bd1bb1e9070d01a7406ee85b15d802994d010618432e58e0100871030401508081fedb10904fc418f10a63208058e610a81001d79070d01cec07d090b01abc06ad81aaa06aa0ad4d9128c7f06847dc0070cc1a390be068ad4ac1f01e47f829c1c6b7bd073adf070ac19fd067e41bfb6418bf070dd49949cc00ca86005c0ca632804032a59411521701f9067c01bf0085a94b41c01a48c000698c3b69da016f06f80ca75380444b90ad001c8187a0ad0eca628043b698a01063a6db53a0419a1001d63067c01cf5241870207c0aa41d0b810e4032d5041066e7fb715241 0x106094db81cbb36f6216220718400729819f806fe02d88d01824063b9d4b106c1072e41935a9dc75a05ccb102c15f695dc73a043b654a0100ed98507b7f2e6810678ee571cec1074d8d981d24003d46c19d41b25069dc193d0729c01392645e833167406c901a76064f01ca6004e01e8ee41ced06a064e57b452631bb1bc5e73301e30738c193b072941a75069cc1a6f06db488d98d7f41a25070ece11de5dc520a9752805192a5f6d2c1001a22069b17e81d751ee1e5063e018ea30006fec1a31076066373077e04d01ca9073a47074b41d2b069bc1aab066ec1ca7072858bf6dd48641064d8d9d5c17bc1e340c19ec4c7d2e1750ec16f11f8001a6c071f8193473606f987f03b72e6011fc7f10669c1a79068a41ca75be5e65ed066fcce81c2b073c43ae54a015ed001ca30c7e403b72d0106a988840068a5e9c1b9e064b57841ce106794ec8c2c19f9066947946f16840372d4c116856b06ee8cfd5ec1c7e069881832063817c02063b95a15dd2dc1a3a064c01c34072d98c92500070b65f6d4e8196db53a043ec3b658a0100a6324041981cb1479063ec1a35851b40b042a5cca01327510a040067fc19bba6cb85a05df0e9c1b62073901a66064881c7a1210633a27fa072d83b6e0e0162b0edb968041c28483aa58a01068b5fe4183f481ca13018b953e962b41b0418bc072a0260c8201)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x11aa4f666ca7cb43a0429cc4201074901bb2007901a3b075b41f83070e403f6114123366e47a140c95d43b06e5750ec10ec952807b3f6e681001c6c071b8f901e691a54262e2066981cfa074e81df07b6310adf9818242e31daf88e970608002d50c01070ec89c8a18cc2fc1deb22f074bc19a70e46696af073c54cac42c1072981f41bb80e27bc4b0629841a072136c6c106ba97c84b040072b14b41a91f80078c01e7b071941c3f17e420071fc1b6b06d9c1b634e5072ec1cb90653108044e8e2ba06ce0d3bc1f30af079848c9ad81caa0ca9438043b2a5a0106ce04a48d2a576d2c14e8063bc0254c4c1635142e2a4f6c6c1a94db1b046329410a0400668819a6329740a06a76d0e810ca9328040171075f81abe0b33ea070b03b01dec06dc01b685f45352a93ef001b3506cf41cab12d17007395aacd987981b6d06af43acfa400b160ab0206cf01b3a06cd01caa6aa12c1e5017081aab0c1ce1001a6a0af58aa945aa061c85b58a5512e073881d22074b01b5aa0d8c78c1ae00c4a81ca836a061a96b41ce40e562a001c3316c0ae2a94d8a0eac1e30073841d21068841ae50c1c771e2edfcbaa041a64067c0c951a802a712b077bc8e0876f76da95dc4b041d2c5ff181c6c108ee5f6d0e8195db43a04a466625481c6406462400182795dc43a041cbc2188988c1c620019f962925bb41bf5 0x1078e1ad81cf4191c899c186e1ad1ac1ae330edafb7b041d636ac0d653280436a10e01061f41c21060f4cacbc32769d6817fc52b062882c13b1aad3e41cec4ee6aa001ca3078cc1ca7072a47b01b391b5639075e469c19ef074e418650609c1d2373d32332473513316b001b87ac206ce04b5ce18e01ca60609819ee074e00072c5c94c9c1b41d7f42907ab81981e39072941f0032a580127e2eb601bcd063b01ae0102069e8554df000728c7a01d7d6f11760edb85805bc8de81d240fa4c1b26063901aa2074d01d3e067a9a8c3cda9189c9d80072849fc7001ae20681e5075e81dbe06c801a6c074c819e86226a1523c95ed4b0727b61681071c8186e0b2074e832e14a0167f852d41b04b001ced06bbc1aad068e6a76dd68162f074c818e6065d18ac19b6066881baa76d4e81001e6a071e01cea062e01aec1bd075c94ad5ac025d4c814bb066bd3f419bf068fd9e0736f10e065b4197567a074cdddd9e4197d18193b6e5068d49b2a76dce81067901a8ca5c4281009c8036d04c16e106ef41d2f675072cffb504241675772001c71ecfdbaa041a66089909b99c858c1d2c073c818b2001e61073ec19a7181967672073c4dcffb2a1241001b3b078fc1eaf064546c81d270759dbaf72a55241068801daa06bb01a6206ca01a38073f89c9aa819b40eca76804d959b1998566e00b8413041caa) (cond (Nat.blt j 25) 0x1075e45b81a2f0f4669143462073841cbf060dc03b211414bd728001cf10c1e7b0739c5b11a41eee22a06fd41b67075dc1a2d6e6409ac1e2706ec50d81abd06b8c3c92ac1dbf43f96db85a052eccb1cb077f8001cef079e41ce516a46707bb08a01bf306d941d75068adb90e269078941baf43406aec1dbd074cccb4036a588106488ca85d95ec4b05fb4b064a4f81495b9365fb12c107488365cca016e1001b20077981bee06d801d70068999801aba072d818e4439075e836e14a016bf073fc33a7069bf6bb2e6816b76bf42b42c001cfd072cc1beb06cf41d6d0688c1e71072f41ab7077fd0850981aa9fec41090419aa852c41b0419f1d9ec85a04edc3654ca01063fc0073881ba41fb075c01b76076c04079b01dfa06f981b3806ad01cb8075b81d6813d0ad0b0067f90e838c0329d80113e2663386b607af803721c414b106a803a5bd00072fc1ea5074fc7e01dad07b381daf204e82a90dc9b9007af06d06cc03b6e901075a9acc1a7010cd0be452b0069667c9db75a054d018f93b0067a5ad019a93b5074c7fb6a1241001af110a13626a1af631063e47d066b0076cc2a81dc1d69076a4fa8fbc186306d9c6c41d2f3f1063c58d01d6b16c6b1001cb61ae073f818ee0608b2576d2c1530063d4eb13c5ac13f93cdabc1ce9073c46bc5001cb41c1d07c41da6072b81cac072a01e68 (cond (Nat.blt j 26) 0x1001f670707de94f249a8a7266b72ab4b006bf41e2d06ba45077fc707acc1e3d06e8c1af90748c1dbd2a262f3bb4790ac4b54fe7203fd4fc06adc45390dca01d635b17270ee0778401d4c4c1071b004734213ef72f3ee7e5074dc007bd01b4aa003b72cc127e4754ac06be41e29077ed4e4abc2e01cf1724c95e43b051c0ff8facfb00241a8a95977f06b8c1df976376700dca97053d418a2141cfe062f91dc196a536076d9acc007bd0a8d3901c294bc535765062f53d04002076b81a64073a01c284714f57644f3001ef22a14a606ccc1ea0070cc1b7f06de51b888c1d7d73f7634bf075953c803729881062e94c93e53841a22067d01a6023297cb53a05bcc5f84e53841de900dc962046360068c96c01b6a139684ec0076941889f517774a223c00a7651057fcafdba85d81de6141da8070b81b744691fe73a4bc5fc075802062e018b210634c074f0007bb01b73739079e81b2d52d4f44bc067f419ef068ec29d442016ee1354bc068b837258a01001ca207ba41da0073f0af05d48dc5c9b99d27831dc81ab6068e81cbe07ca52e478c1bfe4674b11be07906f994a9cd9081ae81d3c4b8062d037258e01182a5d0e01974cb1b07b72c424100b7103041a61561173172016894fc5c40075f430708d6859e45c00068c94f02a5d4e01a97cb4b04006ca52079fc1e7d06fdc1b6906b941ce9 0x549c9e018fd076cc1bb707d2a8078f57d41aa906aac1df52670ed2a1072f48b441ea96a753a065a9d4a81074fdbb81e336b76ef26a27b2a3278064840075b13911941f69a95cb4b04007cd41f30541dae06ec81e02a4b901df806ff81d601e553347b07d47c3a66ac7b02482a2079f87076fb6bf2e281297074b45076fd4903d01a6552106a941a7f462077bc9841a3706ea41a794a4a9cb73a06a72d4e81a9c853a041a6006db81b7a077d91f81db6280081db90730a4401d3b1e00783a17ab52e2bf571279141db547d070fc1bb106a841deb001c6a06ef01aa0077a8006de41c4288e074e46f81d8dfdea403b2d0c152b076981baa27b078c1ae1cddb9c19a0066881dee200372e1014750c1d693f6bfae281076d11d81c66065d9ae41df023f736001daf074d4197d108f89cc2077bdcd41c65070e41db3477001974c87e43b041db147501b95ad47fd1c41af0001b71074c46075fc1ba36e0065ec1de76b1065e49d1cc01e86d81b8ddc196f2b5078a41af356752e6e4068944d9eb85a041e0197642d069996d01a7c0073103042e43d91d03e81a29001b6e0c1dcac81e2600b985005ac17f5abd0a93bc8890c0006db01901d4ac01e247aa50f6ac1821d4ca016ba07ab81ba706df5db5dc41d75075cd481cedd8c18e5dcbeb4b0558003fad1416ac5f8073dc1a715fb077de9b614a81)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41db0414a01cae072c81cb4077a8025948c14bb0ea9658055d418227f20a95208054990428106be01af21c408000fedc6053c807a72210ed9658065936c6c101e9bf72c42414a4964cb1b0400c1e2d0076521040076841e6f078bc380bec2bc1b0407c8c1ead072841bf306da41c2f0c1d73078b4bc92c07f19fd3a41b394f907df825b947406ebc9b12951e800ae0c03b2e08106d9cbc01eab079b41bf1078ad9f42f8be41e2d070b52b81b372b8071fc1e2506aedd9d3b11b539c1f21075c47e81a81de306ce51d928d1e00075e81a42f4be0adc1e2c070c81e6c7b6546077c83a8192a6cefdc901f79070902c4ee85076d8352ed95eb4b0418a90bb774065fd1bc006ec81d78103a0ad41df00c1db4078a81c304c19283bd079c82ecbd9ed19722064c95b128019c1c220af3b86f20eca868041bf30789c1ca107cd41dbf079a41d6d2ac066e5c911c41911b818819b70b9001fb05ddbc1bf2078801ca05fa770137078a81ac1cba001faf402e0190edc1dbd2f32b20799c1b6f077bd4c486ff76e0e406ffc19214723829836a5460146b5b0076c97e04d40254c441081f81abd06b844f49c92c80075c036a50e01a94cb1b06a4f2c6c11374ae002c4bb1d3b006da01de852a241db60c1f7d071a3b6a10641067fc8bc6272066d40070c81f630af6ceb803b6a1412a707a8c62e906d941de5 0x1075ac186b0e607c07a9c394b95c9258f6c6c1060e80a5cb43a041a7406ed088cb880481bbfa5c873a041dfa0077c1d670b63e1061fd9cc8155cc18216746215660628c186d078a4e074fc3401bbda5d873a041df8001bab06ecc1baf060ce5b2d0e8101b0a1b81d2b701ee955406abc1d3906eac2c01ea706edc4f02994c201019075941f3f062d4e9d5b5f01807580ee81878079f97cd4e42d82c41bc1d3e079e8286b06416706c805981afc952cb1b041eaf4437254e0100dc95207f721064136156853b0b706d893b81d26061e01a64d9eb76a043fb69601060a297658e816f00a532080400b706a9c00b6a65cb2b0400b465c842a0400b206ac800b106ad400b0667002bc1ab9002b99660ca81002b1a9000ab652cb1b0400a906d8400a6075d800a7ba652190400a5c9652190400a3b9652190400a1b86521904007f075bc007e075c0007d075c40072f89f40072f5cc80072f06900072ecc880077c037290e01001df60da6438040077d032990e01001df256a001d710d96428040075c425d08201001e691ea001e6a00ec985040079a17e800798c03ae61c1001e6700da98504007994032a6141001e6100c98570400798402a615c1001bf56b8001db600da432040076e8035d0c81001f2e0098626040074f002950901001d3a0095424040518cc007df89e0007df55b4007f9d8c40) (cond (Nat.blt j 30) 0x437194e010bb3ba079ca9932c6c17666400a6076c82c890d65245f4075f81b6c37000cb103041ef7381b3f007601ff20a60a4076c81f20076a8e89007c881ee60fc0a2dc2b82c0d88bdca8419041da706bbc1ef9096310804419ad5984c88f0b7362a64db1b0698f6c6c106bb81e6a32649cfc0076b41efd076a41c39075ccdb8dd54d40481f81dac07be01efa07bf01da80f50a80aa06fb090edb76804db003b6e1014b1063a02838075c01b340a4079e0dd41f2c283faa5601079941abf341bf107cd432cce72a75dac1075f94c01ef0370013dffb704241068901be033286dc43a052a4006f90a07f901e01d81da407bc81d7c3740eda65804187b076843b02841d6b46f6a80eda958041de62781444f25ab5e207c0a0d81d6c07c901e7233e078f89bc3b619601161b6d0e8106fa01f2c005071075f41f51f53a81d6d060d4006ef8407ef81c81c01d7e07bb81f18bdba0cc01abe078e8254c820106f841be5a6db43a04bd0006d075dc1f710a2801d3d06e07bec1b75075cd53c18734eb07ac4506707307106606b841d6b974db1b04abd2bc1eba2ecfedb219041873063941bbb00dcb2305a901be67510139c1d6f061bc1eab0e1075cc380287c7780e467e62b0ea0638c18b5062c41e330edca58051881d6c62f20600a653104298c4201081bb406ee01bbc3b0060f00075bc38018b1 (cond (Nat.blt j 31) 0x10123d1141b2f07b8c1aa707afc1ea56a00a3e01db506ce41df307d841deb077b419293e317dda5eb4b057e01b3006cc8036a540157a7f55ed6f457d626065d767b1da8106be01de451888024d67c0f20779c1de90a3d0307ce56539060b81af306cbc037294815ea0af06498600c1c28f2076bc1b330779c18ff5e6077b41f3d077ac4d828ab077841ba76ad3e514253d5a96f31ee5250ae6f206285bd028c18ed070f41dbf079e4288028193a62c06b0a2801b2207af00283a9ac01a54ec2d5f969f72d28107ae802070a3b81dab06cbc1de907cdc1de30779c18ff3e61735ef076d41b29061fc3b2a5601007240294c90100512800512900510182000412900407e9400c1fa60020a3b400b00bb0bc0a38c49c1dbe076f01f2e07cb01901ffe0b22d0c98859adb8c74f63bb168076a97f818746e45ba06bf861bf06ff8407ca0287c076c8ed959bfb1d0641daec76a04fb01e78060070801c24061ccf8000ad0610a0841dab0e70b9076e41dbb07ca485fe6e04f33b80769d7ed0bc31bc06ff448c6f428e0165668061c56dc1afb07fec2bc412b076d4eebb7210641075f82841aba3f242b14ef81e7607091e002ac1db907c9c28be19f0b75fc6be4f116342d666076dced81da5061bd6d41af907bb448c1af7281ff90ad0dca658044a01db206dc82a298f2c6c107c84ed81d7b3ef428 0x15bc06100f401b818e50a38c1ce107bfc1b6106d8d6e0307df58c81d29061d98e01cf9073dd9a0be01ceb5bbd9ea86a04a068c9ca41ef400e06c0638c28e107bf41b3f060c59896d828eb141a2f00ecb450403b1d1411e6428073cc1f3b096dc3adc0678c1b2107bbc03fa2f3067998f81eee00a0a2f41ef906cec0258c90107fa16c41972265073b81eee06be0263a0c1cb65b44252f1073c000661c28bb07bdc1ce3660073c5afc6e4186e066cd8a41ee562b00607bb18e367b21a8123a072ce18b106c10659036e18a0163a001844d8f06ad81af807bc81eea07ba01ee606cf81a3a068f1c9c1f6e0688019bc06580fb41e80081fad002070d00782924077f41de106d9484734fd0a9077b4256a1418b547e0e806acc1e7301d077f074fc0a48c1de006d911c82a01dfe07db01df63ee181f4197e06eb81f6e077e8eb8196a077d170ca9508041f653be0096502041c0db9c841c3a01a6c3077e444f90a4801dbd06d851bc2941dfb07d9d598298197f06da41df1fdc741904193436207201a5d6077dc24f7077e41f690a3f81b7106ce41e6d0691a9564017641df207fb028fd076e81b3e0eb9658042835077d4906ccc1ee714d0d59c1965a6dcb4a041d41b760143d50c706cc41ee506aa5a8828fa076dc1b3b077cd4b42d81963201af906d8dc6b507cfea771da8106eb9bec7d41c32))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x41f631260678d5a6972e0e81a5cb82a041ee747d06f941c650a09c58079830699c1a65634a5cb73a054b41c6607cc81ffc180074bc7841f332ee16e0b506c107fe819ae071901cfc1c00700ae06f17d074b46fc1ab5064dc6ac3bc3b2196011bb1e1069881f302ebc87d43b04ba41c21862d41b041ff60a0a81c60ba6c42b065b6dce81732073d81d36066a17a000a80690a2ac1ded19cf01f2b07ca46d818fd068fc1a61065ac3ae1960152367f066a800a10680a60690a70676631803721d4106ab01d24077e01f34773067a01ba206de01b7a0f772e063f1f074c828266fe062b41ff61c1cb84707ffa5c862a0721b50ec107c981f24068d819f80669babf2e2810bb00188190284292063e17c385cc19ac3419e263a0610a3f81df41819e407caaa1b10ec173c07fc43aa19601072c870d5854fc197a0b83a8dc7fb4b041cef07ca418f506dec07c1fc1f019be0a3e80371d1c107c945585f81ff107ff52c418fa5e973b3ea0748e576e0a810fa07ca2e0b106c173d066a5bdc06c1e5c681f2273507fa81caca96c43b05207fe419b916700edc94041a60073c8f941f24063d5586cb43a041cfd55bcd9b819a5018075076d828f46321700dca858042d178036a5420173700edca405807294506dbc1f2307bfc1efd06b9ea5b2d2c106ae01a3c067d04f01fa0664edafc8b07b1fed2c1 0x106fe8af41f6207e986941be4003d021f106fec1bf906ce41ab10a6c41fa507dec1be1063f01ba91a25a90729d2b800b50f406f067b8197c6ba065a1eec1d281c1f7c07de81f7806bb01ab6069c019f2067a8406888293807bd01fa4096e819b417506ad0d003b6976d0e814ee173225066a80071b41f790a6e5eb4ac9072d028100b41010400e80a39056a7069067e0443ba5dc43a065b710e811ff2819fa5fc7a816d163067881f7806ae000eb066066bc28e100dc97505a8c19f4872c41b0440a0cc1b7d067dd7e419a90c19bf066c45aa9761ca8106ac1ad49c01f6600292306d841f7307d944f948c00e0071a25b71ce81a5dc73a047dc2067c81d365f466916507cb019ba0a2a801b1075b41d6b081d3d37b0a2c5aa8287f6a400193f163075a0ad428786a96a30028838038419690a4fcaf00371d14107da01b721c6c419ea1419ba77e5a107bc10b41f6c1f0064f41bec63d07598283407cf82876dc7e43b040321ccc10a0a01be26a467767f1356a542a071c998c1d30067b01d680642b1a5db82a044f800bb07ee07a6a5f10ec106efc5a81f27001ec2e82e42d01f62065881ae0074e01d3a07da07a9dc1e99e9c4ac1d3473d5611a8066a03ae996014552c18e00819e71854a31e6071ac59800b70b2075901b6c76037c06ef2e9710ec167e0feba58042801d381a8002d42bc1abb) (cond (Nat.blt j 35) 0x1375ecafb8b041ded0a19401334470a4e88a85b41a60075a81d76ca9db7b072a771ec1077906d81bb207da89882610820107aa41ea30a0f7fb50824107ec019a6069c81ae206a900372e901076ec1a310ad167003bc4a09063bc19b623b7f5068e81d6400dca95041d65068d41d610a5b4296b0a3e41db106c948f41f2b07eec1da707ed419fb067e41d828e5068bc19ba1329750ec1c96d43b0419b5143379003ac4a819b207eb01faa3730c3b2596011a00a15a46aa0c1abd7f8004a07dc19be06af03fb296017f6004941e66070b01c2a075a81d6807dc8282676f1b506fd01fb407ec81b2806ce81aec5fb5fcedcfbab0401236e03428f60a0b81a6827e3c2070a81c2806ad01b680a7801fa607ed1df41ba206fc01a221b1072d96c14ec8d000e40e5123066ac282d0a3d49f428f70a38dba5fa819b0074dc1d3510296b4ed072c5fc85b9fc03d98cdcf3723f92c11a3201fa0067e0a06df25b21ce81003e84884801d340a3d028e0066b4282a0a3c89e82828154d05ac1be41711727ef00dc843041fad07ea41d23c8edb4a0588d0c02822872db1b04062c73522cedb963904306ef45cb723ed2c107e9006b266d066cc1f77069a400ba6b40720c27bf074a981000f61f306ff41bfb06a9c1b3b06acc29b307de41fa707df41ac1be3063f81bab067c4691b801ca97bd003d41ff22231a2 (cond (Nat.blt j 36) 0x65772d28195da72a04cf69cb2c6c1004241afe003241b67002241ba00020a29c01c420630306ef018a00a291a86a372d28166e6a566d005345c4fb80145c0c2e300607ff00141ffd00407ff800c1fff0050a8e00185ac1c6300516d072a00105a41c6b00316b072880085a81ee70059c4a04a4195b5428f41617ac681df4301be806a8020a6982934077b81dec6a607fd819e53a7070e81de2725064a9a940128064684081929070e41c6507fd418710059537aa0630a3c980c2676244fd39c1db2281be606a90193e0a7881eba07188292a07fc12675723380062060484a44a985792757b70a4b41de76a60049517a80617c8f828740a7ac1df8181ff207fc01fee06db01b3206ba08e0196c243faa16016aeda7fb4b07a9fed2c1081a7b11d7a96ad6aa069d401211621220a5e986f90648819fc067e9d919c819f806f989cc00ff12013e0a1bc1df3077d4c7a3712070c41c336a80648419690659959818ec6aa0edc95805ffda6fc6aa07781aac00fd13c69023723a07efddd43b6a160117b1558c20a1b01b6407fa81c300658c1966003f0407eec1ab123a07ef419a821dfc4d183b2a3b52c1192ec1c386f70668818fcc9ed76a041b71003e03e44dc1fb806ab81fba06bb8577c066c04c552c29760a4881dbe076f01fe607ac01c2a070b018fa0dbd727adda8167106aa41961063fc0 0x1003081801abb004741943077003082b40482bc03419018d11731b11740620686c35e72e3062e9ff5fec1c6d071bdbf08c5bfc5981ae707c841cddd773faa28100e681801985cc191b8492706e406ad41c01eff082921077941de31530190612a876d0edc85807b3f6a28106ed028b6006b891ab21e95ca72a041c68a72db1b072bb6d2814bc00665e6071a76b9066b5aec1ae300dca43041ac1c6400326700226700359a065e4009c0760116123952656aeca7fb4b0436b2edfca8a041be10a294038b1624c941517d486859ec1eee0a3c01db200b4103041db3261ca7eb4b041aa46a90668dba819a2))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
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
