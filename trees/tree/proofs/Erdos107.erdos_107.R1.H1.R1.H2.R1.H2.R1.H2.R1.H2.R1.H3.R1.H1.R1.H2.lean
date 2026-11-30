import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,false),(2493,false)],[(1418,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100edba30405c0372e9c101500dcba20404c0372e801004d803b6e541004d003b6e4c1004c80372e5c1004c00372e481004b80372e4010038803eea5010038003aea501002f803aea401002f0498036ea501002e8032ea501002e0032ea481002d8032ea401003f8036e6141003f0036e60c1003e8036e5d41003e0036e59c1003d8036e5941002a802ea5901002a002ea588100700b97640401802e1d8010040b30098764040000000f042c00261d8810039c036e55c100394036e55410038c036e54c1001dc02ea5581001d402ea5481002f8036a1401002f0032a1481002e8032a1401002e002ea150101100b98500403402e9d50100f00b97540403803a1d40100c00d8750040280321d50100800c8750040182a002a1d40100406c0098754040000007f041a40261d4810028402a1954101400ba9460404802ea5081001ec02a150810019802d9510100190029950810018802595101001800259508101e00865400407001d950010000001bc100ba932040400261cd0101500654340404c01950c8100900d9722040480361c88101000c8720040384009872404030000007c100987220406402a148810070087425040000005f040195090100000027c100873250403001cc848100a007321004020018c8481006005321204010010c848100000023c1003210204000000bf0400002bc1 (cond (Nat.blt j 2) 0x1008a42ea50e01008e0261d0e010069026190e01007a426150e01008e431950e01008dc2d950e01008d429950e01008cc25950e01008a432e5ca010089c7dc2ea5ca01008c03721ca01008b83aa1ca01008b036a1ca01008a832a1ca01008a02ea1ca01008987f03261ca01003136002137008887e02e61ca01008807d82a61ca010078c2ea58a010058c7c8261d8a01008a836a14a01008a032a14a01008982ea14a01006887a8261d4a01007a0261d0a01005ec26150a01007ac35950a01007a42d950a010079c29950a010079425950a01007d82ea14601005c86e8261d4601006e0261d0601006f425950601006ec1950c601006842ea48601002480106800101c801cc81c10021b50031b70021b8006cc6a4261c8601004f026148601006b019508601006e82e8c8601006e02e4c8601006d8260c8601006d0318c8601006c82d8c8601006c0298c8601006b8258c8601006b0294c8601006a8254c8601006a0194c860100698310c8601006902d0c860100688290c860100680250c8601005f8190c8601005f0150c8601003ec58c261d4201004c02ea4c201005981950c2010059c4f4261c82010058819508201004e4261c4201004d026084201005b030c84201005a82cc84201005a024c842010059818c842010059014c842010058810c8420101d00fdba50406c03b6e941019 0x1e7541090400e475431090401e6fe721090401e4fd721090401e2ed721090401e0fc721090401beec721090401bcdc721090401badb721090401b8cb721090401b6fa721090401b4ea721090401b2da721090401b0ca7210904016df75210904016be752109040169d752109040167c7521090400bf765210904007f764210904007e75421090402f70feba980402f50fcba980402f30ecba980402f10fba9680402ef0eba9680402ed0cba9680400a80eca8680400a60fba8680402690ba87680402e50fba95804032e0fda85804032c0eda85804032a0fca8580403280eca8580403260dca8580403240fba8580403220eba8580403200cba8580402770dca7580402750eba7580402af0fba9480402ad0eba9480402ab0cba9480402a90ba96480400640ba86480402a50ba95480402ee0da85480402ec0ca85480402ea0ba8548040089e802652ad09875480402b20ec65480402b00fb65480402ae0eb65480402ac0cb65480402aa0da65480402a80ca65480402a60ba65480402a40d965480402a20c965480402a00b9654804027e0a96548040088bc027b1e209865480400c894029d9541009dc78421d95201008f43eea4e01008ec3aea4e01008e432ea4e01008dc2ea58e01006dc998261d8e01008cc2ea54e01009f036a14e01009e832a14e01009e02ea14e01007d08f0261d4e01)) (cond (Nat.blt j 4) 0x1543742b04026d753dc1b0401fa754c21b0404a4629871a0404a2529871a04022d652871b0402f6721ca0b040229865c70b0402f2721c40b04023d753c10b04033475c210a04026d974a80b040472429870a040470219870a0402a5521740b0401e0543710b04026ffedc9890402714a1fedb98904026ffdcb98904026dedcb98904023bfdca979040374edba879040477edb96590401e9263edb8659040261edb874904036cdba874904046fedb954904046dedb963904046bedb95390401a4fe754390401a2ed754390401b9ec865290401b7dc8652904017bed7642904022ddb85429040178fe75429040176dc75429040174db75429040437edb932904026d223edb832904026bfea8329040269dca832904026732adba83290401affe763290401aded763290401f7db853290401b3fe753290401b1fd753290401afed753290401adfc753290401abec753290401a9dc75329040173e765329040134f754329040132e754329040130d75432904012ec7543290402ecdba871904012adc75419040179fe75319040177ed75319040175dc753190402e2dba82190401b3db852190400fef7542190400fce7542190402badba8709040262fec7509040260edc75090401f3fdc73090401f1edc7309040260fed720904023efec720904023cfdc720904023aedc720904012fe7632090400e6 (cond (Nat.blt j 5) 0x40433b4c873a04043194b873a04042f96a873a04042d95a873a04042b94a873a04036094a863a0405ec96a853a0405ea94a853a0404235ae659873a0404215ac649873a0403ff5aa549873a040335865ed2b0402fa754ed2b040369753e42b0402f5764dc2b0402f4754dc2b040339763dc2b040361753dc2b0404aeba8d72b0404acba6d72b0405afb96d72b0404a8ba5d72b0405abb95d72b040377b85d72b0402fb865d72b0404a0ba4d72b0405a3b94d72b0405a1b93d72b0403b7a83d72b040329753d42b04056cb6d872a04056a95d872a040568b3d872a040575b9d852a040573b9dc42a040571b9d842a0402fb753c82b0402e1865c72b0403a3a83c72b0402f5753c42b04053895c872a04053694c872a040534b3c872a04037983c652a04053096b872a04052e63b872a04052c96a872a04052a95a872a04052865a872a04052694a872a04052464a872a04052254a872a04052093a872a0404fe63a872a0404fc53a872a0404fa43a872a04027a94a862a04052696a852a04052494a852a04052264a852a04052093a852a0404fe63a852a0404fc53a852a0404fa43a852a0404e84be659872a0404e64bc649872a0404e44ba549872a0404e24b8639872a0404e04b6539872a0404be4b4439872a040467539852a0404ba23d653872b0404b8643872b0404b6543872b0401fe 0x10128721bdd6c101cb2e7ea168101ca76e7a16c101c9f6e79d6c1011e761b9d6c1011df21b9d6c101c8b2faa168101c8327aa168101bfae7aa168101beee5b716c1017d2e9b5d6c101bdee5b5d6c1011a721b5d6c10119d386e1b5d6c101bc6e772968101bbee772168101bbb276a168101bb1baee76a168101bab236a168101ba31b6a168101b9adb6a168101b925b6a1681016f2eb71d68101afee771d681018df2f69d681018d5aeee769d681018cedb69d681018db2f61d681018d16c2eb61d681018cb2761d681018c1ac6e761d681018bb1b61d681018b2db61d681018aa5b61d68100ff6e1b1d6c101aa2e72a168101a9adb2a168101a925b2a1681017eedb29d681017faeb21d681017f2e721d681017eaa721d681017e2db21d681017da9b21d681017d25b21d681019d25aea1681017acf961ae9d681017ba5ae1d681017b25aa1d681019af6e7dd2c101592ea35d2c10158ae975d2c101996e575d2c10198ee5b552c101986e7721281018fee7719281018f6e7619281018eee7715281018e6e7615281018958dee75952810188eeb19528101886e7195281017fea7195281018c25aa15281018b6e5370ec1018aee5b5cec1018a6e575cec10189ee535cec1011871b61ce81010fed361ce8101886e7698e81017fee7618e81017f6e7610e81017eee7590e81010d69721ce81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1002c8233a4205aa6006666e26764a7cb6d73b04035cc94101585ac43fb72a010fedc88043fb296010feca68043fb2a60154d72e5a157252f56a33123b23dca6d75b046a9ae59dda84035d51413fd0072101050a803b61d4137721c4241bafed8a05da42ea1c6010ba54380772a1d241dca5429057dd8eb5d084241015b55ac9dca963904bca9d76b059916bc035d95413e83febafed7a05ab802e9d9014a653909652180772994a41013d52fd2cf72a50e41ca9d75b0772a596416693f65a601fa76ffb268101f9f6fb2a68101def73aea681016bf727fa2c1016c5f876e7fa2c1016bf2e7fa2c1016a7b27f62c1016afae7f62c1016a3b67f22c10169fae7f22c101693b67ea2c1015ffb27ea2c101685ec76e7ea2c1015fee7fb6281015f6e7fb2281015eee7f72281015e72e7b62c1015dde9f6e7b22c1015c7727aa2c1015cde8f6e7aa2c1015c6e7b72281015bf2e76a2c101df76e7f9ec101def6e7b5ec1014e72a7b5ec101ddf6e7b1ec101dd76e7a1ec1019baea371ec101dc76e79dac10138b27aa1a8101382e7aa1a8101a8f6fa1da8101a86e7a1da8101d9ee7729a8101d96e7721a81012db2f6a1a81012d1d86e76a1a8101cfee771da81012cf2f69da81019cf2f61da81019c5ce6e761da81012aae72a1a81012aee729da81019aeeb21da81019a6e721da810128f61bdd6c1 (cond (Nat.blt j 8) 0x52ed4ed9872e75d6c1482e550e013e96fe341b5adc83ea575cac106beda8749041b1ae50861c2c1e742109042ea10a01da8e74b04042e0085213041a08ed8210904195989d0f60ac106ba95d74b04037795a874a042e548601ed874090509803bf639009543304f3e600b95440559d7842e50860168dd0056924a593005432304f89180ef96f86c002594d015dbd8de4056607c3b4dcb6329051e588f2eb5dac15eb00ba6360510fcb938043f2e52010fcb9680402ea4c0106088c24ee529c0150c941256d09b96cbeda6a04dcbaed8b04db05d9cc6a76192814f75373b30964218042e990e01a64d72b040060bd8c5bb05fd1cc03b047e5acda6e75b04527336701abdcbdbc53c09b01b000693a15f146712f0650645e0432fb6a68137a2aa2244372ea1e41eda8709052919a969906260b6521804ea54861c2c1729003fb72601583fb2d2015970fecb38044b0498f0feda98072f6a4e8100eda750403b6a14170dd10e985b300b9634042e58c60136c27c6a9006531204d8d1df25b5d6c1cb6d75b06d3258e815f60b6520805ae0de7b6148241cbd854a04018712020509234da96e80772bfb5e810aa1241b800fb964055d800fedcb8043fb2da010fa0fecb9804f52b38a0fca948043f2a5a01103fb5d601ca8ed7b0498478dab97ad0ec0190932e75dac157c337a96d75b040194c801429 0x76179cac136c4687ad01ff01ed19cf01af1bc11e032e50e0156d23f32747d47f32b00ed85507b550ca4167937f0cb954804ac059001d50c41ed743290438d3e05b41a82f72eb5d2c10efcbafd8b05a943990d363f9d6810e94290ba4308052dbb61c424119fc9fb81bd1a6cf698a81ed8521905add8aa1c68143209621080405f25ae0ba4218042f36939cac12f0b6da43a0432e58e0177d46001a9ddb04f89fc4cc03b61cc12647eb7af7ad7a90bd5ac36a0cb94180432e50a011260cb964804c8cc848d5e81df118ed3594e813560a967325c99bd02f42fc4f29975cac1b65d72b0432d94e01cbfed6a072ff69a81d65e72b076a3f9ec157d002d32ebfa2c13f500fe87506d3698e814f90ad018a9880cc0ff252994e8136b53f22594a821a042c4032e990106a12d63eb65d82b0407360b60fed858043fb61a01cbfed8a042c32ffb6a816736215f75bf11ec9dd0c9ea535cec1ba8ed7b043b55c4006d4fed854329050a47fc38839832e152012e206c0cb86380432e1920173f428863d72b042590c20156a7a3435210a04fb549c05ac183fb5ca010bacbaed7b0418a82780ec0fcb868044fc1bb2e3b5ec10680692742f26a27654f20169c188032e99410fcb628043f2d8e016250fcb64804d9c02e98c811fc684e0032e594162e00b96320402e590812f73ed2f973477673e3ef)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x72ff6a6815f30bd003fb6d2010fedb68043fb6ce010fedb58043c58062dc8f08c87f32ffb66810e53419b6061d81874061c8186e4ed4f14e9463094310804194c42017370aa1bb5ed0b81670fc5b16fa00b96500765b9d6c14bf369b3d962a04194842011650fbeda8719053d93e1ba9d882d884201b6d952a053b3f9d0c6410f5d95e74b040225062a8a096e448c3c807e922424866a3ea6be22e062a4182d0609cfa0ea9ae84d41fc6c15b02b55984f18a86815c18983c5bbc699bef6a79d6c1b65d73b072e75cec133db4da93a05ffdfbc4ed2a92e84f6d3654e810fbd95e72b04012a7e806680022606284193e73c7fb2f84b61a87285a20e90ea4b20f67e72c0060b98064f4182673b7fa2bf2f72eb402bc4fc58003b61c4112e5a0073cbad75b052c46a4183a7ee1a45ffb6d543a041a087e31c69d1d8282db694e810a0da5e74b057e3f9d0ca41da5e72b05cb02e9486010f04f5004b04b438838dde83943903980eda542904c4682f2ffb5681cbfda5a075539cac10735ef01cc1ff59d98f8ca02896d9490481c9019432e58a01ed743090528a5a950e81329060a8cae5aa10a815ee00cba54042e032d50e017b1b54d72b0406e43aa34af0a881d05c1499e4a04a80f157628cd0039d954126732f4a521ba58d4cf428076295e90f4b64d72b0432d90e01064cbfe76a0578b5939cac1 0x1064885a8187e17b01df018e1062f55818b94d1cf02e9e916b0ad0ee1dcc07f16418e4063b819bd7bf7b9061e94b4cf4dd54d43d84917f4bf41bc5a432e54e01530063fc18af2c18bb062d41c14cb0f658a817a14e71690700608559ff9d08241c3d952a041c807ec060e87a9af81857a9865a5018bf5d9f081aa08186952e0ef16107b700066dc187452f0fedc6805ec8db8cd87a31b654e81c6d543a0419340818f70a701fddf9cf0ec066cc18703818ba079221084f8bcc5f17cc2843e8183c0f90a06e901f9819b2061bd4a9df0e062e44f94985a8183b07f0106b7683064883f6d920113a432061dd4c9880fa0bc1b805b00060c5da01c50cdad585e13d0459cc4b0557d00ba86405cb1bd9cf54c018754300c19665b86a8fe85439048d42d03a56a4ca55f4a8c18680f12255f90eb0ec0ed0ef00bb130b37351a201df4a9c1b5abc2cdeec46ff6bb4fd42d0f10b642180418710f1db6e74b041cc07bc7ec7e476642c7203fe0618d499ee0a919b0035d894100d75250403b6e14137f3f97fd73a060f06fc9ec2856fd8fd7d59843b0250c82011790b94108043a42f83b0006091d81aa0b5b400b8730043fadce0100edb770419e20628818a0061f8187c4fd4f55af3dd9402e58c010fdb638043e824ff5ed6fb07956b27337773201d8818a377e77a16e376eda965904bf76db9d6c10b1) (cond (Nat.blt j 12) 0x4f7494bba94c73b04031cc54100c732305400c721105c9cada8ec7b040370c94123da94dc3b04006381d7a90fda64805e7e9a65c72b0699770ac100c721307b708424101fcc031d94413c3f71d6015b16e3063baa571cec10018b4063c818f6064d1f98d84d8cd9c02a5950100eca750403b2a1416f663000c7325043f721a01b4c863a06e5b1cec1edc87090418e0632870b04623b7194a41b4c653a05690254c8201eca9539051e90440eca9439051e8e3c00fdc6480402a591c176d00ca64206ebf71a81eca652905eac047b062e15cd5adddcef4efd5f47d43f725a01062edbd37279d6c1b4c953a040eca965904fc03f72a601edca87904047700edcb30403b72d415bb06491fd43e003ae5d413305ee00feb7504ae5f00880b2991ea2403fb6d0100fedb60418fd063d4ac018f12a227200feba504f5ff3845610819622e12b562501ec1dfc7bc4851a8f907c0acaa3fb5e8112d665663281ec07fc46c7602c19018ef063e4187f061e57890ab1b6a0e8177c12046712e06291795a9d4fc28cc9d31870a8061d06853fd4bc78078807fa061a110fedc48043fb70e011f66ea06d063d418eb0605f6064065066349a884685e473c1d6064d41933779464062854f0553a061d403194d014253cd8c3f04a9785a8c1fcc8c2931b6a4e8100b9534045ec186e4f95291ba1bc003df13658e81 0x77239d2c103b7150a41dc5e74b041969270003c83b41ec3f72da0150200563763f72d731060ec18391018a37e9633009643105e065bc1c402d90d014000e414c8000819bc066802fdedd4ec182d0e310bfc0062a94e01975628064fc5b02f88065fd4e8182c0e22fea96c85b06a5b1d6c1edc852904031d4cc1370edc5329043ee592013fe01884319486011641720054213058c5bfdc85c8c182d6cffdf0b0777643c72b042e590e015ff4e51247b9b6c854a04e061001a6d061a42f82e419e252f0098546045b01a7d06488183f060f4f80ee9962462c6fa6fe061f86981e1b7620fdc93805b543c72b043f7152010c015084412fe5a007b6cc109942c96e02cc00608d7fc1879edc5219047066844a9c854a042bc032a4c810af5ba01600c852306ebf722815e7060fc07a277e0052103049b3b71442410d142e721528123a003f720e010fdc848041b55fa10f1cac1864c72b0771b9d6c1098431804186c075643c51b040060c029428019a90609ce88ea0182506acc1975064dcd2ea06ac5dc1db9db03fb1d6017caa05b5ce5c8499b7279dac122f0fdc94804300dca850418c1e8ec8d15ef00767065dc8e75b0499e53214a81003fb21601bafec8a0614f1cac1060dc0063a818e9063ac1927064ac19697fb36c4ea7be5c1e41d03f72d201065f1500edca304aa4aa803f72901)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x5e00fdca50419f56b80095430041933064e4193d06584192917206e07e2ef0630fec74804039d51410609493a30a8a95c74b0418680672e80f3da9e74b051ef2179d2c10feda6804792db721681a6dc53a07f721c241072032a79d2c1ca5e74b04372a5a0196a542a0400699c1872068fc03b72c0100ecb9507b2ea1e4100ecba5041a3306af3b2a1d241379065c42607d019b42bb01a8818f4583f694e0100dca9607b294ca410dc9538051f0ac99eb2579d2c1066b8ad4013706606c901926067859f06067068e44d1bb8e99bd0192816923b3f006a992e92811919e9da07ddd901a231eaedcba8905f9cdc419331712670fd543804036950c100fda54040065cc18f10628019a406106bfc19bc063e418fd064844c93953b4f06af4031d454106b00c754505ea5d957efb72152410be06a00dca750403b21d413b64660b80fb963804183366f067e0390037109415aa32f7bc093c8ccc2ecbe00060c41af7066d19bc18e10608c3f6a5a010af34036a554106494d8e9535cac1a87dc4b04197c064e71d0842410018ef4bf4b306bc419ae669063cc2fd87a9062ddff599c19a4b6c953a06db150e810c3f7216010700a8062f80062cd98c19ec7f906bb419aa063b7b721d2410e4064c8b0fdc53806ebf716813381803725541065c83c29531cac100ca9600403299541009d09d54f210a81 (cond (Nat.blt j 15) 0x10658818e52a306f841a7e739068b58bc0294c94106da53c42b0729484241062a018a606293b1084241dc421090438c03f21d4147b0c3a82fedb71d68156226536646855c009ec1bb9069d9bd5cc41a25067fc90e7063d54d54ef69fb12c137226335199a0018bb27906edc1a7472f066841a230648418ad063e4032a55410dca5280437294e010edca5806db72968152806f85bb9743223d2019f853a742a072a1d0241fca874907f6a1d24176e3818ea36843fb69d24195da72a040062bc9b4cdc1bab069a1b9dc8c2ebdd0842411bf2a1c241a87c70b048fedc70904995dc74a040062a499c1ba506989bf4e80cd0cfccca8f74b076a3dd2c100ca84507b7f2a681062f7290842410ed953807b6bdd2c195da42a040062808f81b7c068e5ae3b2a1c24107132a067854ea10a8132aca8e74b040069dc197a6f0065881d59062c880a40feda58041bc03f6a5011393240fd953804183d066ee94f1cac196dca5a053a43fb65a012fe6e622b067ecc880068901a70060d41b92069d803f72d410613a30a206eb4d882e5886010689803729481a53d72b045067d81e8eec98c1afd061e6ea3f9ec1bafec5a04182bc54e72b0400662818b300ca871041a77062881a67065a05ec010840c11c19adcba874904bd01ec1d01af6064d8ea6dc85a07f71042410ba53180614f106c10018e2069801865 0x1dc8fe7b04192b062a419295a9181e0bd0cc0cec03b65541bafed5a043d92d4036a580117300da6550407b83f0181905d8e0019e406fac4c98bff721d24106aa04b41b6d06de419b66e406ca41a287b806bdc9d81c403b729010edca68043b72da010eda538043eb9f75b05d067062ac2d0606b9870019b06be06c8ded81a227b206bc41c79065a81bb10eb94380403ae59010eb621804806b8859850629e9b150e814a6fdc542906ebb716810019a96b706bf01963dc8f75b07aebdd6c11b94a17b500f842a6db210a81dc8f74b040066c019334a06310095424040254848106aa41a7d47557d07180019484810be13b1305b4063d8192e069d828d6ed6f75b043b590a012ec070a81ae700dc64005200c54220419bf108424100ca547040371514107f00fc6450403729141743b714e01b9edc5a045b03fae5a01064bbaff72a811403f2194100fc845043b721a011390e73ab0003f720c1ebafc8b055c419e91b300197900f7545041b7bed9f75b055c8ae01bf606acc1a3e0edc42806a7710a8196dc42a07fb721e410ed9638055a46af217dd2c166cedafc8b043b6a5a01001903f01bfe063c4abc1bed06aa9d9419b700ca9510402ea544137722b0ba5428042be5721d281069db297dd2c10edca9804372a4e01066edcf74b05cb419c181f00c8703050871c2c13be95dc42a04df00)) (cond (Nat.blt j 17) 0x195ca84a046d41a43fb25a0100feca5040061ebfb729e411b095ca74a04037506df0182d06cf18bd9cc4981bea3b706be45904a9abc0068cc187e00ca962041a770609c1b6406ec019e1373072c41b6e06de81b3a06b841abffdcba890498c1be71d9e8032e54c117a06e06743e06bd418ef0084325044957b82e01ff727dd6c1b6c843a043b725a0138b336001ab8dcafe8b07f72a024136a072a01b657e4060801a727b616906cec1ba70be4342e84620bf461fda9549041b340619ff7295241072ddef81860fe8740906db294e81b6da93a042e5d0a01064574fedca8904cb0006ca4d881a3772006cf5fe01a667f606ccc02d94d0106df81bb6498fd9850ac1840372d8812c4562560329179edcfa8b042d5df7ea1d0241436060f00068c9bec1b387f3069941a617f106de803aa1cc1101ae0ea8740907faa1d241060e094321dde019381733bf4fc001a2e6f706cd1fbc1a61068f5fb41b764270eea95e74b047fea87090454240c006ad01a2b6f406cc5fb01a3e068e9fa81b7313f4cc0a346f42306ae819342ff42e0ca8428043aaa579cac1536ea8f74b043faa5a010019e36f106cd9fa41a63068d5f941b6e06e9819730dfc418bd067adc1f51ed42e13e7a1fdca8790407e106891bb41b2a068cdf8c1b2006db01be0067f0197906e9003f721413f80d95438058858d403f61d41 (cond (Nat.blt j 18) 0x11e5001ab95bf063b41aef1803219541063919181a60102d98801ab3061b978829519569003b21dc1065941875081a7b06cfcd80187f06f91dfc8069c4db89a07995f53dc68d3e00063a81aec101a3e00ca8730418e1596ed8ec18f706edbb214ca41064e99c82c80062fd438a0ac06b9c977906ed81871081c2e0638d5f4cf876370018be4c90ab2018e82c1c2f6b8081af64a46ba061b1a712841bf7061b80062f52202a81c2e6b71dddc1bb4061bdaec1867069cc1ae506cdd6ecce8187906ef9de592e54e81069a8372592010dcb648055e1adbfa14ca414eda96e85b053b5807e00c181af306a98bfd8841c280018b62c1c2306bf81a026ea76406a941ba75e65ee064a90dc006bf4a881aff062d4a0708819ff78180284006cc818b424f06cf826e874006cc4e06cf418b320a06ccc6b803fb70815b007f00a8743044f803aa1d410726aeedca7490599598c37258e01060f81be7066e818a895ca72a05284000fedc604788006ca01af906d9c01d0c8010619c1ce306e80183b0c954380418ba3271bd00dc987041b27062d569401d5084106cb01b3056407f062a1ab8372d8e017e9581981a01810985063fea5b9d6c1001b2907067f37f072f41b7a060d45f8b322062941801fd1a41b2d6a106a9c1b66a742109051b04cc19c73675a00c6df73faa68106706b46a0690019fa 0x1062d41b2f061b4772706cd49881a230668c667b6e31ff065edf941a350f312f6b306ede1531cac106f8d3abf9084241a9c742a0771ff92c1007062b81b20061913c138818f64ef5400649c1cae741c600dcb768041a223f6068e019a4543b72b059cc02e551814f1001aef641c3c071a018f706c072a0192b0648589d99d8841be842d067e4196b068ac3a56a58cc182b001bed06fac1d307a67b406aa0006ba175ef5f3063f42d8e89306af940c1d6e070c01bec4e9067ddebc0259488106b8cbd98b8006bad25ed5f10b44418fb06aac1b6f541a6f070d018a5065d41af71c196d4293e962322606b88187d08dc018af06fd1ebd806a8592780d6b56ac6ccdf94a0ed149c006ba86065b10a18881ae1501c33062901af63e822506ca8ecc3070ac18a24b50653b0c96e75b056a403d2d8187e06ecc4065a81b283b106fcc18a2481c3106bd0f9888c8957a97b82c4e063e01cba070d41c61069b019f2067a874e43f61b2579cac15a91fc5a71aeca5e72b054eceb0294006cec1ae15e7063d41af738a061fc1af130e8d7ac2b803b61dc1281cb6381a683018ec0610be46d6285ac201bef06c915d12c87bc187a3aa06ebd2bc187c070946bc19ee1700d382a571cac15a51fb1f306dad2d40063c81b6606dd8c06998a5e4063913fc02148441ec87409046a3b208424106bdd59dd0f20ac1))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1feda879047d85f74b050bedb714e811cafccf5bec0063071ac18fc06dd97cc91f9532073a41a6c285d81bfe06a9aa7150a81076841c3e063e41b6b76d06d9c18f7070d01c3606ab41b7b2671d0b09a42f178c3fb5d201dc5f74b041a63269136179d2c1b6d853a04cddbd4dd4ae404eb5e8341b6c001c64063d41b6f5ecca9d74b047c41ce106992e571cac116d06fd41d79070d818f106d8c790899cbdd941aa716b1b513a2c40edc85806ebb7228133106d9c006bdd75be06cf018ec070ac1aa4073ac1d76070cc1b70c85d74b069b214e810c5d45d84c803f71d41068d40b9ed75a04a0688e14f5cac103b63dd2c1fed870906a7610a814fb001ba36e77210638c1b35737281a79073816e819614f906cec5f8c96a77216811290a516cfed8749045aae7b616816b2853d42b06a1fb52c1fed421904006df01b6a14032a5d41068e41d630708018bb06cb5cbc032a614106d813b818b622706fac9c41ba81b3078064893f1e068b01a281a9a9dc75a0469cfb05d17bc6d478c6d8062462006806a885064b839c198195206e881904fec87090419f35bf08f53a06bd13e5efdb06ff01b29062dc00c1981aa043fb2a1e415bd5fd6210e40610679c1c3c3a0062cc1b3f06c8caa00081c3b37f062c81b3e06c89cd8006af0c062cc1b25061a418c19210765fb2c1af073506abc8a9ef41c22 (cond (Nat.blt j 21) 0x41bac064f01c7906bc81d3b47100fedb204fe44818c49d87983e85a2e7b1d6812f6081aa44e506837e73c1a31762af070a81c6d323320062001de307280193b06eb418f11b7070fc5071a81aad7af06ef403fb1d41bafe75a045e4de18bdce418f72a8c85e42b041c695700a80a90aa001b6006aa41dbf071f0193706ea5eac1bb92a3067fc18691777370a6071a15bc29c2a02a4006fd81f41ba4064d01dbe071ec193606ea01edce9d984457db2a79d6c10a1067f403fb5d41520265001dbb071e0193306e948981aa52687377717a7074881aeb065ec1ab7118dd5981c212c1c6462c0c1bfdc852109056d5cc8ec97b05ec1b8194007a065e76a1d024106ff81ae8076e01c75064c01ba222306a888071848bd8a55a01b7e064b81c6b06b901ae6074b41bb230a1b9065d96cc1c34008532506a7214a81581899f0bd422e11e93d24d185a02a7614a81a9dc52a056521c70b057f88b0006eacba8021509415fe5ab075832ea1c241001cf5069e16076b81c6b064981b781f906dd019240718c1aba06af01abe0748c1ba81a2070a86070dcb9c1d57f1c981d3e5a6feba879054846b81a7113fca9d72b043f729a012e2174c54d72b04006a073c01a73445f41c2572506dbc18ff070f01c720648c1b7d076a41c6606e8c1aad25f06fbd7e8881020ad06f0d9c03f6a141fda87090403b72981 0x10c5a59e85f57a761fb12c12fc067b49c41a0192b001cf7073f41c7c076f01a22060981b3a07685ef80361d0c1076c41dbf4ed078ac1ce8072d087b1baedc7a04031d4141069bc192700c720107aebf1ec1221fedc2090489fb5ff12c1062dc2d407b60bc241c74076d019fa7fe06cc01b3200c8743053941e23073801cac06bb41a6dfedc74906ebb1d6810abdc874090419e00729f21750ac10bbfd42109045ec7fd4b04ed00071b01dac067c9fd81b2a481b2c5e906f881972072bd2f81dfc072e41ca537fb21d241c87ed4b058b7b5084241b6c853a042c8006de01b277bf075f41da706c941c31072801df7072d01bf132600e74250599c9b4be8289df82801ae03b0089c03233071c819b4002d81bbb065ac1ca806c852819841e41e0006af81c7d23026e1fd232001df3072c0196b06ef41a335c1ab306fd41a3d33e06ee41969072a1606c841cbc065b41be706af6a531cac17be06fb01c7b00942120419270b8071b58feebb216811bb0fb23f5ec106ac41901986c06e0006ed019640728c1afa6332a41b72a5017a3614842410a0baed85a040077a81ca7065881bb47b61f9074bc1bea068d2e9b1d6c106faccd01baf064fc1e260ba6218048cc1ab227577e072c4196206ef01be263906706f0741a9a6c852a041c97881ec00a7071b5db81ab0241bf6077981ca3064f81bb07b2)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14f11a1487a41834060a01820528079981d23066f81c30073bc3072b0895a3f92aa33506592a5710ac10a05ff004954993bc5fd01e737607998ea81cb0060c85e41e64074841cac073b4dcd7d0e8edb71d2810e60e106cb439cff4cb10ecdfc0123085f4d38182a075bc0076881be27f31c1de7077c548c1e61073f819b9070ac1ca9073a81e74188d85076d81c2706dc41b6f066dc032e94c1060a01cf34c1ca636f6b12b7232ba5c74b05a9c9a49ee56950a81524148b03a08808c89c48fc3a81cba0f00670ed001bbe072b41ce6060dc1a3306b941ca35ec6ae6a5060edeb54d0bbc0075f4036e94c1077ad3f41d24072ac1ce406ccc1b37edaf75b05ea84060d19d41a3006b883b6a4e01071fd7a18d019a16aa1ac07398183796a843a058f0006ccc1b317e9076f53e41e37073d01bfd06d9c1b6506d8c19ad7ff4fd06b077073a8a0a106bdc1c7d0617af0602661f9001bb70f7072fc9071f1a9c1836141ca667e7a62ad2605e62fa36533a076f01de6171dcfedba045075887081b610c1d41af5001ca44f6060b94a8dfc2998e09bd8bc1ce1065f0006ed01cb1076e41cbc181c793623376a4060cc1ca367b7a32aa23d0ca5428045b772bdd6c10d7841de1071e53cdd6c0214c9c17a862b2fb001e624f12242e12ff2fe06a01f801db4076f93c01e2e073ac1c7e072dc1a24060a01b3a 0x1062cc7e8dc9ed85a04007abc1d6c0689ddb58e9b898ec51f71c02212c0070b9bd55bc1ead075a81a25073e41cfdca8d74b04ca81870061b92ccfbc576a6376bf638ecfda9a072575d2c10ec9538040070a418a606fb81bf0071e01cf86f07f856a07aa01d65068803b2e5a014ececbfdab0418a81351ef0c9542804a99fb52ec8d4006d51aa01d31005073cc187d073bc18250ff060f55941d6c073ac1d2c13bfed8549044d81ce8a96d85b058c0be01a47d04d0036a10c1063a90074b40160075c880739c1ceb073bc1d2852a1ba1b406b076d88881861061b473a423e00edc85048d91dae5b216c1073cc1ce3fe74109041a3a62b64ee81cf8074bcba9c842a04032a10c1067c01d2707180a061d0ad48b4013a073954906d01947f0183b07698182706db41833614ec1e79074d81d6c0042101041ce0073a01d2142b3612e700c854504adf210842410fba53804ccca6bf6671c1c65181a3506dcd8c0af01ceb072ef71d0424162446ea31d2c107f00b963604ef41cff2ad93a842a04007a8c9948500130073b46a86901cbb4fa7f1531079bc1d2c072fc1810a403214cc10b506cd8ef06061a2a5b716c143066d0069d6edae01c3c853c21b045fdc210904012a073b86905f93d14ac1e69074981cb506dd445b8dcfed8a05ad0cc41c38422853dc2b050c50c80127070b019bc073e41cb2) (cond (Nat.blt j 25) 0x65771ca816ad001c735b407bc81daf075ecfd819f0421337074e108000758418eb5b307bc41dae0cf1803721dc143b06ce800715b107bbc1dac0699c1d3b00dca81040372a181061a418af5327b52af4302fc06ac49c48c4fa01d33067b49c9a9c1aad006b4f078f43101d3c063981b821f22fb32625cec1d32006b01d74074ec18e5078f03b6d8a0100b9622048281bbd06b1651ea58842410ac070c03b6d8e016700658c1e3600da963056a01ee60768c1a3e074c81c280709818aa062a003b7294123b2a7081d2b1c5f44b8c06a94b066bc684680f6bc06295be19c5b15d001d34062f8036a1cc1065075b0ce901771766720645ba00cd44f01d286713395b936000036a1d4106ed177310749a5a9d0a81128201a7f1f9679001d2e062e01816801ebe075ec1a36074a81d67061b0186006ec9c0612f82c1d241f412772d33106ad01a7e072b01bfe0628818a037f0709818b2421144066a05e83845e729fb52c1a87fd4b04677a061f1bbd9d9dc07d940018b51f106ac41c23dcba7490418ae070801a326f5093fc41692632bb4f001ddd991bb19cffb29d241387c900114fc4a56e9ca811ff0c9521805ff40070d560749018ae13057607ad01d71068b01d7d073f01d20074f5c94cac7e1bf018246ef07c207663d842109044b772a1c24106ce803615141061d4187306fe4fd032d3d8c 0x41a231ed7f30ecb53805d9c1f43070a01c24062f8bd8bedcfa7b041ae3061009a040b45f407cc81def06aa81cfc076ec9b0e9c2a8e99f98d941dea5750ac1134001b26074809997c81f30077b41aa80c20b2076e41c7a071c8ffc1c263a117306bc01eee068b9f6ea10dd01c6c7be3793b23a5007c02c41d7d0ee297c41f2f077b01aa7075ec1d7f064a4f073ec1c6b062ac18b156f0b95308041a01dbb6b528c075d0b3a20c1c78071c0807090dfd1e01aeefc8530905b9deece88ebc0074f9c5ee07cb01de906a90c062a03ae54e017f10ad074cc9075c44a44a8c426075ec1925277fedca09041aba874ca0b041ae96e32635c1bf93ab00fa87505ee801e81c1c630a9075d439802e99541075c818a80606ad00a96370579c1f25077881a7d062855941db20e4e9d0a81378075a81d74063f81c6e071981bfa3763753a406b90e99af8de404d7941f23077801a7b0c187f0fb953805ef81c3c075c818fc0a4076ac998cd8db00074cc1ca24403726141078e41d28075c018fa0a25e207c801dbd069e01de9076a45f00372a1c100dca8004d469b96c75b040372a40133633700eda9404df46075850a9db0dc9d8ccdc537533833906ae5aa8ce819ef0eb9218041b418f807ba84c70b041d3b073a46b1486102c11a76b200187f3726a3004fd092a1f1d2c106ad7fb7102410f306aa0187c))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x116b22c06ec81a6a3b236637416836d1fc01d07b803075ec1c7b7380e5064d41d3106b841dfe071dd8b41f6b078a01df452477e2803b7200126917136b06ca85c888c1df116c22417301b071e41ebe0eb62b07da41e2606b841db5077c8d063fc18f5063941c3d1e507837c1ac06e00dca9204ae01b2c081dae27e06cf88806c4eededc1d3806ca0192a064a0ca83882bc38c2cc2c8ac42d088c2e45c08880075f01ce80e962964b0638c1d86a878cde81b01b2b2a71267b5078c01ae1074ec036a514100da54105007ae81f65078881dad077b9ed8ef1eb47c7b57dd2c11c61f3365101924cb9ed5b0489c03fb2d01001d76073893071bc1eb662307d841dfe141dea3b811ec9ea438c18bd0701a41bd37406606c94a841da91ed0c7c0d886d41ea02f206ae41d2b6f80bd078a81abb074d76a7dd2c12b0071c02e82e42edbc4aa5bbc18a82ec001d2506ad41df2071bc1d2f1687373210100e00818ba1ba371063d01de71f21f006bf01dba00f0bf5ff07cf41dfa06ad41d270779936e9081da32a246c7ae4226f442c3702a81b90608c1bc0075b97f81f3c077e41ab448e0be074989c8d101afc6f614036a54c13bd46636e7ed3ae3af501b403729cc1070a9b274435002ec6881ac1d617ff450001da425e9c18fa297e9b901f38077d41ab00748b72a552410eca968049b002e54c8157a0b7 (cond (Nat.blt j 28) 0x41abf06285c841c77071c46f2a535cac147b3bf5b92287be019b41df707eac1e6806c8c1d7512d07d072ec18c1dbb076e41db706ae4a5f073776576406dac1fbc181979065dd1e81d8be93bb72ea024106d90ca72e761ec1761fd8740905dd7b2bf62c17ba001cb41a7874c40b07f21d024122e0b13b6a95dc4b04ed80681d01dbc1246641617f007e881e3f079d44ac1dea078ac19381c4848e88dbb63f1ec1ed8fd7b041df6077981b3e72f06f9bf5d042413f6077ec1927232231069d4ec832e48601065a32e7616c10c433d001cfd07c814076a01dac06e072a81cac076d81ef10fe63e13b7ea07895dfdda4ebc3d81966152adfb4fcd280299f91c9c346b1b32260801a83f5077dcee01b39018f01f7a078dc1ab6075801af0078b4ba72975d2c14bc2f6001a81eed401da8072a1d943c81962076881ca663a07de01e3506bc01d62076f85d8e17e00eca8704188506985fcc3077f8c063bee7b2168133537737800d0769419c1ca30f706cd41c73176874c70b0418fc1fe3ee001db9064a41f2913263507dcc1e302c1aaf4310ba5308041da2064072801ee70f4077ec035d0801174070d761ff52c1174ebafd8b04dc06b07fc1bb906c941af5b9edc7a07fb70424101e07b844075f01c7c7390e6064d85a81922162075e1dbcdfc1c7a0ee62e07db01e2906b901d36077d41a3616e1f6 0x16a418cbcca819be066f2d32a0e8106da4c9402a0c9417f2062ebaa0842417ab00adccc4cac9078e1a807880372d08106b06da5e841d7306ddc1eb6069941cbf072841cf907af01a777e4075ad68072bc0728c1d3706bc6d36a0e810ad7f47ed101cb47383ac47f063d83f659201076a25b721681002a9fc76a39cac130006206506d8c1d6753a2eb07691ea418f17ea5e700abc1901b620fb95480418a532867706007ca01cf17ab7ac6f407cc01d6500cba830418e0071d1284dfc1cb6071e81baa072b01bf6ba8c72b041e67064b47a96c73b056e47e4b981ea162a076f9e901e7706d901ce27e5a93c72b041eaa2346a8b4d863a04ed618f1cac1a9dc86a0402a666f67061b073a41b397a37a46ec07ca02e550601770074f0fe8372a52013fe07c06c9c1b237e37be621870b05ab9ab4406d915061c2c107a898fc520e075c02063841d7606cc41a617bb079f90c11b804fb151b41e7d001f2207eb019f70dca54805eb4607a8c1e7f068e2d3694e8146a079e81a3d075c96d018bd079d29971cec15b5075ad054c8281218e652988681001b330b943180402e50d01071d42e4c420193a621a06e9b1cac10758c5436521a0590ea0ac157a0dca6480407a0524a64c72b0418af004072c81b2276c76d6b507bc43ae5520107ba9ce41d21068bc1e7406c9c1b2f769076841d2b074a41d27)) (cond (Nat.blt j 30) 0x1741fa007700d7213041d2607493fb4842417b5ea8fd7b05acee7fa9a81077ba997b4ac1001df7065ad70b306ec42c418382722f100d865504f001ffd07ae41df90b106ebdd881df0065c5fe4282400ba4320540ad0ae076c91c01fec5b1074f82610860122a2aa07b81006ed41ba596b853a041d30074d19e1307bbc18ad07b941ee3b9ed76a04187106dfc1cfb3519819a9c84d72b04032150010edc548043b72d2010910629c00edca38043b729201a4c863a05ea6e7b61a813bb63dd6c100dc851040077a41ea90085320041ba666a07adc1b72076fc1eb1074a06064c81d22079b01930102801b7e07e07d9cad0192cedcf75b0528c196306eec9e10ec865942811f007a909d802e8077941e81f41d2b06dedf95f99b72e075fd0f5ac4d8818bf33c1f34c82f8068841b6306ce41b35069f41a7b076f002e94d01077e9f819981ebd064f01eb106e801d20074901eb306d801ee7065a0031d954106cf6d3298e8174192cb4ca93a05b881875073b6d3728e81714768f214a815b600b841db907a8daa8cec7b0c07606dd14062e1aac1cdeb13079c81e62673075f81daf06e8bb6150e4107b981ee007ee41aa1069bc18360738c63b22803721d41b4dc73a057c41ce508a5e04e57fd73b4b917d264061d40079e8506b932a08424106484197d2f9076c1fd41b6b00aec1e786a53351e637d (cond (Nat.blt j 31) 0x41f6006fec1a7d0f906fdc1861741bfd07da81b254c3dc1fe07aa0a2a428a70759c1d6500ed9750418ec7f696ed75a050e03b659201064f81ef207b883fa59201064ac1a2396dc75a04df01879e9fd75a05432bda8210906dba54e816a70a407cb87a81bf1068fc28c3b258e01061e0192400ce81efe481af907cd83b01a7306fa43bc1bed060dd306fcc1f6006bec9281cc3b41fb606095e801873068cc6601d3d074ed90638dfb50c01937077dc19252d0068ec1a67b6ed75a0418b006ca803b70941064f772150e415e0b6ec85a0418bb2a700cd41b839cd069b83a81be8060c8e06fb81f3b06bd84141be4061b819f62f0068b8182e06bd01f3177b0e8077b0182144186b06bc863250698834ba0f406492dbb6168128033307ad8b06f88186c6ed0e806f981830301bec07ce41af400b964005de01ac3901a6b0edb6480419f22ec060a81de87fd0619c3b2d9201061dc1a3d068c4c06bb5295cec1aef07cb01be70e3072d41d355ba62953847e752a59e108b2975cac1c95d72b06d3294e81ebfdc9a053fc3fad9201b6eda5a040078881eeb0be06ef0182600b9432041842902ec1dbf077f1be01975065b4d008652704a06080186006dd0b8ae7b69a810c18a57f206c95e8c1aa10eda948057077cc1efb06af9eb8be01afa06f898f428c2ac2a9b88007ba01dfc0b906edc2dc193d 0x1078ac1e6c07de2ebfb5a8172f070e95c5fe41d7c7ff00df01f3e28fd8a9c1ff206a95d941a37da8ed7b059f41d7e0768818fa06ed1a881af8066f01e6507dd51c803b69941070dc1d797fc7f6004b81dbc061dc28ab0629c1930079b41eba1c1a3407df41eac1211227bc47e0fb9438041c390749c1d2b074a41be9075d41ffa069dc1aa107fd2e7f9d681b9fc75a041e33365120075d41d7b075e6ea39cac12e306eb84a419b608fbd19d3bc3f0032f4e206f27b4ed7f10ff101e60004a01c26078a81db61267b9060f8187007fbc1ff5061c44942b0607dcc02e50d81070ac1c3307a943e81e2f078ac1ae906fd41be306fc41d6f074e419a506094cb418a00f00fc062b01d7b075d4186b0e7060f89e43e43f729b5cac1078f4207994192806c7ee001bff00b9655043f1888036e0a71201230708402e550810edb548041daf061a4186a7b2065070941f7206cb41901aa54c1da90769d7d818e618306298cfc41e914197300dcb5204007b9c1bed32506600cf14801a6452824006c9c1f6406ffc1ee7069ac18a23b333b071ac1a37068ec1d5ac0007aec47c3e4e0768818e1076917c41aa00fc06fe81864060070801f6d06ca02801daa06195eb403b661410658c6068a4c841b6d06206fa418a02ec2ff0b42284bf1f4069a42b43b259201062887e8007c843d9c2c1da15ee075fc1b23))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x41ee10eba548043b2952010eb941804df652948681a5cb72a0419b2ba5c72b07b2ff5ec1079d0007be01881ce30a0a81f01ba70a0901ce7062cc1ebb07ae41961baedc6a044db1975cac1762002d4a4a116d20287d06cc02a01e2a07906e9028210739018a30c1aee078c01c60069a13f81e26062a424f906999cb82b01ef1065982a80071dc1c7507acc1ef40aa002cc2981e2807706e881fff47f18287b06cb81ae0076f01dac073b19ac407dd01c76071d01eb207bcc2a5bf7597b0ac1fec2109040068d5c91a62907bc0187f01085fa4042032b00ffdfa403fe7e700ff5fa003fc27500fec3b6d4e0100fe5db003f876700fdd8a0007da40372e1c1001f6700dcb8004007d982b4007d951c0007d848c0007d88036e19c1001ee500da86004007b8c032a1901001ee177b001ee300ca76404007b840329d801001ebf065e8007af039c007aec03219441001ebd00f765504007aec1972001eba0f800287600986420400a2ed9c0007ba8035d4cc1001ee8663001f3176f001f3876f001f3700d752104007aac2b0007cd10c4007db43e0007dc4192e001f7000d732104007db9afc007db4029cc941001f66008632704007d90adc007ce4035d4541001f680a2001f6700d721104007d95aa803fa3f4384d418f600edc75041b6c069989d41c6600df81f60079d9d9cc063f44c9fec1afb (cond (Nat.blt j 34) 0x41f6906bb82e070f8079f81e7c17abaed76a041938ebafd7b041c686c5881a7e076f2ebb21a813e9bafec6a0419b4c65ed2b05ec0006ba048c1b6a0e0071d01979baed86a048cc1e79072b41ab55e21a106c7ae06d0028390a694282a07d9c1a2a22807ad81971074b0287306d1620a48c19a107d944841b2e42e0621c18f1063c01f3b07ce45b803b69881065f544c9c3aff69a8106dc36a3f1ec1473079d403b2998177607cc41aae068561ebfdc6a0400fb0a58828f9079e0806ca10a08881eb0065ac1b3807a803a81e70079b85b0d16f0d21c1ef4072b81b7666538197400cba7304c989601f3406a8ca16c003e41b360a5803ac1e74079c003729dc1069f41eef08c16523c772133003dc1b34079f16a8e88cfc6070d01f2febfd76a0400f50a4f028f3079ca996dcac106cc41e791fb76d00ca96704a07c881eec46b1019ea066f01b64066e10065b019234596e9ca81069ec1f2c164cbfea6a04006cb403f69d412fb3b20ecb948044c48a81b3f243fae5201ca8fd7b041f24ebfca6a040063beea3f5ec1c9eba6a0403ae990107bfed971cac100cb967044a0032e50810fec94804becfba6a05972dca8107bd4007fe0296407fa41f26067a479c1e75064c01ceb0a0c8c0e00a49c28be078f4296207c801efe06a06b068069958a81e3b071ac1a735a0241e35078cc18e5066a428ae 0x41fed07da41d730670a2e92b42d000a5a459c612b124064dc1cb8070e01fa10a2f41d7a079981e6c07dd81c260fa06e801ee2073c81afac85d72b05df429300a4bb727ddac1531fed8529072fb61a8107bf819ec066e41d2407e8c00a6f85881b7f07b9c4a829a90a5801ebf13112707adc1eb51351b3071e5006f0748cd0a2e06070b40370c9c11c4a1ee8b0c1a37068981a2a065c41f3a078a8196694ca83a041e41f8013f0a698293d07af0207ce01efa0770a707e07f07dcc013e06dec1ee312694ba73a041905ecafd7b041eff004b41eb63a306b82ebf71e8107bfc00e606ba81af2078801eb494ba83a043fc19e1b94c73b0428ff00029948c1073d84d4297c0a4cc1eb206dc81eba075a01e3a543a72b041f6307d841b6d064e419fd07abc1d81ddeb41ec1e81a2a07bbc1f0007a981ea81330a5e8293107ac01f7307dc42f88141cc30a2a41e38078d81b6c0e807ab8c07ba9e07dac1b8032e99c10a4a01eed068a41e8007dc42ec29b307a901ea6238074d81f3a070e8192c064d81ab6075801cc1eac0a1f4287b0f87b1ba5c73b041a2707bac1e0007d8c1bf600ec866041a253f1ecfd76a059dc3881c36078c028a3002d32bb5da81067d03801c34078b828a1001a3307dc028330a6b8286223107afc197a124074d4287c076292b01ced073ac1d390065321041f2c07ca81f28)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x40501db80a4941ce0062072f828fb076b98cdebc6b41bf42b417c07c881f205f5207f81ce630282c070881bfe079f0032590811ba0c9621804197806b981d64b96e75b043fb192010bdc6eb85a07ae3f5ec10069829ed2ad076ac5e6e7fb5e810095412043ee50601001ef7069ac1ef516107e9caa468829e90a6801e6100ed52506a5bb56c100eca96046b65b2dd6810c3ae592014429750b0069d0394007bc41a6553307bbc1cad0a3a85f0a8c296a4bd066841cbb07ff46dc1af3dc8532905dd8adc1a7243e005e8f00b965104a8028ef064b97c05d01bea06dd01b661829ba07ea01dac069e0473716807bb81eec061887ac7aae7fa9681a54ed2b04017606e8c9f6e7f69681201e12881eec0e956173f6755b9009075d49b89cc192921de41d775eb0a5885d01be50a5a09bc1ff90a3a89ec1f29067901ba107ab41af9065e419fd077841eef07ba50d09e86101c3d0769c5063ec1a2a316420a049be4e9506813eb63e47f5b653e01bc58d4182f47e068d0007fec1a6f261072ec187f0b500293d065d01ee406bd01eea16f06df09d9cb5ce6e7b6968106dd51ed6c94e80071f828bb32206fc81e6806bc800a2904b45b01b7927307c8429f00a1d41fff07ec81fb0069d46066f018f6188424123b101fab074b00299494106a067d3698842415e01b6005a01baf0f207a841d2b 0x107ea01fa66ab077b9e90292b7a5181dfa854d72b041ae50ca5438042a26cbad85b041b694e907cfc1ea167653c4b806fb5d9189c037295417b74eb7a6001fa107e8c6981cb30a4e0286d07fc41ee106d9c1a6b07cf429aa7ec7f9071fc1f49ad3f40241d85fc1be200b9644041cf10a4b828f8081fef072a41c7f07df53d9c98197207cc4007417d06f804e59c471a3072c02935073c0292d1bf06fb0b981df20c24b307ae81eb806d9018330a8801c81abe77d001cef0a4b01aaa7ba069bc1eb7060c80146841cae0a4cc1df01bd5a91300a6941c2e62106f901d32072076f998c5ec1bbe7200096421041be92e373c3266a8069b41830069981f35542870b05e941aba065881d26069c01a7193a521a04ad81a0006e073a82927076e98fcb801dbe07f8871b906f981801de40a4c4292b073b01fbe345dc1bba06a941bb819bf019a64a3070a81c34144b96941a6a5fd060b41a6306f801f326f7a96c72b04ab4a9c1ce71c182306f858841f29da6e72b041933066c03f0706398ae09a63c72b040245cc6d5c07780292d073a01a81bb60668819f1070c190b96418041fb906a8029260739429222bb076e41fbd00a9651041be006fe93808841981ce26f84f34f82e4532870b041ea907ca5eb9ff41bbb67223167d1f806aa87d89803dd92948681063803b699201416320a0698f5cac1) (cond (Nat.blt j 38) 0x429a007be41d39008a41c70581f7c67107df81c42f81e2a060accc01ee22c1bae0c1a2e07e901fe01f00a30a2081e3c0a684297f074f03cc29f106ac81fe4068ec707e2370a106d90000ba873041a2c07ef828403ae150106eac1fa113e2260a9b42a2407e8c2a3932d078ad7d9bc9eb85a06d531cac122c06ab41fbf068da5b2e168123b5fd066a85ae952dcac154cb72a07b3ee96814401ff071981f7406be81f721ee074c0296d3261e10ab8428a60a9801ff607fd01ca4060074c82977078c8292a06bf886b106fe803ae5541b9ed74a049bf5d0c4241064f4426d0a10a6b54ed2b041c6c066941a75cbfea5a0401f95e546343f0708801f8070d41f7d2ff062fc3c89a952e9ca8106684c06fbbaff5d681421074d41c6712bebfca5a05efc1af61e76a843d01c0a90a4b07d01c210a89cbec6e06c8197f073941bf50a5a9551484e072f41e27065f891c2a3506bcdec829cbcbeda5a05a94ffbaff696813620718c3d559c1f6900eca5605eec3b150e0106fdd3e18d3aff71681002926074f4bd47b82a21065e561b2072fc29640a31ac06fbcf388072dc1e21065e0032e15010eb5438041bf94f906ae11941d61077b59c9cbd107c94032ea04144407d7a967d00eda52053bc03ae958100196f06b9c1a7d069f81d330763cb9001e706fd13d06ac1cb80a4f4bb81dec07fc0283e 0x16fb6ec6ae5637fe00d84607ebc30750ef381ce507fec1e210a0fc1d6d0a6c81e6d06ce41dc28b107984297e07fdc28fb075ac29a823a1ae6266a5066c95bd9f7553b0ac1071896c57c48ac18a31a900407eb4cfc1fed303b41ce30a0f41d6b0a6c01e630a2f41dfb06aa01ff507fdc1ff90a8f828f9075a429a60a5c08e028e3073dc1f3907cdc1f3d071c41fb3061881cf50d8915bb73f9d681067a41fa8001cf50f32bf06ad15c51843c4186d00cf01fea243a81ce00a0e81d680a6b41e600a2e81df806a941ff407fd82a3b077f028f6235071f01e3a0a0f81b3006acd18040c28e0061b01f3407ce81f38071b95db2bb5d6812286e63b056f06d85ac9b9c033a1c1dfa07fa03a01cbe0a0e01d660a6ac1e3e0a2e01df606a8c2a390a3d01ff4233071e81b2e06ac50fae729528107fbc1b2f0a2a41e390a5d81ff10a3c41d630a6802a79079941b310a9deebb5d6814f81fe075c01f24fd85429048804a8a85b881d6926b5213744ef3ac33b00eca55041af3c54ed2b05fc400e2074f8297b22d071d0cd07bc2aef0a2d01e320a0d81d5a1fc07e881fa006ca030a8cc283207fb01fea075801a320a6942a6e0a0f01e6006cb0293859afc1c28449fd266f065b803aa5541502d89f40601f7e07e801cc2aa70e0074f029790c28b60a0e81cf4141a3006c07f881c2c0a507cb83ae15201)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1072981ffa06da9de16a0bbc1c707e92f07201a15ae2f107f881a780040a1ec1fa53730a0841abc078bc28f1079dc29e4075fc2871075c429b4073dc28b00a6f8286f0a1e5007fe48849b01cb306dc418b024032a5081071b89063bd6c19f01ae917e073981aa75be2ea1a9063c84c9ed76a041a7507efc0269341ff8072881fe407fd87f81c76072c0dc15ad7841af552f06ab81c721f927f22c1d6b96cc8079f029e10a6fc1d7c0ed071a828adc9ed86a0430a8901b33082929075c42ae40a1ac5ec1ae6001fa05724670a1804c04a05e86951cc0266072b4a36d56806bc81ff5071fc1fe15be071bc45ab141e790a6f11e94b16c08b42a2e1e2072dc1ce11307e217a3b65b9063a82075bc18b646673100907fc8db01e6a0a1b828660eca94805bdc1b71018bc6d9efc2a2b072f80181fef0a3d41c633692620a9d76d48424100b5425041d419ea07fbc1c7907eed6e01c6956252606bb16ab2fb616814736f10eb9638051a41a41e65072e41a7a07ec429a27ba6b107006085598023d3640f24428fe073a01e240a98c28b40a1881ffe07ff01e64075c029a10a6d4907ec86079c01e01b3c07a072d836ef1b76f6fc85429041c656fc6b86af5647ff003c0f073981ffc362078882860075b829b3101e6e06ce81cb41c1fb007607807fe948828b207988297f23b07288236c07ec96cc1c64 (cond (Nat.blt j 41) 0x1076bc29fc062c01d634c1aa732f075955b01d61341ea50a0cc8ec8e4eb4283b06c9818ab079ac2aa80ca6438041b26caed86a0468c283b0eba43804976e06de803729941143b190e01ec6f75b045d01d6307fcc283b068bbb2fddac1068b8027e0620a0b41cb707fe4282b2330a09c2ab179932d4a8123b2fdd6c107fbc28371a716b1850087d3381d3a5610a2a81fb40abdc1da40a7c41d36643852b04e84282f06be81e3f06bec5e428310a3b4187f0a4949e82829072cc1ff5062902823074dc1a7b32318282722f079fc28a30a9c81cf7a9c643a041ab27f5b64c72b043ad90e011a217c07fab1935cac100d0a28828a4275642824072b81ff037c0a0a818b95b072b7600a0d018b11c1af50073028ff274602823072b41fef0a28c1fad0abc01d7d0a7a8187e074c428a107ffc1cbb37b079e48b428292ed0719d6e41d2f1e866049e074ac1fe5c84e72b0418aed84e72b0418f6075b6db610e810a6bc29b5078e81e780eca9380428e7061b2a5b152c10a2d41aef0708818ab0060a1f41fa726e481ffd0729c1fe907fe41cb53750a08c1abe078c428f3079e429e60a7801da10a1cc1cf9075cc28b40a6d82071856cc78cc33807084ce40374079c8287614287c07e98282206af41e3008cf01cea73b0a3c81e780a7941da00a1c81d720a6d41cf80a2cc29e10a1b0286e26d441ffc 0x41da8063c0037298812c19c80a0d58871bb5d6812b3c8ed75a05e06a07384037219c10fec86804206cf0ef9f1b70a1cc00a3a81da4b96c54b04287976c3fd0042c8f41f428662b90aac41af56ed0710a3a01ff23e027b0adec286e261935cac196a874a041b37001a42b32075f42aae06e0a3941fef076fc2a2c2b607a0a1941cef0a0c42863072ec283f0a184293f0eb864806e7219281062e01cb7075b418f1dc6f75b057bbaff722810a1a400750a0e83071e9e0640690a4f0ac42860073a8282c0a3801fea0acb41dba0a89c18bb075b8ee01eb626a0a198ca82ab70a4a028b60a1c0286e07ae09a0fd01bae0a7d403619141762339241c276b632c01c0620670a4e8abc1cc283e073a0282a0a2f81fe80acac1db80a89418b9075b0283c0a0e0ed81eb42680a190ca028b8075a81ab03386ca0accc1d78072c029260a1c0286e07ad81b2d0a7d52e81d2a060ac406ef1c85d89d857c2e7b612810a08cca87a6c843a0400641c1d750a48c1eb30a7c028bb07f95f0aca01db50a8881c01d6b57207aac28350a4dcab0283b073942827062d81d69641aad3350a0e42b30072b4286d06ca92dc1ae86ffb6ca43a042b2907a0759973b207ac09902860324427b6ca93a072bb6128107607a881ffe0a79cc9610f5cac1b9c843a04006a0a0bd97829312a60a0d41cbf0a08428b507efc2b22)) (cond (Nat.blt j 43) 0x428a8074c828740a4a028320add41e220a9bc1923076d81db85bf07be029260a298ab828a207af8c0a5b028b0077201ef2273073e02a373a20a4ddf90193d078073f040a2d11a41b6fbac864a042ae007fb9c643a041e800a9076dc2e8287f2428ad27077d0ae0a494282f0adc81dff0a9b01db55bc07bd41d16068072fc28a3073ecff428ab10286b7c1e690a5fc1b200ca421804d1f2bb5928106fac00b70a2802ac29220a0b01eb8183ae99201073c429300a50adb81dfb0a9a00190c84144287a063072e81db05b7073d8a98bc42b240b11e7cbed75a041be7074ecbfd8b041af806be41afa0760a1881bc78c00a60a3f4282707acce0b20a1dc1801cb707b0a3ec287b2a32c40a18c79cd0cba648043b29920106da8fdc1bb1001f81dac0af0a1d0bac80aad49b42a5dc8b00dca9405c072cc1dc28828f90a08c2b66077cc2a60076a56c01ee90a3dcfc4287f4c2973643d72b06ebb5928106ab432e90e01ca4d72b041b640eca438041baa3f0001f028f307ff41ea91160770ad801ded0a8e8b902a02873073f4283f0a1c4286f076a6e729928108283830296c4018e7073981d7c5fe0648000a60a1bc9dcb882871073ecad86edeb4292206ee800a50a1a93072a899c1e4296c2e10a1c01cfa0a0f028f007fe81d02b3d077a82a37063ac1da05a70a1b8fa01ee60a3a828760aae41bee (cond (Nat.blt j 44) 0x10a6c82ba53270a2d81d600a28828b40a2c10b81f2c2e00a2f0e8029300aeac1e3a077c01d280a9fc28e60a3901f32064c429ac07bf01b7707790853224193e0f617b2bdd6c14a2070cc30708cebd985e91ee5ee199ee7b212810a1e8e8400e80a2b45182f10ac28b92c1bb0078dc2a7c07cbc29a907be41b740a2c42ba8074954bc193bec8f75b041de2077b0297a07ca82a673230a2c81d3c0a1f81f282bc37c3a8d8ec75a0403b720412755f1076e02872064f02c02c400b84270a2d4390706eb01e330a9e01f2b0a6941ef506dc01dbf077a428bf0a384292f0a2a49f09c81b7e3a500bfc38c28ae074e0287a0afbc2dc1de80a2f019670a6a81e320a9dc19294260a2d0606eac1f2a0a6901ef406dbc1dbc076f8297607c982a650a2b02ba30748028a80a2a81f242b83780a4a14a91bc1be3064d9ec418828740d7d01bf508e91baddf43a41db60a1c02b4046607137a077072002d41de60a5d01f240a984384406ea41e300a9d41efc0730aded09028b207ca029a207bc81b6d0ec0a2a8bf41b39076f028bc0a4a828a60a2a01f222b6376061f41d01961dcae75b05707bd4de01bbf06b842a3a0763a1baed84a041d000b20a49c29290be0a29c28a32fa4210a2bc29c1b01ce368206de82b7e0778c1cfb0a2ec28b947606de10f5095eb01bbe63b06a0a1bc0642b02c429a42f90bd 0x50941e334240a9e0abd08c97fd5b30118028ee4c1bb93390fd0a3a01d720a2d05e81df4073b01975010fc28ed481bb80fc7c1be43240f00a59cce028e7075c428b30a39428e1075941bec09c901c2006ce56881c3506fa428ad07584293743e0a12e90799c1ba80a7842982aae064f01df10112b83690acdccdc1d6406fac293c0fb781be33230ef0a59828e41c2aad0aaa41e660aecc293a0a4e0e97fb2ea241070889a4297c06dc856713b50ed3214e81003e028e1074dc2bb00a2f42b7348f7b2b9ec86a043bc99c0641fa10a8fccc83d828e1075ac28bb3bb060f58c58c800f5601bbd0e90a58029bc3310a3801d6a0a2b028be074d828ba4380a3981f3c064ec29b607c981ba1077b8ee822e23c60bd66c0a6e81f428e8064d42801dea07f010dc28e50f45c1bbc07cec29b507c941ba0281bb007c9c1f7f0a8f43a0293d0a2f4b9428b964c852a058ac19667fa0abdc20a3a81ba50a5bc1bb00709c1f60064077a90e81cf8010d428e30f2541bba07ce429b307c8c1b7e0a2ec1d330a2dcb842c0207cfc1b38077a41801cf7010d028e21c1bad0f10a2e8b882b41abc22106aec28a0003c028b9074bd306ee10cc28e1181bac07c8c390293932c0a2ec1d650a29c28b50ec85280419af00ec864043b2192017a7782c01baa0a92240a3802b00372d80122d0b10b2003ace06ecc2fc2936))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x403b728010ad066c828ff070fc19a40a59da8d8a019b80a7c419a506ee02abe065b01e2100912b06e06fccccc184296c079d02aaf07ce828f40a3c028f236746e0a3f01d6a141bb707cf029ec07dc82ab9132e79d6c14b606fd49e92067b5a9c037214c1066accbc28ba068a50d41b703ea062a0fa4012806b06fc11ac28f906ed01f390a594296707ecc3f029730a3b42b2c2774782b606f881ee73e90049c28f007598506a06fbccbdd0a5a01e700aaac1f3e46a0a3e01be30fb0a5c829ee0a3b02bbf078901e22079c82ab907d8840689cfa1fa830acec1c28070e81be10cba638041f01d610a6808dc2fc28b70ab07ad429eb06e07a06f004941a01bed32d0aef41e700aadc30a64680a3d9b06f841f380f90a3b81cb0065e02b92c42903a028f80a2d81be20aa260003e049028eb2bb066982b28065dc04660a3d1906efc48c1981beb0f70a3a0cfc1da6201c3a15f7510c6801be5065d82b614120aca773b2e681001901fac0a9a84841be90a39860dd6d8e4ca570a5881e6a0aa941f380f50a5b0bc028ea33d4640a3c81bad07cc829e20a5803e81f6823b2bddac10aab89bcfa81db706de0eecfe5ff0ac400ff0a3981d2e06206f9cc9d50a5801e680aa8c3cc296833b0a3a81d740a2d828e4075a118828f0065fc03b72101081baa07cbc29bf42907d9419360aab029a0073b41d25 (cond (Nat.blt j 47) 0x460760a3e2d8f1cac13250a2f4cac2b6c07ebc1e39066a958c1e2306bcc1a6c00b96460418790b0b41fa60649c6067e3b71c42410a8b42b32cba871904051206159c32d7740add0cad3c8186b3480a2e4407eac1e35066994fc1dff076fd1a81aef6ff56013b16d070f81c3b07e8c1d21fedc7190614b1c6c101a71e6450b0b42a3a0a7b41bf607ee828a6074f81d3a076c029b653a101f32472066c41aec0ed8638041e63075bc20a4f5b8419b442f066e01ca307dfc29f70172ff4e842e0a7e0187046e00e5996c2a3707edc29ea0b0a0c8c28b3077cc80a3ac29f70a4ec1f7d0f317b0f00a2dc1fb506ec41bb000f68c901864081fec0c03383b6074ec29e801624d54c902b6b0a8e828780a29818780a8d02a30078b08d41d26164064e81bbb0a8881ce2073e01cea0feb63807fb7086413be5ea00b29318becbe8c842b684ee073a4293552e064dc3081db70a28c2a31078a48c801d23200ad9c28e60a2b1ae14c829ac0a8c01fb00103819e50aee41a20071cc19e44650a7b4040f0ccdc28a0fdc5329042a2d5bf0050a7c001429f3005341ab80050a7ec0201f7c00807df401c1fa200707df40202af90070abf00182afd0050abf80102aff0030ac800082c3f011c420028fe369075d84b428f40a3e01da20a390cc048429780a5d818c1be92c32e6066b41d723cb94be81bfd4b14b9 0x107d901cbe0a2e16c01c7452d072bc19f20a9d81ff6001c41dc1e41ccd942bac2cef418391c1d3928292b142a750a8a028e30a0d41d75b96c72b05606e91108cdc1d2a481db4001d41dc1bc1c81ac91430a9cc1bed07fcc6201837074dc283355907ee428bf0a8981d73076ac1d770a4a419ea0628d1a58e6a7715281001a81a01b41c81981d41c07060d41d3518ec828b30a3b52e41af23353617a807efc1e69078cc19ba072a81b23069f018aa07edc20a9b41938157071bd6001d019c1941b01a41bc1c8d81e9c1e32181834074d01e68069ec50a3b019b9062a41fb607ef81b220b94308041fef0a0bc37215201414001c41901881a41981b0cf5e901e2f0c1831074c41e65069e020a3a419b6062981fb307eec1aff4b506bb8cc41ded064d01b204c2b603c006806507006e06106d092d01aed3305c307ee81e6406bf81d3e0aab029e806de81fec5ea0a9a01e24077b018b10a2c828b0068b53a81c6a001801901b0cec2ba23c3081e6326c30197106fc82c3807494cbc1e23077ac18b07828b10a2bc1a2c4e9071a4006c0a9a829f90a2f16001ac1b419cd07d079b4ce42ba00a3fee531cac1067c025084201182c3a0b0e02ab50a99c29fa36d00964260428ea0a3a01fe6075982610c20106dd41da5079c428254371cca218b1c6c1b3d862a04064189b5c19818418ccc82b797792eb)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x10aadc1c6237f078edcd41e731eb0aea01cf46a161587f5d0c241fed741904186e4600758c29c00bc0b10ba0ad07ac028380aad01c3f37c078e1cc81bed0afe4282606da818c1cae0abe02073c41cbe072b44002e42c02e01c3e06fb079c28370aacc2c6f0a3dd8d3f6148641075c81d600ecb638041cb20a307a85b950fc00b80a90ad07ab01c3b378078d1cb8790282206d981ced1428baff6a681467fda5219041cb7c9eda5a050d80437466fed71090694b5c6c10190a63750af882062e8286f07785f902a60079f400a90ad602882842942b82c02a82acdd02be136e4f20ac106cb0dbc1fa10b2c4db9f916341fad061a0e061842a7f0adf828e906dcc1b41a3e54b07fe49981ea3067d16b41b3d071f4283506ee2cf254a8106ac1f841e6c00ca823041ab40638870b1f828290a09c2aa5067ec18f607fe694b1c6c1064210806cf694a81542871b041b6c93a542a04007807f0a50a707ae41a27067d554f0436210a053c0a001f8288d0a307907d0a507f2dee8da4d90c07e8c18370a2fc1a34edc8219042ca6b3dc72a07b721c6410adc41801a740aecc2a7e0a8c5eb01ffe2c1a22067e81bae401bf80a0a825948201103bc1aa8b3ca52a054aa1c281001e41e01d78062ce98b1c6c193a652a041ba5071a800750780c1b01bc1e5ec0cfcce80372cc8107de0182c0a2d01a295f7 0x40404902b110611223060ae941c7a328071e429b00a1f86c05940302ad20fe12320180e0a5cc2bf21284f10a2ad30096524042864070b82cf70aaf81c707700700feb9380618b5c6c14ed0070a7079ac0181e6c0053fb0060a9d00142ce2005077e80143dc29650040f60a58000c3d428730050aa940102af10030b3840082ce2003c81e83b4f0e30ef0a0f01ee606e803dc85219041e690acb428337670aab5acc1c3f07498292f003883843a43943b83a03c0d0600ea07b90a9c1a340649040ab902a680a9901f220a4f0296a0a581d981e3a074c42bbf1fc070841a3e27a0b09c2c2d53907e070f81ce22aa06b786a62d71b06cf298a81003ac3883b42f9d2839c1a3106484283706dec1ee10b2f828690a19c2ae51c1bfe071c01a3b3ad0a0e41e69063763101d22072f9507aa41cef061e81d36dca8719043b72ce010acec2abb0aee8287106378d501b000e80bf0e01c2866101ce800b953004ea82ae13ec20036d4dc13400b80e70e40e20bc0aaf4283106dd41ebb077bd9941cb3078c41eb907ad42bf80a48c1c35072e418780aa8c29e70a7ac28292aa07188296322e2a946800c9632043fb18e01075a40501af100fedc40400e20b30bc0b70bf07194032d8d01079f6cf214a8107ef87b01a240a0a81b6e07ad02c740a3f828fc1c1cf2075981d200aa6ec466002d02c02e81eb3) (cond (Nat.blt j 51) 0x11c4073b0007307a16e241f41f05c01ce30738428ea0a7b01ce50739800c2c3e0030a9c80141c829bd007074181c2c0070c02ea1c410061640a1ec01458c28aa0060b1e00181b0fc40142aab0040ac800101b41f6b00306c641ae20044800c4e0192000213562f004d81a81a41883982b950684c4e01941ec4c84f948880ec070f01cb40a3e81e6e075c81da30ac07407f852d71b06a7615281cad854a06cf290a810dbf1ec0286642a871a043bc0702a03804c04e01904cdf0753418018c4c820e6072b81c36079a028f4075f428e0075b01b93f029829e407fa81c640a1a82f5eb81d794ee06b06a01b06206313538194184181c1370741324fb0a78d50f5cac106ad81cee07cfae7b5528100ecb92041fea522073ec254842010abc7fb5486410a1d0036148c1004a02063c100c012a06c502d2407fbc28610a6ec1c7d005601ad7504a5307cd93f01aae063d9df032e952010a0fc1cf40b488500207c0658000950ff06a8c04c19c2c84943fcf0fb07a12f0b2b93e1bac768286c0b3fc2ae86ec06e9c1cf11830720ecb938041d3c7c0443e44a02c048c4814065284893403e8560286a0afbc0250c0810a38c30750b2f41d6c0a18c1c330ab8c2cfc12c4f5063bacf218a81101c316474f31ec188801922075f00382b4481024d0f70950a19c2ae10b3e818ec0b2b48ed3a47fc5075ec1921 0x10020c5d819000ce4d900358282a003142c03840082bc29fe002))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1418 : CC8.value h 1418 = h 5 8 10 := CC8.value_turn h 5 8 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418, v2493]
      cases h 5 8 10 <;> cases h 9 11 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418]
      cases h 5 8 10 <;> decide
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
