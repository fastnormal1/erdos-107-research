import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,false)],[(2253,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x107900fedc504007700edcb504013b00fba9404013900eba9204013700dba9404013500dba9204013300dba9004013100cba9204012f00cba900400b000edc800400ae00dcb870400ac00dcb850400aa00dca870400a800dca850400a600dca8004006c00eba8504006a00eba8304006800dba8304006600dba8104006400cba8504006200cba8304007800dc98504014036e614100400da9850400840190ee00ba9840405c02ea604100400edc7504000000af0403b71cc101000ba8770403802ea1d4100c00ba8730400a400b987004006000dc864040780372188100400ba86704000000bf0402ea194100800c87600401802a1d90100400a8762040000000f041c80261d901002ac02ea5501002a402ea548100a00dc8560402003721501001a00261d5010028402ea508100000033c100dc8420401803a1d0010047c0261d10100000023c1008754504007600a654504007400a654304007200a6541040070009654104006e008654504006c008654304006a00865410400680076541040280261cd010019001950dc10018801950d410018001950cc100000007c100987240406c019509c101900654250405c019504c101200c32150404001cc854100e00732130403001cc844100a006321104020014c8441006004321304010010c84410000001fc10032103040000005f04000013c1 0x10079c36e1da01009c43eea5601009bc3aea5601009b436ea5601009ac32ea5601007b03f72160101d0dc96580402650ba96580401e60dc86580401b5226098765804023f0fba94804023d0dba94804023b0cba9480401e30ed87480401e11ba0dc87480401bf0db87480401bd0cb87480401bb0da87480401b90ca87480401b71f20d98748040084dc01b41ef0c987480401ab0dc864804010690011d0075437040086b00086f001751e609876480401ff0ba95480401a00dc85480401fb0fba93804017c0fdc83804017a0dc86380401691ba09876380401f30ba95380401740dc853804016209865380401ed0ba943804016e0dc84380401731ae098743804013a09864380401e50fba9280401e30dba9280401351a609876280401bf0ba95280401600dc852804012e09865280401b90ba942804013a0dc842804013f17a098742804012609864280401b10ba93280401320dc832804017209873280400fe098632804013009843280401a70ba951804012f16a09874180400f6098641804016609873180400f20986318040124098431804017b0ba921804013e09872180400ea09862180400fc09842180400e713809876080401710ba95080400e209865080400f7132098740804013009873080400bc09863080400ee098430804012a09872080400ea09842080401260987108040) (cond (Nat.blt j 3) 0x4e96e10c864100e8c6f7dd0c864100e846ef9d0c864100dfc6e75d0c864100df46df1d0c864100dec6d6dd0c864100de46ce9d0c864100ddc5e5d90c864100dd4de1950c8641005a7fb66024100ab7fb71c24100aafb72dc241004e7fb21c24100ae3aea1c24100adb2ea1c241007dca8fb71d82410049ff9d9424100497f1d94241007dffb5d0241007d7fb1d0241007cc9e7b71d0241007c7fadd0241004eff1d90241009cffb70c241009c7b72cc24100a832ea0c241009b7b71cc241003eff21cc241003e7b21cc241009e2ea1cc241009daea10c24100ca83a5d950c241009caea14824100396dd948241005bff9d08241005b7b1d08241005afadd08241005a6e9d0824100bf02edd9508241008cfb70c82410048fdd8c8241004871d8c8241003fedd8c8241008affb704241008a7b72c42410089fb71c4241002d7f21c4241002cfb21c4241008caea1c4241007ffb70c4241002b721cc4241004871d884241001fdd9484241004a79d0842410049f1d08424100496dd084241002ddd908424100acff8c8424100ac7f0c8424100abfb0c8424100ab7ecc8424100aaee8c8424100aa720c8424100a9fdcc8424100a979cc8424100a8f1cc8424100a86dcc84241009fc2b5d8c84241009fc3faea601009f43f6ea601009ec3b6ea601009e43b2ea601009dc372ea601007e03f721a01 (cond (Nat.blt j 4) 0x14baba654390404b8c8654390404b6b8654390404b4273f7654390404b2271e7654390404b026fd7654390404ae26dc7654390404ac26bb7654390404aa269a765439040271fec87290403f0cba87290404a4ba654290404a2261f7654290404a023fe76542904047e23db7654290403b5fedc7190403b3edcb7190403b1edca71904023ffec87190403beeba87190403bcdba87190403bacba87190403b8ba8651904046cba654190403a3fedc3190403a1edcb31904037fedc731904022dfc8731904022bec873190403aaba8731904023dc764319040225fc87219040223ec872190403a2ba872190403a0ba8521904037eba8421904027dfe7421904027bed74219040279ba7421904022bf764219040229e764219040227c764219040225b7642190404241e376542190403fffec32190403fd339edc32190403fbfeb32190403f9dcb32190403f7ca932190403f5fc832190403f3ec832190403f133eba832190403effe732190403edfd732190403ebed732190403e9fc732190403e7ec732190403e5dc732190403e3fb732190403e1eb732190403bfdb732190403bdcb732190403bbba732190403b91a5c8732190403b7ec632190403b5eb632190403b3ba632190403b1c8632190403af1bdf7632190403ad1bbe7632190403ab1b9b7632190403a916b76532190403a7c843219040 0x405b2649871a0405b0549871a0405ae529871a0405ac429871a0405aa5e3329871a0405e4654871b0405bf632871b0405bd532871b0405bb432871b0405bc37b654731b040379652731b0403b7642731b0405b33e1632721b0405b1321c70b040371765c30b040379871c30b0405ab321b70b0405a9321b10b0405a7321980b04056c219870a0405a3321870b040363652730b0403a1642730b04037f641730b0403bd621730b0403e7421730b04057a339654710b040377642710b0403a1632710b0403ab432710b04056f321710b04032f657310a0403b9427310a04032b657210a04056a546210a0404b2fedba890404b047fedcba8904047dfedcb790404acfeba8790404aafdba8790404a8edba8790404a6fcba8790404a4ecba8790404a2edba8690404a0ecba85904047ecba8649040532fe86549040530ec8654904052eeb8654904052c476ba8654904052a2e9fe765490405282e7fc765490405262e5ec765490405242e3ba7654904046cedba839040439fedc739040437edcb739040435edca7390402e3fec8739040462eba8739040460dba873904043ecba873904043ccba863904043aeba8539040427fedc439040425edcb439040434cba8439040432ba86439040430ba854390404e4ed654390404e2ec654390404e0eb654390404becb654390404bcca65439040))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101c99972e128101d96ca84a04072265ca84a040665b2dd28101bf9972dd28101596ca74a0406fa65ca74a040662a86b74b040660a85b74b0406f4a65b74b0406f2865b74b040679a6b874a040677225aa1d281019d656a1d281019cdba996a1d2810034a10024a2019bdaa9b999661d281017f7b73dcec1017ef72bacec1017e771facec10129f21facec1013cf1d3acec1013c69d3acec1017c772f9cec101882ea39cec1017b771b9cec1017af7139cec1017eaea370ec1017e2ea35cec1018ba5b720e81018b193720e81018a953720e8101a999532cec1017baea31cec101a899531cec1017aaa1ee8ec1017a2a1edcec10179aa1adcec101792a16dcec10178aa12dcec1019d9952dcec1016faa1ed0ec1016f2a16d0ec1018d19261ce81018c95261ce81019b19521cec1010a5d978cac10109dd970cac1016c2a1eccac1016baa1accac1016b2a16ccac100ffdd96ccac1016a2a12ccac10129e9d2ccac1017f99261ca81017f15261ca81017e90e61ca81018d19521cac1018c8fc5951ccac1012ae9d32c6c100fde1cf2c6c1018a5ccb2c6c10189e0cb1c6c1018950cb1c6c100f95d970c6c100fb61cf0c6c1011b5d0b0c6c1017f5ccb0c6c1015a2a1edc6c10159aa0adc6c1017de0cadc6c1017d58cadc6c1017cd0cadc6c1010fdd0acc6c1017bd4ca9c6c1017b50ca9c6c1 0x101e9aebfb628101e92ebfb2281018af67fb228101d9ee7fb228101edb6ff7228101ed1df2ebf7228101deb6ebb22c101d836a7b22c1017ff67b2e281017f767b2a28101dcaea3f9ec1017bfb23f1ec101dbaea3f1ec1017afb23edec101daaea3b5ec101cdf72fb1ec101d9aea3b1ec101ccf72badec101d8aea3adec101d82ea371ec101cb7b73ddac101cf2ea3ddac101ca772f9dac101c9f72b9dac10049b6a79dac1004932a79dac101ccaea39dac1003ff27ae9a81003f727ae1a81003ef27aa1a81003eaa7b1da81003df27adda8101c9aea35dac101cf32f721a8101ceaeb721a8101ce2e7721a8101cd83baa7721a81003b2a771da8101c8ee761da8101c843a2a761da8101bdaea31dac101cb2eb72168101caae772168101ca2a772168101af7b73dd2c101aef72f9d2c101baaea39d2c101adf71b9d2c101df31979d2c101dead979d2c1015dddbb2128101dd94d5d97712c101afaea35d2c1002b2a5b5d2c101dc29975d2c101bc29b72128101bba5b72128101bb2d772128101baa5772128101ba1d999772128101bb6d761d28101bae5761d28101d819769928101cfa1972d2c101cf13edd972d2c101cead97212c101ce13ddd97212c101a82ea31d2c1001baa5b1d2c101ccad971d2c101cc29971d2c101cba1971d2c1001965b2e928101ca9972e9281001865b2e1281) (cond (Nat.blt j 8) 0x10f27e1b29ce810fec85805cfb23adda815f50088818300dca8480437298e011d4c03f6596017390adc86eb3b0404329bacec153495a632a040060a037299201390ec7ac15084201560ba6421905ccd9690ca817285b0ca4eb3b04fce5b72928109643080406b1008652104021948c135be002e188816e55af7fb529caeb76a06e99482416c37299601142e006a56aa6b766763b398cca07d2d9ede85a7ab30625face958c5b85495923723f3e5175067152cc03adcd411f00b600c8731061729ce817204f001a85a9998ca62f18777d59e9c863700ca86204e81af148142326f067c00b7323049a5bf42614820157c326019f5a898fc662b00fdcb4040372e54177741e84032a148177c6307a400ecb8004dd5ad53e4d3b5019f41c98c9991af98b98e9e99df0d61590e1766e82d4b09a9c732a06a531cec1220854c73b040250c9014826150a0147b0942108057f17daa718ca811e9015a12d10d89a8b88a095421804b2ff019cc1876624394e85b1aa93b82614ca016bd77b7710fdca980419989aa571d2c162d380150c98100954340400000bc14fa4f0009542404254c820109521080617190e810f22fc0fdc6580568594b1c6c101b5fb0fdc748043f71da010754eb3bd17f09543280400619fb7eea68101ec36ebfa2c101ebb2ebfa2c1018d7b67f62c101eabaebf22c1018c7b67f22c1 (cond (Nat.blt j 9) 0x438118403b29941062c881f44ae5ec12701dacaa419366197b300a87500418aa6700e1b29d681273062bc500a981a10c9bd018aa064cd559ec003b29d4166923d062b43fb21a010dc652804dec8520905dd8306d16e0dca8580402a0060f0980192d3d0628349a19897d13b11a079210adc2c100b87130402e1ccc17ab3a37b5096532804014c808156f65cb43a050cadc2c1c84e73b05ed007362770649061c2fc32a14a0177e061c85e74b0403fadd4163601cd49cdcc956908c18750609d6141920096520805df02e98c00150808142beca854904981de18d98e019ce13c01cc5daddfdbf5f9dcb89bd13ff6bd4c02dd0c414681f80fec768041821414061bd0bce007432105e90c800321ccc162300a8733042c801d0c0413ab4690a6095430804150c82012ebfeb3209049b89c09b329facec10620f395dc74a061729d2810650fed958049bb67a9da8100400fecb404fbdfcc3fb2a60107a1149807396fc00b743504aa08b02a818b657673201be9cddbf5cac8ec02a1d501063bd3a018e2060f1588029d0d41563062e402a6140100b7631054e59e41cf2a3adec109821080402d8c9c10635f200852170538c02a1494100521000418ec0a782a531a042594420100853140402a14dc1a85eb3b053f8260c82013c54a32bd0dca868044b81f83d83fb2560195ca74a0400ea865805aa05 0x47f019bb6300954318056c419a937f062958fd67a71730601230b2feb720904f5f8d85e73b04199906585fac183d0dc5408041a1d991bb27ae168116a583fb252011673ee94cb63a0407e00e006f071541dc32e9d601171645a5b94c060d589460e807d13e1e9064f4ba470fec658055329ce81178667663062c6eb74a0419220dc64380407b7066e8f16c1641d4160766062d1a802952d1ae87b829019387ec0dc542804217416916a785b418ff7790626f53bf46956316c2bf6310610018704c28d2c802150c4154cb63a0443621953298e810f31eb01aa95e10f0ff85a00060a4dad79432e196017721818fc060a9880007ceca871907b2a1ce41061c41825367feb710905781db8eeb21b9cec10609407787a973806299df1d91f2e62e42e2062a81803fd300cb862051fdefd88c4dd01660964328054893ebb2190e410faeb8f76b05fe0612e0954208050a59effadcc2411a152dcec12032950a0101dbd606284af43d93ec3d01b97375065d97ad6d7fadc864154a873a072179cec10dca54805e972bae1681854b72b0406265fc7b8c86e74b040065e8f2018e073a0dc6538057c4412813412912b12a5ff12c12d2ab429652871b045eb8710904032e4e4feb8739072bae1a81007ed2d57cc4b8000ecba5041c8186300ab9cf0025948817b37b714032a1c812a82a6061b003b2a141)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x16a462816442a1753661742a400b76350402dd91416b27bc6e2062d068c2cc5f58e99329ce8106685701088ff85c4a805c00064cc18296ff00ba743045062b90a9cb84b57f0390df95818f85bcfd85b818f627807336a00ba72305fde1b29d28186ca72a0418a5063852852ec5f00061b8182c0ff064b81a2767c6746665fe3ea0694202b61828dfd02e42a018ae12c062b0f81ed9d8138960ca8428045e82b1dbc2985a610adc6c146ec9eb84a0437250a01001a225f93fb6f57ff523361065d44063c402a1c4c1feb8719056e49b459058c06f233e067883dd8f99b1da01fd1c02d4c6056aa47243a0cb843806572d0e81eb8f74b044fc9a407f806288ed0a32a32813e06b07f268c64e73b07fae1c2410dc64280590a1c6c116b77e4a2eb8f73b0432e0ca01001a210c95218046d2572a12811b03ab061e4033c060e019fe4e00fe0ad063f01bc1c3b2a1c241126062fd18418736e30e80700e04f762fca8e76b051ca8e73b0656a19281ca8e74b041fc18257b943b0a2652870b0594e1c2c110acc2f8187195a843a0469c0254c9011a900365482010d95308044da56a0ca81ca6e73b04fe858e572e0e812ff12522d0018280b816dec8543904039d0d4166c783d439018620b7fe7320904007e12516901f85f98372552010e807707975dd018e2062f895e856e56c56a3ba0679419e3 0x100eca550426b1238060cc182d064a44940062b58888d9e20390ca8036d9501068b418350f7dbfe76a071539cec16bf0018780639818a913f066a97f8b9943e61ff16120f904e890e1181a7f6f46e6060a1af99d91904b2d531cec158186b232c8fe76a05aa88c180db5428042f4c8f6ff21681060b801fb063f51e59a48e44848c5e9dfb773f9da8123a1624f000f8cf8818b30629c7e4187100ec87505689513706688ee819fe064d818e8060e9b0096502044d7b2a58e412bc73e43c00e76350476f562555c842e58ca0123e0f70fdb95804bb6e771da810f6063b99e0795fe9fb018f4dc7fe3b045c40061f8300e7645057b5bec8d80061984b419783b41ed3b02b43c372a52014526f14c52340f0eca64390580818ee46a76c0f24fa00186312a065d41a6a6bf6610f794a872a04301bfdbd524400ba5428043d59cce1fa7ef00183e062b05c803fb2d8113d1200a800ec873051065f003f2e8c122f539065b403fae9c100fe87504e9ce8d59c780a9f2eb9dac100eca6304372a560100ba654042e994e013a06e00ba53280456af67907cca5e73b0729b9d2c10e70ba643804391bb87fc0062c44d818b94350ba7370bdfea6439053902e990a01001860067a45803bc1dc3c43ddfe1fb0288193a0b50780098540041c818710620fd08006180186c061e0626815990e9018e0062d01a33) (cond (Nat.blt j 13) 0x4b062840063dc18e60a9061f9d00ecba7043fb2da010750fecb9804f1717f93e90b9542804a80aa09f1b43066812a3720fedb98047065adfa5add5dd5f419652a953f0ba65280436d94a01136eb9dac1634061e36ffb1a81001a85d81a361ac0018bb063b09d448c1b1cddca45bc1941f419c180da46061d40063ac18fc274122008763104196554a863a04196273607ab54c63b04d9418dc061c76ffb16810018b50639818ed066068e9ba59b52ec1ae606af1cc5c8c48dace56a1ce814a006aa91a818a87602740b95328049e8516813b36306684193f0063201041868ec86209049b252a18a810699818aa146008dc1abe060fdbd49a9e26806eb9dc65a06e531cec10629c3f6e5201dbfecaa040062a85c419bc3f8231067801d05cc03ae99c164fd45aca62f6212cbdc3fb2d601064061061a026bc4ae06abdc91a991d019c187c263060f81838064d04c000629c18b85ff62d2ef0cb6528041ac03ae1dc123f26b2630ed068dc484491c94193109eb59ed58548c9b4022c066c8192e4706f812754cb73a06e1b9cec1dcbfe7b05b9c006ad09bc9909941aaf1396b4067e8187426617013c26872c13d2677ee56400187f166066c4fb48985a0f3eb161202064a5295e9d9d49944b48f54d54ec19232671394fd067e45bc0061f859419b06242ec68f06a95be9bb19f11a84c88741872134 (cond (Nat.blt j 14) 0x1001b7132232c6e7063ccbe43d0be8bcd3cc18ed0b04e1012b92b52983fc18f40b30feca48043fb2960126f0714a606ba01ae6066c819242200b00f006258d00ba9610402e5908100ba6460462b20ba42180418eca4c632a043a803b18d41069062e8183ca96c32b057b418804a347c00b964405b7ef0b9432805d5b07260654fa94a873a043908ec19ad5f157f061f40064b8ad960bf6603b00e51e7066f06e46e819b218aa56bbb190864173b723db9e76b0419b64f6382d50ca013f9b5dc64a048942e5dc002b1062fc18a1066d42e9486011b0062e019b2a5c732a04182f0bf5e1062a419e7c86e32b040064951ddc351c41ab30e8062f41f018ef07b0bb067ac2dc8e803b2e8011eb068d91c8aad1b803b219410658c19323a73a50fda95804fdafec6a0470608d8dd2a590a0c2c10fedb5805cdc2d508201b5da64a069930cac1001a6400a9833043013fd3e41b206f7011882e590e017b5103061956dc70d54208048f8889299ce0046643f0b96428044955a89bc2a4825cd9ff25aa0ca815ad0b96218040066d518801d840415b20b96108042925aa0c681a96c83b065aa1ce81ec8310905b856cc0063a90f01afe064802b418a20611881c1ed0e162b017824182000b965404fbc42b82ad06a2ae77d1a21ab2b10a3062f4dac90c69818375ad2b07750b60db653804b3018a200824a 0x53fc5c0196564fa5bb41a377fb00c743504fb018202e377006b881bab06ea49c8f2ad068a02e594a0136500964200437254a012ab4b35750689c1b2342b2782790e90db952805389a8819622802a55041b95c74b04391a90196606ad1090186c12695cb84a044809e5fac18b906894a810f6e179d2c1ba5e74b0432e14e0100ba650057e596a10e81277013c41bb3067ed2a41af926f26e5f3009652404db42550420123f362060c57dc3fb18a010e00962108050cc19e70bdec84109052810e18aa1068100cb6220403ae994100ba62204068990dcc193b4e10819f147f6f5060b4d900065d019a5419376372064e9381123b23c2a9066c1ec83ee4ca014e144196b2e2136064ac1aa9327262253064b4dec2cc3060cdbf6eb71da8132f32932a32b32c32d7a601ebcd80cd402550c81060b81828060900254c98100b943406a7190e81477335b9dc74a0509819b40bf7f8337333062d98c004b7065b4333a060a418237ff066ed1d6e1b9d2c12c0065e9bcdba49bc1a31635cb872190656a1ca8112632f3225e577bcb8731904c8019f02fe7b40019654b706de4a367363064ad2c43ee552014b20fba6580419b50fb9658048a48a89dc49418fa069e0bd88c52b0c9c18f83311ed067b9bb1ba1b889a019be1828829418fcdbfec8a0436e19601cb8643906e1b1cec106789eb018be5642fc))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x153f53e0611b0066941e5095cb41a77060dc035d0d41428060e8185ec13d81a2c6620c19a66e64b00ee12c46e0ab1a106ba25aa10e813fb665060c4384b992e4053c068e019a242672a069d018387d3d01b647ae2a706c81bd01bb40f242a060f8c841b3e06b81006d81b881aea066d0e108cc187e065e818303653b2db8fe7b047e8036e1901107e15154809cc0068d419fd06fedafc19b1065fdead08dc9c1a71060d5c4f10689d8f41b612a4062c48901bb16391a147f248f82069d4898eb01e4ebc0068d14e1af81ae62819b00ee426726069c0183a2fd422060d01b3a7aa06af0c660101976060b0d84eb85b47de56990a811f549932dce814fc26f001a315357a763d06b8c7066b43acffdc8c1a6d060c5806cdc1ab92418ad5652be4b322595a432a04ce8898bba6e73b059cc36e9920133b387c07b89ad14ec0fe6be014c41a2d6b7066e59065dcfedbfc1a69060b54066a4e84bd32979d2c147606af836e596017a127a06fa82594c601062987e4390ff018302f306cc01ab2eba7109053d51dc032994010fe06df196a10a81698cccd8b4a91fb194eee939cec11fc4e666a6b63330f50f61ad971cec12060feb65804986d939cec1001a2233c2419647fa32f134642a71b0419730db642805ac03bc3c2d931cec1b96c74b048ec0ec8421904aa4ca4193e0019fb066f819b9335 0x13f3b54e73b04186b1bc005fc1a2e3469cfc4186a1b017d067d8032e954100ef07dc19ec06db01b6a0e07f86a677406af91c018a24c6070b18801a28864c73b057a57f5ee51cc18a706ea61b2dce812ba061e11887846c81b2e067c83bc1b701a50f51720db864805cac1a419eb0019e6067801abc2b8001a603b70709418bb3ef5e5064f4f00ecb8704f88df50c10b03d4d8c5b2e171cec13e5068969531cec13e33e60db8548043ee952010094326040250c10106590183c0e8009420004f8819e10fb92080419bc066d2eb719681b9c632a0771bdcec1001a70070d81d879419ba0ae43e76206ab018700777e667406aa01b7606be01a01b3806ce8600eca8704bc108cffccd94ac2bc19f90679cee02d0f8c02e551013ef3e5062f818b46680b0069c03ee90e0113f0b6dbae74b042fc19b80be001c310711e0066d42a5f859bc23ec3e13e22b60af067c4f94ae801bf066d02a10e1cf01aa6061a90f0187006dc90067c090679819b6080068f41a69089906bcad51ac8d802b306aa048819aa06180dd520c03219141069f48d0182746900e82132dce810691770db84280419b6b84c73b041b33001a622019e82ad0ea06a886dc19ac0a042c734069f8183e25bb95f83d84d138ae575d2c100c843504bb7b210c641060dc150c420142012606bb019b695a831a043ee54601001a3b) (cond (Nat.blt j 18) 0x11ae06a7a6100061b4193d725ec8f74b041af6001aa95fa069cc1b4186b06a06ae01839069f5ab4f4242ba7e767506ba5bfc8e81b7f541b334bb063d4197f06cdd1e1257b5790fed65804ee504200e70e4201be8ba6c73b0418dd0dba658041816b9fd9eca6a075bb292811c3590ca01964a83b058d8006a841aef06cbca06c84186306206ac01831069d5a9473fc2b24b77bf06cac18f33b823206ddcd069841a3f06ebc03fb2d41776096e16c152a300ca836590a01a64b73b0767ae9a8101ee41b250658dcb41a2906c8fb23dcec1001a7906b9c1aa55eb75edda069b59951a01b27fec8439055a01af84ae06c8818ea6380d54328041aeb06a981c65fec8549041af0060999e81bf03ad227060e01b6cfec71090529c18e1064f43b43654860100d9522040365490195cb74a04a9ccb94861c2c10054212043fb54a010d9210804032dc4c1feca8790436594a0133a26dd5eca4a054d55ee90b1c6c12f306dd836e90a01643871b041a26ba4c73b064a90c681016b56bcbb81a2d64a873a076eba1ac123503b23ddac1fec86390418e406ba80069b888019f506dd41b730e906085df51f51e5abc1ae7062c418ab701c337e36276295ff5f3063a52b41a75068c42a0ad0ff4f38a06bd469a56a18e810719c6abb2188641191ac18a12f04eb17b735068d436e952011ab00eba5506ebfb1681 (cond (Nat.blt j 19) 0x10da5328042fc02950c41001b3206cb41bf70755f307a06a07f62106e841c23381aeb0e5064d5dc419254bb32600a854504e3d006e068064c8cc4019084c1069fddfc1b2e00a8640040321900113e196a6e97192c13370625d3ad38b6a3b1ec12644e30a7fec731905607452a631a04006ca41c6c063c01ba2065c81cb0241b0a072cd2c8b072a0dd01bfa142f01ab806ad81e446cdfda700365910174e7a5329ce813e8534001b26072fc1c233780695b553d06c901bf70feda98052b803215141daec85a0436950a01072a43fb6120100ec842041caad85e74b041c7e36a06ae02c802dcc541862b71b0444bb5bc3273fd6a8d9ec84a041b770d9432805ca8cf8047106fdc1b736b354cb83a04d9c99a952dcec14ad375727521267066b436e94a014ae06dc81c8192c6a2863c71b0436a18a01426310a076a39cec1831b70b054aa0c6810028c1a7d060069ff72dc4241365da8eb7b0767adda810da864804fb2a32dda815aa3ac4a94f8332001b39356ad2d6ec84a056181b3c0e0070c81aac72c6f67b21a813e85a795d642a052944e9a8819e07fa33776e069d8e981be4cbd641a0599d79c032cc5411c062306d965932cec16fc67a00d641205fd4035d0441069c32cf5c6c106ef610acc6c15be001c403fb2141061b8183c7ea06d06aec1aa06786b07b24909caf4206ce91ec689557a 0x4ad41f36e3b1ec1dbec76a0592e1ce811e101b881ba9063e43fb5da01075a002190d41063e41a2f13352d775075d019eb066e5cee1935cec106d8836a19601a9d865a044e819f007907306bf81c949ca854943658ca0123dd9ec76a04036a50810fed94804012b062ac1bf106ff4192f7b9070f41ca7071e41d3106dd81baf00ca8670419f25418605a80fedb480499ca941cb4068cc193706abc03fb1d415f06f8066a8b72e6fa06df066003218d416e77712b62b12a2164a95c73b0419760b9421804bf652a0ca81001b704ff06fdc1beb124075a81af51f12ada62c71b054997b93da14b1c6c14f7065c560b42108041b34b4d852a054dceac006ea819f806fa00150c90152822f374627b5d864a041bb006bf9e994d36139cec1d86e73b041be206bb12c42d484201842c71b06d7610a81001ba2067c0187606bf026fc36d43e5be061e01a7406ef80070cde06e8419ef06efc187f505c81b2b073ec1bad06d803d4187506eec1be7063e41c270638c1bef520062ed6f41dd70bdfec7219057ba6c72b05b942a4b4ed201ae506af41aa706eed5298ca8100c8633043d3b1bdcec1ba5c72b076bb196810da52180400a621080538a18b1c6c1277001b360e9061a41bbb0709d2062bd6c41acb3018ed06fec2c41b750678c1bb3061cc1cef06db419b1079064e454bf00ca840052f02f530be))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x53b03157c6a1b2d2c1641d819b26bc060984b1be8594007195bf4f805904ac0074c019b80c1860071901d34067a8192406e8041341a4064881ce20ed064801b784e9067f019fa5ce453c57bbfb29ce416fb3be162129001d7b06ef81d2e73072e064881b7e000003f0418ff072fc3abb6a1ce411a07a0064a018fc06dd01b7a074c018f07744e506b981a387e24e43b2071f94dc02150801061d41b65071ec60ed9658043658860138da85cb4b05eb97981b60ecafb3b0406b212a0dea9ec01aa576a12816af4e60ff005e019ee06cf01860da7eb3b07b1fecec1fecb109041a1389a865769d28184ca32a05eddc943729da0101bf5d941b37063c41b6d7670639c18ed06d965b28ca8196cb72a044a87cb3b065b2cca8147b0678dbfc006aa019e4721b30b05de41c65018a81a227ac0fa2a806d88b9818e86286f06f22b300da9520418254b60b54218043bad765928101bd01bf8073801d7a264062983d92066d90c0b84ae8c0076321041c2b06395bbc66256230ae2e1daec86a056a03698ca010facba6319072e990e4111ff42ec1af101bb81b7c066c10a8aec607099290ad158819260f0160063f0806fe08f54e5888ccc2a4af1693b6e1ce410f66e30da6428076bb1da810a0fec730905fd818345600018ff201921075bc4ec1d7c067cc19e1763281b6b238b9d865a0459321908241 0x418fe6f074a06e81ed9c64a832a04cec2e9902011c1b287fc06e8803f21d4106ebcce988dacc3fae560100d873306e7b5da81ed7fc3b040070994b8193e06fc01db445ab0cd5706381606cb0077707095dd94b4193d072d4a06fbc1db3078a018372f341aaccd16062fd506cac0776070916b1f00ca870041a7f060a4757e078db29cc424176c0964218041f9db41cb1181be706fac1daf5291755fd532618a41f5bdc036e54010788c183207b6a6261930cac13b7062e43a01ba1072ff61b8cac1001c7f06ff5dbddb98769072b4025944814e3074b8f9c1be206f981c74076a81a785237664a7524201dff00c731304182d2e9061ec1c7f328185bd7dd4b188fb6190e416f095d862a041d3b61cc241862c31b0418b327d00192e06398eb45001bf5071dd0075f0029d8d8176006ef81da2069c13edcf91fdd881bfa4fc2c19e2064b018e4ba6dc3b043b6e56011018720688819e6678edafc8b043b6a560100bf0f8ee769da81a64dc3b07fb69ce410eda65804073c15cd81cb037c06ec06b97993edb83b61cc641d87ec3b0418b0fec3109040074d81bf2074e8192a064a019264ef066f9e801ba6073a01b7e06480a0f32c9067c07113dc037254814561757bf4c1829072e7facc4241062b80074cc19bb0618c1c67074dc19ed0649c1ba31c1925073943c081371a77a7064bddf418fd) (cond (Nat.blt j 23) 0x13fb530075ed0d01c337b306b94186f22d1bd67136b3a919790300964240442ee001c67072f41c717b8141ae3061b439d5bc1a770639c1bbb16e07f0fe73b0fd36aca963190469000739c1ae156c4f0073a4dc81b1bb5b9c1f41f8192d0638c1fc4c41bcb001c64071b81c7a07f7b0070b86e19b0d988a0500ed98505eb55ac1e7606edc2f8306efc18e3063fc031d91411e50eb0f9001abd0619c2f8185cd41e81a84069dc18fb06f8c18c1d2112a064001c607b27b1071b01edeb01cf0065070981c2a072e01dee7aa071981abc061995a112072241b463c5710776680bc07c7360610798c19818720bb952c31b041e01a1b9403fb0d41076b43ec2063e818f806f802ede073f818018449c05b82e3129062f41a630670738761b9d2c1b5d862a040070e81cbc7ab06ada5a9cca810708c1de75604e4060fd584197108191afd436606a5b4069062e41a2d001cae7aa070e01ca67a95602819a26fa074c01ab40da7328042e9cca01072b93f01ce66c1cfc3e806ff81de4060f02d81b280678018bc061a01826068c3aebf1ec1edafc7b049941b3206e2c1941ba86bea96dc3b04b06c3e8b9ed86a04b864dc3b04b072d41bb5062c56b00071f9e89e841c3006b77c072a13d93dc1d623fb06fe01bfa076f9de81c36076dc1aac060d94e0031d0c4100c873505b496a4e079841bba2c1978 (cond (Nat.blt j 24) 0x41964060a01d70a9dc32a0400608cf9c1d3c10362d071a01c60074f919f21bdcec1733001abc11bd00072bc0321c4c106fe81a6a065c119518c0063f52f81d2b072f0dfc03f2194137dfc6421906e7719281001df9072a5fe83b41c69077a41dbb741d3f07ac81873074cda8c1fc1aa506bd418a95589067f33be7f5071cd1d019797c406ad5813f0d9643806e765928106d94de16cd8f81969074941bf3063dc0074a8ecdca09d321bdd2c153006cdc0072901cf2077d1fd58074e81ead67e06a8018a4417fc3a01c64074b81e81af02f97a667a00fc8730403f61dc106ba8adc1de000cb877041af9065f41a691818f12fc073fc54d200da96305c91d98036a50c13bb67dd2c106aa81b30074894a49b000729c1c7d077b5fbc3841c3d065e7b7f2e681069919d81c819ac728681db8076d836a10e011e10da8428041dbe00edb84041c63063cd2abf21086412bc2f100fedb504acee5b212c1065b07e00071d41de5072ddf982e41c35073fd9bc1ac1ae1060a41b37070ac1c230648c03dd8d41ed9f73b041cf9ed9f76b04036a4cc112700eda9404e97fb6a1e4106cec36a0ca01064800071dc1c6d7be06006ba418730a8071cdeddee41c3738b1599c193dfed8739041881aac0698003b6e5016f56f3065ec1f0de3fb6a0e41063a8de17941940071a5eec1c732870a47b5073854bc1d2f 0x5e0791680b5076ac1e3f0a106de58e25b6dd281102c84c4306db01b70edbfc7b05d841cbb001e6e075b0186f061c01dac0761657ea32d6c5881cbe069b25b6a12810af0b10639402a590c1063998a01e3c077d0ac81da6371062c25b71d281ba6c74b041bbe06ada10f1c2c141153d42732a831c70b0460965218050e08550c2817fe37c0eca628058aa0c6810196a0ca812c4a1ae81ca0065d88590c281061942e988601a6dc32a040078f81cfa06180183f00643200428418b75f9075ec1d71281944d04c41cad078b41dff077b40372e40172e078e41be406ec01aa8068901be03670628073624a13f9a96c73b041877062cdedd2da0cb1c2c1843c71b054b54990c6810b95218040b96d74b05d9d5c0acc0078062b81d6e073a8182e060c01e72072b81cac066d03cc7075a0fc5db1d9855f056f2b2fc8643904031cc8c106cb9ae81c20ed8fc7b042e02c42c00073d81ce0079b81caa066c03bdd881b7806dc81fddd1c4770f0069f03c53063c01932a9dc43a041d6500182a079b01ca8066b83b418280c1eed06df01d2e3e8c86421905cfc0060b81c01d660629818280748002594c8106d9d9f825e7100073f0031d8d4106ba41c6b634001cb8079981ca2066a039c1cbe0758870e80e973e06df01a742c463306b901928642c71b05bec1d35a9dc64a040072d40321c0c1071881938))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1074bc1b37067841c27061c419e93a5009632604fd03d04801c2000f764505ec41db9060841e652e307df01df307ab4c8debc1c3106ca4197d23a0af17e5ac95a842a05cd037330963208041bf7067841db3076ac1875001db6061b01dee4c6829b710e810d4f4a7e90eba52804c38007a9c1e796ee061a69931c6c106d5330ba6328041bf1632c70b04c9904281531a5dc63a04d254aa10681001de4534baec86a041869864c70b061931c6c1076954c9902c152a641a054a43b694a01a5dc43a040062a81da406180ee41918bcf80c9504281841c70b04007a9418a7076e45e41cf5079d41e2d0722eb06bf41c210e9063fc1e21661068078e550ee5e0643870b04bbcd94e063a0c88907a841bf8fed7309046079b5ecc39549e9931cec1a64d73b043b2996017003b699013418bd06661e7193b5680079f81ac1841e32396e480c1bf2076c8bf01eaa076f05c81cee079b0ce818e20e2063e18e81a2a07a902981cf8073a851e576e128137c28df55c450642c18bb001e7c076c0be81ea8170073b01a2807a89db99371ce810739c9fedb87907b7f2da8100db86604de0ddc0079dc1d27075d41901fc2ec1db116b0739c1e650a706dfd8f81b7506dcc1b7776373b769073bc1ce326576dd28164db73a043b654a010ed642804cffb7ee9a811a6001d21075bc1873079c45941ce1076bc1a6f 0x41ab021cac1bbe06f89cb0ac36a39dac184ca73a044070981c2207080bd76badda81ecafb7b04d7ba6bd001eb900cb84204196a3b41312ed5ad001d3f074f41e35065940063e532c1e3613c078f81fb106ea019a828bf01e32316e402190dc1722339067f41d39074ecdd41967060ac2075cc88c1c73064edae01a3930bc52d47bc0063d882fa060a8acc89c4e81e30074e81d36074e01efc147c9adccccbc08f25b2dce81081d65071c41939068dd7a40063d01924071a802e1c0c1068b481fb1eb004d81e2c074cbb6a1c2412e0068cd7945d4cba57699281001eef0778418f0133078d41fa8078a478c1d3f07afc1eb10f70bc06dfc1c6b06d9c197f2ca00643240480086425056b9be01d2f074ac1a2f621870b04193036a12912f4aa1704ab06081ff84b9bd86b4032e99c15bf3eb0783f495db64a0656e99281edbf76b05fe01d34001ee71bb074dc4ac1e21078b41fa00b406ddc19770c2f8182306cfd6c8af41d611297b91a8070ec1b330e36f206e8c19e70e17bb077d4388007e941c345a707798007b941fa90639c6e41d350b207ba41b3d079af2e9c42410678019e6128078a81f7d06dd01eea07ac81df8060739070b01976067b81876b86c74b041dbd3edba5c74b044074f01d2e2ad0dba538056c01a019b742343266873962e3f200a65220400769418e007afc1fa37341b3) (cond (Nat.blt j 28) 0x1072a9d61f8c1a602fc6e972d0e810bd0dca5280400789de8c1e69065b4185cc9d06ee41a3507bc41e7f063ac032190411fa57a0708018b4062c01f00372e5c107bf4c981f6f072fc1dc8d5eac032e5481954b71b041f254735fa1ab07a841c3d06ba41de31b072d07ab4282006fdc1ff136b067841e37077ac9e01a6d27e38b1210da652804193a0cba62804847b1402190c4107a8802590d01068d42a5bb1ba81a6b0bd0da853804c451e8007bfc19e132e0e81843b71b04cb90803f0cbc00a089ecc3e59e42ec06aa65cb42a049421b70b04007ff97b41db66ba0dc651805a9867ae0042103041e76673841b70b0419a736b65a841a0432e9960101c89eb01a2007995da82a076a39d2c101ca5ea019ff95db83a0400798c184cce1b2dd281063d818f836e07ce0d840371950100dc95004c99bb4016f079c41fe406eec19bb74cbc19a50799419b92c1d2b06e8c1ba1067d41a7b06a841d7b075e41ebd06de41eaf7362e806efc1bededa871904899bac3081a7c6e6071e01e2a1330fe324001929541e6526f3a8323001ea2064a001d040410964108045a819a0079b001cc40c13e60064311056378078f81c282f912d071c9b801a76732b10b049a488e58f2c6c1001dbd1650799c1fba06ec419b1078ec1f25070ad337507a9dc078fca26b07adc1d7d075c40372a4015eb07aa8af41f30 (cond (Nat.blt j 29) 0x41aa207680c8c1ce54a9c6c10096526052e88077d01f62073e818ea4b0081cc18cba01aac6f172b72472d0019a3066965b2d0e81077c81f3e069f0196607d9037290723304b359ee57a6cb43a043c4acc1ac3bc0077c01f3e072f01e780da6538041975065cc32e18e01681aa44b60e40680f8002861065fc18fd072ec1ce50a0f1fc8192f259b15942e594e0157a072e00079e4283f07176206d53822b307901ea94a52c1deb06fcc1f21081ce373a075d5fc0f812c47001e78281dea07022a5371be07ad01f7e07291d909ec1eae0ac37e3ee07b801eb86b5067a89d8533700eda7504cbc1c313301643f75692aa060c4ac2576e928100a643304f8c007ca018aa061a0fd01bf8001bed07bec18f506b07aa429c1cbd072ec1cb9069fdcd02d01d6f2f20ccc818a9a95d74b04bfc1e7c077a88b018201e9001e3906fac1ef9732075b56f4192507ddc2c01a41ea71b707ae4282c0708c1ffd0a5061bc9fd988180206bf558d0c418a5571064b41caf079ac0065d0192433d0b2069a1be528c2ccdf5afc4a41df60e80e6001e6f078b5ea428350670096422041e7e47a22023c73706207a9019601b407ad82829070801ffa0a23e407cb8806bc8183a5a006ef81ce647c07c901dec073d8c9c1b2e070981a3a62332d062db6979d2c107bd4eac5064a438cfb4032a180107998ac81a5aa41868 0x107dcc1e2d078cc18a100eda96041c3c37a00da86404be854e8074ac1e25072fc1f213f57eeeb8fc7b041a32068e87e4fc32e108641d6eb84a04007a948bb5bb1d281065c0c947d0fc41ae8068d8fb000ef43122107bdc03adcc81072c9dacca41e24062a00079f41eb91402dd4d410ec42e1fe07bd36579d2c1d9eb75a05ac41cae7673250788018a4001e7307ad419b8066e42b5df82a43a50ac7ec1a3107bc41efd2ae7782a3064dc589d16c068bce07bd41a2747600c843304197a2b207de0b06a801f3c281fb507ecc1d3e070e01db0323072c0196a17e069d01cac47b0b7411ddabc19ec37318e94f078995d1aa81f74074b019e64e2077843b70b04e94416f060b45d01aef1757ec0da6218069b2cca81005ec5b41b53a019a616f06e0019b2079b419b327d06594b1660a09c7d41a290e31680f0067d5a94306ced686e5b712c146e4b617a1790019b1067cd83ba37a3fb16e52a431a045a00421061fc58c1f3f074ccda8d8c006fe8fc41dfc070901f320769bb6dc4241061f41df7001ea80a077107c073c9da4206fe0fbc1dfa076901c2207cc0007a9c286d0799419aa066ac1ced3c4f82ec1cef063fcd9b69b9d2c107ff9a274073c0193c00ca952041f41ebb0649de063c5d981ce50a199ff1db81e4197776d1eb07bb42860070dc283107eac2829069c402e9c4c1069e01f2c)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1069e41f390a0942823072bc2827074a41aaf7e90f507ccce0749c1d2307494183d0798ca0f100eba7504a060a41e6c075a01e6607ec81f3c7ba073a0eec3f0fc8bf81aba20ba8197e2fa7f9843cb1b04a00a84330418ea7f5da4eb3b065772928106ed81bfaa42cb1b041f2595da42a047841870001ef5067e48ec1f3112946b07fec6073fc032e9d41079901a700ec0e807581ec83d0bd81ab2073e81ffc07ff81cfc00db975041fa93b23e907ccc1f3b0a2b81ca506a941e39060801cf7073fdefcfe5ed892e534ff83e908c18b33eea84c73b0610b2c6c122a001eac067d01ef007ab83a01f2623607ce028ab072881aa207fe0490fd9199ee419e20e470981818fed66eb267341d783a928507ea01e6e079883cc1c60064e0ebc1abc07de10b8206bf01a6272d420066d8c3eb07ed093e13bf0f80ff7fd0019f106aecfd41f2f06b8c1c023eb066ac63350e00019f20d9653804cd41d2b06bd454640019f0067bd1881d7400d965004fd8fc41fbd07194197f068c41faf07dcd0a444b3081ebd3e706bccccc0067b428b007ca8186106bb92c84bd48819a637707b901d280d9532805ae81ef3079941ae906dd4d9d5f4984006bd03001efd0fb3ed22d0698519cff0f8c0067a9c8cfdb65b9d2c1065ecf810b99892986bc6c01aa54246bb001ee407be9eb419b607fb01f20062c803b2dd41 0x518c1f2e230075d818ad07d897fd2b81f74164c864319052dd3e81d37079ec1b21c86310904c88dfd4a58c6814c8b8eced7590a8100216731fd97068bd0e41da3075cc1f3523e4ed42f001a35068d8598b7f5438581a3007ab818ec5e607ca08a81d7007aa818e02785f9068b81f72076881d7807cd08f4aa50b8406ea02d4c8201179b5d863a041d66001ef707b8428f507dbc18a64c1a2b7a807fcc1a2d6ac07dec28f22750a2cc02610c0107cab2a508641009642605590286c16043207aa018e600fedb404ad01d7b5e7075d49f2e7b1da815fc0659037ed23542607cb01ea2062e01d702a15be07cd1283b61c424146706ca4ed8e9ca840068ac28ee13c301a2607a8018b607bf81f3226e5ef07dc028e3066c0cdbb61c8641064f65aa1ca810c1f66061f41d76075c01d6c53e07ca1f9c9f4b8257618e813b2074ec1e2116d06dec0068a08068884e10a8cc818e0146066989a81aa007be87f01d62061e41e7c07cb81a2047a07d801d64761475101d241f5064b81cec1fd4216aad64ec3b06ebfb5a81001a2507bd45067f419a307585cf899c1a7d7bf5a9067fc4d509ccbc18bd00feda4043faa5601064d41ef51f7074f41874079ec18b95b3079dc18ad07ca51d41f3b1f947f064a4de8db81cf737b37c95d842a041f3c079981b72060ad0f0df4007bf41ebb13147326307d9428b8) (cond (Nat.blt j 33) 0x4f9436508601062f90e41bad84cb32a040594076fc18f007294ac13941cab3b83be101c750a3d41dad14b3f50818e776106c9c1d7d0759d9b81aa53bb1c1ee1001f2a55428fd01dbe063bc1ca42af4e4072a8edcaf81fa4072801f7c081e7807a80b812b41fec07ea8ea41eae06ad8fd4f001f29501a71481f300ec24ef4fcc1dbd063b803b65941071c8036d958107284ab13841ca73b43ba471072a5188aec1c7d07de428f1076a568c18e506ded09018a706acc1fa7075c41d6306ae765b9cec13e706a803fc0372d9c107aeced59a02859a4928e9818b3fec63190579ca63a062d0258c4201333281921074b4031cc58107bc8fc4007c84c07ce41ef7281f28076d418e6071eca992ec1ca13ae3b446b2b50a3ac1da3062dd8fc1faf07e8c1fe307e84292207ab41b793a0074f4fa01aad76700c87230428a600db856040372d5c10a0c01eb40a0a0eb819a03af6615ae07a062ec18bcd9ec85a0767b1968106ed018aafec6219051f418ab00ca62304ed01d243b53e93b607ba8eb018f800407bedcf000c1f260020a2d40068f8a801f7606ad85b92c1181e0a1c41a3807cc01eb607ac88c818f4063a01d785ee062bc85e27f806780307dc0ed48cf63b1da813a8074c4ed81f7706eb514773b2001a3b068f05b117fb43e701a34068d81eb4063c97b09f81ab419780da10d1dd4706e (cond (Nat.blt j 34) 0x10c1fe00da8548051b51cc197106dd41f790e70a1941d77068844fc1bf94c00a6b01e64079d81881d3c36752c075913f41e2c0ab075891bc1e260b206db82e1ae819e00a2e93941fb2074f88a82c02b800ec436003ad19800e8477003a12f400e8065c000e50699000e4a9dc65a040064df72fdcec10019355ab002fea575cec1002f01f800bb95ca73a0400b995cb63a0400b86f2002e43b655201002d9ab000b60b9543804007ec026150e01002c81e000b16bb001fac064d4007eac193a001aeb061c000ac0608c00ac0659800aa376002a81933002a436550201001fa309854080400a57fe0028c6e800a35f2001f791be001f6c060cc006af0036a5941001aba2ea001aba00d965404006ae19f8007dc403725081001dd1b4007de07d8007dddbec007dd8bfc007dd4029d9141001f3d06194006ab802594d810028f7009843204006d009543604006b063e8006a9c4880069063e8007ea4ecc007cc8a94007fec5ec00a280dd000a58c18f4001f3f060063ba572dce8185cb73a042c9a001f3c7818eb00c853504fa184ef0b0001f29074f53b429303fa50f981d6f14600c863105b9c1fb40638c1ebe001f387018e10d954280418be50007c9584e90a4b0fd903e2075ac1da1074e426726e40ab06381407accfe80079801ff8074e118d1e13a0ef85ac1ee407fe81dea06a912c01b32 0x10a48c1d75075dc1d79075ec1a7b069ac9854d81faf0a3c53f01ce3001ac287207ab01e01d7807fd12881a7a07eb82fd29c20a1e01bf407be01fc1ca4002a4293307aac1dc1d77069e41fad0be4fa075cc1a35075ec2927201ff30a1c41d790a7841e790a7c89941e671c2c80254c881066cc9fd9c830669c1e2007207d074f81cac648fe132d8e81261401e3f532068a418bd002981d01d74069d81faa0bb5ae075c01a3207ea0296a075a01d760668c183e4f53e532dce81078f48dc1a2723d439065c08a62cb1b0400798c29b9075d429210dba768041e6023e0a4b01d70069c81fa60b74f35aa075b01a2e07e902966075901d720af95da83a05f741e2928192d714b08cc1e394350688c8e41bf1062dc196c94dc73a061529cec1072069072841cb1077dc1f2d4a6065fa53698a81001e7f06b075841d650a6d41e6d1c1e41e8dc819459c1be7078f5d0819b13730689d1d400a6d01e6c181e45981901be6078f1c07e07bf03650820106c071f41dcdc01e7d069075941d6b5a353347907eec1f7f0689d90d4942d424e5011ed5a81e244fd06fb11fc0078e590a4c41e37542514901e2f067ac8c80073d81d7a06de01bfc0a1a000a0fc1e79065074fc1d6536a47257f08286506f841fc19d3881c3b001e78064074f8da54b81d64471075993fc1d3a0758029ae079981e2e078a018f00ad))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x13ed46b06ccc03699581141e6e071801eb60b67a8b9da65a0430a7bc28330edb948041d28002a3e078cdd7f63a7067c81fe5003895981cb6063a81e2a0028b907bcc2fc1dbf46b58b0e10e6072d41cf5281d6d00c7315041a766e300c71030402e9958107de1fd018e677b0087315041fa5873dc1b041eb40087103055b4282d2ebfed81090698f606c1002e01fac0f9067d02f43f41fec076c01a700f006f881be06287ee06381dd58841a6e4ea23107bc01de856d56833556a003f01feb07ba42d41daf069bc1dab0a29c29ff07adc1e3f070c4906f841bbf07b6270eda94805fe1007ab93a06067941fa207ed81fb872354a832a041b7d0eda548069770ca81a5dc73a041caa07ba800f607f941bb94e6281c33a6dc73a041de0001c29079fc1e370ad076b41fb5079bc1e73066fb6bf1da81069901aa8066ec3f6a52016f3002a81dac0f12428a4076801da407fe81fbc57b2a97a600db65204f079dc7078cc507a8c307ec41e6b066e8c844a6db73a04007a8428a1343b81fbd0a4ed5ddb825298ca815ec066dcd07ea8db000a29e52a18e8107ec019b3066d40076943a8372dda01079c01e7407ed01fb80a4d9e9152e1ce812ee6b8081e637a16ba5e37605be001da0edfc76a04bdc03b5950154db73a043b550a01003881fb10a4bc287b06fdc1f41c7107795ab3b6ff22c107ed00 (cond (Nat.blt j 37) 0x418664a6a6dc74a041e3f0729c0079800372dd41072ccac8007cb03e01dee077d029220a3c82b828428126325e2283d03e83fc3cc1fee073b801908441074b4857a0c40a7f418e9084c41a250a3dd5f01afd57d7ad06485ed81a755735275b15f90a0b41ee156806ad56941e2b63c001dec0f20f8073b0757900eda8507b6150e4100d8650043b84903e81d295bd62d07b0a5f54901de50a3941df30b7570060815bd3c5ea50069c55e579018fd7b2071cd907ef41eed6d69d3ae98ee06c14eb00b81030428254b7001df00b506bb019fe078e0007c8c3bc1ded253d98a41dc2979520077bc2a3907bc43b01c6b07abc50feda68055c43fb692010a59c29650b20b806ba4036e91c1060139067e81dc29b106fe03c53fc2c81d2007aa01fac06f982b84ec00719c1e750a1153e98941eff0eb0730a5c41de10a2f41de706ab53e419d4d53fc22a85674fb5a50a4dd3f81eaf0a45ed0a0841eb507a9c1bf7067f01c6f06f858c16801fb907fbd907c9d4d818f7073ad4e04539014d01c6607af01e745b462407bf83a81de00a2f02a3407bb02f018f47327ae063d819f9067ec1fb807fb81ff207fd02d14d41bf662f5377b353e5387a0069a189ee971cec107ffc2c41f25a5cb32a041ce8001efb0e706f00a86420429704f7076e0296c0a3801de00a8c01ee812d07ff0b881db623b6bddac1 0x113a4e2781e7c0739005828a11c1f6b137071e45f8286d077c41bfb0a2cc34bd4e3081d35101fab4e10150a280607da84d81c7817d0a1b01df006fe828b24bc4e2078b8407ca01cb213d17c075b04fc1d2807381d9c1e7a0a2b93802f418a00a1a01b2c001ff7079fc5ec1d2713e0130a1f8407da04d01c7617b0a1a81dee06fe028b04ba4e0179078b0372e1a0116d077841f25072bc4e84d45dc2a2c077441fef0a2ac2e82865738365061f698f706c1074a17981ffc0100a8a84c01d2107cd41f37176081e6330012506ca04bc1f3e0a9f85c41b2a0a8817e96cdf9949c1aae0da643804707fd41ff10087105044e41bf200fca85057f83f2996013a906faa9b2e12810a18772e1c241005bc1d63132069981f2b064ec9c41bb106fb41e6b00ecb85041e660ecba680400a9d059c4945b4283c0dcb8480429bb0798c29ad0a2841be906888c841b7908283772a061b0186806d941f274b1069892ac1d3f07f9c007cb04e4c8decc1f26069841d3e07f9b2e1c42410aa0a0f400828e81216a007c98007cd44841e21077dc28f328bc5994ed41de707bec3954ac506bf441231220e2071f51e529c1ef307b8c282907abd2b41b81a3246707c0ed8658069b61ce813b5001f320fe077d01de400a86520549c28ef6610e1864cb3b04ec01dfc3b60c28320a6c02f1cd1289ccd2a028c282e721)) (cond (Nat.blt j 39) 0x46cc0306cc0346cc0348070cc0304070c00306c40305b402c293d00c07c800305ac02c5b00341f7b00c07df002c1f7d00a07df80241f7f00807e8001c1fa10061b40060abc80181fee0061a80060a4a8014296b0040a5d800c29ab0021a1001882a330a3a028ad4c1f77163072941f35072fc59469891230a1e429e70a2f419af077cc20709c193a066a41c6b06fcc1ea9073f400610a39d207dd858881220a1e029e60a2f19f0287663962c06cf17954e428ac072901f34072f85a4694590b8c193906584ea46066b4506a801d360738a1cecc6c107ffc1ea700b7103069932cec1075d54f007428e3381f7213e103f828740a2a01ca00a78828b8066a81dee62806ce17854d41f30072e858028340a0c94ec30036777028e2341f7113d0fd0a1c58d028a7071fc1f2f072e44fc68189c1b375e05342be064d0193c3a40a1cc29e10a2dc19a9077b418e4065c14e81a7ba6cb74a04283001a0a294b07dbc4ec1c7d07cb41cb717e13d078d468828710a7c41df50a78c1bff068e0cdc1e2b14284207edc1d6d069e41d2f7f37f233a06cc4286d0190a2fc28a4281f6e13a071f01f2c072d84f04063846842870077d01bfe0a7c029e2068dccd81e2a0a2d81e32205f41e344e04e60c18a406cc0286c3390e17f20a2c8196dcb87309041a77075ac05c28a2201f6c138071e85c81de607ca81cb4 (cond (Nat.blt j 40) 0x4fb800650710747e50e60649c006475e06eec694287f06c80007806d06a06c7c198d07206307c068741bc1d429284b0067b429b0101c364ba0a8a83a95913e5be16ffb1bdd2c1061cc1b3b16e6ae3e043a0af5bb6bf33206bf8f898a836950e0101f07906f06906206d06a075065682a370a3c428ef1e52220a8fc1b7906f9dbd5a958f8193b0cb643805ac7adbdd2c11c1fbb1829ab0a48d78c1a7c066c8dc8db9cbc1eed07fd41d71652b71b06192dc6c1daeb65a046f98a8d98cc0fb03b294a010019530c2a301be0a3a87ed8dd9f81c340679d6accd40081902a2f1bd0a3a47e98d99f429712fb070cd6a8006c061602aec071d833b31050a5b9dac032a1401001a81a0188e0a9f01eee067ec28760a3981dea07b901aed071801fb206788054185f38d06d06006fb46ec1c690c1d79067881d7d1b8067d46b5e981c270a394cc4601e51754d31f06c06800a8650041c2d06e941beb1b9071c42a77070ac2ae70feca68043b2a1a0142d6770c29f7075d419be1b4067c420a3841c233b03ae7a21a90759cec41b293b3061840701a01907650070e87c42a2e06ed81ebe07f998b4192a07588ce819f97a81a833f075e0cbc069b067071b42a750709c1ee7067d3f2a1c6410a2f81ebc00fca64041c37a8cb74a043f194e0177c00465e80011206ecc011706b8000c78c02992fd00a1e200c 0x401020c1f370047c1a6d0040a4dc01170b20e5003101cbd0020c2bd1ec00c2c43bc00c1adbb400d00a05f9003201b780032556fb0040c18ae00373100307b07f0648c010e295ec01100a2d000d00a2dc008f0a2d00082ac1e2b0020a806cb40081ff101d07f0a6b0cd81c6e080070097904a5adc06c307d0a6242902078981b2907fb829aa064bda071b01be20aa80fa01be60a3f81c6866f0e901a1c1c085770a2b428ab06f9cc66e0a3f48c85c829210a58c2a7f0e9002641ae70030a9c400c29640021f20035c0088a800750634c19ca0a9e82a6c06b84f801c600c1c64067dc187b061f01bba0a3d8f8f6fb21a816ad001e9107007c06c0730a00607c18480a9d8f982a783e30a8b829b40a680292c7f907f9019f14b406bfc1a20155b8466506fb05a428f40c1ffc07bd10cb1c2c13fb06c882b38733))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2253 : CC8.value h 2253 = h 8 12 13 := CC8.value_turn h 8 12 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2253]
      cases h 8 12 13 <;> decide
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
