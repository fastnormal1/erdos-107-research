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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,false)],[(2253,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40128098710804007700edcb504007500edcb304007300edca704007100edca504006f00edca304013100dba9404012f00dba9204012d00cba9404012b00cba9204012900cba900401c03fb614100700fec8504006400fdc850400627403b7214100181b00edc83040780372e10101c00dca86040680372a101002dc03aea141002d403aea0c1002cc032ea141002c4032ea0c1002bc032ea0410021000ac0ec00ba9840400aa00ba9810401003b71dc10000002bc100edc730401003721dc100000033c100dc87504007e00ba87704007c00ba87504007a00ba8730400b800ba96604007600ba86504007400ba863040340325d90100c00c87600402802a1d90100800a87620401802a1d8010040730098764040000000f041c00261d8810028c02ea55810028402ea5501001fc02ea5481001a00261d50100c00c87440402802e1d08100800a8742040181800261d101004780261d08100000023c1008754504006f00a654504006d00a654304006b0096541040069008654504006700765410401002ea0d410000002fc100ba833040280261cd0101e00654370407001950d4101a0065433040000001f040261c90101500654270404001cc854100e00732130403001cc844100a005321304020010c84c100600432110401000c841410000001fc10032103040000005f04000013c1 0x1006b3b71cc241008baea1cc241008b2ea1c8241003bbedd08241003839d0c82410069c68bb7204241008932ea04241005fbb71c424100583b61c4241007faea1c4241007f2ea0c4241002cbdd0c4241001add948424100281d9084241008cbecc84241008c3acc84241008bba0c84241008b3dcc84241008ab9cc84241008a2dcc842410089a1cc84241008901e1d8c84241008881a1d4c84241008883faea601008803f6ea601007f83b2ea601007f0372ea601005d832e1da01007e03eea5601007d83aea5601007d036ea5601007c832ea5601007c02ea59601005a86e4261d9601007b03aea5201007a832ea5201005d87a02ea5d201005dc3ae1d201005d432e1d201005cc32a1d201005c46ac3261d2010061620065401d50dc10047c01d509c1002169002173004cc688261d9201006d42ea55201006cc3aea4e01006c432ea4e01004ac5e8261d8e01006b42ea54e010049026194e01004e85d0261d0e010048026190e01004845c0261d8a010068c2ea54a01003e826194a01005fc2ea50a01004b85a0261d0a01003d026190a01005e42ea4ca0100588261cca01003b82618ca01003fc2610ca01003a826194601004804e8261d0601004e0261cc601005ac2ea48601004d0261c86010038026188601005942ea54201003d04b8261d0201004b0261cc201003ac26108201) (cond (Nat.blt j 3) 0x75d950e4100dfc6c6dd950e4100af4ae3b721ca4100cebaea1ca4100de46afdd950a4100ddc6a75d950a4100dd469edd950a4100accabbfb72064100ab3b72e064100aabb72a064100cb3faea064100cabb6ea064100a93b72dc64100a9ca8bb721c64100c93aea1c64100c8aea19064100a849f3b720c64100bfbaea0c64100bf32ea0c641009dbb71cc64100be2ea1cc641006bbf9d0c64100cd459dd950c641009cc9bbb720864100bc3aea08641009abb71c864100bb2ea1c864100baaea188641005bbf9d48641004e7dd948641004df9d94864100b8aea10864100693f9d08641005a3dd9086410059b9d908641005935d9086410058add90864100bdc4a5d950864100bcbfacc864100bc3fa0c864100bbbae0c864100bb0abaea0c864100babf9cc864100ba3b5cc864100b9b71cc864100b93edcc864100b8badcc864100b83a9cc864100afae9cc864100af3e1cc864100aeba1cc864100ae361cc864100adae1cc864100ad2a1cc864100ac849b9d8c864100ac2e94c864100ab838dd94c864100ab049bdd0c864100aa84939d0c864100aa048add0c864100a983c9d90c864100a90a9d950c864100794783fb720241006fbb72e0241006f3b72a0241008fbfaea0241006e3b72dc241006ec6dbb721c241008e3aea1c241002a7f9d94241004c86c3b71d0241004c3fadd0241 0x404ae532a81b0404ac432a81b0404aa32a871a0404a832a641a0404a632a541a0404a4532981b04046f549871a04046d529871a04046b429871a04046947c329871a04047d654871b040478732871b040476632871b040474532871b040472432871b0404732a5654731b0402a3652731b0402b8642731b04046a2e4432721b0402a3973a80b0402a1971a80b040464321a80b04042f529870a04042d219870a04043e321870b04043f271654730b0402a6642730b0402a4641730b0402b4621730b0402ba421730b040435267654710b04027c642710b0402a2632710b0402a6432710b04023f657320a040274647320a0402ac427310a040239657210a040425546210a04033efedca890403e033cedcba8904033233aedcb989040338edcba79040233336edca979040339334fedc879040332edcb879040330edca8790403b2feba8790403b0edba8790403aeecba8790403acfeba869040326edca549040329324edc85490403e73a6ba865490403e51f7fe765490403e31f5ba765490402fcedca83904037efeba8390402fd2f8edc873904037aeba87390402f4edca6390402f72f2edc86390402f52f0edc8439040372eba84390402ecedc643904036eba8643904036cba854390403abec654390403a9eb654390403a7b8654390403a51b7f7654390403a31b5e7654390403a11b3)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405e665dba4a040574b5d874a0405a1ba8c74b040077a96c74b0405bea65c74b0405bc65cba4a0405ba65cb84a0405b865ca84a0405b665cb74a040564bac874a040562b9c874a040560b6c874a04053ea6c874a04053c96c874a04053ab5c874a040538a5c874a04053695c874a0405345a465c874a040561a86b74b04053fa85b74b04057ea65b74b04057c865b74b04052aa6b874a040528a5b874a04052695b874a04052457465b874a040522265aa1d2810148256a1d281013f95b996a1d281015b196a1928100237a013e54cd5a59661d2810129f723dcec101295283723acec100eb1d93acec1011f372ba0ec1011fd1eb7239cec1013f2ea39cec1011db71b9cec1010e361b9cec1011cb7179cec1010d36139cec1013caea31cec1014c59531cec1013baa1adcec1013b2a16dcec1013aaa12dcec1014a5952dcec10149d9529cec1013bd9261ce81013b55261ce81014859521cec1012faa1adcac1012f2a1eccac1012eaa1accac100cadd96ccac1013dd952a0ac1013d59529cac1012f55261ca81013c59521cac1013bcc85951ccac1012b2ea3206c1013a1ccb206c1012a2ea31c6c10139d9531c6c101389ccae06c10128aa12dc6c101282a0edc6c1011faa0adc6c1012ea0cadc6c1012e10cadc6c100bc65cea06c1012d24caa06c1012c9ccaa06c1012c18caa06c1 0x54eb727fa2c1018e18cfb73ea2c1018db73fae281018d373faa281018b772bae2c1014c18af727ae2c1018bb723f9ec101aaeea3f9ec101897b73e1ec10188f727b5ec101899887723b5ec101a8eea3b5ec1018897f7723adec1018817ef723a9ec1017e772fa1ec1017df72ba1ec1017d773ae9e81019deea321ec1018c7afe1da81018bf2be1da81017b772f9dac1017af72b9dac1017a77279dac10058f6a79dac1017a97977239dac10199eea39dac10178773ae9a81016ff73ae1a81016f773aa1a81016ef73adda81015f763adda81017dd6df73a1da81017d76fa1da81017cf2fa1da81017c76ba1da81017bf2ba1da81017b6eba1da81017af67a1da81017a4496a7a1da810179c48ea761da81018a6ea321ac10189eea31dac101786eb21da81016fee721da81016f43e6a721da810129fb7e1d68101297afe1d681015df72f9d6c1015d773ae1681015cf73aa1681011f55c773a1d681011ef6fa1d681011e727a1d68101189db6a5681011d6eb21d681011cee721d681015ab723dd2c10158f72f9d2c10158772b9d2c1015914ff7239d2c101786ea39d2c1014ef71b9d2c1013f761b9d2c1014df7179d2c1017eb5979d2c1017e31979d2c1017dad979d2c1017d21979d2c1014b773add281016814af73a1d281015fb6fa1d281015f2eba1d281015eadba1d281001fea5b5d2c1) (cond (Nat.blt j 7) 0x10ba6528058eda9629043e41993c12815e02e98ca013c25884201ca6d73b07b6988641b5ca62a0407295e55ef5e76270fdcb9804d3b538f529b95c74b05be59fdab43f72da010fdcb58055f9b88032e9841134b96c74b053f90c8ff0be8a997fc600ca65704f0fdc6580439ce8986489d5a93a97cc1a81a0bd11e8f982d484201b5c642a0406fe5ba5bc2710ba5438057ec026150013a900c8750043f71d6014fb3a5241a17b15dc3f6a560132a5c38f6a79cec13105614e10617d1c4ef510088c8916f56d58dc3fb6a6010fdca48043f7296010fdca68043f72a6010fc1266a44ed4213eb3ab4f32e96265f01a85ee4f7a96c73b04180ec0bb9e6e56215e35b156e00a9536040259408132027226200a5434042e948201a5c864a069718ca8114039d8d4100e7645053a14c92c81cd24134622697190a8118eb400fb3f62be5e33a05e55ef4e2304e5c2e83a9931cec1643871b04150c420112ebf71a812c7fbf9cc42410002e991013190a1c2c1282e9082011cbcd49e9320ca811f4016a16e8039d0d414a4464524096432806ebf9da8106305421080592a1ce81642871b042e990a01003a95c74b04400398f84aa56b96caa7218e8147207d00390efca9d6b0da4dbcab6a721968109632080488c2550ca014ba2ae0ffa9c843a04063bedcfbab0406fd639dceba9a0406bbebafe8b040 0x5c6b233b0fb0ca63280425508201095421807ae990e41eba63190432990a016ced5c010898c1b9d0c8ad4acc32e99601070dbae76b0407332b772a7220a60a37307003f729014244b042a00a981304ab172ae00ca952059e59bc032594010fdc95804dd02945fc56a332c43e309c46dc3faa56013cd00fea8504eabfa1cc641005ec353a2f40054326044018f55b15a032590e010b61660198c3911882d50ca01268b5c964a052a858cdb82c97903901f13d01f4066a2a61a24335332661ac007632104c802e590a010620b54208042d508601ea9631904df1098c4281e8731090406ea6f83f327a06b584e2e729968100ca652044181c0bdd4fc5a90529001a144c4e43f6a4a010ce4272601b806e0b954280459cbd1498062c77706553b0b954380421b547a0107bc5331bc000002f05b85bbc1883f71da0156933f009432304da002590d810b3b9c843a041d002e4c9013e50b92108064aa1c68100862176c6b96e7682a02d5de4ad94982cee72196810b95328041ba56a1ce813bf017ec1d50c14982c400d510700272000fe44998e93ec02653f23f416b23f061eda9639044882e58ca014f801cd97c8f6cf8dc754dd07286ae6bc498f98d0aa5df5385a47d385062063064065224a54c72b041a87b47ad4c11901d45eda64390769b9d2c107a4fc008f97e0ecc8e88e03f699601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x168cb53d80122062b9fdd2ec6d02e03d47e1abdaec20f447b6598c012176100742110568dfd52e46c82d83cc7d9ab5ae5162762562372832e2ac0751c1a0032550c195cb74a056acac959657210a810fdc52804fa5052c841a0400fb060060fc02550881009542404025909812c49440fdc628044c18b2106812ed2ef3e253c00ca1a847f8880c9bfae1c6410ca65280594a1c6c101b8487e51d38d59ffae1ce412fb2f995c872a044a05f0254842011f94f042c4f60ca85280402194881003a9aec3ac26150a010bc7377216285b8205dd3e93d0de0da1e0cb86580448bae3ddac11f7feb730904d9e152dcec154c863a048e837150a0101bfa5529cec124bac150c82013651aeeb732090404a90bc00feb7504b9c6ac00bd77406d46d46b76206a12566b51ec57cd49d3c52c51ddbd0032a198145bdd2e0acc32a10a010f438dde572a128106f2c4f3ae1086411c3190ca013620d5a85c9dba6a0418c18401bd1b70ca86480432590a011380098b1b6e1281560db8fe7b0403fe6320ca832804c8400ab13b1b533c0ca86580405ae3e62390ca843804066666e6a76762eb2e72e94ea6029ce8879c6a4032995010ca6538056983294ca01315e652a1ce81009432604713254a873a0432950a010cba548054eae979cec109421080588805a55a10ca643806e9b9d2c101ab5a946e401d0c841 0x54effa1882410bb0cb86280407287200cb632807adbdcec101eb8ae01c19bc1bc48dd948a802e1ccc15ac0b62007e62b600eca65045dc9dc01d0c0417e64e90954308059a8025500815f15a757b4370dc9408072badda8107d0fe6b14ed0a81d2cc4f04b7fadcc64109431080772ffa2c100b873106532e0e8101df032d94a010dc652804e80ea09e01f801fd7243ab0dc9548045a1bdd258eb03e418a20cba74805cd9bf1d9489d6a89a518832994201281e9a73337e2e223c2e66750ec0f50fec948059b87d43636a73b80b053a4600329cca0194ca73a055329ce816e90bf0a00e45fb0001cc81414b34210e900e84dfc4f48fc2e02e58f82e9cb07f43b9bc84f10307b599998038cd3754f8feb870904e432870b04013c0fec76804182217f0a000edba105bcdb9c7b1ba403fb2d0100fecb6043bb2ff7268100fdcb40403b2e8c17bb17e078388d5c88ddcdd47cc3902b84802bc816f6342690b01c4c8254c8201147898ed8d52d42e3ae3dd2c1fe8710904da11b53ac32e10e01014ec706a0003fae1410600e7fe8730904d8d1a83299060109541080528000a83b90aa063a5b873a0538801281291ba0fdc94805ad03e938855e05623e8062b018a65ee620005432405dd0ed4e941ec5808dbfadc86410603b63a694c862a05cf8299ab401237f84bc1b50b90f61f96b06bc0818a80ad) (cond (Nat.blt j 11) 0x5af9cb1b88183b746d0aa2993acec1c64eb3b059cb67aa1a810dc642807faa1c641dcfea6a0407ad0e80ec06291b7e300a95410458c3e8a89abb2979d2c1060e97e5cedec418f35b7063c5edc187052d067642b71b04a42795cb84a043fd7be10edc6c100b84350610adc6c172c0619c18312700fda73b70b060c6dc2c16ba12b1365b2ca8e73b05d52a831a04043b7a1731060a1088a98372596017ac0fec9580437254a0100edc900727ae9a81c96e74b0656a18a8195a642a0436590a010f526ca64b73b047e049618adc6c1060df67ae1a810fa0019737bf7740af0b3061ac3fb2a60177927877f7a94284261e42e407c501b81b41ac78c58922741b8065adbadba59fc937e0ef0730fa210895fc33c18385670f40b3caeb86a05b90fe5fa404206e56e9652b71b04d7f10784fe3f72ef0b30b10090dca5380694adc6c16bd242b558407b742135b9002dd914106b6bf6e50cb643807adbdd2c12f85032d94e010dca52805ae54aa1c6810a653afeb71090429c02e1c4c10aa00eb8720403fb7a696a873a05fb1fd8fd8372996016daf18b97916f84c51896e00250c881009432404181e0dca54804032d9581009632607adcc42410f100eca55072ba1968143266ec54e73b072bad96812c4ac6dd98bfad886410e00cb54280439432d88201854e73b0438552e1ce81dcfe85a072bae1681 0x4406395c901906fd8d0ee7facc4241862b31b04000b7323043764dcfe76a053d4077076aea8fb7b069939cec10a500a90a941f0193a063f87a8197900cb87104032dd98163f6ed6b767736e1f81f6062e879cc8d4fd9321ce813241432d90a0107e1773fada81363b64e73b05d8407303223a51ea008a41e889f73ee9a8100197732c36237c1bf665dc9fe7b040068909a8be437b9257c42590860100196006889ffc18b026836e060a4806e065ac032e1cc1062b5fd9fe93d87887aa192dcec152332247e2090ad0818217ab1e6004dbae3dcec15e10cb8328040064e819f93680608c00000fc106706494196263c06591991ec002a1ccc17fb16712e5e51a0478062d8037254810fed9580767a9da810a411fa1f9aa1facec1ea7fb3b04c9404fd864b32b046d004ad46a062e0037258c100d96540436594e0100d96440557617690d95328043650ca0108a7e91527ed458d4056e5a00dc942805ad65321ce810147e53a5b2a0e8131bf1df16c83658860196c832a065b21ca814a34eb6f30001c840012b97794f74f372f0ed95c873a0400639018a032243e3003b2a1014377a424a2003fb29414466e9573d9eb76a05aa25b21ce814bd0d96328056b836590e0116f73500186106367a28022d061e018242fa43077d0074101042590420100ca873045bd0d43fb196015f27adda8106a4be)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x153a0ee2f80609c0210c8413330cb8428041a87c80063d0192906abc1a797e46826150e0153200a8534040214c8c12bb064a14b8f4018ad069b46c41a700983108040260c8817c02e1cd810dcb73804032e1d41353d4182a32dce8116d096431804de89b87dc186e0084311040210c4c12e952b47d0cb84180403210d013231e34210dc6438046a5a0018f9063cded01a601a40698d350929d99d91788186606299ce85184063ecdd175216743e142300a86340418632c0218c8c1300063d818f0066e818637630628d6fdcde5b2dce810963108041a3b73f061effae0c64107f73c00ca833045f4d00b76350402dd0d417f164cb73a048060e84c8edcfe529cfed963c871a043710ca010a20dc6328050f21c6810b55fc1740fed9480653618e8101e8c1a2f173068c8260c820100a873404021cc981064c58f9ca018f90b13d5818f08b08d01b15f8fac3e09a01d25771928101490dbc3ac186a72412696cb74a058f4cf4006694197b065b41b58b20c68164c831a0594a0c6c11ec95dc62a041b03c0365906010a896ca84a065b210e815390197210e814aa53700197b2b24f8063c4d8c2fd2d5b1b27340e768025909012be0a81f623d09642080418e306594e9c18621a8060f01852ec19a46b00ca86280421630ac39c947818d57b478878418818c39c2ac40650c0060e819a23b73bb0e4 0x142912695da73a065771ca8123c2a36f027f0638005b52b243c73142017c5720819763ef57c061cc02b143b11cc01a6e0bd0819a562e7e43f06ae00db4db01a6d72f4b4063fc506888994ac10e82f0358b428301a3f060ec400ea7320405b172d3fc17856e069ac3cc4bc0064fd6c01969064ecda8da5cc8196d061a01a6a72c4b1063f0032a18c1067f8984039d4d41dcfe75a043714ca01067c4edb63f9da812a84323f617206b8df9c4b41a37060cc183d7650b4061ad0a0fd0197200c875204dc5fa0da8eb76a04ff803fa9d41c5ea73a0477f954c872a057f0b843fb152011f594d862a0403fb1d41128079d9ec75a043ec0110a0ef49e15321ce813e795d864a043b44944a03cc07727ee3ba0019e606a8c79c196e1003b2a04106aa8eb73a056949e1fdc0064e4cd019fd06a807901d1bc018ec00dc965056f41839065d0021cc441065a5fc81cc1a7c00ba731054067067c019e62762a50a327d067888a57bd5916fc388ef89bc390394312e3b53b3062c55e42f83e05a43dc3ad8861c2c106190006600ca6420772ff9ec11637efd9eba6a055f01d81cc0063ed5c41930062dc1a771bb06588196c39fac1841aa0064c8953853a64a68b09653280470a7067dcfdddf89b5699fb018ba3a957acb8e73b052d1d27d07653c0818291051f6434546f430019633a85ac07300192c06ac9d) (cond (Nat.blt j 15) 0x4c8c317b063d08c98c4ac48f57c41e81e57ec1b232bc7701332be22c23772a108d85a5c843a040629233daeb65a0418eb0da532804ae0b8ddb032e94a012b9232013857950ea1ca810eba438040068981b72066f9c7a3301829066cd8a1890f0ee467532007431104183e3b706399ca1b98df803dd9141ebaf74b07fa1c8641ebaf76b0432e90e011c8069f1dcc18bf5e2305b0a22e95b873a0656e1ca8176b5682ab2f239cfcf2ad411493001b694c1ab006ab976c02e9d901066a57f97e97e1dad6e11c003fae9417fe0ba6538042e990e010b96438043810e53062dd6e94901b3f060c4ea818b96b95b82260dcb9580590aa06c1ea6f74b0656e90e810db643805d814f656d90a8127f00fedb404b95cc939f6fa9968127f0db5328054ae1c681b5ca43a04372d4a0100bbde47906ac070698d0fc03ae9d4100eb8770403ae1cc13832e9da015e34a173624372d96015a6017b019b7065f41a33069bcba51cd3cd6c5806aa803faddc14360eba768046c40372a40100fba75056950885d0ca018a6061c079003add9014b01700eb6438042b037194e0123357ec6eb74a04187c1760689c18803fa1d4100fe877041a6400ed8730470659d6f03ee9960100cba6504192b12a3bddaeb76a0436990e015ac578eb8fe7b0478d0cc006c81adcd985b1fdc03ea1cc100da87104b9c0321c881 0x16eb94c872a04ae0ae4006bd8197d7a9069f01b2133a22406b881aa6eda87190548c19be1bd06391db018b83b40c542080418a195da84a043c46f8da87e4989ea0ade196dcec106988df5aa4066e63300dc96104365942011e000dc65405eb419750629ddfc371502010e54a6764061e87d03ac7d4d91e8806694b4230626066bc6ac79c066806bac1bad4f9066d06cd2cc8bd89419ae068a41dc74a21f42c03fb5d0120fc8192576356000ed8710403aa1cc162c062846cc3aa1960195d872a047330019881ba70688cbb81aa506a8d2bd2ecb808a48d57fc7cd1f07b853ed06481cf98a4187e37062f1b27ae1a8132e22932d0027b6501afc74063f06b881ba4068812a8722606bb53c07c17f069019ab4791eb0096434046a4fa418fc063e1ce9895636c62b08cacca86ac6b08c0b94c94b9dcc8006b80fdd8881aeb1ee33c063ec462a4ee066a46a0c8caacc98196732477722f4a32e31ab63c872a0657718e81001b76063c8c801d8006df81a32067a81abc6394a42205f6473063cc1a1ef5cd512819a54f02362375600711a4437063dc8d43e8e3ab3e4066ad7f98d0fbc42b43262605f407d07c185f83063c419f623862622fdaeb86a048e8bfc1a630019e806df01aba068c18dd2887f97d11c43e0c3a97333c80667bb0668d3b94f81bc6890d418f1234235066a4fb4f8a56a1ca81)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1001b35068f19dc1a243daad1a5ab4a5b5067f95a4af4606490b94e8d6e53f43a87f52c019f8061d8fa5be8ba0e9c36950a011f6daeb85a04e88e8c0064ec193f5e25a253a068cd9f8e9818a70f3733065bd532dce814f501ab4a6a8156c019f94f8067fda98bf49d19a81a2906fb41beb3f016e72706ee019650cfa0ad8f887064e4193d223538068c489818a595cb73a05cc0006cb9aad3d89c99a01beb16c06ed81963067f486a43ee7250954318056c4389a943ae996015ac067d47d129d18158019ef0679cb9019e96e93e03240772b3078a5c873a04006ca87c8ef01933064dd8816814c81a2b17d061fc0372500172a94cb73a0406a44ef26b067a9d06ebc19641ad7049d70924138018e06fe06ef00068c81b266a34ee26a7019631ac6d6126069e14d019ef23406bc8cd47b80321d50100ca856041b2f1e60679c1aac2018f377b4bf063ac7f0ee418b13a70cb8648047e81a710ec373063f034e76631ed1ee229d9eb84a04b98a85af4980dfc0068a0dbc3fc183aa54e73b04dd16bb73fa9681ea8f76b04006bf41a2467a487f819764e52614c193a1a3343f41ba5064c82614ca0152a067947901b271be22a066fd2d4ed07f018696f33ed6f1187c81baf36b00dc94204dac5b888767ae16812be6b336c0ca85480406754e023c38193517e3480f806e8019bb065fdea434b13b0 0x59062a988cd6f556353b06ee00329d9016f63818f75682cce4ea36fb2a68162f4836e596015fe0dcb9480457720ba7328050e9cea042817f0067e29cf206c101ea01a342d52e9ce812fc0db5428050b4196400e061fd7e0372a56016e9309068f17cc3c419b052f6eb0ba65080436e99601063a9fe0d9ccc82e550201060a4250c82013316297a0065e0032e508194ba73a076eba1ec1001b6b1439c18766e35ef23306bdc183000feda60403b2e9c1068f0fdd0c5afc0372a5012ec323325001b6706abd7adaa41a36068a94bc3f01841bb5069a9afdaf43ae9d2016d1e97981a2f22e57a4e15c19354253a54108c1ab452a062b4357c33253a06c98c3ae36e0699dac95c018bb28cee9cee06c1001b6406a901aac068cde6ba390854a018ab06ac90f15064cce8d08d7a14b03e5af195e4068b48b12fd1e15e01a276a62e84e367c2b406c90a20021cc5414325b30da63280477f500871030419e0a63c81b050f6e1cc4241068a959c19a23dcc6e02c101ed036990a015ac0fc366066bdfacc94e99ec4006bec192a0ec542804eb803b195015e9ecfb76a0509cd8819b37e73213a27ad001b372019265bb4ff0ec45abcc5b7068807fd2c81a266ad067e99e41bea18cbc2065d13ec187e1350ceacbec1a95f4006cd905ba4b52a606bd9ab8ae99b93f83acb5b6067fc7f92c419f90f70745a6) (cond (Nat.blt j 19) 0x143f7630a563f4b0062c1cfc1aee66f66d6a5445a93bc1a28761079062b81a30065897d5ff103e04e04626ed0fedb58058d9b891144061fed329ce810619872c006ca028818f373c76006bac1bb6063bc1a2f164065850c1ce81f81ab11796686fe078077165067f4180db018ab16e658d1b819e81f45b05c01a252c36d0ca010db6328052f81aa57f97f7b4ca63a06d7298e810dcb42804372d520106d3f35a643957b732061dd0ae9c681161060fbfa9c424166242b971a04e14073a73016f6f462a0db64280579edb29ce817ed7b3061d47060cd1f15d5cb0183b13c63e0db9648076e7a1ec10b973180418343c18663036d88601069b6db28ca8173c01ccdf9deb5ca059df8dcc6a02c1fea7319042e5cca01db9ea7b0576341327224713a84af6ad8f206c1068c0072c06a062edca01981a796304f166806df8fe018b757a72447f066e4ee803a1cd4106091e9819a296a832a04463012e00ba95005bf656a0ca8146c3f6060ec04a40b96218041821060dd58c07c1a72629096fc18b6066e93b00781a716286e0126067955902e990201061062c9bfc49019bc064818ad56fd56b244b419e8063e857b8066b9e898bc85a30eb5328051b5dc73a043b6d5201001ae3062b81bbc191edde8183e4e64634623790647faa73c80b051fc9f87310907aebe1ec101bf15069a17fdadc3f419bc 0x43fb2e60107133b079001b757b106fe49060b14b43bc19607a906ce1ae54e5eac1b280e3063e81be5064e81a7a066b06d5add4b95bd5ba58ea06c1963a80b05ba43fb5da014addcafe8b0421ee63b0d0901a1ccd4ad4b14b818a807d01eb13fd0e82882981a230a301eb01b2207084bc418f406ebd6c5acc2f5a9d9ed3f036d8c2010710019839c19387a17a506cc1ac5dbc1a36068e81a34061e01aea068e19dda841c7977f6a71e64f2541a62063c9ca4372dd2016c1ce75e50b42108053f002d0c9014441aa7a06ac0b8070063b419a1634060ec032e9c410610b400dcb420419c5240539063b1bf5dfc36e5520100b9542042d819018b6063983941aa406a981820060d885a0675183fb6d20100dcb4006d3698a816a98b206c162b3a501ac82906a19cad729ce813a362901dd81b21063857e8e8a5771ce8162f0ed954807b7f2a681002d019250688c1a27068841a254ddb03fad96016f5201cb406ad92c4dfdced98c6c81a2e5b24ea77166d4be062f82a5acee771968107e94ba63a045203b6d9601065a57c9fbdfc6db71ce81060a252d8ca810019fc065b9a942a01f4076476a0ac6664b7062dc68c28819e1200372e4811717610c3fb6e601065ac506084076706bc81962062c99d57adfa8dcc3b550a0154dc73a05c956c45ac1a2a018e19f82845c01e01a290775b0019ec19ba)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1b5c873a0568c7e5cac2843dc28a52d4ca81dbe865a0549c1b2e06c981bbfe86f73b04052d6267bd06cb07b569dbbc011bc03e8fcdf894818c00071ac36ef333070cc1b34071859e5c8dbac192e7e31e80f93ef06a81f85e8c2e94ca011e816006a9cfc58b93f8006ea41c691236ed065d01b6c7e175584186010cc41aaa066f0192c06cc83dcfb5ba5efde856b18954a54a04a818e05660e9731c80b05990371cca0101f8da060f448019717be072d12072b1c81ef15e8e5265253d9f900772c3729d2013e977d0dcfdae402e990010f4620079066fc18bb063b43b43b01ae3001ba37e006eac3f4196e7bb20f9dded75203c1ca97b9627066a126e7577060e8b319ec7e16f92f94894ec1c31114cbae1cc641560070881b633b342806cadb896957fbb298c64153e01ef41ba80fa065adee053e4778513f4c07299ed989019a53db915d018372096781f55bb4bb47f520070b818b70ea6428057ec03ae99c16be065ec1b27672428062cd2a018ed468eb873090508c1b2801ee41ba40f6413e41967201ca27b262006684b6e0570060cc4159d07c56dd2dd1ed3f1ed01b3f67231284252b466062c418eb4a6001b7b7b80f5065993a419207b36f300ba650047ac1c2c2fc181ca07b056e67042906cf419b1069fc193f06fb1bd0e060c432550a0100c9654059c00372e40106852f7ab6a56a3 0x116d561727209071854b81ac1c2106867728ac403ae9541526b54e73b047901aaa360001c745e7060b4316a29c905730181c3e52b06806ff8ef81afd068c54b14e14f0da8d8c1c225737ea0678ee9ba12c13f352c67b40006606ff05a01d6908ef01afb067e54d94e199c18a1001c71075a059c772100ed87705cb003b2e801070e54981b7406df81ba606306fe41c7953d539060850c41819bd58c032e9481061bc1b6906d841b63bae865a041bf9b86e73b05b4f746e01f3840759027fb6612e5003781bfe074f41bf4160072bdad0ed01af3eba7219055a94b4187663e00182169c06fc84f87065ddac8ec81af1068941c3c06dad4b14c032e5960100fecb504cd41bf447d7bc066d4f993fd9bb73fae681fe8421906e5ba12c1001d6015ed81cad00a8642053541ba07f57f16375625be1fa00ba652050818cc7ec1c6e065841ab1067cd6901ab36fe33e22d1fd1fc0ac5e57b22210e01f40ad06c4e66e847fe86f74b0419324a02244e122634b22301fd90481be8134073c47e18d802e990810dba6480432e9920100ba654047cc1ab353a071a81c686a406aac372d92013373f8305aca070944069901a600ba54280418d4a13bd8e13ac191f907d1bd9ea16b82e50ca01064a14941bb9062e01af84780a901fb81c2228fd4806f804b060678558c1841835060dd0953b41ba20b10625a5) (cond (Nat.blt j 23) 0x418766b96e6076a96d818e706cdeeb2196816330ae63206bc069d6e652e94a8100184181e07098e49f066518cd1f4187706fe81be85e426c94a872a05789cc96d81cb406bb59e55b026e2068fc18b35b20638d5c12996cc7ac7b12b96b52c5cd019ed67d56d6f656e06bdc1be106e06d01c061d41c2006ce81b3606cd01c3b0dfbc28c1cbd093e00072f13891b15ac1cea06801a25d065b01b3206cd01b3a5bf072c59d84067a948430619558539436994a017ea2600654fe06ef406d606cc9eec1b36070dc196a070cd5a01c4406cb81941bbc2656ed46e26201a061a818664e20da5438054f76ba19681007070c4035d0d41006070bcd80021806d9c0281c3d00a581b7300b101aea00b0c1aef00b081af000c070e802c1c6f00b071980281d7700a064bc0241c6f00c06cdc031b9402dba0029ba402419af008067a801c1a29006068f80141b290040728c03b21d41002072fc0502001d7b73906eb0c06aa0a060bd3e070978548c0071f0649ce01bab070257ac1ba1060b97b1bb05c8306bc5ea10d01aed4bb065bd2881af506fd81aef72c34e071994cc247e4bd793f9043622500545cdc1baa06f217a81ba0060b57adbac5c403ae994106bbde990c81aeb4b9065b52801ca406bcc1bf4b86e74b041bb6524eb87109053e80071dc606a89fd4d73306df01ba61018295e76e743b463 0x48a97ba6c73b04373266a54a632a0470679406ae0b90ba0a852a631a042990ca017f106d90995a864a06eb2192816327372952a18e81066fd8c61c2c100a6322050a8c4281064ba3c71b0400af07c7286f900a6422054a90c6810dba42806e931cec1019fc2a829c1e428c2ac1965061b1f91b072a81ba506e8419b9065fc1ca6060a9c2018301c1ca200a8652041b7c56a679065178068f1c0dba438047dae931c6c1ba6c74b04ca904281065f89001cc1f429028418bf072901866066ce56a10e81501d35068c8193e5ab066a969c6172068d8c00a6522072e94864165a843a0436e94e0136b065c8007e06c07f07506dd5ff819ad7211f506de41c7a126299a19061c2c10eb9328042e4c8201325410a05592e579d2c1669001e01b6f7f80669ca2c36e94a01065cae97212c1001d418c1c818b006e06c0b96528041b6b7f40668dbdc0372a4816ac307a83eee7729a8163c060e18f5763e66e92a641a040062a81b81a41a81b41c15e01c70070c418a6062892c418a46610659d2b1bad9890067ccd06db41b6b06d9c1b65620065fd8d01c6c7f02e3bac843a05fd5aa036e8ca010eba3280402e8c9015a500ba52004ad2d7210e81155b95b4f66973e00eda65057b4372a4a017f2137635b9d652a058cc063b063070f84b9d865a041b380ba1342ab26c0b54a00a90f3001898e419e7))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x6952dcec107b2bc339863b71b041c3452d6e852b004b1c843e03f58c18e41bd49588d2b41b67065526003dc4a41d3b074b43c02a81933066b8cbd5987b84e73b06972e12810049c4984a019630f212d0fb1210f71250b969ca98c01d28076e81ab707f074e01af7641e63066ec19ab62c008643705df8025508017a80a54328041e740965208042c436594a010749ea575d2c122e971d2c173a00dca96042e5cf5491ed81bb706e8c50639940e507f0b86fc0aa06a06acf5939cec11ee1ba1f4b9d642a06e57592c16e96801210ef0f90fd0eb076b81aab074b01aeb073f2a57212c17387b106ec8196006ac02a87a836e54a0106ab6e57212c10a31a2feca8790767b29a814a095dca4a06576e9281a42c71b06e9320ec100a432004198294d06352a310a040064ac3d438c3b5b943c02f42fc3c419c1d200a1076881a7f060a8025949816f15f7073bc1cf10739ddbc19c1be22660a80dca94805cac1f14c13c9e91c9e98b1c6c106e90193c441aa01bc1a81e21756bc6bd00b9524042e54820195a863a05ad819f51ee9b612c17326ea526431a0698f1c6c1431870b05498c428100388e1369b9cec1b5da64a045fd9d45d8196306dbda9000e26b60bf0e1067b24a98c68194a632a04d63506db1a8657219281064fdca1ca406b20b60aa0bd072d41bb07f7541ed45e5072f419c36e95201 0x4cb01cea7ef636da8e76b0419bd066fd6959d95b036a14a0195c863a059dc1a2b852b71b053e4f32a06fc91d9aee536a0a8100197e16013413613513d163075cc19bc0f4081af267e701cea6e5076dddf01db917f0758d8c9f95ee99d959dfa52f99f01af44bb6a57ed1a11a31a200197d13f13116713513412e075c9b073a5b901db677b0f3078ac1aef076e81d1d919a81deaa8dca7a05df80329c4c17f606fdd11968837298a0100dca640419bb652a71b058aa0c6815e5064a819260718c1b7753753653a7a7004e1cc04b85804d04ec4b140738998c1db37787f106ed818a306fc8ac94fc1de53e8075adaf41daf7740ec078901ae8073d01921441bb863f074cd9a01c2e401e747bd7b04bc0758cb1e9b2dce812e82ea5fb101be76b057e07c94a863a06e18c8241004f04a81cfc1287ed06fb998d6959a599c59773fad681062819900065c1ca84a04c84e81cfa126381cbc63d076b5dc9fac1bb0061f41dbd6b7076a5db81bec181dbf3e20e6077f81ae2073b819dcdc1c3c06dc158476ab06f8998568dac999458c25700bf34588b801cb62e166300029509015330a000b86350465306ed00196c72613612412e12912c073d84881db9281cb86b307695da81da976e7e706fa36a39cec1076e8ef41ce906273263852b1def95b54f252a18a816a506ef18edab18fcaec18792ba661) (cond (Nat.blt j 27) 0x17a9138079c02801d2e72906cd01dfb7e0741ca4072881c7e06ad91e81da3081d2831b8001a3075ac5f868469819e1172072841da2066a01ca3479066a81e6f074b41b3306ad59a81c7d064881926071edca01dfa7bf076981b375e366838182c681a6f00a9543041aa45a75a906cd0f96cb43a06572d0e81da5e74b059e41ca9101d7a0fa6af071d5790d6633aca6c843a04ea16f0d39377d326410a04bf4017c17f16b066e998c1d26721077cdee019a76a30cb863804187e3a206aa589c58dffd38419a446a0cba6280449103c077117c066dd3073f4182a063fae179d2c11a50cb853805a9c1aa767e4666220fb064a1de468c017676e074f85c45d05e45941eb2071d01d75065ec1c7646c065f41b34079881b2606aa18f41c70063e505b1071b81ef26fb077b5ec81e6006ca96d96c98ec02e9c4c1574301b2700ca8430465a85ff5b13a06d9ec1c6a3a15b96a437e864b71b056c55854aa1068152a641a046a6cb74a041c7a005bc5844f85adbd01de67ab00c865004193f65c842a041a2d065e01c7763a374841b70b044d18aa10681064d1001d885b44e419a86a70ca853805ad41a7967066d4385f54af005845a41d3013c163166760168064073c9bb41dbf7a40fc078d01af800cb866059c826084201075e419e2201af8064d56bc707ac41b6a06da019ea067b01c3c6b16b2676 0x17f016a072aca381ba70799819b21693370fed65804481fff5bb2928127b0fb007a079c7c1f987bc7847d87907c47b86f81ba6064ade06c802a41c6400a8720041a81881c61069bcfa95c82b065690ca81a95d73b04490182a163060981af80628e5698ca810728c4c84ab6939cec1141b7e33900dba64041a22069e418616e70618c3d97d0bb15ced931cec1d9ecb6a0401be1e71e41b71e61b606106ba1fd992b62bcb95d73b06d7698a81b5da42a042069c41a756263330f806d8c01e31b2741ae47f2060e850f0180067f07847806c06bc78c6d47886fdc06b8dfc402a595c1076bc1d70075b0cb588c1a72069881b74061e4183ea9c543a041829060dc02d509012b4071d81a2a0659d5b5dca4a06d76192810688a1939cec1b5c832a041829060d2ebfa1a81071ac51b593a0ec1006bc6dc6d9eb46e06d46ad206ae5f9ca067a9ea4182d07af01da60759c1d63060c0fd81a69060bc1abb076f1ca0892e7219281060c0183173b060b6ebfb5a812ab071b6d7590a810b7001d791ab1b4076806c46886d4e0095321041ab40c52108040314c9017e000b5324040254c98100985320402150c41076f403150d010729c1ca36f6064d1fc8192c064b8182f16312a00dcb50041eaf074f0bdca801b2e06ce8fa419bd93a870a05dd0f9c36e4c201db9e76b0400678869069c1d6c1a10b96af)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41b396326285ed072ee53218e817635ea3f201b22b225708cc8c48d0192a522079901ee80ae0a206cd428c2901aa10a662f07dd6572e0e8139af80372540162406b8d6ec18a906cd56a81cb7062ad7a41db33ee94ca83a05cfd798fb8022622722d060951235487fc8948c01a6b5c8a08ac8bc7f41ea4061a41dbf07be42a82883a12f42e84a82c71b054e01bbe1661ad10d884c01b3a06cf98c41901885b452c1db066c06bd83f82062981abc06b88f89cf05d41bbc076d80541a692332230608c89903c8948b88a47ec89c7f48ac8b01dbd0a80a00b81ac5373614bb16500ca877069cb1c6c106cec1ea006eec4b58b81b370617c186516a00dca66047076b19a01af262600dba66041ef3072ddc9c1aab1750628ccb17f17fc4cc306edc1db11701a03bd0eba4280419e7135067bc4d975b2604cd463306aa0096cb84a05932e0e81061ec024c22507bb81eb106ed8fba6e73b06e939cec123a079b41ba606ec1e9819eb3bf26096cba4a041ab15ef061dc1879c64e73b04187a5f3004066800181a64005077912b00101df7061c40147e003fa9c410031ed072c40081bb8007e87f47d52c418ae6b1007b47dc1de31e11fc1e41ea068c87d07987c01e7d07aac1d7e06406c982bc1c6a071060f41801ba606eb07061b05843590ca0100643240419b9066c419084201360060c4182d1c18aa 0x1065bc182eb5ca64a0401cb07ba9c832a04018d2781e500507d06b840109981aea00407b06b8c0101eab00607a800201ea100a27106ec40249c01bb20082610778c01c1dea006077ac0141fea00407fa81830001b88f83fa7210904023e26506b0e10b9081838077e01df406fa81c4026306a09fa01bf90704aa0779c006c06623123c23d2602622650bf0b306d982d02d41ab20b7077d1607be43181d60074e81b747af0798657210e817285a5077941a664daada85c999b05ed7b4186667006dbd9c58a80260069f81ac8f498c1a81eb53a607adc187c077c999418e906fd0193f77c17a2a106dbae5b9cec10c9632804023d060d48c48e88f88fc19c9802e81def079c01ab911107bd03dc1eb4061e54b88081bf17797a85b606bc56dc18b75b55b80019819c8d88dc8e88f88f08fc8c01834064d43724ca010b8079b81ab795a842a04506a9803258c416a3060f94a9dd81ef00aa06cf42ac2b01aa9076f4193a679667a62b71b0599257298a816e5241aeb5e3062c41b3d636062cc1cbf5f177b3f606abdda063f75ef001806081ee506a801cec7a0008b9f06022f069cd923023323723522b229238060b450b20aa0096532055e41865064b54941e6706ac15dc1eeb07af5dc42941b380a60a706a903bc1db867406bf01afe95ca82a05df5b84553806b9d6fd3d418ad4fd07c941aab) (cond (Nat.blt j 31) 0x1077986d894e3215430a047096521804565a832a05bf8024ae019ca2ac0722a706d0bd0bf06b075070f81e6c1c898183d07cbc18f4071a018242337e8071a98f002e191416fc224168a6c832a0418b50778036988601843b70b048590c281002f432b206c2b306110a982f0191d06f2a80670b7060dc1f29063b81c620669c1fee064dc192a06ce01b3007addff9f881e205be071918d8bb018f207af4196307889cac18334be54a832a0456f9480081f7c001aec2b306668abc1a4ac0a8c2e8a941902d01b1bcc5072066a149418eb101e3f078cc3ae8860106b946064cc1e387670608c1b3406cb019a36f607acdc9cf077f12e836948601001a4ac01ae90630b75cab0aa42d82c4184198ab4189e6f006f0669548818e821a870a041f3a7e72e5101e3d0dba218041ae1bac832a04192e078cdff81b2f06081ee4b89cc0bf4006b95f0622a90af0ae0b370194ab0aa9d0ad79a06af419200648dbb018a306b841e6c060b41f3100cb83304e060bb6eb9d2c1dbae75b0448418a70648836e48601077c81df4b9c832a042e9486010ba42180538a9720ca8142a870a0656e992817fe54a872a041b3354b832a05b90df0cb4394bc036d486012ee001ab7442949e9250187227b6be74197306abc18f2063d4db0dc8c940372d48108186d06ac0186c063f8186b06bfc00c9e428d2079a4f9c1afc 0x401023451c818388906a07a0642300052c0150848100706d8c8980181b622b400506d841a80101b602220040bb06698018bf018888c0182d1f0670052f306df80102e01baf0032f806b94008283500bf82d0bec18f20b70b2582a02bc3fcbe9806c0a970ba829dcfc194d5e314197f06e801eff2bb079a0dc9507900a543104ae01e89c8fadd841caf54a862a051a49c0187926142a631a040502ac295306854bc980fb0b00b32fa73b061256fc9900219094100a6420043072a81ad1949b09c88949848690c2812403c284bc8280288e2f60af0ac06cc03e49814e4f92e7618a812ca0feb92804b181e3e065a0a82e5b9d2c1002a0bc8bbcbb8180d2ea402e98860100a6212049a818c8e41ca23be0c282a06dc990e1c2c1065c04001e0607bfcaa4019484411002e90780a5101b6cb95d84b04d0b95218040081e853fb00206f433004541c750040770e76800cac41b3500307ddc00c1e6900207d9c02ac3caccb841c81d8e07307a06bec1b0ac41c6d181ae8081c6f0609818270798419660789d989b896ac19e057f00af0af4d2e02ab0e606f07906be83841c41c6c141ae77345a52c1b60061841f33063e01c62079c01f691e05e83f26e37b66b8)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
