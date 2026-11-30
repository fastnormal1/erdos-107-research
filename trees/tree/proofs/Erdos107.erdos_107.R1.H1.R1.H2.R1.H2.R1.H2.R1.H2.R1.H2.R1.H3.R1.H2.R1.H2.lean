import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,true)],[(893,false),(564,false)],[(893,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432ea4e010020f9002e43f4261d8e01004d02ea54e01002d026194e01004c02ea50e010020f2002fc3d0261d0e01002b426190e01004a432ea4a010049c2ea54a010029c26194a010048c2ea50a010020ea002c839c261d0a01003f82ea4ca01001f82618ca010020eb002ac380261d0601002a42f8261d0201002882610c201002e8261c4201001f8261042010039832484201003902e48420100388260842010038025884201002f831484201002f02d484201002e825484201002fc03fb7101002f403fb7081002f403aea501002ec036ea481002e4036ea401002dc032ea501002d4032ea481002cc032ea401002bc03b72101002b003b6a141002a80372a081002a00372a00100298036ea1c100290036a604100288036a1d4100280036a1cc100400c8764040000000f041940261d901001f002ea5481001840261d501001d4036a11c1001cc036a10c10066c0261d101004640261d08100000023c1008754504006e00a654304006c00a654104006a0096541040068007654104006000dc733040780361ccc1008009873604068035d8d4101800d7435040000001f040261c9010120074321040400190c8410150065413040140190c4410050074211040188004321504010600432130401000001fc1000002f04000000cf0400002fc10000002bc1000009f040000005f04000013c1 0x1008ef6a4c8641008e48fb6a0c86410021ff008d84f83aaa5cc8641008d04f2a1cc8641008cb698c8641008c3618c8641008b82f1d94c8641008b08bb710c8641008a88b3690c8641008a08ab650c8641008988a2a50c86410089089b610c86410030ea00f76450402202220fcf74321904014398039d91410030e300e75450401fa1fc0f6e743219040086f00082a401f61f80f2c7432190400c2f002dd9141007c87d03badd0c8641007c07c83b29d0c86410020ec007b47bc2d5d90c86410030ae09854380401e91eb1f265432190401eceda870904007376532090401e8da871090401ea06f76541090401e50fedcb80401e30fedca80401e10fedc980401bf0edcb980401bd0edca980401bd0feba980401bb0fdba980401b90edba980401b70fcba980401b50ecba980401b30dcba980401af0edcb680401ad0edca680401ab0edc8680401a90fedc580401a70edcb580401a50edc9580401a50eba9580401a30dba9580401a10cba95804017d0edc65804017d0ba96580400fe16209876580401770edc8480401750edc7480401241750ba97480401250ed87480401230cb87480401210ca87480400ff0ba87480400fd1320b987480400838c00fa12f0a98748040103b4011800d7545040083d00083f000e4128098764804013f0ba954804013b0edcb3804013b0eba938040139) (cond (Nat.blt j 3) 0x4017b375a65b74b040179373865b74b04017996ba74a04017736f65ba74a0402fea6b874a0402fc36b65b874a0402fa1e5aa1d28100be256a1d28100bd8d9596a1d2810021e600bccca0d899661d28100ceb25b5cec100ce2e5b5cec100cdaa5b5cec100cd32d75cec100ccae975cec100cc2e575cec100cbaa575cec100cb31975cec100caa9975cec1004bae571cec1004b29971cec1004d6e7190e81004ced7190e81004c657190e81004be56990e8100ba0bed0e61ca8100bf2a135c6c1004a21935c6c100be2a0b5c6c100bdaa36e06810048a1931c6c100bb6ccb1c6c1003fa192dc6c100ba4bad0cadc6c100b9190aa06c100b958caa06c100b8d4ca9c6c100b84caa1c68100afccaa1068100af4ca99068100aecca95068100aa15261c68100a998e61c68100a914e61c68100a88ab90e61c68100a814a61c681009f8ab10a61c681009f0ab4ca61c68100ad19521c6c100a982f190a1c6c100a9d8ca1c6c100a954ca1c6c100a8ca950ca1c6c1002d2192dc2c1002c99061c2c1004ad949c42c10058d909c42c1009ec5d50c9c42c1009f3fb6a1e41002a3fb619241009e3f6a1c641009dbb6a1c641009d3f6a106410028372190641009d3b5950641009cb71950641005dbb61c8641005d09ab6a1c8641009836e508641008fb69908641008f09a03b5d9508641008f772cc8641 0x72a3dd2c1009e7b5bdd2c1009dfb1bdd2c1009d771bdd2c1009cfadbdd2c1009c769bdd2c1009bca87a1bdd2c1009b49ff61bdd2c1009ac9f6e1bdd2c1009bd1b76a39d2c1009b6ea39d2c1009af69b9d2c1009a6e9b9d2c10099c9cf61b9d2c100996e979d2c10098d1975979d2c100cd72bb5d28100cceebb5d28100cc6e3b5d28100cbf1bb5d28100cb65bb5d28100cae57b5d28100ca72eb5d2c100c9f2e75d2c100c972e35d2c100c8f2a35d2c100c86ea35d2c100bff2db5d2c100bf729b5d2c100beee9b5d2c100be725b5d2c100bdee5b5d2c100bd4386a5b5d2c100bcc8af21b5d2c100bc48a6e1b5d2c100bbc89cfe6a1b5d2c100bb72d75d2c100baf2975d2c100ba6e975d2c100b9f2575d2c100b96e575d2c100b8ea575d2c100b847f32175d2c100afc7e8fa6a175d2c100af4faf1975d2c100aecfa6d975d2c100ae4f9e9975d2c100adcf961975d2c1007a4efea36dd2810079f1b6dd281007969b6dd2810078e5b6dd281007847961b6dd281006fe976dd281006f4edd976dd28100d9adb61d28100d929b61d281006ceea31d2c1006c6e9b1d2c1006bc1aea5b1d2c1006b46d6e1b1d2c1006aee571d2c1006a6a571d2c10069ce96d971d2c100694e8e9971d2c10068ce861971d2c100694dfd972dd28100cbaeb21d28100cb2a721d28100caa9b21d28100ca25721d281)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x560a8fcba81904181a12bb5da63a06d7698a812a862a871a04258c82014cbc803b2ffb62811ad0cb865804022d37a1730fedb68046983fb6e6013a63a83b60fcb658041f0580290f00a964704584cf5635e0feda68045a0690c85b0ca65280432994e0107a3323c8ce56d90a8109532080528cb9450fed868072ebb62c11a00ba86580400faed8710906e761968154036a3a806f0ba6438052bc3c8bbc664a872a047e47d42e590a01b9da65a041b43f2e5601003a772ea1e412bf0ba843804ab003611f536f4750fecb38043fb2d6010fecb9804bb87e83fc19402d4c9810fb9438042e590e010b96528051a871e712d0e70feda98072f6196812b4652871b040527edafb8b0403beb9fed8a0403bccb9ed8b040522baedc8a0404ffda8eb7b0402f7edbf76b0402f5edaf76b0402f7dbae76b0402f5db9e76b0402f3cb9e76b0403e0caed76a0403bebaed76a0403bcb9ed76a0403bacbad76b0403b8cb9d76b0403b61abca9d76b0402efc9db76a04046bcbd876a040469cad876a040467c9d876a040465b9d876a0400e5b9ca86a040461b9c876a04043f17ba9c876a0402b7dbae75b040374cbad75b040372cb9d75b040372cad875a0400e7b9ca85a0402a9edbf74b0402a7dbaf74b0402a5da9f74b0402a3ed8f74b0402a1dc8f74b04027feb8f74b04027d4a1da8f74b04027b 0x14e9c9d865a04f903254ca01013bde4f3c9d652a05f3645281b106200ad436e99601c9dba6a0594a9c6c10c965280403fc2b022542a42e4362c03b6e9c11360f40b31a4241b03d83f6e560100ba9500440b6edba8790432ea160100e90a9ca97276996810c954280403f35310fa0b00b92a000fc90801e425300f906b0af0b827f00a953bd4f47a01e01d41e47f81e8188490a0b906a4ad4653a32b31f60095326041a148850a4007410104d8c2550420107e3ad4aa7594e8114dbc00730654b80b40741f90cb652806a7594a81cbfed6a045e803e827c601c591b92a069b372713d03ed4d06fc1bc1b01c07d5d592d1290906438fdba6219040299480193a652a04d0cba5280501752a21e346e7594a813a24eb0a53208064a9506813353230760059402e994c127000cba6404ce832d94e0132765a843a04026f369477303b9758036e98411a74803b699411bc16a009542404255082014e906b32b32906793a642a04dd432e4ca01b9d653a0403b33e13e30b807006b43b26417e13c481832f6996810603714122ba54c9819c1f144e24c03b12651ba6832e596011a126800964300432e50e013380096426052e43813e46914444e83fb6d6013ba00a8650051ec1841d032e54a010cb9538044cbfedaa0454b80cb520804b8cbddc00fe832e99601277172005f4e9119cd8c4c41b432d4ca01) (cond (Nat.blt j 7) 0x10e222322b089ec1d8590ef01e42b5680fa0800a891f52acc4a33e3293b564828c2896cc5847f81bcee57a41b82a96ac1e4be880e122a06a2225b70f116cfeb7109051f959032550e0107400c952406552dc6c157b325410a064a9906813e1001f836994e0106e4300035a43403fb2d8147d0e812c00c851b8b28747c47e4a04b82fb134645a45fd6a84d96d0fd25aa1ca8157914f844882305c8d1251ea078514ec046c3fa2f95c5f56c8fc87e54e13824aa1c6812fa07695a872a055c01dc2c95f01987ec4d01a4046947b2f6505e8600fedb4044b858d6904c16b8fb97e8a2f90eb3435244bc601ce56a1ce810af607e004660c03fb6d814734754af105a850fd18789090b2404644724744764ae57a47c06900fdcb604d0695a9300372e8411670ff00fdba5043e53a4bc8bb86f83802e994e012c02590d0106a3653fe17052d009642404f915a850f33b20e10c53208058ea1ca81c5da63a0400bc376c5da62a0559c043c3e64384707403fb6c01755f479119d1a53cd2acb2e42e60620c964380418c02550d010095422041f41f06f459500a85661e50ca643804ee54ff7298864193a872a0423a50e60fb3c00e00c9320804fbb27594e81008d8b8174a14d5cc6e86c95f4ea5652f37736deda71090656a10e8196a843a05b0096326054ed4d4900eba6307ae98864100eda67046dc40f0 0x1324242cc6a52e02e869c1ceebb61a81caed86a072b6e1a8100ec864043ae90e010feca98041bc752f36c00dba67054c8bfc1a04d804f118df86dd5dd5e57cd9a95943b2a560100ca9520468403b2a14148ffec87190489004a20712e5460512817b98f802a1c4c151f06a0665275455c417e3602fc5330f72e9c64153652e33b15d4a917a1951cf061011fc1b8b893a4df57ad263b750f41a0191495317c33e5312fa00ba86405047c5032ea0e0146136e0edb6580594a51760b53208050314cca72d72a0e81104d46a86ccadcacc6983b259601ecfda9a0404e13661f60ac0ecb9580727b61a81ecbfdab043fb25601001852f18b906244f200ca87304c90a1a12cd3002b37d1c12e90b8260c820146d5bb00a8715058a8c5d34f4dba87190656ea0e8116932b4fe2e70eba838051ba5721ce8195ca83a07f721c641253a3aff72a812fa0feb958045dae7b61a81013362620fed87190509c2e594e0106d0f02ff2bbcbed86a053c772a1c6411bf4be16d00dcb6707b3f69a812b30ec65380402c03b6e141fedb71904e8002e1c441014b8cd91e128803b661410ed9658040372dc412be2ba2b82f600ed864041a53d03b594e011a82b243c4eb36d12d0190802a450e302942916d458c23f757d00a8d74cd2c29028d6d058978089d2807fd3b95997a92b1290f90ee81bc1c02ad6b01e8bec9))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x113d1fd1fc3ac3a652e0da5328041d092392004fb56d0660f23ce2ac6af5a31b667f3fe5f56098bfb6ea2410db6538072b6d96810db6528045a94a03294ca010c7f49dc4d8fc4eafee1c424106d232003adaa8ac494b0648c297610e810dba528043b694a01a5b843a048b4032e10c12e41e7015813b94d990e51a96720b9542804fb0894fc1a8caa8037210c13335a0572275b9c865a058dc871090484a647c47e226b9c843a058c85b8b0da65280402e4c901a9d843a05298dfc8bd9803b6a4a010e5002ed5c8f9ca852b81c4d0aafed8709051fd1848bad843a0432e8ca01270238142e9482010f30ba6528053c194a1c2c11ae1f9002d09e81a860a347952a871a06d7610e8100ba522043b6d4a01014a88dcdac32d90e01014a02b53f94b18a91f1d3b93b50f30096432057b0307b00dc871048dce855d14f0e948d43c86d06d9394052547968ec839c6a07ad6b569dadc33364e25e84e41b50610bf67e5795751b71f60662fa22cb5c863a055c005235a56b560ec07a5894807537856b1d4e59948f01c820bd3eb5730740730188148973af1e8194e1990032e594137262318dd95a48e81c0ec91d44cd7886c4ec13804d03883ad94e01256e94e2a7194e81ebfdc6a0528804fd0ed865804dc4dfd13a90e7791c02f85fceb59883b6996014b600a6430055f1ab17f088c037299c1 0x15f272e4d4549ec2a0ec5719da01f8a88427a6745f04bc0a20a0603ae4ca012a54fd6e3b9eda5a05d1ed687e81d8fa54a1c3db2671687800b213e46d0cc91e5e35230a672972b4114dce040a51429c70979549d3ad3a4ee0e9862354e31fe2000b113d323737757894894b93e1abc284e1ae207ac9a13e95dd9ec00b013c46b322717854842913ddcd94b5ab8280d1ad1e86e972772938f449d802a10c8153e4aa67b0a228ed482740cba4380428c7c832e94e01ba4d71b052f42594ca012621f732a410a048b53fcdf94a990681016942a04d118cbe945b94f96f30724ef6a6a9c843a057914d92899cc02a55041ca5d84b05381cad4881d43b6a56011a11bc0756fd00ed87507fb5c424100dc71305be00369c4c107300fed85058f96e9298fcc1b002e4c9810eb9528042e54ca010b9320805aa96a92b04be4aa106810f60eca538053bbfa104241b9eda6a044b329ba12c13ac22b015f0485b80b9df624429262190adbd59a97b910edb95804ab83bd3952ed29d2dc1a2e7610e8100ba32205aa47948f4a82d7210e815e4014943f10a1960ad9ae56b4b19088e9075b3fedb8790426662233f90a10148c3e830e94262443a215758ad1add6ac6f9a9d3b48fd0638cad865a04d533014855dd5cc3e01b1090700ba65204dfc036e99413fc4d22b06b35a71ba6a32b22a000db8710432950e01) (cond (Nat.blt j 11) 0x1dca8419056a54843b2a16010a23e53e33bd0e963280597290e8196ca43a043fb19601164165012e402594d010732a71b10037b50044b61a30046a30037660026ab17f003dd2c468d2c9d88da5df438428d5d18a15a14f9bf9a1f52bd6f5441c439d8d01d1b1f40635d8e98d82a5f30db50346095310804a5311128194e1c6c10eb8638041a95846a09f800f317f4ad36577907f6245641f16fa2b935f6360a521673e0bd53a6f106d6305db309004310104258c420176a06f070595b83841b87b9aec36e196015b64f9863b71b04a99bbcc9904281005e43b41e57f94f8cfddccacc7658c01fc36e10e013dcdc2d94cdba81998a50505841b70b055a0b62a36176406906a41df8259042012244f35330eb86580400e81745ef33a76e0745f95392dccc2c94bdb98189894c518ad02ae00ba873041e4ccd5902dc1907907fdc81d80194198c4f20d5993f0d102b05386086f03e51c54e9ac41ed14804a01720e60725f75373387310b052d6e4060623cad843a05589dad3e83b68ca01a3d841a04328c42013803b6e8011bf1e06f462a841a043ae98a0146762232b73875e0ca8438072a36dec100db7130539c2b191b91f46f552a841a04282976d0e81fedb70905da8eae992dc2c1509b54c5902c10ca53180405b21610b556a5bc0615e64fc32773b5265326b30a5486c87b5bb8299c801fcf 0x10a3582ac80f243737d4311e56e10e8126f1ea6e9ebafd8b040060f91c01e99d94a87f05c0617c00d8645058fdce58d432a196017790687b56e96ab06b26c26b07e0e953280618f5c6c14300eb001d528c19025b45b806e0c00700711f616a0720746714a21f45976367364e66b94f4159ec4d836f96f75224fe4ec0e91773373a821ac4bb4417b23f4a843e45ab4006f0701f5169071073670061060cdf4a11f35566357354e56b84f330a2a35b2119e84d40361c4c16f76f55204ea3a60e717519abcbac217923d4a643c3daac006e1676a46784fffd87109045ec6ecbfd8b045ddbc36e1c4241001b59a99f8dbcbf0c88cb539fb2bf62c10eca658040060b81a87b05811c18060a960096322051dc2e58ca011b70ab0c963280469818234b96ac7685d25ae069641a1f84037211c1626624387a95c43b048e19e17811d54e180ba64ddc03b6dd413f467ddba8419049a8900cba430656e90e81018f5c060791b86bc7803b590e0100d964705881c812c1a8ded1abdaac2c46b0e93faea1e412f90c480dbff72106413fe1a9005e4032e548117a17b01964a871a053902e990a016a413d004b1663d0f86bb4e236a7ac6a71742e501395012b96a873a0559d8ec07f74534391b51294e44610ed863805ccc010c40c17ef78319042014ba4764206376630a35775730ed843805ea57bc8450222)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x485f70075fa0065fb0055fe0046230037b300872150401af6b66e073e56337c09db1c98290e9c00b80b523a6631ae6ab06506712d1ba4f00756f1060852b0399afd5905dc76ed0c18294aa00c87130565c06b30b32380b66b2186b1985af55885d452fc7e50631b8d864109041904a93b41c9bb958d147f1230eba528049fcec1ff52a11bac865a0418dbc000af2341a80611276b95607357377c18ce80ec12905d0cac5cc19804b74a70b10ae23363c1a774c90d85a1b342f14180498417008dfcebd28c5cc5c8194ca804b60ae0ad2320b06ac0ac6ad1a6706c890736727720cb4e811f12506d6e97f94a40be6b753a0bd3231b3299c1b946e8c391e803721881309e85c4ead495f6ec01290691aac26b553837168cf81e54e8df1bec0061c528c2ac2b5aa9933d07d1505f01256a18e815e106089bf5be43fc2d4c420133a37947b1e947d36e3af1a56f4002a88b0680d59da99986b0cdd40b346457f0ff011fd2bc29c2a5a942958d08ac5fda9951ab00d8643041ad9a9da8bec6ac036991c16674254bf337060c002a551011650b357b0fb0636bf7ef47a0b43291daec6c03ae996010d1bea721968116526f6b53a04601af6e158017967662057eebfdc8a07f71c4241019f4dfaea3b5ec133406800186247407e67a52e2201747742868066643fc73e63a32e06e15380032ea1412714e5 0x42fc8e0ee5bc93e15b94a8036ea14176e477427185cd8d994adc6c11601e81701ea1ef17101cb41ddaf81e1cbc1ac4cc8a4ad428dcc17904c41ed4e513402e190410619d11f137806185d9d2a8f7634f8061c5d9418bb2f2060ed75b23f91353650ed6528059d14ed5b4a76a4732aaedb7109045b88e18c402e9c4c113b2fa0ca632805976d0e81062d29b6d0e811785260eda628059c18c83f294e011610ca8538051e4052e06c06d078183ae10e01062c0b9c18300eba85804186f4ea1b3db84109044f44f00501b08847955c8fac601c0666ae1234d406b5b4369060c878818381660eb9658048b1cdce73b4664063fc1ff1e35ebb9c853a0403fb2d0156e3e74746650eb6528043b194a0116a1fe5bf0161f36f70650fd0625ae0eba748048735dba710905cc119c895cb12ddce045293e226e32e52565b843a0469c5983ae992016200628058d3d407514fe0f80686f46f92227294b4735060ddcb403fae1414734630cb84380403b6e1c172e3681f70714730614bf0a7163220062cae865a053c068c015843d00fdcb5046d5c8c00d38c0093d00060d8201b847919e5dd5391ba80372a14176673272000c8641054f8182b7b937c00cb98504ee54cdce1c803e54dc1a8cc41ad185fe994b1c6c173d00326b43b0046a80066e300d864104010183f0047eb0057b20070e20b4007061e00) (cond (Nat.blt j 15) 0x5b816a479c746243f2ea4ad0eb943805eac02e5504153557165ba43a04eac02d948812ea0ecb52804057b0bd56b0b87722f726b0b21736264255a30ba863805adc2ea14e016b837a3760628818a03a100b532404933120ab4032594812ad169107999a256ea0a81b5ca82a047c90b94f443bd0029d7fc5b14914818e65ae90e8142c3bbcbeda9a0405710a42ed2610a813f5fe1627b64fb14781988016a0a312312447c2a977b13052612a00bac5a48fd5bd4fc2985957e82842c419145b577c1de892acb88457931a061343c99aaa0adc6c16ad6ab5e8346d0488f71ecd895ca82a050b81876002905982957d82ac2a48f0ba02d8477f4a840afd1186dd6c9de55817c85fcce8ce4f1a033b3740ca53080561a3061b81874653b70b051170060905ed7905f09b1788fb805690a10a60b30a8386d1e061e018ac52753f3360b03710eb95380418715ac17e06679c001fcb8c5848dd4dc2a44f46c96b5dd14edde8bf528d0ccae8032e95811f31f500cb65005bedec87d4856fca8db4b04f0ca8638043998f9a816f50925b6d0e81c6db43a043d7276e1a81061a5e965718ca81001dc1f41ec8b8ae82a04d91e8036e10015a376a5e317032a171365205d418666381631741731f2014f179db841edcc94b04d88b0ae02984d0186b55176b1f537c0619544054ae4c18757677694f61018237f6 0x400837e14790031c00878942e8016dd54d82cd8cadcd0f1217bd4fd1c72ebf62c116647932e4e44e0060a48d6d7218a81862d71b0401bd1849448142913121471223c3bc4b49106b0cb0bf1c80880cac68c1d03ad384a80ca81826dc84109056915fad7298a811f20050638c018c3760067b53a00057b447a0050f93ab005063880143c93e801168c00d9899a401c3e5ba80206b888c01dff0019ff4015ff8010186a003061d8008192001cd1e998e83c56bc6a43b02e8184a064c8fbd1b018b80c7d418696ee5b747000a85320562ae2f72751eb064b58d82a14d1ee47c918c01a57325ad57d0ef0e01a720fb418b62667c6f4ea8300a8646053d14a95c0eb50d96d11b49cd9b59a5fa55a1399edd588f2be3b92fb2f95ae4660a92fc01cc03a9e883b46942d463eb062d09906f9184f9c3434090e89c91b0a9c48899948dee11955b44e84ec072f1a40b41498dc2aa4a65b27b526501cb82f068cc949e43cddfc2ec43e9062c9b1ec3fc5352a952b1f85b10ef1f1061c0ef594b5c6c1baed65a04017e0be0e32760f06310e5606d87c58b17b16894b1ecc61b943c37300ca8750772a1c2413acdca710905ba018ac0979deb90e079cedda907ac7a559cefcfd8017c62d6c7ddce0183c2ee5aa2eb016855c438d8b02f02d05ed3a53fd4f4e88942b))))

theorem ok : empty (outer blk 16 700 17 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 16 700 17 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v893 : CC8.value h 893 = h 3 7 13 := CC8.value_turn h 3 7 13
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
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
        exists_eq_left, v893, v564]
      cases h 3 7 13 <;> cases h 2 3 4 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v893]
      cases h 3 7 13 <;> decide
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
