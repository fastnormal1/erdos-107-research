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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,true)],[(893,false),(564,false)],[(893,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4261c8601002b426188601002f826108601004dc2ea542010029c26194201002f4480261d0201003f8261cc201003f0261c8201002c826108201003e0261c42010049c03fb71010049403b72d810048c03b72d010048403b72c81003fc03b72901003fc03aea501003f4036ea481003ec036ea401003e4032ea501003dc032ea481003d4032ea401003c003b6a141003b803b6a041003b00372a1c1003a80372a081003a00372a00100398036ea1c100390036ea08100388036ea00100380036a6041002f8036a1dc1002f0036a1d41002e8036a1cc1002a003661c01002d8036a1941002d0036a18c100900b97640402002a1d90100600a8760040101f00261d90100000003c107900987620400aa00ba95204007500987540400a600ba9420400a100da845040300361d10100a00d87420402002a1d08100606900987440401019c0261d08100000023c1008754504007600c654504007400a6545040072009654104007000765410407403b5cd4101b00dc73204064036dcc8101700db730040540369cdc101300da732040440361cdc100f00d873204034035d8c4100b00d753104024035d0c410180065437040000001f040261c90100000033c100d732304028034c84c1008004321504018010c84c10040043211040000007f0400c840c10000002bc1000009f040000005f04000013c1 0x402700feba9804026e0fdba9804026c0edba9804026a0fcba980402680ecba980402660dcba980402620fedc880402600edcb8804023e0fedc7804023c0edcb6804023a0edca680402380edc8680402360edc7680401ab0eb87680401a90cb87680401a70ba876804022e0fedc5804022c0edcb5804022a0edca580402280edc9580402280fba9580402260eba9580402240dba9580402220cba9580401fe0edc7580401fc0edc6580401fc0ba965804016f1e709876580401f60edcb480401f60eba9480401f20edc7480401791f20ba974804017a0ed87480401780ec87480401760eb87480401740db87480401720cb87480401700ca874804016e0ba874804016c1af0e9874804016a1ad0c987480401681ab0b98748040083e801651a80a987480400c5fc0204c402170075437040181a401d509c100413a0097545040084e8008588012417c09876480401ad0ba95480401ab0eba938040085b400fd17509876380401a60ba95380400f60986538040085a8012b16e09874380400f1098643804017d0eba92804017b0dba9280401790cba9280401750edc7280400ea16209876280401730ba95280400e3098652804016f0ba94280400f713a09874280400bd09864280401690ba932804013409873280400b709863280400e809843280400eb12e098741804012c098731804012a) (cond (Nat.blt j 3) 0x1008db71d08641008d36dd08641008cb2dd08641008c369d08641008bae9d08641007abdd908641007a35d9086410079b1d90864100792dd90864100dc45ddd950864100da7fb4c864100d9ff70c864100d97b60c864100d8f720c864100d84d8f6a0c864100cfff9cc864100cf4ccbf5cc864100ceccc3b5cc864100ce771cc864100cdf6dcc864100cd769cc864100ccee9cc864100cc761cc864100cbf21cc864100cb6e1cc864100caea1cc864100ca469bb58c864100c9f698c864100c97618c864100c8c6871d8c864100c845c35d4c864100bfc4add94c864100bf4687f50c864100bef2d0c864100be7690c864100bdc5f35d0c864100bd45eb1d0c864100bcc5e2dd0c864100bc45a1d90c864100bc7fb6a024100783fb5d0241006fb729d0241006f36e9d024100af3fb5cc24100b9f6a1cc241005f3f9d08241005ebf5d08241005e371d08241005db69d08241005835d0c8241004c1d90c824100ae76a1c4241005ebb5d0424100ad76a0c424100a9bb5cc4241005a39d0842410059b5d08424100592dd08424100aa7f8c8424100a9ff4c8424100a97b4c8424100a8f70c8424100a876cc84241009ff68c84241009f7e0c84241009ef60c84241009e49bb5cc84241009dc399d4c84241009e03fb72e01009d83fb72a01009d03fb72601009c83b72e601009c03b72a601 0x1012b50ca1c6c1012c4add951cc6c100ad5949cc6c100bf9909cc6c101294ca90c9cc6c100c9d0f6dc28100d99d06cc2c100ce1d0ac42c100ac65cea02c1011ecc86a02c1011fca95951cc2c100a8d949cc2c100bb1909cc2c100ba9905cc2c100c89885cc2c100b81485cc2c100c99085cc2c1011c49dd951c42c100b81909c42c100b958c9c42c100ba90c9c42c1009bd95cc428100be909cc4281009ad95c842810118d51884281010f7fb6a1e41010ff72995241010f772195241010ed0df6a195241010e48fff9d95241010dc8f7f5d95241010d48efb5d95241010cc8e771d95241010c48df6dd95241010bc8d769d95241010a7fb6a0e410109ff6a1ce4101097b6a1ce410108f6a194e41008aff9d94e4100fff6a190e4100ff76a150e4100fffb5950e4100ff771950e4100fef6d950e4100fe769950e4100fdf29950e4100fd6e9950e4100fcfa1950e4100fc761950e4100fbc7d79d950e4100fb47cf5d950e4100fac7c71d950e4100fa47bedd950e4100f9f69950a4100f947afdd950a4100f8c7a75d950a4100f8479f1d950a4100efc796dd950a4100ee7fb6a064100edf6a15064100ea3fb5cc64100ecf6a1cc64100ec76a10c64100ecc6e5d950c64100eb76a1c864100eaf6a188641006cf5d948641006c71d94864100e976a108641008ebf5d08641008e3b5d08641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x165d874a04006fa96c74b0405e6b65c74b0405e4a65c74b0405e2865c74b0405e065ca84a0405be65cb74a0405bc65ca74a040563bac874a040561b6c874a04053fa6c874a04053db5c874a04053b95c874a0405b0865b74b0405ae65ba84a0405ac65ba74a040533a6b874a04053196b874a04052fa5b874a04052d95b874a04052b5a265b874a0405291e5aa1d2810149e56a1d281014955f196a1d28100237e014895955e59661d28100df5d97b4ec100fd29d3b4ec100f8dd53b4ec1015c59539cec1015aea1f70ec1015a6a1b70ec10159ea1770ec100ee9d9370ec10158ea1f6cec101586a136cec1014fea1f68ec1015859531cec1014fd952dcec1014f59529cec10149d9261ce81014955261ce81014dd9521cec100fa31d3b4ac100f9a9d3b4ac100ef1dbb5ca81014aea1f4cac1014a6a1b4cac10149ea174cac100cbdd974cac10148ea134cac100ee31d34cac100eda9d34cac100dc9d934cac100c95d970cac100c8dd96ccac100eb9d2e8ca81013959261ca810138d5261ca81013d4bed951ccac1013cd5190ca81013ad381ccb6c6c1013a52f9ccb606c100eb29d34c6c10139ea0b4c6c100df1d0b4c6c100e9a9d3486c100de1d0b0c6c1012f5ccae06c100dd1d0acc6c100bb65cea06c1012ddccaa06c1012d50ca9c6c1012950a61c681012c5cca1c6c1012bd4ca1c6c1 0x100ed87704ff42590ca0109543280772990e41dca9549053b6ebfb5e81bafed8a0402e9d90152e0ba64280772a1ce4137a5a90542108051c4052eec9fd8b0406e8edafb8b04052aec9fa8b040528c9fed8a040528b9fed8a040526b9fec8a040520e9fdc8a040520c9feb8a0404fce9fcb8a0404feb9fca8a0404fcdb9ed8b0404facb9ed8b0406b3baedc8a0406b14f6b9edc8a0404f2c9edb8a0404f2b9eca8a0404eec9eba8a0406a8da8fd7b0404b8ca9ed7b0406a5baedc7a0406a3b9edc7a0406a1b8edc7a04067eda8f76b040127da9e76b040125ca9e76b040123a9ed76a0405eedbe876a0400ffca9d76b040672a8db76a0405e8cbd876a0405e6cad876a0405e4bad876a0405e2c9d876a0405e0b9d876a0405be0f1a9d876a0405bc664a8d876a0405babac876a0405b8b9c876a0405b60e9a9c876a0404afcbd875a0404adcad875a0404abc9d875a0404a9b6d875a0404a7b9c875a0404a5a9c875a04063343a76ba95a040632438765ed4b040630d65e74b04062e65ed74a040628a86dc4b040626a86db4b040628865db4b04062642c765db4b0400aba96d74b0405fea86d74b0405fca85d74b0405feb65d74b0405fca65d74b0405fa865d74b0405f4a8db74a0405f665db74a04057dcbd874a04057bb6d874a040579a6d874a040577c5d874a040575b5d874a0405735ea) (cond (Nat.blt j 7) 0x11a334c0a1008b1194ac4dc5ce02dd9b13eccbc9fea5b4cac13256ea128107e240229694e11898ecf76152836ecbad76b04ab56f4898888032ea141dcba8390510ba652807b2e1ce414336cbbe5aa0ca81147e43f2e56010760b96428042e5886012ed3230ab00a918c402550901095421804254842010c04cef86562018c801d08441320d8721090529cf0ba8728072ebb62c1013d07219ecd98c347cc7bc7c4afb2f699681076095410807b6990e412f30ba64180401f14ef660506545d9aa050feda98072f6a568100eda7505098cc97fc9c8184cf818c7a419001ed5f84eb63c405c910fecb5805480e2dbdd090cc17f49c1f06007fed8730907b61cc6412b214035d09414a73bd181cc6bbb5c842414b6623c87d32b040cb5d74b044e82d5042010b9641804b8c01e24e06311459d9e4cb062f2bfb5e81074b9ca76a054006fd2fd2f58b83fb2d2011636753285950fecb98043f29da010fca95804d0fed748043fb5da0100ed875050d0db8d901ada3372e552411b2dcb9649043ee54a01ca8ed7b055a95d32b043f2a1a013285bf3b4712b1282569cca81ca7ed3b0401af4ad4af3e72f35e0233cb9d76b043ee5960100b9654041a42e550a015069800ab0792ee006a15c97e1384bbc3fb1da014a80feca68043fb2a2010feca980772a592410bb0a500ec87104035d914133832e2e6 0x12b82b40b5cbafd8b072ebfa2c10ba6508042cc4e42d761ff8ec100fe87504f98e80fdbb60c42411ae0e00cb54280432d48601b5da94a0652a0ca81142dcdf42588420113862a831a042f6d7698a81004dc259086010b9421804eb55d592a0ca81b9da64a042e988601da6e32b0407356d2f8ca9addec57f041300a96e55742a12f8dba87390432ea120101ab998ca8dae9c8832e596015f8731601a174ba6b354da8c9826150a0106e2c2a11d47eae5b5d2c10cba85804483aea1ce4127b2790cba658041fc3ff6e990e4136800a642404436507f3a10a30b1db873090432e1ca01480387cd9ddbdde0fedb9804029948010cb65280432e94a01cbfed6a06e975d2c13ec92a541a06e7594a810cb92180400a5db873190465b1009b1c8ced83fb6da01443fb6de010b10b2cbfed7a042c81f1394ffcfd43eb2ffb6281cbfedaa043a43f2596015bc0cba768049803aaea3b5ec10fba868043eea12013a06690cb865804ac4446343966e96cb74a076e190e410e0003a19f54e14b2129cca81ba7ed3b04006b53956915bc873a50a20a3cbaed7b0428c1b52d8fc0f983ec03fb69010bb5c3fa9da012d0d0ab88f0389498017613c0fcb658040660533563379351b599801d0c8410646eb64b3a4dcba8790402a1ccc14e00feda680418b72e9ce41082c913b02fa2c03730d0ad08cbee56e9d281))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x15793b30c96328041901bda3293fa6a45f0dcba81905098c4281963a81b04073563260565ebd8b05cd5883ddceceb91e8580585af8c9c400dba8504b2803ae99411c07326ea32732662f5403fb6c0155eac5bd4f9cdd1d9ae84f44f1864ea83cc183d5345d8a19bbf6e1ce4100fdb8504bec1b83fad960100edb670432b6ebfa2c106c4750fe2002f91a13e82fd6fd6740dba65804bebae990e411201211a012b4244783fe12292a641a04f9c32484201c9d652a04072577f1635320e772b46a2f317b2f76ae131130060c54a3f6ea0e41441883d10a4f8c194412707006e3ff06a0c52108041ab17698a8101dec4fd4b9c9c4b44b0de85f8f88680315086013f75bfc5da64a041b41b806fe6b62f32f25f55fd7a25803b6e9c100edb8504e060a003b61cc11394fe5280bc0bd007532105c80dcc2594ca010a1edb8739050f448ced5a84ba8b9bb6ea0e4116d0e92050c95428045b43e3276996814743ea0f8dbae76b043e0067c2e32bd63e0fdb95804fdb9e76b05143a00390394ec4f9c5bc05ee7735e25e662c7fd7bc77f1ed1e91ef00db873049b84a99dcb80af032590a012b94fa0660ad0fdb65804d9491e00c5420807fa1cc2413bd016f0309ed87dc9ac494b4f636201ba0af01cc28c19c3fb6d60176b0ec5ba7f30714f442000ed871042a1bb0cfc1b960750b376042b0f14e966f 0x4ea01845f86996ceea3b4ec100e9818be23167f45cedbf5c1b13a07392be36c21bc46f0684a1a4fd873090438807a83a47b63018737396fb2b4686bc3b2e56016f626737d736fd873190761cc4241dc8731904ae0ad83b2a560117f0b9632807b2bf62c1da96319046c81c8d88f01dfcded4060858814e1100dc87104a98aa02e843c01d8c84106d070094e891ad00de113432e592017fd353917f11908882d50860146f33c6e127ccb9d87b04746c0b24781730cb6218059aedb68ca81edaf83b0400629dcc6a02c142b0660b97328042d508201cb9da7b04ccdae00154a56950a468018a2004fed873907b63f5ec177b5a000da1ac599da0628018191581b25775a177a0c4592e5bf5308d91afdaf458c1c059807ad65f3134971b15a0779552e0d84d9761facec100feb35045f50b8fa85f003fb6d815599dab41ec255082010095422045945985c01e97cc0259098146800741010403b699412a9067164ed8710905cf10a64aa1c68106406301da0cf4e306995d5db8a4ad3e112a7e406e00ea877058f803ae9dc100edb7105ab0cd41c06f0032595014e9c9db76a0407626fa3372061a056f7681129c1a41a8490e4e14ab1b900feb7504cc403add88127a0052c400edba504591eb800c900fedb405ed87c0589eb8032f62e632678060a1facafc9b48ecaec5ddb90ca43fb5960106e567) (cond (Nat.blt j 11) 0x142d7f20e542c428063edf85e87fb6ea2410edb9580402e594010edb65805decbb1dfd089eed87a10ae0eda95804cdc2f48c96065b9c899818f99a98c8ac803f71d4100fd8750519a5aa1ce8106d0763002e591012230b9643804295895a94c802d50ca010543208042e50ca0152c94a873a041828b5ea94a052f83fad4e01dc8710906d721ce8133223007c07e00fe9f8c18e80777ff31da8fcccbee7b5da812785e55fb675389e992a1ce8150a83b23f5ec1bafec6a048af193b4ec1b5c642a0403f37ab7b87717fe0ab06385e9dda4c882a07f41c00325d40100c765504032615c17622b37f50096522041830009650204f9c6edffc9bc1a93f92e101637fb1ed12d009642404a322401913cc2d48420113d23fb21ce41403fb256011fffed31090727b61a81b5c862a0618b4c6c101de5cdcaa1fcb72190e413bd1e3062c8f85dd803b2a141b9ec86a06ebb21a810eca6580512683898c00776dfc018ad7737352ee0741e97018f67312a24ab2690696b75d52f4fdc8739040321ccc1512fdfe8c1342179daa721fb4ec100fd835043fb21601ebafd8b07b1ff4ec126e7b1da8101ca018a442e248a5c82d7299281289caed86a0465452b5ebfdcaa04006a724275728062806b3faea0e4129bec3fae56015bab9ed86a0721b4cac1864d32b06d721928101cfdbf49b8e9050e7dc87309040 0x1137096431804250842010eda7480419e1009432405af5bcc5066e256a1ce810a00790b9532804196f7ff0e52f20feb9480429001335256b306199af5afdb854f418233be060a7fb6042417a0008710305cca042c13b35a0095320804329502010b95408051a2e571cec195ba73a05ddf2eb61ec11f637b0edba5807fb6e064100edb7505494197e011b91a41860009653205b8430054326053c12b0481ab8194dec046b060ac1876123466064e5ffdefc180185ef4cb818700098522041f018ab07d463240372e5c17b7062f8a43000dca950403721cc11418be065f83f16b418046a96039c2f82a88d19dd5dc2d4ba02fc2e068c2e524b7c85d32b041b82a019711bb061cc1f95b028c6de57218a810a00118c3f1fe10fded8c9c03721d41064c50f018aa061d128df6ef066a5cf59e59b4bb5d0b10b406a0600610e56e506306456f065068061b148c00609c3e90f5ed1ee018340619c193043b7f6580325d50100ca95207f725524137cc95d74b0403255141424c9da95a0725760ec1dc95439072574cac100dc97504ccdaf9ad19895f803b2e9412b8102061a1cc59b4b852781fc2a000ee6607ea7a82f97a6064901e82d81eeebfb22810715212bf72107b07e07d07f0a601fa0bdd0b51577250c6410543108044c873109040321cd410a766016c0a800186045ca418382b9dc94219040)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x173c73a1ba288005432005de5ddde95e8403594c810ba653804035d95414a50730b4060a8182e0750650eb6538051f0006290186077e6ae3a2006dc18f5063a01f4c840254c801064b418e90a10a84fb064bc6c83b699601068d9ccc3e1fdcc8419647a91b21ba373062c5ec5cdc3dc1a0dfc2550c2017b67b462a00d64320418f437a00da64707690c824160182500dba47076d0c824124ee81a1327b2f20ba643804c829bb5d2810fea65804533800feca406e729968100eca630404ed062885cc4c52cc3d43e9a380062e1246a063a0197e50db9fdc3ae996010eba43804183aff5d2814c7a9cb43a0508803b2d0c11c3d024a15018280ef0070eb8658044ebfdc8a040062bcd95925184d062fdfb0196fc86d74b0477f500fecb40528c3a43b8e0ec865804017a063cd5a8192976e074fedb109056c402dc40410018a833e062e0196e00dba6706e9b5d2c1b86d74b050dc32990e010eb652804c336ecbfd8b041869279db871090594a1c6c1005b818e76ec063f5d892cd99998952a1ce814bd4ed0ba54280432950a0100ba6540403299501baed76a072bb5da817b7ebfd76a0403ad95810eb542806d531cec100cba5704192b7ba7b0326cadb76a07b2ff5ec1ecfd76a05b8d532dce8100ec654043b150a010128c186e47c4a0060dc197d6ab63b639527067c819f07e377d6bd6bb6b9 0x10783e97247203818a00b76f20688c1828064a12d4267a37863e065ecdbc2ed4adbf018b2145e4187c1039c1826006dc7a8bebf71cc241435063f8187a0ac015b8197836c0b85284f0062bc78eebb61a811b3065ac1878233ebfdc6a043ae486016eab9c652a040221067c41c02bd39c19fb6383bf00dcba70419ee10fb8fccd8c187b0d9c4dbd8d419722f74eacbed86a0402217f51e42f00bb063e4f942c406341a95dc6322ed36c2ec66e36e1e33ac1eb007fd8cc19ec06b066e89dcee818f5067a802e1ccc1061b3fb6dce410bd51962fa6db74a04da0182c0019661fb6c010c8081647a418c192d1e84a54a3061a018664694670ca63280432d8ca0140e7ec1c3841913a698f606c14d8ac8d29cf606c1b873109042e9cca01063a83acb8119418680ee141a6b731b80b0401f27e67be3e736dfb87309041a6e0639d4c0513112efedb8090436e9d201a73b80b0404bcb63d81b0496202291e4007ac32994a016306381873364bb4b95fc58efc852952112a234127007a418fc486dd1d01837438062e41a2700d871404036105010b60084103042d8ced8e17d832990a010cb6428052d52cd03b9fb87319054893e848c8b448001e25b476c0b3062c82c40064d018ff28bd9eaddfc6f5d8ddacf00fd645042a52dc3f594e0176577b0ad006f818e5062919982e470a4523065b419377b2) (cond (Nat.blt j 15) 0x5ff98e8cd8e8c18643a5724778069c49ac1a6f43842c2733b83b972e061b1af0ee9a8019bd73e31ce1cd818f243fb9ca85a0418b9141a683372e53a65a21ad36100dcb67041adcc0fe03b194a01ecfda6a040066f09a5fe4df90cc77357736353b3060fced1adced59ec1a6c266066e1cdc03b619810ed6528059dcef1784caea1edcec10edba68041a7fb6cc24152f67e016ac19b676d7f362f3ad060e4eb9ac4ebd9d4de01ab242c2686a9066e1c850850810b5cddcec1a662600653a6062dc02ea1901326016a419ac2610658dba41aa3064f4193b5a65a213c1273ff2662673ab3ac3fe0aa0a40a142a42b06876f7397350a023006755da48a06c4250c42010eb942804600cb9850539ee531cec1cb8731904893f71cc641064bd1982f418ab00884880021cc4c1873db1b048d41a250a40688c18a6068a4880192a18c902e98ca013a43e3222fec8319046fe99320ec1dca6319050909c40233061fc19fe008731505ce8dc818aa15a0c18a62aa12c0ba064a19ba1c6c42c159a8c1b402fddba6319041ac9b0022e061f1cd83b83a04a0fc818a20be06894192632a015d419ba22d572069bc19290f33eb2323773784c8a819fa07906d3f772172556e3f60763ea0649d8f5984f3a2062848d42e1bcc2067e0187938187b28fe1fec1827060ecff4398de4187d63f0e80bc015d15c419f9 0x1601b7765c801a6106bb4183000a9650041f9642042263d7a106bb8ba13d01948a83b2d9601503ae9d201112e8606bc1e9de07124183b96ba74a0490eb9658052813e00065a978e9970cac10608c19819c9ed3c89f8062c62b2e46f80eca868041c9342a73b151e76a590e41060d02d90ca0147ab6ca74a0402bf627108fd1e25b29d281b5ca74a04643a1406246b46b295ca82a04c065c50e325b5d2c1ecfda9a043b2596010019b9068d81a645ff2b706ae98a418ad0074301041a41ab77fa7e06ea068ac18664257e60699c01cc808178f078069f1c8c8bdb9c8c81b60098210804fadcd0fb41966181893b7fae9ce413e07f126c060956c08064dee7b69a814a30b9650806d72a0a817286a623000abc1a225f700ba876041aa929fb81ab573400a864505589dae9974cac17e451ff81a3f3b9b87ed3b04e12cb86c74b04031d08c17e7fdc420904a3529cf300066dd7bc029d514106a84036e1dc17e53e0b95c74b06e729d681b95c32b05f8003729d41fdc32090403721dc14b8069c91f83faea201303fa59601ebfdc7a072a190e4196eb74a042590c2010019a35e0061b9b981a797bc2c18282f22f36ba3af7a23e46aa09652080419e60b96528040150800172f06a8032ea1a010eba868044b9ca86a0518c18f656f061b92b52ac3ae54a013ac0018bc0cb952804ea0ea80067841976)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x41b380b97ed06cd83c1fbce00a742504192e064b1cd9cc1beb69c8424143f0eca76807fb4842412b9065b41abc6e7183b2dda012fd4e4675ecafd3b04032e1c4187ca32a04067c3fb06391c8061c1b3506ebd49819700e77ea7e6064332fa9da8165ba32a061ee8ca8146466e21f2b000cc01a3b6776783f7065f018e06fc5c01508481096521805a81480196606a00ca96504192377706ac9a9c196706c98e9cea1506cc0ca81b283a50e04647e37ad31a46826b2f24736dd2ac1028ae5b4cac1c9eda6a04600ca8192077406abc1b2b06e9419664617bc061f0193e772ebb4ec186ba32a065ae8ca810c96218058c9ea76a05eafa9ff4ec142ccbfea8a04032206aa4021508014f343a2cfac2b8f99adde9c187342c064d54d2e9ff4ec10c9fd3925729d2814b803b3eea281ecbfd3b0468a1b2cca81001aa7068941a222fa66206bcc18aa374375dba6539041afc06bd01d418ef0644300608c1afa060f5cb5d9c1839069b82887e0d06594543200ba733043b2e9a013e10a46ad7b5061a41fd0932dfb4ec15293ff7c0069a18f4bd4ef01a6a0a8062950a9eadffc1af82f20cba748050bcd2b900cb952052f0de82590820126eecbfdab05ebddacea89c02ea18a01c9ea86a049c09caa1fb4ec126e001a60069e81a6c2ed635061f5ae418e373b7f70762676ff26a00b5424050edff01a7d 0x54b55954e856be4bf1a40ac00fcb740434a40780777662ff95cb74a04006ddc19704a90a05b12fd00df5b954a51902063bd2d01b7e060bd38c2acbf16c01d12a9284006a91b91bb819b4065c9fa01bdcf81a247e606c8487ea06c8d312f4b306dfcde41b7d73872e73273073606bfd1982ea196014b906167a865d32b041a201445a3ecba7390518029e5ae9ca812f70732f901af81927763065b5f94da5f85ba419af06de8dd07f13d0cc103315684bf06794801af81a7e6bd06dddca01af970196c7e2098521805cadb9c19ad068737067f5cc5efc1afa06495d85f8cd9c4a12b0182b06de0dc8294ce88fca873905594032a1cc10fca6580419e02fd66ba95c74b06a5b0cac142d4b8a64c32b04c8806b56b606bcdc883b2a16010fcfeca739052d25b29ca814a80b40b301ac5ac83f418fa73606581af0182006db4d9c1c54f0cf01af17019a27b4742981aef067b94ece573182fdbf9c90036a59410f8b5ca84a06572a12814af4e4067f725b4cac10ae0af001a673656ad6b7065f4193b7af06ba84a2e1b0cac106d9cd855b41b6506efc19a00f747b7f606f8c18b6065e0bc834ed520093855859c4bc406ab536142b004fbca7fd3b041fd5c9f9c7882dfaff2a28167d2f90064e82529e5b28ca8101a941ab033d063b5ca4190f41abd4bc1975079067841b3e06ee0197906fd81b60) (cond (Nat.blt j 19) 0x41a3f00fb81b6167d77efed421904035d084100fac1afc34572c1ab4403fb5d4100e76450403b5d881067d1ea1294006badcbcf9c9068a41b6006fa9d8419bd17a77906c3e4068841835060cc183106da92af2ea1ce411a100ed985041b6c0b8068e41bae1e90ed965806a12ccac17a71a0068c72a36dec107c721b30b041a7796db72a04fc42ec03bf72706b9c1a217ab06ce01a2343a071c01931067cc29dca4506f81cf5ce5cc53d819b51720f2181871067ec7067dc182d060ac1829068ccec41b660b206b4a30608de8585a05a207b76b57856b0637d3f657f1d2810610f952080538656e8ca810b40019fd7a706cd01c7406ff41ab77202b61af5793e05255263a21e100ee81ae206a8019ee064b019fc7a606ccc1bbb061c1ce1cd1cb13c419b016d0ed061b019f6067d003b6cd41067c4029d8d81060981824060881a2c3aa06cfc1901b3d47c06f00a765105006ea81cc1a233002a194411839b72e98e4137a00ba65205bc460ebdcb8739042b0032e1901003b2ea2014b40b30b1013a0032e8cc14e9078065f83b29d601011d802ea14817c2ec1d4dc03b2e1601b87ca3b05b9806ef6fa00fdc35041ba8060e44e92f95e2a170cac1a84c32b0419f30eba858043faa16014e150ce42813accf2e7a9da8100e85ba46063cc1ba206ff019bd065ddfbc4d0193176d4b8060cc1b6c468 0x41ab37e1065a42a04a86c74b0418e86e90be16a06431080418213a95e253616a135160632001b6606cc1e77076f428072d9fd01ba15c19321c183a3a513d0b47be574381c21062a02fc9d0aced974cac17b9072c85d01c287e5070a90914f818bd5f9607982b52e0187f0cc0bb093b98c04f85a5b90599ffc59ce9c5a17800302b022c71b573f069c8a01b06cb41cb306df9477700dc323043865c32b041aa90aa24192d060d42bdee4281fbd7d5f941aab065855bc1837070990817d02c41a713ae06fb9bf0ee46895a8ef0ef40441cb006dec80b906dc559402a194c11e0001b7f581b283c1cae06de460b77ec5f2064a8183406dd401d0c4414e91ac7b506a062f42ac1b6e526431a0404c1aff0c1cab7e95ef06dd8c0649c183106ff9eed4d14d81ac4a4780006ce92081caa7e85ee06dd4b06498183006dc41bfd7ba5333579558c18ba1ab1a9069a04a14d40441aff7633fb281bfe3f85d8072a5f9d7b41b7406494182f06dc06b9dd52fd600ba87306a1ed0ec11b4069b41be2069cd1d47f7fb6d0e41fedb319041a6500dcb730556ad7f60ca8658041de5b6dd28172506aa91ef276e1a81001b3006ca483f206bd01ca07be5e406dac0358c8c100d4323041c3206bb01aea7357311b05b91c03fb5dc108ba88e078d6e56b4fd14e4cc418e70638c7d46d86c99e06d0edc1ae35fa271)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x10cb84280403aea101eb8fd7b04032ea10178d8d18c1b256e99281673065a44f48f41d58d40078070ecabc1c25072bee131cec100dcb82047070876d8c8241068e612e98e812d7903eea16010f40658c866d84cb63a04a0ec84280508069400649802a18cc10c1af70f60eb85ba64a04006d5accbed76a0559832e99201064eeebf5da8166495cb64a04fe0ce85f61b2dce812fe001a01cbb0ad06706c06a6f0071b07e41c6a0729018fd0708818f30669c1be60728003b61941071dc02619001060f419331e973472c06421080419ac068e019ae00edb450419b7066c41c2606fc06cced81ae700864300402a10cc1065f76ea10e4100dba77041c819af5bb3ec65ea2e5b1d2c11a73d5f72e3b5ec1575b86ed3b04aca4ed3b0481a5b2e9281c96ed4b076e9082413e795ca42a0407ae1af569679667ebafd7b0407ac32563756d1ad0003b2a1016252e832386cb74a0407a806ab01ab84255ec00cba73072ebf5ec1dcba4390656e90a8195b842a047dca42190772e10e4196eca4a058ec6f0077f313f85c57cc02e5948163f66716d177ecafd7b058c96cb213b4ec1b5c842a04015b840181ca400506d9c03b58d4100306db003b50d4100242c065f8006da41baa06ccd0ac185c072e41ba47f75fd681c2e070b018ab064d5df55890a1fa4d060fc806e811070903889dcad8a060f5fb450b7 0x41a675bf0a1074801cec00dc86704032a6141074881cf60669c1cfc06ae41a2f071c9af9ca819b3071a81929068fc18771908641067faa3b5da81581d3e071b01a795432e9ce016e184ba73a04c5492213b33b53b61daed0e41a52d830600eca64805c841a280604a90631b1002fd3073c019a13a90bb06096ca73a059dd0dd2e25329ce81065843b250a0106bc018f40019ab54ca73a045f82d8006fc42e41d365b16ad4683a345acda9c19a954ba73a04cfd5f59d32faa1681002dc182d060b81cf30739dabc19a4070ec18fa067c01c3f069b01ced481a36073bc1c4032a584122e4f500c964405aed5883250ca01061ae52e9ce8142942a47663f6eb5a90cb9428065ae9ce81063a13ec1ae4064d000609c2bc1a41aa36a8065f41c34068a41a2d72a3b906ccca067e6a3f5da81073ac18f2067a01ce5281a2e11ad5bc727b5da813764ed06353b5ec061958e9092d7259281002ac1823073881941a7f6a4065e41c301c1a25067d41a2b1003b2e4016eb42a07284dd19dc1f19e029a57299281438001be00a8062069f1a841976070b41cbf06899c8cec81b2c363db64219041a21ba8d76b041cad0738c18ea067801c2f068e9cbc1cab238068e369908641067bc1a2557d1c19ed57a0eba848043f2a12010eca848041d17841bb2bf5da8107d37eb9ca64a058f0007f222203ae10a01) (cond (Nat.blt j 23) 0x17a643506ebc192706ae41d62068d43a01d2e136e990a41dca6429058953883ed9a04957004a01c6016e6dca81a36068e9e8d0c81bac0a3064901abc075941d3906af9ec41d2d2ba06ae81ab6066f81ce3066d01a680648916ad420074ac1c7406bd02614ca013cc00ca871044892a07a819dd9c1a3c40d066d2172dce81dca621904fd41bac103ae9920194ba62a043b8ffc012100ba866059c2e3b5da8106eb43ae15201b85c73b04085ca73a043b57d42c41a310b20ec8548048b80070b83e41c3113f31bec1a27068addd108c1b7d074074d819af072d019a5068e418f30042102059f4fc146ec3e2198dd7c82b81a2e3e1098540805ce819a50fec948076e98864194ca62a0401390f3074c019a9072b8197f068cdbd418ed074a819fd068842d0842016ae6ad3793f60fb954804197f6fe068cf23b5da81b4c862a040070981c2f0ee074941d2b069b979886e57bf7bd7e31b2071cc1c3f3b8064c81a81a6c06ba01a28769071dcfe01a7c06dc81a57a020e062d0ea6aa67b3754b26bc465062980070881c2d070b81c250ed069b579477be6e47bc071c81a6b7683f706dc41a179c1cf4b85d74b041d29064c01a26071d41a7a7c1cfd06a881a6473b070f41ae60748c1a06c0a00d7545042947066b567d322becfd75a043985c4efd1b8ca76a05b8d18656e19281292f4006ff01bff0e7 0x41c3706fc43a950a01a54c73b048c5dac01b6077905c1b7f9076b467ad32211dc9cf81abe17712c073d41ce1066d01aea06da94553c01cf9064a01bee4e506c893a13a6a1b1cec1a94c73b041cf9073bc19f2066981ba2006cdfd837aa2ff0688c1cb906ce51a58076a81d28067e41aad069ec19690659d206bfc1cb006faea571cec1001ca3072a01c6116b071f41dbf1b10638c02e615c100b97500402dd95417e34720edb858041beb4aa32dda81067f01cb206cc81801da30748419f206a981ce5075ddfbd4bc3ae55201009854004193e76606ae01ab61cab002ea1c41101b3906ac41cf02f506feeea371ec17af069a0193406af87bc2fcfcd2e81ce7063a32a10c24167b2f22f92f67702f82f500ba85c74b045987b01ce40ba06ae40241d7b101aac1650738c19a206ae32a1cc641ca8d76b041ce552206ba92b80072f81d78075b003729dc1072cc1bf252000c7421041ab5fdc4219041cbd7fd00ec1e81a880137071b85f04d818ae067b01ca206c890075cc1cf1067881a76075bc3c41d677bf075b41a41dfb73842e7c1a640698819320698019304306bb7a506b901aec4a9301d616e9ce810a420ffc506376e0cb954804032e5081439783254ca010a657201cd09c43b2552010ecb948043007c9dbd39c1a6442b0ae447fc012d3f71293b495ca73a050a0017112b79cb41a3d))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x5db94bd4a15c9fe80190c4c16b7db96319041a6362a0151e31be066073a01def06cc8032a1901429734a64ed3b04dedde1bedc9d92e9ce81731428cbea86a072ffa9a81ea8fd7b0407c6dce0ca8648041ce06eb1ed070d84f07642871b059b2a12dcec1c9eb86a049f558805e2066c81b661f23b6de814690178019b0dba871906a1edc6c1070cbfb6dc641465078d1ccac42c1002074e9ca800c7c1eb00081ce16a101006ca019a4079b48141b680658821e40069c1b27079b070668c406d9c193f073a81961066941ab7070fc1b3906cd5db09945864c73b050f2a72196815277790068d2bd1e801e92868cb0ba8648041b220799c0150c901065f56b43b69da0106cd8193447847a06ac01c3806cc81b2e076cdd95ad56b54e41c7a42b0ed86480652a18e81441b6406ff1dca5298ca811ecba6c73b041b30070929b2dce8146c002076e40063c46fc5e41a2f073941b6506429d98306be41aa906a9c19750054321051c01c30753e01b2606ca91c81bf64ea2c1de2071c91d54f801bd062076d1de4206b94417e074801cfc06ac419bb006f01db30769c1aea1c1841a2c073d5ffdd071c81c2e3ef06fd01b6c06cf81a7c06af01af2075c41d6f0748c1d214ee6f2073ec18facba863904be4bfd5001cac1ba17477666c141dba7c1ae206c99617b073e41ce506bb81b6e0b26403aa1501 0x45ed4a56da57190e81002b4894197d07c635068941d2f078d81b79076c9ff83190ca01064320804a6fa30196c3e07380740728c1de81a92432a10a01064ce5b2a12810fec65804de71bae1281db842190610adc6c1060f002dc40c14b40088019a71bc273071fc01ff0a2065c81c49814541da71f736a074901e2d627060ccee4e7a73b5b6ca84a041b6106cd47dc8b16980065c07e1bbded0d85cdc006e075e88f41fc7f01e2806dac1e2a62473c076800190c90136606681cf56c8192f26e281c7a060bdba8cc8ed1ccc062506b1fa065b4196c23b06e07d06c073fc183a06cd41eb0372078981b6906a948c41bef343c0a075f8329cca0106cb8197e00a873504ed8cd81a370c73108049a81c2a064c41c765a16e63343af0c9652805aa2e9f1cec1652831b04cf8caddad5f32fb6a6813330fecb68054f8ce80065901d018c7b07bc1cf60e706f981dff5f9077f57228401bac06e8819a606689f9958d590192b064a55edde418256e30cea5c85d61a8d0e327ae9a8113f6e8062d81c6f1a9001c81847a95073d0d1bc06d91613b13e06ff98d41a6e007b81c418019615002190cc106f881ea100ca862043fb21a01073c01df95f3077dc32a18a012215a1076901d6e065fc197b06dedefd4f14f54079ba196dcec123c38e84700864210761908641381b2a06fd8ab0aadcc001cc4041570) (cond (Nat.blt j 27) 0x1077c81ced73d0019e00bf076a49a03c01d72079e41bbc3b6264079ed6ec186b3e13bb065f41d3a062b42b01c62071801c3c5265be060fd09d4e90b83b194e010ec6438041c32c6db74a055bc1ce95210d089d842dd765a843a041aa2003ac2e81de60bc2a9075b41e747a806fe41bb727f3a32356387ae5697bd5657bf06ba54941c77001da30ea262075b01b81b1e070d818394c032ea0c11818019725819a40084321041841a7e06fa96071d01ae60d6d983ff1b47fc5ef1f595ca83a04f561070ac066e0b523e066d81e6f06ec81aee064ac50670711dfac1c2ab5c643a048019b03902cc8f019b42a2076077070c093aacaed74a041d65079b01baf06bac9dc1ea706e8c1c2d1c192896ed74a0418c1b43a594a010e9653805f941c24b5ca43a048d42d4c82015e306af13e01c6a001d760ac0bd23527b07106df41cc1ef806dc41bc1c01c29c8ed74a04182b074f81e6506ea09c1eacc3f31a87f05e37731e995c842a0657210e81065ddeb832d94e0173506ff53cd4cc1c6506adc00b8230070901c283ed0eea35d2c1064a01cb35390029019a6075bc2d42d98f81d7522e3eb762070881825070981a2e0724ec074e01e610798c03b65d4127a06db41dee06af4193e0ca843804d069ab1bb5d28107d07e07c072bc1fd38c9a11801926a72b10b0432590e014a500d65340594e9cac1 0x41cfe43e3677bd0ea650805fa81b270819ae066a01d357f663a5ff665668009f83d403fb5c0146d070ac1e26067fc1beb06aa403f71d01fdc31090400f027f078dc488b803cc3c419f1079fc1da40be3e807ab41eab06ee9a9d0b01bee07cd4fdc4070b01e2306ed01b6006891f841ca043d06af8bc818633f5073f9db90dd1a4d849b1384329942012f63b57e406aec1aed06c8418b243811898f81fc0ef8fa8fac2d90c2013e7003b49f03fcaf43c03b81da106edc1f323f407aa01beb07aa9a90f942ec3070941be1078801bb106cf41a217be071f50e81abb0a62ef061801cfb76b43433e2694be3b37e206ae41aeb062c10d82e5482016237ed3bb0658cfa00067b43b03f41d7f07a981be907aa0380ac4f8c18ba5e8509c418783ee3e838186e1553b5267066e8ef04272ff61a81081ab80e006eb81ca8077f41a2e070a8186e5ec1b77bf06be1fa99b90cc00ea0fb2b9075f41ea406f9dfa8543228ebc1c29077f000e90fa075f01ea306f982f4ab81b720b1061b1fa5ef50c599c0067a43a03e49d01d7b07a881be53bf26d07a9179018743ea3e428186a2ad0b542eba8fd7b046152f03b190a01ecfba6a07b3f61a8176a064d81cf122b003d038c2dcaa01d7606ac02e01ba6077d41a260bd5e4003883c83cc9c10a1dfc1e7c06efc19a0074f59329ce81c64db3b041c212e1)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1069f8d142075e019f1070c91d86b819216ad00b8c5ac4e81a8de4588e8418a807b911181b7506ddc4bc1c75062d4183a66567a6ac0c1e70062f6a131cec1060c00068072d41aff20900b805a04dc19dfd44fc1ef1070d32a3f5ec12ab6a506890dca8dc7b041b7042512a071c3aff29a810eb642806d931cec1062d01caf06be72a35d2c10ba84380402b81607c4bdfb529c4dc187d6710d9f86124062e018b3ca6d74b0418b0072ac012c2b613e744b4bf1fad29418290ba651804dac4d01bf507dc10c8dcc187a181d33062a41eb6dca82190772a1c641635dc86519043f95d01829060b99a656ea0a8167a004e0ac01df11272b57e536647f0608d4981c7c0c4bc1ee1070901ee307aac8679063b454620f906ff94d4dc03faa56010649018a6070a41ca3062bc18a80f40049cbd15062a0182800954340418295af56f06ccc4004d048c1a234c1ebf063a4643e0608d8881c3e0f80729aa5b1cec1ca8710905889a901b2e004810d85cc1bf700ab4f079944c0bb83fc7078e41aee06bb01e2d3e77ff4bf181a2a072b91acfac18a92f342326e7aa1a8100dcba505190db43a994a0106b9c207ae01eb607484182166b06fe50bd9b805f6070a01d3c069d802a2078d16b929c0243e44a8a9ca886070c01b3c472078ac1eb336006ef1fa5194f9418a32ed06fd81ae60ea86580403aa1901 0x55fc1cf30c1eb05a1072e403b1cc8101bf418315b7076fc017d069f0c8c5f01e63077e85ec1e7f0ab62f57d071c9800b8750046f018f1063c0187d738069e01e2f07dd4193e00dcb810426fa572538066bc18fb063f01cbc07099c853e4032007988c858b15e93c403f9d901069d41fb107aa402a1cc814ab072cc5063e41cf9073cc18f6067897a03f994e015a1073a96895e168c03a9cc8100fea750402fb17406ffd6fc1aad5e45e000ba6560402f90a01701a107207807cb01f2a062f81c3366c071b58ec1ea207b881caf075f4466b00fdc85041f7d077d01db01b7064d4031cc8c1073b41c734b5071ec18f01e1065801a7f6e013d5e270007d2f617e16e16f069b85b418bb63807afc1d7a06f070c01e7f07c9c1c6a075253075d90f92d06d06d429c183c209f01c64072a01db8076a01ebb2aea31d2c12ca00eb854041b305e177f5e2141f7142c0b1642a71b0403ee990106cc03ed90a01063a9701c80bc01dc5a05e059d2bb2ea1c64106e075bc1f200718d0dc6b49d4032ea1c1062cd8c01eb7075c86b41c3cb85c74b043ae14e0106ca01eb1cba71090418310759c1de3076d41ebc07bf98f81b7b567576ba6c74b044063911de56a192814a913595a642a0402e732d076c41e2c073841cbb06bf41cb795a643a055c00254c9010618402e416c13b079b41ef5070e01ef77f937a) (cond (Nat.blt j 31) 0x4196b068dd8f41dc1df407581edd7b99d803adcc8106fe76dcc82416290edb7580401c7a418ea0061e87a40051e7064f0014db01b8015a061a00143a4010da59d400d4e40081abd0103943671be446fc3b87801ea848192c425225065a02d4ed8193b32b07bc19c41cb7073d41cfb077adba58e01f6e1aa32dd281069e43b214e01141ba163a6380c1d3f074e41ba307ad8193c62295a843a058d8187c2333f652a0b7006ec6f0a343a8d8d020e1eb1ba064a01937065901eec073c58d0ec81cf74216e5072ce172dd28100ec854058d98d02bc1eee064e8193b84cb73a05932dce8107700c8645046a803b219010ef00cf038c3246cc606ab41f6f06484193d3ab064c01ee5072b01cea3296af0041b2072c401c1db80071e14f60061bf061b00141dbf0040789000c1f2c00207cb401aa06aac906a901f6607d901ca72024e5065f0197047c47d00cc86e82e46a41aaa201aa31c18673e80b10743f0063dc1ca0068ec1a61076c01926077a019330a00726b407aec1ae807afc1ce44a20710ba8428041a7496ba84a0772108641479b6ec84a07aff2a6817a3002cccb06d01aa41a3081a7d063c59b81ef5076c01efd4ea476061c87ac1da8071e8bbc00b21a21a332a0aa78291306a813ed8d96901c7967d7c8076ac03b2e8c15b55bfebfe76a041ef2066d0032e994100fec75047841a32 0x10030890155f7001881ef80630655101f43849164c1a4f065d81977072941ca109df01f265b357400e3a11f54cdf1151eb01976072819941dfc7bf06be803f9d5010fe54280553adce81072856c01b79207b83b6dda01630007c01efa750241eb707ae0c3772cf44e00543250418bb075b81d6a5e60043207043a402dd5141)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
