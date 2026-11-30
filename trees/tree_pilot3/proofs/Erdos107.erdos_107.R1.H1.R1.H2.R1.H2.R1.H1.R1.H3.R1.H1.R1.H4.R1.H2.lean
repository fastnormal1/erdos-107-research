import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1943210904013864321090401365432109040081c000691360fedba80400828400661330fedb880401310feda88040081f8006112e0fedb7804012c0feda7804012a0fed878040081f406849c3fb6da01004943fb69a010020a40151220fedb580401200fed858040082a40403f43fb6d201003ec3fb69201003e43fb592010020aa0090f60fedb380400f40fed6380400f20fed538040082b40000009f043b83fb6ca01003b03fb58a0101500edca50400a600dcba20402003fb25410038c03f7254100384d00edc95040084002f8a00edc930400c03b2e441002e81e40372e501002e00372a50100000033c100edc8304007200dcb8204007000dcb7204007100a987504006f00a987304006a00dcb620401c02a61941001b00321d941001a80321d8c1001a01940261d9410019818c0261d8c101e00dcb5204007d00dc955040740261d5c101e008765504070021d94c101400dcb42040540261d141016008764504050021d90c100c00dcb3204006b00dc9350402c0261cdc1009009873304028021d8d4100000023c100dcb22040000001f040261c94100000003c1008762504060024c854101600932130405001cc84c1012006321304040018c844100e005321504030014c84c100a004321504020010c84c100600432110401000c841410000002fc1003210304000000ef04000037c1 0x401baedc52190401aced9521904022c987521904022a98742190401e498642190402621b0edc3219040260fea321904023eeda321904023cfe9321904023a17ced9321904023823adc93219040236a983219040234a9732190402321f69873219040230ea6321904022ea96321904022c1ac986321904022a1f18763219040228fe53219040226ed53219040224ea53219040222ca53219040220f9532190401fee9532190401fca9532190401fa98532190401f887532190401f6e6532190401f4a6532190401f2ea432190401f0f9432190401eee9432190401eca9432190401ea98432190401e8a6432190401e6e5432190401e495432190401e2654321904012eedca9090401a51a2a9876090401be12aedc95090401a117e987650904017f17c9876409040124edc54090401b6122edc9309040120edc83090400feedc530904017298753090401ae0faedc920904017116e98762090401aadc932090401a80f4edc9109040071cba91090400f0edc51090400e2ed951090401629875109040160987310904013e98721090400f89862109040176ea32109040174e932109040172a932109040170983210904016e973210904016ca63210904016ae532109040168d532109040166c532109040164a5321090401629532109040160753210904013e653210904013ca43210904013a) (cond (Nat.blt j 3) 0x10099f2e9d964100cffb61d964100cf7721d964100cec9932e1d964100ce76a1d964100cdf2a1d964100cd4ccba61d964100aebb729924100db0ae3b725924100cbccb2a61d924100da0ad3b7255241008c72ea5524100ac3b721524100c92a61d524100a83b659524100af2a619524100c84bfa61d9524100a9bb72a4e4100a93b7298e4100cd8a8bb7258e4100a83b71d8e4100bdcbd2a61d8e41009f3b7294e4100cb89ebb7254e41007df2ea54e41009dbb7214e41009d3b71d4e410099bb65d4e4100b9aa61d4e4100a82a6194e4100b94b8a61d94e41009abb7290e4100bf09a3b7250e41007972ea50e4100993b7210e4100ae2a61d0e4100983b7190e41009c2a6190e4100ad4aca61d90e41008ebb7150e41008b3b6550e4100ab261d50e4100ab4aaaa61d8a4100b988cbb7254a4100a9aa61d4a4100a9ca9261d94a4100a94a8a61d90a41008abb72a4641008a3b7298641009fc9f2a61d864100ae0893b7254641009ec9e261d9464100883b729064100ac87fbb7250641009caa61d0641008b2a6190641009c49ba61d90641009b261d5064100aa07d3b724c641009a2a61cc6410088aa618c6410099c99261d8c641007b3b714c6410098261d4c641006f3b650c641008f261d0c641007da6190c641009d878bb7248641006d3b65c8641008d2a61c8641008d48ca61d88641 0x40471768542a04046f768532a04046d768432a0404a43b1b32c91b0404a2732c91b0404a0532c91b0403a4b42c51b04047c3a9b32c51b04047a732a91b040478532a91b04043a987a61b040474932a61b040472532a61b04047032a761a04046e32a651a040433430876951b04042e874951b0403e8864951b04042a873951b0403e4863951b040426872951b0403e0862951b04043e832951b04043c732951b04043a632951b040438432951b0403fd3fa876931b0403f8874931b0403f6872931b0403b0862931b0403f2879531a0403f3762841b04042a532761b040428432761b040426432751b040424327641a040422327541a040420432651b0403fe326541a0403fc325431a0403fa321a90b0403bf3bc876950b040376863950b0403b8872950b040372861950b0403f0321950b0403b53b2876930b04036c861930b0403b13ae876910b040368864910b040366862910b0403a8879530a0403e2321760b0403e0321650b0403be321540b0400cac4032e5c4100cf0ef0ca3b725da4100dfcc9bb721da4100df7faa1da4100decde0bdbb661da4100de4dd8ed37261da4100ddcdd0be72e61da4100dd4dcbaa61da4100dccdc36a61da4100dc4dbb2a61da4100bdbb72a564100bd3b729964100e98bcbb7259641009bf2ea5964100bbbb7219641009af2ea1964100babb71d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1012f2db214e8101392d3214e81012e2db290e81012eed7290e81012b6df250e81012ded7250e81012c2db210e81015da61e98ec1015d261e94ec1015ca61e90ec1015cd5c21da54ec1015ba1d254ec1014a219254ec1015b55aa1da50ec1015a21e594e810159a1e590e81015921e550e81013fa1a550e810158dda150e81011a2ea754ac1011d6db6a0a81011f6d36a0a810118aeb61ca81011e6d3698a810119adf618a81011d6d3618a81011ced35d8a81011c6d3714a8101196db694a81011b6d3694a8101186db614a81011a6d3614a81010f6db5d4a81010eedb610a81010b6e3590a81010c2df590a81010ead7590a81010cedb550a8101086e9b24ac100ffeea714ac1005dd082e325ca81005d50bed725ca81005cd0cad325ca81010aed721ca8100ff6df298a8100fdae3258a81010aad3258a8100fbeeb218a8100fd6df218a8100faeeb1d8a810108ad31d8a8101082d3254a8100fb6df214a8100fcadb214a8100fead3214a8100fced7250a8100fb2db1d0a8100fbed7190a8100fa2db150a8100edeeb24ca8100ee2e324ca8100eeedf24ca8100faad324ca8100ebeeb20ca8100ed6df20ca8100efed718ca8100f8ad314ca81011fa61e8cac1011fd1f21da54ac1011ea1d254ac1011ed1e21da4cac1011da1d24cac1011d21e550a81011ca1e54ca81010b9da50ca81 0x6ea3252c1017a6dd7252c1016feea7152c101796ddb152c1017aadb2a128100cee9b26128100cc56eae325d28100cbd7a6d725d281016eedf29928101796d7299281016beeb259281016c2e3259281016cedf259281016f6d72592810169eeb219281016b6df219281016ded7219281016d6d71d9281016badb29528101682e32552810168edf255281015e6eb215281015fedf21528101692db2152810168adb1d528101682db1952810199a61ea52c10199261e992c10199598a1da612c1019821d6612c1019858fa1da552c1019e979b727a8ec1016e365fa8ec10178b71ba8ec10178372ba4ec1016fb723a4ec1016f371fa4ec1016eb71ba4ec1016e3717a4ec1016db713a4ec1019a16d372798ec1019996cb72794ec1016c371b94ec10168b65b94ec1014b2e9b64ec10188e1db64ec1014dedb614e8101496ea724ec10148eea324ec101486e9f24ec1017e61db24ec1013f6e9724ec1013fae1724ec101486dd724ec1013deea714ec1013d6e9b14ec1009b549ed725ce81009ae1725ce81009a54a2d325ce810099d5325ce81013aeeb258e81013b2e3258e81013bedf258e81013e6d7258e81013f2d3258e81013a6df218e81013e2d3218e8101396df294e81013aadb294e81013cad3294e81012deeb254e81012e2e3254e81012eedf254e81013aad3254e81012beeb214e81) (cond (Nat.blt j 7) 0x100182bb8fed6a040060a5fb61ffb5a81001826772dc9ea6b040770dc8ea6b04076edc7ea6b0407a0760d97ea6b0407e37e0987ea6b0407e16ebb87da6b0406eeb7dca6a0407bd87dca6a0406eab7da86a0407b96e2b87ca6b0406bdba7c96b0407b56beb87c96b0407b3a87c96b0406bfb7ca86a0407eadc9fe5b0407e9bafed5a0407e6732dc9ed5b0407e4730dc9ea5b04072edcae95b04072cdc8e95b04072adc7e95b040728dc6e95b0407ba726dc9e65b040724dcea95a040722dcea85a040720dce985a0406a6b76dc5b04067cba7d95b0406a2b76d95b040771876d95b040679b87d65b0406a3b6dca5a04067ab7dc85a04067fb6dc85a04067db6da85a04066bba9c95b040669ba8c95b040667ba7c95b040668b87c95b040663ba6c95b040664b86c95b040667b76c95b040737876c95b04063bba7c85b040661b76c85b040666b6ca85a0403af638b8c975a04063bb7c965a040639b7c865a040726987a95b040727876a95b040722987a65b040723720876985b04073cdc9f54b04073a6a6dc9ea4b0406a4dc6ea4b0406a2dc5ea4b0406a0dc8e94b04067edc7e94b04073067cdc9e54b0406f3876d94b0405fbb8dca4a0405feb7dca4a040623b6dc84a040621b6da84a0405ffb6dc74a0405eebad874a0405f4b7d864a0405f9b6dc54a0405f7b6da54a0405f5b6d854a0405e3 0x54c9f061a5fdc3f729e012d4f47563a76c95b043ee9ca016ff6255f7a7c862a069f24ca814214794e907621080407f8060e1752b60025d94c15320d8816a91a8ca919829d8ca012d1ecadc07f548a803f721e017ec4935275158d51775b55f35ff060f000001fc15561361383c02e9c94100ba925043ee882010fba2180402a4808100a721205c80413643e06f0fba32804028c80810702e02e80710ec011493a6c872a04029d8c01a6c873a069b254e811b941cacbfd9cc1a9f45262957d4d45407e50608c3ee9da011297bc0fdca880403b6a5014f5000003f054c03eea1e0112326b1635a15bf060a0000013c10fdca6804ecc1867061958a5b62f061b40258c4810a763180402618dc1060dcbd0bb99a1f583ee98a010fba638043ee992011aba64c92b0500a75328042a14ca015f856c0653108069b21528109c89bf8ec08880065210804190842016279854219069b1d4a810a75428056901950c601984310907a50c424175c843a044d8034ea6c853a042a000ef331202988420172201fb938cd8449d59429d8820100a762204d8d1ec02e989014e46ba0ea0fdc73804eecef42994ca0100ba3260429cc82019853209049c49e7a54c824107c00183adcfea9a040060e6ebfb628101e8b72ba62c1001835bafed7a04077edcea87a0406fcbadc87a0406f9baca87a040060b6ebfb5a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x57ccb00ba87404cbafe98a058b5c8c031d88812f20fdc628040061f418750a00bc5b00bd0a167c00653200429ced58f43f87953063902f82fc3f7292014a6a4c932a040250c8c10ba762804a065432806ebf71e811bb66d0e17a76b962f2a9b1d52810a42108042e990a01426531a04077c6f86aa0095303051ed3e43bc29d886010a76108043b88594c2815600ba2108068b21868100186a0a957d0aa62b061881b597756f153b157f40254c8c106d0eb00a7602046c43ee982010018a6061982955e429818b0060f81a42916d55181cd695bb51c41c1684777120b859fc03258d8137800c76320495a75a90fdc728041a00321c8810684734f17b706a0018a1062ac2896881ad5f003258d0176b0096303042a18c20167700963130418b36ba2b8061dc6b018a15f05b63702a237e0a763080525a10fba70804181200a87020402a1c881469d30cac15334697677ad4990a4c6c14e19314ec10764308053009430305300c9434047900061c81832071565072061f0182a0705a1073573715b552bb50186e061b15ec684afd5d43f720e0173463a5aa0b200c9830049d40325cc014b04b20a87328061f258e8136c4b20a863280574a757107631080500fba748051a7c964a05d2a0ca814f707421080590a546c10a864280619324ec1076431807950c4241431950b046ca1b250e8101ffde 0x10ee1245e263e217630a042a1c86010ba72180549c3f4186b3710018f5134628135064fd8d17f046f04fc6fe568063b5c0fd5744b24b40aa0b72108068b1d86815706360b20b10018f20a9063a84c04c58944c998598dbf5fdc193c0f50fdca380582600f50fe630250929f254e813e50fb0ba763804197c7a25ee06f07a7602c1c18c85b0ca3c762a0428c2e8c8201a2c951a04a326510a047c3fa5442410018e91285fc129064cc8e03d98a018e10ec0ed0a026c63a6f412c5d03818667ae0a17aa1ea00ca8510458a9f214e810ba85380419dda450f1065cdde5cdc03218c811620fdc638041e47a68b19468100efc193e77772176c853a040298c8810a6310805200ba32404182132f073a2c731a040062f03ed7bc3f08fc02614dc1064948a83a17e818b30be0bf67c6ba0fe0fdca2805f13c0e52236f910506a7997ef183060a41825a6c832a04ca00062e03dd7ac3e089c39418b00bb0bc6b77438c3edbdd9e44e88842e98c60100ca63305a553b59b5fac2e98820173a3ee0653208041ac8dc18fc0f60fdca580448dca849910ba76480419227b96b32f30ba6408044883fdca848e9b1d0a81a6c542a04b0fdc7680466295324ec1c54d93b042e950a01bafdc5a0403e2984320907a50c824176c843a048cc000dc755048cd9dddd4e00e1e863c0ee0018a264187a0e00e15b50e25f1) (cond (Nat.blt j 11) 0x48ec32594e0101a852c41940194c8c1654dd8ca810b9732804025d4d01067c819e01019e41ba7662994e81eda6549048f53552cc04aa007632405250685d009865105ac03258ca012633f30ba73280769f94ec10fda72804c00da9660769b94ec16a20ca6328046b8029d94c12ba6a6061c05c06adf1742603ea63c0fda878044d2dff71a8117300eda8507b6a1964163413e0fb72080761b94ec17705e64b600196d479007632205a808d82e1cca015c2dd8ca010fda64806dff69a810fb7328050e418636b9009654304e911f8000017c100e5435045f4bb85ad190032ea4415156992a54e8117e67200193a065e85e41932063dd9b45f44f45e05e85a019a41646a92bd6750f1069065f8183d7637356ed6b32350098503051b0df818059aebf722810b80ba8708042ea1ca010ba8738042ea1d2010ba8508058b97f959158849d1ca1f25928153b00a86510418600ba720805fa56d4f969f18ca810763208053128129076420804d1df93f95082413a92bdbafdc6a061f250e810b8432950b04707643280402aea7f96c10ba6328042cd8ea54681a64c93b043e448448848cad29b250e8100182c73a37c0a9310807f94c8241ba6fe5b042b299354ec10e90fb0ea0fc0eb2ae017ac187187c932a04dd80063e896ad42d7fd063c84e04e58b44e99a5ffc19640fd63900ca8630455f85e8 0x10b90ee582bd00ab307f88e5d2a4ca811f22202ed1f47391f52270fa1ba002f02854a02882e1cc2012bd01be81aaa52a0be00c9530043f714e01061a0b0792200b30b10a007a07807b06e065a81a6d068ec7f43068fc8d42e01f401950d4107d2b90b40b10b55334ed76d001fdcb8b902c020022320b5775002e0c33e0a10fda74805fe5da59bd0d54bc51f322e1e8a74c52b047d4b887a5cb82907a9e0a60a71eb0fd8628047af61b952c10e6063980067cc7e82c5cf49ddc8cb84dac2902840067c82c8187e707e41a35068cddc1cf02c11c9ab002a54c01060843f694e012c32747200ca863804d9c2801f400689c18ec6e61f1722068c41a74060e02b84b87a8894ae81f01f9cb85eda7659047a83f69ce017eea7c963a059a4016c00a762404c9c29c8420106391fa98d18f85d14b03f61ca016ad1753c5d9bfc0068a402194dc172f7e906898294029d954100a875104029d51010a7543804036a15010ca85380402550d4106e2623fc6fe13d0a76438059d429d0ca014ea3740fd8748042e90ca0100fdc840693218e816f001aedacc1a631f0000006f041c819e706784036a60c17b500ba97604183e00fda94059842e9d4e010fd9638043f660e010b9753805ca41831a97521904640f328061c02e1d4a01da7e65b04ab2e3f69e8147b0fb83280400fda638043f699601060bc186b)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x144ff407b02e50f80fa581834062b05b0a2c9126426eda6219043fc02e1d501985a62b04d0b852180661698ec1527631a07b698c64101ea0af418a40b872180401d884010730b87208043b43f6a52010ee06c060e01ab116006e00a6535041f81bc1b82e194a010b8532805b060cc3c42e1d5201143f65d60133506387a9884241ea652190588c901df03f661601985a43b05f99ff81aa106a9c182a0fd972806a5c842410e7a97540906a5d50a410b52108042e1502010542108057f5dbc3f7216012a17258e8185c964a0418f6a964219042e18ca010b8642804187f060c48e0982a50c4241ea431090617250e813e601fa4be5d658ca81063b000075324042dd4ca01007520206a5948241ea6520904ec0bc807397650fd442e54ca0166600b97540402e6150100b985604025d4cc100985330421d4ca01209bc1d94ca013af008653307b6994e4100b865404bc2e3f69a810fb8728040069a01a2f0d8e42a54ca0153a0ee235231060983b1d886b1cf88c8994188be82dc7bc072b733069994e43b5000c97340403260d01069e8192f062ac183d00c95340418a0009730304025cc8c1009531605de4c9cbf4bed19418e9062ec18b9209808a9dadcec2f46f14fc300c6323040068f81837062958a51e41973226069d0187b00c5323048ad2c98aa4c6810fda62804895cd81a656aa0e2226 0x163d063a4cc818b94a31b9473331063942d94ca012704a6061d018a806dac7a83edd92010fb76280403edd90106485595cadcdc3ed90a01068d96c3b6a14e41062d51cd4d4ea4c84c883f69da010c18f44e82a70fb7528041aa1065ccdb0006abc19a000fdb710418ad0fd7548043edd520100da757056a8d890f369fa56c133300e95350403a55141068fc197706794d949d49f8d9802ea1581a54d93b049a0006ac1ff9ff02f018a400cb951046dccc05886cc1b2800ca9810458802ea558132c1630760ba5328045941f819760670696f234f065b97f97e803694d41345b4b062a4186b0753208042cadff696811ab141d50ca01ea6543906a5950e413a246002a50c8241ea43209057ad1ac0068b01a3052a6bc01fb44d44dc19316e71a90658c4e8196b0087326041b3b5d7b803698d415f10087321043f6a4e0100da9810403f6a10106bb84dc1a03ee1d6010fd875804021d498100875360401d484c10ae07a06da975439047067fc1a23068e403a90d41d87ea3b053ec3150ca0143e069d61724ca8100dc8500407bb123125128064e580609c183f06ba06f419c1a402dcc9016ae00b5424055cf23f68e814b0064f83f21d60106906a7b306b063a4198187b2a22aa06c06d06e43301ec03f25d6015f27f68e8100d9735053c4192d067c5a846d4006ae4dd0fb81830079225d698ec1) (cond (Nat.blt j 15) 0x419792ff23806f8818eb0783a8064bd3e48bdaccff138c9d81cc1bc1dc9841be44e513844f1a02e60ba621804f800299094100da65507b6990e41006420204eeda5439056e7a550c641fe9543907a55082410642f22e7e953109042ea18a0100ba854058a14c6810700018f14ef064b4ae418ff4bb3794b9065acbc48a81bb4062f41a9a94fb92d49a01941840150c8c123206ed52d84a7b6a18e4100a86220473f44be481b02dd90a0177f064e56b42dd882010b64328046628430a054dbb6a10e41001bc18e84e606490ac018f64b23704b006588ba0885806eb418a23e54ac2aa3a6366a6c954a04d9ba550c24144bc4f801962064ca9b24ca81066c5ddc2d90c20106aa818f65763b00b6210804ec1cc42dd50a01064c2dff71681001b7b06de41ac18fc3bd365369061e088881c7e8026191c100a96420400ca8648052b19214ca81640065062e92e018f62a2120063a1290d8928819342ba1f306df418a64cd8c18ea4b41ea66e3b747e23138a1fcda6e95b076a3a56c14341391f24a83be3763363a12bf3379854319050d563b100a76420403f71d0100eda7505a73a064c019205cde8190c4201d75e93b04df01a780199402550c812b50c7543804026151c12a32a1589f10b001ef00875430418fe56aeda854904ac11ec9fca80ec52ccda69b210e81003bc18b7511c419232a91e2 (cond (Nat.blt j 16) 0x10875428042c54d15b81ab80b865380432a92ad6fbb7fea5a041aa6001a770629c3ee1ce01ea6541906e3fa9a81001bf8065965d6992c1260064e12c8006fade6da00dca83041c763f1070b419685662a806aa018fa0679836a14e01561852a91b043faa1e0100ca87204fb018fe14197206cf01aa052c4e029ea1ea836a19201482842d084201068e0bf41a2e07633f066b9888d813897e031950e0107706adc006dd4032e18415390da8738041a660da87480436a1ca01064f01978067881abc07085ba9bb0ba86e95b061aa54e811736a0062d018761270b7320804b84ba8183106bcc19bd4e70d7e579470b74328041872007f3a5504241006543004c99042810b764380419e30036a18e01477068fc9a80062d8500fdca4043b8fa81bf4063ed4b7f6a19641434069b91f87c878b6a3e56c1068ec1a672666bb009b85c8193a201a6a069a03f6a5601062e4f98fa018f75294f5525069acecc8ed29c1d07bd0c4cb0fa693214e813ff0fda438048936ba552810700a65438041a7d0085435047bd6d0016b064cc99c2c0eb81bea065fc1961063c53bc19354eb32542207e3ad4ff13e4e9062fc8d5727c0660ac1c02990d0132d3e800ba64404196f0674292e53243a13a232e2ed2fe2fffe95309041a20426530a04c8c2e908201001802a818ff4fd064ecb9c594192d4e93a74e7 0x10fe9858047d08a54c87d419761fd0609089800672611f7067b4e067f41ca007298cc46654a32b0418720b54218047c598c01d08481974a32b0400c881506ec81bbc5003a98d4132678000b532404206bdc1af572d5210151d8ca81061947f5abc1bad00c981901a3c6819e22be00765200402e1d4811a7067233065c990fea938059233066dc19ef071c81c7832700976500402594d4100965450659690ec1a96542906a5948641965a32b04025d4d410097525041ae806ae01ae22f532a2ccc01a262003edd5010fb52180431f21ee1e91730fb72180401f206092e3f71a81c64da3b0402e61819fda65ea3b041b781e81e6ea6421905ffc016816a2ee00ea64506dffa9a8100193b0fea94804f000002f047ec1c3a07180bac2881fcbbcc0689419e55a90075320044f47b8ac0029950c14eb2e3737195fea594c64113f0753108041d50c60113b1e413e00ea54504b8d80002995141065d52edcf44e7a990c2410754308040064802e5d52011a81ee4e9177066940063f819280750722e2072b9843b2be070b41a22065f818b027427558c2bd2d5f09d8321d4a01087543804021d51014e5063fc1af508743280419a0067f03f721201974a63b04186200c9842057a661294ec10b8432804006af09e8672c4b620ab80064843faa560106ac8ac81972065a08e5ba018b2072a2a5508641))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10fea658043ac19f60f7069902941acac5513f13c50700a6435041b730a1073d802ea5c4100ba756047d81a7300ca650041a41a7423f06b073e42d05a80150848107826006f0019e2068f81fc1941a6e06ae01ae606f801cf16fe0b8742805118dec1af97eb0699c1b6d6b907b0730b542080509d8c681427310a07a98c42410001d8c80106d8c19b506d9c025d0d417746ae00b43240570fa954a63b05509d86c10b9542804006ae4196906ea456f1001a28069801ce300764300656990e813a80b874380428c1abf06dedefcdac1b39065a5d9fa99042410b5320804c9d042810019ad0b00a1068a41a90276068f48a08d49f019bb5028c9f41a3936d0ab233068452181ba10e997a92c106ce01b763657ba3660019ff0c76438055a95999188e5d7190e8106dcd8bc0066a02ac1f01a240652c9c41a38223230069f8c8019019b63c19fc068d01ba6072dcda0df8a2ff234521760b040325d4015660fdc7580545616ad06196171d8e810b5432804392a6150e41a6542190432150a0100197f069ac2881cc19fb7002e5d581267068b9900c9650043f719601069c8bd1800a6525041c49ac884cec1e47d86f819a900fea94041a26072bccf87dca005421304506bdc322d062101bbf0610b7621804e06b0018879c8c419d9dd4bc022a7c1be622178cc41a40069e66168cac1061d803261401 0x1066d11b80073901d3d1b01ad06a9d785590fec1a6d6b51785634508d0841af706cd52eccc01ae96a33f406dd4206acd5061e40074dc1ce3074f01b344ba1af1ac5633fa069b0cbc1ae86a23f306a997801af62336aa4a26b4177562410881da33c03aea44100fea95041aba06cd81c3206ae1dfea853905d853a90b0402a14d415bf57d0fdc7480528a0c6a42c14a64b82dd8ddb2152810b76418050594c2810b741080419b574c831a07fa4c4241777001d2e072d46845f84b58567569535075bc1b2606ba01a786aa3ec4ac4742255b2068f81b2a06ab99f0032ea0413206a500a8756041ab81663f03f21676725323e306d90183e4c7e86ee152a4ec10ce36a17a4ec1001ab9623064e5d214ca8100b7624042b041b906bc5d946b87807cc8590c2811b042c728531a04000764230402dd91011c2dd082014a9426310a046a800c8532805cb9cb214ea46c11b106b9c6bd2942dd08601064881c60565139ea852190418bf01d52a4ec11ec47ca85e94b041be2001ca3067f419f50f616a1670748839c1a6f2e214032e1c415bc067d81a782a926a00c9852040325d5012670019ef0e3069ac19fd0fe073f8a06b943c859858cd9c2b01c8b2b8220069f418c8301d1c06ae5b3a993a8ec10edea6431904500764200418ba301ab4527431a049fc1c31217430a0418ec26c0019e9069d42f5d) (cond (Nat.blt j 20) 0x41b2ddca6549041ba80fdc81804b33c00fea650418ae97a653a065ce986c1067a803260481242c421cc420198a631a048fe6310905fd003994d41065c5a8472f4073ec0074b01aa6656e41c7a076ac7cc7c01e24069d870ab66606a801b7e0fdc828065ca986c100c9822041925982a61b042e084201001a7806a8935b3076941bfe00c9732057cc182b060bc1c73069bc1ae9068b41b01da6069ec1b793c1af10b8753804bbc1a262fc12c00b532204394182b32700b432604c9d842813281b2069d42ec3c88fea641907fa984241985a64b0419b40b98528054b21c681852a61b0446730075a706af81b6e62a62652c761a04381dc43f714a010b40e66720e7001a67075d81bef075f109c5a4bc01a2112d6e5a965419045f001d4c8815fd070b4f900075a01d63073bdb1bb1b856f076ac1c6606db01ab26e4426397b01a7806d90f71b810b10b468c1bee56e06a80c1b70709819a81a0259804061d1db294e8106ffd2cfaa3e56c15ee001d61075801d65073b06e06d41aaf5e9655b108c1a756bd42a06fac1b612419a50718c1b6960b310a41da81a056b069f46d0663d060b46ac1df16e10708c5f45f98fc192500ec95305aa81c3c1b13fbfea8659041a3b4725eb469851a90b053e5cb214681001cf3077b06801bfafe9521904186b1ac1a486a952a04bd41822063d81a361a446446d 0x14ed067ac192b481d90860164a932a04667d6e56843774fd079cd3dd7e5800dc870043729d2015c1da83f706cc43f1795ec52a80074d13e12e81ab806cc02a18c601001920073c81aec4ab73a073c01abc06ce0ade1aa4ca815d50dca82804372a12013c02a6080184a932a04db4e0b842180401d0840174b821a0402e1d181001dea0788c1d60063d81ce806b89285cc01b3c06cb91fd2801922075b01ae46f2073b1ec92f018fa073981ab206aa97b91dc1d3c5f1061e17b41b204a8078b41d38060f9085d82c1421650b04010840c11230a96428056ec18f4643950b05906542c106bf83dcd881e3e87a932a06086542c10ba821806a324ca810dca878041aef06bc51f832990601001dbd0759018e95e146a5e447b06c9d9841aed06bbc2c432a18a017347ae2214a20e1748632a0400659819f4065e01928073c01bbc729510a041a2f3390018e4071c018ea0054321050e550a81071f803e55141001b57b55251a818ba062f81b2406cf029c1e68074c01d204a6101b7c0ccc819b21c85ba16666c66a07f7b400c8742047e81b77001ab006b5eb06ce931d1a018b8073f831d8ca01076f02912cccfbfa98c24100c97220599d598006aa819d79c1db93d0b44073d01e620a1066b12b7fa8c82417ed001aa8074e01ab20655e5076dcd42b00a97350519c1f87f87ec2d99d59c41aab63f)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1985430907e550c24176a854a043f03aa18a01a86c95b0437218a0186ca54a041fdcd40069801a6a075b215324ec1001b36681ef06734f6079ac1e65074d01b304b9314341964076d8206fc01bb27b43fa23336b7ac36d001b3567206ea41eef079901d3306cbd2e0b4cc0658c1db552b070842981b636b9079a8a071585d402a5d14106ff01870a942109049fbfa990e41a6421090418356e96eb0c9642804aa9643090402590cc116506fc0ec21f250a81001b3606cb01e6966906ee01ee6078ec1d2a06c992bea5cc4241242e1cc601064d01d7a3b31e406df81938076a94801bf6241e3006ec11e51ed2d402a5cdc1075cc1e81b376ad078f941bb06084182ffea642905b81b8818280dc8758065928cac10096425041ca100976270418683b55273a6001b2d06c941b2306cbc1d2106bf5298032a60c1078a01e314e219bb01ba807d06dc8192c7a0060fa5e990e813f007694de48a04c88a8de02e5d0a017f40b9854805b1b1548732a04006bf41afb075ec1d75075e51cc463a4bd078b01cfb064a509cebc1af70f87328048852d9ac9cc3b5950241001e3707aa81d6e0779fb5484241075ac1871075cc1929075bc1af707acd8901e60620073ec1b6706d841b33062ac193b06cc41af50a96328058812cc1b12c41b3a72476206ce12c81cfe073e01b6e064d1f901ae4631950b041d7d 0x41be55376f0077e42c41c6b3a8060b41bfb6b85a336500643240418ee0638801908481070853c81c7d7f57bd234079801ab306afc1f31077cc1cf3ba9210904ecf617a4ec17a9061b4186300854250615324ac1985420906152a4ac1985210905ef9fd818f072c75c832a055320ca8174c832a04032a0cc10a7521804183f007420205daa0ca817bf063bd5adca7c532a040079fc1981ee006ff58881c6f07f070e4dd9a994f5fec1ee207cccc7b5241eea071a418bd06fcc1bf13402550cc1071b1fd9f91baccec18dea088cddd8801dbe17900fba7405b70cd82a150a01b7fe95a06ea3e56c1fe9430904c91ba86e94b042e8ac81d7050007ac1e06eed9e99f81bad075d42c02c8025d91c19742109046c41d559cc9deec1d71070842c41a7f0668cfcc6a006c1d720ad07adc1bac10395421090418b15653250668dee41bff019075c02ac1eb506ea832190a010be06eef73fa628107ac41bee5f307181af431ed76a2f8062b832550a0156106fec197f001ea707a941e72559c59d41ba4075b029c2a4cba6108424106d0709cd91fa41bb707c87b2150e412802150cc17b77b5070b4bf41c351661f007ba01a6f076a6ea4c8241076b95b858018b2a7c842a05edea1320ec16ec76a842a043729da01001e600628cc66c12b12c2ed070bdeadf841ea807be5de4a1ea0769458150ea42c1) (cond (Nat.blt j 24) 0x41e22078d819747db901803f1bbd8e9df01830064e9cd98cc1dfc37367f001f2a07ca01801cbb0730b8071bd9d01def06fa5bd01c25577730078e43c41cab3e86f807e941c650718c1869060dc18391f01f620182777b00dc874043721d201637507a01af56ec077fc1e330b5104c43e6a1724ec16e00ba854804196f001eec0ec0b307298f8dbcd6a81c36770077901932060e81baa1b576ca32a059e09c0007ba81f2307c841b19072d02c41c3c060c07a47bc1c6866d077a01be26ed06ff95c1ca41e320ea07290f85bc56a01c3407cac4dc1ecdc9f907b45074d19dc1df4008530305cb41def0609d9adb98276d0778418371b2000372a1010f10646b9001eff07bf43982b41ca0761070e018283d5077901bbe0c65328041c63668132070bc1d8db5f8c3718ca0100c643105ef47981941cad060a402dd908100ba646042e9086016e7070d018380e76e306fd1599bfc1e2826536106b901e24064a0193076c832a058829320ca8100dca4004371d9201079f1d906cc36a152010ca8548076a3a4ec173d187001ef107bbda1c1ca20bf07f070d8863b076d81bb06bb06fb14f9bdc1e200b8071c8ebc183407089afc1f6c0086540061524cac10086425041b01df9077d46ac18fd3360608d25f673964a832a0437299201001eeb07ba41e41c30501950860107bc98d01ca1076bc1ba96b4 (cond (Nat.blt j 25) 0x17ec1c18aa527641a042dd50e010b9752804d9c0072881f6306f98a843001ca107d881a3b068bd79c9fc1be52a0a964109040071edfd41c7f074d41ceb00a6413041a3806f897900734062941cbb001f2c38eec5d81f390ca87280432a1d20176376506cd01f71731074881ce41e30b65428041cb5077dd79da9d9bc1877061bc32a10e01078801d245bf432a90b041a390698c1def077c6152a46c122fdcaf94b04195042017ac76ca43a0419ff841a90b04371d8a0100b6324041bac3bc001f380e6722077f41c63070cc1bf75a50097637041e685b4081ea0079f01a36068c01c705b506190007bf41ea40fd0e4072dcfd1c916ec1c6707f06c0739cd09e841c2d1f1061ac18754f05e3072a418630649c8881b231f60798521f40627a5001f350e3723077e81bf46ff070c16881ac02590c41072ec1f41ce51220fb144f44ac187300a9840041ca8849532a059254ca8112b063c0007cc02f81df506fbdbe81c2b57d070ec1f3a0f707eb5f8c2077cc1ca30fd0688c1b21122475001f2f0bd6f9070a9f88187218026150c1064072fc1dc3d41fa9063fc7e820789445bb247b88002ec183a072b81f350f406be01afa27900a874205a803f41dfd6f073763b060c4007cac1f290740818fc1f70f20b9072b1db41834060e81841cbc0f9077c01bea6f5070995e1cc41e3a07ccc1fa6 0x16396f97e44726fe7ff181e73075dc1cfb632063a418270710723b4076cc9c4a1419b906695b8d0b56bc036a1c0107cac37221bfa54c6412c1871001e9daced41b7e27106bb81df40ec001f77079075bdbd58b81daf7e007385fec1d3146e06395df98d41d733b0079bc8c372bfa6c1301cf46f907590ff818a4061b81f2720342827509da4ecc1b7c26f06bb01df20ea01bf41de7289d49d80076075b81d3e7be428542a91b041979001d0490019508010b85428041b7e3f842226a061a01d3a6760ca53280432950a0106fd150ea46c1075fd0e419f7531a90b049a000c200507dddf7a37ee072d000719c1f693f81b30c95328054ec9d41cba071e14c41aa062653322076f5fe7a1076542804182d063846f80071881a01ff6073c9a77f53207dc41d66072d81c70073f81bf6304bea5d08641078c45075bc197d281e35072c4dc018bb060ad6e4206fe515fb4f5069bcbe41e2b0699c18e5001d701f10c8643805fddfe4a1390096413041d6a069918c8ac17e11001c6906307db09f4021d0901060992cc21c84201074f47be5d2986c11e1528741a041ae74ed01e070e01f67074f01bec0b97438044901e27072ac1f6c3ea07fa41d65065cc1e2b0729c18212a47ef0c9643804c281e20062e81a3a068f0bb8790aa13a802dcc98163f0768485ef075b58a42dcc42010dc872804010c40c1)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x10ab064e01932499801ea2061c81874061f18e49d19e59d01d3087c953a041aaf0a700b7322042901e246e2001cb70bd241fe6076ec1c6962d00a9755041e766760054322057f16fc1e7d079ec1933062e4321d4e0126106ab019e0072e0187e2fc3e0076d8fd613254e81975a61b0437210a01428751a04007ecc1cb1069081b1698b801ce357c67157e7ba7ec66f072f4192d5831c18670187eb072f03080060c4a9000b259fa41fbb66c0660d588fb4bd023ad064a93101864001cb707ee81a65078cc1d3707f80d954f81e39063fc1a715330618c1e3706ad54a46b86b400b0072d819147e7073f9a801cb8074d81dae07ee59a81d3a1bfa9952411780649c19e53aa44bccf881a4bac4fc18fd065f7fa98c6415303264f82e906ac9498bc54f109d8428123b062b48e54a1cc681108941a6200f7e2074c41da907ed01fba7c1f7a00eda63041864060f018662ce957f13fd39c52ee64c0642e6065e0c88b94c8c18ae0dc5428041a3f54c963a041e2aa963109058ecb901db9002981cf4676075b01fb5075a019ba26a590c6411725390743108041d6053a2b4060c94c81b2206da3593a8ec1942a31b07fa8c4241001faf63a074d01cf653e4af063c12c40071e437b6074a45e9d001cec66e0758019b43e3167065d81830001f7b07d0749d107db1e881d73074d41cf9073948d018e106f 0x1341d3d00f301d3e0102e000f066880381d6900d075b80301dbd00b077e80281e2500907bf80202838009765504018283606080014283d0040a0f800c1821003060d00081831002074940081ff8001ff507df03dc18c50653f4073fc03f72941060b4c7fb0a0dc1d3e065c01eac07ab83a1ac8187807ac85062810b81df02e8728438070d11998991841abe07a80ab83d52c01e3e7760f4a76e95b0773fa9e81001ff107de03cdf50182a060b1fe01df5074ec196d2aa6af061d41eaf074841ee9077b4b95c941969070c5ad9adc1e77241d7d07aa41937dcaf95b04aac1abc06ae81ab8061e1543600b6326049e92ad0b01e39079843bc371d0a012a874ca53a05a901ca70c1ca5439077eddb2952814373400054320050c41dcba4007fa41f700eb060881d33061b4af5fc1a9c1cf906585ab81e6f0a0b17065941ea76fd6b2073edabdab41af506bdc01d8c9817e9081dea11042f62b067c800e9070f58aa546816ec06dd8007de01f6c0e707f95ff9fb1a8c1de1074bc18692b9073d4193d6aa079adaac1af3007432605edc282748196007a89be1ab41cf600cba61041de7071ec2e990e01642a91b041aed07ae41d7b7fc06acc1927427678473071ec1def067fd0a50b01eb5062e5506a42c10ca5438040072e8380c0a1a81faf67a07fa41dbe074e81c6c630158c41e7a3f2101eb43bf) (cond (Nat.blt j 29) 0x5fd5ef5cb9db01ba92e006ecc1e3507ad41f61432910b0403f654c16c1a2107e9c19ad0a099010307afd4c45d81be906de614b246c1067e819aa001fdfd418eb063f419819f9568001ee9db656c176a843a041fffda8e94b0400740670a2941b81a41d81d41cc1dc1e819b4074992e81aac07d881e7c07db9252e066a019e62b023007cb0752144a006420004a07be41d2707e84b30025504c1079f0025040c1842910b041e726aa4b5068b019a84b07ec73a842a0418662c006816a074812d01aa607cf01eb2071b028f00a3b94901ee60b76318045a01ae306de41ba306b941ff807cc7617a52c1001b01ac1941b41a81801b81c419ab073f52c41aa307ce41e73065fc19bd2a72272001d8c94107bc01cfe00b7634042ea18e01079c8197e6a20a8543804197f985410905f892ac183d4a60dca738041c7d001941a970a1d5e6419d8066913c4707bf01cf64aa069f01f320a96438053f41977066d49fc19a5006320205bcc1b6e06de01dfa07c92a17252c1dc7f94b05daa14e811397bb7aa0638c0601844e9d064060065f81cf04a4069d81f2c0b6543804196907bb402950c010dca438041ef54ad065dc28e50a1f81ea7a4c742a040329d04106fec029d09810ba7428053b4196f079ed9c4029d880107980031d51410dca628041ce8a6c753a05c8800d1079f0014282200912c061cc0 0x10a4e55bc6d019ed068acbd41cb707ccdd07396a1324ec1274067e019ee5790ba8648041bf10699402d90d01079e82dd90201648210a041d7ea82c91b041fbf002cc2e06b82ac2d42982a428c7062a419f207bd8293406606ee15a0f072c01f2c067981a242ee067d028a123d0feca78043fb21e0106783b214864176a852a046ef2a3a56c1072dc1f61002bc2b82946a02801ef0562241caa07c990072c81829067b84064c019bc20a7ee26c00e9435041d73079fc1ae3072cc1f2107edc18ef28be95421904c0698000a80ac0a20af0ab07d0a007a1a507e3418260729c1f2307bb54fc6066d5fc019e90a4add07c841aff0a0d029291a40728c1e7323407bfcd94197d06dec7dc3079f418ed201a63063b818f007095fc819e1d54e93b0418b8065d0007607e07b0781a307c07bac292753d1a2072848c8d8c197b06de41f3f072941efd063d80298c90107bf81afa06fe1fa15a419be0638818e4064995b400a707e0a81a1079067941ee90a49d90728c1efd06bec283053b00b6524041efe201cb00608419e6064a019b40ba760805f9498c1d6b079dc1abb072ac1faf0639c02d909015a2542c91b041a2d068de10b246c1dcfe95a041bf307bd7613a4ec1001f828028c1dc1c028ae07f07607506d17906e066c419ef2b9066fc19bd0a4941d2f6d38d4dc1ab507d941f6b4ef061066e4a)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1146003fc7e43f848c3f44801a3d068c41a6f3392b9201a330b607e8deb81c237d6a96881de90a0a419cfc5ff418f46018b8075f41f2922a3f34428a60a1061e80214c8815ba0ba83280569ea0f246c107af81b32628310a0569e550c424157c728431a056e01801aa5003e03c428a80f70f91f20fc0ee0eb068d983ea7f6068a81a68063b51062c41d7607c897a57ea9dae56c12732f95a20065200041e01871068d8c0086530041fab07de5790d7a4067fc1b7507c94183a0ba54080481419324c1ffe852910b06152442c174a852a04aa4e003d03bc3c47a83c01c8186b068b903e27ee068881a602418a9075b81efa060d403729c810a1d8024c40c13b807fe0c002fc3882f028ba276060fdc067ec2ea14a017000eb0ec0ef06380bb41b41866068a54f1d2a14e812a25293e1003a43b43a878c3802f01a2724eedf9c18be0dca72805ca94c6812e906906188183d06491dd81ef774a532a06614c4241081ea727d5a95a5015b8eecef4ef000e40b21bd0b91c1941a211a94f246c1069e01c2c56e4f707a90186256c006ec2c82e028f00e50e20b40b70b0067fc1f23072f41cb90a5855d41f270a96318041c9b063dc19ea4c1a02867341f34182801f767fe76a532a0419efda5e93b047f81c26236a52c91b060ca442c107f9800b90ba0bf0bc0aa1b5072cc837507c84e0630a1881efd 0x100b076b4028588025d44c10091600097503040204cc1fa8008135068ac01c1eac00607b940141f2c00407ce400c28320020a5c8013c13923613212f0be062dc1f2407c5818b6069c819a118197807dc03571062f0197f0a7642804a004cc4bc4b04c04ec1e94062d019aa1019ad069d01972066e01a7a066f0b8c1a785e5065073c01c7efe95209075dba56c1004dc4b04a44e04d44a88c44d04ec1a770774418b1066e41e672e0069b42e418b2069d429b907fb56a0f47356c24014c40c10a1a10a9d46810dca4280435be07e801b2a773a4c953a056806cc1a25004d84cc49c4904c84bc2d018ad07be81c8c062b01a68065dc1a72066d0aec19a20fd07bd01b680a6432807fa550a41065bc1a22004c04b44bc49c4b02c42d0c8201062a41ef606e2018a806991d95dac1a6e066c01e3e069b0776a00b6431042d0c42010b63108041f6507cec1b217ba76a060c90e9d46810a0f0012a0fe0fb0fc07efc29ab069a41a430628c19ab2b206fd41bfb1a9067ec00a5a41eea07d817b0012612712512812b0f92210698c1a6506700b76220402e189813a35b0063f829c18a0068dc1a7533f2bf063e970a2b0e00ca853041a3806c0bb5a707ea01dee7b30a0b81c28070181d3407ed01fb6dc8f95b057881c3d53807dbd6b41ee506ce56bc1aad06abc28aa1314ec10084320058a10c681107) (cond (Nat.blt j 33) 0x1a4c963a04023b84a963a040128075b80127075bc0125075d800f50769c0234077b80233077bc00f2077c80122078ec00f3a62c51b0400f642a761a0400fe07a8800fd07a8c00fc07a9000fb07a9400fa843951b0400f8643951b0400f607a8800f5842951b0400f3067f400f207a8800f107a8c00f007a9000ef07a9400ec07ab800eb829531a0400e90bc629531a0400e007ac400bb07ac800bb53b007f01eb4003981ee1003950dc00e4831950b0400e23fd003810a544281002f8ca544281002c91f801f1426510a0401f507c9c01f407ca001f60608401f507ca801f407cc401f307cc800b507ed400b40a08800ad0a1dc00b20a3f000abfe531090401ef425007b8fc801ed32f007b0372a0e01006e94a801b61a1001e418200079cfa801e60fb007942b801b44f4006c0fc8007ac81835006c4186b001c8186b001c419b7001bc18a4006e41934006b03ee1c601001ac187b001ac1879006a02e1c4201001a0197900aad0bc02aa062b802a95e400aa02108420100a981977006bcaf400a5ec03b65941006b003729081006a002a610810068c02ea4cc10069002a60c810029b127b01f7a70123a700d00d86220402002e508010104a2013007510004027000321000400c293700cb9210400c1fae0044c1de100426a0a92108040149a0196700a16c073ac02c1ba200b071bc02c1d62 (cond (Nat.blt j 34) 0x10b832080419790ad0eb13b0f5002bc4f02b82b449c3fc2881d8df3d50c8241076c81900120141d6706d0ab0ac0fd0a0104a02841a7f0e40c2a41a41a1be01c83e819775f00e80b84208043bc2984cc00f913f0a20f832e070002a43edd0fd0700b80b20f706f6f50660a606a8cc0e10ae0ab073284983942b03d04e400fd0e5062143f01bc61321374c4063d002990cc10620ec0096435041f828c6a01aa00b50be242ac2a01c071230e2203c401a50fa0e27c2a50ca0100b9431044b4b1320f706a00ba433041902883d167262438a90f146c11a30b00aa0ef0676ed781f81a7b0b91029828c1ac2ea1c6010fd0bc82a531a043a80065069e02d82f02fe99314ec1d64e53b041a28077fc1dfd074c43e83e60a98c6810750e6065902dc01300af0f40e907c07217217c010aa4c681a42c51b0428ae0b7067f02a401761038cf39b8802dd09816a26c3cc38ceb01bc1f81a820ad064f82c42e43f5906b0a41770040699c1fc1d02a140e50039da0aa0f67c1979071e01c76243c5afc18bf06d641a390e10bf07c068063869f218e81074f43e02fc5c82a3706242a861a042a81f0369cca010a4004f44e49c12ec0270067b4027e06cc8027d06ccc026806cf0026906fb4027a06ff0027906ff40273070c802630718402620718802610718c026007490023f07494023e068cc023d0749c023c 0x10020c60ba0033829a70033c1afa0041800db4360026819ed0053526c4f44f05942ab0066c61298ca810172505419ea43213706bd01af206e9b61ba4ec1002581e680021c3a80084ec008712c002481ef2004075c40144c40142a80144d00145b401059800c59000ca07bc800c3c000c4b400c2bc0103c801566350040b40030b50040b600416700316700216800708039917700b4213041f2207500b72100448801d0844100b7414043c01f44e02f401c81630aacc2aab0aa985c00365888100d9632040365908100ed865043802e02a710f948187806ad41c1f0ea06dc03cc1a6713106db81d7087a631a041af90020a000212c002b6a0e10b81201210f11c5bce9c38c2fc49c4a019630acb41fc3903d10c9442c1281c03d81b61ea50e8107bd81dbaa7c943a043dce84482a3250e8113172a831a0400b80f90a30bb0fa101c01bcdfc2944882e42902f42a190e016240e8))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
