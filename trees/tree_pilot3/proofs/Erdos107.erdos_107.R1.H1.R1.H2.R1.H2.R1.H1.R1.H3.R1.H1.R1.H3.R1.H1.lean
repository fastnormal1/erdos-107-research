import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,true)],[(566,true)],[(2526,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400720edc7680400b30edb7680400b406e0edcb5804006c0edca5804006a0edc9580400680edc8580400eb0ed98580400e90ed97580400a80620edcb480400600edc948040783b721201003843b661201002fc3b659201002f43b655201001f160edcb380400b90ed98380400b70ed95380400b50ed9438040383b724a0100c0edc82804006d0edb8280400ad0ed98280400ab0ed97280400a90ed942804000000cf043b70ca01002903b64ca01003843ad8ca01002fc3a98ca01002f43698ca01002ec3298ca01002e42e98ca01002dc2e58ca01002d42a58ca01002cc2e18ca01002c42a18ca01002bc2dd8ca01002b429d8ca01002ac298c8201002a41d8c820100300fecb40401c400edcb0040000009f0403b6e88100000023c100dcba60407803b7240101c00eda950406803b6610101d00b98710406c02a61d4101900a98730401402a6194100300a9863040593009876504051100987630403c0261d541010008765504038021d94c100c008764504000000ef0403b64d010040098735040000001f040261c94100000003c10087625040580298c90101400a6322040480218c88101000863200403801d8c90100c00763220402801d8c8010080065323040180194c841004006432304000000df040190c841008005321304018010c8541004004321304000000bf04010c8441 0x661cc8641009cfb54c8641009c7714c8641009bf694c8641009b7e54c8641009af654c8641009a7254c86410099ea54c864100996614c86410098ff50c864100987710c8641008ff690c8641008f7e50c8641008ef650c8641008e7250c8641008de610c8641008d65d0c8641008cf550c8641008c7150c8641008be550c8641008b5950c8641002affb698241007a479aa61d8241002a72ea542410079478a61d942410028ffb68c241006faa61cc241001fffb58c241001ff2e98c2410069aa618c241006e46da61d8c241001dffb54c241001d7fb50c241005fa6190c241001c7fb684241001c72e984241001b7fb544241001affb504241001a7fb4c4241001a72e8c42410068a61c84241005ba6188424100787f4c84241006ff70c84241006f7e8c84241006ef68c84241006e7e4c84241006df64c84241006d6a4c84241006cea0c84241006c660c84241006bfd4c84241006b754c84241006ae54c84241006a750c842410069e90c842410069650c842410068d50c84241003e82d03fb72e01003e02c83b72ea01003d82c03b72e601002b83b72a601003c82b03b72e201002a83b72a201003ac3b6ea201002983b7262010039c3b6e6201003a02883b72de01002803b729e01003843b6e9e01001f03b721e01002f43b6e1e01002f81e03b72da01001d83b729a01002dc3b6e9a01) (cond (Nat.blt j 3) 0x40363360d98765904036133ec9876590401fffeda64904033d33ac98764904033b338a9876490401fbcba9549040334a9875490401f7cba65490402fea98654904033132e98765490401effeda6390401efcba963904032bdc87639040329326d987639040327324c987639040325322a9876390401e5cba95390401e3cba85390402fca9875390402fd2fa98765390401bdcba94390401bbcba74390402f4a9874390401b5fed64390401b5cba64390401b9cb864390402baa9864390402ed2ea98764390401abfed54390401abcba54390401afcb854390401b7cb754390402e098754390402e12bec9876290402bf2bca9876290402baa9875290402bb2b898765290402b6a9874290402a2a9864290402b52b29876429040173feda6190402b12aea987619040171cba95190402ad2aa98765190402a8a9874190402a92a69876419040167feda3190402a2a987319040163fed6319040163cba631904026aa98631904027d27a987631904013bfed531904013dcb9531904027498753190402729874319040135cba621904023ca98621904026f26c987621904012dfed52190402689875219040266987421904023298642190402a5125fed32190402a3fda32190402a1eda321904027fdca321904027d0ffcba321904027bfd93219040279dc93219040277a983219040275232 0x6d3214a8100ceae71d4a8100cf2e31d4a8100d92df250a8100ddad7190a8100dd2d728ca8100cfadf24ca8100dc2d724ca81011fe5318ca8100ce2df10ca8100ddad310ca81010fe61e98ac1010f661e8cac1011d66298ca81011ce1e98ca81011c65698ca81011be1698ca81011b65298ca81011ae1298ca81011a5d298ca81010b61d254ac100fe619254ac1010b10a61da50ac1010a909e1da4cac1010961d24cac100fc61924cac1010861e550a81010e4ffe1e58ca81010de1658ca81010d61258ca81010cd5258ca8100fde1e54ca8100f8e1a54ca8100fd9da150a81010ad5218ca8100fc9da14ca8100fc1da10ca810109551d8ca810108d0dd8ca8100f9e61e8c6c100f961ce546c100f8e1ca546c100ebe18a546c1010890ca546c100ef61ca506c100ea618a506c100ef0ee61da4c6c100ede1d24c6c100ed61ca4c6c100e8618a4c6c100ed1da10868100fc90c94c6c100fc0c86542c100fb8c85502c1009b3fb69da4100ddffb25da4100dd7fae5da4100e9bf721da4100e9372a1da4100e88dff7261da4100227000dfcdf098f2e61da4100df4debaa61da4100decde36a61da4100de4ddb2a61da41008e72ea59641008df2ea19641008d72e9d964100cfbf65d964100cf3725d964100db7721d964100dac8cf2e1d964100da76a1d964100d9f2a1d964100d94d8be61d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x15b05ad876954b0405a6c8ed93a0405a4a8ed93a0405a7987da3b040229b95da3b040573976d93b040225b95d63b040223b94d63b040464b96ca3b040466b85ca3b04046eb75ca3b04046cb74ca3b04047eb54ca3b040438ba8c93b040436ba6c93b04043ab86c93b040438b85c93b040460b75c93b04043eb74c93b040470b54c93b04042aba9c53b040428ba6c53b040428b96c53b04042ab86c53b04043cb64c53b040420ba9c43b0403feba6c43b040422b86c43b04042ab76c43b0403fab95c43b040426b75c43b04042eb65c43b04042cb64c43b040460b4ca53a0403eebac953a04043cb4c953a0403eabac853a040438b4c853a0403e6bac943a0403eab8c943a0403f2b7c943a040424b5c943a0403bebac843a0403f6b6c843a0403f4b6c743a0403beb8c643a0404f1987a63b0404bd986a63b0404ed987a53b0404eb987a43b0404ec4e9876953b0404e7874953b0404b3864953b0404e64e3876943b0404e1879643a0404bf879543a0404ab869543a0404be768543a04037eba7c32b0403a2b86c32b0403aab75c32b0403a8b74c32b0403bab5c982a0403e4b4c982a040378b8ca72a0403e0b4ca72a0403b2b5c972a0403bcb4c972a0403bab4c872a040378b7ca62a040376b7c962a0403a8b5c962a040372b7c862a0403a4b5c862a0403aeb4c762a040362b8c952a0403aa 0x1b8ed96a0406bea8ed96a0406bcb7ed96a0406afc97da6b0406e06bd987da6b0406bec87d96b0406bc5a4b87ca6b0406ba6b7987ca6b0405aab7ca86a0406b66b3987a76b040627a6edc5a0406aacaed95a0406a8c8ed95a0406a6b8ed95a0406a4a8ed95a0406a2c7ed95a0406a0b7ed95a04067eb6ed95a04067ca6ed95a040574b76ca5b040562ba9c95b040560ba8c95b04053eba7c95b040562b87c95b04053aba6c95b04053eb86c95b040566b76c95b040672876c95b040562b76c85b04056ab6ca85a040534b8ca75a040532b8c965a04053ab7c965a040666876a95b040661987a65b04066263f876985b040520ed5fd4b0405b1b8edc4a0405afa6edc4a040632c7ed94a040630b7ed94a0404fab96ca4b0404fcb85ca4b04052eb65ca4b0404f2ba6c94b0404f6b85c94b0404f0b95c64b0404f2b85c64b0404eaba9c54b0404e8ba6c54b0404ecb86c54b0404f4b76c54b0404f2b7ca84a040524b5ca84a040522b5c984a0404e2b8ca74a0404feb5ca74a0404beb8c974a0404fab5c974a0404bab8ca64a0404e2b7ca64a0404f4b5ca64a0404beb7c964a0404f0b5c964a0404aabac864a0404b8b7c864a0404eab5c864a0404beb6ca54a0404a2bac954a0404a6b8c954a0404aeb7c954a0404b6b6c854a0404a0b8c754a0404b2b6c754a0405b4876a94b0405af987a64b040) (cond (Nat.blt j 7) 0x40421530b042c41d9086010b74218042a588601964d32b0725b4cac11e000afe0a54c6813b000b8724042e1c86010b821080470109e62990e8183a642a042e60ca010108d1f485d8c281421630b04021c848198a642a042e608601011841d50ca016d1912b3193b4ec10fb8758042e190a01b8fec6a040760009653204026195c1601d94ca0100a9855055ac0000006f043c04a802a37783752c1d8842016fc2ac1be1aa1bb56c10a74f228c38d2075e03a7962d51b042e9c8601a7c962a04027d6f70ba862804a3a42a0dc95109047432510b0405f83b7c96d53b0772550241a7c964a04a806c97fc1d90ca01279964d53b042ea192010790000000fc13fc62a3f2460000004f05bb03fae920128fa1b949d49bc9515593522739a4b872a040250c8c1601950ca016372550e410a42108050994c6810a764280469006e30feba7804efdaf09992d43fae9a010feba38043b90cc2f82e03fb21e0100a6534042994c6010a6532804298c42019853109053fc8881e806b323d3e85f642c00c9535077254c241dc95319053b4194c42012fbdc9310904029d89010a7621804da88594c2810a721080406f6caed98a0406f4baed98a04066db9edc7a04066bb8edc7a0406e3c97ed6b0406e1b97ed6b0406f2b87ed6b0406f087eba6a0406e6caed96a0406e4baed96a0406e2c8ed96a0406e0 (cond (Nat.blt j 8) 0x1a74d32b0729f4cac1a75d32b049b02e9d52010754750138db72715fc818c84e0283b2612010138596939dc94037298c1530fdca639054e418d00614402e5d5017ed791bc2e550a01feca639052e4026151c100eca94043b261601012e019c1a10452f01b124fc0a84c18680875328054c41d8c42013f54bc6fa7f74c21c8420106f0ae466972a31b04ea42ad20695421484201527631a05adca753904e88556e7b69e81482e5d52013f725d4e41012b451bf69d4e415baff6a6816a1352138012a99683ae6120100b9842052b1c3e7000005f053ac1dc019509c14ac6ea5200b98208042a029829015084201790d4dc4021d50810b87548051fd7734ebfdc9a066168cac10feb848040214808112bb8eda7a0549d8c281ed652090403b58d4194a752a059bf29f596c1a72d31b065329ca81011d51e51edfdced8c801e1cfc02108481984a32b04ef802e611011f30b94218042d5086013b9548732a04032a50810eda948042e6152016fe43f620985a63b051a26369d681753a60b04cd88614c2810b421080406a87b100976530400001fc146c76500d9635051fdcb4032ea4414e45665ae62a00ed535042f00194c08157a63600d9323040364c4c13b34f72a54e411760a954280432a1ca010ca874805084ec4806c0742108042dc84201962d31b0428bf95086413310a964280725b952c1 0x4192eca6d93b0729b54ec17777a14e44f41332a81f72990e41dca6419041a40190840133b0b762180772550a4127501ead5f419002a1d0415a67b4125127062e402a1918100a864104029d9041dca86590402e191010eca878043f2a1e0126a1f200eca950729bb56c1ca6fe5b0469c3e400640b7061f96dd68558c186a061904b5e841a819c2e01f81b41b01ac1fc1a4ca96b49e01a25d28cac1427630a041843a55084210804b8dce84e41c01c90841cc9061a54bc771b4eb0eb754804c83adff5ac1ebfdc7a071d74cac100fd63505ccc05340eb9858041ec2cd4c005322ff30d5360eda958056ac40c2d428850a385b974a053851014bc3fae62015a81c3fae16010feb8180402e6148100b981204c98a721a04a3ec4ba06607b0651b46630b0014a0bd42e10860100b874405152c76a0638d5a81d90c60157f1b22665af0ac00dc641058f9e0602a998a754a05e4b495a721a04255086010854218049ce616992c10b95108042e614601518420a0404fb52173f00ca635055d37298c641064dca3109052b53f195680ac53c0e8dca642904b9021d08601070dca6549048c01822dca3209050cd6dca63090729b70ec1ca6d63b041b0183206a0a00b9841804021d0401417630a042e504201064982a31b0556ec0eb521630b0438e529c8681087521804eb25d68cac120606a17506f622)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x418f5018bc183d673c95d93b0725770ec12687f77ef426530a049b559559c29d0820122e068a86c32b04c00183d7e522030183f00dc95307fae19641ebfd98a0403f65541069ebfdc8a043ae9d20134f41fdc03f54d417ec5697e253d23da7c864a0498b21b4cac10b86218040641855956bdfc0181a0028c88818275f7060c4197c0bb1af5fd060ad7cd984193006200eb874043ae1d2010eb8728043add92012e62325e7060bc97ded421f0754715816a9fadb540497903ae99201ba6dc3b06e9b54ec1ba6d93b05ed9fa1ef94ed4bc8bc3ae1920123447a0a862180405f17ff67717b06521080548772548641001d07cd7b9ff07d0180196b1f85e4063fc1921065b5f57b0aa701dc021508c10aa00a854405b00874230419802a1d4416869177fe7f45e4507d488cded6e05f02a0784021908c106900a8644056d03aea1e011c430bfdc953907727d4ec152c7b70018f15e47f21621635ae628063dc8f6e1bb56c108595db5afc5cc0063bc5805856b018a55e27f01e01e41e20018ee7f513f1605ab06291785fbd6dc7ec03258d41a7c932a054986fd5c1ecc787f7254241237ebfdcaa043fae1e01029930cac1a64c93b05dec03724d41009f29db256c10ba76180407b8686e56a80210850106f07000874130401d0840116b682a1086015b07be5f41e412f1311b6065421804192c1b9 0x16e32b3ca6d95b0729b716c11690f11a11842e20f01fc1c197a063d47f819b00619c18715b65b8208c0a8088c3f0de0ef890fea84d32b0729bb4ec177700187e63b061f018019721f9101977678063c99e818a86be2ae1fb066b4b0a43634754672b30aa7aa7a2668156cd6d4aa8880ad48b4dd4aecfd460fb0a31c3e41d42a7657f4ec107a060e40061f18e49f47dc036ea441065d19d418ef1f867714186b849532a047f0dc43b6a1e01500372a1c12b966827807e5ccf56540061d59a44c01e49fc7bc010840810b8410804a2003b2e84100eba84041e6a2e1d28100a874004cd83b29d2012a5dca7659040668063887a4abc93656a81a1254c68172f019a0187663a4ff63e1e722227052163c00dca8504190032a1c8126d3616a4ba9ed5b05ca54c68172a003a49a198c18716a7277639661061b58f419cb1c2ea1d20100a874204a98995f62f064b09e92d819a007c27cfec953904a8003b261012a00ec8748049a99d0999b2650038c989a849c450611ef066e81c00210c9012620ae066ec021d09c10087437041a9d984001863633061b58dcc88290400a764204406227d001861631061ac3d58dc186567b26b63507d10c802881842e9d920127b00ba874040060f818680f2634061898c99e0196700dc955049b1884b263278152b15e92a88d9d8c29d0c601007432606a1b14ec106d) (cond (Nat.blt j 12) 0x418f2063c1ba84e819e54fdc86d53b044ac3e80068a49e89edb9819bf6fc064a81a2f000002f040250c88106089aac18e400c943504187327942a3f436e0a6431804bf03ae8ca011316e3066f9398556c57052c06788497fb2542416e40b83260ec86480721b64ec11370f101bcc19217370e6063a4ef0ca406b3069bc5e0bdcbe09c41a237366f26f06e83f12fc16407c326064829b260e81067c0196976f067b84921250ca8173679ea1df12851f459c2990860106421080459c02550d41079a6c754a0418bc3bb3b93b5063883b60ca010648c58c2e98860100dc837058818e29b20ca81062a818b2062c003650d4100d953506a1764ec1c85d93b044dd1df723e4ec10ec85280418f69852109044b03326125243fadda013e90018ff2f00eba76806e9f656c10a753280429d48601564c75d93b045905980063b43cc90ba8328043f06dd1b43fadd201a75c32b06dfaa16810b752180400e61392b86f72e700ca65505aa1ac1ce08c45ec1a2f2640701251261b67b455617e6d92f700ba876041f019d323b22d0e20e1874a32b057a402d0c901dca521904df4ded395ed08c818e60b600b764205f8faebf66c17a80b10b6532805d214ca810feb64804fb85ed3b043fb29e0112800ba85607b3f66281dca8539042e948201b6ec85a042ea14a01dc852090400628d980494a919f42c88c5d 0x16746727f10b7060dd662a73d085d45ac490ea858dccc1a3037e5ba5fe36d1a073936c1620118dd89ea01a770688c1a3143343142f42d57b065f05b292dd8a8168de4ea2614c8241061e0187636957dc76d95b07723e56c11ec001c9fadcd402e1d08100b7644045b50a80069a5cf0196a76c1ae06ae4d98ae8aedc99ce9e801a6f067ec1aa006aec18419f16731418fe25de8193200d9531050d8dc5090d98dd85d93b0df0bb4ded9d9ca422ee18336b17513872716916a5e2019cd9a43e44e0dfc037a00dc9370418fa5e34b30cda05c9c9059d6fc4e459818f813300fd9350403abba6ed5b04b94adc1831001a6106acc1ab1069e019f364ac8acdbf819f773406589d90cf9cc81a13947c923793a921ca040f30ba8728056a99e82dd0ca0106498cc0cd129c06f2068f8abcac1beca0bb068b9c9dca4b0eda84804ba97a58f5200b7423047ac02e1d181001a3a7235a2067e0029d94c1067acafeba659045c1ca4dc002ea198106a9dce8cd1e4bb06aa41a6e3c0254c9812a72a86f300a9636045e8197e06580472287a932a04032a10812e0633207881dc78c01e30e400ca870055ed8d45843cc006a881aa00699c19e221ccccb574b42b563e578067b9bc5c8c1931066e003654d0100dc95705bdc1a340ff33100eba74058bc01d084812b22b90eb7218051e588d9957cc4e0182e)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x41b446e606e06f06b77e0d0c90b81e43b260a013247a10019e17a30618c1b2f62e0c8732804bf1ea019e62ae4bd62f06c98dfdc06cc0bb01b3607aca6421905a06700dc87505b955b421d0ca016e006806b89b89de8186d064d403fb5941fe6421904b07095ca84a06e57992c106d6e60b95208049f01a01a41a8021d4801528431a0549d84281431760b05a528310a0660e986c101dcdad01a3d2ed779066dc9fd2b90f1ddc02550d010095436049087542804ad1d5298ec100b9854041874569325324085310807b58c424173f92a631a043b6a4a0101da5dbc032a54812e2066b09d128d7d41aec36598a653a041af52b16a8068c4037299417e079bdd5098c6c16f006184be803718cc16661758ec1c95d63b054fc19f4066b99e6631d52810b9420804e542610b050a14c681dca61090654e986c101cec1a7c975a63b05fe81ae65e50b87328059e83ae60a012b400b9822041a7a73d065edcc9ec419fd067ac19e100ca822041bc032a148182a630a059fd9ec2e610a010b985280661298ec12330b84328042150ca01954a63b0440feb82804ee8ed018edc75d63b0549d3cc9c1af40feb953905c849b89f1aec0076068981a2208db0a8c1a6c7e976d72f3f277306ad4be4196d4642a472406ae4ad49cc072706aa01ae32e576676473c0f0065d01a632cbc07bc1e4dc8b8829884201 0x15a10a87efdca731904288bae569cca8101fe41b7b7380e80a10ac7fd0639c1af206bd819e90639428cba4281cf807f806ce42fc0325d4015f26a406decfd01b3a73a06cf002a58cc17fa0639002550c41b54d63b057c4406c0e40e206506a0a10680b5420805df9dd8ea02ea55201182dc07f167e06dd4fb9cc81abb67c4ba7f50669d314380e994a1cc68177b3340e32e07e3066926369ce81731a60b0407ed3fb3a30e00b05ae0bb0be0bd01fb16e41b8cd99e41b703e972d06ad82d42d9fc81a30062b01b784b57f006688d98025d4c4100985310402614d81859532a042e5cca010b8532804ba1ef51c51ac2e02e94071202a42d02d82dc60638870eca92806e3b2928192a431a0729358ec1001dc1f41e01c9ed01ccde00067f81976531760b05c801aa97e50688d2a1f8c18390b45a6770071754d63b04dd53c6e3b5d6817b0ca7d63b0403fb5d41072b8eda5a064a9cc681fe73109064a94c681a54d63b072979cec10ca54280407b366006cdcec01af66f647c7b7060b418a12fe067062bf71d4c6412802610c410a15ae07f0087420040215080176015c753a61b050a0c42810da7548041b5dfdbd4d80006aa0197b061dd09d8428133e06b6f3001e8210c420156f543761b0407a606b9cc81eb019ea2b24e163306ca8e8c1801b342f006d00c975405e07d141b39061941b31630) (cond (Nat.blt j 16) 0x1062fcc06d804f41b3e07a0a513b0e013906e4f2065840061901ba506d84ef818ae57f6f106fa11843f81bf23ae29e0075431065d298ec1551c04d418a64a17418f27a312b4652c19f806cf44e81b3b00654230401d908810086422043c032550a010b97428044ad50dd82c14e74e112c70c0710ea00183b06ce0ed418a56e806efd0e03d41be938fc41d95d8e94f1e200ba98305dec48c03aea50143c06eedde10e818f906f95b9048402e60901122060f81a7c060f0187c06cc41b3306d8c1bec06fa8010c8141431061df729902412eafeba64906e9bb52c10eb217640a054dd90681126067f02e4842010e54be3b5a75d43b04398c5d90281064ad5881dc1d00060b802ea60416ba06ec46d01833069c41baf76c061c41b280e00fc3e20b57b83710ddc8480a1d49d9068106f801bbe2e042600182b6b806ebd0a130b83e07b60b9853805dac1af46b54f3060b8183006c944881b230e32fa06ac9ff419be061a81827710941bbc1002150c410f90f75ac428731a0566c1f000609c186b46600a6435057cc2a1acc1baa42306da4182c069a8182176706bc10a418e606ec9ac53bc182a066f01aff0f80b5432804c9d6982e03d1dc03cc3d43d8d0b2182c02b82e5486017690bd2f406ab1fdc19b80608496ef743a60b042d484201218430a04005431080421cc4201743a61b066369d281 (cond (Nat.blt j 17) 0x4006fdc1813bc192e06e9c6913dc18ea06be11a01ba906edc90f654c82415254ff5b2001bf5793b41bfb063981be706e9468819e20ed864804036194c1063981af400dc96704037195c1d9642190518403659541064993bd18418ac06e941ba173706eb418b01b7261ea592817381b06364bfdc963190419a64f71acdc5310907f54c42414ee2f86bb2ba062a83ae592012b806e93ae7f56c12ea86b953a040061ec1be7412fc1ba51af062a10e10e418a406df49901bb7062c018b8065b81b7717406de4c3777e9427631a04ade58f546c14fd1a4277069b018b0426510a046a02e1082017e3001be2064a4b4ba062d41ae3433434061fc1a3106fa01b7216f06dd051918d68938040698f6590c241643950b046528068b4187f5ae2ed001bbf212dc192606dbc5b01a2e421650b042dd90a0157d0629930b87428050b50b8187943d062bc1abd06f881b6e0d1813a9c99ca040a86428051a0187a7b37f52e806a8948d2c000628d0b1fa90d119c18eb217430a05c8c0061b41b6816506da8f9c1a23062c5eb818b7591c16a134ac06706863a15d421760b05950842410087422043ec4e0f13a06a00186919c4773c18c4f018ad4a80647aa13306cc41b3300d985304036e15c146a0098525040214848106e981b623bf062bd681bc81be94620ff06fccebc4b0192506fc5bc04b44b94b81869 0x7fb255241063f8bd01bf90ec862805cc1832e32cc86d43b07657f52c11c00a45334ad06f9d4d0e5bb301ca906fb59a77150c6410648d8f81a757a8071e46ddeb0193562806fe018fb06fe98cb710c82415f5064b01b3a065c01c3f071b95a325750ec156573656806c8fb50c8241fd432090559e9bae56811e40b7c95fd4b0418b2537361ebfc98a07ae7f52c1063c4c86b943a041beb001e54a0192306cc54a41be252d114902990ca016b300a6544054b17a80070b41d94951f91fc18ea292b94994a81be3063f81bac064801b2e063d8196406efc1c62065d01b06f14b87d772590e41095915d07ad1fd48528419e506aa41a2d53c4a206add2d92912ac193d7bc5fa4aa1ed062a00074523065c81bd7ad4b018ec071806e818fe06cb0196200a6530054b43ae9ca0114196c77553853633753972a531a054e529818a67bc0eb86280772190e412f6001b93f418ee070ad3881acbc818e42ff3327fd001b53f018f706c94193b070a91d81bb41b106ed81c3b067c5490e06dc55b190a546c14fa220066a17c4cc018e206ef42a190201201b7776a649530a059254ca817281f306ef81a23fdc9519053b7fb254641062fdbc0014c40412b25202fe3fd1fc2eddc863190400644f3063b81afc064c819a2070841bab1a806eb54a96f56dc1b2642a651a0548c3ae90a010688999721b656c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x106dcb25b552c156e22f096e17a08fc9841b27063b95a53f81830001cb4070243a15dc196807399c8c01d90d01072f47edfc01b6f22d065c41b7f070f95b55b018ee063c3d50c824106af81ce657e064f8196e06fa2610c824106ea41cb357327957f7ac7b4078dc9f54b07b23d52c1b86d54b05c073c86d54b04da000e056f065a81b78363070dc1a0010c80c1071f13a15bc197100d95450561f257712c15664598b650c8241dc9420905a41f80187a441c30064cc356957537f501931327070b1db02063a14e41b3d063e1b062b800620ba569065881c31501acd84cfd559c001c700b95680658c1b7100c9545055a0c34e56d0a6543805380196963cc95d54b054fde4be064a81c23064f81bff072896956d48b08b998403b55141063801a7d06bd725b50ec153257506c1282a544201063bc1af01f84e75327f9001c68641cb60b15604b94ba064941bfe064ec1b69064c4193956106fd01bfa071f5b67666c6245e83c1aa37b60729c795ee8196353a158d861ce0a95318047063b47d8357f2260e9228068801af0062ed4e1395fdd6be58b506c1002b94f4193806d981bf766953e618841bf15e5581cb367330192e06a81ecc1ca41e27b7dc954190419504201dc94109041c775344b4064f480a953280418e71f0062dc1a6462ffdc9549041bfe064857c01931071981c2053756336d 0x5d79c065adda950a81623068f5ef003ae95010eb5428040073b41c2c0649d731585b85abd15b33fc6a50cc94b8cb6a1524cac1241ae97ac001aca073c41a3e06cc8f068d1376b068917d1aa57c5b069b01cf56ad072a5afc19b6066f8bd01c2a066b9a95e0a7541804029d5101063d429d0ca0106b95ec833e23b8066b7f6550641399cc006fb403b2dc41060301ab27752ed06e90006995daa1528145806ea0bac0063f16f16a53cc1cbe067cc197f1610eba95806a5950e41072901bbb0eb9658065528cac17744a201d067d99fd7981c7b3ba67b007643604ac8eec19f900a7640040072e84c53ad6d19f04801a230b6432805ce43aea620157e3e74818f20098637041bf627b069e0190c4201150d43add86010eb762804f064b81aa15e72bc77477c06de41b7f76a832a04bb4bad9b40481bb91294e35ac067ad6ed9c16e03ae98a0167506ef8b2a7ebfd97a04032e9c41065c99a4029d8881062e81aa91be55086419854219041a797280ec7428049871d364ec142b008e0ac40329d9c106dcc1bbf2e22e401cb5c85bf43fc3add0a010b000eba420403ae9d8100a74220403a9d141001c350ec57b57c074073b0266363f0e759c9c1ae8001ca26c3ad5e93cd3d0193f073073ad48c1ce9065d41ba3065ac1973070d01c62072dcc7261568c1ce126a1ff87a643a05fcc1ae2570) (cond (Nat.blt j 21) 0x1070f15ca995086412b37324ff5766ba001c7a0650df943ae552010a21bd625001d3d062180150c90100543260402550941076b01da5076846c402594881357f1bec2b81cf7062c40074e82e1d2d6b01d3e0097655041ab2069c01a3c068a9bedbe57f4025d51c163f6350728c1c63073d01c6f46506dddbd01b75062981c6b598f01b710709c1b6f0738aea3652c143b061cc187176a843a041aff730dc8f94b04dac3b1d4a016ec060c75d94b06dd7652c14b10eb7528040071a419e5071b546285f50765438046e019ea1ac0eba948041b01a2f3b30709d2c43ae54e0106ce82194ca011d38c2075cd1d1799a901a29140067802a419e6070901a3a073b41aa0075b06d0ec01a24074957fc70728880f30608c182d0eba65804866edca653904825a84186f061e43ae1d60106fd49726069fc1d4842010672400a4068d41ce8069ec1d6707480ab4f075b6a50c8241071f0037251c10ec7fc0609803ae99016670eb6528043a1cca010619c187106fbb290c82416fe523060a965219040070dc19b307c00cb95104c90f217d57896f06981a2c066e002ea55811796801950c413a0072f41bf42d1f83ae54a012ea6150e417b54af0085424052e818ec3f26704b54bb4604f85ab4b64fb952a31b040070cd5a01cfa6e86b6616e81a67068f508c29d50a016ab6ad0a8542804ca8ba26150c641 0x1001b2c077e0cd01861073e01881db15e60f60bf342e150a0173c7a04b0073067a0006ca81df6332060fc1cf66780748002a61141069bc1cad7cf063e80290c9c1dca4219041ae1075d15d01c2506aaea5084241071f9085cc2c16a41f506bd41aed060c8dca9908424166c1c98002dd5181009543306a550c241954da3b0725368ec11f2736065b0e80006a881afe077a8c9818ef071d99f41bf40619598ccc01aa67a90b8752804285485d82c16f3210004901ab5075881afb0779c1da000a9637041a7e068dc1df733262a0754218057a96d8015084815346fb06c801aa07f37bb07188c8002e1d48100b8754041e82e148601201c39070dc182a241ce16f06eaa985209043fadd60100eb754043b21d6010eb520805bc4196546bdc9fa3b0403266f1065b56f18994a12e92f14a52ec0964da3b0418217e1072e14066ac0068c41c6f06a941d32074e01a2f06bac1d6c075c169419ae006542506a5950a41066e92076e4025d508132000a975505ba82cd6994d01aa776206098a2c2c9cf8f06d941c2b06d8edfb69a816385ee57cdc9621904eb5d2e58a81001a7d074c15f41cab0c9543805f8c3b2552011e400965430401950d41066c01dad20bdd3e5b895f81a7f73a0b753280769950a41654a32b05ccdaef27b69a81072c7b68c8241065ef25b68ec1003841a72066a419fe)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4006ed01afe077fd49d0c681527310a04ab549d04281a643109041801971001b756e706f8c18aa075ac1b41d6106599b06cbc1de206be41dfa62f079b03e988cad001d4c90106dd81a3300b53240419b4062d82ec1868066c2a59086411dd0a600d96450658b686c10ec965805bb86a10ca842c1064bc1c7cc9eda4a04006c981db3076e41b6c078e01af076776176307a0eb7328041edacddb01b3b4e66ea283c9c064a800eb8528043b6a614864106da83b4071e06d9c1e3336f061f01d3d7c1938358841aad073ac1f41b4180185fd01b21076d16d01dff06fbc1af3077b08062a1fc80214c9813785f4078e050ed0658547bb443cdcf43c14a5320601a06d941e3136d061e81d3b7419362c1ec1aff076c97fc1af112100b54240403ad95012a227f078d7e90c82410e9064f501f657e92c11002e195017b52dcdfaff65a81522003e81b3e078a8d981873074a8192f117e01aea06b881de3505187209cc1881ae60b7542805ed080ea73424006cf01e28364064b403690d41064d890f7061c01d276a95f506b9c1abf077801d3b06fcc84403ae1501a985419042d504201a964109049b1b06bdc1e9eba597692c10e372d0b8652804006cd01e2033c064bf25b692c1077ac1bbb076e17b5d91ea13d83ae0ca010bf0768418fb063bfb1be92c1dc9fa4b043b194a01ebfdc6a07197692c1 0x41db0070885d58901ac1e252fe06d00a3105049062b01a41cbd974da3b0407be076ac1da70fd0f5079919e41b7f06d9c489c906a45c82d018360b506fdc496e3b25681001b6173c06ef59dd434e3cab41ba50650e106d9418387221c01e506ef01ea83e4066b43c83881b22075801b76078a59d81b6806c801e610b56290b6623061a5f00da431041cff00da323041c36070e01c341c1bbc06d8818355c4fc1ec567057d361b8eda6a0403695141da6543905bf01c77001af6114ec1a73063d403ae59011a013f162001af406be02f831380e200eb984059a400b667106ec81e7e3ba0668c2e01b6c077e41af606bbc3b4c07a909da64219076990c6410076420049fc1b77007543305663c2ed067f5bcbb3f6a681635b7ec96a0616590a8122b006cc1baa079d8ec81be406d9018b7061ec9e8be09c109cc4281da631090401b006d841df406cadc9802990d011003699141001e8197506cf81df163e06cc01e29078c41ba606cb04dc4a41a1ba5d079e01e76da43209050f590a810fb852804197c00da64706e3f69a8106d06b7f612c0069d8e01ae4074882d02901b7e079a8e98196f077078060ac1b38077ad7ad7941dfd2f806ca81dff0788c19018b3c97da3b041d6907407264186e061a2a5d0864126c06ec01b645932150b8520804207f06c8df6e0079b419760697f2066128772067) (cond (Nat.blt j 25) 0x41bb6159d19d81baa7f36ea6ed072801d3c19e957e41bf07646b26f0110c01a3598a742a0729f592c1008b01b63077ade985844e4f061a0fd01b690769c18266a406ecdb9dfc01ba7ca6d43b059c9ba41c7c00d432305e801beba75d64b041bba079b599d9b41a7f12666e5f373e6686ab66906d918c0fdd51d8c68116a079c81b3c00b982605cdccb99ce4a9d4681068a145d8c28133b0c9510805aa82e9d4a013e2ba7d64b050a2569d0681985a74b059a821504201001db91fe076f5de04cc4ac3ec691d946942e950a0106ce81d7806fd01ee006de01bae06cc4ff019e5652069cddcd5e5cb1cacd00dca330403298c4128600dca6704363adc6310904ad8b801bb8063f578cc50b8ccbdca419fb665007e01b35075cc1ba906fbd9e98dc199f060061074310804af81bb6001b33075c5a9c1b797ec543b699601076e01e2f0ad0b86ad070b01c83e1498c4281652a31b058cc01f206e8c1b79073941c217e8101df372863e722007c41a6772056d06db01be807ad0fc019b919d9c1ce6076c04983f83b81ba200ca4350440e37262b7073ac0298c0c106eb818f3078a4ae76990c241341ce10ba0e8321007b41a3562b0698dbed5a41b6806f901eb03ec066d40290c8c1762066c80294c8c106ff01daa1200f80e806df01e636fb32119f85efc1dec076b98dda8c40e60ed63b6710b8068 (cond (Nat.blt j 26) 0x1062cc1eaf06985d955c01ee37b75721b306f90182b078f81d38074c01d2c069a42ea10e01a85d94b072a3652c1062d8061d85ecc6bc1be00609d6841cba062bc1eab0729819730659c933330d001ba25dd815ac1ebe7b256d1ae06efc1826063809842ea1520100da8550769508641062ac1ea7069841ef11c1d30a86d95b072a3656c17bf0eca868041cb5061a8cb0193a070bc8b804018a707a8c1a2f06ff81e36065acc32b7e700990f7387aa1a606eddff95e01cb1062981ea2068b81c7d06ff5fb54f05d954219041969064f4ca42dd082017e4426310a04800980b06fe5fa54e149018a2079f81a2a068c06881bb37fa07ba018a04ac7347a606f941c3b33a006542004036550c126c0ba6428041cf86277bcd954319041c27dca5439048998d1fd953109058c14a802ea1501a86c95b041c2752a7a706be18a14c681624008d81df57b006f9c1b7306dc41db116b1631336418306746ae67506ef5ae18f59d880c41e2069c83b254a014606b3079edac4023406dc41daf06f941e7867267806aa8a67906ebc1da17697aa5fe008cc1db01403b2e04154182c6707ac06dbc1dad06f8d9c5ad19c81e7667606aa01eaa077c41b666b56b73686b66ea068f0032614016b00fec858041b3c008bc1b667a906db01daa06f801e7348182966d67306a959b9ac41dee16413c12c2ec6a7 0x1570002901cb463f7ad7ff1fb070b018735ed064b41c3e601fad07ead3a1585a81ea96f53c1ee01950c601072e55fc02dd90010b74108041bb20c1b0026150c12c006fa81fdea1fe87d81c27061b97a01b62063d81ef2069f96cc1f265b5da85219041a81af119aa4257f074f81d3a062dc1a3b001e2b06fa01f5e996c41f247f85b37a8063d81c6b563da8531905eac1d2c0618c1dbeecafd9b07217b4ec1060dc0079063c01eec069e07c01c21061a0032a194106757f060941d38648532a04006f841d87b41bfe061941bf65705eb66b063b58a1dfd6a81efd7f15ac063bc1e38063fc1bfc071936a150a41dc854290402150d41074e55cc18f006180a0feca680403b29d010ec7648043fd954290418b44b95716a5001b81bf67771e556d574570577001bb806d071f58a1dd96841ef47e85a31e406fd4183c0639018f606fcc1c2707ca01e61597491060840150c801071d0f13c281c70da85439055c018e85750a4060e372be62c1852931b0419003b29501060c2dfb296810ec54280419e753126822e56506c9faff71681073d715364ec10018c18ba07ad81a6276c7be1ba06fac18324bb06ce059402dd890126477706296dfb2568106dd1dec9310905ca14c681066e807818b5071b95339070f018e7070b01ef9060948f81cb2223606b41b3306284980006ea1d06fdc61c2d950a01)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41e725ec5bf06280700854330428402a195410659c186e078c9bb01bab075f01e3e632a364ec10ba8428041eb09842109054ac00e67ef061848f41c6e062d58bc193d0b12866e800b762204019084811402d9094106df802dd91817ff001c2c0e1064e01f3406b80a07985fa97d41f68060f17dc1ba206ee81e355a7001c2b24381fa57d01f67060ed7d88dc1c68062bc1cfe07df41e280065210041863d952109042b00101ea50bd07de01c77064d01f3006b8860798c1871073941def0a6060a429cee01bb21ad072edafcafc8590c281063ff6550c2410032310ba0718818a9070e96d13f82b028c1e78954210905ab81bae2802ed0b87e1060cc8bc1c600629d884192f07cac1931079e81c385b207298187607ab1507a801e76079b18a93f1ab41cee067cc1d3a242e9d0a01074cc1b780b62108041d6800b6424069d324ec1101ae106ea41fc19e5076c029caf41baf52d063cd3fea1324ec1b7ea84a05a815f4006ff0b98e079bc8a02c41c39062801c315ab07db01ce166c074c43901ea5079e53d5a982e9d8a0106dbf72508641a75c94b041b6f07581edd7881f350eda768040369d541079801e7e0648c1eff06ac41925079b81eae064d41c7a2b6065a6a17252c117b5b00ba85380438c1d70a54c93b04036950c1065320805fe0bb01d7b075d4036551c1a6c843a048a018e8673 0x1075981a9b9064256a0077881aad32d158a15068137b069882a550e01400681eb7071c4ce90062841fe2071ec1cad063d06063c81caf07af41d630676e10d0881f76075841ced072dc1c2c06ca01a6006cc002a18881062bc6acca41dfe067a4060ce0187f072b41ebb67b073c41be000a86420456b6566075b01aa73c18b93ee073a9ee41b21001eb3581c6d30187d072ac1eb9074fc18daf4032ea041072a018ed066a452e40a85438043563703b299201300301c69488061e41ca707ad5c801a380669802a6144143c0729018eb062a99d01d3a79ae01fb9071c81977073ab715086412018b33f8071cc19e2062d453720a85328040150c841062fc18bd6befec85390418a3062fc18e0070b4ea4dc99fcea800718ccb0c00ba986041872072801eae66e071f818e5076e01db006bd41af9069ec1f6f06284bec187c62a951a04187a00932966c062ad92a54a81062e5a9cda81a78076b401c607d95bd02c41cb8072d81cb406bdc1af10628418a207aa818b8062dc18b67fb0738018b9062f41da4062e81cba0609c18a5065dc1c2506298182400a87220418a6062f8029d8801068ac3b298a013ea533062980081fe600207f841cf706eb81aec07a941d7f062c40070dc1ee02630ec7f507ea41cba072981c740658d880186707bd81eee062ec1f3f07dcd8881af106bad5079b01e66) (cond (Nat.blt j 30) 0x41a6b069b57ac02dd0d8106dc82dcc42010628d1b07d41cf24625eb061d9eda12a4ca81072a8087a953a0592a54e816b50699c1b6d5e5001e81f8281c064801aa600c54310403254cc1063b0187200c5433041a2b481afb07f8402ea59c107ec81ce757b00ba96504282300ba767042865e54320904dfc18ea071f41c6307bb3550c8241061ec4f018e80ba743804de81c6b4a1aa50e815b907ec01c66061d802dcc90106e9c1b2b37d201b01ba5ca6e54b0729b552c107bf1cb018bb72d0fea87806e3b25a8100feca407b27d52c1001cb9061899fffaea5641079d9c9c18b8064ec006a07cfc1981aea07ec0186006b90032d0c41072d95a99c9be8badb9c19bb5ba07ddc1e3a073f81ce8077a002d90c41069c01b3e00c95300418bf00c5435050ca542c1067d61ea50e81001c7c0653656d1c018ac063801fed072e81cb8066e41ca607ba018ff082c418e53793743a406390e941dfa3a606afc1c3d33534007b841c7b06478d90b6818ab07fb01ca5072dc18fe4018fc072e41ee7075b41c5bacd42c46f062f41cfd062fcf073e483a6063d5bd19e818f612e67b0a8620804b3a8006420204cc81abc0819f6067d019f206394ef86d01ca53bf0639dad000616a4dc542090403715141060ef710c4241062f829c007ae81c7433d7444c18a407f941c7e072c018f72418f5072c81ee0 0x4196b005210104015040c1063e01d90420108196606f918f01d85003dc1db0063ac19a80669819a9065e419aa07c906eeea7b4ec164a931a040074a818a5065b818e86f30a1981a646f50790a0a81d3f0a1f08430541d0014c40c154282d1b7061d5f9d2a5eb01abd7ad4a60678400f20a2ec1ea73f700dc94504283500c9432041961073901960003bc196f3fe065b81ea4003b01d240e80ee061fc1968063881cc28246ed0a1801d395ed075842862074d41a220a1d82e9952010a906dac28310a2541be1065b10c1084196142c00c9543050881d6900c9433048595028142a068e90ad8b5bac1ce2073803b618a01064e018e900da86704c210cd0d10d7257b52c1ba9ed4b050d43fb25e01070ebafc9b07b17f52c107ff5df6e1bb16c100ff61aa54e8107fe827b477977a773066b8fdc1dfb07bac19333fd06fc803bf00dca8205ed1e9dedc1df9004c41bed7b362a541a0698b506c1ca5ed4b041ee5002dc1cef07eb02e42ccee41d41b818ad06cc41b3706f6b80a0ac1d245b8064e5b741abf701a670649c02a18dc164192e0a94328041c270ec4328041c2800c4322043ed0ca0100a64310403190c4106ce003250c4162e07ee003ed910100ca4310403298cc100ec9440403ee990100ca8350403728d01201e79076c5aedeba9fe5b041c770feb72804ae8197a061ea99354ec1)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x41925078e81dea076901d7c0b713e0a0c81ffe6307b806406306cdcf070941f200600669c7660139101cb77b6064e5886542c106bd992a58a81001d64128064881de106fe02872078d5cb428a0076841ffb075e43a999818607627a9060fc1d7b73572e67473f0e207ace12a58a816ec06dec19ff0aa065e0ca54428107cd40129076f81bf562a078c81cf907be82c02861842951b043060f13c53a939c9e58c6542c1004a01dbb078bc2b4283e0ae76b06fd19b0372f7b73a87a44bd073912a01ead0eb6428041b7d001db906fd01e2d7370ba079bdf803064a41965067d0197d079840354c94107c901931063f404a4066981aee078fc1977003f44841d3912359506ca418b4065f41e2c1307aa063dc2a028397220a1d41d6e6220a2ad70aa0bf069cdec9cdd999c901ca91380e9481979141cf543d0fa073cc197286a954a04343e06306fb8288280190283c6661e66317f64a207eac1ff106bb1edbf7258e41078f1ee9ed1eec0120063d02981d6b076e428a8066c419b07b0066d818ff0648019a2070c019231e4064fd1ddfa81c327b97ba7b3067b81f29065ac00ff4910c18b0065e41e2812c7a60bb069bdccc1ca57ae101b2514196f0861c1be9063f882400fc0fe45006c90390d065d02a550601062b81977078984a9e902e41a6d7310728deb02a5482010759d7ed2832574c6c1 0x1006c65729ca81006b909d88681012b41e34012b01925006ac1a2b006a81878012a418e8012a01ebd0069c1a380069819fa012941f7e006901a34001dba062b40076e418a7001db86a1001db76a6001db6066cc017c67d005ec2a1cca01005e81a30005e419e3001daf778001ff1065b800a0a0032e9841005bc3f001747b7005cd98c01726c00a3cc1964011c018ae011bc02e98d41011b42d8046c00a76370400a3b0025d8cc1011a019f10119cae401650076212040075ec5904f910a4a419bf076841fbf077d428a8075fc28e0075e0d3cc06791094fb803259501141d2b3a3063e41ab52a437f068e418a70a0c040074324041e3f06df818747bd061cca9dd8b25768ec137f07ad0dcc18ee72000193f6b707dec196f37f073d000a2d419ba0a2dc1de2073c418ba32c7bb065b8196d062e4bdcd86a5d50e4106ac001d5088127ea654319069950c241522068c49e81dfa0a0f09a89954941b69a65310904196a0659c0137139076d019af638075d81fb40a2c41d6d00c98540662950e8137d070ac1973660334273076d81870063bccc8ce4182133a0629c9c97a81a2b004d019b163506ff830a3ec1eff12943a542a049a81c29271010d04c84d019af075c41faf077942878076e4197836d066f40150c881061d81a2d63206fec1c272a8c95da4b04012f1317740ed0638819ab) (cond (Nat.blt j 34) 0x4038296f0a2881eae079e01e7406bec1a7972e078f0287a3c1dc19775bc082897981ce70708cdc018e9002a9cb41e3b0a1e41d96ec8cc19af065842dc29e306dc0197f43e6e6065d81c819a00a5882bc19620660676f00730a5d8bac7069d018e807089875ba64a05adb729d0e410c19a2008752205746d07c501ab7063f01e40075b8197d095210804197e069066c46063f4192406af419b4066dc19ba0a09800a5c029e80a78ccb5591594db80190c4413003f5914130037191c106ae41faa071dc3621065e819ad85ba62a0418f8063fc03d1941ab5501c4007e078982843881a6d0a5c0296a07a8c1e2f078b41f370a60a4d8286d0a6bc1d02fc29b70af06bb1c8428d1b0aff72988641681a419696e4064d41b630759661698ac1065c8191ae01971065cc1975064c019bb065d81974942a31b04bb428f20a3d3729d524100dc977051b060a6e029b632253953a36307e8819fe975a43b0403b59141071b729bf52c1181aac43cebfca7a0419c00742e6078942863060079e4b84196071bdcad41e630a5801a3e062ca5d6992c1064802e9906010b9752805bb8b9f71d50e41da7543904019040c107490196a6bd067c818a60a986c1006e818e0006e41abd006e01af2012f6e9bb4ec1006ef257b4ec1012e41920012e0ab801b7522012d81bf8012d41c25012d01c2e006cf2574cac1 (cond (Nat.blt j 35) 0x1068d14d818e07745a806bec1d41e2f0a0f81a31068c81d630120ba73f07b07c07d0ac0a91ec066c830bd06b8c1fb55e7081aaa06aac1a240e007ba41ea3079ec5881e6f06ac829310b3070d81a33068f01d240ad07b8c4fc1ae606e801aa6062fddcd69c1afa074078b8283d068c01a31075880081e630be443842a019b10a0f87ac28b04028c2e5cf81f7207c0ab0678029a707aa81e6a2fc0768d1bc1801eb06fd067e819b2066d01ba1061066cc19b56f70a4d029323284ae06307f901aa507bc81c33069065a1ba01adce0cc41b01979075c41d6f068fd8d8197b242bc1eec066dccb41b40401ec2e028b107a9c1ea306aa01e6b0a2a430e806a9329b712c107f880382942d9cec28af07a841aa646c066f41ead06df9bd0c941e690a29c284292700ca92204be029a31e70a2b0c07f0a70a7d01eee070bc195b906066c510670ac06591cd0cb41efc065d51f430a90ab064b2631d4a81067001e7e06a8c1e660a29019b106b9419c19a6329d681075a0d62f92a741a0400a7bc28a9079ec1aa0201ee9070a9afc2c1cd41fd78c60798c28a16f807b2f307da41d7a066a42d11981e3f0a5d819a81e20a29c707a0b807dfce066ae569d0a8195a642a052bc19bc277190864106ebc288192707300eba9604192d066066f4282f0678c01bd0a288300dba630428d79c1ce807090dc41ee3 0x10031020623600037a100306bac00c1b6c00207b9000828f101970e1002a1cdc10a2bc3b8206b9819fd33912906d9806420f807ad8e069e8069864b143dc29e41c1ae50c1ae9103801c70077f01ae0069c039c1e2607fbc2da99314ec10a40165c50ec0a2ec28b5074f02c838c1e24079c00557588006421104329906010ef0a6fc1abf07ac01efe0a7b41a390a872180429f506afc2d82a1d0a010064213041ae10b8071a01df406ae0015084c10699c2f87841d2f13a62907a88038f0ed0a8c9dbc1b3a0e3069bc29ef0fd067c4192706ae82dc1a3407acc28c1c660e90e80a6d01ab60699c29b20c18611029ec07ec4287f0ae077c17bc5e69934cac122d070941af70699c1a3d077940341a3206eb8282d07bc41e64077e9eb41fe3072b00060f8222b0708c1af5064d5e841a3b0a3074a402c1b360bf0a7ac28a10a3bd92a0ca810c036a194107c22423d077a828790081b3a64d93b0428a10a1dd9294ca810779f297b4ec1220064b0aa80083a80102e800c3b80082e401ed4c2ec1f81f1d8020e807b881ee0073ec1aab06ab028b40ab0ae068941eea16306b8c1ae707ae81ee406acc1c3706b901ba1))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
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
