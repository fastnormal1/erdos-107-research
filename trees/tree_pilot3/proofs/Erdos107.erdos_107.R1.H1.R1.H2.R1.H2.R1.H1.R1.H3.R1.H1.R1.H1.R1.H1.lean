import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,true)],[(2765,true)],[(292,true)],[(1436,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004fc190c8601004f4150c8601002f4372982010049437254201004a02d0842010049829084201004901d08420100488190842010048015084201004b42cc84201004ac20c84201004a41cc842010049c18c842010049414c842010048c10c8420101a00fedb40400c03fb2d01002e9600edcb004007d00fdca404007b00edca40404003b6e901001dc0372e80100c00edb9404007300dca940402003b6e101002a80372e08100400edb76040000009f0403b6dd010028c0372dc810029803661cc10029002a61d410028802a61cc10028002a61c41001e40372d88101c00dca66040680372990101800dca620403c02a6194100d00a98610403402e5d94100b00a976104007500d876104007300b876504007100a876304006f068009876504006d06600987630407c0372d4810000002fc100dca5404006900ec95204006700dc95404006500dc95204006300dc95004006100cb9530407c032e544101d00ca9560406c032a54c101900ca9510405c03259541012008765504040021d94c100000023c100dcb42040100261d1c100000007c1009874504018021d91c10040087645040000000f04021d89c100000037c100c9524040100190848100000033c1006421004038020c848100c006321204028018c8401008005321204018010c8501004003210604000000af0400c84081 0x48d83b72d601007e43f729601007dc3b729601008fc3fb25601008f43f725601008ec3b725601006983b6e5601007b4372a5601006883b6e1601006803b6dd60100888372dd601005f03b6d96010078c37299601005e03fb6d201006fc3f729201006f43b729201005c83b6e9201007d0372e9201006dc372a5201005b03b6e1201006cc372a1201005a03b6dd201007a8372dd201006b43729d201005883b6d9201006a437299201004f83b6d5201007bc37255201004e83fb6ce01006843f728e01005fc3b728e01004d03b6e0e01006d8372dce01005e43729ce01005dc37298e01006fc37254e01005cc37290e01004a03b6d8a01005bc37298a01006a0372d4a01006d437254a01005a437298601006c437254601006d03ed08601006c82e908601006c02e508601006b82e108601006b02a108601006a826108601006a035d08601006982dd086010069029d086010068821d08601006802d908601005f829908601005f01d908601005e835508601005e02d508601005d821508601005d01d508601005c819508601005fc2e8c8601005f42e4c8601005ec2a4c8601005e42dcc8601005dc29cc8601005d421cc8601005cc2d8c8601005c4298c8601005bc1d8c8601005b42d4c8601005ac214c8601005a4194c86010059c2d0c860100594290c86010058c210c8601005841d0c8601) (cond (Nat.blt j 3) 0x4036da987439040324a986439040370369987643904036e367f98762904036c365b98762904036a363a987629040361a98752904036633f987652904033da9874290402f4a98642904036033998764290403379875429040335a9873290402eca986329040338331987632904032f987532904032d98743290402e49864329040330329987651904032e327987641904032c32598763190403239874319040321a9872190403262ff98762190402fd987521904032287652190403202f9a9876090402fe2f798765090402fc2f598763090402f398743090402aaa9862090402f62ef98762090402ed98752090402eb98732090402f02e998761090402a0986410904027e98631090402e3987210904027a986210904027f0fedca80402340fedba80402b60edcba80402790edca9804022e0edba980402b00dcba9804022a0fedb880402710fdca8804026f0edca880402240edb9880402a60dcb9880402690dca9880401fe0fedb780402a00edcb780402630fdca780402610edca780401f60edba780401bf0ecba780402760dcba780402390dca9780401ee0edb8780402700dcb8780402330dca8780401e80fedb6804026a0edcb6804022d0fdca6804022b0edca680401e00edba680402620dcba680402250dca9680401ba0edb76804023c0dcb7680401ff0dca7680401b40fedb58040 0x101296a32552810128edf25528101286db255281011fe9b255281011ce61e992c1011e11c61da612c1011d91be1da552c1010b6d3728e81011d6eb254e81011ce9b254e81011c6d3254e81011be93254e810118e61e98ec10118661e90ec1011990fe1da54ec1010f61d254ec100fd219254ec101181da150e81011869b254a81010fe93254a81010f613254a81010ee8f254a81010be61e98ac1010d10b61da54ac1010ae1d254ac1010a61ce54ac1010da56908681010d18e90868101186568c8681010fd928c868101098ffe1da486c100ff61d2486c100ed2192486c100fe61ce486c100ff9da10c68100ff1da14868101088fe9da10868101081ce10868100ff98e108681010add20c8681010a5920c868100fe14dd0868100e8218a542c100fb0f961da482c100df2192482c100dea18e482c100de2186482c100de3fb65da4100f8bfb61da4100f83f2a1da4100efb2ea1da4100ef0ed7b661da4100ee8ecfb261da4100ee0ec77261da4100ed8ebf6e61da4100ed0eb72e61da4100ec8eafaa61da4100ec0ea76a61da4100eb8e9f2a61da4100eb0e96ea61da4100cfb2a5d964100ea0e87e61d964100e98dffa61d964100e90df7661d964100e88def261d964100e80de6e61d964100df8ddea61d924100dd6a61d524100de8dce61d9524100de0dc6a61d8e4100dd8dbe61d94e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1483f71ce010fdc74805cf214a8174c853a040321d001985310904a849dc190c42014bea64c93b06614842410fba64804299486010e400b8539cafc486e9324ec1476985432907a550ca41bac854a07723a56c1014dfaff72a81014d6e3729e81014cd5ce63729e81014b325fe9ac1015db61fb1ac1015d2e1fb1ac10149b25fa9ac1015c21fb65a810148ae5f71ac1015b2e1f71ac1015a958e61f71ac1013f2e5f69ac10159ae1f69ac1013f6e7729a81013eee3729a81013e6df729a81013dd4fa1f729a81014f21f725a81014e94ce61f29ac1014e14c661ee9ac1014d94be61e9dac1013a25dba56c1011b5dbb2d681014cf63b25681014c75fb25681014bddbb25681012fa5db656c1014a21db656c1013e9db72d681012f6a7729681012eee3729681012e6df729681012de1f729681012d6db729681012cddb729681013eee3725681013e6a3725681013dedf725681013d69f725681013ce1f725681013c6db725681013be9b725681013b5db725681013aeea7256c1013a6ea3256c10139ee9f256c101396e9b256c10138ee1b256c101386a1b256c1012feddb256c1012f69db256c1012ed2e21db256c1012da1dae56c1012d21daa56c1012ae61e996c1012c12a61da616c10129e61f712c1012826372d2810118ee772928101185db729281010fed77292810129eeb255281 0x1ec85329055e02d0c8201fe9210906d35d4e81d7fe95a0773fa62810fd764805db72168100bb18a8b994a8c98bd8dd8de0a2cc34e0dc7648052c42ae931d4a810a236606e07000dccff403b725c127e3745744704323fe3f83ae3a062200ca9810400000fc1000004f0588cbbcafcabc6946845f45ed3acbdd48c3f6a1e0106d2fe06c5cb2e46eebfb5e81bafec7a075dba56c1c76e95b06eb5d928100c7642052903f719201a4c652a0771ba56c1002ad380ed8fa8fc1489f2ea1b24b4a6c754a069b2152810780085423042943f71da01bafdc7a041a41950c60129db210e81843921b05db150e8106cedc542904dbafdc5a04e00ce9580ce0fbafe98a0402ea1d010ba7638042e9d92010ba7608042e9d86010ba762804afca9c6848ac7c478d49d3bfb7248241064ed92109041d295324ac11f8a85d92b042e950e0100ba854040fe9532907fa550a411a217c17816a0ba43080529429d90e01436520a046cffa548241003f721e013a85b23743ae3e232452a3220fba878043ee9da0112012200a753204029d50810a7543804029d4d010a753180402a54d8100a8546051fd1ed0efb724ca41edc84290594330fba43804680029d0c0116fa4c873a06931d4e812e723a54c42410a73108046dfb7248641a43c92b053a4190c8201e95210904b38d0f100cf8bb93d0bb371fa56c1) (cond (Nat.blt j 7) 0x405306b83745b83b43a44e26bc42400ca7450403b29d4100a7640042e13dc2b41f04dd0e994a81b4c753a056d406b236a57a3a622c0704366352282340ac42062646c63f3fe5bc70e917a95b95b0181eb6c754a048847d479c4cedb71d281651f0f343a83ac3a0bd8ba0af0f983b42e98c2010ee183c29b150e81bafec5a06ebfa5681c54e92b041f003f646413a543c92b042d2db71528113bdcfe95a06db721281077c84e92b0406a433c56c3781fe2263f25f83f01f2badc87a043cc4d84cc2b806a233a56a37633e5a237e1a000ca767043fb29a010fec76804371d8601ca7e95b04aa42e9d4e0100a754406ebfa5e8153006bc74e92b0400723305603fc5fb1ee0b76438048cc025508c143036853000b6544046e7f7250a411aa53000a654404dddaac2dd886015aa57c3e05e63c6f07c10a99d07b10c86e95b04032a18c11f23bca76c94b054597eca542905389daa1528176a852a0402a18c810fb0f676a543a042ac2dd8c2010b7631804ac98e9486810a4ba5c92b0403b35b9000007f046b8788ff1990c81590d806f83fb21e013bb5bf6651b53e75e61b91e52ef751b4c9402dd908100b7644042dd9060100b8646053ad607800ba74604029d94c11b54e50feca7807293a4ac1ca6e95b072a3a56c1eca8429052b11e802990c4100a86400592a14e81eca432904992614c8241 (cond (Nat.blt j 8) 0x12aa0ee3ec6304b46b32a63bc12a47e6a447c67663a3f2ec864390592a54e8100a7642041b42dd902010edba7c86b040254c94116e3720691aa1600fe167070648521a041c6a1724ac10f70ba85380405a656c26a0b65438041ac6d86959ac04fa37c47c4a84f252e000005f04ef4edce9d785bed9ec7233245454ac7dc7d530e35f35b73f93f156d761d2816245e4a65432906a6150a412403a36775654fd3b95f9561187209013d0dd91d930fb3b83a237e5f86f66764fc0feca980403aa558122c5620dc985804653d985a64b07b298ca410b854380655298ec100de03fb6a60137966d3a95b33af67c46d4794ffeda642907b2990a411bf4fb1e71e500ea6550402dd8d010b11b15e15a50dc974804f98efad361ce810b87438057c2a5d0ca4100399388d910e99813d9bc10e02a5bb0ee0ea0e909b89988d97b16d09a8fa0f80d138badc98a04826313823906913907113b17e13e5b9fdc9329045e003ee910116056f00a743206d3214a810c8dc5cd364a753a05bd17c0f900172485c18ac0151a199c8e8032e9c414af00fba74041ac3edd92013a3010b98d01f48a88f91e08e81f8df178119198c8d8988db0eb02e91e93a8f3a207c0a00a100ca845043fb292015720a61d3f1d2994a8174a852a0428d3f829c2a0b98ef0bb02ad8896f859c9e82d948601ca3e92b06db7216810aa0ad 0x15287272fa1650791642fe3264f26f84f02371220dc8748046f29dba56c100eda7604776a853a04bb36a3a56c17ad36a0e813e63bea83c92b07fb248241005a614f24ac1416320a047d82dd042013a6009f49ec500fed740401403fa5d0127a0fe764804073e1b600fec950404f46f357a7744be52a16a07306d16d16e4f277243c42c3fc2ea2e663876a67012e2ee5282e4618b11882c04c446b66723340671b41f01640b60ee0b81a90af6cba06984d4f0ba854807b2a14a41066001a85ad3c5bc05a8b8d562943f0f72d0a59b53bdd9cbbcfe50e41c059d2edb855dddc40190c8411fc1fd4662fa1255f4243721520113f1af32f186d3fa548641316520a050d9486810b4310804043a952a04ced6f404b26b80611624e86e71612ba318810d83b801950c810661f42f15eb7654e573d2e14fb2b74630ba864804ab84897d801d0c8410a12bb0ff3fd6613ed13b4ad130142fc4d7b7214a410a85208050ea14a811a75b633400fa50a45d81f0ad45cd6bd5edcea54a8174a853a046902dd0c2011a201613673b4bb7332b74f12ad2b30f71376214bd6bc2af3e5704cd29dab53cca250e438cbd50afa550824117d1e95f212c502cc2d8283b210ca41ec85429042a150e013272a116d0ed0ba8638042ea10e012ab638420a043ec3dc0384b9ccd2cdcacabd3a4a9402a190814ea4c4b8ff0b)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x54f17b91d07b5fc12f12b11f8d99bc0f1b01b14ec06b40788be81e81b01b554c8108b49b4025480c13fd416520a041dc05eb4711ea5f77f16ef3b14a96ed47b30d2e9db656c10feda7804d8d8a500fed76804c88bd0d00d8742041e9bcd2ac1e0b9c1d5faca2ed3618e813665a033c56c76b33e1a867c1a936a6f053673c4d40c4b4cd01a829dd36a0e8142706b01bb93f9bc12a069c699cb02fc9c42b06d0306f0043100041b54ad2fc5f803f2546d570159dd9978519c780ce5ca5f957b5f9db94e9d1fdb8d1c43fb66201ed9532904bac3fb61e0107106fd86e95b05ba52845fd9cc40fed74805d3618a8152716c5297bd4b912b23f1b533733f4a96e152b7310b11f613b1bd27026918cb43e405e66be06d7e03a05ba4601b94786bc5db991f9ef12e06b81998641acae81a14a04a88f86d1198ce95d3b2be62c153f73e33117c17b33d72152972f1bdd7eca5a0544e04b47f91694ed3214e8176c852a0469898c180184c00ca9230694f24ac1b4da53a0451ee3232270a752180614e486c1d75e92b0468c0329417bd174a521a05d2a48681da5e92b045fc07ad4696ad4a932f4fb7214f91ea22a853920b04ee829d4c20100a874206e9f216c15e71e2321016c9aa96990b069597ac36c4646a85c6aad35d8e814a1009532305ac11a1e992885e10fec932906d3724e817a632253c2f8 0x1574531920b044b82a14c601732ed8532906db615281001899fc1b6d0f70ac1061e17817b17e18b998818646f86ba3b8506e93a95809c54f14a13e13d9a6721a03665565d800b843205207621080656988681edc210906d0f086c10543108041d90c601ca6432905092d769928172300b87440421d0c601eda6209044a0bf8c5d88281ca7432906569cc681b5da74a07b69cca4101a3d7f0e986a14b88fd8c018320fed958052dda9d3958fea550ca4100b543206d7661281a9843290402e10c01060a818345e052443b762a04cb4032995c100dc650043fb59601662b43d62b04183b1d68d6bcded6210904bf1dd802e1cd0152b00c6227fb060a90ee54a8163d060ded0f24ac1b43c62b055f56a56d57ac025484c12ad37436e43b652a050edd4a8153e00652130401d484c1229edc6219054d4bc50ee1ca81017ddfc1ffd8cc182d72b3ed0c4802e548601061a406317293e572f73376d0b857f5ab5f576f60182306086a54842417ef33833677e5b85a87f80b75218043fae16016a866a4ec4be4e24ee42c12e6fe07efeca329040298c9c100ca63107fb18ca412be0b87418042e1d5201a975439040365d4010fed758075fb29a81ca632090729884241547621a042e150601a98543904036614010fed85804abc4943c93a42d504201417320a0405fa7f46f23b46fa4b20a1574773) (cond (Nat.blt j 12) 0x599018634362791785fe5f40b862e060d0a809a97808bad864a04e0c811bf50b50dcbdc0662061850d16a97c818be0b662c060c854aa47a47046c277268176197f0d0ba4318050e9d4a81150a9be8bd10d0012563f060f94fcae10c569d7bc18bb062d42cd8a4182f1402550d414a647646c468273264762172431650b045d17dc80aa126743a92b05099bd8bc10c0053b2b44390af367062e418b143566f42b5737b763b060e90b568c18b7625060ac6b82a075b12705fd16f1a45f54231240a8521805093b61482412edb7d854a050b09a1bc88f9d2a18e8116c0b74318040061d98d418345352ae42767f061e018a74002d50c4100b953605dec025d94c10096537040258c9c10096213048e84f159deac4e92dcd42d0a333b062b418a54296633ff4255f97ff665060e17dc581e8401d90901764466b6c854a06550c824133bb6dc83a048960f2486812e123a3f2302ea0c601618320a044a007fb5272a006294187d42163b3f753f7a362706098fe55bc1ed7c5fdd7bd8f418b62e03200b54af13b148f13bd5f51bc91382cfbdcf4c38d001e84cc03fb71815ef7f562506091aac18a55ed63b46507035fe403f725412bd2fd061e94913992b09f49f818a253c4223f63fe7a00b76108050edd828163612dfd95329053a41950c2013f03a632c0ba8618042f0f9c2f42d13948cc018c4001 0x116e5802dd91817e55fd2b562b1e406d7b34431e6180254854101ec419296374ab121677061f5ccd1dc1b9e84dbce8293214a813283b332a060e89b4d762a058cc0674061e8187e5aa323064a019204a46be47a0fe6261e5472643a92b05d9daa418a847b2357f54a7627323671706d9db402e9d98133c0ba6548051ec4e1dd5d844e5cea14a8106bda6e95b04eb07a0183d436210a050d944281b3da62a04025440c1a62c91b04e019a4186f061cd5fcbe018fd063d51e5acd1bc3cd7ec6e919debd1d51f579d99d21ac3ae1792795f90ba7438047848fcd8a14a442c1852c91b04a0018f157b2f44756af67b061e91b51c43bd994186b6b10629198cad81bcea89d49c83721ce0132e3d4c0aaaa1324ac14611e3001cca1ae061b15e0bc51d83b0e916c1fd19e0187746a1a56602c691ab818a162a5fa5ee4e007b0b63108040190c4c1060d06841881d002d90d012e20092103054a01a3fb244241d84e92b04e86db610e81268843c91b0400618d5bcba11b438cdec18ed063951a5a8d0fd69dfad9bc186e46117c63700edc93045e98e0183e6a4061dc193106813426240aecd17912c217c1790192917f2790617a44a606226306328df7717a4ac1264843c92b042a10c6014fb008431206ea3152c106706b061062a83c52b040667061990e49f045e747f006431006550c42410018e05ac)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x58f418a30609543aa3ac32620427b3a30604e30757bd008542505ce9486813f400565c8818e05ec36626447e060c113a73a96ec063acd952f8898bc98e818a06b6062f0196863c3b84b61f96b407f1f866e2ff0763a33b5b6d543a055ceebfb5681337d54e92b0406fe062f17a0d89526047a060b0d3a31ae6e80639cd852e8888bb98d8187c4e6064f8e3cdcd746e1a51f56b007b1f46b2062e2610c42410ccd022fc63d535060e4dbc1dc1d805e633f06590193c4e06fa4b6360060a9391aa0522f212b88b806e506391794cf92dccfc7fcbad8cdabc18b5060a419616353b14af064ecb0a654380419624be6f84b44e256c37b1752f71762f90606a663a921a04c59082810fda6380436a18e01985420907e5508241da8f95b0489401e90b8062c16f0cd81820064c82a550e012e22e43344b9009854704025509416a3062a419356293a54a30ba064dd2cdbb52a5ae418b84ab6216a13723b216757b843920b05580db82d92b1681e982e9cea18681ba8c94b05daa10e812612ea187a40062a16d0cb50e85c5ad018b34a65fc0af67c0661ea0c40658ceb550e486c11204eb1e82b90018a65b232c7f66b2062c4cad2917e86fd9e81946f8192812667c06288dcd3a92f0ae1ed879c7a47940062956c4ca90dc5b818dac418b04a3688f42dcc42011760ab1e64ae1243bc5f8064b8192667a 0x1009bdde01b54881a8ae8ef1a99eb1056a1b6066b85f818626627bc5e2feca429041972a96432906d7659281d9eca6a045bc5c1cc93d0b8cb8479c7a15c8ae51d9d16963c2e616ada6ec2b07fb084241171060b8193f73c4f64a5d6992c14d7d8eca7a058b05e45e8021d0d81061b4b5a569d0e815821cc4201eda7429069cf086c1b5da73a040769793cdb2ab3ad6337ad6777274e92b87334ed25fd4197f2607f7061c42d50c20130b007542304ab99ec6e8acc6ed294032988c1151e0afd0dd88681446d119c18e7437210a06cf61ca816b30177fe7624ec50a90e98192f72c4e60b75438041869a97542904025d4c817eb6297a3954a62b042d50c60100b543405890ab99a8713b537621a050c5882c10b5310804022f00fec6504c06085cdd384927937b62177b5a15ff2a97f317576beda621907fb188641953a62b0690f18ac1062f41875fe6210906d7690e81da4e62b04072f112e5eec5b5be418f8763064f1b8c4db2d50ca4177200b6546057dc182d370665065d588d3a53c4bf4aa5cad9cd39c8c800f116a6e006399cb018ff6be063a803b72541065ad7d4db8dbc19734ef060e5ca5394700ed95307b6550a410626548d3f43ed0c6012280b6431804a9428d9b6ebfb628122b0018e35ef369060ccda0196b63f6ef063b93853b5ae418bf725708a4de899ceecbd5e4a14b9) (cond (Nat.blt j 16) 0x16e2063f07c8183c06e0640c006a5b35a57e37c00697000000bc1067c002ea60c16be624076531805ebc1a317ab74192d06b965a43b072e9882417180ed9658061ee996817e59370ac16dd759643a0407c36990e01067801a78006210105dc9db001d8c541006431207298c42410630043103043b698e010b974380729904241065ec197906984036e98c10d7621804371886010ba621804031880c1a62c90b04029880c1fca620907fb708241fedc90907fb688241061d1598fec19a56b26a25e6062f019f67fcedfca9a0418f13003299541a953109055ec21d4c601975a63b043b65d601973dc2b065d368ac10b9731804601eb9de1db028c186a5380a02f03f26ae6a8678676062c9fc8c81037e20a1a84e632100ca64507299082414be3256e017290c4241317420a056e82e1cc60101ea01f54c81e8ba8fb1dc94b01a1a91d99a8818ac6702fa6727ec06190a95a643a04be92e42e1d4e016a6007643004bf9ae58b41921066e419e33754bd1b21b31b427c7b906d076310806d7590e81b5da63a07593b0ac1a63c21b04f001d0186977f5290712e13e36697e35e96672f167f062fdab4197a73d4ff2ee066d46958ec6f49d9ecca5d5c46a0b246a4c17a2ec57d17b1f22e4eda6329047c9280f95a631a0419c1985cc5f061760b84318045ebf98c424117b17c17db8da74a0769f98ec1 (cond (Nat.blt j 17) 0x1063b293218a8101fe0c064e8600765270579d6ec02dd48010ed762806df9d8a81068d804b4000006f05da9ce82060b01974381a670d35b0067060d000e21418a576973b739065cc182b346cba642904032990c11d6b7fb7192410b3060c15d85072002f81aa7301a6429e8c019081c143a0d76438053d85a64dc2b06993082c1a64c90b042b41c018a6060a12a5c992a000ba643804272e4a746e257e81838001a210629c18ff0bd01f901abe065990dc28829d8860173b4a446b181ac18370a55f70a3001a690b3069f0032e5501723062841aec0767e77e1068d15bc1d437190e01064064981920061915c8029d848155651281284182506a95eddcb57fe9dae56c1065a81a7c006520007b73e62c1060d018305fe060e17d18aa1828100a862204021880417e742c077061473a82c90b0614b242c12019390064202058d9db721281160842c90b0550b242c1edcf95b041922b8dc54a04076600a64230592a14a8122600a8427056f44bccfc0068d41a3307d53e0b9643804026191c1009764705584182d065dc1a22067d1c85e9c02a611413a0064a888002190941a94310904361d0e0100c642504025908c1a964209042e190e017330625350760667f90d8731806e5370ac187b943a0404419f006aa127a377d06f401aa00da63180401d8c4013ee65a0da6218058801a9b70243b6f2 0x6e361d281ec9fa6b04cfbb63e9ac163300b8540043614c601065cea614ca41b5d863a041a29004e41c5fb819ea06dcc3f4186e061a03c818607be7b6062b89d02b018ac06c981b206aa0639182018760086203052e8295a843bc2a81967062c618b242c10af062e880ab1265200dc86480449c2bc1829065ac2e01a3167574ba83a042ea0860100a8325041b61001b270eb0629c1aff6a3062f59e419e30bb19606d903dc186b14353e06767d2690658d0ea18a81272068b00062cc02e9d9016724e6004b8182306c8c39c18a306bed9fc18b96750a86218041b3f6018667b2062801af467c062d99c99e9eaa9ee19281066d429d0c60174b862a041939673081f8ded1edfec192d06885000192a061b03b721e010c19ff23f3eeb21d28101afe93218e81d9531090721b656c1004881af70bb061dc1aef673062b59a59bddfc19b306cf01ab2743bc035d9101069d01b3306cc4183e0669835d0c60100db76304390863a862a0592a18a8174a862a046064b439599d4a0f101921060fe92dd8e8106f067c8db1d0e18ac1003e5dd81aee0b2061b81ae666a062919801b330e6060d836a18a01edaf98b05fb01b29006531004182f66347b7f21e817fc63831a650a043b68c601a3d762a0419af6a5bac863a07e54c4241c86f95b0400ee63b76b00dba620402e9910143d0659c180037218c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1066ae16e90e81006d99c59850a74c62b0401b407c5a4060ac1aff067b41a2b06cc03c818fd7fb063e419a5066ec186106a841b3c0ec061a41a653c032e98c1cba6329043c85bd2bdcf402a588c106ac1333c743962b05a4aa6c3650c60100b9744040365d1017ee19e065f19a256ea128195b431a045843a62b04db42610c601722006a0197906bcc19ff3018ed066bd8fd1fedc6290401a606e5767fd06bc419bf060cc1a731c19770be060e41be016a062ed9cc18f748ce89060bc6066ed9c59b7e990ca410dc9848043b61d60133a06bc01986d6e3619281006841a55c5fe01aec066e8197206eec59418b6060b81a6e0063207059b418f130cd02150c60107543180419f595a431a0418e2066902d4c95ca1d6e99281476327065cf2dd0ca4113b71882416356312c02e5d181170105b03007807ce50e98ac16f20b943180401757ec06b8019be065985b819ec770066b818ba06d801822069881aef06bf51981a74069c11c91404f05b403298cc1fca632904dba98f082c11276e5fedc639045a05958b18a04bc3b661601a63dc2b045ba58f70ac136d0eda658055258c681feda3290421504201087541804d805965d368ec11650b9741804da801667bd06ac41aee43706996a5950e410dc9658041a3f7f5062a403fb71417f0068c0182e064f98b98abe9950e4143b0ed8748041aae 0x10dc9758049d4361d5201014b02854a5ac8006fc41979061f4196d062ac1ab506dbc1a3d06bfcee1106395ebc1aab1645b76f1065d486ef6eb6e56e94fd067e450a200d87540402e1d40106dbc036e14c10019754f1066e41b6b062a41ab9a965429053ce1ee596814fa06695cac01fd06fa81972062901aae061d8196629ea04f5ba8196e00a64250418bd06c941af716006d9c1a65066d41beb0678d600ca96104e8e99310ac1fca642904580fd41beafedc429047bc7b1dbc6d82a46e05f616590e8140214c4201539621a04006f841969381c2c0063202041a7e0c0298c9414c01f106ef81b3c17c6ba06f881a2a06bb0e941be06f840b0087434048c5add3d81a7b065941869064e4187706a841975066dc6b48e298b082c11e26bc0761e31e606581aa06b5a9819e21af1b9974dc2b043b65ce011e9739641a048e88a46dc1af906a8c21d042013e785b964a05d2588681db962090401e70ff0af5b71254b806d8418ec060f8193006cc819b8064b01a3e068c01a207be50ba50c5d82c12f9c64310906990c4241224067e5dbc029951411aa069b93a5cd821d50e011ff1c317f1b56af1b9064cc6f99e65f7192811ab0078018370649419b106cac1a292202c1b3a23a974a62b041ab00d974380661698ec17fe06e006f16fedc6090488ee9318ac118032980c1233662431a60b041aa9) (cond (Nat.blt j 21) 0x1843a72b06e771d2810ed0699c02770b1071901be206ac1b42b3fd071981a3e068c01c25072bdc0668019ec066901d018c0329d841fedc7690419fa06fcc18ee066f818bc066f01abe06bb1dd828c1be2069f81a6800ba84204f2ee2e40a30eb743a62b041baa06d901b2a0ed84380616e9d2810b500dba7306e9f71ac100da97607fb7186410e70b3062b9d0f186c1ba7c62b043f2569c868198dc74a05c87182c106bae1371ca81009981a3906a9c18c19750a0070cc1bb1069fca3fa3ec2af071f8b065bc19bb065cd226f3ee067ad5b418bf066bc1c35068b488e98b042c123846173285ba64a07fb70424123a06dd019b408543080698b706c10ed974805bf4aaa0ee5ca81972dc1b04023d070a819b2070b01dc1c750063200041965065a59208d1ebc19f5062070b418b5066941ba7069d41a230063104041a4196a071c41b7406ce81b340043102054dc1a72e98c6410e60e70e84357260e923022d066b1bd03a87dd0e03b03c10d95258868142ecb9620905bc212e58e81068fc02350708819aa063988f819ee06efc1ba006aa019ba070901aa4069a9c81bf0032a194100dc984043cc0361d1014a306dffb7f26281edfca8a04036e10c16f200b8740042e188601068e8029884c16f173152f06bbc18f5201b6506cacfebe9884241fca2109055361ce813f86b606af21d728ac1 0x1060bdbe8da01831067cc0321d0811bd0edc748041b3dc76d95b06931d8a8101706ac019366af065901a3207298182e0f9073dc3b4197e006532004182f060ac193f067b4750d841abf069c41a3b068dc1a2122a060a418270668dba83add8a016e700eb874046106d85f03fae920125ee3aff66281061cd0c40441aaa064c1aa4193a060a8193e068b01ca000ed98404e33b069ac890197d068d418236e46e2baed98a041966068c018206340065430055f4029d918106cf818221ae067e01caa0679018a81c19a843a762a0419a50eba4380429d0c201bac864a041832d954309046b801c1aa0064999fc19a4066f81a2c7fa1fc006521005fec69c1aaf0728c3a01ce60bc06f9c1ba5067af654842410086325046a86a000c1a7c064899ec1c7e066e9f99f8079803b61d0100aa438c1ce106e066c819b8071e01c76069c01bf4067f81ae2066d8298ac81d41b50f50c50bcbc937ac5a55a308bc49f04c0a81d904e802a8071d41bf35a1068b56bc1c77069bc1a61070d93501c26067f41921067c418ef06b841af106abc1877322132581bbf06ae47063c418e927fb8d974a0418ec00fca65041b2506ac7f1884241984c62b043ec36610e0100a884cc3b650e0106fe5cf018e45439d6b8dc74a05806bfc5438721a0656e10e810b98438041a6c063b00ca72109054565371ca81241af7)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41a640718019f871784007e06bdc197d6f6068b49e41ba1063bc02548141073e8187606ac0186c068d0d070981b6c06ce802a180816e127b09a99a841d2f067ec0323063b01ec1af4065e9bcc19a0749dc187406ab81a2a27613d074ec3a01a2c0e9061b1006d981c7644035d94c1060b5bacae694b242c1a42c90b049e49e1ab49e8a88183f73ba82a041c32f95210905487242c1ed6f95b049e993714a810ed64380402f973206fc01c41aea065c1ba41866065d9326d06bf19a87a81b74068a003721d010dc762804031d94c1fedc659041cea061981aa0060f0197a069a01cbc067f09a04bc1d2d0ba067f898419ba23928183eb76d95b041b230719c3b5d8e016bc2aa2e423b26c74ba62a04b848f190e14ac106fe9887242c10da86480693718a811f80eda4380402ec06406af419636bc126074902c419f5060e41969189818f5bdc183706cc41ce1060f41a77060cc196f0678419fb66e5ef66906ebc19bf3e173a862a055f46d802544041862c91b057cbb724424100b9c911f06ae0193e6b7065b01a3a072b84841cff0f506698a6b806e881834072f019f606c981ae8069e81a64069801a2a1e0233060c81830066b16b9bcd36fd66406dc0dac7943062e99066e945d506d8aebb71e811c600b947068a01b2406b99d06ad8193c6b5066903fc1cfd0f321ad81ba000fed95041a61 0x4acd595107a069bc18ad066f4ad01a41a81ac1b16c41a35074d45e81d78125069a5b8a92dd8a812655c1d6a0b2071981c3606af81a36069f01881a30a7b764a0437218a0126f06f989a41ac3b5d0e01061ddd3718a8133006c00ce82c81b2b066c5ca818a7066dc1d0ab90e01f01d2f062ac1ae5062845d01d720ff0698c1b3d6ab765062941b7f0d8f41bfd422070064fc1971fed921905100ce0606e8c2c01b29066bdca018a906b8d9b402a10c81171075bc3f01a600629019b40712ab06ce9aa1d8818a206da01d2c061f83f41a2c262068f8aa818a006406de81b66072a8194187259c80bb818b424a2b006fa04070c8c2275ed438521a047fc88018752ae221601a29071a5a09795900cd5a2b36dc002b01b25066adc901d29062941abf061ec5b81d6c0f90fa4755ed2818732c8800073acccc2ac1b24066a9c8c5b41d6b0f8068f018a0066c01b4a9c1b366a473e061f81b6406eb81d41d28062901abe061e83e41a2823e068e8a991e41d24a4c962a0418fb009620304dfed920904b201879741b3f0728de061adbe7fb724641853c91b0690f246c10743108051b57940218c4c1061aaa0f246c11f600ca42841afa06681be458c1d610ee068c818760669818c9f59e9cd0187406db95e81cfe061e81ab4061c01a3800b762205aa98ac1b75074cc1d3106faed9364ac1067f9d3f0) (cond (Nat.blt j 25) 0x10a86208041a2e06bf01d70063e01b3006cc81a26063c81a01b2206ca002e9d8812792fc2bd57fb64ca41ba4d93b041c7d3cdeffb724a41ba4c92b04029508c132400ba544041c33badc85a0615324ac1727062fd98002ea1181b84c92b0419ad15ca01c6b3a800863210435f4318420a053ac037b068801aee0758818ea06c881a26070d8be10d4be8be4037af95432905b90bdcbe00063841cee073ac19fd06bac1d3f0639c1aff33106bb41d65063a41b230688c1c33067ec18b306295a843b5d920121dae15281ca85429040062f41aed32d06ba41d6106395c9019f906b94036ea441067d803b6a5413f50eda8780418a067a76ba85a04036f074c833f200db83981b3f06795cf819eb062ec18bf06be42c02a0b896fc1d6a1ffb654a41fed953907fb655241064b018ee071981bec843952b0419350dc84380403680e006ce419bf738062d419e50a22bc466074f419ed06aec1d2f062dc1af1062b41a6f2bb1a2076804b41a71069dc406db41aeb2ba00a763404ad01c2c075c8193c068f818de848062c01d01baa072e9cee18a8107406a8cbf41c7f230068e48c403650a70bd06cd819bc735067a81ab8074b1cd81c20069b0ae0015081c117e075f04a44a8b0639508c02550141568504062b0032e9d4106b848cee9364ac1276064e8b881ba82ad00d802882e01b31066ddcc01a67 (cond (Nat.blt j 26) 0x41aba077c0bb0193e77c061edcec1caa0fe16f061e44bc1ae0063e0be5de01aee16b071d85a693614a81716001cf6073c01aae2ff7ab060941ae600ba6460419390738c193b060e402994d810019632ef06c065dc1aa1077ac207294cac1abb064e5dcd2a81ae940598bd0006588bb8906dc8196006ea0197606b065077a01aa0072c01abcbac754a041bb100cb757041a76241968069d081818767f5060d9fdc19340667fe060cd0b54c92b041afb4002e9518173672ebb71681736c54d92b0403ee064ecb9f7210ca41ba6c84b041ba12e606af41b69064dc1b7f065b4189c06ea41a6fbac984a041a6c7e9008543206eb61528100c8540076550ca4106f0639018e2dc8f95b07b63e56c14581818250eba76806ebf66281baed84a04d843d92b04036ebb61e81071a03ae98e010feba6806dd324ac1a6c743a043add0e01ebfdc7a07aff65e81c74d92b07f64842410019b47b97e32abba7c54b0407b2070d002a15101001da636a06c981d7e064881b3c063e01da4068f01c6c069e1eed9c5300ba84405d99d8c02dd5101069d01a64072e81cac0c1b2c063e9ef419ba066b92bb7248424100eb41b68068c81b20075d018fc06cd01b36068e01c68068a8c84e889b7dc85a0523d3359b8197173701e3ab068e81c7e068d81c66064b11a80254c841075fcd8c1aff075dc18fb06cd418f1 0x41b2a066a01ab83af1640dc753804031d94415f306b901cf4061adaa8f06fb9ea94cc1e2e3f206eb81e26066a81be4066808061b437150e010b87e600c5425042e04edbd819fc065d802a148c10748dbd98e148681a63c92b042e98c601010c81d2b06adc1ba5077e419a106ee4fac1ba7077fc19a306ef419a706abc18b50b977d072c69f7152815306f20da843804196f33a7b70eda76804042e065ec1aab3a277f078841ab9073a41af50a47e406fa4280193f0a30aa07e0af065b5bb42d9de4eb2eb715281010b01d25078841ab106dfc1df3065ec1bb5065c41dff06adc1ce706bcc1979066841d6f06efc1ba906e94c941977441be124eecdd81e2b066d4021d0cc108196c15e90186e321062b81942cd3c01829063064a0192607e06606777606c010a8f8c1b7f077dc197b06ed41aab060e01835067068d41a2906ccc1f5dbd4a69b210e816eac84d92b045c83c00427066c01dfa06ac81ce206bb8197c065a002e9d141061a5cc818a90600ae17406090192300dc8530419c18400b74240ba6208049370067d01cfc077e0ef01b78077c0197406eb8196a065e01aa406b881ab85ab06bd8182f00a8646043b6992010eba64805ac94b42a10c2011696ab060ebb6548241121061f018fba6d852a05f6400af3fc0062105041b7806598da019ec06dd01964065a0bd01d3e065c01aa6)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x106bccfa9b9c1b04b819eb06cd418f96ff0c1a25067e41d275fd141cf77376fe1019b51875723ef290c5482c1211fc7011d01af13e8067a41d6d063ddbf50b41be90798419e506ffc4b10243c018e516646906785b941a81aff7f5066dc1c297e556e281cbb06be41be7078ec19e306fec1b330670fc0fb5ab3f2073cd69c18d5cc032109410749001d90d817336fa47c066c6ea324ac163a852a058ea0868156b821c90b0419484201011b019b906ba4f81af41881af77ed066bc1c217bd566075941e6142506f841e39066f41bf7066cdcc01b3f7fc06bc41bbd0fa078fc1d2706ccc19e106bbc1e2d0729419a77750f53b10709c1b31065f41d770be4b95ae063bd4c5b6f110197b146011ac1d64079810901be0078e019bc06fd819b272f06cf819b806ba0efdaf01841c207bc565078f81afa074f81b3a1744937fb06bc01bbc0f906bd81d2606cc81aee625067d06078b019a67740f43b072c070981b30065f01d760bd4b85adca54329054bd9062c7f2484241065e3b6bf26c10eda8680400f946606b8cee83f8ffc1bbb078cc19b706fc4032a11c1074f81bfa067b9807380032908c100c8427041841a2a078e019aa06bb81cfe4380bf164a64c92b041d908201075b07fedc52907fb7152413bd00dc8540403214841854c52b043904fdbede88197b29bf08010ec1e2e06ba81d2e 0x15790a90e80e90ef1f3077a83d7b1fe56c11ec0ec76480400708c19f30709c19f5071dc3079f41b39075f41b790b20b50019f606da01e7c07789d57d06ea9d8d7841b7a06388e8c013b079f41b2d06fec1e6f067dc1c31067b43071d41c25070841f419f3067c41db3141b6d06e9c18e2060e95f0183d0b843080401394a6075fc1e7b43f06fec1e73067dc1c31067b43f81b2b06fe41e6d067cc1b2306cc41b653fa6f713e07c241d350a506dac021908417660765b20a7069c0ebc294714dd819e83f77f60649429d88201062f81ca706e8c01d9098106dd81a2457736e12b4213b53af16812d74dc52a0419bd1a6477004d12841cb606c901b60070d81fcfadea9cb51d85cd5e55d4690694ffe9b714a81014cdcc019e23e9004c51f90dc1bf3079ac19ef070a41afb3f2136681d77079cc19e50f606ca41d397ff067841c33501ce50609d34730fa254ec1c41cf917f09cfd5f4187d06ab41a634a8075ac48c4897b5bd4047d075d81b287fe067801c3243606fc81e6a214e81c01e70074e01b640d754380510f806cac1d6f06dac19e906be4fc1fb5fd04d0ce81b2106fbc1e63067ac1c2300dba810419ba00ba84504e903a1ce7fb210a410fad7ec85a041861a7dc85a046941a54e804762c3c85a11ac1b217f7066e4c072f41d6f079ad0bc1beb0798c19e70708419bd73a06da419e3) (cond (Nat.blt j 30) 0x1edfca7a046b835f5181d7062b06874dc92a046cc7b12f404e707af12801c3c07ad01a38071c81a2e061dc1b6c070e05d458c1fc19f60a00a1013981ca5085881f819f907f0b80075f1075b2df721281005d938dc07ae11f01c3807ac01a34071b81a2a13b07b981b68070d81eaa068c81c6c068a01eb606db81d7e06ea81a3006d981873078981cb0071d81c60070f0ef01a2e068b02d41801ab4441de0472061803dc1ee206ea01a7200c9846041bb3077b41d71075bee9b252c106ff180bb5bb063b018ef0fe0ba7218041be906afc1825133a74c92b041d66131169f214a8106b9e9f614a812311e0143e43e03f41964b7ed84a047012ec1ca206d981d76072a04b818ed070d01a24474070c01ea8068b01c6606cf0186b7a70868c32250f5063c018ef001a273b3071a41c6d068bc7198943ac193d063b804b91a1124b7ed95a07aebf66c10feb76804006d801d70068ab21764ac10e65ff7fa064dc01664b3070c019fe401aa406ec81c2c067f01cb446c070a01ea0068901ea606d881da606e881b3406dc81b6877a062fc29d906010619418bc067cca245064c9cf9bc819f506f8c2cdae07b47f02e9042011651f1a4c761a0579c1aaf063f45e31d764ac1005852b81d290709c19f70eb7648041c2a067e018b9281a7e067e8e981cae068881ea006eb8884192b1b0066a81879 (cond (Nat.blt j 31) 0x1078c818f707be81bb6077e81bf6062dc2901be0071e06d41a7406ef82801941a6a47b072f18061e01ce2061fd884193506206c9801b952606eec1e2306fac1db5067d418f60a306efc1c7907bb41a7507be418f7077841bed069ec1bbd079b41cbd071a41e6b47a0f808a066a419690b0068e469c6880525072b01cae068cae1724ac11a0006d948c1e6a079a03d41c66072e81f2406ee01e2006fd01be8076c819f2063cc2801bbc071d81eea069c81caa063d01dbe07bd81af45ad1cc8c1a3000d8751053dc322522641283b5fe56c1076a879828001b3520067bc18f1076ec18f007d06ee41c7307b9c1a6f072a41bb70718d1d037214a0100cb857041ca506f8c1dad072d56a29ae15281068a85e44b13c81a6a5fb079901e620ef072801bb2077e81aac738521a041b2546d0eda618046a6dc54a0403b71541477fed5429046816ca9f550e8106af01966116b4006eac1df306eec19e50639c1db1061851cc1abba7b543a0429d8c6010658d6a804f31f61f74710bd0e3001b7d076b55f12ac1c6707afc1a63071f41c753e306bca84329044072b002e9d80176ba84a041876068b804ee071c4c069f41b7d077840214c9410660085430045d11a81b6946007bb5d0e14ac15e507af81bba0618c1b76076995d52901c6007ae01a3c071d8187b06dc01c3c179181a36061cb2a3e56c1 0x1068ac1a273e207ac401f656306ff81b20985a43b041e2936d6ef56153f97dc43a054d50c7082c1007c94fc1cfe068b82f0192f070f81bf607cd01f3206ff81bee06ab01e32070b97065ac19790bd2aa0c1f4032e9dc1069fd2c81aa77af062bc18f1075841cf30b606afc5981aa11e6070bc1c31066f92f10a51c11a888c7a02f41a79262533007c14f55065dd2068b0192d06aa82e81bf4070f01ca04b17ae081e76631070b8ab001ef53c068ac192c06aa42e41bf3071fd2c1eb540ba065d9106fec1f3106cb42070b41c2f4324277e823f4ba46e4682211e60bb069dc9814c401ee53b068a8192b06fa81e2e341bc1aa80b806fc81c7e4af7ac07581307cc01bf4072b81f2206aa81ce406a801ce207cb81b2c078d81e3206bf292e18e8144ce81a67654bc6d8323d23e4b869db714a811e3007ad4e01a27064a01aa50b506fbd2b1ea41eec40b3118829cd06f9c1e2b0608dd21486814220a7410804029d0481863c92b043b6906017ae532c90b07e54c8241a4dc53a052b801e252f067f818ff069f02b01be6071c928de801d341dfd81ee30da764804036a1d0143712d0659c029d910106f941c7f07bcc1a7b06eec1dff06a841beb066a88066b1ee01a65a6dc85a0508469c1bfc7a50788a92e14e81001bee078d03080183006e949c1f2806ef01e2406fe019f6063e01bec076d818a8))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1296981b213c1f2807ce802e5d481081eac3ec7355ea008fd6b01c2307ddc85a406bfc1ef707abc1d7d95a620a04032989410778c1cef070dc1e7707c91cf818a77a107b8c1ea54384620e8754805d2e58e8157f954a21b041a3c43aa21c20b055e80238071804069a81d7a0c18802e1d48107cd8023606ff01cec3f1069c01cf4069901c3e0b76208041a67076bc1bf907bb41a6d061ec1dbb075cc1f2a061cce8dcd90f81e7d3a5070cc02e1d081001bf707bac1de90709c1e310718c1d7106fe41ce9061c569c01950cc152e4bf069b01cf0081a6a06981c061e0e80023157e070941e2f06fdc1ce706fd41d6f07ba41de75a54be069ac1cef381c613c1ce307da41f263a4a64ca2b052f8e94e915d41f6e4bf574edfca5a04e941aef53a068cd598b116953a20b05300ca203055b94e914ff008b15e41a3442a06fc01cbe070d01ef3975a43b054dd882815730ed530805453dc61a041baa5e800c621104e9ffb708641008955c81bf90076432041e2206fa81cba06fa01d6207af01dba5784b1068f81ce2072d92c92cc1a2853b068b0de55a10881ef937707d894bc1f3c56906b915c81c340864318042190c20106ff01ee900a64300690f042c1a43c20b055bcca95815da98f706c152b3ff4f0375b96dc2b04dd54e588281953a21b0421d4c201feda21906a5d4c64106de958d5840 0x1074c81c7a07ae81ef0076f818d8d51481c66074d937a7501de65519c1aa8074d01ca800db983041ab907cd55591f50c18fdd3f746e660009f81c6207cd81e3407d941fb60675e306cf8642a06c07ba9dcd8a18e81dbe077d01c72079f0019080c10729402e6108115e8018e30085436051a91fd8f0010840013f21ed63a017989e41db9077bc1c3d07ec4706bac1d2b071cc1eb307cc41ee9076ddc06262e28b460077fc1c3f074bc1ca107d81de818e307b850d51d01ab35bd074dc02e61481069f1f9050b75418051edeed05d882815bf47d974dc3b0402745e107da5d3e707ec81c38071b81eae076c81f2c077e818be46f5b857f070e81d2a43006ab81d3277507be879c1eba07b917601d266cea837654740783ac009cc1c3707eadc5b806ccc1f2b07b8c1db1597077e41d25070e41d29071b41ead07ce81db54c3774062f41ef942f1e606ab41d33074c41fa731edd1e1a3a900ca213041d9d8c05be271070d41d23071ac1eab07ca41ee1076bd4698980318c841fedc32905d070d41d2500cba67041fa677500cb653041db3b64dc3b050cc1a745b106cb01e22074801c2e071d01f3307ae0fe1d850f97db6e98ca415a4cba621906e9b70ac162500b9750065698c281feda6290569d8981f7ab63c20b0403b6a5010749118a616d92c1985b63b050c4ee988c00768c1dbb070941f79) (cond (Nat.blt j 35) 0x418f201999e34da4da979079c058be1007134189e45255706066574390bbbfb724e41a84c93b0435d88201068acaf818bc06eac1e71fed7659057e1d2a54e81063e41b7f063c82ea1060152b062d81c72071c01d9042010ed741805060c828112b12c74dc53a056e4010bb48e00141946c8014bacac001818d4a00141db5004076e0011b06dec018282d0070f47969001c1dbc008458c16900205061e401ca00a9742040181ff30085c1b7c008401cf10080769801c1e3900a075e80281ef900f441ca000e07fc40381ebe00e0e406db40341b6e00c071f402c1ca200a0728c0241cac008072ec01c1fee00607fbc01850bb76a985a040101d6c0030679c00819e500a9d7d01caf072841c6b07b841fbf07cfc1de5074e41ef7078b41a81c17b18f01b6746e06abc506bdc1aad7ea0c40818f17f34a24a55eb017cca981c6a07ef8406bd81cae06f5eb06d981d3807cf81ef6077901a58ed1b41aac7e9547620a042e15020106ab01c81ef077906df018eb079f018f74a2062917a01cba0d7d98e9df9ddc02a35f00719c1d3507cec1ef3077841981b18e11a81fbb5e806d8c19c1c41e29072ac1f6a0778cb07bbd0bdde01b7b62d079ec407584c181aa7063a81a9fb4ebd2fca6219050dd8828107c5e55b84215ea017b4a801c6407ce01e3607d9c1fb80695e506d810b01b81eec77562a63c (cond (Nat.blt j 36) 0x41d36068a01f7e06c90006c07007f6a00780ac06efcc141f31074d41c2f07df4ca06dc6e042fc921c90b041bba071f83b5d8601001bc1a41b41942a41b01b81bbc074c81f7a1ad1af078e01d6e070b09065a5ea46b06e9d89efc006906806e341d01b0e67c07b06eec8064baa17242c107580021908c1141d6d070f41f75101a2d065881a2e072d5906142c100c92050418f406590588decdf17d86bc5806c0c8800640621c28c19c1a41c99dc1bc192906f80c80e901ea62f307fa958ddd818ee641caa072a1a6dc166167757d400620610a267606678706e074ec1bb50819f35bb7fd2ff3752f206588d84de4de8d8800620a10601dd67506d0650649c1fae07e801d68074e819f2076430804bf5daea0a81438210a04d906002069323002071840322681ec1819bc19c1d180687db0ee381bb82f8068e01eb2361101fa207de088dfc5dac021884c10669aa0b246c106eb0dbc02ff5c1e19b1a75c501903acbd4ba0b36b623141f693237785e707bf5fcc2064e0cdcdbcdc0ce0006012d6535818d9adc2fe0775c4283a8bd0b9c1f687775e6007643405fc5bed9d16cc1efb22907ac41a336212fb5ec1fa00c8525047ec7f0064bed3074060072416554668069481b439cbc4b9018a51c1a315ff073f4407d8cbfdcdc1d3b0064323041e7c063e4de48d01ba65716302350818f37a533c5e0 0x10020c500334fcc030236e003bc2d1b8c2ecf0be06ff81aac33f064f405069106e20ba0e0069b02079f41bf306f9ccf81af4003b42b0c2c2e43882b506e14c2c82fc1da607fb0da9dad50e811f276ba43a05ad0cecbbb2ebe62c126e43a821a07b7f2d68126f0ed54380553720a8101ae42e470aa182dc282c5e532efc85429040202882bc70a30e32aa00707e0a61e600707d1ea00607c2eb0050aa7200040bd06ad000c2b9db80081faf01abc2c41e82982ec29c28476a407ba019b83386c1e6a06f80c846081d644c1fac1e907681dd1fc400ba07b0a60790b06ae0ad07e0a07c519a8c19b768196006fa435d906013375ad0779079435d042011e3fca8529045d4eb800b60a26aa0750ac16c702c82bc267f066cd6333068c8a06ca01a3c0678c1ebd06f8400b50a96a90a10a40ae0a20b16c5aca068c49181fe207e901b270658819e20c1923fc8532904c916d01be3332002cc1e01a7006788cc569c1eba07fe8036dd0c100b7640040585982b01d82981bda901f01c01d42a41c45101f35068b01b27075d4192c064b419292335fd7019ad3763207a02342382370c1d77064c15bcde45c4192f0a8631804016407707006a07ccd7ac182926173307ba5ab08d001630a9))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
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
