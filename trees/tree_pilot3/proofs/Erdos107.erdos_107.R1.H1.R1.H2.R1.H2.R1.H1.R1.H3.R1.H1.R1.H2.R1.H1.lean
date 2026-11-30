import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,true)],[(292,true)],[(1708,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013e0b3210804013c083210804013a07321080401380632108040136053210804013404321080400b000fedb40400c03fb2d01003ac2b003b72c01004ac03f72941004a403b729410049c03b728c100314009e0048c3840372e901004840372e841003fc0372a541001f003b6e101002e40372e101002dc0372e081003dc0372a1c1003d40372a141003cc0372a0c1002bc0372dc81001ec02a61d41001e402a61cc1002a40372d8810028003729801001f8032e98c1001f0032a59c1001e8032a19c1001e0032a1941001d8032a180101700a98650405402a618c1001c00329d9c1001b80329d80101100d97650403c0325d84100d00b97610400a800d87610400a600c87610400a400b87630400a200b87610400a04c0261d941001f910098763040000009f0403b6d58101e00dcb5204007e00dca5704007c00dca5504007a00dca53040100261d5c100000007c1009875504006c008765504006a0087653040340372d08100400ca64404000000df040329908100184021d914101f0087643040000008f040372cc8101a008762304060021d84c101900742120405c0190850101500642120404c01508501011005421004050028c8481012007321204040018c850100e005321204030010c850100000003c1008760304000000cf0401084081004003210204000000bf0400002bc1 0x47c661884241008cc3fb72e01007c83fb6e201008bc3b72e201007b83b6e6201008ac372e6201007a83fb6de010089c3b72de01007983b6e1e01007903fb6da01008843b72da01007e03fb29a01004f03fae9a01006f03b6dda01006e83fb6d601007dc3b72d601006d83b6e1601007cc372e1601006c83b6dd601006c03b6d9601006b83fb6d201007ac3b72d201006a83b6e12010079c372e1201006983b6dd201006903b6d9201006e83b299201003f83ae99201003f02e995201005f03fb6ce01006e43b72ce01006dc372e0e01005d83b6d8e01006b03b298e01003c03ae98e01003b82e990e01005b83b6d8601005b03b6d0601003a02e990601003982e9886010078c2e908601007842e508601006fc2a508601006f42e108601006ec2a108601006e42dd08601006dc29d08601006d421d08601006cc2d908601006c421908601006bc1d908601006b42d508601006ac25508601006a4215086010069c1d5086010069419508601006a0328c8601006982e4c8601006902e0c8601006882a0c8601006802dcc8601005f821cc8601005f02d8c8601005e8218c8601005e01d8c8601005d82d4c8601005d01d4c8601005c8194c8601005c02d0c8601005b8210c8601005b01d0c8601005a8190c8601005a0150c8601001882e98c201004fc1d084201004f419084201004ec15084201) (cond (Nat.blt j 3) 0x403a0333f98764904037e331e98764904037c32fd98764904037a32da98764904032bd987549040329a9875490402f5a9865490403723259876549040377fedca3904036e321e98763904036c2ffa98763904026fcba95390402fba9875390403662f998765390402f7a9874390402e3a9864390403602f398764390402f198754390402bd9865439040361fedca2904033ffdca92904033dedca9290403342e7a987629040237cba9529040337dca85290402e1a98752904032c2bf9876529040331edca42904022dcba94290402b9a9874290402a5a9864290403222b598764290402b39875429040325edca329040221cba83290402ade9873290402aba987329040277a9863290402f42a798763290402f9dca53290402a398753290402f5dca432904027f987432904026b98643290402effedca190402ededca9190402e4277a9876190402e227598765190402e0273987631904027198743190402e3edca2190401bfcba921904026ba987219040237a98621904026798752190402b9fedca090402b7edca9090402ae261a9876090401b1cba95090402aa23d987650904023ba987409040239a9873090402a423798763090402a9fdca2090402a7edca2090401ffa98620904022f987520904022d98732090401f9a9861090401f798641090401f59863109040279dca2109040 (cond (Nat.blt j 4) 0x6d3298e810119661e98ec1012c21da94ec10118661e90ec1012b10fe1da54ec1010f61d254ec1012a10ee1da50ec1010e61e590e81010de1e550e8101289da150e810129f29764ac100e86e9764ac10128f29364ac100dfeea728ac100df6ea714ac1010d253298a81010ca13298a81010c153298a81010bacf298a810108661e98ac1011b0ffe1da54ac100ff61d254ac100fa619254ac100fe61ce54ac100f9618e54ac1010814f29868100fce61e886c10119a628c868100ef618a546c1010e8fb61da486c100fae1d2486c100ede192486c100f9e1ce486c100ece18e486c100f8e1e58868100f861e548681010bcefe1e508681010b616508681010add6508681010a5ce508681010b0ede1e4c8681010a9d24c868101081da14868101084ff9da10868100ffdce10868100ff58e10868101081d20c868100ff9920c868100fdd4dd0868100fe951cc868100fe10d4c868100dbe18e542c100db618a542c100dae186482c100fbffb72a64100da7b725da4100f93fb61da4100f8bb721da4100f83faa1da4100efbf6a1da4100ef0dbffa61da4100ee8db7ea61da4100ee0dafaa61da4100ed8da76a61da4100eeff72a564100ee7b72a564100ec3b21d964100ebb721d964100eb36a1d964100ea8cf7e61d964100ea0cefa61d964100e98ce7661d964100eaffb72924100ea7b72a5241 0x1138b4c653a044b6d31d8e81b4c863a07b654ca41dc6e95b058ea48681c76d95b05db2a1681e95210907b64842410fdc74807aa14ca41638521a0721764ac174c853a040073000007f042c4032ea4411fe016d7b73faac1016cf72bfa6c1016c772be62c10019fb7f26281016b772ba62c1015a6a372de8101497a5fe9ac10148f25fe9ac1015f94c661fe9ac1015f321fb5ac1013f765fa9ac1013ef25fa9ac1015db61fa9ac1015d321fa9ac1015c949661fa9ac1013cf25f69ac1015bb21f69ac1015b2e1f69ac1015a93f661f69ac1015a21f725a81014913a48b97ca6b040522564b87ca6b0405205624f5987ca6b0400cbe4008be8046253e4f1987ba6b04053c4ef987a76b040561dcae95b04043bba9dc5b04053dca8d95b040534876d95b040532876ca5b040435ba9c95b040433ba8c95b040431ba7c95b04052a876c95b0404e6b9ca65a0404e4b8ca65a0404e297ca65a0404e087ca65a040520876a95b0404b1987a65b0404fc4af876985b040521ca7d54b0403fdba7c94b0403fbba9c54b0404b2b9ca64a0404b0b8ca64a0404aeb7ca64a0404ac97ca64a0404aa87ca64a0404a8b5ca64a0404a685ca64a040479987a94b0404e4876a94b040475987a64b040473987a54b0404be471876954b0403e1ba8c53b040478b8ca63a040476b7ca63a040474b5ca63a040472))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1ec6543904cb46f6d325ce811720fdc658042e1d060100a632507a98c824143b718ca4154010c8101b54c63b0551d886810b5410804010c4001417320a06a5cc424136a0b8731804012332e000005f04fd55bc3f50b57a3a990ca4100a6545045f45d45844dc2e1d0e014b40b875480550dd8ac10b54318042e550e01437621a0655298ac1ea621090400f40f74e606b3e85363f256c3f857242e5ee5700fea8780400000fc1000004f041b428d7a4c9caaca8c2901c02b41b8bf4ac4a8432a1ce010ca8748041b51d4032e1841edc942905930cb592a54a8106406506600b7642042dd906010b76438052cc02e19181643a92b04ebd1bd3f41a1dedc8429041a5306f00c8640041c993214e8128b648521a041b404a23e053a3e65603b64ea478474166b76c94b0402d9510100954250596adb2a1681ea8542906db215281edc852907723a56c1064e95420905ce148681316420a042dcc4201002d4ea56b53dd126749326f0712eb30ecd4b50856e96cd0b449c3f7192014601ac30d391f8df0a32c32a0ca8648042dd0c2010b7431806a1ba56c1436521a0594bb436210a06cf218a81ea862190400ae0ab3a952337f0fdc98807b7254a41b76c95b0402dd8d014710b76318055f93a003b2a1c12370fdc87807b72196415562af23d7d1d4ae40194c80127e3bc57c0074322052dc2d0c8201 0x460643208056ccededd324ec10eb0b7410805058c828100ffc0190c8c1e9543290401d90d0123201284c4a35fd1ab4bb6764f96b20ba13e0bc3bb2d78d6e56dd6cc1d88420127eb3c762a04f9c029884c10af430068b54ca2b05d0f28ac11343c1b42ac2b81a42bc1842d50c201221437210a043f72160142f325b3c872a04047700edc97042bc4cc2c4cb195743ee3b062e0a44785f21a04bc67c396915f2a5950e4122f1241250fe9658041d80298c8c100ec96704f88406306e0aa0a47c1801e6a6150e410b8541804017b0f24715eb17946f2b71fa9ac1dc8ea6b043f71d6010f5754ca3b061f25968107c005d41dccf54ac019509c12fe0fea95804a5ff0ea4715eb467408dc9ea6b069948424114e94cf42dd4860152eb7c965a06a5950a41001bc3fa99601a65432904bd403faa50113a30cc9480ea17d91816e85a11e18cd22ee3fa9a810b85438047a98542906a590ca414feb5c964a04032c4fa3a243a5b416247262d4380650076430042e190e014ba067ea6420904df462402e1d50124728ab83fa61601282e14c6012ea614ca4153101e1a0328ea65429053e404305aa1384385b246862342e0fb8758042e1d4e01b8fdc6a04a97b7190a41b7c643a06d7190e814fe0b5310804decc5d0828148013133f5ab4d0942a0ab509d6844bd0fd7e91ad8ad4cd4bd4afa9950e41) (cond (Nat.blt j 8) 0x10b87218061f258a8134b0096521043b2a59082411a80ef103ec735cf1082810b873080406b912f1210f700c9650043d02fcfe01d508201008a93f8684e99a6e667e1a706e1bb1393f25e030a83fa990a410b00fdc738040325cc816b3494959fd18d6cc2dadf2592810e162c6a00625f84fc6762240fe0f100c6430061f190e810fdc4380448f713a8ac1973a21b07fa884241007fca0fdc84804032610814f167117a0611ae12ca984329050a99d8c6b81733784f266c1fa00b87440448168c2e10c601a97432904b9c48c0325d081fea62190468c1f801f6497a05b53b19987d13d19b94c1bc13a97e17d97d17c0a905e7fa98ca410776a51e50a407c4391b1b4c963a046801f6dd328ec10096323041f15f9a203f721a0116e07700ca870061d324ec11a00b87408043f401d500810ef679a96540904036b00c874205098a88b883e773aa6281fea952904ff8031d94c117019db2a568116518fc85b04b47133123007a47a13a598d7f43fae62014b84323ba3b827a5b20f31a01763e0175205dc03aea4415bb24580fbc03faa541125fe953290614ea4ac11272401bf1364bd6374e363d4b34d0b4ed4ecc9d57c56b43b83bc5efb7254e413ba16f57e00ca8720432a1c6010ee1355b400b6534043a44e0be40254c9410fdedc9329045983f6db214e812780fe0ffe95320904585d2148681 (cond (Nat.blt j 9) 0x12a657a12557c6f62a45a46fe5b476f1fd0e80e26780b1073069067308904bbb7218a41edc861907b721824106e77b00fea65042b9ea9eb1f88be8bd06c7f990ca4132d63962d1a342b4bd16600e65450469469b727996c11a60f91a70c9543804c34efea610907fa98824116a37c1a7690009ec2987c81a1e713cc2dd9b55e5bcd5bd300c86420589879c01d0c8413851a80b14af43322a0b82351aa1ab3751e54efdcea87a047a01c47a9cf194a81fe95219047f005736ed4ed3588568dcf8b56b6e52735e177a5691775294f34a33ff4e14b1179b5c863a045e4ae05e85ec3b85f10dd84281437620a050c5d82c153b53513f43c861a054f2186811e306d359ef73a99281dcea95a045b8026c26f07757a7351e364f35392d72192816230054321055a1b8adf2192815f500c8644054f9ae14f3fa990e411a12374731fa1f91761694754a343500c874006e32196811f10ec53c762a043f714e01dcea65a0773a616810f70fb0fa014d16e0a2c32190e0100984b5626bc5325f45f04264222e216d16e0761fa1f07345fe17f07d1f14a01a1fe95429051a6db1d5281dc7e95b0468a152a4ac10fdc76805db215281014d5abd4ad1dd1d4cc45bc5986bc6c00edc8649042f57a4d008d1f1ab52a6a42325326ac5286a80641b16f00781e51631366e03fc5ea4720e158aa91c0c7605e00e30bb 0x48b84ac4a613258e81725ed963290469868ae36596811a61ac1fc227003725d201127974a21b05cd1be03fed3724e817d0f405f276c2fa5f01ab1a784c962a06e32596812201e30b85308046f14dd88281537621a04025880c1067edc920905cadbfe15324ac11fb1ad00bd9ebde8dde4a95fad3bca90a99bac490894aa5d3ab1337805e87622f05f076a00b76440402e1d0814ee3a81ff4ec2696e8ec953290402f10a82b80695e473e2ec5ec7665e26ec1f3228a643209053dca809fc7f07bdde5d9d4a569c6a1bcd9e43a05f1c0dc9718043725ce01b7dc94a0510b87108043721c601007410005c64c8281ec941090460e6975a21b0590e886c10b87518052b8c881d50c6011770324fa8ac11c3724c601b7dc93a04fe40250c401227a6431090403f03bcc94ea2b042e802b82bb77476873e1535b67305ac32a6641079c9a9ec13b92d09a49adac03a47a89b83fb21e013afc86e95b043d8184db88a089802b55b372d3276615e377e32d0fec988056a9c90ac97b9eb96a06d9d81cb93892a93c06e1a986e4be0bc06ea5d6992c1146e9ba5ab4d842fc9f44ec3725d60120584a802fc7009632504caea58842411351ab00acc6c46ccbcdcad0c52f54b558d99c4a46dc02d50d0116771d785a0ca05f02e614e010fec85804327a1340dc875804038f853a61b04de773aa16810dc5438040)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10ea0660ed0f013500de1c855dd9a4a90a94c9c186d5ab52f3bb326006543204c9ccc0a997c0ca91b085ec5ea985432905b2e12e30ca854807faa196412e30fa852a91b043ec371d0e012b674c852a0403700618d5a5d956fd984bfcc815e549cca4bf89fda9c18677a376b767425286b44ccc2f61aeb4c853a04acd4b4dc83a052dd1df20fa4ac138036c56b6ff0e46677e16a30618d8f448c029909413383243c9dcbe8183e5642f92fb7601ad27a7b25fa5744f82fe5ba4a62a264a953a07f724ca4177c7647600781a61b3621a90b06d31d4e812bd12a36c27b0b7621804371d920176ca52a0592a48681641a90b04ba1486a42c1fe92109046ac5f86a3617a4ac1b4d853a04053c6f06307aa3386387b26680608d9d0183462e7b456853057872c0dc8648043bc3c569773fa62816f06e42bcb7c863a055cdcc5c848f04ffe990ca415a02f6236dce974a0445f95e1317620a048f82d0c4201019b0182c52872457e2b672c6287a22345200ee33062654c862a050f218a810dc43180421e80a91e90ef014f08c29950c641234371233014e9ce0684a816e0032b52d0780a65ff1aa62177b3296650740e50f62f579a6b700b874605ac9823922c7b67a45385660065437047f83721d2012f60fec848041f0032614811c6d4c0c1ddce87aaa594ca412803241284fa6f65327b0226774322 0x46a418ba1c03b254413e933233ab7ca54a04a2e953a4ac147f0a333a4ef0018243e16b23703715ea060a1590de8dbc32a1ca015ad77d062d4032ea0c17bc6ba060d1b80183a0087421052ccccccd0bcd7ed0fdf8ddb45fedb2a12812fb3e232ba84e92b04bf2db2952810ba8638041ec5f950ea4ac14e647633100ed4ee04884c1acc182d6a97832e4367062b57ad5bcd98da0dc4b8cb9d784dac262d2ef62b3234273253267613274ad16000edced1aa1fd9d12108b8cd94b88cc04bcd98d9cda95b8dc0b996c1eb16d9ac8182c7b20e246c0680e62eb32d00ecc4b9aa418233b16a76ed2b5060fd7856a54f5e94e5ff0dc981804f392d97d8c7e87b47b07ae7ac654ca3b048d48c56be61298ec1b4d863a04372596012a4ec963290422722b92b326e2a823200dd8ed8fea6a043e83f61d201754963b061f7196812ae00e9c4894c773faa6810dc985804372612017fe060c0a999e9fd1a89ac88fc6a43725920100ec96507b190ca4100c65450472a323536adcfea6a048d43bad7719281b7dc65a042dd50e01734a97542904027c3783ea27e985a64b04680ed48c81b0037837c0e50f366e7e83766767f06a606185ac8187266c06e0fec8680403b721c139bd0fb8fa1cb822787f262a5f45a456c3f656427a4f876827b1323ba5e227c2fa12377027d1f027e22f12412512623063a264) (cond (Nat.blt j 13) 0x132f0fb873804fe0af482e6164165248b85d88bc042d0797a517a723061f50adc85cad533c32f062e418a75f55b76694af006543305f88b8c18327b800a64230488d9a598cfd47b47d87510dc9ea5b07b2550a41c9ea65a044f84fd39a995082411fa327739420a048985b889c04255ed7bb6632e477d1fd060ad08df8df857c6e17292c12ec1632ed17ab8fec6a055c4fc4b985e03fa17190e81ec6420907193a8ac1517420a048802e144201985a21b0406fa061d1bc0abc01d508c10a0b7dc95a04ab0aa403fc6ed57f3b50657f96f7061c5bf418773ab063c57a4ea8eb1ee48f5d0618d89458d032711e95f4f137137233163947d06085eac6f4180ce8591084633c0621e0064fea542904cf52e3723a96c13721c8527302ec03f63f96ea57c3b23a723a160063b1799ed98e0ea0ea5699889aa01860063b8189db9fd858c5c5bd0186eb7ca84a052843a92b0521bbb7c854a049dc95429046d8dac4f4fe8ce448930dc86380437210e016306d50aa42c17f74af0b7630804da58e1082814fdc84e92b042c0046f15e84632000fa8fb5af95c0e98dec8b84d018e05ba7aa62c37c37d57a060d167627ea1371656e806188d7f07761c800ea8530403b215c1106b11b2df25528177dfdc952904bec0060acfa1b8c183d6b956b3a1062ed6d5e9589c02dd5101b7ca85a0403aa15413743755ee (cond (Nat.blt j 14) 0x1076431805dd418ef47d062061fddf418f77ad062dc192b6bb4fb6bd17206294984cf89a94060f4183b66bb75ca4b041ecd986f4d9c7d03fadd601b8fed6a057a8cfcc06432b87c964a04025908c126bfec9429046943a21b06a50c4241278365d64ea2b06d7590e8101da818e44727a2064f61f250e81b5c943a04dc8d80d8404713a90609c3b261601b7ec96a05d964ca2b07259082416f306f071070011b11bdd8818bc46a3daa0197823a6aa32b061c8db8be418f84003fb7181062a5f8ff6990a414620fed98805cf418ab00feca504981d98bed806e06d683b574acb7d965a043b260e010602f6ed964290548402e1cd013643330b831080660e886c1839521a05cc6e5728ac1954ca2b04da00064fcd8c301ccc18ad43b0a90c193e362007643204043b43e0a71a81b6731062ad0e4f3f13ee3ed36a33d0639d9dd00659c8a4408b06034c80043a43d72e0a67b21a71b538fc0fb4fb0da5889fc106726765e4730062a90e1ce1fe1fd989973235a82fd082d47ed6010e4dc5fbc2d451c6010ed0e02906946ccc3ee3eb3ea3676207ee6762f772c7b0399c0dc0ce8d67472e062a10d9cd80326150119fd5fcdfc588d4edc954904bfedf725a815a3ec9642904bde16590e8101ca018a2430064f8881ef81838062b018be3347267302e5007542104900c965404021d49014ed2f4473222 0x10b9721804adadf258e81009752104dd42e058dac94a9b8018a4376062f10a212548681a65320905688de818e206381b8ae1328ec13b80b8410804f8004e40a57b50648defc193947367b47247447d3263f200eca95059c17fbfb24ca4116ddb24ec1437062c3fb254a415b963a952a0418a6566012f9ebd1b018fb55af59d51dca2cc34e3ed066c5adc18b372d07f07146d46e4716e776d066cdfd419b51eb3f2253062e418b5573b4ca83a045dcbe8f2a04e212c179b4ca53a05188be85fc4532a90b04c99e90c9d09a18ea4ac10188178002a0c8c117900a5327045dcbfc5e404b67a746466d46f3e5060fd6ac18f335ad4032a1d010ca764807b69d964100da870043fb61e0107206446046146472a6e406699fe818e4062e8194842017257232383fb3fcd86e95b04ffecf618a81862a91b0404ac77d43a6634653bb060d56841b5f43b43c43f73b6bf066843063ac189c85bfcfdcfe44e4fec8c88d05b04ed2c5d3294a81012a81add77d063ddeac192577b7a50629c76e766f66d66b52b062bc18393b63b77d18cfa10e50e018673ea43a3b8ed954290418f07386b243cb76d95b049b09a52b43b83c0029509410b656433d1673ff3fe3ee3ef5b23ededc921906e1724ac101291fe4195777f063e5dd418373b908ec10ccfe90d018eb6310bc3b601dd1fe018360766b8063881919278))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x41820065b83c03941b10edc8818fe06308ce029819b83e773a06088197c52a060e819f55705682eb4323e52a61323e67681a84313bb3e80d0d09f50d8052f52b7ff065b43bc3901ad0e819a76ad0a542d2237397a97bf066dc1821065ed4a41839067d045b71568d6ad59c18e33a54334303e42b92ba2bb4353e53f927c27f1a72a23ba2ea54c962a04a90052c0a306943842b221060dc19f20618c1a2310500a6435056d802994d4157f0648558418bf790c11a400664357fc065d94901824065f8193c064c0192c751a1976242b014854a1fe419670e90be7fb065d548dd452063a40254c80107e0644334261fc00a653107fa94ca417b63018fc64456653c0b87528046521760b040065914893fdfcdfd4196f4fd0795d92e1ce8100ba64604187f7350ba6ff062cdd42c3ff3aa4213ad0b952180432548601b95ca4b043c42550c6010dc9838048f82e02d804f37eb064e42ec2c174266ed063a4c8c2b41935fda6329053b82b92f9fb019664f43802e1cc8100b97360418b8009532704fcc1b5bd418a93f53a0060b6d365ce81b4d953a05ce548681d9ea65a04dfc04ea3f700754320402e5d581cb7542904028fe5be0fb1f80193a4e83f13a03f052e013953a493f86bf062ec18dbac187f3eb3762b92391e17bd064ac2b4289efc19394e77e7065855e5cccdacbd41a21063e418b372d (cond (Nat.blt j 17) 0x1064a04d049819ae07b568066c84a4df01866067815b8196e76e46506699df819fc0087540050a47ac036614813fd2cded4eaa58c824137c009632706d361ce812bc7b5466469467002a91e5de019e4060f819ac12e1230618019ba568066a81878068cc18b6069bc2848065d81974065c0efd8f1e98f84dd3b698864146e7ef3f056137107d3e1754ca2b04480f8ae371d68152f3e24207f185d974a06cf61ca810fed858054c00066a158c18370619c19e10bdcb643290419818e477a0790a2471067b8ff5ce01934066f04983e019a0066903ec1838066c95801870068ad836e06d3e953a0fa52a3c1920063f818fa72e13f5bab5d974a04ff4a810a89d4da4fc11986f6d772528177c6ae423424064d2d765ce811cf7ff2ad7650e810d9e99d90f8585ea145cc8281014fc2d81830065f84803d46d94ea2b042e50c60133b278014f145d0c28113b67013c060a2e5328ac1943ca2b042e50c201014d01828065d83e03b41d118dca8192606b28d802b819e03ef4360618819fd250e033ac3f07f63e3106c02150c2013ed014d54c81c91850d074360609819740f60eb728064901a4833e0e8065c1d52a0ea4fa29d8019ac066f82b01828066894c0eb10e990e882c17f10f243a0f313676d43633906543b009754705d765d2812a0b8d975a040371d5813e62a73e7106a4ef0052c 0x5cd55b95b53a92f5ea5d8fb73ea6c100dc9840437219601069d3fb71da412337df941a31060c4186706ba52caa5d50641754ca1b06a6150641621ca0b0402e5d50100dc7520436150e014b900d8654052e81a69fa6210907b5fe9ac1edcfa6b0403b5d50154dc62a043b550e010018f4062d8187c06ab41a71067a85b0584489ea83a12dd2a81a347a81518df069901a3eb5c764a049f03b2192010ec964804193d23007a23d4a9003912cdde819767b24a6061e819f45a2062c81a6d062f81a7e061e019ba0669819a2065f9e898c91e50991e9fa15141866060a8029880c1621a20b0505d8828147d47c1129d79405a4078066d83812bd01c8245904d819be776065c818ba069e8197a62e0ab578138065f9df818747ec524067884e4eb10a09e41876067c15f91d52881a2c06689080187e1929801d504815e37b377942a654a21b050bc197442d37f1a5d95ea2b0654f28ac10ac015fc1cc19b10bb4aa2c2e61520100a985506a5484241061b018b2069c9db8196a7e4065c93f019ba13c1316263a44200dc8548044b419b50a256f12f53f0a6062941a60065e4fe5eec8064bde9419f10688c186d0679d5d41875067bc2b6a5d50e4100b875604fe82e14860146f6e42e5973ca2b0617258a812e1421015c4187f068e81973061942c5281d9c1963062ac1a6b065ad7fcfcded6d5328ec1)) (cond (Nat.blt j 19) 0x11205630b974380552be975ca4b0419f30ec9738049643ca0b053c1d77192810ed7518043b5d4e01759621a05d6e50e8120196685b964a041841963066ed8b4186b5340029d8c5ea17857814f5fd819e4061b1ed81d418360d8643807b63e9ac10616261bf0b9643805b9dd6590e81b96ca2b0421d4c601739621a04c5508281087310804062707d62406ba1881df96dd6d94cdeb01aca81fb019ba060c8182c009765705d0b9753804dc49d4193832c974ca2b046d019ad4d90f28ac11ee6bc08531080419eb4ee0ad0b973180406200767775b05af52c7a5064069dcdad9c4db000750818ac06a06f1805fb0745fe7755ae5ad52a7a306227800a984505f8819b02b3943a62b0599c37250e01065f1b9005f75fa5f90707715aa5a95264f97bf066b5291a00c642505fb019e800c63250418234fc7e177d709c8fe81833069bc1a995c19b1066b61771928127734025d51413fb181a3f77100db85504361d0e0100b875004182c06498197cb7dc64a0400670ed8648043b61d60106a9a1f7192817c197b0ed743805d3718a810018579002e5d401336063f56a6df718e815a0066c03b614e010ed8438065cf18ac185b973a0613718a81063cc1969b8dc64a0405e25e161ce55c95c53b9385e9c197546c00c6525053b9dc65a05399d944068ddf9498d417f32c555ffb7f25681016ed6f96dd4 (cond (Nat.blt j 20) 0x17f86316305ad061981a34062f018260e506be1680192e0d875480421d50e01008754405fe54c5ae4df528c21d0c601543621b0439c3b03b82b000f167867b6747f262b62a5a7060802fcbd0186e0629818f606280186457f0be06eb021d4860107c2c6c06c88e0a081814d5684d8912ff003bd9e497f06296285a506188183e068b018b47fe0bd06bc01834061f81e8d87e990824153415f3ab08bec8a0402e3725a8166d06afc2a0067506872e06906a06b06c06d06e019d19c41b350ea66d7eb6246235a07f90b82ed060e41a27061fc187906f0703e006e2e437b071fedc6490488e5f190e8123d07207153e019a99c439d9c1fa18858815f4187c575577063b001d884011a6060e5fd42d018350688c182b061d418fd0e215200974260419f0009542306e771928106b2c19dd50e8006690e266c6657e35fc5fb578061dd5c15ac18377f10b00b10b206c942ccb991b86480325d0015720854318051ba16e5d281b8dc74a041977002f599def97dd7d95cc1872282e1fb02add7725281441b02e0182f060ac19f906af4186b063cd1ac025d0dc100c974504ec0b9d1067f590c18990b282c14c006bac37190e014f975b964a04f065cc197106f63b067a55881879002d58e18fc18641267b65ef5ee56b061a835d886010af0b00609c1ab506b9dfe418eb00fedc50478849650b282c1125 0x10b3063fc1afd0688d8763068c5bec02ea1d816002ea15810ba7638041ac8b54d92b0402e1518106a8053a6f95432904d89daa15281b6da54a05c84190cf0185f01bd85b5a98f00da923041be9064d418ab5ac3780ba5438052e695364ac1b7da85a06dfb69681edaf98b04006fec0190c40106a89dc2550c42416355a498542090406eb1620639401950c0106ba818019e8661620064a019e006f82e1b256c15a66796f9729062dc1aa746a07d62906afdebc036ea4416e46fa5274ad0ba87380402150c017a413557d0ba8438043add8e0163d63cb85ca2b0403ae1d0155bb2e3b65681fed942904f1d8a419ac6280ca863807e5508241a86d94b0481c3b618e012092ec86da54a0401317fe621a84d92b07e54842410eda87807b63e56c1feda90907b6be56c10ef37584da52a040129fed920907fb648641009420305eed7dd7e005eed95420907654842415f45f35f501ab048818b10608d8f18ed6e16ac1b35061c41831068fc3c018e7481a6753c0cbf08f0227e07d76539bb440fe07e3221806a81216ab060898ed8e96dc18300ef324441a665625aa062c195328ac106ccd4e8187563b064dc2a096eb5ab53dfa6542904f983dd4fc3ecf903e2e37196812fe4a607a0669c3b61ce010ed8718061ed50e8187b965a06d53a8ac107806d99ec83e03b83dc06a267b0f8202e5d52010a4))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4fdc036dd541069ddc8c2b01b236b2064cc1fc1e715364ac15370eb543806dfb716816b10feb76805c97aff71681007902f42f90c6482c1853921b04194c420101d9c7801b6f06bf4196906d9c2fc1a677c181fac188dd9b801a736f96a9065ddea41c7706bec0219510100b8655042e188601070e819a67aa0fa064981a76071f819e6078008632104289af5ab935fc3e80a75438040215094177798521090419c7064061a76d95b04036ea041066901c43b69ce0100a873005ce9486810ac7ff06801cf1ce81b6206bc0193c06ce82c924def953697726372150a41b7ec85a05ba99e8196877a068f81cc1aea679063f803b6a541b7ed95a0428bf6550a41da8542907b3f66281676068ef2bb6628101cc41b3906b9c193306cc42a41a3124a7b530d81aa819b34c1c1da4f068dc1ae30709c19734f67776723bf6cb676dc8f95b047c7ed95a06dbb656810ec7638043fad8e016b4ebfdc7a04072a1a30065423041abf007654404192a06ca1eb36550ca4173506cbc1fc1a270edc98804cd59fc19a8201a7806ae1db0ed2db6152813c1c81a2b66a070cda543921b041c3e73c0edc87805ad59941933765101d9cddac8e63a852a049069e2ebb61e8101c89c8c5e41b7c63006ac99858bdac9acc187a068801b6a06ad9e90cbd9e419a200b7632041a7100db655059e1dfed9549041a29 0x41a75c954329043a83b44c82ec1e81ec3fae1a010eb743807aebf66c1b8fd95a06dd324ac1641b7900fba8505ff818340fba768043d007eb26177a77b065881ae07e606ba01c32067f81d26061068d81883a847612f40c1c81bf833c063937254864101fa48fc1c2b778779065801abe7e407491f068d002dd8c012f106b9439dcfad8f14ac1068901c2e071a002e98c81843921b04021d0c4100b7434056ed90e486c10764308050e484281dc52109050e548681067af725482417fc619b63c21b05d8018e900dc2130402a18c81fed21090402ea1941ba9ed2b043aea1e0101ed5ed1ed8196e00ed984043b6152017620eb07a76306fe819e65f9073b802e615810eb85480402e14d0100ba9530402e18c017ed0f706ff4036a15c1da5432904900643210419f6b63c92b058ee14a81dc8521907721482412f8431520b04d07631080418b2001cbf06ea41b3706ccc18253ea07b07ecaed95a04b0eca87804c7ab06aa42ea14e01baed98a04077c06e901b32065f81b7c0f4069f01d01d418200773ab6f559bdc19ea06da818367b407a06a881aac071c819be7e20065436041961634065431804ffedb150e810615e220f060343add86010628372484241fd9210906d5324ac1ebfd98a04600eb85404077477206de81b28065d01b720ea069c81a81adfd81b4e85bac1a7e071a019b4) (cond (Nat.blt j 24) 0x43b61d20100a764004187206eb3fb654a410e7001d26072a018652bb7f47f5066f01b6238196aa9b761a04c0628c032e94c1067f01a7606be0025d94c113c543a91b0418e20eba54805dd50c5942c17ae7a70095213041969064c45dd3e42fc025884c1fed96590403658901001839060e8ac1fa5fa8032a5541061e019b006cdaddb296c106cec5c019f1069ac1d2d06af46a12803fd1f91d83b2952011a006f9848c1a7476576676c064c01aaa06ab1e91e89e9aa1b656c11aa0018352ab7e47e5066b01cff00dc85704186112f00aa418337e27e3071e9d066a8187698543190419eb6c19a1005431305d0d20670e6070d81be00b8773853c92b040060bc182c2a57be061e01bb27bf06699b06c90182a071d818e6009543106db250e8106ff019adb1d8e81b6c953a0403261181c94d52b0403250941062331072d61ea50e816351c1a42b860a30a2d543109041abfb548241064db23b552810ec871804027807191d0677a6064bc1a01a41a81ac1b01b4006085ec1ec41c68068d01c2e372063e98001c627fd074eedb260e81680250c4c100983170457296fc063f93b550d8cac11a100a632705fdad8f28ac166e06bbc1a7d01fe49bc1d347a8066c9ea418620ed9848041c3f065bc037249c1dc94329041af306bac3b7152017f006127e2c1bfa06ea01ba6073cc1876061c2e1b152c1 (cond (Nat.blt j 25) 0x41c75063ec037214c100db853044e1fe15840062d4cac1864061941a2c06ec81cfc00dc95304182a06b9c1ab30608d7842e9d9201060805c81b260eda748041a80062c4c9c1860061841a2806ed01bea076901a7e071b81af0063d0029d954100a87510429d4820100a7542045a41d3c0a85218043b695201536fed8529041d7200dc85105fac1c3806b983fdef81af406084182908006aec1d7b06dac1b3345fdd5cc00629818a72fd060d8183706f0639818b4067f81ba407006ea81bf21bf069801aba075f0906cb07dd3bc5b93b53941c47c01c36070c05cc1ae462c7b57b67bc06e066801afa06bf01cb03f800d952105fc9fc7fb5486417f5436520a041bf6a188641fd9520905fcfb2bf66c1c86ed5b0579c007388187f2f5060b8182f067d818ac17a06eb32d50ca417002e9518106de81981941bb6068d81ab0075c819a2123282e90c601481aed181c6706b9dfd0f066a43a7fb6196411ea00dc86304025480c17fa316520a0558c0061d818772ed060981827067b81b7406006db0187206de81d6a069e06bc5d81ae26e543700b6434041ae94bc7e34be0eb4b0feda929046900061d0ba819790608c1824067ac1b7174032a55c106dd8f16d43b761a0402dd8d81b6c954a0402d90d8100b9018ad0689c0190c4810ca4318041a6b43a952a055e1ee01abe0ba87480402a1d081 0x178a56700dca5107b2be56c126b074d89a03fae1e010e92655650660728c1a63068fee3b55281061d418c3e41b6872a0f54ac10739da001df906db81bfe3c02a1510122243a852a0550f64ac1071fc1da7c84d92b04e081ce206d887cc7ec1c6a1f402db290e81b6c743a06db210e813210f64ac1071f72bb61281064d83b29da010018ef36506af01cac1ac061f8197028192e061fc1a6606fc81de206cb81b2c071f9ac41aa81be16d0ec7438041c3f16d063dc2a150e010ba8548047d07a05b41d7b072dc3ae9da010edc768041931071d429d0c601c74d92b042d800639ccf41ab4072906901876061dc1a3e06f901d2e065a13cc183dba95429041925279060941b23073ac1de606eec18e106fa4dc01a256c5b018f72241ff088946f419a3060f8183d23800cec1a242da2250a0228063b94b0d061c01a3a060f48d01b30066881cb0954320906db2a0e81618320a06a0f64ac10018e0336061bc1aed063fc8a41d2f061c01a3706ef41d27069e41db3076d44b41981ec5341836101ba30a752180418f22dfd01afc065808fed8549048a151e54c197b063bc1836525061a40062f4ccc186c061b41a3406ee81d24281833226076c818c036a18c1074acc063bc87f106be454c19fb442dd84201063b1861482810ba8618040062e0cb81c670619c1868068bc1bad062cc1bb706eec1aa5))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1078b002a148c1063882c06f8a957068effb694a4107b27e06aa848032a18601001932064c0ea419b40c8e81af8060fc19765be061801cf006dc01d382a822b53f065901c30062a418e206e065c8b98187226b070d81ce2078cc1bc1a7227c00b7612042f89f81ca957a23b001930064b8e9c1b6e074d8a981c340738019b206bd8183e073b818700ec064e95d4183d063801b0197022953d065889a81b2a074980254c841fed93290403724cc12e126e00dc943041962228076070a818a3070881928070b09941e2d1afb85c93b06e17252c1265067a018a3062889e6e1764ac12700c1981872273061c49d49b14e49d836950e0100192837e062dc18b8069fc1c2b06d941cb706bd41ce51e5061a81d6f066a54d0193d2230710f42bb0619c1d2d078981b7b0eb27c16a06eb46bc41210da00ca850055b4556f23c00192506498df01b63062d418b6069f41af30738c1d6d0669d4c8193b22106f074ac186526e27027a064c4a803c85a0031509410e806ea87881c22061ec18019642b8072d01e25070a08f49949d4b064d8192e56952f26b1019e223ab7c543a04187c00ca52604186b101bee26f26426c266001922378062c418b2069e41c2506cfc1cb156606bbc1cbf0668dd0658468418610e506e9c1d2726a2760052105041d6852d064d87f01a83b41bfe061dc1bf6063f01df6569 (cond (Nat.blt j 28) 0x41cb6072d07c8aa84a02ea19201069a41be300d95230418bc062ec18be2e3fd95219043a81d77062f83b83b1ad418bf0ef00196c06cc819ee061e4187a063f01d2a2a50a8066b0b2342b60819829c0065ac196906cc41878067b41879074a418fb0a7066ac1ba9075c4b849915e05065f4a94a90a2332b5236071a418e2071841b7fda852090421ed068a139c18e3063887c83d01a76062cc0065a41b2f061d819eb061dc1d27063e429419a90c1b791e92a2208c4acea1764ac12600e31e7001967065941b2d061d01ba5075b4af418750749419e9260574065f498c2c418f70a30669ca80622f2b11bc134070f41c6b066ac1cf7062981e6606eec1b2b062a082345f30095433077150ca4123d1bb072dc4c018a807b26e17123600a7632047981dc1c2007b063c43ad8c201066ac4c81f00065801b28061bc1ba0075a0ae018700748019e423b56f065e08f82b01c382c036a14810846c1f000751e3cb85429040064f0ed47241b7c07590ad01b24061ac186c073f019e023756b065d08e81b38074d01c62066881cee06cf97a802550d41062837214ca41063a42a14c6011e42ab531920b048d4190c4201001afe0619424870019353ae06dd41d3d2ad070ec1ce706bf41864065ec85e3061e819b9061941cf5061dc3cc196100fed93048bd58c196c2320a0123070d018ad063981c81976 0x1a4d852a04ae8c9c007794192c06aae98b646c10019ba077f10c01b81d6d230070942064c41da1065a4196a078a41b6b06db41b7306fb41eaf2231a52f306706acc5d40066d81e7a42f077ec1e2806db96072d81cbc073c81d242e9065a002ea594106da41b6b06dc41beb1773fd064b8f4744b9074dc2221605bc1900077e50b41c2c12406b075a88b402ea1801078f4e06776b073ec3b699201074f88d8185ce85e85c3fb654641fed950904321d0e0106ab41aa506aac19330a873180440d886542c106acc1db9064840269062d81b2267a679010ea58a81a4d962a043b690e010019a7420077e4fbc1b3f1c1ca7064803dde074f41bbd196d81b63064e48801bf5073fd4a4500a864206df2a1a81069fc1bb5407b06fc58c2a550e012224f827322322e073e01ab41ee0019a63fc0668c1de8694941cfb074e41bb90065420041df43ea06cebb73e62c10728418fa5b0b76c85b0403721541072941931064c81b351eb0789c036a19410fba878042ea1c6012b81fea64d92b0699354ac1068e05f52ed81018af06abaea7f56c1fd521090403f017a0e700c9525046f7257b4ac11331ff1f31e016606a8c2d8c4201a63d21b0418be067f4006fa05067901cfe063841a6a0f21b90019713ea1e10778cee403b72541072f87074987a41bbe062a1a8018ea06fa01d3a3a400da867076990ca41)) (cond (Nat.blt j 30) 0x1016f81c370639c18e80779418e90719418ea063ec0473d9853290579e617486c1077b372590a41262063916a7193b4ac13d7d00063dc1bbf068e41db3da65429040067cdbb9691da0c001e36067d419f246b079910e8c064841b7a439074881d60079b81b7606df8307a801d41c20063d040798819f0069c818f6069a818f7068d81a2c068b81daa063e018f9063ec186c063e818ab063f418fc062b01a6c2095a3281dfe061b4b071f1d9c186f066e00078d419f146a0798d0e4b064801b79438074841d3f079b41b7506df43f6a5601079f81cc18f206ef81bfe00dba87041e3f067b42981eaf07a9c02dd948106499ab002e1950100b9656041fc1a6c063c01a64063c41a300769018f2063cc18f50619818a5063dc18a606998036988c1da62109055effb588641077d41864ecfda9a041c7273d0619419ae0019e707aac1e2c460078e50bc1f819791a906ff41ba306dfc1b7d06ded32fa067074d41d230739d2063fc18fd6f7070fd3ac1d69441881ed407b8c1d2f5819fb067e49ac6bdd101abdb3c952a045fda901df27daa4d952a056010f41a2a06fe81c6407ae81ec68819f2101c3a17f1a01361282a6181c72135067e90e9d4a81703290c2010c518a32d2a332f24043a075b41931064c01933436510a0402548541009510307fb64424114ca09f83a1d2a14a81542e9d0e01 (cond (Nat.blt j 31) 0x655368ac1065cc0069a5388d901a3b075a41d7962c072941a6107bd41de100a9647041ca650192707b881c6206ed81a019297a7b8eda6a06e3b71a8134037190c1c64da2b0771908241061feda21907fb68824166300ed867041b625e9663475778664971a20b049b5c971a0403b659410db51080445e337f87d943a053f8193b064a4192a012cc1c34063ed7f41c7606ea018fd076c81ee60649c1801e2e060acf9818fe0d9643807b67e9ac10ed9858040068d92bc3b41dec076b9bbc1c740e864380418f4065b41be13865ec481e75075941d35074b4cc01a335f8071c41e3b14a804063f945418fd063d81ba3ebfda8a0418f7696e1f00ec867058c41841b1885795d00193406ff81a76077c1f012a81de7076a5babfb698a41079c01d28068b97cc1c6c075801bbc00eda940699368ac12ca5b0072b0036884c1a64d21b05006b817a4192c00763100418fa0b95e906add7a818f90ed9838054dd906815418f2001e6c068a01a2c4a10bf076f9a079e81e7847006898188193707ad81ea406ed01bb007198036a60410aa06eac19e546e074dd7582e8036990c100da64507699082415e75a60638df9bfb590a41070fc1e293c18ec00b8752043ae1d601063a418e276006dbc03ae61016220638faff6a6816225a318d0679403b21941109269a43d21b041ab1063f6d721ce81063ac18ea 0x13733ea1a80eb730805d0758c01c19a807ab01ce2066ac2066b16e81aea064f004fe070b46153b01db507bfc1eab0738419aa062b41a77b5c974a041df207ac01cb2071c019ab0659418fe064f418ff85c974a041d2d0edc8580418ff069d8006a841ea7072f418a7066981eab6fe6fd06298193b062a1dd16d4193a071b41962001aa44f9069f01aa3441c2807be819a2069f81a76077c01de0076d01d7807bb002e61081441cf90729cfdd39818a45274a007f941eaf07ab41ea907a95c80210c4201073a01cba3fb389421423a9543290437255201064c81ab606aea0ee54a8177d952ca1b06a5d0c641435210a0421d0c201013bc1a7a069c81d6e3ee07ee41e7c072c821d04201076a47079fc192f077941ea383b972a041bfc4bb073b81ca207bb8197b6fa5627e3974ca1b065cb286c143b063b404ea065cc1ab56ea3ec4e6001a6c069d13a41bf807ba819721276356654396c4069b81a66076901d6807af002e61481071dcf9d2d81fb2079fc1e79079d41cb9064a4fa51bcfb0215042017bd4b93f306ac9b9cfa538c0069b41a694e6069c18069944901e23072ac192c065bd9897bc18fa07be58c01ca9079ccf941d6d368151b0193607cf81c3906ac41e2b6f26673e8063f419200649c18ff06498037258c1076541b280630eb8738058a0196b14eb4193a62962a62b074eca62c)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1067cc1b6e074a9ee41e7a0b720006bb41ae9566181cfb7019f406e072e43b188819f60684653e806afc1dfd071d41f6707de418f506a07a9419f5067dc183e1158019f854da62a07b7ea56815630158fb7e996810b256114006ba15841cf65c19ef069072d019a90668439c1dfe0634603e3077e01f740790668c19ea067b1ecc1aac142c41f6df6592810668c1e73079fc19ef0748c19a1067b3b7e61681067c14f8183754d962a04006b914f41d419e6067a1fe1ebc00000bc100a7650041cf04419e9063072b819a3065ec18210e20e1066add43a3bd06ad01df206ae81f6e065f45e41e78074801f3c0ac065f01e7a061e1f065f818ea4c19e7073f81e6e070c1fc819a5066981eb6b5c973a04b25996dfb652810c1fc281b91d46882c16e20250f68ac166cc94da2b041bf406fd9afc3b65d60157f973da2b04007bcc7ec8fa6b041aac140b7eda6a0723b69a816390ec875807aff7228106a9c006ac81aae52b06ad4d42a3ad076c81de24c1db406aa819b407cf818c196d0096545045a01e67064f81e6f434066dc1fa206bd41ce5065ac19b50659d0b01961065891ac196a0658dfbdfddec7727e9ac1076801e419280a7362132e550a4112e3b716813631b4001ab0066d81b6b66e66a66d66b0149419ae071e83801c38066d403ae55010c1abf68842410640ac1b00018315368ac1 0x4032a54c10eda8380402a60c8107ebc036994c100dc657041ca7078941b2b078b41e3307ddc5e41d631e407b8c02a588810096421041d65201a301ba0708e1ea5928107a89ab01f30642950b046c052a836e32d9314ac100eba64043ad90e0100dadb94c89b881a256e3067d0006c9d5f4a068cc1ab60fd068d01e6efeda659051bc1b65074cc1bf90eda8480402a61081843952b041ab3071e81df806bf81da01b707ad8de41d6e066f81d761b3064981e680649c2e10c201ba9ed5b041a2813fa62d51b07fb544241015d0b081af9077cc1f3b5210ec001afd06bf81afa573067f02aca1ad067f81b3406de83a41b20072881ca6074a01dae0688019bb067fc1a210688c19b37a2061b9dd95841e2a06dc81eb2061b41a22065d018aa0689019e8204c41bee068954e1c86810eda95804efeda76907fb69824156e721a60b055369ca81001af356c071eddbd4e81e61071fc1eff065b81be5075f44a7f6988641065bc4a84801ab8001af107cd95a81f7d0a2066b06a01ea7074bc1cff07dac1ae907206c469078841df73ec5b006b8d7d41e73060072f419f8066e83c03c419b2060c019aa283b6996010c2e819aa77807aa1eec1824062981b419ac063e018419f5601d2c674079f01c3e4419b3066d01ee44130af0b06f400a420305bc9bc4056706f741cba0ed078901f7a07f066a42) (cond (Nat.blt j 35) 0x41b6d5e4222164071069e81afd0a18c1da106bf92981fb5073941e6b441bad252dc1de14354b9206f0aec1ae406a8c187b0778c1ef706aec60718c1abd14182e4b6a86f95b052e7b7ea1e8174da52a055fc006da41b6a5e01601fe06d069d81af906be81ce10799c1fb14a2341ba94b3431106e0adc1ae0069fc1dbf0da8648044076f0187606ad4283e07ef019aa46427fb6a464107acc1f7106ae01ab96bc001b6606d9d6f41a81a7306bd81af7072f84f41fba281ba6066a11891fd2c0bcd0b836a1d201076e436a1ce01078e81b60079901e62075e0283a1f907be0607d981bec07cb01cb6070f9298c8002548141864a92b06e1b656c1c86d95b0419fd063d8af81aad001b6006cfd6d818c1a6c06bbd1e04d8306dfd2a509c1af0072dc1e3d07e9c7d01ef33b6076ada898ea542812fa76f2ac06ad4006cf41b3e5b407e808061069a81aed06bb81cb5078cc1b390798469d1d84d07c81ef13b4077c41d6bfeda959041b64070d1298b0eda638046a0b63a962a0402a590813590e54ac1381d706b8067d5be43c01c2e23c07cf12feba95904de8f390001f7906cdd6b5a0698c1ae606b9c1cae078b01ea21a0069901e7e12d1eb07ba8eb524a0141b76077a83068a81eb4070981bbc07d801efa1a883a962a04006cd56ac1f77601a6106b904ac1a62079f1047e06dd01d62077a01ae5 (cond (Nat.blt j 36) 0x400fe062fc00fe874a53b0400fc74a853a0400fa0748400f52ee001c6a63f003ced9328ac1003c6d9324ac1003bd92a14a81003d1ab800f30648800f22b2003c5cf806b5076d806b46a501acc1db801ac848006b1078a806b0feda6390406aefed95390400e4078c400e5dc854390400e306ad000e2dc754390400e06b8002fc1e30002fbe9950e41002f01aa9002ec1e2e01a801e2f019fcf90067e37f002c5eec00b007984067bfeda329040679fed8329040677fed63290406751bb019d15b80673379019c81ea9019c559806701b7019bcfd400a966e460002a01ee40029c18b7002991f400a547b0029198c00a322600288193f002841ebf002810c4007fda5210904007d534001f14fc007b670001e929c0079069d4006f912fc006f8c183f001be2060fc006f0ec764804006d0fb764804006b0eb764804006932c001bb653d001bb50b9741804006506bb8062f57d018b803fb6541001bb54ee001bb506d94007fddfd8006ec17e0006ecc03ee6101001ff300cba7304006eb4036e58c1001fee1f5001ba80628c00a1acda4006e9819aa013062d40481aba01100a76420403ccf8007f98032e8cc1001fe400cba2304024029908410070689c01c01d9048100c0043102040249e00081f2a005075d40201f6c00707db40181f6e00507dbc0101f7000307e8c00828aa001b6e 0x100db76104283d0a5a41942a82b12e45cc2dcab418ca164411265f7196810a0f828320ed974805d2e54a811346a4482ee12588681514e5886810ed841804a8dbc0199d4ee8ac13d0004f018819790a61cb67f0a8c4007ba828e60ee06fd829a00ec079f150659e58f28ac13c1cf10a0cc2805a5907e13eec9fa6b0571300e30fa0e00a288296c0e60ec9758048ddbc5dfe5f718e811380798092a306fb801360875418043b5d5201975ca3b05d4e58ac175dc63a05d7718a81067ad8cb282c10a9415320a05d258868106cd00281e6d1848c2d828a106f9c2b9d16c0b30a4fc1fe7067d9984282706da84065a528490729c1a34065ac1beb074a41ef912106dd8007bc81be6fa65419043d01d2706ef81be9001e6a0c4802cc287e06f902ada0ea07bc01f760a927253306fa1f881bbd0a60a376f85dc62a04073972701ce0cfc07375f101cd81c7701cd5cc407342a401ccdabc073272d01cc589c0730624001cb86fa001cb8073bc0165b74da3b04016284dc63a04013fb4d963a04013db4da53a04013b065c8013c06ae4013d06cd0013c063e40139b74c53b0401357ed004d01b78004ced321ce81004c41d30004c01aae004bc1c24004b9f9c012db4c953a04012c84c953a040129064bc0128064d8012b654ba3b040071c849a12e5ce810049212e58e810048a12e54e810048212dd4e81))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x43a81e2c0a4a01c2b0699c1b3c3c7fc6f803aea1012a30f82383019f32a0a63d52b044ec4fc1870416520a0418720029be0a6b01fe607d801f281301200a49019fa0a7b910a1b8282a16f1852b10b1074c06ac1c280709c1b381230a2e968d03ca101c38060c84981c2d07a883d85901ba91657bf074901a3885d962a042b41841df27b69a81276135277004b419f70a7ace0a09c1d2d0fd07090ab86a0480c07c9429210a1ac2b81c2534806cd41a600edc848046a403b721014e916a068981c2f0a6e44946d09ac1d7107d841f272fc06ee21f659681185a1ebc1bbd0a4889f41c8186b061a002dd95012790feb748049d57d44bc6142b400f70749c3ae1d20106cb8282a1a3070a829b41201af12133c06fa41d64068a01f222f7a6541090458dea81b428fd2e106198186312c669c95da2b0654f68ac10aa01e981ba90f906f940074841c250f9060074fc1ba8003c028b207be028f40709029ae0fa07aa81f300a5f03f03ac18c3a058458019750b50f3401bf8103e3e98c82411320759420f507806ff01a702b406e99c85eec5a4283f06ffc2b1ebc006c1674c1c26074f81cfe0688828600ad0af0ba25b6f92ac59a001ea706013d0f00a2ec4f82c8293f0e80a3843f803698d41070805fc29c283607bd028f00f80a6a83d8197131e981d86844983b028ae0630696829bc073f01cf4 (cond (Nat.blt j 39) 0x16cf001d361f200da953041fb351d2548681001b01a41fb7006521204292000da625041f3b5ab074c47dc2a58860107cc81f360e00a2e83ec7b42a220fe1f800d9655040365894100fd96305130507400c87440589c28a45fe534076f0283007ea81f72079d818b6078c0321042010a5ac1c77632950b0400620617c1fad381f2f0b90a1dc287d0a2cc1f730a5bc1f3312f874a21b041ea006f8495c036484c11a5073b86844c86e5ad9888287f657e44b6ec85a043ed98b6a14ca410a1ec1cb666201d074907841f2660206af029f84f55f401c1605d2a419fb07e8d3d17cc06da07ca02c828ac0ef0a1c01f6c0a5a01f240c874180449f7254ca41d953209041ce61b71e906eec7dc1bbcda63109041fba0739c059307e842d94860107c882b028a60a9801f660a5881fbc0f20a1a82870073f06e41efe07c982a620aa805dc0294848133da2d521a04032a494100ca325044840329494117100a9527042e80329d5c152f0e500ed525041da41b61ac1a41a6da53209043f6a1e0100fba7405a82ebf662815eb4f80feb64806dbb2968162b4bf071fc1aa606df538038c2f7217b4ac1071e41ba6072a41ba9da86329041ba9002074dc00c29a60021a80029aa1a6141c65073a01f6c07cc86946906b8292e0fb0a1c8282e258d02d41d341b106de81d66075e01fa607fb01f6607b903f81de8 0x40329d001539a76d83b043b71d20122bc75d92b041dfa529002b82b48bc1f7b1250a3fc5882ab907efc29bb0a0d45ac1f77078a41bfa073d55f8a842a6b26312662d0a4a50c94d7b2be62c10fec7480451bc077bd4c5a8c1ded57d227539077dc6f549829d4c601a6d853a071d7a4ac16761ec001c2407aec1e730a6bc00a70a4073ac1f7007dd03f828f8139075b88ac2a6013c22a077f81f720a1c81fec07ed0690aec1eb8079c85d0af029ae072c418c18f8065064072e800a6073a81d6d22907dbcd00da967042a6e0e0081dfc07fa81fb2645c81b000a40a3075ac89da8c3b69860142723600a7617040369d94107fb01b41f6e0f80a2d81fb20a6b81f727224002a1c48143816d07ba50c01a01d2e2321ff1f923107c8428a10708c400da957042c102c03f6a541001f41f6a0f40a3b82aa807eb829aa0a0904e9a95a901d87cbaff69e81074e7f6a0ca416a612b075a0007a079072f81fe540292f0758489c03ea580107d983c028ae07ea829a6072f828f807da82aa400da6550403f698c138c0a9802c89077b82a5486011458de074907bc21f5227701bf9676079070f02871001d41d01f620ec0a2a81fa60a688589d0748c7b829e807f8018428e60aa801ffc1320a2c01eb41ba167099f59f01b87a9a801d3200036549410c0072e55899d889c28ed001fa20a5f84fbf654ca41)) (cond (Nat.blt j 41) 0x10fb8748049f003eea44107f845ac29650a0942a21079bc99071b007ef43f21d20100fc855055d01fe300fa9530403f2544116f0799c6a17841fc1e331f1003b83bc1fbc1660a49028200a7f02960079a88fc0214c9411aa4a523800c5325045ec29ae076d01eec56f0abe86ea1d2a4ac107be42d08e579c8e81d7a16b078bcb909ac688876d5ef6782372468c20a7a41f6d07a9d2d400086327048cc1abd101e2b17a0fca878055872bf6568122c006eddaa14a810a58c985bec00e507ec84f0293607fd829f2076b09a088c58c6f02ae900a5325045ec00e20e30749c1fb013a0a3e0293407fd029f0076a89981e3e0a0b82aee0abc1e7561b00ab1e4075c4aec5e472622740719802dd04812a10e50a38c29730a39428bd075c94f02865078b41c660ba741807e54c82419853209045a46a84f81e28060a12a1789d807f44f4193d86da53a0400bc0bd074841faa1340a3c81fee0a7a97406a82941d6b23623e0a0a02a4292e0aba0286417a0a3e01da427a07cf01efc070f4287a1f8222220076846bc5e42936070ce14f64ac1074d2db6a1681076a04cc443f64a521a041eb117115c86dbb69681071fc2c8b6e4002e01cfc0a08c1b8296d27207acc1fa512f0a4a45b02ae307fa429e50a0fc5d41cfd0a4dc18698f64ac11a5a53d92b0429bd0a4c45b7297a4ac1caed85a05d29486811e9 (cond (Nat.blt j 42) 0x106426d3bf00dc977049a81e70079b11887d40321d5812680a3843215060107f98039f0605cc245802b6826a07ae4286f464072a42a6b079a5952882c1074e01a47ecf8321768ac127d0074c4ec4e8e75c30d13c2418ff0085427052941d3207ab5ecc5b8286b46016b063d02a67079a50ac19b027667d066b45b45b07d000ce0759800c4e97e40147b401441ee0070a7d0020297b0070a69801d40a2d40284c01c7b00912f16000812e071b001c4b41d3a00712e1a50080a8d402cc23a00b2e800a23900a22d00907f980201fe90070a0c801828690050a3b80102ab30030ab900081d39004841d65075981de80a1b0283207fc81fee0a680a902a2e1780a5c8a0b707b0a6d891ee071f4372007e7a20aa0b8081fa00ad0a72331b10a5f1c9400ff12007590907a081f41fed1770a4d428310a8b481ed0e8076b8ac49e49fc286b0acac3981ca37201230739828fb003f83fc1d6307fb05d829340a0c02a2c1c7b039c1dad2b027e21d0a1a83d94860100fa657041dc296e1b1079e02b280aca81847f81ca070af048028fe0a6bbe98c42410a3dc1dac5760a1fc1e67072809ddd7be94c824176a853a046881e631784e377b5fd001d3d081cc1fea0a806c003e01fe516f0a5a46b028290a8941dbf27b07f842b252b9283b21d201089901c029fc1ad065c56c07d08dcde03e400f60f3076f48 0x400c216e0669800c1c01ee900306b2680020632bf002180065505b1806c485a5306306047326b079d47f828eb0c6f81ff11e81e70c87548058f05d400615418c5a9606a6c1a1d491c49a41e731fc0a3a46075ec02d50481075f029fa064c85f87bc7900641a1f4d40616c18d038594c241da3074f852af00da6330419a7da63209041d7627e074809b12a41e611f8b5c874a0428e4075d81d780018458c5910))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1708 : CC8.value h 1708 = h 6 10 12 := CC8.value_turn h 6 10 12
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
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1708]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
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
