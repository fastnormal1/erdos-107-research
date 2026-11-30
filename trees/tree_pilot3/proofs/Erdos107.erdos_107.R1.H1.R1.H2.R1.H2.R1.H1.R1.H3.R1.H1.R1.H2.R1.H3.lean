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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,true)],[(292,false),(1708,false)],[(292,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f403729dc1004ec03729d41002ac03661d41002a403261c410029c02e61c410029402a61d410028c02a61cc10028402a61c41001c00372d881004ac03729941004a4037298c100f00a98650403402a618c100d00a976104007600d876104007400c876104007200b876304007000a876304006e06b009876504006c0690098763040600372d481001940261d5c10018c0261d54100190021d954100188021d94c1003ac03729141003a4037290c101900987470405c0261d141018008764504058021d90c100000023c100dcb320400bc00dca33040300261cd4100d00876370402c021d8d4100900876330400b200dca23040000001f040261c8c100000003c1008762704007f00c432504007d00a432504007b00943250400790084325040077007432504007500743230400730064325040071006432304006f005432504006f00a431504006d009431504006b0084315040069005431504006c00a421504006a00a421304006800a421104006600942130400640094211040062008421304006000842110407801d084c101c00742110406801908541018006421304058019084410140054213040480150844101500832120404c020c840101100732120403c018c840100d20010c848100b18010c8401004004210504000000df04010840c1004003210204000000bf0400002bc1 (cond (Nat.blt j 2) 0x1009ce99084241009c659084241009bfd5084241009b755084241009af15084241009a6550842410099d95084241006b03fb72e01003fc3fb6e601006a03b72e601003ec3fb6e201006903b72e201003dc3b6e620100680372e6201003cc3fb6de01005f03b72de01003bc3b6e1e01003b43fb6da01005d83b72da01003a43b6dda010039c3fb6d601005c03b72d601005b8372e1601003843b6dd601002fc3b6d9601002f43fb6ce01005983b72ce01002e43b6e0e0100588372e0e01002d43b6dce01002cc3b6d4e01002c43b6d0a01007e03ecc8601007d83acc8601007d02e8c8601007c82e4c8601007c0360c8601007b82e0c8601007b02dcc8601007a829cc8601007a025cc86010079821cc8601007902d8c860100788218c8601007801d8c8601006f82d4c8601006f0254c8601006e8214c8601006e01d4c8601006d8194c8601006d02cc84201006c828c84201006c024c84201006b820c84201006b01cc84201006a818c84201006a014c8420101d00fedb40400c03fb2d0100391900edcb004017f00edca504017d00edca3040084005e82f40372e901005e00372e841002e40372e581002dc0372e501002d40372e481005c00372a5c1005b80372a54100400edb86040000009f0403b6e081002a80372e081005940372a1c10058c0372a141005840372a0c1002880372dc81 0x7f690864100e9fb690864100e94ea77290864100e8c8bb2e90864100e87fa50864100dfff650864100df7b650864100def7250864100de76a10864100ddea610864100dd6a5d0864100dccba661d0864100dc7f990864100dbfb590864100db7b190864100daf7190864100da7e990864100d9fa990864100d976990864100d8f2990864100d86a590864100cfc9ae6190864100cf4ada1d90864100ceff550864100ce7b550864100cdf7150864100cd76950864100ccfe550864100cc7a550864100cbf6550864100cb66150864100cafd950864100ca79950864100c9f5950864100c969950864100c9ffb72824100c97b72a424100c8ff729824100c87b7298241009d09c6a61d8241006932ea54241009c09b661d9424100be7729d0241009a6a61d024100bd772990241007eea61902410099898e61d902410098661d50241008fea61c8241009808f661d88241007c66190824100b9ff728424100b97b7284241005ab2ea4424100b877298424100aff72904241008be61c842410078e6188424100ad7f508424100acfb508424100ac7b108424100abf7108424100ab7e908424100aafa908424100aa76908424100a9fe508424100a97a508424100a8f6508424100a8725084241009fea5084241009f661084241009ee5d084241009e7d9084241009df99084241009d759084241)) (cond (Nat.blt j 4) 0x1434dc87659040432cb87659040430da8765904042eba8765904042c429f98765904042a427e987659040428425d9876590404b1fedca490404afedca9490404adfdca6490404abedca6490403fecb876490403fc3f9d9876490403fa3f7a98764904032acba95490404a1dca75490403f1a98754904047ddca65490403a3a9865490403ee3eb9876549040477edca739040475edca6390403e83e5d9876390403e63e3a9876390403e1a9875390403e23bf987653904046bfedca29040469edca929040467edca6290403bacb876290403b83b5a9876290402e8cba95290403b1a9875290403b23af987652904043bfdca3290403aba987329040437dca632904033da9863290403a83a598763290403a3987532904042ffedca1904042dedca91904042bfdca619040429edca61904037ccb8761904037a377a9876190402aacba951904037637398765190402a6cba94190403fddca641904037036d98763190403f0fea43190403eeeda43190403ecfe943190403eacb843190403e8a9843190403e6fa643190403e4dc543190403e2f9543190403e0d9543190403bea9543190403bcf6543190403bad6543190403b8a6543190403bfedca219040264cba921904032da9872190403b9dca62190402bfa98621904032a327987621904032598752190403adfed42190403abfea42190403a9 (cond (Nat.blt j 5) 0x405f3ca4d51b0405ed942d51b0405eb942ca1b0405e9642ca1b0405e7842a91b0405e5642a91b0405e3542a91b0405bc543a61b0405bf942a61b0405bd842a61b0405bb742a61b0405b9542a61b0405b742a951a0405b542a651a040529872951b0404bd862951b0405af842951b0405ad642951b040521872941b0404b5862941b0405a7429541a0405a5428751a04057e543761b0405a1542761b04057a543641b040428ba9ca0b04057b421ca0b040579421ba0b040577421a90b040575421a60b040573421a20b04047d864950b0404e5872950b04056d421950b040477863910b040475862910b040567421760b040565421650b040563421610b040561421540b040563fedca99040561fedca6904053fedca86904053dfdca76904053bedca769040463fed9769040461fec976904043ffdc976904043dedc976904043bfeb97690404a4edc87690404a2eda87690404a052bdca876904047e47bed9876904047c479ec9876904047a477dc98769040478475db98769040476473cb98769040474471fa9876904047246fea9876904047046dda9876904046e46bca987690404f7fedca590404f5fdca9590404f3edca9590404f1edca6590404efdca9659040374cba96590404ebdca8659040370cba86590404e7dca765904036ccba76590403eddc97659040436ec87659040 0x1019ee61f692c101c9f29b692c101c972a3652c101c8f29f652c1019da1db652c101bff297652c101bf729f592c101686e9f592c101be729b592c101bdf297592c101bd729b552c101bcf2b66128101bc72b65928101bbf2b69528101bb72b65528101baf2b61528101ba72b5d5281018e661f292c1018ea1db292c1015aae9f192c1015a2ea7152c10159aea3152c101592e9f152c10158aeb255281018ae61ea52c1018a661e992c1018a989e1da612c1018a18961da552c101ac72b654e81014daeb21ce81017fe61e98ec1017f661e90ec1017f97ee1da54ec1017f17e61da50ec1017de1e5d0e81017d61e590e81017ce1e550e81017d1da150e81019f728f64ac1019ef28f54ac1019e729f50ac1019df29b50ac1019aa10f18ac1013eaea710ac1013e2e9f10ac1017921daa4ac101989d0ea4ac10198190ea4ac1016ee61e98ac1018f250e98ac1018ea10e98ac1018e150e98ac1016ce61e90ac1016d16c61da54ac1016be1ce54ac10158e18e54ac1018ba10e54ac1018b190e54ac1016a969e1da50ac1016961ce50ac1014e618e50ac10189150e50ac1015fe1e590a81018810e590a81015ee1e550a81017f150e18ac1017e90e1d4a81017e10e1d0a81015d9da150a81017d150dd8ac1017c90dd90a81017c150d90ac1017d690b646c1017cd50b646c1017c690b586c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x10953108042e60c2010fb9838043f69d601753a61b060e984281b9fda7a07b71842410b97428042e5d4e01974c61b065d6992c108741080421d50601e65410905506982c10b297ca54a0405ba07e3785225bc3202aa821a60b042e60860198a642a0663290a815a40f201bacedcea65ce98ac117063801fef72bfa6c101fe772be62c101fdf72ba62c101d9e632a5e8101fcf72bf9ac101bef25ff9ac101be6e5ff9ac101bdf25ff5ac101bd725fe9ac101bcf25fb5ac101bc6e5fb5ac101ceb21fb5ac101ce2e1fb5ac101cd9cce61fb1ac101ba765fa9ac101b9f25fa9ac101cc361fa9ac101cbb21fa9ac101cb1ca661fa9ac101caae1f71ac101af725f69ac101c9b21f69ac101c92e1f69ac101c89bfe61f69ac101c821f725a8101acee5f29ac101bf2e1f29ac101be9bde61f29ac1018aaea325ac101bdae1f25ac101a9e632a5a8101bc9bbe61ee9ac101bc1bb661e9dac101de772be56c101ddf72bd96c101dd772ba56c101dcf72b996c1018a61fb6d68101dbf2a3656c101db729f656c1017c6e9f656c101da729b656c1017b6e9b656c101aea1db656c101d8f29f596c101ace61f596c10179aea3256c101792e9f256c10178ae9b256c101aba1db256c101ab21daa56c101a9e61e996c101aa1a961da616c101cc772bd92c101cbf72ba52c101cb772b992c101caf29b712c1 (cond (Nat.blt j 8) 0x5bb403edcd0100183a983a42b048d9bd002e1cd0101064f903f6a520163b060e19d4194ed41a01a4eadeac032a5c415be3720ca742805cf59e5dd5995984dd43f699201224da7e64b07727992c1eda6109048b8fda7a06e3250e81983a61b043ee0c601016d0da10b9ed82dd90a010b87428058e87e807b97367b766773166973e6757712df8c025d94c15b43fa2cf88d982e0ef02a590a012c5dc026191c1318b0e0ba8428042ea18a013b6a3a52c15ef6210b76218049d0072e63f72966173666d7696a37e96ff6f54753800000fc1000007f05ee4fc4032ea4410ae3b200cba8306cf2a0a8116c0fda87807b6a08641eda8659042ea18e01b7ca86a058e0842810b763080406e86ee6f06f4061e18c9700edc9504dc5bed8ddccd9d5eedb77343737f4613ff076210806cf1d8a8100fda94043f660e010fd985805fa985329052efb69886410853108043ac3f6996010fb873806e3f69a810b8653807a994c641a9653290771fa9ac1dc9ea6b043f6596010fdc73805cf258a81ed962190405fc6e65fe3626f76f50fdc978043f7262010e406e0fda988043f6a560172a0bc73e732000005f04cc5cd54fd0dcfe4ed4dbcc94ccc3f720e011f61a812a0fda848043f6a0a010fda838049ec2e610a0198ca74a049ed8060ddacdab421c84201953a62b0660e98ac183ca72a07b69c8641 0x16225fc87c964a043f401264ea4e0060f9ee1ef81d60e590a81075edc9649054921f259681283dea59486410f483c652a06e3f71a811404b90ff7ab7b7739061fdbd7723a9ac100dc865057c7b719524106bb3c652a041ad3ec8941d484201ea652190406f07e56ee0b22200b346400183f7bc060f5bb5ee5bbdf91bedfddc841829682c0000013c10b0061a029d8e92802c51a0fb04f98c12991882a02c8ee87f82a43fa90a0100ca872042ea1ce010fea87805ac003b291c10fdc878059ebb721964100cb8610432190a0111a8c18a634a95cfddb402e18d81b63c42b04006295bb9fa9bd1ff1b82a1ba52c1dc8e94b042aadb210e8107576327363c842a05ae003a551410fdc6380431950a01dc6e95b04083a942a04bb2df2a0e8173301ae9ed9b89ef9ad1fe0ef8700cb871045d4fb57ec3fc3f720a010bd3a200ca822043e02e003260c813e666e325ce8172b00fe83faa520167300fea94057d8ea818d1c02d9b9818206ac06523e46a67e1700b325998ad140b8721806d7260e810fe983805cd44ed4dd90a810b87538051c46ec85d50281ea654090400619dac9eb9ba0182e6a400ea645046b7fea6a04721bd0901a85dada9de8dabdeadb94182b0a60713e10636c190fbc1d0d0fd9828041d199818635cb0ea43e162214f98e803699141dc9ea4b06dff69a81b3c942a06df250e81)) (cond (Nat.blt j 10) 0x5de468c18bb4e55a90ed3ff5b923d23b1a01732c69150b40ea07e67d00965450456760fea658045ddade17259281b8c965a046008d96e05f9385ca64a04a9ee32996810b87548042e150a0143401ecc18f9060955d45818841a9dbd2a41eecf21ca813205fc0c8742804197400183b1320a006088182a77a061d9ec018f676c3a03a20f113d0a407f12f4b85fe0e10670661fe1f411298187e0ba00c9746041dc0321d0812fc00183812f0609cdfc2841f04b1da418b747706095dbc186b1740a400ca83204383a642a054948ac8a45b82e05841b000fdc858043f72120116f061e85b9ea018ee7fab3ca72a04ddc4d03a1ffc18210609438dd952a5d8d9858ec029951412f40fdc648049d7b7188641334853c62b042e610e010b9853804026108c10087426045b0029c84c15e44803f7250113f160973ca2b047f05a260f18ac198ca75a043f65ce0167d5755373bf16d753a62b06cf1d0a810d89c6b45c45ca5d2986c117317417517617722817801cc47d55c5feddd418bb00e6545049b371f992c1225b3ca42a06e7f71e8198ca54a057a85acee25d7692c1087542804046d241ebf698864113b01dac18b17bd5b9b3c862a0418687e27267f072c060a03fa6020107d98a210a044dd6b96d03ee60f28ac11e512a0fd439edc9409072769928100c974404025d00c10b8740804a129643 (cond (Nat.blt j 11) 0x13c18bb062a498261698ec100c9852040317b818a05ba7607f6068069060901920060a81932060c0196a5301640a81ad4f400cb761042a4e9d6cdf9c700c875204321d4e010fdc758045ac7c4187efea632906d7298e810051f97fd063e5fbd4a44f4285fb56f41841896e4c8c2dd50a01fea654906df2196810f901fadd7818af7ed5310feb9880418e17f8063d1ff819261ad0ff786b819666325f65e63200fd1f11af00eba9104187d0691200ca873805cb18917a14f803faa541853a92b044844891dcea87a0479c3f71da011801948401602a5486014b0edc95290591a23f576ca42a05e80be807ed063a5efe14aa46c114193fa548641fe9532904fa0df0183a0619adf218e813e902df214e8173c852a0418360019a620e84186101fa818f27b6203ac5e4bb16064c9f9018e0fea865907faa15241ea8f95b0432a18e010ca8648045f5adc5a4d9db8d8bd8e150a8137a060e804ed2210639d58c5c80061f43881864061b1ef018b87e2063a9fc819387ae174063585c438c032a6001064a56e4b8c3806d0194842010e30e40ba874804390398edd9f439f725486410a5b76c95b049ea8521906cf214a812ccf6df2552810076426044f42dd08201175724ea86219042ea192010018701670ba854806db2a16816b70b65428040edc854907723a56c1738542a05ab800ad060dddfc187b 0x11f82667300dc8538043f0c72915db489c7a2df725a811e8965ca4b059dce860e594a8117d17e009949d58e419a12f7dcfea6a06e3fa9a81d8fea6a0462640fd8738046653ca2b061f7196811bf00192006498197a26e1e22f00dc975806a5d4ca411bc62c3767a2839542a041d3257a92c1b7dc95a0400628819e8063d2cf298a8132166322e5a96a1065fc99cc0618c193f060f773faa6817cbb08f03fb20e010fec858046ac789bd0273e0e30e51620e60ea0eb4fe0018f7669233063d418fb2636275fd065ec18390619c019508c11b183c642a046c771ba92c162013e069234b7dc65a048c7197a92c1b8fec6a040060c829018fe060e019340a5068065d01968748f43bc3f721a0116c30197b34b00eca63048bcbd0bc83f71ca010fdc748043fb2620123417e2b922d1b500c9722040325d0816e56fb1ae1e412f72f0818e913063b22501fc2a5c8424187c942a045f8074182707948390032a108100a9847045d05d57f418af064ec8bc1e018f10609d5ac182b0649c03b299c15183e0338105f8021d4c012e50e76635e1252a42ec9a8182122a0fa0b4539264b8c975a040063c018210730745d7e418ab449eafdc6a04b0bc2ee52e00cba730578d98c1821565060941921178068b1bf4383fa9886410e00eb0e20ba754806e329d681985a64b052f42e150e0101fe41ac41681690b5)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x100c6325045238237065aad7718e81b5c643a07b71902410019f0067f0b91a90fb850018235b727246b062ac187f069f09c019ef0678c1a724e14f5061c41873c96ea4b041af727e92c10ae23d064064d5b9c022c0dc8728041aee0ad230009732506a595024122f1bb33f2b30dc97380400858d200197f063d01a3a062c0df96f8196616e065b02c819e62ba07f062c97d818b6066c8dc8d91bc1ac99b98a0c992c0b8cf90b84a20b24c5e47a40601a13a60cbcc69c2d01ae353c752a61b046913cc5c80065a818ae062d019b03706b02e107d063c81a380659019e46ee4ae2bf1875e2797c1937c5bc6f2062c019a5572154e0029d51415ee729d6810b954280400678018aa062c019ac36c6682eb6ee56e06599ab0af41e418ee068d019606ea4aa2bb972a61b06cf25ca815bc60bf8cf0dd96d8599ca990681edc641906cf190a817790629d7acaf50dc1967173538742a045d85a02a85bc4d45c6e371d6812e2c75e64b06e7fb1e810018e4064dacf720a81061fcdb56b5b8c19b32dafda858f57dd1fd0c4ecc02e1c90123712e00b8752042e08420152653e00b97560660a986c10b95438040326088195ca74a056e43fb256010019336a50dc87380418b8064a99e8995c9acf618a81064bc193563727d062061e41975067f4187306284cdd706700a621305bf150dc98380437261601 (cond (Nat.blt j 14) 0x419fc50ba0ba4ba9d8465a517723829fdc8f070f4373068804f81939069848e90ec695cc41933068bc196906abc19e50678c19bb17a73b53b5311f31687e917c16917fdc7e94b045f0fe3217a52c10dc763804ae9db2952811a85a30019ef064805c8f2e32332370fec8780403b721c1069e81932068e88cd0d05f802a194416750ca874805fb83ac18fe067ccb80b84da9ce04d4186a2e2064a81a2606580329906010ca64280432990201b7ca64a041b277fe5f80065400045d05d819b5066b401508041862a91b0548428ffa548241d86e95b0400e1063d18e018f8067d0192c0699818f22fc060f0f8188018818f05f028ed0183a6b066a33e5e24a4426065d01ab31e9143e06d81bc197eb5ca73a06d7290e8173a642a050ac18bd0019bd06890cbd6f81aaf2f8063b018ee3bc5fc1602b4063c18d018f4067c05fc3cc3b5d52982c1621218540a04cd42ea08601335332062e41ed09c9d2e3290e81065980060cd95e72f30639dadd8d5ab42e018f7067cc18e92a247b6a7062eceb4562300dc984042b42065d09843d9ac8ff03ec3f03f47d406bf065c5bec1921068ec18e7b5c863a043dc7cc3d8006394182f5578c9f91dda8cea42e418b706ac019fb3b35f327300a974705af0196e6a87280b3063f81a38063c8c23a0fb87280401d88401217640a0418370b86428042bbb1884241 0x10018b966d065d41a7143132852106584577f2f9067ad0ccde4196d32673358196f065f419a91220ff00dc98204bd89d1906da4182e064a0a7f812236df659681b5d963a045fc19f87362e52e6012065ac1a377403fb294100fedc6041a33065bc1a6b065dc1a7306e881b32067b419eb0679d4b4021d0d0106ba8193006cb6df210e812091cca9494ecd3e53dc1b387b97b7429064e41b644a7dc8ea4b04af1fc115a20aed96ea4b0403b72441b7d963a043da58f28ac1001a30066fc01d8c8c100b763404193f066fdcc458401d8c8410ba762804193f068d0196b0699cc84029d94c11b43216b4068ddac9017c63a952a04006de41b7d00431070419391ab065b41a7506c9819e30678419bf007643405cc1cb93e802d90d014ed2fa26c0fed988041b2906be7b650c24100b65440419302f873006cd418f447c1b617eba921090419e70fed87807617a52c116cb6d853a040064bc684193106898193d068e41963069ac3f9e2f22642f306aad194bd06bc18736e937d4da9cb5fd06bc05066b6df290e81b7ca63a0519c18ed7a163a942a053b819b600192b064b41a2268bb8bbcbc0186f1d7e41aec767316ac1a2617d23e164064fc1a672604611ab064e41a35561537063ac5ad19468dcf290a81b6ca43a04b843fb1ce01066b92fb1dba52c173d0648c61ae163a85e94b040064941927)) (cond (Nat.blt j 16) 0x52906c88f821d50e0100a9757051b9fb1eb98c03fa54a986c13be5efb3c952a049b7727996c127e139001a77141a687be068f81a66066a01a7407a7c1807e8db81a72066a81a7f066d81ab2066f01ae4067b0dacaf47ccdb01b247b44be2bb00eda830478cdb07f089c7802b0036a1c810a506a85f88fd07a56f16c818780751e6b3d852a0418691e91fd0750b347922c1336270a522133d376062ac2c48900066901a700766c7d819a6069ec19b206ab819b806b801ada7ba10d9cae47bcda018f24ba2b71e03696a42241bd0a3069fc18e85ba5b01e4672065907f12f8cf07954e8d9419a0216540a048aa152a42c10170736419a36e7066ec1af506684eac18eb46f065fd9fdabc2063a5cfdbe59c54cd2d41b622780b41a72650fe068b42c42c82cd2f4196f001ab6063a99f819a046e6ae32e0bd3aa065f9db9d901a6c0725d8066981aa2066b81aaa462339532065c921845a80e8064e1ae82e803e99141068af723e9ac12f71b31ac1b17680018e767b0668c1a7f43f33652f065bdd84f3432590a0106e065f003b724c100fec9505ac0da907aa324067d9ef81ab006af01a664419b406bb8bc02e45c82eaa58842410e6063bcaed9640907fa59024183d962a06d725ce812b30fed838041a20dc8e96b05084bb02e8361d4e01001963065c41a3d06320dc49e3fa9902415ac0b02e6 (cond (Nat.blt j 17) 0x100b752405fa07801d5082011d90a842c106680007406cc41e01ab106af43b42cc1a3f062a6cf61ca810b87208065ca842c1065e8a952ca1b046d61f7256811b5370001b8183906cac1c81ab70e70ad067ec1af732655ffee1728ac136e0b85308046c94dd84281537210a046bc029840c1972ca1b041971001841a3206de019ee26006b06a90ed419c02a609c13c02a5484100a5424052e5be4aa41b2106a9c1aad0bd0a306ad419ed731064cc182b7ed7a97634615eb3fe57d4ff062fcff108908c5ecb8b697992c12b13ff42b061d060fed95805ca6cf660a8116f06fb42e6106013f76711642ab5261698ac1180600255090106106a9819e672a00da950065769d281619b02148420113e985ca2b04a90061c069d41a7b0709419bf0688ecf654a810df8063f109831080403d9069c81a78066f01aa80ae073068801b664a01a016c06f00a6421045ec2981875d95ea4b040581a6f067f41b634025484201069e80254c9412819b741295b941aed0a906f066e5bf418ff7f777572f42d36c5694eb062acfb8fbc59cab8fe040098533044cc02e6150163f12b13f0019b435289b891069a819b66fa067e09e00214c08127e753a60b04490fc6cf5d4a81b9fed7a075d7992c1001a7d066b8747c6bc1b07f206b90ee0b069901a6a066c1bd019b406ac019f206ce01bbf063b818ea6724e2 0x419bb008751207aff726811a5517640a043fae16010b95108053a2e3b69e8195a721a0403b59141063dd8be9cf50ac195ca73a0400618801d908014650609d5bdffced4fd0ed17b56f41afd066bc18fb17b6633b1001a7e068e81be40b706bc02cd4a1da0be0c1b6081b78060f1fe06d58e86d11ac00699c2c9ff4b3f1087b02d81afb3b20ac46306bd41a3906c944ac3c01a3f06ced3f53ec7a43b0eccf84cfc4901823063e418f326c1ed0f50ed002d41afa0b17fc28ec4183e429462060981af6061a01b7a06bb81a3806c904a83bc1a3e06ce81a7c06f89df2cf260a814a17f54f91fb2e94313b123a1e406184182143736830cfe58a906c1434a96541904cf90c41d504201b3d652a06e3fb5a81fea410907597a92c1002a01b650ac06b941a7306ee41a2f2dd946a02061bc18311a762f460004801a2e282d02d4ff829d0e01b70064c8adc1a720ab06b90286cf550a8106ff018333fe06bac183d06bbc1af90e4068cc1b2f06edd3bc7c4afc8c06e90b6cf258a813302b8430fe9621904f908cb57a59281070c6176592810fed5380418b60fed858054f61ca814b4001e02881f8182b3f606aec1ae7068941af10f70bc068ac1b27069a41baf068cc19d84e94e71e906a1b613e2281b400a621505c3fa4ae062b86dacf65ca812b03ea6148641202dc84201432007521304021d4981))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1008430204906e98a754a059c1eba4e9d0a810854208064e950a81427610a058e09b3ca52a0694b586c1002abfb5952415e8a75d64b04dfc4d69cb586c1543610b07fb584241001bac0a406ee1f943b724e0100ca932041abf0608c1ad1fd1f939418a75ef062cc1b65063b59dc1b01b2106fec187f72947312f0a006a4342b937f28187762b0649c1d403299141341d904201065e41b7506dcc1b6f6e1351893a83e419002e60c81527641a041cc3fae0e0193a752a054ec1d4187d077373fed4109069cb506c1001c7d93a642a0662990e8106ca002e60d01001d5ed81ab27f6062981b38063819a8ab0dc92e0187a5e206af81bee061c81be4061a97f97c17b01a01a22069a81a641ee6b6985a42b04021c84814f598a652a05485902c10875218065d690ac1527640a0454e6184068e41a3706900fd645054a3adff5ac12bc001ab4b75c42b043add4e0106a99fa8cb9eda7a06e7b71e81a75d42b04d0ba753806629d4e81b9c753a059d02e60c60193a721a04c61482810b931080402ae0eb983807aff71e8198c753a071d750ac1001b61641b6d00cba93050d50d1de43b726201541c3b061a01afa062898b01af40edc95804032a5481069c9ed91e0183a5a206eb01bae060c81b3006bf81afc27795c643a0656990e8100b9852042dc2e6146010eb985804037190c106093fb699241 (cond (Nat.blt j 20) 0x10759819e9071dc1a33068ec1c34061841f81fc1b3d062843a53f53f158c192566d064c41be3065adbd43a81b6106da41c6f3374b33fd174441b3706ca41b2543057a155e02e0406ec42ac2f95b02f5f075b81e590ba3c3ae0860136f060a2e3290a810e366f003f4183e06d99580192266a06cd10b6dd7192c10b4069fc183306ce4187d06f06d6a76bb6a193ca52a042de4f29ca81073241823521a60b05c86982c193ca42a042a01cb0072b99a1d4a982c1edaf64b041ae40ae0ab36506afbaff69e8100fda450400f2060cc1b2f061cc1c6b069c7fb6982410aa3610b50b60b74000f006fe01c240b94ed4ec06d074d819b9060c41b2d061c4192106ecc193b6e53273ed164068accbc3b72520100ca94205ca5c9c1c65068841bab06c06d531063cd8ec03b725010b7071981c3c06f881be006ef14dc5994e54f42c41bc3b660e010c1c0183d0e15640658d59a5d6986c13fb7e4068f9ec14cd7d8fe400ea070ec186193ca82a051f01d2f06c98186a06da17c14b16a2e3b71e81067dffb5886412ffb69da41feda61904369d4e0126f761b3c752a04eff1d7592c198da74a04fc5e901a347a693c742a07b6bd96c1c7da54a0400bd47057c5200b6a73d62b04029d4c010eda538048073a002150c01009843305bd41cf600b9844043b6a12010b9430806a0b586c13d0002cc19304f63af 0x43944c9ad018e80e61330e4076b41aa2068c81a307320684c1c62070f01c3a5b246d5b307f0ed9538044a83a01ec44633a546a0818ab13b0ea318941a75010b802e1d501060fce900163070f818a406e8018e4065d01c26066b81cb4062e99a819e02f93a5853a62b0479c2e6152010eca858042e54c2017ba538210a04698bfc1aff06084c846db29fb5ac10780b90eda858042a4013b57e00d654504187b06ddc18bb070bd6996a81cab062c41c2d072070d5180193f6a7661066dd0dc784de46ba6369d6811a11b207406be82060d82a50886b16857e01d777fa0b50a60a4004e02ad089b8ee3b69681b8ed65a05c0ac0b2004d41c3d071a43f94c94c4196606fe019a072a06fc960075327042c41a6f6ff075e819fd061d43fc4801b71062d55dc19396a10b20fe072ac1cad06adc1b6b061ac1b3d06ce771884241521760b051881d325242ae44e12718342f1a6436008521205ad96ccf004c01ab30619d4881d3072506fb41b6d062c41b712e6372141bf71b512795a743a0451d7b81a1ad01a4812c0740eda75805e681837209004b41b6a06db90cc2981bf606fd2e1718ec195c743a06e5718ec11210b95218041884880371d141614060c40372904195ca42a0400eb9828043d6629d0a813656a806fb109d0a401220618c1b3f06a859cc182b073f0cb9ca43a041bb2001c2812007d)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x419c0072dc1cb01af189072901a5ab0de5606c8170676aa179066801b2a65ad01bf43780738c5e16b16ad7c801950dc1007653205c5607419b04ec1ea642ca0b041ae10dc64380418801aa072c81cab06449a941cbe1735a75a6101ca1067cc02e1cc81070b81ca46a6173065e81d245ec3765e03750b76538040072bc69c1cbf0616a4171065e01cbb1705a45a3066e01c6a067d17a819ae074895dc3374373681c205bc75b863a056f41c71001cad07298694d741bb07da88db81cbd16f06c8018a8075f41cb916e5a25a16a056606dd924c1c3a4e4065d8cb85ca4b04db819a10dc965804dc6593282c1c96fa4b04be84c7b7f2628152f0b85218061f710a8185dc42a043b61d6010ed85380419ae5aa071980072881c7b17a00ecb820514d9d8d881cad16257657567453a072c458c196a066c01af40dc9848041a29069fc032e98c167c06ef16e8197e067d002150d810085426051070f9b881aee43f1c8362181ba0061e01b66075b48c3b73e92c12cab8dc43a04d9c1c280b96538052c6e5b292c1001c78170072904e55b55b16cca66d13a06584197700b865406e3725a8133b06784cdc1c631e733c652ca1b07e9948641b8dc65a07b73e9ac1001c710d998aecccc1c7d13256656542f3a80dc8548040071bc59c1c7b130564563072e018be66e067916a818a8065b01ba413107b 0x1fedc6190464ec4ba66e761b9ca65a041c762a052306ab81e3d070a837255201952c61b041ce683b952a040073dc7bc037259010a86eb1b8fedc64904032590c10a30766f1070c5b948664066f4ed41d201b55e95e862f06c841a7f52b7eb073841ca9739642a04dce5f299681975ca4b065f190a81fa65409055ec2e5c8601007941fdb886bca08d06be81f001e4073b01f90073e06b578578019f735afc1c676e11ae627067accd8372196010759bfb71da4106c6e70709daec19f906cf41ac1a733ac068fc1b65074c50841b41cab753ca2b04ee4371d52013b7062f65f29928113163600742030418f5972ca0b041cb2200073906f01d9ae469819f3073c06956e56e019ed071fc8073c819ef0616b32b415adc1c33066b4199b841c213a6066e41de056e0729616590e8185b963a041a801b9073841cc5073b46896d96d419ec0eb875805acc1c3b073b9d6af0626bd06ff5ac5ad46881a2b06106afc1dfe061b41be3161f719281072c81cac152da0ee5ca813ad620221001cbd072d86d41bdac85fc1a2837f073a45f96c96c419b2067d1d6b006d70f072c16fd790c4e58b286c11159d599d4e58ac1061a01ae83aa06a66a85dc64a053600072e41cb21b106b6ae17b067a0b072b033a565ab01ce517a5ae5ad072a019fa241c3606689838ded7807e01b22066d1bf8ff7e994c2413b5) (cond (Nat.blt j 24) 0x196ca42a050d801948041070c83dcbf03b81cac06687b965a041a021d4820175dc42a040075948f43ddce889c1bb86c1960079074a01d7122663a639076e19d259690ac1070b43a5465dc42a058001d6223a0f473722406ed4032e80c15c193e0738829437260a01075b08858d58d2a6084241139064e81841c620e000a9845041c35679071b41c81d21075b01a274200620e073b071e41c7b3ff076c57e10bd5d41c27b95ca4b0439438ae3710a81b9dc42a060f710a81072cc3b60c60183b642a0570614a0ee4868100db64104036e5041a952109065b710a81921ca0b07b5be92c1ed9fa4b041d94860165dc92a043b6596010ed6538058ec0074ac88cd381bc1d39074dc7b18817fc2f5c80fb5f073b98c82a41a34073981a700ed8638041da31ec067cc1a750ab06ca4e0ac727071941c673eb069859941cf9073dd8b01a6b0eb8738043b61ce016fb6f70728c1b60ee58a810af53e062d01b3400c6545041b6e7719281ed7fa6b06e77196813f00a783b942a043b5d4e01289c818ac75dc94a048eca94706acc01f7073fc2c5bd0da41d2b1e05f45f33e14c1ce26263e20a16fc070f1bc19bc7841a6a0c1d6663a4ef4bd671764141c7a2a452706ac81e61070b8623a073b08001cfe1f60b06f3368074a86fd7cd7c8f81207385894f84281bec1c3b6ef66e00a9855046fc1d64638 0x4b00fa65507b67e9ac1001db32ab1657a8275076fc9d1aa1a9dbb82d82d42a41cb634e3c1eaf0709819ae00a6541041ab13fc0e8078b43a4398b1347af073bde8dc883d81de0069ec290f4110e56c4e818ff2818a925223b0759d1fc38087bb65ca42a04036e5441071e403e95141134ed9fa5b065f710a810ed9738040076aca8c3bc1db90ad0a1072b84f44b5ea01ce87a026d069d14133063e03b61ca010ad77b0be6fa759642a048c91d81bfc076d49a99f99f5b901aa83f30bf07890380371d4e010dc64280403195041fedc549043714860100c752705c87282c10e87218041d64539642a0437254e0107138197a16f00b9650041cf100db961045c01c66c65fa4b04487b67f1ac195dc42a061fb65681001d78270076908e59b41a8706e07b0bc66c12a76d43a0ac074ed9fcc0fa775072d5da5ba01aa1074cc1abd076981bc1df123a06a9c1beb076fc3fcb4640b9621804495887282c1072e4f1ff975a62b05d7718a81fa62109041cc1c0026a075c91073f4491d9c8d01be5481a0196f073cc1d01c75079b81d7e233667666069ec1d2d06adc2d83ae18e01068e9ab10d8d0fc760701cb400d8734061ed90e81001d6e26612076323006f8419019690700710b2075e88bd98d9890c02881d316750eb8538041a76074a01ab2075ec1901de6068d81a7c0e30b96508043ce58b282c1))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x7fb654241a7d942a041a6200cc002550941954ca0b0591a9f654a81061c82e9c8601001b0188cac1af672806db16ef65484241061d56edbec18f9074fc29d50a01061b96a76d95b0443e035cea14a81243b69ce01002a150a015e40619d9d4006232306469c80036ea44106bb43b690a0100da42207b6be62c1feda95904036ea0410da852804186766d3b4065856f325750ac1074c16b018ea6ec00be9bdc1f74005420504ec029d502010d7540804197006bdbfb65524106186ddb656c1060b1bbc2e9d8e0106584193776a852a041974073b81ceaf95210906a17652c1ed7f95b043b6a1e010ed763807b6be52c176da42a040181d2c005074cc0101d38003074f40081d6600b987077b81a25edcfa9b04ab81a686e26e1004069940101a60003077b80081def001de82e0077d0aa5af5af1c8c5e85a9ef5f952a82a4aa81d250ec070ec1ab112c077d83ac3a82f81ceb0aa07b9018878818c19160052103042d0b0dc952806e3714a81951ca0b041d271c2e590e0100965410429a1ee546810ed871805ebd2944dc2e594a01267001dbe2b60b41707b32a0070c4c521ca0b041de927e6b26b16f80e00bf07381761907ae44fdee81cfa7ae0f172d069801aa6073e0036e58c1164062cc1d710ea43c0eb0eca6521090437194a01654ca0b059943b25f294a8197dc52a07e9484241 (cond (Nat.blt j 27) 0x5e8c19f6076902e418c1903ae98e01001f320e83a7063c9deffb65964100dc963041d2c06af81b70074fed9529042bc1ab5067a41b41bc19736f506e076cc1c018a30a607106d842a190a0107e06ac01cd3f01e000b807cb438c2e42f02f4e881e65063c66148424177577e06cd81d2806ae9dd81b6606ea81f3407cd818be4018ea6320edc8780436dd8e0100b763205dbf21b656c1065b01db24c1e418e4062d802e98d81290cc3218860149dd41f70074c819e8075801d7a075d81d72c85d94b058b58f214a81078983b718e0100eba3404a44032981810aa00c6204071b690a81002d0037254c106e07c941d2506a062dc1fc1ac30a406dda85409041ac00af37076d06f06ceffb6a4241071427074002bc294db9dac1a6f06ce41bbd075edbf54062e4f5fe521940b041917fbfb650241062a5cf4193b0768429950a01067062c8b073f90882e988601764066dc1d61101b01f81bc1fea17e52c107cedfa87a04036706ed81e41dd8ea14a810740eda638041ca9b614a81baed87a07fb615241001a1700d801d6d0668c206b06c73a3f7073cc8001eea075b0025d91c10097541042a55020110007a33b738681ce006ce9e069b019b4064a9cea50a81075a4654706bd4a200339065f81b2406291cea54a810da87380594880a954280419250759429d90a01ed9f54b041aef34329c8601 0x1064dc283807ff01c6d6630a0d81c2107ae5fa43ac193b06edc1bf507e0ee53fb6a4a4106bc81f2c0b50656a473b068e9aac1e98fc1b01de20a367c6c3fc291f944803f8012007dd5ef9f9c1b7f071ad9842a588601009762704283206eb41d6d06f9dc86542c106981dd800fc1210fd127075b41aff06eadf8c01484141301dfa077e01df4066d03b71520106695ed771484241674b73c52b077254824100b8736041a25079d45081ba7064acb07595d901af1003d8480efc1d6606be1ec19c01b82ac1b7c06eb81f7400a873205cbc2e43ae9ce0106dd916c2b02a81aea06bb82b54d82c800fb0f23bc0c1af9077ac192b701ba10789c1d6306bd5ee42ec1bbb6bd52c106b882e400f93ba0f506fbc1ea7064a5a21edc2e41ba507f88306c0bc0bd00eda95041ae007be819244d872925a003b81b7d7b5000002f04406df819220eda838041bf706ed402a60c81067e96b9de01e6a001fbc06fa41ea10648d40085325041d3a06bb01f687b00e507bc032c50aa074e01bb2067e01a2c06689c902a1c860106dad4ad006afc00e907df41c20066d01a20079c01dacb6c853a05700ebc1e83841eec06dc81bb8065063f8f06df01b7e079c870ba0a6067d12b9c803b21ce0106686ebb6628100ec986043fae8e01101eaa063cbfb255241003a83801e6c0bb06ec9f06399806391763a0a5460060)) (cond (Nat.blt j 29) 0x1b8ed96a06e3b58e8112412206d998f650a81001fbe43317416a06fe81f70071a01f202c1a2c07bd8389707ba81827060c01be8070881c3c07fa0c344f81e2e4ea00ed984041aa306a2316b100da867048c96d42b0698f50ac1c86d42b06df258e8153a3658f50ac106f8f2bb65a8128016a07ed41fb316142a16b160070fc1ef7dc95329041a2207bb3257652c10788c1a79070c7725502414be0b61327fb060901bbc076b81b607fc7fd078a028252c1ebe4fa07d9003721141077d41bed07afc029d8d0106f88182306fd01fba077c01dee2803f6514100eca95043b2a1e0106ee42a18860106096e1b10ac10741b80feba7807aff66281004f8ff41bea6028675019680e8675484bc1f3a06f8040700720f257b52c1122073b4007e981fa41323fb41648196609e07f9cd0b7071f19c81c6011fbdfe01bb0076881b347f07f1077f1ab019627ec7f50b2069a0e077d81df23c197c1fc001fa507e8c4c44c954419653c4b028640e5071ed9c41c3f0b6521804299486017ec7f506eb41d7f06cc5fb5fb81df907eac1c2d07b941c690699dae01df5077cc1def00c954504036551411266a7064f419336b17f00ad065cdcea10a8176a842a043bc1f39141c6307acedb1d4e81b6ca73a071d7652c1064983a403f00fd00a7630042ac1a29b610a810aced8f94b04012b12412d1271233ec1c3 (cond (Nat.blt j 30) 0x10c87218041ca4060d401e14a01b71c187c07fbc1e2306edc1be90d974280402a5d141079f4287a060f4037250c100dc945049d41e6b079b6dcf10ac10a1d41f38069c800a09428231b547a1b21b1061dc282d061b81e21072bc1c69070bc1bb307d9c186f073ac4f41870079f41e7b0a1e8287807e07ccc1f3100a743404d00b7434055ac02dd4d0100b7651049066fdc9dca819bb0f757107aad10710a1901cfd069c41e656f90a3a828a20a1c81aa5061c028b0079c41e6d0fd067d42a9bddba9cc419f3061b54ea10a810a2b7ca53a043ae9da010eca768072bb616810e5853d92b07b6484241006b46bd1b869450a0841ca307cec1cbf07207c9c029d4d0100a7651041f23061a45ac3ec1901a6507cbc517e16ffeda659042cc1fe40e857856a006801c2f06e0a2f1fe41867066d41def071a41b7b06b8e1ea50a81079f01a2a005f81ff307fc46a45fd1a01c7d07cd41801a6107cac3dc1def06e84286c06c07bfedf190e81060ec186406ff0183c060f41e680a1954e81c2c0a2e5fd81ffc0a38c1fa4070b8037210c106100da8470403719041078e4283e570481abd0a2b81e75079cdbd325b552c1ed8f54b07b5bd52c106aa152606e000dc8670721b552c1dc64109042a1906015b706fd1c7e2ecaf54b072bb5528107cebfb5486410feb87806a0f54ac1963d52b041eec 0x6df194e81181ec1d240ec87580723b69a8123fb688241963da2b040223b75ca3b04907ed819220088c8ac8846071063981e6d07085edc1ab507bd4192d07c841cf10739ed721ce8113c07eb8187b730074b01cec06773506ca81b3e73707afb23b65a81c96da4b06597692c11001fc2261fb06c063841e6806ff1ec81ab007bc028e9079c0186c064a01efc0a1819b0019500c159eb5cc01a31b7c965a0769950241dc964090419b606b80fdae321ce817ff07dd401fe2201f51f81fa4bf066062ec1e6206fd8192207bd81ce6071901cbc0a0b8283a070a171ea581841881ebe0a2ec1801f7607d9002e5cd810749c1f6ffed93290403724cc100c9430043b710e013c037250410629ad7250e8107db41f7d83c942a05319e901aa207b8818696fe073e81cba06891c8edf61968109463d2f05a322b012d5c062c41af687d942a041ea52b556fed8fa6b0404b21ef6418ae078d41be95018f507ba428210668f21f652c138f8529199df865d2982c17ad064a801d500c16eec8d975a0432150201007ac7b47947887a879d2b0d07d8c1bf500dc97304036e5cc11b54418a6070bc03b6a581063b01ee0072981ff813e2a2ed9f64b04025500c1079e01eac06ba25ce90ac156b060c41f6b07cec1838061a018fe060c10e03b720e010c1976c87d95b051dded018fe00a061fc321d4a01))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10a2e01ce6074f01eec532feca6490729bb52c16b6318640a04a73b078b53fa4e994a81067e323b69e8106d953ea4e9886814e906da91cc84f5a75d62b0400a3889e09c09b54dc9d02f81933065e81f6e0c95428041e0032e5441072f01d320a29028b01f807d896541f347c1801f24501d41bdab81f2a0a4bc1b7606cb018e44e307fc81a30066dcc9d902810a2b41d395274e30eda93804b4e30b75218053953900325d40122d4f10ac10638a54e90ac100b95360419a6765b8c753a043ae54e014e5b97ed4b04182807f801dfc4b8063b53993a939d3b01b3c4ed4eb0098c99c9a14a89801cb10eda9580428780a48c1b2007f982901ff207fba61690ec15ed062e13e03b261601c97ed4b0727b69e810639c1df607ee9460c82815204fcb8ca73a053f41b2c008e08ec98d4882a418fe0a1f402a5914107c8028fd00a9643041f2d0658c1f3776c0748c9074c41fe307a8c1c37063c01cfd0688418f2062ccda418b207f941a6d7258e81963a42b041ef3070a41eef062e721f692c16a0ebfdc8a043fadd601b7eda6a06dfb65a8130d008cc8e48bd3e01fc18f4074a41fbb075941e7b070bc2873064ec187f1797e506b8c1ae107c8c1ef70a3f03b650a0100dc947041ee50a3b8d0a2f81af506bb41d3f062dc0365904100ca431041fab07ba41bff00da64705dc8d060e839f197692c1 (cond (Nat.blt j 33) 0x106c0e306d07c901cb80a68429a9074a028f006db19cc19730a0f81a7c46e470479181bc1e54a6569d0a810a7981fa906c941e690689820a0d419ec064c0286573606298187d7be7bf7e000ad4b80af15fc297f064a9b07dc97d64b0419e9067d42867859743a055b81a385364b74e200ae4ac95f048c197807bfc1cb306d9c196e069dc28f506a8d2dd2b01ca50a5d8300a983504193d5230a0c01fa06eb4a70a4d002b32b82b7064a92bc283f753a42b05cbd184187600ab8adcad95e0ad43fc1974066ec1faf7e4075ec18c2e81d2100ca9560432950a0107be41cad0a3941929381a71061cc28ef3a22c03695141064c019ef7b4065067b4325d4e0100975320432150a01066b97da4b04c0a09a0e5d0a81072ec18fa4a576fc8eda5a051fc1c78954a60b0663690a816bb067bc00a3d4a94ab4a88aa4aa95b03cc1968066bc1fa35c2b81eef0728c296c7b8075bc021d4d01008743004186633507da41d01d41f3900875320418663755402dd4c816c1ff90a0cd20098643041c01cee073c028b607cf190ec953806e3254e816803b2a50107fe41926523063b91e46066f819bc067fc2079cc1f69470493f52d52f41aeb52000a8158c3a8193f06cb81a6a073a93b019e64419e547efeda40904861d02814a100a740304027553f07fc0398193b066881f767ab0758818f2068e81d64 0x5c30d07f8c3b83bc1fb30a6f0e0a2bc2d42dc287557b075ac2c827a157506afc1de907dc42a95d003242fa2f92828786c5a819bf068981ffa0ae125075b0b301fe20ed0ee07ec95e83b029325c3009752004eddfcdfc85065c41c3700bdcbf05a019bd06cb81de4541a2407fe02b048c3aa0f254a8187c952a044ec196e06ac019730fe00bd4bd0bd8bfc03259041455164066e41a2007fd02a03fc1d6614607ef039c3a01fac5740a6d43981de40a4e0edc01d48481b65c42b04196a06ff01eb407ec01fac2c3d4e73e063f03c03d819f04111a60ea1a34802f82f12f32f22fb2f00a6f829858419b6067f41ff10a50fc0758d2b7ca95a0402a5514107edc38838c1fa70a6c2dd710ec10a2882a02a8286856e0a6cedf2616810098547041e660a4c002e10d01b8c643a041bc19a033c009532704290e9c1eab07e9c1fa356300ca43606d97292c10eab8eda4a071bb69281731b87c95b043885d43ad94e010ec653807aff71a810b900b98b9cb896a4afc4c019a5067b01fe00740eb075074c01da67f5076b01cd2241fb40a6b41c20064ec1ba80a1c8286e0a198fbc3c819397273bf5790ed9858042883f26160100fc9450418e598d643a059a95e41a7a00fc641042839068e41a3d57700fd64707fb59024107a07e07dadbed5e15f95e82815f01bab00ae8afcaf8adc4a0197d067901fb8)) (cond (Nat.blt j 35) 0x152206ea4186257d064a83e028b97fd5e85395bd534530074b42e00364360339623361606a819ff0a5c81a7dc9d975a0403725dc14c282a56000c98560418e60a9981ee907e8c1d3706fac1c7f4c183f4ab0a3a41a630a0dc18ea2c18f8505c8606a893f81fa9060fb69d5024176c064954bc3b1d4e010fa00eca7404182afeca60904033c33b33940d0a093257592c11a1067d81f7d074c41be5071e4d060e529428e30a9d9505d82c1008541204021505810a5981a7100c9754041a39063b8a06bf41d7d0a998f8002148401839541a043b260a014e2b9c983a0401d4c9410a28820bf0ed57656a017c14ad4814b5cf4033032d32c5ef176067ac1f72074981bba071b8400c985404182d4790a2dc1a310639b2769968106bd01d74077a81a70575065fc1a6f0bb73b5284fd52a73a00c945cc19e8068bc28230a7d0293b0b806400b97500420638c1a6506ce19e003213230a3c97a8c80c94c88cac5c419e6075cc1d0032e94c1068b028200b412b06145207fa03cc3d01fb80a78530a2d02e802e94d810a1dd5fc3c41def0a4dc296307fcc55bbfeda32904296006af01ab80a6b41ae24fc163065e819a807b801fbc07ee180c67f87f7065d9da81c3c121064a03f048819fc706c86bcf9de87c653a043d402fb66818284287a00becc94bf4be81fef0b016b067801a2707fec2bc4981d6d (cond (Nat.blt j 36) 0x41aacfed541905ca55068100337937d66200707ab4024292c0080a4b401c292e0060a4bc01429300040a4c400c29320020aad4036b3733706351bc068c41a780a6c01a961428fe201e3806e881e3a06cc03071d819f60679019bf067a46c5ef05d11bc1b26c8d965a044f4ea403693746331ba068bc1fb6075a81a760c28fc181ba0078e01b2e06894029950c10672e10a1a42a3a0a09c2823101bab3ac070cceb419f55670a39c182b00dbcdc81981906e01a2d069d028680a8e616550e81129c95da4b042a290a090036462e36f36536b36c1b5068a81a710a194193e2c2839063061076d41e2b0a5f41a3d06780021d4d810678028ea06ca029a6078c96b41fba06ed81ba462007c99e981ffc00eda94043e81c6d1a75b95ba3a906ab8c5bb5bc5bd5e35be5bf5e406a9051179d7a17a41c3d5eb00c9834057ad7b0324c420100d986c01a25067e41ff407fc98916f41ae45be061e4062833e33f3663651af0689029775a807c856e81aa006dfc1ff75bf5e075b5b507ed41a6b078b41c6907895e856d81aaa5b75b84aa0618029a15fb00dca710448d7801834061dc3abaff29e812b29bf52c1201fee5ec00d88d94ce8d8589191571ab068801fa7074ec1a670a0ec2973063f01bef069f81863063a980728c33d2bc18ee075b440a3b560a9a8282d0a0a41eed2d58c29c1a7b09dc81aa6 0x10678c1c6c00dc957041ca500b8756055c92d54b5d6e1ce8100875430401d50c010b87438041fbc0659801d5098106ae819fa7c1a71062a41aac067f81ff706ab42a6506a901e6f06906ab8ebc1e6507cbc1c710618829d90e010b76438041e3b3b10a964380402a509810799c1e69075f42a484201066881d9082013bb67f56c17bfb64864107fac1cad09ba41974493079ac1e6f586b4bcc6065ec6bc1c351018a500f99a9cf841ac29af07c981d74066ece98ea893d5181c3400ca8670418a306a9698b546c1446b3faea56410feb7380400693bd065d61e990a8100ca8300419f11fc078e4988bf800673ba237366067c0b8c1e38baedc8a04bf09800069e81efc079b11f43b650e0114207dec327f249f80063233362067b0afcbbc067a074ad0a5442811c03b970ec8eddf678069d4ddcdec1e37060a81ef76b900a872205ca544281078fc1e3d00eba8404b82ea7b56c1067e3fb5442410749003b067278eb16065f81c270a8a43b260e010d6981e6006d981bb2069b495e9072c81bbe06ca81abbda654190418224403ad3aa3b03a94d9bc19f91eb0a95438041c6f076dffb65464100ed95507b67d96c11e1074e08c9ff4197f201fbe00d5425041aad07654380401950c810865438048a4acc36a60e010a8643804da01dfe2b0066d81e2c00df8841992cf150a81072f003715041)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x1066b41d6006c9c1d620ac941a2906d9c19e92c1af906be81af107b881ee007af8ff01eb24fd57573e0a8f09e403b2a001007620204196d067b403aea1810aa841c6583a962a041d82981eb40a1f81f783fc629510a041d8283d067bc2981da7962d51b05ca9042810729d906542c1062a02dd90601072847ec18f1070002fd0d02d42e90a50c5bcc2f50b50c02ec2dc2e419ff0ac8c2b3f0668c1d36075d81cac06bf42aed00a5433041ca50abe8029508411242e977506cd01e7a079e1606acd95290ac107ebc1fad077bd1ccb06d80c94c983a041fc1c3c00a65260727b59681ec9f65b058bbfb5906416250a7a86e5d4f58ac166e62e002cc2c0ffd09909c2d42ad08c2b5ba50a83f0b85db4026150c1072dc19f44818a9441f6307c941ead06f8c1af206b92629d968107f0a9802a3e07bb01fb0079c01d2806aa59d01c3400ca946041b3006cdae3260e816a90fc9838041d1cf5dc46841de13a800975430662950a81067f002e5d50106dc81b7a00ec975041e315fa6641c1b6307fcc1fed07fbc1878ca5e64b057f58d035fa5fbc9da75a041869001fcfdcfe829428428daf5d9002a608c10798c6aae7b696815ff63172363701ae81f0fd01f81e631770a8cdab41f3f17e1b663b63d66098a752a059801eba066c000a98cfe4fe0fdc2901f5ae01fcfc81f018f806b0095432041cb8 (cond (Nat.blt j 39) 0x4bf81f0369d4a010a62108042aac0a0d0406dc804a012a07dbc5069c82bac006542204d0a0c828b43c1b70c76d95b041c7d0aaac186200ca76404012647c762479478069b81d31073dcd22d7f2074a4032551010aeac1c7f654864100d9523043ee90a0107900a952304c901ee606ce41aab0abc81f2c067b81ca8b86c95b06ebf6628106cb002ea19810a1e4029908c10ba65480419f000ca64405607bb8cd800fa4704744770f80fe0ab851b0489cd83ec1a62073ac2841d2516906f06e0ad982b3e07fac2ba2067981d790098521041d7a06cfd9075d8021d484106cc01b310aba41b2807c8c1ef907ba41cf50738d4d16b01d7d501e23077fc1a3300874210429c8420176b00a742404029d490100a76240402dd8901073ccb8c1ee92802a615810c1ef687a964a042e01dfd0b90a32f30a1c41d330a601cac28b0073b0db81a7c065f4dbc0329cd010fca738041cecca8fd5b04df02d42a1082010a1a8e882841cb8642950b0400aac03c43b50fc3a5c941d6806cbc1df2068e41ef406be42aba075a81c703ee62a951a041a75065d8da03b29ce01064801ebc0a988ddf29bb56c137d0a19c1cb32e4075b42f804627210e907bc01fa206bf81d6607e83725442410b4071acfa41a710738cdd02a10c201363436510a041ebb070003950f83a42aa843343c4380e46fd4370e10acb42b69 0x45e93c12c81fbf069c860699d0e50073fd0dc1ffb069901bb34b5074941fa10788c50abf418470c1a6f301a6943dfdc85490428b677a062061005dd3b85e1ed02afb7c1e210abd41c3d4b6779060061b6eda5a0428b4074d81d307283e020706a013c45f93b53a45e85d53b05d93a9ec81dff4ae07eec1a6e0654208041a622c2a22073e90c82b6407fd81a3f0a281bbc1bae4b007df01b965c28b23e1438067f52a41a64073d92f9da950a81074cdc946069aedf6a1681074b12c4ef2dfb69681842910b0694b646c106301eaf6a148641068992f3fb6a46410138d2fd3805ad3885b05d1ea01a3906306de50ac1baf0eb7638041cf04280ace81fec068d428766e506606e901fa6073c81cf60acf01ab30a3d8029508c10b60a3c428f70738d0a803295101074e01caeedaf95b041d3b06ae12dbb63e56c1a86d95b05a072ec197f401bac0b621080402d9090100b652406db215281dc85219047683b1d8e01c7ed95a07b1fe56c10feca68072bb61e810d2981cbb072ac1b7c06de01b7e07aacd3c013a4b113b1637770aaf9cf0329d8e010feb6380528edbb65681072dc1ca706de01b7406de81ea724b012b44dd2b84eddcc28600086213041b7d0b7620804029d8881341ea576a854a043b71ce0107285cf2a0a8136ca82d91b072bb65681fed91090401354a312d0abf01fae067dc2838)) (cond (Nat.blt j 41) 0x1c87ed5b04af5cc04b1dc818a31dfa1dbc183e7b22ae076d41af373a985a74b0401e01bb53252f5351b67f452e1b81c1bf0078d41ae006ed81b7e370073942cc02a6094100a9421041e651a2070f0283106ff01fef0ad841c3506bf87e4fdd1a428e3067c4035908c1072b81c7476972b127074c8036988c1771061f419ed0a6cc4de5ca906c10668407ee1b652f5281b21ba0ad06fac283307fdc1fbd07fb41a7c074e4547d3f8dc95419041a7d4f80654108041e2f078c52d77250424106cf01a3d43f0aca90bc1fae07ea01ab70bd07af82e8052052a5291b65215251b21ad52b7ea1ae5240a906f9c1fe9074d41af607ee41d790a0bc1a784e906fa01faf07fcc187a074cc1a7b46b06446d00eb874041891fc1aa54e5074c11b8d4f43f40aa3ec07543f43d06ce802ea1d01078dd3d428eb00d9423041fa20a2e06069eb217b52c106487b2bf66c10ba852804f8ea17252c1013e81998b6ec85a041a7cecfd98a072bb662810feca780404fc4f41a94f81a01a54f57bd4f71a14b907f981a79473069b91817074990f82822069ac1bba4bc07ea02b72461073d81af1201be706fa01b41eb207a00ca767041ef10a0fc03b71d0106e4ee00ca73205ce950a814a00c1a3b3c1a7476da85a041c614ba77d0640651828b906f074ecd72d010f830a2e1df019018c04f51a24f14ed17e1794ee (cond (Nat.blt j 42) 0x4297a00c9650043b71960100dc861049072942923074d5bddbd818a1069e418a3953a10b0429720a5b82920074a0e9c1b250ec97580419ea6be074a418690edc858056b01afb0ed97580727b69a81972da1b07fb684241015cd5a15b55b07d818320aeb4296f4e10a2bdbb4bb803254d0100c9530041f790aac43b714e01b8d975a04365d520107ca87ac1af7c5d964a041a6b5a10a58401429240040a49400c2c3b0020b0f001ee5655625681eb5615641f30609da0708c1fae079a01be906bcc1bb13a3073e094b6062dc306c9002614c016327b36e1061fc7ec18b5762007b47a54fc7b158d58159818251ef1d8070841be706ebce841b3100ca98104032a118107eb04f8286c074a81faa0a0802b72068e81bb50eb062881dee066e4292c00a7423072365d281c9da74a041f6973b6bb2f8071ac01e35391e753c1eb1e91e1481bfb0a1a01fa607ff0287c06cac32f10818787ac062901afc6e1068d9b881bb10619c19bf0e70a7803a401ea5341e01e753c5391e51e87fe53853b1e61e21e4441bfa07e94036a54812ef06efc2f14a1cc81e3e06ba41ba7379073b87cc2b7832000c9630052941fa51ac2b928b079bc1b2813712e138071b01c660a0ec1c2616107fe428790aed49062b03254c201952d61b042f254a906c13e0feda4190429bbfeca41904b95de02af6067d9dec1cb4 0x162b5eb018ac1ce9002bf100dba8304062600ec98404062300eb98404062100ba9830405fd12801888b84062143601880037259c1017f94e405fd227017f15a805f33a6017dcae805f606bec00b1881cab002b0032a51c1002ac02ea5141002a0032a11c10029c02ea1141017ac02e61181002880329d1c100280182a002c32071fc007e00ca5470405e4070c002685280099d2d802651e8001f0036908c1001e803690841001e002a50881001d802a10881001d002a10801008e802610901001c002990881001b802990801001a8029905c1008e08e96988f08dd6c418700682355aa2345ab07fdcb00a985304036a1541071f428ad071e01cb10a1d428b70afa4025d4c01068072e02936075a02e1cc20166c6e406ffdce4842810abc028ae0a1b81db806ed41b630a4b070628c506bf8906ea84fed9649048fc78d3981937073079bcdfc1bac071fc1bb3b8edc6a04de002300625a922d0a1ac1cab076d429290b75438041fee00da95604036995410a1b028ae0af8061c78d2e3aff6a281074d4293936937e0a2ac1ba537937f071e50bc022b57a0618d6902ae80a2b02bbe07298019509c10a5dc1ba4064bce816df727e9ac1b7ed95a0723b656811bd4b2364074c0022122857422a57f578222579060f81c6d4ed0a1f41c680a4a41b720a2ec2bad0aee401d94c010a1c01a3506fbc1c74))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x4ea254f58ac100e841fe300e95bd2d4f28ac100df5bcc1cb000df1bc81b6a00dedbc41ca300de9bc01bb300de5bbc1ce900de1bb81dbf01bb4ddc1a6301bb0dd81c6501bacdd418ef00dd1ba81cf900dcdba6cf210a8100dc5b9c1cb400dc1b98da80373873a92b040370077d40372077cc0371072b4036e07fac036c07390036b06df4036d06ce4036a07188036b074cc017a0a0a40361982d61b0401770a0a8033e06cf001750a18801740a18c033b829541a040363060e80362066fc0065d418b00019740a2f40065cd9d80065c94a006b20a4c006a60a4d406a50a5a00065b99e406aedc96549040065ad7a00164065abfb690a4100cc029b100cc41d7600cc01b3e00cbc29b600cbb6994ca410019621ba001961061f4006580bd00137064fc5a00064f89d00064f4bf406720a7ac0134064effb688641001939061cc0064e13fc067806f9c0064d82a27004bc2a2a004b82a2b0019336220019321200019311e8001930062b00064bcaf406695af019a03dc066a426019983b71d601003fc3fb2920101991f9c06614a20198cad40661063a0063e1b600b958d402e40fb76380402e217900b846a406380ef018e41bf9018e01bf7018dc196d018d81d6900aec1cff00b882d4c420100b841ab300b80192d00afc1d3d00af85c802bd073ec02bc065c802bb065a002ba070e002b906dec0 (cond (Nat.blt j 45) 0x107ec03dc2d428fa0bc065dc2e731e0005f02a751660ef0a6f42ab3282de70b7944ec4c05fc4ad4981c6d0087542044a44ac2d429320c18f04ae0ae07ca82afe0adb81d672660700a083b3f6a6810fc1c2c81c34061dc1ef10afa41f800a6e82da20e04281740f907c0b88c1e44f4307ff94e1d06810b9d02af906f8c1f03c81f230029b84260f70b8841dc2cb80b6b02b6e0ada82b6607c89207bb5d964a071f6592810af902d5082010a2061c4017307b0a9b04f42af80790e60a6d02da8079c07c06f81b818e806d1fd07ff87f82cb20ba4220b2b84c4365d4e01182b69073b80365940100dc656047c431a10acfd134b076f4182b87d965a0400b5dc1e6b074801ea207dd41ea4076ec2e7407bec1ab70e80029ae3fc0e90e0079a86c828ae17e381827076e82a6a0a8a81f7413a1e10d588800965220418bb001e680a8b02da016906bc94e81d67078e81d8953400fa8fa0fb1d85cf8196801cec1cbc01ce01ce8001a21723001a2077501d806fc0067f95b007381b501cf41eeb01cec1ef401cc01ef50019f92760019f8064e80067dceb4072db76ca5b04072b072940729070ac072953001cc94ac07313e200795cbc187f00791c92e1b292c100789c8eddb292c1007801fa7006fdca5ed40720b6ca84a0406ffb5ca64a0406fcb6ca54a0407206f82fe01bdd1f406f7b7c953a040 0x107d906bc2ba80759c283a072b81fbc3bf075b802150901075f81d45f06801ee80acdc1ee60e60a2a42b45ac1f290a6fc4d84c419f2066b42f820fa12e064d81bf9003945d44981ca41eb0a7d14ec1a800aaac5f029f30aba41eaf0bad82bbf0af8c2be50a5a41fb9074d41af90730b7942b350e40a2ac5d019a10c19e7066ec2e7a1310baa86fc3c419b812c0a29c3b6a5201002aa917a0accc3885987942c2b06be43bc2e02ea80ba98dfcdf85c42f01c6913b98da54a043b41c89002aa71780ab942db71241230c2965502e5d520116106d1210acc02fc3845bc590197c066dc1aee07c885b81aaf1380ba943a400b6d44840365d5011210b7802ba21aa0ab882e830b6f81f3a06ac5da64a041ad2f42b48b41c87cc19200fe06aac3bc1aac0acac8c41aae0ae13307cd48c04e01d28002e02db20fe0aa885cc1f6a0ab802b7c106b0032151c10610fc072842b2b074b02e82f01c05a86f44f8197707bec29ad06ba4192a071841aaa0eec8eda4a044c839400a0ac2a7f1700a79c2abd1a800c8542046981c7e16413400d9854042f02e7e0ac942a03064803a01aa60e30e0fda6109044b8a07be81c3d009802d41fc1d6e124241ef9070f0007d8829e20a7902ab81780b6a8684600a97550418660ca9538042ea5520153052813d1a14e60097542043e438c4b44ac2dc2934152c01f2c)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x4681cc41bf20f900c07aa01ea91e10a9dc30eda648044e42ac1ff6775005281ea613b064882d2f062a82e7407a9c7dc8b42ee20adbc2aef1be1e01f40a8f46fc02a590810a380884ff002190c010b30b57b42211723a812e0a5dc4d88b6a3b692815ae3ae42542400607a884dc18fe062982e7007a8c7cc8a42ebe0adac5c85cc036991010fda6380428bb00a863204fd8036a19415a923f420001ee40b7f02ae00a8a04e82aa81b1067308b08b84841ca3079c829261f80a807ad018a1063e41e343f11bc0ab902aa407fb86d01ced2c4d080fd0b31420778c2c02c45b45b865a83ff003c42e194a010a3b8eda6a056b44d40078e01daf13a147f3aff6a68107ac4192b0ed1673fa13016dfb25a81072881a00176066bc1f6f07fcc1dac137da65219047e01981eae0ea16407283197b52c1003d028f01f20e1070cc5c868c1f680ff428002df107ae48d42bb3074e030848c4a44b02801dd21a70accced0192b06c8c1fe3001eb80b7c02bb2074dc036595011b60ae9c29fb2781b90aacc6902b3f0e012d6be3490b9f03a4f8f176a52811419a80eb0f00acf01e81873063ac1e263e30aad82a760a0f86981cbf06ac02bac0aea002dd95010a106ac01d025a45796e53f007d8d5dc01331600a2952da1b042f80128072982e77066dc5d42b763be1740bacc2aae17f07dd82dbe07ac82db8 0x45dc5d87f08cc2a7916d12f2690bbf82bab5c5d4f0639871fd7b04720b9b428310a3e42aa10ad951cc7d84b841f406c9d1c46e29cb546c14610eda748049c428f90a6d50d0ee4006307afc2b281f707b805d0c0638c41fa46f7ad0a0b91c06b04a08c09982ae20a6e869c2b6416a505c81a2e00a9842042b610a6c42efa0ae9c28f51f200ba8760419391f722b0a9d02e760a6b01de01ee3b63b40a6c90e10ec006007af05c49064e02d650b7f42aa70aa8dc8c1e31074c84a80321cc8173223c2301bd1f82640857eb37c07ac04b02f250aeb0022f2630acfc5942aad0ed984805cc4bfc29ac7361b50a093fb254641005f06a429aa0a69829ea0b9e02efb0074206042a1d020101807ad02b3913f2459c1eb522523b0bbc02b7d0abf47b07b82aa70b0fc2e6d13312e1a27ea0a0843941fff07aa42efe0afdc2bf10ae9473680065200040254814110690ddcde1ca85fc1d6e0a9b76a1886416b41212f1c86ed5b041bef01307abc2af81e712e17d0e007a902ef90ae80d8c2b3413a07fe840afb03ae992010afc45841eaf1ff2350bba82b771287e40b7bc2aa10b99dcd8cc41feb0fe075a83f429e7726a62d91b046840401eac07ab47f48cc2ee80add42af51e41e50a9ec2e650b8a4512b12617a0bd07a8508c2bef0a39c616f6f80b01660da86480420bbd400adec3ecbcc032a1c01) (cond (Nat.blt j 49) 0x1077d2dfb552810b2e8fa82cae061f41f6c00fda57048a6e3e952810a890006707475f07206907561c07a07b0641ba2b71663be1b71c82499cbbc41fb34eb09d1400b8424048dee3b552810a7c4006407107c701c95641dc30b0c89d0f986dcad1d9058cbb1eb418772f81cb988c023a93fb0b2b8688006307061b077652701d4588ee86cdd8c1db61d09478ce80dfc1c7f001881bc1b41901cc1ec1c9a5c1d9845b0741b52b21613b91b200dc853040361d441760076ccba06b8fc492ca26d2003b5d54123f15ea018722f300da82504b808a83d95420904ffc6f4de8de41c79001a8d441bc1e0e84fcc2ca6071d80069301b81bde077407bce8080b3ec8b029f73f124186e00eda5504007206a0693c8067281b01b5c0753802dd888100b862604990fa0019080011a42203f93f437b00ed954049d42ca1542910b048d02cf42250a7c0fa9db695281061984f0010198025509c100306473b0062b300727a00723100a68287800c26000d27800c23f00b23f00b27d00f6c03ee1d0100e64cf403c600ba9530403c287100e0ad980342eb300c07bf00305c803090b865480402c9dc02888c0247e40207e80207a80244b802c1e6300a07bc00302bfe00c12500c12600b12700a0a2f002428bd00817f0070ab9c0182ae80050b0ac0102c7a0030ba9c0082ea8001981ee207b8c8c02b67 0x10020c2ad0c4014307d2870ae07807907b0b93e300607f0b87a600638021508010050ac0b65438040141b01cd0fc0102c02cec0030af0b0d40081a48c400a706a06e0ac081e41b42d4ef828ad0b3ad0b0008300406c06f0b1f42a2f062a88dc00ae0b21b076ca84a04fdc78ca942c63001a818c1981a42bc1f0be8b98823e00d9521050d80365094178406294036a1141a86d94b047c81f752610aa900065782881901801f428c19c1e832394323b40b2ec7888bc5e02a2bc8da54a04007507c07a0770a10720620650681e02bd1d8e1082810788cef42e108201))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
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
        exists_eq_left, v292, v1708]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
