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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,true)],[(292,false),(1708,false)],[(292,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4250c8601004f0210c8601004e81d0c8601004e0190c8601004d8150c8601004c429084201004bc21084201004b41d084201004ac19084201004a415084201004a82cc84201004a020c84201004981cc842010049018c842010048810c8420100300fecb40400bc4403b72c0100500edba10401003b2e8410021000f60b500dcba40400f400dcba10400b100dcb920400f000dca97040000009f0403b6e081002a80372e081003a40372a1c10039c0372a141002900372dc810038c03729dc10038403729d41002fc03729cc1001fc02a61d41001f402a61cc100707800dcb640401c03f6994100500eda650400b00b300dca650400ae0b100dca630400ac00ca8660400aa00ca8640400a800ca8610403402a6194100b00a98630400a200ca7640400a000ca76104006800b876304006600a87610400647c0261d94100189d0098763040600372d481001dc03729541001c8032995c1001c003299541018008765504058021d94c100c00dcb4204006b00dca430402c0261d1c1009009874504030021d90c100000023c100dcb32040000001f040261cdc101a00ca625040000000f04021d88c1016008421204050019084810120064210040400150850101100832120403c018c848100d00632100402c014c850100900432140401c00c8408100000037c100000cf04000000bf0400002bc1 (cond (Nat.blt j 2) 0x1dca53190401f39864319040178cba92190401b9edc6219040266269dca621904022e2299876219040265dca52190401b3feda60904023e261fdca60904023c23fedca6090402241ffa987609040166cba95090402201fb9876509040234237dca6409040232235dca63090401a1edc620904022e231dca62090401f61f198762090401ef987520904022822bdca61090401f01eb9876109040227dca2109040173dc62109040220ca621090401a598621090401be0fedcb80401310fedb980401ba0edcb9804012d0fedb880401b60edcb880401290edb9880401270fedb780401b00edcb780401230edb8780401210fedb580401aa0edcb580400fd0fedb480401a60edcb480400f90edb8480400f70edb5480400f50fedb3804017e0edcb380400f10edb8380401b90ba42180401b70b942180401b50a942180401b30b842180401b10a842180401af09842180401ad0b742180401ab0a742180401a908742180401a70a642180401a508642180401a307642180401a10b5421804017f095421804017d085421804017b0754218040179065421804017a0ba32180401780b932180401760b8321804017409832180401720b732180401700a7321804016e087321804016c0a6321804016a07632180401680b53218040166085321804016406532180401620b432180401600a4321804013e 0x4036433fea9876904036233dda9876904036033bca987690402e7feda659040372feca659040370373edca65904027ccba965904036fdca8659040278cba865904036bdca7659040274cba76590402eddc976590402ebba9765904032adc87659040328cb87659040326da87659040324ba876590403222fdf9876590403202fbe9876590402fe2f9d9876590402fc2f7c9876590402a3feda64904032e331edca6490402f62f1a98764904032dedca54904032bdca7549040326329dca6549040277feda639040322325edca6390402ea2e5a9876390402e82e398765390402ffedca4390402fa2fddca64390402e22bd9876439040269feda6290402f4feca6290402f22f5fdca6290402f02f3edca6290401fccba96290401facba76290402b42afa9876290401f6cba95290402e9dca85290402e7dca75290402ac2a798765290402e3edca4290402e1dca74290401eacba742904022bedc64290402b82bbdca64290402a027b98764290402b7dca542904027798754290402b3dca83290401bccba83290402afdca73290401b8cba73290401f9edc63290402a62a9dca632904022ba98632904026c26798763290402a3dca532904026398743290401eddc6432904022198643290401ebfeda619040276279edca61904023e239a9876190401a0cba9519040270273dca6419040271)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x52c729b552c1012bf2b65928100edeeb65928100edaea3192c100ed2ea7152c100ecaeb26128100ec2eb21d28100ebaeb21928100eb2eb1d9281011f29b1d9281011ea9b255281010f661e992c1011810ee1da552c100e8aeb1d8e8100e82eb210e81010d661e98ec1010e21da94ec1010d90c61da54ec1010be1d254ec100fbe19254ec1010ae1e550e81010b9da150e810119729f58ac10118f29758ac100daee9758ac1010ff29358ac100eaf19358ac1010e10ef29b54ac100e9f19354ac1010df28f54ac100d82eb1d8a8100cfaeb1d4a8100fce61e98ac100ece61a98ac100fbe1d658ac100fb61d258ac100eb619258ac100fa61ce58ac100fb0f9e1da54ac100f961d254ac100e9619254ac100f861ce54ac100e8618e54ac100fe65690868100fde0e90868100ee61ca546c100de618a546c100ed61ce486c100dd618e486c100ec61e54868100fad4e10868100fb1520c868100db661a982c100dae18a542c100f88f97fb729a4100f8fb72a1a4100f87f729da4100effb729da4100d8ffb65da4100d87fb25da4100cffb725da4100cf7fae5da4100df3f721da4100debb721da4100de3faa1da4100ddbf6a1da4100dd0eb772a1da4100dc8ad76ea1da4100dc0dafb661da4100db8da7b261da4100db0d9f7261da4100da8d976e61da4100da0d8f2e61da4100d98d87ea61da41 0x419c2e610e010680c87438053984a62b047b02e1082010fdc8580470650630854208041802e614e0176171d0e81b9fdc7a07b71d0a4100de018d45cce0df92b01879950ca41b8ca54a042980375060452dca8498c3e4fa65d298ac126e12042607e1b43ea4c019509c11ff0b5333443f29ce013dcca982c132e7f29e810b9743805346d054320805d5298ec10b97548065d698ac108752180799484241521a60b041e03f294a0100d991000003f041bc6943f29d2010fca758047bc2948c439c000017c123c26e3223641be0fb9848043ee61601984a63b06616992c14223be743a62b05d5298ac108743080421d50e01e6543090550e982c10680fca5480402303ea2b01e200a7651047ec1e401d94dc10ca753804300ca87404052fdcae98b040437bada87a040436baca87a040526529dcafe6b0404adb97fe6b0404abe97fd6b0404a9b97fd6b0404a7c97ed6b0404a5b97ed6b0404e4b87ed6b0404e24bd987ed6b0404f64f9dcaea6b0404f4caed96a0404bc4b7987a76b0404f3dcaf65b0404eeca6ed5b0404efdcae65b0404ea4edca6dc5b0403f5ba8d95b0404e64e9ca6d95b0404ae876d95b0404e5ca7d65b0403eeba7c95b0403ecba6c95b0404a6876a95b04047f987a65b0404a2876a65b0404a047b876985b0404b7dcae64b0403bfba9d54b0404b3ca8d54b0404ae) (cond (Nat.blt j 6) 0x1380150c981854a62b0773aa568100ca850043f714e010a553c872a049b404200eb0bc12a2602ee1a432c4325a624a26c0e40a30a600ffcbb43a82ec68d1cc4a48fca84cad0849ed4b10954cd0c56943faa52010fea95805b4ae729d68134e0a4313982e550e01954a62b042e150e014750bcb5c874a06d729d28107c2630bb07a07d00fd83842c95b88c8c88ed8fe09c90a15f01d402e6110143b942a60b041cad72a12810b542080403f12eb0bc0ad17d4a30fb23100ca752043f71d601edc732904329d4a013f3521b8ca75a04fe1498032e9c410ba754804bf0eb0bd8fb09990815f150dd8ac14e74a7521760b06d321ce810b85218048ca61698ac1068561531cec100f8c2b81fc3b488c9bc494288bbce8cf948fd3c0fa53dce943a62b05d00a7545040329d081b8ca74a06e729d2813c294321d52010fdc748050982e50c201005430104190899b753a60b0530fdc84805784c753a0403b62620a10720f800a8750053dcb84abc58519e5ce98ac12a242a0730623743b62303ea5664b247e478472854a63b0419c1d6d325ce810b985480421d502010701f6985a63b043f724e01468753a62b06d31d4e811002e5cd010604330610620630640bb93ca52a0400740650680a143f9950241dc7e65b0403a636627407106212a3fa742a60b0402a1d0014e62b0448c0398e9888210e98ac1 0x13224b862c0f216b0e657a52612216a1690043203044dc4a82e614601165068853a62b06169886810b53208041aad71d0e81c74e62b04047e16913a1a82be5f62ba32a1e03aa26e3b013d42443e4a02fa4a45b24b46300b6543a62b0550e18ac11260ca7548043ac6ac2dc4993943f00210c8410f9983a62b050e1d4a810b98308042e60c601752a61b058318520a050e1486810b4310806d32a0e81b43c62b060e98828143b01d16446e13912a5b037a3681fa5200bb1782ae2fa1b012d5223e242e4702ea57b4a05f44a462056c53853253052e52cb54c63b07f9950e4112eb94c63b04dac2ead329ce814e617a0b98418044a4abc029cc94100a732306d3294e810dc984805c86982c100a532704aec3f03fb256010fec948043e255318ec100ca940043d4a0ab124752a60b05a0f30aeb9fec7a041e42bd061482814f60b94108042be5298868194c753a07f9884241c75e62b0404361210f21602763622244382b25636e6329d6810b9541804291521c86810024fc07d062010c44dd300fea6504af03ec3b05c8d883bc600654330419dffe64329041c81b05d89e802a611c107600ca84004042b2b70f60e716d0f2082981ac042a4365640f50e613426a0602f84a036c2b616c0f1b75c64b0402e9d5810ba543804be46ad1ecccc7d4aa50a4a8d4d10b54edc3183cd643a82bc2b084a3))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x4ef0656e1b11733fa52067437456a0600f916f3201f832e0f81b24ae27256216a4f4b5d743a06e35d0e810b53108055d4c61082810720750044e93751b41a522b06c1b062d3c5d403fb29c13361f23286603243f42b64a84ea3644ee5fc4fa66e1ad0fd0f00e44f73aa16811684c59941650a40f559501398dc86c46888a01a46b47c0c98fc8ad11b13a0d897cd3e19b1491a896f16e96d029884201b3c872a046a45951e0cc03a458ed5318ac1843c62b043a02d50c20195dc84a050e0842810fed9580660a986c1333b3d982a0404e75f54bb1a61771e52fb0f13671fd3e72a95fd3a95313fd4614bd5e84f967706e786882cc2d02d4eb560e00e1156c56bd6a421c842010e113b972a61b051b3c972a041dcbf8cc01d0006a692e57912dc6885cc784bdd20bc0bd4bd5eb0ec0bf62f2f33e32a53394773334e963d1c021508c10bd1370b31350dc5438044cd5329ca810e20710b54318050e1c8681012cccb52c45f05b4dfc19144b75e51bb2f1303982e45d0e1360e20fec758056f42d52f17a8399498fc8cf07c85dc2a02a42a8e881fc6997c8ef08d14904f4cd91c13898d94b2d72a5281b5c974a042e02e4bd04a85c84bc372616012bf518420a04c902e54c6010b95108041a4032a540195c743a0656988681241c004a63321711621e864916d07517c5e83b237422a4fa1334664a8 0x4b1f9d65210907d94842411f91b798da52a049afb6bd96c1ebfdc9a043fae0e0123eb8eda7a07fb588241a73d62b049cc3c0020f0fb9838043ae60e011ec1eb232b9edc7a07f5884241c75d62b040094f0008ebc01d4d00194dc0154f001158400d5900095ac008d90053f53b52b5296bb6af3a54e94354233b55bd47d1f41e51e866b2332f72b526b3695bb0f81ff5189d7cd7b579c2f42f87ac3808e47a438838c39039839c7887806fcb0f21500f7242e5d4e01b4d753a055d75e62b04041495394ffc7c0784ac56dd4edadc8bcd9578c2f06d4010c81015263a05e81e60bc67c3600b44300043100049831a60b042a82b40317fd485384fec7b06f4ab56cd4ddacc8acd856fc2e02e82f979478d98d0b45b85c0d9c2f548cdf4026150011700eb1721745ba014d5ac4a5bd4ff0ee1f51ea1bb1be5e90b422f0ba4bf3f92ab5b122933f0b61af52137b5e31e10b767733b0af5316a55b34730b33ab26142b2ef43153a621a060e98868108753180429c291060c82810b541080551d88681548621a041f85a05b05a8214c8201003947b13d87846c98e1088f909e95a868c880cd8df12d93e0dc94a19f11395d95c86e41a01a44805ec6dc484cf0029d08c11711b9176069431087431804698c9ae7fb5e811b5d398ac10bb43a621a06d7290e8198ca43a04507a1804f036a4ee1b91aa) (cond (Nat.blt j 10) 0x402610c0127e4b532146507c07a43907267d168519dcba518c1cc1c10ffb7ea528100a7525050f69ca8153da72a055369ca8106600ed434043b50c60100ed530043b550e010095430050c6582c10e5310807b7ea5681953a61b0400a66a60f2b3c982a043cc00a20a507e0a61ba22d136138160497a9dec1958d84e4df0df92a9991491bc9080ae07d03b8600853120438c7fed7260e81b5d983a047ed0947e44c05e419466a906916806a264f29ca816ca2c1c4c002801f81e42844c44cc4ecd3773796ed3fb2b377e308b87e402a14c41538721a044944b14d46943b2a16016a46640edc8580418c589800dc9810418e6369ca8198ca72a053ca7ed6b043b6a1601067a83d62b04006e0730750761261290a212813000a83250555bf06823c4732bf2a753f1b93e0e9d4a81206ed9e98e86d4f83a521a046d8fd459c02e1d501b8da75a0543b729d789eee3b696817e94f58ac133394ca53a04006c06d06a27f3f93fb4a74894063ef0da75480471ac632001ac9f4fde529d4e810da7538045feda76904006406722e4652b13f32341e310fa6d3260e8162c0fd0f71ad0fc0eda948043e53c40063701901848ad188ab82e1d520100b9834057c9500b9832051957fd2fcbd57ed0e578c7dcfbdaac03b725010edc938043b7252010ed983804032a508112c1a3662622821a60b042e608601 0x42fc4cd2984d03c018c3883c49f0cb83c89f8d0623c184e0bb1e3564003edde448048d49db8568c6d40218c0812e97a05a000a96330402590c010065437040194c1c17e50613b21b1543c42f93f0da14e123d30b8753804900da623057c96e94b94a8019480414c1d8842014c21d482011b05390b41b847b0e50e63230e700ed625069cf486c1fed21090400ed0f22bc4f333f7bc6062801d50dc1087541805d2e60e8100b75400571c691a95cf51ac8e1adc6a43e01b000ec0ef0f00e80ed2b74ee33a10991db92691f11f87b02d42b05a802a151410b257b4fd67326747160f2330aa1b46b50852108045fc68800e90ed47947b0a3082a459c2853ed9c44d4e0039002610dc17b2393bdaa55a4dfc5f8021cc48117c4e266c5363765244052315e05a8317620a046437621a04150c42011489c984623f0038c2f85e59e85e12f99a14c8dc93a9a91591cc9181481ae1ab152e60e8117d0ec0eb0f40605bb5a3537620a043d00214c0810087540048f08e800b90e00e10be1742a84bf32b46d46f0a607d0a44ef4633b722507c1386a71781721761ac002f02fc2f42e1cf802a580c13fd25ca538d9f54f4dcd9e48d0025d0c013b42a54bc32872a43846c56e437610a0610e982c1943a60b056dc7c42801f90f41d9a845b14106804c84c550e182c106e2321a51fe438520a0400b40b70b50b8)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x11692245ab57529cbd55ef6e342522000b8734042e1cc6011ff0b831080599029807e77f5775000007f04029d94c1feba959053f0ec83b2a1e0101580fd1ba96d0013f1617b153f6e95b33f36e32fc49cc44e849cde53cdecc4d1dbfaff6a6814b67b64be00b974404bfc3b6a12016b23302ea2eb0eb843804bb2e325d2812ac7384ae4a81370ec9438044b725358ac1004dc4ed3acd7a95376e15ab3eb6bb2f443729ca44c87c9ead2e4dc4ca87b0bb002e61481449b09b5b889d0b90b94b9dac11e002e1d1011bb953a62b05bf2d72a0e810b84694bd0c3fae16014aa1262f44a032626c004e44d6e3b69281362127420a43d62b045c0013613312e0f56e61291e96ea0f653a6f45b47a24b04e262000943270535fb5f90eda938043c03b6a5601390a49e8029881017387246f8954a63b047a43b12cc3f43f8a0eda758064e9d4a812700bd0c02e615012a62232a4103004b44a94c5bad6acbd14acddca9c9c5bbc9c02f02f8cdc3f0fc42fc7c0012c7784a633e0af0b50b40b60fb004a848d2b43ba5329ca811feda7210904a847fc012812552c6e65a63bc6e22ef5263722e40e63320f6fed6549043d83dcda4798077c0fe1261234b2117a83897b14a9b916986e052ed7a45a41872093ba1b975fb41a401d0c5c10f80e54fd6a75713b152336f53f297ed78cb7505d882812dd31e1bb060 0x4800a8734042e42e91c21ea592816f3663642950b054a8c5d082817fd0b8621950b060e54868122f4d3bc0062b87f0886e3b71281cb8432904f9179818018b8066000004f05eac3b6a6201060d58672061e19820e994a8143b0ac4ab77f66900a8643042c50db7150ca4147976b061ce1b2a1681062b99a802a150c10a6516be0ea58a8100a98320418302c1ac1b003658941141b2a0f54ac187a943a043b6a1e01007cbfb54864106d06e0652108043ec1d41a4036484c10b731080548801e81ed5d867fb65424100dc941053cd9832950b042dcc820162df250e81619692d819401e1061cc78879d7b5eac1f0025d94c157c5ac628061f9ffc9d40210c8c17e5777008532305cd88dc1d402e1cd8100a85340402e1d18100a865104ff81b59880218c8c100b76340402e18d01b76c95b06e1bb56c1dc9542907fb550a41467477b86d54b050a9ce9ca0bfed942907fb654a41fed965906e3650e81b8d964a0590e54ac1086430806df190e81439520a051f4c006a2e3b65a81b8ed94a045943d52b0725354ac1b8c943a0401a81a372a00fed5305897f548424100ed52507fb5482410af24298c420108431080658f486c1436521a06df258e810a964380772590a41005dd0c5482c1316520a041d90c6010a96318076590ca41dc9632906df259281000190c8417316f5433421d954329040) (cond (Nat.blt j 14) 0x54e3fb219641014b187fe00aac193d2ac47577f527060bc025909411650eb666133432650b059d5f9d5f56b45cc02e19101b84d52b0429c18215295210eba878042ea1ce0113f5ab0feb8780438828adf2a0e8100a88183200d5425051b858261294ac198a754a040359504100d654505ffdfd53941e8fb40843962b04cc824684eb67f00192c2a04640ba9848042e99c59bd8d53fc3b66120143a962a05fa43a43b690e01a4d962a040064989e49c49d09c89e09e8182400543210614e58ac100edc5404037148c100976230558401d948010076527055b4035d48c100c752304035948c143498a765a042a1d5201008753606e75d5281b8c754a0403b595017346fa3ae5e47bc2f93f32fa3f1135008743004fbcedc2e50c6011ac2fe764fed610904ea0bec18652b11fcb3ca82a047fea0b586c1122009917d3fb5d96410f900eda75040369d881008e88f89818983c9a883d54b1ec8bbdad9906c83a762a0418e0ea54a8100ba876057e57b5ca5bbc3e8025d44c100a98400610ea4ac1842950b042e10c2010b8431804a501835060becf29ca81874a62b042e1d0e01420437510a050dc842810eda74807fb544241a72d51b0404fa73a621a048e45983b69ce010bf0ba7438069d354ac1180223062d48a4fb418e106f66b2ded4c0618018cd4670b84b77ab0be0645bf497bd30ed 0x100c91fa0bb5394bbcbb80065dcc8cbecbf4bfc83e3061e54d4af0196b7235b7062f41975062fffb58ca4100dc63305cbdf951e431ec3b13b0062cd8f418f3b8ca73a04ef12e0cbccb802f72fb2ff2fe4771f2110cd2994c4ae0196b67972d5f56a77ab7e3063a51b42e1294eb0dd90d50b418a342e95ca84a049d43b72560127067f26c2763e200bf0becbe0bd8bd0196672a1b5061e12c54b8ad419646ac5664e36f06fc7e04e64a5063a0186e4664e83304a03314b60d9743807fb690a41664066d8b4e92418a24e54a70eb9858043b6616016322ec0f1d358ac13a060cd418a93363a73aa00bd8bc8bb819b2724065a3fb5886412e432d32e98da43a04cc8e9cc618828100bb018643654bf00b8544050b802ea2f02ef6fe37c24032950014a22ba0edc548040372944100bac19762e72e42e6009862304de118c1c96dcddc1875065561061a41d41d803b6950100da523041a11c0d4b0064cc688190189b9d1ffd950ca410619019b7060e82e14cadd314ac147c1ab47a4b34a62b54fb4a10eb743804019484c117f0eb821806e7b69e8137300b8324043fae6201b8c743a07aff71e81c74d52b040065a4af54cc183b396ed2845c819750f86ad67306106234182f84a962a042ea10e010ca84380418fac84d52b043b210e0156a061996a07124baed98a072bb662810eba438043fb28e01)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x17c5d019a80fd0ff761060fc1a290f00f50e30f60e01bd4169c3b29ce0173a962a04197108732080469801884041061be1ea58e81b7c843a047b77258424117822200986130419a77210ba86180402a191810b1062ec3fae9e01b84c62b042b488c783aff6628100fd955040067b8d885914987dc5f5be07068cc2cc79401950c817a300652120418ec067d9ec8e1700750019e9067accf0cfd48c7d05e9bd44068c02c1d9419231465f7161063ac75ed72f341d419e724a066e42ea18a01063d818b8065f98f98e9c8928178019240e20e30aa0ad0a81aa0019e933a33d5211f21786f30a96218041a2d0ad76206480025949c10095325057c84f018e600954250579dca5dec19f11d6947bc800a865304598029d8d0100a76440402ea1901065cc18ed062bdbe58d58c51dd6dc18fb43a652a042e428028c1f868003336e3153dc4d5bfd5fc7a42e995201edaf98b054ac02e9d9010019bb066e4cbcc9dafdc8dcbdcf5fcc1942ed5855e4ba144b6463353e92a51cc18b700854320421f9063e11f0efd1b89d8b8cfe4032532732c32d063bc02e61081061b83ae61201739065d5cad6fc18e54a053d2e4065cdbfc18a94f24e16bb575065f4eec1a22064ac18bd2f2b8d973a0402e14d016734660ac4f64a5336b8c753a0454e74e600a752305393fb694a412fa98da53a04beccc11 0x12a1064dd99419774f3065ec9f019b7065ad5e1ea419335677af5fb067ec182930ce949d4a54ac5062d401884141525460527065882a13b55f4aa50066e1c81bf15b4856e73256f37c379061d9c897915c43b72120184ca52a040068e4e941a2355ec4196b060ac197f07b20cd948d49549c196f065e55dd1b4021504812696600659818260a20a15737aa5f673a13884a621a04eecac018a17bd3694ea10de4b066ccdddeedcb403b2a5010ec98480403a03a87ac065981826065d15c81f81f55bc52aa066b98f019627a65f2734fda73290492623b41ca5b12cac0ac4ac80068c81a3037e3a639ea81964060918e81960467060801d1cc89d01978276065c95c12e802e5500107b46507a56c006432204a9819aa7a25ee067c02e84c0036a1d416fb373da73209049e88f43fae12011c6061dd061882813af3b13b04f833e4bf4fa5aa06588aa769d4ca412aa3ac2a9531620b0421cc420100dd047a0064e9fe8196856643c4b00659899c1a9ca0ce10b11acea91a8037b061fc29d9c56942e1c8601001a2537637906753d22e1b477f76972f7c193d781801a7221b7377351c196706594193f63374a963a0612a58e814361670eba748048ce9f658e8173d1e10ba8748042f80067fcdccdb819fd36d53755cbdcc575b12281ae729601a640e41f6069981827069b00258c9417b44c2a588201) (cond (Nat.blt j 18) 0x1508061fc7431620b051b10ac2150c601a974329056fee17192c146e0fb2ba5f93bf0ec985805dd00069f4fb0fa530797e9065cc183d77f3a62990e81061e13c018e6839620a043ae0c2010608018ac068e25d6992c17f1066ac186b6a117907110312d2b45f585b973a04fb52400069dcf8cf941cdfbc19a9061a59fc1bdce588681b8c973a045d4b5293233227e1065ac18352a20659440f15b4563065c4f343add4e010e112adc754290405ee3b25a0dc974290403bc7f63a43b73b1067b0ec1fd1d99b0ec9838040069b81a6c101a89ec3e05b89c86bd6b818b8062803c0becbf000c1a56a1efd8adef588d6c35950ca4100ef019d699edc19615757bd6290679419a53d1f827ff62157e3a7001a6a069a0ed8e0ac06676a2ac7e2065f0183c066c0ab819aa5a84f2691f819a837a0f416a3741418b4061f1f537621a052acfb2529cc6813ed2f45340853108054d4006206690a942a1d98aa1ef81978060e019ac2aa5a15caf019e046a0d4d04065f14c9882c129e00ec0aad4c12b5bd003b43af7c19a12a24670628419bd0a57633737bb065d418350668d6853ac192594a752a053dcdb02ac197c06880600a9733054b179d1d1bec4551d54bcaa4197794a521a054c9d82c14a13e100ea82a019ba37e6fe7342803a93ae3ab3b065ed4196f060bc197d57b0a70a60649c1fdcf49fc19a3 0x15e11b93a2da752090404311260e07e43f407a095fc1e0bc51b47c589168c006b850d10c42fd7f818356a15989801950d413f4076078060e819f4062d1ba84905b0192c063d0186808621080550d886c1191842dc250c42014ea0b72b24f206a1b323426f0cbf8b9a0e588681010ad0c41a42802c4ffee0fb4ac133a33b001abb42a4284274290b72e85f6060b59e4e33d06495505882c1087410804183f063acdb16941bc19b71b51b63eb06acc1831067ac18ab6e10679c1a770fb1b9975a63b041c32dd4ca410ad5e80710eb7548047e8fe32e5cca4116736174a631a045a03fa125cc681eb7fd6b045a03ae10601fd63109071d758ec11b9001aae3f94223fa0640aa7fa06690186e0f07ae00eda9405ebc1a6b1ad555855a43b65d60100db97705e206b75d64b0463ec1018f4062f018306cf4110c4f0ffc18822e12e506898fa8182e7a00753407f5065fc18690608419bb061ed7a15dc906320006aa0fd0fd9e1a853c0a47f4065f818680608019ba061e84f049179d5d819a4207062060543d44f9600fecfcc28dfcc197d13fb590a41a75d64b05585b06194ac819750698c39d6b97997956cc19a11375e4121001aa43f0686914e158170a07f0065e818642b1065d01a62622096b57957916c819a06205e3120001aa33f13f33ef6468d4dc1fdfbc19790618cac1e941a61063b41829)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x590bb121061f41a37063ddcb41a33167060950d5aad9806bc89425265b90665f15b81f55f3063ccc5ad5394682320fa42f5670bd0be0bf3b1001b2447147447047844599836906af02e8480187c068d818f672c068c81870067e818e463f061d9b881ae47f26aa2246674a820ec771d0ca414ed3b109543180428ae571d2c15a7660063b53e82065ad1913f0ff4fe0006c801afe1620fc06080d886a8880eb14618828195a731a053c4006bf41afb471469283e41869067cc18bd13f7fd33e33f6a31a71fd26795a743a06629d0e81ba7ed6b050b54850f402e54c0117b4ab0b93108054e18868193a741a057dcd9d8d421504201001af406bc91851891811a11904d883390aa0f0061b01a2606399bf01860067a818b432106791fd0cd85f87d018b0062b8029d5101fda742904cda74329042e9d4e015715a15a423147957462f16c2ff32b66e36d170433402a0dbd38a56990e8106e0e74a136db5ca73a04043b43c4390a30e9628060fdaacbe819bd06ab41818c0ffc5e81ae72d3b4a38800a8747058b179979d7a41a36066c819621f65f3b74c62b059cc5e8417f0699da1a1ec7f65b050cc3b1d0e01167010f03901aa62f5066e065f107e0d8a17d988c183a6a66d8ac5244a85e99929d358ac1167010cd0d10c8388bcd93795b2115f84a1f98fd81f16841e96956908a96a019ac5e3 0x4dec8001b6406d892c12e12d869858018644740fa4419765ff06c881e0b06c901832371065a019a21ee2645655f86302346755fc63f5ec1ae2370087432058f49c1895afcfecdd15b49c57e01ab5521272273001b624b64ae3c4f81b20076243e098878825f62326731ac6be001b614b54ad38785b8468c4f418614710f7065cd7f01b802a5d041062b01a3606480e88980667f3773a71bc0fe985805785aed788dbd9b41aaf621437620a0529cdd01b226b456236d00e9744041a63378b8e943a0404af4a94a74ab206ec196d13706be41bc02a5d4c1675062b1be05f0183a37c6e0068d86856f96f58d50f57ad6f18ddae002e5d50106a8cd9dad419af4a298a543a047b13cb29ff5ac1063ec3ad50e01ebfca5a04006cd12801841a03a84c018a0068a818f400ba983048cc33c03aea50147917c1ae608899c4efd7982c8006cc41b2f06bed1f91f44b59b018a36ef061f41a2763b1e1664785cc194dd81ae933e068841831372373065bc6ec8c4ea91ec6bd49e4e988681141c4ef50e18868167256e71d0e816295355d8ac6c1384d91509d82c1068a4006cb01af647947747816e128060b10f0388e9579c18780688818ec062901a3e063f8ce4196a22c4b5239432760b05d0f58ac15b2b9c754a0599d6f40210c4811c2a14bee575d2c166652b4fa520518320a04006c941b23471479) (cond (Nat.blt j 22) 0x1065881b74201928066d019ec6bd063d1d8019302364e91ec12711b801ae2065f8323809b943e97d84e84bc0293c01ae106dcc7066cc19eb6bc063cdcfc192f6350e20ec3740eb1785220094ec4ee1418f806ac819721ea6be3b206b81aec18f24e798a653a059ad9b41ab506dc45066c419e973d064b436330e02a9372dc75329045d53fc0193a53ac03ae610106db802a588c106ee41929066b4fd819ef4e2983a21b043ae0c601063941a6f064e43f99941a750678dad018eb7376bc0f11271311e6013913a13986e85d018e46fe069b819380ac3bd06cc029419419aa5d54d9d41ae2068f98d818327ae208b03ae606014be1f398a721a055e9ad771c84241069ec1a71b54c72b06e3150e81788ebfdc5a0404bf1b316d061c52841f927819a3319b81a373a46f762f060ac18bd0699c1931081a6d6b0281aed4b1060c418670f40138d2f52f05b019ae37d06981aac18e272e35acc01d509c17019a1299b01ab9624386c4186f3b03b10635f25f1b9edc5a06e7b69681c54d62b0695358ac1b9c543a0578137a457193a521a053f01c804b44b654590197a0d9941ab212d068b818b4068f877a60750fe064a06a818683aa06699a9c3a8df8ebd584e8c1b95b0e95e069b818ce9ae3290e8153a7a37e7001b664b20c6a058818664760fc4c19786213732666615ee00984360431ac627 0x4ff41aff3f07e106b9c193f6f707706fad985198b9968d19cfe16a2d7261281a9831090518c5e818ad3bb0ba3f222f0668d3e65729d2810e601e521064b41ae70669c1ba76c19e70658cb099a54e41af517e6f35e901489481d528521062d01ba66819364e4067f81962064b01ae606699a81a88416e4607bc06b882e14c60109990197f16c6ee06495dc54d01ae93f806dad64350ab0fa5f501b5264fe06dc0192a06b9019a46ed06491dc025330fb21167e6a006ba01ba46019341a86e22646e3001b7b525693f5489bb01ba35c19e31c3c83c0192906b8c19a367d67f06b9c1bef064fd0b01a250648ddbe5a994a81067e8019480c142b7b7064c4193500da96104036588c106dac5946910943bd6e0694e80fb12de5ce886c16ea4c1960677069d87d45bcecd6fc6803c13b96bc5e40513fd3e13e53dca67706a9c18ab06df51064b4fb018f706a84196b066f419f56e6063f5da4ee01a7b064e41b696ee62f13352f547620a042d8fec7138185893fee71d4e8123bda7542906629d4e816385ae06584c61502810b10af00e4f1063f41ab7065dd9cc18f1069ec196506ddcb067bd1d43f56b04a80353c13ddafc18f67626284a706d8818f0069e819646e712c0d9c01b762819b6067b818a6064cae3b71e814eb1344f812813b0fb00b4ee4f1063e81ab4065d19b99c01ab8063b81a78))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x101256300dba91040441af60117b701038192a00f561064b4038193200d064d4030193600b065a402819a4009068bc0201bec0097655040181bea37900506fcc0101bf40033f000333c0026fd001b54e14c14d01bb606e881972064f0193006390fc41a81af606ae81a2e067d8196a0659819b606691099fb01af2411ddc8d5a1b94fed0ac980962d17c4285b60f61c9d8516347056d5ae3ea0b97318065d298ec15b1524dc9732904ff1484006953452c530064b01ab606680c6ff23c06ec819819620c9c818e0422064e01af2066c819f2065b8fb51cd59109d8a5091fa1b8451783f706ff90ec1a34065981ab006df91b86e15c91b55b5c973a04c81bb54845bcfe93fc006ea019d4a94b94c8192a06ad0197e29bf50941bb0064067c0196c064d81af0066c1f99afc31765b0062f819604203eb47156262742223a3f543945206ab8246c1b657046b0e3065e03b43c4fb50f0fe50f50ecbfdcf0052906653152b0c18bd06ebc18c193f3ff064a41ab3065f496fc424067bc196b064d41aef066bdf95af8021d4c011745ae0ee06899bdc192e77a5b50c45af3e946f56062542006c881aea13b4685652fa0bf0ec066a19e8052f06452752b52e0649c1ab1065ec76fa42206eb41841a25065a5bd8192d7795b400875120545d882815ac062e4193b3fb064c41aeb066ac19eb3e646c53d622 0x1073a11dc1827068950d325754ac1c95d92b0403254941060b82a550e01dc9210904fc8d063e818f8843921b041c213f600b743406df218e81dc8642904e065e8cd52baed96a04fb805b90a606e075072bc1b60065061b108d0940070cc1f56e02941991cdfec1cbe0614040d0882dd90e01063068a81cad001c310a307407b07206b431650b04190ddcebc02a5cc814200619c1b3b06894300a8732045061d9843e001fc1f41c5ffe1e990e8106a891a1cc6542c1001c2a07c0795b45af062e82a190e01065b419ff0ba643805c36f0eda71805a46732700a871204c9418b8063a2e9bb56c106d94efd080187d001c240760670680755a90708838c1b4189e5ae07344dec1b7c061981b6c60dacdf802a5d081071ad64637eb06543180402550d41060e50cc18670b7431806df255281b7c864a0474343a200dc9610725b54ac142b1908e10e54ac17bb0a84318050f002a19101064ec00685a2481a818419cfc50b019be3eddc9520905ec5fa50a10e41be1064e77218ca410a8631804006fd0199220cecdb889c18381803cd578065709937254ca41d95210904f808f02dd88601001bef2d30617c0369d90142e070b019fc00da76604cd0d9c02a1d0810b8741805ef4182b069841b33631950b0419f216d0036c193300c06aa80395c03b72620100d06ccc04850678004c28819a3) (cond (Nat.blt j 26) 0x41d384b60a4310805bb5ef10e9d8a81b43c92b053c419f200dc9230419fb2befed921904afcdf000729c3e42ecfb90841d4b0c2070dd4e1ff41aef001ca60e90ea0f81650f6630074281d0c42010043102042e0facff82882dd390186c0b2063a1d2a54e810b80eb8748042e13c1ec41af8069a019f600eba8405d25486810b841080509aea7b56c127e438063d00070dc1c7d0ef0e00ee0e1622071ec4f189c3982dc2ec3a83b038d8843902c4f90fdc1ec1ce53fc0b04bd061841865072ed706a069d41d264b5501aa506afcb9d2a01ae9743a52b04fccb06ff81b7e0acdc52109042851d0192f4b13ff07fdc96209041ff25b64ac106c46f43247e060e725bf56c14ba066e82ea18e010a8620804daae1b14ac12ba0eb864807aff26281002b17f02e03841cb006af8183a874a52b0418ff46600d952304842a0618018300eba638052c4d8c19b10ba864804012c5f7d96210904fcc1f10ad1943b659201002b97bc2cc2902f04a42e9706988c64f850e432b5dc952190418f706006fac183b3f006afc0070881c680ab0a60ba0b80ac0b75f2475581f0ebcf881981cb03e7681ed2a0036e9cc1501a3d4f81818f7782e190e01060e002a1cdc1681abb0eb8738051fd280fa50d1ce5486813e03fd0028c2c97b02d179c2c42ac1f02801a3a450c50cc01d90d010763108041a366401d90c81 0x1b8c643a053c41c334b2066951e91e14bcfcd1c01a656c0162164130136469066801c6a06ba02a548601066cc1b670ba8718041a62474613a5925486814740e483a641a054a54a94ad1d0013167713d13667213f12e1270670ba06b950ec5630194b51901d37201ae306acc3f418bf3383ed0fe4bc4be0f70b20b30b4066ac2e9cc6010c2990c6010aa4fb004f04ac4e99bc4cc4904a01ab00640b706b882e9d9201a76d95b0430f83330f94b74b90ae0f2468071814813cc1afc0640e90eb4f70f1a7d964a04066e67012066b13866a13512a13712c060072d02cc1abe3fe071d81c74071b81c6807190b06bb9840943d065d12ec1fbf65486414b4b86c95b043add8a010b2a4b762a0403ae1d0106bd4ca01c03fae92013393b400ba8660400fc127666072f04b84899a04a44c05f41c6641142556f06c9802994801441b213f50752108041c68071b02a41ab200a9646041aeb694a44068bc1a2d062b61ce94ac1683b6a0e01069fdc4f4473424001cb61276600fe12a241c6806ba121fe07180a2cffc1ca6c76d95b055a11bcbb81c7f067ec1a250638da9823ab2ec3ad067fcd0198048c1c6406b8801d90c0107197fb6546414aa065c190e546c1065b418b543a862a050ac3290c201005bd8e01cae6370ea12263a0f6071801ae0287d81c38b3c762a040371d8413f553f06bd8025884c1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x469c691af85ec689afc1d331f41790700af12206cb41b41b858c1977071f419e93019792c1a79baedc8a050a05814a803b655414f21374ba5f60a862180419fc0c1ca27730074323057cc19e356d01addaead3258e81b4c863a058e548681c86d52b05398016f0aa3600ab160068c4016e17217c6af1681641e96ae1700650a40f706c801ca24a1562075d01b3200a653004c073843b294e01075889061069c003ae9d010eba71804dacfac5066d84b0306ce13fd4f12a84ad094484192c067a01c240ac52bb84c52b04db55b4db001731680fc0bf069a3fae196414220e00f8005985d058c5c84f03bc1c7a53a06ca850b40d58818f24f3069a83ae9ce01072dd1e01d6b701af706b9d812b5c39c3814c401691720c1c786c1e81cee0ed06be029d90e01141d4da82ccfd41a4192f004dc59058c5c1aa05b41c76641e01cec0eb06bd8900dba8104fc4ddc74f20639d60670ba76280429d88601071064aeebb61e8106ea90a41bf0fed86590693618a81004ec5984f4591a8423eb4ed068ed1b81c6f0710e40669419a706fec3bd14f0005945a04e99ec4d04c06d5a8038c1c6e52e46d07006bb9190e5366392819a4066a81bf80a0068e14d0fdc5093bd4b11e83ed4e12c018b6004cd9e99e59fc6d04e459c38819a506f06bb518cd638394d5006bacb5220ee0b00f14af065b659354ac14ef 0x124c00c7653041de106dfd5d01975137581c2106ffc1b39066e42dd8c2010b76408041cfd5bc3dda950e812801bb5879c41b10bd139074beebf66281065c01ba80fba6380401e751300a6524042994860176a1ac001d731bf1e41e1401da900cb761043ae9da011419a90eb76480460b90b80a6520804efbf6548241006bc6d86c81b2b066b41cef5665ae0658c29d50e01006ac80ec76480419a40668803b25d010eba648042c419600748bfb254a410021e0065800086f41b33005067e00101bb500306fb00081dbf006b06c46e9bbc4d41b600a37c4a8c06ac002ea1c41063b4706d074c4e941dec3b206ad41bef20eec1ca9085dc3ec19f9072dc1833006e06c040a10e0074d02c0192e06788869942810eba2180401a717c1a82221ac1a51a91b56ea6ed1b207e1c1aab0693ae98521090429d8820137f06fa41de600763150539c1bf04ae0643ba0ba074b84b41b384344ff064a82a81926067b4c763a04196f067072bc1c3543a852a0419d1b401ad6e71af1a3501e02dc4a81b3507507616b066853081b23532064bd0c4dd001a01ae1ac1fb17a6e36e64c1dc2d84a41b3407407516a0668125aa172065f81ca467f06a881b320a247420dcc1aae064b968c1bb20bf4ac4e35ff4b0370162632950b041cab7a4142f505cc8281417520a069cf54ac153f01b84cde12548681066b13c00) (cond (Nat.blt j 30) 0x402dd90810b764180419b60feb648058dc3fb29e0106cdbb3f662811a6b6ec85a0592148681dc85329041bb80ba853804023f20b7734428d023722822c097e41ba4073e90e189989c1c2206ff86847bc5a81df41f01f71f81a45fd0029828901ce06e8c01d909811fc075f01d7a070801bf417b006076cc0188ac1be400607c4e900522c53600407a3fe00507957e0060788c0188a8f4b80052294f000422100eda950400c18c0081d1da56d001f876322f22d226076f81d01cdd9c922322023076876522700dc9530419a7066956b00299510143542f0600612802e9d9810738c036a19017a8281d20baedc7a043801bb143307806f9448fb63e56c107a067a01d28072b90be93614a814e6001bc8807fc7f81b41b08901ac8a0b065f9da994a8100a650405879900a6534041dbf00a620005e801c36f952109041cf7076843ae88201068b81bbc0fa0ec76380419e9ec7f95b043fae8e01074fc07c7f87b47a01847981947d5ccc1d645ee075d81afa4ab3159c757d1bb1b61710679019ee173007632604406db41baf0ad0a76318056d56edfac29cc4201061d41a67007ddcc87b9b747a4788791c72d1f10c6dc19ea073c15e419e0072d05b86c929c85632d5f52d41d605ea075c81aec074f8ef42882a04991b41d20081bbc5b31ab1241b35b91b401c06df42f45996dc01e772b1f8 0x4010307600ba854040101b818e3005071277da854290400c9d979854329040081d55669001a8a8c3a8a81ed43a41ac9c83989e83949ac1c01bc1c95069070f41c390ba7638041b76101e7c074e87ac1945b6e1b24ac11be6202395ea1f51f60a906bb4329cc601009b81c09fdec899c3881a8f06b1a610c4241313f08d802a190415fa070841a3f3365508241316420a04027a7ad0e12690bd0bc2710652621e9117deddb24ac15f81bf86a954a057846c07b41ae6009202e81a1c23f74189ea47d17c81bfd068f57881da963e06b8c8d418b11ec738521a0402ea1581b85c92b0400c9a9923b2627a6273631632069a42dd8c6015f15ef009c03081887f98c58e01a37002075e0058999723706006826d7a226f7a7782c09b098c8e53681bb313506d8d10b6521804f075d01a60fd95329048a803654cc1ebafd9b057a3fb54ca41)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
