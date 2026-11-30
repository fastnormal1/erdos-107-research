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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,true)],[(2765,true)],[(292,false),(1436,false)],[(292,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d04321080405003fb6d0100300fecb40400f94003b72c01001a403b7290100c00edba404006500dcba00402003b6e501003bc0372e48101f00dca94040000009f0403b6e101003a00372e08101800dca820400e400dcb720400b900d98710400b700c98730400b500b98730400b300b98710400b100a98750400af00a98730400b600dcb62040180372998100400dca6404000000bf040372988101700c9865040540326184101300a98650404402a618c100f00a98610403c0325d841002980361d8c1002900321d8c10028802e1d8410028002a1d941001f802a1d841001f01b80261d941001e81b00261d8c1002cc03b25541002c403725541002bc037254c1002b403725441002ac032e55c1002a4032e54810029c032a548100294032615810028c032615010028403261441001fc0325d501014009875504007b00c965604007900c965404007700c965104068021d95c1018008765504058021d94c100f00dcb42040100261d1c100000007c1009874504034021d9141001980325514100190032550c100000023c100dcb320407c03254cc100000003c10087623040680325494101800c95230405c01d0848101500642120404c01908401011005421204030018c848100a006321004020010c850100800c95030401c010841010000002bc1003210204000000df04000033c1 (cond (Nat.blt j 2) 0x45c03b6e5201008dc372e52010069c372a5201005a83b6e12010068c372a1201005983b6dd201005fc3729d201005f437299201005803b6d5201005e437295201004f03fb6ce01005d43b728e01004e03b6e8e01004d83b6e4e01007f4372e4e01005b4372a4e01004c03b6e0e01005a4372a0e01004b03b6dce01005943729ce010058c37298e010058437294e01004fc37290e01004f437298a01004ec3729c601008a02e908601008982e508601008902a508601008882e108601008802a108601007f826108601007f031d08601007e82dd08601007e029d08601007d821d08601007d02d908601007c829908601007c01d908601007b82d508601007b025508601007a821508601007a01d5086010079819508601007842e8c8601006fc2a4c8601006f42a0c8601006ec260c8601006e42dcc8601006dc29cc8601006d421cc8601006cc2d8c8601006c4218c8601006bc1d8c8601006b42d4c8601006ac254c8601006a4214c86010069c194c8601006942d0c86010068c290c860100684250c8601005fc210c8601005f41d0c8601005ec190c8601005e4150c8601005e82d084201005e029084201005d825084201005d021084201005c81d084201005c019084201005b815084201005a42cc842010059c28c842010059424c842010058c20c84201005841cc84201004fc18c84201 0x1edc951904037436698765190402f7a98641904037036298764190403a9ec9541904033ea9872190402efa98621904036833a98762190403a1fc9521904037fec9521904037ddc95219040332987521904033e330a987609040377fdc9509040375edc950904033832a98765090402bb98643090402b9a98620904036dfc9520904036bec95209040369dc952090402fe9875209040365c954209040363c953209040361dc951090402a9986410904033dc95410904033bc953109040339c9521090402690fedca804022c0fedba80402f30edcba80402280fedb980402610fdca9804023f0edca980402220edba980402e90dcba980401fe0fedb880402e50edcb880402350fdca880402330edca880401f60edba880402bd0dcba880401f20edb9880402b90dcb9880402290dca9880401ec0fedb780402b30edcb780402230fdca780402210edca780401e40edba780402ab0dcba780401e00edb8780402a70dcb8780401f70dca8780401ba0fedb680402a10edcb680401f10fdca680401ef0edca680401b20edba680402790dcba680401e90dca8680401ac0fedb580401aa0edba580402710dcba580401a60edb8580401bf0dca8580401a20edb7580401bb0dca7580401b90dca65804017c0fedb480402630edcb480401b30fdca480401b10edca480401740edba4804023b0dcba48040)) (cond (Nat.blt j 4) 0x4042bfed97690404a2fed87690404a0eda876904047efca876904047ceca876904047acba876904047846afe98769040476468ed98769040474466ec98769040472464db98769040470462cb9876904046e460da9876904046c43eca9876904046a43cba987690404a3fedc9590403edfd976590403ebfc976590403e9ec976590403e7dc976590403e5cb976590403e3ba9765904043aed87659040438ec87659040436dc87659040434db87659040432cb87659040430da8765904042eca8765904042cba8765904042a3fcf9876590404283fad9876590404263f8c9876590404243f6b9876590404223f4a98764904043bfec9549040439edc95490403eea98754904037fa9865490403f83ea98765490403f63e8a98763904042fedc95390403f23e498765390403e2a9874390403ee3e09876439040427fc95439040425dc9543904036d98654390403e63b8a9876290403fffec95290403fdfdc95290403fbedc9529040363a9865290403bc3ae98765290403aca98742904033da9864290403b63a898764290403effc954290403edec954290403ebdc954290403a0987542904037ea9873290403aa37c98763290403e3fc953290403e1ec953290403bfdc953290403749875329040372987432904032398643290403b7c95432904037a36ca9876190403b3fdc95190403b1 (cond (Nat.blt j 5) 0x661e9dac1017cf727f96c1016da1db716c1016d21db656c1013fee7729681013f6e3729681016ba1dae56c1016b21daa56c1015f261e996c1016a15ea1da616c1013ced7729281015da61e992c1016895d21da552c1013b6d3728e81015c261f18ec1016de55318ec1015ea1db14ec1015aa61e98ec1015a261e90ec1015d159a1da54ec1015921d254ec1013d619254ec1015b95821da50ec1014fa1e590e81014f21e550e81013b61a550e8101599da150e81014da61f70ac1015f725754ac1015ee55324ac1015e654f24ac1014ba61f18ac1015d655318ac1015ce54f18ac1014da1db14ac1015be54f14ac1015b655310ac10148a61e98ac1014b94821da54ac1013fa1d654ac1013f21d254ac1012b619254ac1013e21ce54ac1012a618e54ac1014f6553086c1014ee57188681014ea56908681014e216908681014da0e908681014c6128c8681014bdd28c8681013d139a1da546c1013921ca546c1011d618a546c1013b93821da486c1012fa1d2486c1011be192486c1012ea1ce486c1011ae18e486c1012da1e588681012d21e548681013f12ca1e508681013dd2c21e4c8681013e18e108681013d94e108681013c5d20c8681013bd520c8681013c14dd08681013b949d08681013ae54b142c1013a654f042c10139e54b042c1010be18a542c1010b618e482c1011e21e548281 0x162d24eacecc8eca2a12cb9caa44953cc5fcacc4cd4c468c5e4ad54e58c4c34e36d3bf2796713f14613ad5af0ba8638053bafdc8a0419d84b9a4c862a055a7c864a047e42e90c2014e6437620a045dc2a1d0e0101894e8ceac8cc00000fc12780fdc98804af49fc3ed3a45d4aa44a549c5e45bcaad4bd89fb714ca41009765307b72596413243603b226c6644343a05a20fba878072ea19641ba8c53b042a18c2010a86318042a190e01592a03ee90e01a4c962a0402a10c01a4c863a0693258e81edc8659058e544281639520a058c6542c10fdc84807b7144241edc52090610f146c1843c52b041d0c420156174a863a05886542c10fba7480429d88601cba7659040ba4c53b06eb2592814f3643952b0405a7ebfdcaa04063362a98dcb7a0405a3b9dca7a0405a1b8dca7a04057f62498dca7a040630b87fe6b0405b5c97fa6b0405b3d97ec6b0405b1b97ec6b040628d87ec6b040626b87ec6b0405abc97ea6b04053462287edb6a04062087ed96a0405a5b97dc6b0405fcb87dc6b0405faa87dc6b0405f85ea987dc6b0405f6b87da6b0405f45e6987da6b0405eda7dcb6a0405eb5f087dcb6a04053bb9dca6a040539b8dca6a04053756f98dca6a040535b7dca6a0405335e687dca6a0405e487dc96a0405e25b4987ca6b0405e0b87c96b0405bea87c96b0405bc5ae987ba6b0405ba5ac))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x155bf6ea7152c12c5d1506552000a97400480b87418041b9d254868123974a963a041ad8ca542c16290b43208041d86b328f94ac1021ea592811b70ee5e5011f81ebb2a196411fd1b50feca78055a978a9f2592810ea00190242846a11636406c00c84684000013c13705780109d8a4181a8c20a96806a64661f243463316047866569b716f9d787d9588b06862e2b40a3000007f05aa57a509589d08c5843fb2a20130037149410b6edc521907b70842412393aea7086c10b87108054ac02a5c401719520a04000b7644042dd8860133e6fb0109d8984cdbe02e1c86015bc3f85fa3f64386203b82f42a600ca963045bc1d21ea58a8153c0b7643807b29d96410ac1264f6eca6429061e990e810620b8731806e9b14ac173a621a04066e3fc5fb12846062d00cb961042e590e0100976470568dd0e54ac10b87438046e56b4fa57aeea325ac10fec968059a4e4275f83e54370ba871805100ca865048847fc7f46e40254c9c1009542707b148424153c16813a00b763406df190e81564526b7dc96a05238486df718e813bf9484241bafec6a0718f94ac1018e8ee0ee90c0fb0f809a1767e68ab8a99863e2f42e02b66c4c948163b6ea1964100ca861042ea1c2010ba8738042ea1d20106222913d0fdc8780419d5aa1f259281a64c52b041c42e990e0187c643a06ebf71a81edc6429040 (cond (Nat.blt j 8) 0x16b54e16e04f36e45637794b16fb0ed1ed0ab5f906172d7237211303bb63f427239637709fca94aa5113a13979cdd1cc7d44c85bd7858405ac5b42a188601ba7c96b04c84018c80c11c1d0c820107e166b4d863a055167639521a06ebfb62810f0d86e52b040276169b7c964a057949e401d0c8410e000a8742049ec4855bc5804802d0a0feca4804da29321ce8101291a982f92341f17a89d84ad289bc8484eb18c1bb02ea1920139c9c4884fc3a90949bdd9d5cddd99e59b599c1d8842012722ac43a862a06cf218a81128fdc865906ebfb22810dc874804cfc0009632504492d3258e815a262843a962a0406e60f53a06243ec1fe3b66e04764784b877342e3b20652108042e6eb726281ec92109042dd8c6010e92a8002b41ad285a806b5395ac829dcbd1cd9d51c53cdbbc2b01a990790b76418056b8c43c3ac0dc96480469c60b76548041b0eb8de32ea54a41436520a057e86f02dd0c2013e10b91f500194025950c16b73ab3f7a96410906d761d2810b541080400a17c02dd90816be00b8646055e41ad685c848c4025948c123400b7622041a82dd94a010ae07a00b962605d17d1af00ba92306ea725ac1cba950905489b84a962a041a83d54958cdd0ea4ac101243b63d0746b74696681750a243947b4eb07d16d6bf6633fb37536133717d00ca96104ba07816902dd6fbb7150a41 0x16f1ca3e62b040328c941eca210906616886c13402e1d5012ac228eca53290403b29d4184a531a04540fec7532904db8dc75a0771ff9ac10019fb29d4a41e6521090421d4860101dd0ed57ed1ada0fb8518042e14c2010b853180461fa1fefe6540907f9884241794dd8868184a753a0404634eb0b87538042e1d4a01537620a05485d82c1eda6209042e148601985a62b0403b572f42b6ab43b5675b73ad7c1c876fd6bb6b5984a63b04a8003298c41eca6329040318c941235ec62109044a4042552f56154ebdca4e9c37260e014401d90c0106a7b143373a000005f0548aa5d0ca41587cfa990ca41985a64b048e6543290550dd8ac1c97e65b042e5d520198a754a046eb29f996c1019802e150e0198a543a048f3b2950a41018c04a2629d0e811b5eca74290403e563342142d2636290fb0f21ff01db1a73e4ec6ee4ea4fa0e816c42a3f43e03b200c7653076ea5964116b676510f8e8803b259410e126f0dc9748058b99b15ec96329042a590e0100a9634042a58c6016382fb190ca41243f84b84bc9ac44ad479316520a050d9486811770049d480be0ad0ac1ac98e97f2df724e81b7dc64a0724f94ac1dc6fe5b0448000b72290ad06d0f30f2019c19b898a12a58e8112557d3a501ce064b64b87261351383ac1390fec98804188372612010ae517f002619041ec964290400fa4b3)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1013b9db8c8839c3b4b33a07b36c7684e27301f80609d1a1ab9ba01f13f96997b91c97e0ac0c0b020021d4c8100a7530042e6629d4e8161bb5173f503b43ca0e9d4a817320bc0f62e0e950681547621a04046f0765f12a900eca730403b69dc10e44b97270732f9eca654904cc0299391d902f4d89cfbb29cca410a05ff0f36ff0f22bd0701ed7fc43d6676a34f357b5e34670075327042d1b341dc391da028430ae0ab008531204c9ca07d0ea07f0e507406b012d1c88bd07a8389ca0c00eca6305fe10e59fdae53bd6edef56fd18d7a42eba9884241985c62b0610e98ac10b00b9843804c8438839c2fc2e950e010e5ba5c62b042e60c60183a521a04000eca65047e16d50e58c42e614e0106600b985405285a743a0523ac4fb1d0ca410b954380440ab36c6f4320b5dc74a0729398ac106f0790216988681437621a07b29882410b43108050012e16a10b18d0186a5a2b43c62b06d0f70ac1edc621907b71882411a0070b43c21b046542e614601a85432906169cc6810543108046012b81f530a07240853108042150c601ed7532905a317620a041f835d5060184a731a06631d5281541620b042610420101eb4fb97e18d01cd1a1ad8019509c13fb0feda98052886d55c8fd95f17f9d91ca1c89bf215298ec10682e7b4da63a042e6152010b98418042e610201985a63b04da802150081 0x1524614e9ef94995c1c6726a46e2060a1fa9f814f8ef02e9d92015a53ed009532507b654ca4162b375a76d95b06ddb656c10b65218043fb61e010feda78046e76bb26281439648521a06db6a168100c9213072a14ca41fec210906d3614e81d85ec2b040062853cc75297ad6212a11fd1384f5063949a018236b10639d7fca906b018a5217854ed49cd8c62a01f93ed3a77677a53f33f72a82a72bd72f1a609fddeddebcae4ae05d06a0aec5c05d45c4994ae85dc5d8006281880182206390a8d7f93d06ad4e93c861c7e1d98fc8a9cfb099ca8055e04a0660060c5ac0afc5e1cf0fc05e49ec5e8fd02a1cc6010cae45b81e45bd1bcae02a85d01ed2fed361ce8100187d5fd7ff47d5fb4f11a853763d060b89909f7f7259641063809fd3b83fb6620100edc91047c9d80fb0a84ae45c9cd8fa89d5aa818e01f61315203a077e5227a6061f89e4ad9ca05fd5f16e9ba9090ac85e9f909cca890dc8428116e4214b9b3d872a0405f7160089d018bb12c23f0059018685fa47e0f9060cd4a93e9291de83fb2a6014736b90ef13f32d583c8d9429847b7174eca621905d984a62b05d013d9dd8ca83bc3d533620a34ea738220062618c8498182f47067a6b65265f647a6722402e1d1012290b00b8754805c903e03f83d81cc306a0ef5e61318ac1619021690c6810b5431807b290ca4133f) (cond (Nat.blt j 12) 0x4c627065c4f2a67fd0752f806295ac54d50457adbfddf563576032b3202dd0c601017bd08c18717ed67b6a7b6d854a04c59082810b73108052e9ce14868159700ac8ab07988e9a890d884281061bf2a188641b3d862a0405740a85aa060b819660ac732060e0183042a1f5065e01d093e8d86ec5b041dc02fd06591300a86550569c182b67f062849ec8c4fb5bbc1ec9e1fbc19c1fcbacba95c429418776a35270feb9880403aea4410a76bd6ef0087631057b10890c2a1b14ec1061bdfed9b41b7fb14ca41676b6d853a04efc1b6a1bb16c106e0fea8780403faa5411c182e5a227c225416320a042dd042014a2748521a07fa484241d85e92b0405ea5ee007643604f9c02eb06e5600745767fa2677be6ae2e31ec717a99241969281a52884007643404fe4f9650f086c1064ec05737f7187e01d8c42017bb6550a41ed9520904fe90c5482c101743c3ec7ea00b8819478d35e16e353706b23e7b55395a306f6636a56b76e5065895ece265661b54dc2b0498991c9c0ef178863f800b854304b00ba85605c0ad6a95370ac10feda580402bc35f1bd5bb67fb76dc5b049a8ed96f15f132b36bc66c524348ddeb94c9ac02e9d8e011eaa76dc5b058e1486814ae1770ac1485a14ca854290405767fe1e257ced952190498cb001950c6010764318056c8eb004c6c5ac59853e402ea1d81 0x1843952b05cc6542c1062bd01b638c0019a072006488df4bf04a818f81200feba8804f76f46dba9ec5b041b6ea714ac14cb80192c0feda8805fe9a2f5061b0d474061893b8df08cdca9789cf001d90c8123606d33300964250590a542c1427874a92b04d9c18bc060d2df69928132633b3afda6e52b0402e1cd0132583a621a04c5d082810b83108040065c4ba818613c02550941468060d8db57e0187c0e14760ab0a30f05e20f63700fa33773006484cb16f0dc8cacceccf14a94a13913801bc18e2061a8182c330b7d953a042c803b6554100edc51077148424100fec5504ce8cbf65394ac1b7d943a0650f14ac1b7dc94a043b08fce9adf590e81336d64e52b06ebfb5a810019630763600e35b50e96e33632bf1fa2bc060cd8843b418e56e17235fd27543173332e32f0640619d706263d3c1ec1f3657b0ac100d9525042ad0e51c61aa5528126a060982f7b64842414f1142b143752e51fe3211fcc96432906df659281ed963290405ad0e15f96e96fb0751fb086310805346833b6590a41b8dc96a06df658e81963c21b0403320b56b5062dcac499d08cc841a1c956060e49518bc19b22ae060957cc19790bf6e36f5064f6e1b656c11ffb150a41fec521906a1b152c1b7dc54a042e190e01107bc03dbb8cac288bb88ecfd02902b9ab818b02aa2603fc2fa0616fe060cb2a18ca41)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x64e9d0681cba62090505d882810075fa221666062d09c5df329908241eda642906e369968146fca65429048a41d5082016670019e8172768065a9dd819603e53613643e86a667063a62662e062e09fc18f416e16806a0a65341390791234e0063a818ae07806198182c7b800a9832041892d41a8cab2ea546410b456c32f4001948481839521a06125486810a9621804906e372071007631005ce54868127f1eb7bfb148241ed9620904188316eb8d964a041981941ac0528061c18842950b046d41a4dcd4ac0161ea50e8152d327439521a04494ca45a0c8c6100066dc584192f3b413764ccc19de9d295a06d737064e4be8196671fed8fc18e30750f2062e44a148cedc9b9d957f5ddc2998328167322061acbec737b3ef44cfa1ea58e8152a468324062c105cc82814adf698e810b8410805e84a621a040066c5cfceb97dc185e858e418bd06f1227313b132d26848c88da458419291314d1fc02ea5541eba52190520e2066ac193e53b69d96417f225ad04e1ff81924063e0d743a52b06cf69ca810b8430805fcd0d944281132fec5109069cb146c10019a77353a45ed3374d77eb7273a732323e77762f062cc1943e082f8137060ecbaccfc4c418ff127251d4a0767419292ea00a98420419352c18240e1062a13c9791d99ed8da8ef8cb46810e02e10c601a63c52b0612a5ce81 (cond (Nat.blt j 15) 0x4a89bcc19732f27db9c19352a13ac0604fb0a2068b9da65a04194a9c19781f8067985c54f8adce00b9754052f4189fad3a5180c00b9846052c0190199588192c2f253406767a062b1c81ea0187c06806906a248d8a8c02150c01008541204bc889d505d82c1065dcba0ae02e504201a53c62b0652948681b4da53a0419c0063e01f47c8aff298842410bf067001ecb95f999a9149ae8192827437f4d3b81d5b5322ab0097523048ccb9c192d53766d2746e506595df5fbd74c7c546129d2fc9e8af15065ac19750d509d82c13807e3667541e19ac9c8b887a5ef5fb425d50e012e900654350729d4ca41a75c62b07b69d4a410975318048e7fb188241b8da74a0550d886c1531620b0729d0ca4146a006f41b18fc999f85edd8ec2e54860100b985604ad1aa418f726336e00b9654052f018ee369928100eda65054906f92b003b7184100fec650402e610816af064bfb698ca412a5064f9ea0ff51c07f0026148c100a6545053e0021d49812ad063cc18e74ef0952108058d018a06ba066ccaba9d7192c122eb9da75a07b69d0a411ca889ca95318ac1b84c62b0436950e012afda5e62b047b0693a521a0491c0598a48c12f5ac5e858946e87dc215042012ae0ba7438047a002e60d0100ba7650470b9310804c61c8281318420a07b69c8241984a72b04031884186d6a7773065d64e988681 0x1b8da75a0480b24ae0e43662a10bb242f400ec069b8197fa9754290401d508c16bd2e46bf064adcd419b5765060d5ae41a37060bee5718ac10630640a74f452cca7542904abcac02b09b151d882810ac0650b32e50e03290be06788cd82150c2014a733f27a0b4318540a042d400e432e723065c4af5f9c182f6b33e807a07c27d07b5370be331065dc206c740069064f8182e0790e332d6b207a722065c0af0f9c1ed4d82f428dd57a2f306a6b62bd0c20e82380f83212b900388cb0182d6b1078079721065bcaecf981e94d42f02895e4bc81a41b01b425d5060127a6b42bb72c066b1b07f2e1066c819dd068806adc4f85244ec009752104025cc94107e0a16b4068b88c01824062d89c0dc4af4f40e181ac1b01b41b81bf71bb0ac1071222097310804a829cf086c1b4da73a040066ac2e9abc18e17357bd32422b060841a2306095aa42e9d5201372e9cca412ef34a9c98c9b030682aa2ae94a731a05700032988c1983c62b065298868129301ff5a858381a09ac1c498d0e1486810b9431804ab82c1a8caa9bec197b2fa0676ef064f4aa4ed01a148c2a81c0a06e2b00668488419ef17a5672e05cb4e706c4bbb9ea65a054f81c41a336706a4062d9ec818a62f523d2e541c943a62b06529d4e81066894c9d82c1b4da83a04e07434980b23f418320a0660e98ac1002a1fcd9dde26167b)) (cond (Nat.blt j 17) 0x41fc2b82803a0013972c333064c0736f0ba1220bc004e1cb41b2d72b3327a30688c3d81ad88419fd777067944d17d419bf06bac02a590c106b8c1abb6f87b2060e8aa018a2726064b801d509c13a5069cc1a2b3730ac2a007356f6803fb18c13322ee33006606490ae5b82a0f18ac1fc6210904013277d067f5eb4a8c1929415fc51843a10689c9f2d3718e8156afec632904057c00d9852043fb61601061e1bf0b94021d4c012e512c72106c85dac19b9063ccba0709378b066ec012b27c063c819220770b0fec6219041a35068b558dec4361d0e01b4d872a0509dff42d50c201276001a27061ed5c4499e84cf4300b754104a8419a82e67ac4a400187956f47b00dca610448dd8819b0274063aad7699281b5dc64a049fec6429045b54e51fed761ce817a60b53108045cc00fd7626f02f773c066a9de018721ea6150e41369a9854290419fc00a6425043d83d01a29ca64329055901fa16590e8133232c32f003ddcf1bb01aec00a952305ba4bc1d8419e1771360267060ec186b063b419a90f42c527a1169cbf03cd4ec2c02d3b69886410b02bc2f51ccd42c419e62b1085210804ca81d4d8c2f41dc19e901db8da0cc8d88ccc1a300780019a5243c9cddb94bb1b9c193306b9dcf419bd76d060f5b8418670be0b85418042e5506012f60ed954a62b053f02b4cb48954a63b0480e7 (cond (Nat.blt j 18) 0x136c378006a8bedfa41a370ab3f4067d6997192c16603a200652030421d4820100ca643041a6b069ec1841ba700c9643041b2977837f766060801b27063c1dd018fa1102cc068e8194d2fd0fed84804e8418cde84d97a4036a10813a33661363750683b706412f0b712c686e0ddc01a27fd007620205dd819a82f2063b1dc01aeea62c21b04018841410766b00f206aa01aa6b94c62b04bcc2e50c20132e438720a040067981a60069c05eddb8dd5dc019a27f63e506399da818f018021d5081068bda087543804361d52013755cdb84a803b61d4137733a12a36970eac48cda02ad9383dc3840068ec5d8f81ed41a2336f402cd8cc19fd76937076b06dadfc418e1765064f4f941e8cb8cbcd801ac021d44813ac517620a042e54c6010b951080656990e8111733e0740b6332b5da73a06569d0e81134005b9d84da1d8c1b637e9064d4d810c5882c195a731a0421d0c6012e7eda7329043fad769d2810018ad064fccb85a1f8cae5ecc1a3365806dd4cb4cbd0b92bd8a4ead8c41a2d3b27a7067d4d84019484c10a4fec654906d3194e8100a6535057ecdd03d003298d8173806ac81ae5062b9cc818b8067d8d800150c84106c362087541804ae4cdd5b85a975329043b0cc43a4ecae75d52811743f100b9432042940064d01b6a32613d7303377320659021d4c6010ef087310804250c4201 0x1a74c62b05460c828107f432760b0401eb6a8069c81aec4ab062810d46ada8819fc7be3e50619819b206dacfc55a8d8802e1d48100b9756050f81a643a54360909c40e83aa365007a01b6c7bb3e27a97bd06ef419337b7066bc3e8cf41a77379b5da84a04ddc01e67b93e00f216b0b5070f0006ae8794186042f064e826a21a548f67c5f233d53c5644343b73a63b200196b1e4060fcf63d0608c1a71061b5edcef818ab42e335064bdecc1929064e419ab1e01be0ec62f23127d0065433043ee1ce01539561437b8fed6a047a0ecc186806bb018c6528325b86dc2b07593b0ac1b5d643a04385dad4e1886813f73750608838c1a720019311bc7af3b67fb069a46e189c18650649deac19a3a64c21b0698f086c1b5da63a042f1d994e1906813f23707fd0be069b40064f86dc18320b76208058bc1aab7a93b0060841aa106da508018fb064ac5d82819b4328185e32e1616215fb00edc63045ccc006d0ff85d19ad9c5e9ceb9ea419bb060bc18ff06c8418f9064a5606aec3423543620b04cad7f97e02fcde849965c0501abb06b846c8182d49e94eb018fd7a1063dc306ce8de42f9ae5b8cc9c2550c2013625801b0060ac1b323210649419775f95f50dc620804bf14b8299790fe95c2d765d2810a8006b4fdc5b59919a81828063c8192247300c6212053cc037189415f032352252a3fa37d))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41a2d377065c41b734641b61790a9177008951bc186406ac8ff82fc606ee1fe0ffc197a062804a819ac57367eca6543905aec466f2200ee061bc1aef1e26ed06ba45844a10901af5065a59a7b718ca4106f6304331ae4e97f806dc8dd0196e7f206dc01afe06bf01af8465b94c63b052d10806805a46bc6b8fa8594398d9804273791313a50019a7220061ed5b99e5fccfe9fd41bf5061ac1aeb371065adfbc19750679c1bff3fd3b90a73a4131144cdb951bc01d50cc1ca63209046f03bc010c8081061b99a99a03b14bc3c018b22300f14fd6364fc001bfb0659dfacfe428c19a31fc061dd5a99d5388183b06aa418a57ef3f636d065c41afd18032991411f61f71236660ea086431804acc3ee1d601062b9b91906aea90f086c127a33c68006be0306fd819627e63f407e065f87dc18725656707ea3f106ea8196c6b40e1069f92dc18ac08ee15d98919890d41ac28801f606bddacc1a7d4b6062ac1ba90e0081bf506585f94fcc1f4197d061c55919bdfa4fc0196b066f4dc8f8c3d50d01a8fa02855b588c006581f90eb87d4187006fd0fc81f0de4498eb4dd10b028cefc28401d8848106de1f9cfb9ed5fa41be9060cc1aa1060fc1abf063dc1939065a419bb00a6325043e9c92569886813b275a621a0654e98ac11236ad56007f066fc19e306af41af1069dd8d41f6d76a0e813b70bc (cond (Nat.blt j 21) 0x4767d1fefe6543904183443b068e01b36066d99b9a9b71884241a73c62b0469769f996c194a752a051e85e90e47dc3070c85c01aee061f01aea06fc042ab12616113143a14006de4923c060bd0d81a3306cc418a706c9c51e106a4381f6ed62109041830070c05b81aec061e81ae806fbaa58842412a820606bfc193d0669418293b247512347712e177854d62b044f50d80108e1288187f061dc19ad066fc19ff068bc1a2d6b76b36b16ad070c4e8969402e1950106cb01abaa6543290418bd4ab53513c06b940088d418a006c8019bc063a9bf81b6e06bd818d6f06e9ab80234061cc1ae1062f418af3a5065e419a9066ed3e9689ab55201b35182819e4251c0d28418e96ff684f01af56cbb4ad9d074076378011f418786ea06ba08c400669c1977101f99dc1c4606ccd3066e48c818ad5a06ab4f8061c41abf062ec182542c3a3482e90e11b11fd1a5822d22e13a46612d64bae61690ec11250716a17590e813740720034019b622f062a95f5aa11e4186e06af10a03a4187a06be8e804804c003298cc10a60a96f76e547b06bcc2d85ac4e003819b422d062a15eda991dc186c06ae909839c1820427061e01af8065c819a2286fc4c9b901ae0008754604388c6396776711ea07829bd69d318ec106bc05a0700954210450660e300eda75043fb5d20100da7420402267f94207fb 0x106ca52893c421a30e90b2009ec1901a471230670682200b606ea86840109e818c1a0612206dec19c18e5066fc19ef060a419210e909185afc2c17e468938c0279065f034b606e881ce51418819e4061a0795e80fb90d50a90c802150c8117e009dc18019430ff4a70075425041ce2009d5e063062061a11bc18f04bf067801864066e819ea0b33c5f539138dcc8388fb41afc6a26e06ba4b343c0a80d0e1d4a814253e94e606bbd722501f06ce061b0273061a01a7a34186646d060712f42c45ec38019e8061063b9388fadaf92c479819b86b843a6a006fdc1834065d819be061881be006aa92c08801ba406de9396cf6a0a810f54230f6422250e084281069f3b7184241a82c61b04026e066e4183d6c19652150e18ac146a0618119d64b70ab1750ba06789b063a12f0f95ae12ad2b41862069d078019b26b24340b967a0718aa550ca4106ee4025509810660ee0ef543610b07b6984241952a61b051e06e07d4fe52e802674154c1b2c50183a461060f01a6e070f018b206cc8196a4b13b85f5066c81836066f01a3e06e981ba406d881b3c1ec0754a922414606af8c6746ac6a200fdc630472222061ac24a4a31a31710c3b4029d5081462069e91944b41b3601006ca4990196706e841839069ac19af060cc1b3f062bc1b2f3511e90724a600b9844041aba4ad3b406e888803fae1201)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41a6677e06ca0c35ed01b7e073b01bf800db87105c8c18b512928021508c1227854a62b04ae82f02550c6014af16306b8803b615017a1a84c62b043b550e0106cb4d54dc72a041ac1b01c2407f93ba82a04280006e06ae9ac5ff818e2068f1dd01afe00ca76107fb71da417a806dc81ce07c1a3e071bc18b206fe9e00c874005d0f18ac100c742505d0b182c1843c62b045e0369d0e012b253e0620ba8438041bb3feda76906e9f18ac106e86129c86812ee1358ac122a0f58ac1a85d64b042ea0c6010ba853804ab94e1c86810953108040187260e9c86814ec24a001b322eca84d62b05d07182c10eda858043b6a0e0183a741a0614e98ac1098310805390c5508281001b3f06ef400001bc1068819c41c31061d2e371d28195dc74a04600db98104187b061d41c7d0ed95380656e10e8195ba84a050dc01c1b213fb061ec1aad1f97b7070a88890dc1afd1f7438721a050d5c87182c106abe5371ca81061983b650e01edfca9a0400699c19f5067ac19e506fb4186f3f12a0070cc1c240668c18bf061d4187306cb41c7547a061841b41b01b6506906e301ba11281c6f456ad6eb6e527c1ac0ec46773d16a23c1b806c9c6910f02cd0e11a9e9c2e41baf06cbc18274b673b12ea43c62b042c04c41b6c0b40b1b5da43a0769398ac17e47e043112c1f50b1009f01941a8812406df41a418bb 0x12ec00d975404192d181d41d81ded8b186c128b30d0ed9808041aef983b62b06629882810728c5002fc1abc72f7f2ba7dc6b05eb662e9d68106ba800e9071a5cb0182506fbd8a0193d06addfbc1b7907d07e0bc06aec03188141129754c62b066371d681b9dc75a043b660e010ed9818041ae398ba73a0662d50e81fcba769041fad5318ac198a721a07b7f2d6810b906d06e002f1bfc1cbd070f1fe01be25fb973a62b04192f06aa5f841b6b06f0700ae06ab41cbe0648569d834c85ba84a0419280664e9072901da5071a03b65ce01609072c9e85d9dd8418f775f16b0ed843804032980c1b74c62b04985ba74a041b79073101bb398dc74a041ac1b01b56b216dd0e810af3c1ec29028c00b2075f4261486010a406a8dbd01cb4063dc02ea1481064901a7e00b98520418fd071e4e77756a1718ac106dc92070f12f40210c8414a100a84230610a982c184dc72a04a842610c601ba4c62b042901c10e9c868107785ba43a041dc2614c60100291b9d5c1f8018f80729c1c2406bc002e1d40115dadd9c3b66160147800fed95042801b7b063a418e34750e98438041b2a4af001fc1aef6e2063cc1a6d7a506cbd351eec1d6606ffc03b71941fedc60907fb718641fedc62907fb590a41fed6219042071e01c7646f1300734b40709dffc007806b069a9aec1c7b062f8ff52a41ae4060a018ec) (cond (Nat.blt j 25) 0x175b643a04acc3a1d4e01539621a04182db96dc2b0659370ac1766001828e8fdb6a043fa1d601001861060fcb00d8752041bb600db756041d350e300db8550401630738c1e30078b01e2a06acc1b5e984d81d75066dc1a2706ac41b35074c41b3100fedc50584cba0186606d892441dbc2e70098543040321d501073b81df506880698d93e98842416ab0dc962804183c060e018300ed875804361d4e0175b963a07b7f26281ed8fa6b041ba900fc96505fabf250ca41b7d864a04a8c3b25ce01070de1d318ac1009743104aa8013206c801daa060c08b061c4c5fe82c40131077e81aa16c4901b23077e07cba642904183406cc1dcc19a406bf819f4074c41cb00718836150e012e52e400d8754041828228fca6429047c8ad3fb71924112b1cfe1fb88309004ac1df4069ed576e065fc1af90fe06bf41d2c06a8c1cab06eec18675c1c3166a532e98864132ea62c61b07f2988641228060b1d6e99281072f41cb50ac126fedc219041b267ee0ed975805f9c2925d370ac1973dc2b043ae5ce011b90b9743804a9baff2a68153b2ba5f4954dc2b05cfd3b6e3b65681a62c10b043fae0e01fedc109060ee5ca81972dc1b0400f8077841a68007654705ce8196b06b95ff41ba70ab0ac0ea06ba4032e99c1073de5d6992c1075a419b9681c27098543804a95d5298ac152e0d95438041b64 0x41bbb068bc1e3d068ec1cf900c420304031c80c11018af2c5b402614d813b1065a821b71623001b51ab4b81aa072a46a44e001e41633436614601076b478803b6a50100db953041a2300b9850041c2e070b17fe98b082c1feda6290418a87bc7b45fe62f62a006f41a2706294186b163065f49bc3b6546012ed1b1173006ec1e33074a43654c6011a000853210403661501062804f8e8c193c1a7428070985ecc9001b7073b5dd81a7b06ac5e901c41a750738c1abf068ac1ba5068b41ba90a80a6062ec1bb906edcac48f10c699318ac1a64ca2b0699310ac10a833b0a9fedc429046c875c8e48061d41a9519a00c620305f2211090ae668620431c20b0588a5f710e8128007395db81a7355a0f7006b81ce476d069c81a22dbfca9a041a6b072e41ab50e864380418d1e02b06ac1aa6779743ad90e0118ccc30b9753804a403c80063f41ced63f759643a057d82902942991f02e5cc601006986972e590a416c03ae5901b7ed96a042903fadd601001cb7760068fc1cad2e55002dd4d01171061812fd625ded5005fc1cafb95dc4b041cb473d068f01caa06a982190c201067c41b6b069848cc02e5d401975dc4b0438c6fedc20904b28c87b643a04a98c16a060e4af8f739621a05d6e59281300072b1cd41d7707492887082c1a43c20b065ce886c1062f65d690ec12b72b616302d9370ac1))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x7b7f2de8175dc64a043b5d4e01018c99d8cd43660c601421063a41c27064ac3e11fa62990e81339008949074dc4c8021d50c107ab01867069e01bf20c85438043901e3f1b818388ee43859c81afd6630dc743807fb1d0a410f30f4063ecfb019a713b98a621a044bf67b1d68113d007f818e61391a4138007f42eca06cbc0150c9812263b21a707a9001d4c841060f87b81b2f077f81b6106bd41a6f3a006c841bed4117e806fa41e73069846c02d41df6480321c9c114406388680032188413e4065fc6946981c67438621a0469c6d00079fc183a06bc41807797d5ab401f606f90c1ab079a81d7600954340592a5065f45d1e17b076fc7d150d60718418b97f37eb635666661007d02c81d74074a81d247b3077dc1aee069a01a6606ae0a7e1079a01be21a90ae7819306e0073e9ccc1b28201ec3605cdd481dbe1f34d4068d95071881c606335ff2988241062f5fc5fa58cd9918fc0074a1ec5af81aec7bf0ac0db0d985380585ef6a7007c01d267af6bc2c1a6406ef81b36141aea186947064b01cf621e07aec5801df3069981be2068d81ab8074801a3a062e0187e061e0196c1e717417600dc64704037189c11e33b91392a01a11a71a5284f06fc5a801ed0748deb01d6d073cdcb01b2106ccc01d88401069801bba06b9831d886011a00dc721804031d084107ad04e41e61077b01a3f (cond (Nat.blt j 28) 0x15402a3777581b71006543004197c481cb4065d96e8186406cf81ca200dba91041af906cedda019fb077acaa5a0754318041db400cba63041cbf7f023b36ea550a4106ea81a2c067f81c34066cbb6bf26c10eb072cc3b6a1e01061f818b70086323044a84dc2b06a0f70ac1069f48f17d93a802780ff17300c9203041a35638541a057ce0c6482c10e5238a8dc43a040066c42a550e01075f9fa81a2a001b2d071cca076941afd0668c1e61cb95429043b61ce010679401cdd41da2062c49841d950e01079fc19a32ba070fc1b33006542506a5950a41cba652904acc196e064f81c6a071f0193c87b965a04026812606c075e81981942a150e016b61390085434045cc021d50413fb12607bb41eeb00a8654044dc1ef707a8018a723707a98193e075c01e6506ea81b3e06ae01c36070d0fe41e599da901c324af1f907b07c0b20670601ea17a4b000a7541072e950a412cf00975320402614dc16f66ae1c58046c4d08fc4f04f439e993082c10af0b00b9317640a04023d370c643109041aa5f71928123a137008b41c2c063f05bc1c3a064f84ad2c5d6990e8136c00187b078e4fb9d2988681974a62b045902e5d060116a008d01aa8070881e353e906cb8d6ea0ab0d975380418f5069bc1c33170064de62e94e8198b753a0448ae9b70ac1fcba629054e990681cb75429042d1907082c1 0x41a30074cb2e150a41074b69dae16c106f070981ea80759b26150a410709c7881cfb07dd615324ac11b90a7543806487082c106d6b917fa54b92b05aea15370ac10ea543806153b0ac1a7ed85a0403aa15810fea76807abf2628100bbc2a0fd81f6d07da7fb72164106d99f8828400000bc1062bc1bbb06ea41ba7073c41b01ced7b406d064581a2b0698c1f01df90600dc873807fb6a5641341ce906dfc02a1cc8100a873405ac43b69ce01673a7dc96a07fb714241fedc51904ca62c50b0698b146c1069b4b7347e40a8310806a5b14ac1839621a04007c94afc1bad7819fd481deb06e068d4192507da418a106cdf2ea5964106c064fdefc36190e01073affb619641ba9dc5b041b7fb714a41066da59314ac100ae1eb01ac187a06dd01cb8601b3006dc9dfc1cba06e99707d881a3207888b801c81c59077b01f6f6c1be45af069981a38071b81a41866067b1c17f12606789d06aa86dc5b0402a188810086321045081ce3060989c418f079c741ab92786325260002ea1d01064d32ea14a410c4141bbc078f97c01c74197c8006db41cb1073841caf38029d8d010a763180429d90e0106ee01e3a5ec071c029cc420106a957b76e484241a85b92b0402aa77e741b66072b018c31d50e01fedc759041a220dc7638041dbb075c419a100ca760056101ce8072da9ae1ce81a76b95b0419fa)) (cond (Nat.blt j 30) 0x106ef91120060e8db81ae00bd0780f93b307fc01c6a070d01c2000c7651041d6900a65200438c182b281aa206ae83cc2981e704ee075881afc06fe019b1066941f1cb036a1ce01a8dc96a041af80ac07d0a90aa0618c2884fedc6590437190e01001ee9642c50b058c81f41fc03190941621c50b04033b063f41bf7074ec2ec1d3d06fd41fe506ecc1ff2401c67632073c43b018e9069bc8882fc1a650e00ed0a50ab00a86260429c1d68062acbd82ea0820100a8425040210808100cd81bae0ef43d07ed01fb0079a92edc1f641d065e41d3a2c1c62063901a6a1fd069801d6c0e86e43c20612316f706cb8a00cd47f03b82dd50e01701e6800ed85204186dfb616810818a3075e81d600f1066cde0620610630018f30eba878047ebafc9b043fadda01003981e6143407ead2c819701ed401d2f0be068fc1d61441d31ca95429041a6007589ae818eb381bfa07f847482b422892c1d3a2f0061f4007ed59cc7069f430a8074e4187c06599daea168106c90187d001f01ec1c3366700ca03841e3c42f07e992b4196b1e82c1d2a0b9068e81d3c30e070d07bc1fa200c85430418b5068c42e418e6241bf507ef2615082410a7074d8b079070c0706bf83664c943109041dc1a7700194c4201853921b041da9ee14e8100c802e509c1f7e078d129418bf00654320419621bfb985429041d200af (cond (Nat.blt j 31) 0x13c19aebb72281fed9659051fed951905a941c3600dc96307fb54ca41bac873a0418eb00c87320403714cc107afc1efd0edc738041a28a3c872a068f258a81068a71f659281067882e90c60106dc01ea206ce019e37e2770068800641fe73a1341b3306fe41d7b07dbc1bf5067901c330b80679c1c7706afc1d69077f41fed581a2206884a07a941b37067887079d43ae90e01490e9d8a8107cfc707cec03b72581fed950907fb259641067e819eb00dec707da41bef066f81bfb06fcc1d71070a41d63bac974a04b065dc1ef0001fbf44de41bf1075cc1f6706fb419bc070ac5071bc1ab700a7644041e7c06cb819b906ca819f8075b81c26181c30066f81df4ebfd98a041bf10ed974804197307cc81eec1c18b8079a81c20241cfa761067d019e500dd4907d8c1be9066e01c6307b9c1cb106b841bed075bc1c2773d0076312041d6a070883ae1ce01066901c2b071dc1deb07efc1c71241d25073c4a061e018797b50a4310806d321ce81a4b873a041bfa0feba4807aff7228100536d06f941d3507cec1be1066c01ff70759c1bff065f819b60a4070941c6306aac1e7907ee438019ba067b81b250eba73807fb654a41baed98a040122079f51c030769c1d63074c4ed819ac064a0192b07fcc1c2306fec1ac3b726201071e01abe0f6065e419b5066c403671200bf0075432051b41e7a 0x1167069dc1e2407eb81a3c073b01b3407c8819b5078881e300a188506aed9fd5b05ebad964a05e069e5f7a50606a36effd521090460621c19000aa3f2071a81dba07f801c66068d419b40a0f19066841eea0a1e81ce007d901d3006406eb01f3428b07ea81dec072901caa073a01b3007bf81dfe078b02a6ebb65281068e41a21067caebf15281070a81beefc5210906d9314ac100ba64604f44c3580028320a43ec071901db407ee81c60068bc19ae0a0d81f624c197b07b91e06e981f2c07cb8029d0c4100b7434042872072e01f3c074a0029d4d0100a7651041fa0072f81b2607bd01ba0076f81c76077881c7a072801a2e0a1c81df0077d01e26069381fce9019f8067a41c2206f99b8c19fda84c52b041ee100b864404706491ec41a6c0feb87806e3b65281b86ed5b047943d52b0725354ac13003e00699419f6ba6ed5b06ebb65a81fed52090659354ac10028210733bb69c070cc1da307ea41c2f067f8197d0a0941f31dc5432904196907ac8c06dd01efc00a7436041caf06bdc1ee506dc41f7d076cc1c6b13e067fc1de50a094d6b2fed942904e00dc943041973a7c943a041a3b6650688e9f190e81fed521904036a1941c64d52b0699354ac1baedc6a0419e6001ff53af07df41c23067c81c7d07c841c27076a41c610719c19f5075dc1e2b0799c1ff907fec19e00636c1b61))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x100ed52507fb4842410e90f486c101fc1bfc210c4201d96432906e3b25281064fff94c4241065dc193cc96e53b04076f072066c1bcc04360a80a0901caa069e41d2407ea01d7206e881cae078c01ce8077f81eb20a2801bf007fb81f781a706add54850a3981ba407eca90f14ac16fa73000a8432041c3200ba845041a34002878432072a81dfa0a0801ca6069d41d2007e901d6e06df82901bec07dd068c1ab3078f9ece9f218e8107dc41fe90789c1cbf078ac1ce30739c1ce9069dc28bb07fd4287d0698c197100b8742041a790eba748043b69d201069e402a18d01ebaf98b0438c1fe9f618e8107d9c3fadd20107e0ae72316fb7ed83a060f658a81a7d963a041aa5069f0193c06bc86d52b040425078cc1ff3071e41a68073cc1f77075841c7d077fc1cb700ba744076e90ca410658c1f7f06dc400a1a10882e81c7a077a81ff0071d81a65073c01f74074f81b6e07406ef01f6417306a8c1f6207ee81cf806d801f2e06ee81dfc072d01a680a2b01df8078a81e2e0a1b1807de01a99069a7c984a05b9a9f210e8154b0f10feba78043ae9c6010699eea3152c100a8712041a6907be01bfa06a85bdc193ab84c52b05f983ae10e010adebfc98a0721354ac1c96fd5b04500283c0ae3f6071b81dbe07f901c6a068e419b80a181d066941eee073901f68074c81b6206806ec01f38 (cond (Nat.blt j 34) 0x107fe01db20a4e01da406fb01fba074981e7607a901eba31be8b06bdc2c85942c05060061841b2a06ff819b306bb01afacb86329077218ca410eb8648044f801620a84308042a10c60106884182806bd41825cb86429041ca10eb8638041d84e772190a410028ea13c4a46f00f6071f02e9cc60107ffc2871073dc1ae60769c19f3074ecf075c41ff5076fd0075e5106fbc1cfb0a19c1e7d074d48a01e6b06ba41a651e6079e41d310a4b41be107ebc1eaf17406bac1b290bf38b1819a90608c19a40608372590a41071f29f258e8106af36a190a4106a0be7c18658f486c1061004d828e447e07fe8286c073c81ae10768829948201075ac1fef076e41cf5079941ae3068fc7801d7306eec1ea507aec18300a9431805eddcf83ec1bec623302dc02e991016ae9bf96c1780ca8432904a00ba844043d800a2f11d84b81ff20e8071b82864073a81ab9074b83b6612010758c1fe7076c42a54c601075a802a5510106efc1fbd073ac2837079b41d251f8078ec1ab9068d46d81d770a3f41bb1079ec1e7f07bbc02a50c81dc9432904a066d487ab1802190c01843921b041aeb065d02e18c601065c4ddc96329053068a4065600da84504900285e95ea7290c4241004801d3e0a95418042835072ec1a2606e941da9070f5fe01d90420143a951a04015040c1077f804630a1b8ed96a0403fb5541 0x46cc1a336839828e3061f81bb7600601dae07bd01de00a1914071809bf2e54ca41013c1d1a9581dbe0a18829b341123706ac81dac07bc09c0b0dc9218041a200699c1c2307c94e075f41f21b86dc5b04c07bf01a3f06c808070f0021d0cc1078b41e250a1ac9c41dbf272237a84dc3b041a300ba8418041ce10a60698106148281841920b04782a1770ac127236f005fc21948201076f82862060f42830081e28067b01a2a06d881820067ac1e4017d078a41c2307fc418767fd061972a190a41061841aff072f804e317b241ef900cba87041d703c5ec1db00a0d00314c841fedc3290489c8b81b61068c41f3e1420a0f01837078908c81bfe067948cc1b3c067980072c4369d8601a74dc3b046012f01d94820106f941da90a0b4296e0ac0ed8748048b41f663a1067801863077c81c2622ca4b763a0419be168001df8072b028360a74108041da9416520a0429d90601012d029200a2881d2c074a01eae079f01af7069d81db8076881d6c075982826077c01c2012607f0a5d41db2070c81a2c16a079981e320689372484241072ac307085d2a54e8106b905a42901b33223224226066dc04b11690a1fc1d2506bd01db50769c1bef074a41e790a3ec282d0f8101b32ba7c54b0488c29d0c601066d404ae1660a3e0282a0f512007298287c074881af107599a075f02820077a81bfa)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1068c000052105042ac1a6f06894290b216520a041e2b0a2bd7073bc18be063d0e849520a05efdf80a0a2908072a8197c141f3a077c02a1d060100a874405ec82a104201014e01f81afa077d01f382b826e682947c49ec1bb907d981aa927e06da82ea1020127e0779c907e070ce58f14ac1068e41a64068ec3ec01ed535070078b4286b060b01c730a184019480810739829d8820107906bd42807b01847cd50a2bc306dd1aa821d0c201077981c3c070b81aab07cc09e49e81a33275014c42867060a01c6f0a0f41af3077b41f312b10a95208049981d6a07d1e9073982834101f2e07cb01b60273276077801ae827700eda84049dc3b61c201070a8052d1e50778402a1c0810eda7080418b6a7dc64a041bf827113d643c52b06a2d90e81062e499c18a80149c6fc1b41de307c9c1df50a1e41881dff07400dc982046fc29e926d0660675c28ee07e981f3607c9028ec076e8aac9c135428a2079a87061f41c64062dc1d90c20106dc89e018a52a206288d94d073fc6eceb003b66101543c20b043b618e0186dc54a0401b85200a1f01e64066076f01f2009652080429e2266b96dc5b041f20077b02870641a2407006de81e60a7b954a069ee59281068869ee192810a8641804ab95dc2b059254c68106d90b37f531c20b0428e786dc53a043b619201013d1a06ff81846b431948201 0x42a2207ab81bed00a9855041dfd069c83d81a7026216a54842410a590293e5f207bb1dfc1ffc4ac3b64ae5a7952dc1b043b655201008f56941ea957807ddc1be8077e41a6e0f2069b021829610a4ed7bddf01ff97fc3b3072a56901fa50620719c05a423c079b828ee0063207041e7d0f006ad08f029ac5275295f0a62c60b0698f182c1068c01a620a3ec1a6f141a720a0bdeb4007a901be3079a828ea57307dc01f72072983b41ab14b6141fa00729262e9d281cba632905fd5d0e98ac1068f828f7008d15f01ea006efc1f280699429ae2c29fe0e900dc984041e6b06b9429f36ff0a2b41e7d0a5f01aac070f5b241fef071d41c6dfa6542904385ec4296a461462070f81ea6070b118c3618860116a7290a7d5b982825a9754190403298981b7d865a04196d875ca2b042dd48601015cc8ac1c350a4fc1e630a1e41e3d0a2f41a3c0a696a5950e410a7a9bd81de6079b029730bf06a8c8ad6fd7b8ed0e81dd97c4fe55c41c3607a0ed9658041ff9963dc2b04d0a3a81a3184b973a0612e58e8184b953a057be98f70ac1cb9620904ffdabc3a97543904196d4667b54674683367fc01aa01a396a997da65a05054c82811f2087410805d2588681007f01e3e0a5941a2d068cb1950ca41068b41a3397dc65a047b401f9078ac28ab078ec29625ee0a0c41a225ae0a2ec19f0068be5d698ac1) (cond (Nat.blt j 38) 0x44b51efa9d0ca4174a631a042bc3a403b69d81631c20b043b5d520175dc63a04007bdc287107be4287307df41b6c0a8fc1be80bb00a6215076e9886410a3d4032984c1076915e42e428a0101d6213d00cdc19f6019f9088067d67c019f3b7eea281019e95840679edfcb6a040677edcf65b040675ed7f65b04032b954dc3b040329854dc3b040327854d93b040325076c403247fe00c8c1ae500c8950f18ac100c8150ee8ac100bf950e98ac100bf01b3200bed50dd86c100be4187200be150f182c100bd950e982c100bd1ca402f3066ec02f2435210a040638fedc8690406365eb018d57c80634079c00633079c40632368018c4bc406302a4018bcdd0062efed765904062cfedc54904062afed6549040628fedc639040626fedc539040624fed95390402ba07bd802b97a500ae02dc02b7fc654390402b567900ad02ac05fb5a1017e90f405f9360017e0ab805f7138017dbfb64ca41017d09ac02abcb543290402a907cd402a898543290402a6f6543290402a4d6543290402a20a800a858cc05e856d0179cc8c05e64e101797fb6486410178c8c005e256601784bf005e0467016fffb648241016f7fb588241016ec7fc05ba4e0016e7fb644241009bd950c4241016d51d000a7e81bfa0029f700986470400a7d4026190c10099d8c0026600754310402647b60098d9a002625aa 0x107ef4b07d8428bb06ed82aff0f20adbc2b250b8282a670abd81fb70a8dc3ce98f18ac106eb5ce44ac2a640aaa058580a5c81b6806dac2a3c753c62b0418bea75c60b0418f6218750a041b780b9821807d9484241341c5098dc52a041a89c8007ccc1fb53dcc81f390a2cc1bae0abdc3a82b670abf42c0296b07efc2883e0371d52010087540041b41b3f284883f03a419018ae07a985a61b0459818b4b9dc54a04296f6bf0a6dc18b17e494dc52a04506bc10e1d4681438510a05d47182c1001bad06ac02a64063a01b6b521c60b040075f05dc007e8c2a2307ecc1ba24e7301b7a0a8cc1d83b04f41baaca7f65b042966001db1076b47f86d00501fa606dfc4ac1fa00a8800194c9c10ab9c2e81f2707ca42a7f653d02f034e30a4a41db30769e9948424112b063ac18e9001f290a28ca0aad81ef50a4841f7d0a7f41b7c0ab942e01fad77d7b40dc80606984ba63a05cc4293a075f000768d5ac1da94690a4f4a88006de4e7b107007c90287e07de829fa12507ea82ab10e806d0a4901de606a9c187b0b6075d02938142a7a07d501efe0d9754807f298ca41063aa5d698ec106db9fc49c818bf001db207c88287c07c80287a06dd43902920061dc2c97881d7407df01de207e981a5fac1b2116729eb41b0287e07dd829f6121238169a984329041d6d2700a2ac18bd076bc4b5fbc036e98c1)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x106b25ce4031cc94195dc72a069771ca81a8dc73a04196eb9eda5a0652ea0e810feb94804094a721a05521c86810ed9418042550420194dc73a0653720e810669c010c4081060172831c60b0419236ee6f0001b2307e5c3e42002bbb0690a8a41d4adc1fe3077cc1d6e6fe301bf40acb81f7f078c5de028fd0da75480418f10a6c028f800ca763041f6f0f5585a05884bc3d1713c0e067d063d1b9c1982cc1920063ec869d4b182c1752c61b04306cd829b1061cd9e9ba818f6318520a04186c01b842610c20167ca8dc54a043a85b5bc1bfdbcdbac084a752a05cb5af4007dd028ee1260aca41fea0a9a95079a02a6476d06bdcb76107ef82a2c56b078f02a267b2060a03b829fe063ac1eb006fa5a8c3dc4e44fc1f760a3c02b21ba7d65b04b06eb8196b20707dbc29bd0a68e52e9ce810a9d84c5ca82a199e13714a810630aac421c8420193ba72a069cb186c10028f9355002b2176506bbc30ab881f6207d9836610e012dc8c0076901da22a20a5f82ae0064c81f64006d819210670768c388a8400abdc1f6a0a3981f3a0a9c01fe4482ea152010abf1d80183207d9c28e106ef02b250f80add42b2b0be401fbd0a8f43e48078ec2a370a9b41bb40e30ec1320a9ac2aaf0a5e6e9f196c16b0063941afb20031d4d4100c7525042a60732c60b05baea1718ec11a80a5e01b646ad002a69 (cond (Nat.blt j 41) 0x51f42aee0aa8828b80a2889e53ac0081dba0a0c4b901ca8002c26070fc2b790a3e0286007fa82ae00ad901ca7079d1f8ca078f8c88036611010d98418041f82b3e0f800db94304021d0c810bd07ed003f299410e400b98400429fa0a6f85c829f806dfc1a25126b8dc65a041e330acac3661520106d941c28070a818fb001fe10acec1c7e079adee82bfd0a9cc20709c18b7076078063001fe00a4e85944802a7c0ace81c7d079a85c819371a50ed7b91ba070d450afb82ba41370a19828ee0adb42b6f22d0611296a60aca01c280c2b360f007ee9aa01fae066a018fc0a6e829f406dbe152986c106fd41be7063e0007ef829381700ace01c7b16307ab02aae079a019350fe0a9e9edc2b6b22b7d9e029bc7ab0a3b028641270ac981c260ab89a901eee1a91b8070cc30afb02ba21351e52f656d081b429ee0a7b01fba6a606f98197f063e9061d9800a3ac286307ef42b37071e81e677b60ada8293716f064d08a9e1260ac941c251b7070c8025951410afa82ba01331610fc0a9e0bd15adae02bf63f30ad844d81fbe0a4e1a8aeb71d6810ba5218042abe0a2b04901ea80aaa81eea1a56e90add84bc2b690a4e01fac0a7b01e6c0a9902bf600dba7305c8c4c456f40a6cdbc4261506010ed854804196185dc72a041bb873e721006f029eb0eda848043aea12012756b2feba76904021d0481 0x14ee076ac1f2134e07bf41da80abfc28ed1fa008542505aa21524cac10ae8c2b65587987c828b90a65218045b45e019818400769c1efd24a07be4287f077981fe71f009a945dc791016c001da607bf08241ef8077d829fa0a28029e45640a2c82b360a3a02c6e0f200b8544042abd247b060adfc2b7b0adb41d330a48f2a1486410a4f1cee14a8174b852a0458c2aa6074e95941b6f0a5aaa1b656c10748c00b1fc1da007bd802e6144100ba953041ef00a7c828780a6f14f028760a380297e071e85109f95841884fc006506dca12a54a8107ca1dd82b36069fc00a1cc28bdca8520906a1764ac12791f30029ec0a2902b2807bb83b614a010ed8538041c802614cc106dd479028eb4a30adbd28a6148424123f001df40a1acbf91a81d730a1b429b15310a1fc2b23075c02ae707ba428b50b0e401d949c100875230429630a4bc1f630b1b4021508415f63320b65208041cfd0b1b8a9c6daea484241481b6d5211e807ae21d6a4ac113212e1e6875b92b054bcbc6a1b70ac15310a6ed4c0b8ae1764ac1346e615364ac10ac969bb61681b6ed85a042877169dae4ac10a6c81cf506664ba83a051d43fad920100029d90810ea7648043fa9920100ea874052b800a0d8ba50d42c3d0a2809d81b3d1b7073b3f24842411220a1a42aed0a9641cec853dc2b0429f80a6e829a8a4b853a069ae15281)) (cond (Nat.blt j 43) 0x1862dc1b040239260077c828ec0a8c16c0707d90d1b35b5a8d954a042cb907107cec28e91b63760a5bd9bc1f610a98c1f6d37c0a4cc5cb85219042075fc2a3c5ab3325a1741da7008f41f6b075c5fa4296f438520a04ca000b2d48d01ded0a39c2a2b5ab00da953041f3e1c6b56bc1b01f360a3906c4dc4296a5bc23a66a07cf02a3cb8d954a042b2377d07d9c2b35006432104293e3750a4b0c88992a0f64ac10a006d9c232b0a8d41d7807989fa81bb312206e90037800a7434047ad5e400b39428be0a4a029b20a5f8bf81d740aa001cc1e660a2f4dc12f028f10add41f3b0a49c2cad0779402e1954106606707cd9e075cc02ea18c100ba853042be60aae82a7e0a9802a2e5256002a151010a8a7b854a042afa0aca02b220a4a15c431a50a1e82936073f530add020b38429ac0a5e089828ccac007ecc1dfa078f8007cd018028b63694b50a48029680a6902e9000643230429310a76308040194c001242bab075a68ee14a81a3b952a0402548541852d91b0614b706c11fd23c23b07c80025440c10a094ce81ab007d8429d0c201001ec8f878828ab33e101fa306ad81e76079c5ce81d6784d962a07258842410028f21f70a6c01efa073d0cd4d80292e001f254428bb0acfc28a70a3c42ba90ad8e92e54e8107406e8e14f64ac122722d2ad0095203040078b028a3336645074e829f7 (cond (Nat.blt j 44) 0x1078e829340a9e17e0e5310a8801fac078bc99d6f82b7e008743604adcac49fc1b612d0c5942c1066ec700c96250658b146c1076e41cb4921c50b041abf73a921a069d314ac10ace40076fa93658a810eda4380400f70adcc1dac06cc81fff0a49cee81e2f0a3c419a24ec432079a81dbb075b0c381cbe3400f606cc41ffe27c07ea82b780650a4a02a6e0b2f09e82afe078b82a6c5ec2b923d00da96304036e58c10a490edd48c28ee0a5b829b6076e8019484010a952180428660d9521804025484810b96218041ee523406cf8c9caac036d48c1181db55aa07994a909b028f43360ed8718041f3f962c50b056a8cb41dfa241af3075a02ba6065dd09c1e3f072cc1d610a97318065cf14ac10028f93ac4f80a58c2a6d0a8ee9ed486810a3c83b69c6010da8718041be75762645a4a8d964a0436590e013b307580026907ddd7079f028f33a64f2077ec28f50a8e56e42ce3077e0989067907db41f6b0a9b561e01bc5be07b2cacb8520904286c27f0c29fa081da90a9996d4cf16ac1ac0075edfcc2979068981be8008fc9981df80a3c82a365b6341f6a4c6e56ec80b3801e01f620a3c06f4df429763a34ef0b3e48f99d81f680a9a0da41f740afb840769c1d7a7f20a5e0cc81be5061942afca82dc1b05ceea0a81002be526307dc42aed0a9868ee18a815af3365a50610a5d01b7433e 0x12bf23b23707fa01fe600db93304efcfe98e02ae50a0857f4f982a6b077dc1e240acc42ae11e9d2e4ec162f081c243fc0a2981c262ee12b0029e7863d92b042dcbc828e8001fb90b0942c2b0a5a4ff0297d0b0842d39070c01c660afdc1ffd3f60b1fc8d8f8bf258ca41a4b863a041dba0acac1dfe002c22079b829680aab18b0be49f418818c29663f95650a5e82bfe0b3e8ad0ad41c64070b42bf4377076e692e58e81077f02b29004d02a01eed079b029660aaa98a8bdc9ec18018429643f75632ba07fa02bb60720a0f0286206dbc30b1c02ab80aa98293e62f081f2f078801c0ebc2ba64220aeb828600ae07bac1da907ba829262317f33f10bb07ed01a4ba800a58cfd95882d33076a81ef65f35682b15f101d2b807f982bb40a18029760afe81c29079a829640aaa18a0bd49e5e0a588fd55842d320b1c01df97f907b8c02a19441341da85eb279281ebd64a952a041b3dba9d95b049d17af6e94864106df4b90ab0b881b6e5ec4f407e8158c03b699010613ea6280ed6438061ea48681874a52b0593724a810b0a4d00fad4deeb725a81ba6dc5b05790a90012506d8029353e8077b01837078f429370a9ed7ec29690afb41f200610c02ea1c815ff07ab02aac2690e006c902b740048c1efe4a60adb429333e6077bc29670afac1bfa077a81eb40b2ef6e9d96410b1801b3d070bc282a))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x10b1c42c6d3ee9354ec106ca4b973a06e5b14ac11c2af00adf029a8a84b53b04ee42bef84b972a05c86542c10a87218061f718a815b4778181cb73b71028a9141ba1005e01fb2b84d53b041e7e57e87dc63a0428a6076c18cb142c106df56c01b7f849621a0400a68d0d8cd81eab0ada42b6762c078e81df6001f2b3350b5b029a24355a12b80a6902ae80b5c81eaa0e67c2db90b2902c660b1902c620b0f829ba0afd130096435041bb4282c2f009632304bc5414442d0b2d8ae09b41faa00db8630438984b66428770adc42b6307bb41e3607ac81ef726a07d8c1ff9fba95090400a5f50c01fed07efd80029b00b0d02a2e0b5b21d2e4ec10a0bc2af3071e0af81bf40aa8d1d1d2e18e81280194c401070c82a7f1b2005a0297842b57707a80297a0aaf98f829ac0b0c02d68070fc2da12e72c2ec2aa02e60b507fa9bf8ba49949841ff207fc10942af46630abc82af00a0b18a2a1364ec1cb85329042a741850ba7418042ae974a853a041e2b122077f8fc01c79475078bcfc81ab0071d0bf02b660b474ba83a0400a6982c2a070e4b841fe40a5c82d48fcffc28260a9c029740aae052e319be07635424422070a82a7420f9000a2ac1c2b2f3130002c2c0b0c82c72079e029720aad98d8c8ca9c1b029704230a6902c280b580c981e2c0d9641804a07efc72be0095321042c42a760ab6f4 (cond (Nat.blt j 47) 0x41f7407bcc29ed0acc5ac41a840a7a50b8df82db50a7ad1f97a8c851e0283b0a0b4dc4dacce42df4641bf61c2c250aec42baf67407a8818ed0c2f81e7f07aec3902cb9a4dc62a057d40142baf07dc829fd0b28429e947c5e80a79c1a10b11d828393370b7c81cb00aeb41ea007da82d7107ec02c355c1e6e0a3a4282b0b7882c3b67707bc4df19c81e300aadcdbc38c2e81a7442706fe4ed41e790a2e429eb0acbdabc03b6a5410b6c8bf81e730dc6218041d6d00c9627041b780ba4230bb665006d41f6e0a78c1910a029e54785e44720a0d4ccc2dee4c1bf0061d0ec41e750a2d428270b6f82c376730a79c2b2d0b5ec032d48c136436a502d642fd07fe82c303770b6b8be82b2e2433d9a97078ad088c0ac9829bea8b964a041f6a4a2075a401b206fb42c2e0a7902b2a0a6a829e24750a9d0380d9ad8b146c15ec0b2e42caf0b2aee9354ac10af802b220a6eaa12d8ac112907d991f41e24073ce5cb146c1a3b972a04036f0b69829bc46f5bb2f20a6f82b240a691799d3718a8184dc62a06eb7192810ed7438042bfa0abe81efba8b974a0400b088da41ebe06e858fc2b2c0abea9d2d4ac10a6bc02a1d18107ced1cc1d3a0068c29b346607fd56c8282332137f0798cbd0283f0b18cf9029b50abec2d690a79c2c6bb53c52b0428a40b6ecce02deb00edc5504c90d902d7b2e70a5e42cb3 0x429776616f71ee1ed002b300a8a02a7200c5203059d919c0701faf0a8e82cbe0aae049020b4a02ce80acb828ba0748c007eb82df50a8952e1890e3ab07cb42a270adadbac291e1dbc1ad42ba12963a63b846e2c2e340aaec2ab71230b8c82e3a6cdec2aab3e6181ebc0ade430a48c292100a8644042c6e1c00a88d2d98882a250adac2ab53e3cb9521904ebd1b1b94031440411766ba0709000a1f8ddc2a204b35ff0a8d02cb827407e846941ce70a5a8f81bb4eb44e8297a001f270a7e428790ad85aac01ee070a428fc0a7f92c436a10e01063fc2ec1eb407fa02b71468007b01fa507c9029fe0ad89b88ebc29fc4af5fb14e8aa5b716c10b8a1107a5029f943e0b794cc42a2f0b2cd894031949c10a3a0031951c16200b88828ad07bd82cbb6e4070908f418a80b0ec18001e80b894e07e841f200a7e82b3e6be0774429f643b3ab0b78829f84ab5f732e0a8b02cb00b8c471188a57718a810a3957f828ab0b2e41c2206299e0b0e6a37192816e10a7c01ef30ace99fc007df829f30744380a7d42db100c8503043b6142010b8b03b6542010aa903c02ab00b894807be829f40ace1ae0b4a55f10ab802de200c6321057f0031884c13600b3c82ce03712e42e60a3b2a5770ac143d0b7e029650a1a42a55020133c0065200042b696b800c5405050819f08c1abc2b6007a8c9804985c401bb)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x107cec1f3c072f1bb028a0072cdcd85882bb6124060b04c96dc49848ccb0007f982a3d4f063c18de0eacc3b30a3842caf1c293b3f00b89cdcc2ba70a1a4347b143eea5b152c1001fe40a8ed3b98e843a90711429370b294a3b10a2fc2cad582a390ba47e3ee0b894dc42a3d0ae8c2ba587dc64a041944f8297c6e00ad74007f882a394ec63808e9cefc1bc30a4d483af0a2f42cab079982ba347707a8028f36bf6b70759d984006e0829340b28873ae0a2f02caa0a4d81fe107d802a3a0adf9bf82dc1c4fac2e2879285a6dc8d56e8002d863ad3f80a2ec1b42abd2ff07f801f3f0a8e42b7d6fd0700a8dd3a98d82b7f0aa842e270b980e9590aecdc89b9c30acfc031484c13f6542e733b73e3073e570a6c01eed0aea9281be46adbbc1ef5001fbe0a8d53a18d02e3e3a30b8f043ab0a2e41ac2abb0a8dc2b7b0a9fc1eeb38ef128c207bb02ba947f6f84ed6ee07a8400cea828b80b298f07ef42e2407cf02a360ade9be82cc1b566ff6e407abc021908417200a2c4ea81f381632a74b2001a01fbb07ce82a340ade1be02c41ac2a324e56310ade82a660b3a82a7c07cdc2d340b3d82cf40a9a828e6ba95329042aaf0a3e42923074b929c28ab0ace5bf06c81d3228ee254f70ac13f1a6ed95a06dbb6568176ed95a047cc39d9060100e764405bb8019504810adf82b2e07b8439d04201660 0x142d07afcd982c695c0701a09f81c01bc1aec08de0cf02ce40b1a0cfd0b02d6e00b701bdb06c0a743433d06980237106fdc406cb018ef07a88600181d06d06906e789f01a7f3a707acc2d220b5b195370ac13ae32d47507b882bf12f34730087195d806906706406c27a781ae8338068f42910c4db81bbb06fd36e9882413f506ff81b280a3cc28b7079f82bef065baa5d482410a2c0ca8fb83ae5d60107af42d670b3fc1a6c063b81eae00542070428a6068a81a6e547320a051f418e90024cfc802735c19420b5942d630aae41eaa069d81cac3343330167c18c191150185a409c80319484107aacdec2cf700c542504fecff8e8cfe42c3a0a3f0021d510107ad8dbc1bb00b3acb9eeb714a810dc520805eb81bb574dc52a04dec1aba0b1d0406780c8c2cb83220af8919262dd528146500db7510438cdb004db2693ac3630d9743804c9806096499d13f50b0c6eb71968198ba54a042bbb0a1f418bb2f732333f0034260091cc940302ba600b0b6940282e2a00a0ae940242ba60090b3f4030d3b700c42600b42600b23900a9845040242a210080a88801c2a750060aa900142aef0040b6a400c2db9002079bc007fa01f673f20a9cc2a610a8fc2a3d0b3dc2ba54f272563e0be4a207807568e3b50a38c2cb1242937074f0293d07ba883e53ad0dca82a390a2e42ba3fcba95905b9c1c6e) (cond (Nat.blt j 51) 0x42b382c2dae4674a407c8ccd01c7e00a7423041ba80a4ad480fd81b66470437065ecfc92c019aa06b8cfd2637152810789028ba065b42db80b0c262e90e8137507543a521a041e60002a01e41d82a4adc29819460b6a5194296306d88fb51925ee996814eb3ac46b078813b42db407aecdc800a70a607507400dc972042b300c2da646147d064a818a1974c62b053a10bc007f0a10760712b20a40a00a30775524b8372069d50b01b2144e98406fcc1c2c20542e060f50c828f00669d0a01aa70a3b02cb03c292c0b0a0d9028ea0b6882e5c860107ba12e41be706aa42061d91a12e12f14bd2e92ec18bc062ec1b6b4bf428078a81923071c8506495fcc1cb9001d02881bc1fc1f5340dc0f06fc50b0d0a4a82c260a3a028ee06695098600a6321040328c84142e3a2070a034250789c1920071be5d370ec1071edfbc007107907e07d07b06b0703cc2c90a4982c2233e0b5f0db01bed4280a3901a6f3a00709828ea066850881aa10a3982caa00ca625041afa4b106d8021d5020107bc01e754bb11aae5d2886c14bb00ca213050e52bc18b34b1001981e25d770ac14bb43d654c20b0400660680672a4076dba6329041c7007ae8da82d73001981cc1bc1d0190a881aa507ae42d7242d3b533447c07ba42bf82fa47a00a841cc2de13e400db973042077a92d82d7e4b9001c41b81c0d802d6f 0x10020c2cb20030b8475003082b41be30030b6dc00c2d829760020b50aca40082d3e002cc2c82c028c2ac2802b3d402db352606db01bae0a0d519d1b8ff0fdc2931101e81822070881c3b064c01a4193b43d0b7b4ff8eec293b47e0a3ed2c82c370b3e52c6e771968183b952a0400b00af0a00ace8d5233f90b6c11ad298a20025d5101081dc28f53ee0b0cc1942937002b41f81ec1a42b81a8af01fc83ff))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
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
        exists_eq_left, v292, v1436]
      cases h 1 2 4 <;> cases h 5 9 12 <;> decide
    · revert c4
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
