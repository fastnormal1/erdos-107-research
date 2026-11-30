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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,true)],[(2765,true)],[(292,false),(1436,false)],[(292,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400af00fdca20400ad00edca40400ab00edca004006800edba40400a700dcba004006400edb9604006200edb940400aa00dcb9204007f00dca940407003b6e101002900372e081001e40372a101001dc0372a08101400edb760404803b6dd01001e80372dc81001bc03729c81001f403261c41001ec02e61cc1001e402e61c41001dc02a61d41001d402a61cc100000027c100edb6404006900dcb62040780372998101c00dca6404034032618c100b00a98650402c0325d8c10019c0321d8410019402a1d8c10018c02a1d84100185e00987650407dc00987630404c0372d50101b008765504064021d94c100d00dcb4204000000bf040372910100f009874704040021d91c100e0087645040000008f040372cc8100900876370401c021d8cc100000007c10098727040000000f04021d8941001d40310c941001cc0290c941001c40250c941001bc0250c841001b40210c941001ac01d0c941001a40190c9410019c0150c941001940150c841001940150c54100198029084c1001900250854100188025084c100180021084c101e00742130407001d0844101a006421504060019084c1016006421104050015084c101200542110404c01cc848101100732100403c018c848100d00532120402c014c840100918010c848100710010c840100000037c1004210304000000af0400c84081 (cond (Nat.blt j 2) 0x10edb8680401e70dca8680401a40edb7680401e30dca7680401a00fedb580401bf0edca580401e60dcb9580401bb0dca9580401780edb8580401b70dca8580401740edb7580401b30dca7580401b10dca65804016e0fedb480401ad0edca4804016a0edba480401a90dca9480401a70dca8480401a50dca7480401620edb6480401a10dca64804013e0fedb3804017d0fdca3804017b0edca380401380edba380401360edb93804017e0dcb9380401730dca9380401300edb83804016f0dca83804012c0edb7380401740dcb7380401690dca7380401260edb6380401650dca6380401220edb5380401610dca43804013f0fdca2804013d0edca2804013b0dca7280400f80edb6280401370dca6280400f40edb5280400f20edb4280401310dca4280401e00ba32180401be0e932180401bc0d932180401ba0b932180401b80a932180401b60b832180401b40a832180401b209832180401b00b732180401ae0a732180401ac08732180401aa0d632180401a80b632180401a60a632180401a408632180401a207632180401a00d5321804017e0b5321804017c095321804017a0853218040178075321804017606532180401740b321080401720a32108040170093210804016e083210804016c073210804016a0632108040168053210804007400fedb40400c03fb2d01002e81c003b72c01 0x13afc9542190403ada9542190403ab98542190403a9f6542190403a7e6542190403a5c6542190403a3a654219040326cb87609040324321a9876090403222ff98765090402e0a9864090402fb98754090402fc2f998762090402f798721090402b89862109040371fe4210904036ffd4210904036dfc4210904036bec42109040369dc42109040367cb42109040365fa42109040363ea42109040361ca4210904033ff94210904033de94210904033bd942109040339c942109040337a94210904033598421090403339742109040331f64210904032fe64210904032dd64210904032bc642109040329a642109040327f542109040325e542109040323d542109040321c5421090402ff95421090402fd654210904026d0fedca804022a0fedba80402720edcba80402260fedb980402650fdca980402630edca980402200edba980402680dcba980401fc0fedb880401ab0fecb880402620edcb880402370fdca880402350edca880401f20edba8804023a0dcba880401ee0edb9880402360dcb98804022b0dca9880401e80fedb780402300edcb780402250fdca780402230edca780401e00edba7804016f0ecba780402260dcba780401ba0edb8780402220dcb8780401f70dca8780401b40fedb680401fc0edcb680401f10fdca680401ef0edca680401ac0edba680401f40dcba680401a8)) (cond (Nat.blt j 4) 0x40426fe97659040424ec97659040422dc97659040420cb976590403feba9765904043aed87659040438fc87659040436ec87659040434dc87659040432db87659040430cb8765904042eda8765904042cca8765904042aba87659040428425f987659040426423e987659040424421d9876590404223ffc9876590404203fdb9876590403fe3fba9876490403f9a9875490403baa9865490403f83f598765490403f63f3a9876390403f43f198765390403f23efa9876290403eda9875290403ee3eb98765290403e9a9873290403aaa9863290403e83e598763290403e3987532904043adc943290403e23bfa9876190403e03bd9876519040436ed94319040434cb943190404323b79874319040430fe6431904042eca6431904042c374986431904042afe54319040428a954319040426a6543190403a9a9872190403aa3a798762190403a59875219040421fec42190403ffedc42190403fdeda42190403fbfca42190403f9eca42190403f7dba42190403f5fe942190403f3ed942190403f1fc942190403efec942190403eddc942190403ebcb942190403e9fc742190403e736998742190403e5fe642190403e3ed642190403e1ec642190403bffa642190403bdca642190403bb32098642190403b9fe542190403b7fd542190403b5f9542190403b3e9542190403b1d954219040 (cond (Nat.blt j 5) 0x1017b990e54ac1015d95ce1da50ac1015c61ce50ac1014ca18e50ac1015b61e590a81015ae1e550a81017890e550a81017810e1d4a81016f90e1d0a8101599da150a81016fe50bb06c1016f650ba46c1016ee90b706c1016e690b246c1016dd50b246c1014de61f186c1016ced0b186c1016c690b186c1016bdd0b186c1016b550b186c1016ae90b146c1016a650b146c10169d90b146c10169590aa46c10168e50a986c10168610a986c1015fdd0a946c1015f50a9d8681015ed0a994681015f2168c8681013f13e61da546c1013de1ca546c1012e218a546c1015c610a546c1015bdd0a546c1015b590a546c1012c218a506c1013ae1e548681015a93a61e4c86810159550a186c1013a1da190681014f950dd86c1014fd509d86c1014f5087242c1014ed087182c1014e5087142c1014dd086d42c1012e92de1da542c1011e2192542c1012ce1ce542c1011d218a542c1012be1c6542c1014ad086542c1012ae1ce442c1011b218e442c1011aa18a442c10148d086442c101485085d82c1013fd085942c1013f5085482c101283fb61da41011fbb721da41011f3b6a1da41011ebf2a1da41011e3b2a1da41011db6ea1da41011d32ea1da41011c91bfb261da41011c11b76e61da41011b91af2e61da41011b11a7aa61da41011a919f6a61da41011a11972a61da410119918eea61da41 0x61f725a8101ab1aa661f29ac101aa9a9e61ee9ac101aa1a9661e9dac1019a25dbb56c101a921dbb56c101a8a1dba56c1016f5dbb2d681019fa1db716c1019f21db656c1019c1db72d68101996e77296810198ee37296810198663729681018fedf729681018f6db729681018eddb729681018ba5db256c1019aa1db256c10199661f196c10199a1dae56c1019921daa56c10198a1da9d6c1018f661e996c1018f98ee1da616c1018f21db652c10189ee772928101896e37292810188e63729281018869f729281017fed7729281017f657729281017ee17729281017e597729281018aa1db252c10189661f192c10189a1db152c1018921dae52c10188a1daa52c1017f661e992c1016fa61a992c1017f17e61da612c1017e97de1da552c101796d7728e81017da1dae4ec1017d21daa4ec1017be61e98ec1017b661e90ec1017b97ae1da54ec1017b17a61da50ec1016aa1a590e81017961e550e8101799da150e81016c6cf728a81018e190f24ac1018da90f18ac1018d290f14ac1018ca90ee4ac1018c190ea4ac1016d661e98ac1018b250e98ac1018aa10e98ac1016be61e94ac101899d0e94ac1016ae61e90ac1016b21da90ac10188210e90ac1017f90e9d8a81017f10e9d4a81016861ce58ac1017e1d0e58ac1016815f61da54ac1015ee1ce54ac1014f218e54ac1017c210e54ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5cf54f93e1af13d83eea1e015c03725541edc9509077254ca41edc9529041d7b714ca411a2ba8c53b059ad8e47cccdba7659043ee9ca010fba7380402a1c88100a8730069f218e811fb1ebedc8659059e83f720e012b74bd83c942a07727952c101c953913b0bf0184d883f7262011419899c025d94c1edc96590538da9c18c8feeb2592810600139cbddc72436b6673791217549d385a94b30d38300985470462404e52f568df54e69b255281bac954a043ee9920168423a0003a551414205ee9b256c128b30d1e136f47566b012f8bb936fb36263e3704b867c4fea76c95b043ee9da01ba7c95b04029d4d016220e80fdc878054b52c7723a56c132e9b216c10fba628043ee98e0100a762204029d8c01a6c753a046d0d8b71fa56c163d0fdc738051b9199cf210a81dc8e94b040000003f04398d90000013c10a6542804888fc83ee90a01bac854a040edc951907b725524122b1230a764280406e7ebfdcaa0406e5b9dca7a0406e3b8dca7a0406e16f198dca7a0406b4c97fa6b0406f087fed6a0406eed87ec6b0406ec87eda6a0406ea87ed96a0406aab97dc6b0406e6b87dc6b0406e46e1987dc6b0406a4b97da6b0406e0b87da6b0406be6bb987da6b0406b2a7dcb6a0406a7b9dca6a0406a5b8dca6a0406a3a8dca6a0406a167498dca6a04067fb7dca6a04067d6b087dca6a0406ae (cond (Nat.blt j 8) 0x42e990a01ca6e94b072a3a52c11fb67f53d63a842a05ffdbc9daa10e81015d17b02e9d96015fd24a2cffc6a50adfc49f47e47dc3fb21e016e84f853056e53800b6534042e9c86012aaa7c842a07217a52c10e9b6dc85a04056c5e85b45743a40e9646882e02f080ba7638042e9d8a010ba76480402e9d9014204ec2721ec6fc0ba6208054954b69b210a810e1016b55b4df438920b10707aa3f16ed3ff57b3b93bf3f74e30e35e163556772b56500ba8740530b2bafe98a042c9acfb71cca4100c7530043f714e0120cf03947994f02fc29d50a010a94e1216540a0429d886010ba62180499a9b150a81461dc5e94b0406e50652108068f254a8142ffe95219068f1d4a810ad01dd5f53453c36c0b10733b20720744b26625366fa0620b70b82fa2b81ba1c2d82e9d82012b10b8074bafdc7a04cb802e90901282e884201a2c761a0405645363660ab3a252e4402a1cd813ab06b52f6f3000007f04ee1ad1976ea714ec1671edc932905855699d00ca76107b71d96410a100c9730042e9cc2010ba731804bbdcc6542c10ba8738040321cc010a8310806ebf72281edc831904073f52633607b37c70e3aa6a6346c19e8888288c75e53437276556600a8732055a7c963a04b987f95632950b058e550a81007320005aac1a42a1c82012e84ee87c942a053013f8cb81ccdd143a267e52c36a 0x10e80e932f5315e3ba7c94b042b71d7a52c172bb6c753a058e9d0a81777012c818656ee061d1881ed1ea83a52e064f80ebb3c752a045df1dba56c10dc76380400b16607f86ea061c19d01a5ec1eb9e992d2cf254a810b17c5e05e58f5daa61681061855e12b11d08c01f8598029d94c107c0e20a80fb763805bf1b801f88d0025484c100fba74043e99b3b2a48641a86c95b05000a764104bfc9e496fb00a863204573a852a05daa1528156006d07128880293297a52c1193d401f2a3a56c1638542a054d002f70a0663074353c54cc2a773fa6281067738542a041f7b2a15241ec85219042ea14a01002dd9060106b0b764380418a85234b92a90b76208042ea192016ad0065200041fb29ba56c1fe952090407677732cfad7b59a5aacfd5ead9bc3fb2a6010dc953804372552012cc528953a42b04d4bb22b227b3d852a0402d50901a985219042d484201003fb256013e15f77af5e30603ce130000005f04fa96c1e8199037254a01b8dc95a0437261601a952109042e150a010b8521806616992c1985a42b055f15891859642a0725ba92c1b7dc96a04052428e88d017a5e847060a88e4abd7f509c8ac48848d68490f10b65428042dd8860100b763405a9881b20656f0eca540905ce950a81014f558d98cedc032a54c10fb1ba4fcb76c95b043a57ccde402e9d8410feca78042dd90a01)) (cond (Nat.blt j 10) 0x1c96e54b058959c4ba7c542a04052b12e6bdec9520904032548c100c95250725790ac1473216520a0403150901ec92109057f0192bdc5fe4b04deeddb716c10ee0018b0602d129c7b13b4d4ad6711641aedba9659057b0b46a0a96428048653843cd712266d17b17d1f1dc9fe5b050f018f115ef068402e9cd0136d7a9169a3c942a0504b41a6a3c872a058fcdec016ca7c943a04bfc68d4d40668060b1998ebadc97a0479c0062942a51f07853883fb262013d2dd3d468818aa0feca4804c2d99018286627f47ee12bec9521904d84d8c1d88420116413ebadc98a045fc5b078bb71486413e6320a3c862a045d83721ce014a6bafec8a045c03ee90e01cba7659045e86ec00ed63a7fe67c060d18e0299199d4069880feca38043fb29a010feca8804f1b21b34e74af26b1a1441b047e97e10fe593b43fc482ebfb1e8100a76320469069c6bc6940061dd8d1fe19d8182e6320ad2b82b662e5f81b10f417c5b40f50f60f733c0ed5f01ad01fb58cdfdd617f07f43f6610608c03b2e9811c032ea0416e56a500ba876049b16a06ad1981c802a615c17fb42707d07e07f95a742a041fee9fa92c10a05e30a2019b8182600cba710403b29d4162a7ee1764360bd6a0060d4032a604100eca850468c6911c0186b5a44b24a0172badc87a05eb5c4bf1828108418772ab5396211a40e716f5a70ad (cond (Nat.blt j 11) 0x1ca5e64b0771ff9ac162e015e56d42e1d4a010b875480402e1d501527641a052bc59fb699064116800187b57f7357bf2e12bfb3d872a0402dd89015e30b721080400690b66ef062cc00000bc11e157e56a53072e0aa00ca957051061f46d02afb29486410d17ee49b1f2ea55241064015982982c55e8e1b10a83e8061c95d0187006537a5260647b6064f1ba1ba8192517e00a762405db428c29c842010e126946c530b3c872a04006494d36a6f45323e60fb8738042e1cc2016e41b7221075062a1c9bb29cc24148795ea72ea546415363b000fba84042e1d0e01ba9fe5b061ea592815fe46a16320aa870018fc5390790a45670618d836d4f96bd1b01fa06e6eb5294ff5636395c5c1bfc18b76bb4b706306f3bb076171eca765905ef802a5cc81207009542505ab9ab0cf9e13f1322a61e6dc9f54b0729b952c14a673a642a04193a0608edf250e8101bdc18af2c50069dad1bd818eea7716c113073a952a05ff801646af6f3edc540905e1716380a962180401d88481c96e42b042e1c86013bc22e12812400193800c954306df150e81739542a05fd00063981b84e9a9dba44ac1c43a92f48885e879188d4c548d3e58060b418fb254ca4100ec95505384cd41811fd77950650ba8718042ea1ca0117f435627132250cce8fb14842417ee00c5325043fadf724e81b7dc53a043df24f90ac1 0x55bd7dc2e1d0a013f47661fb36268032991416d9d43a919400a62ef6ee06356c067f43b8197a57a060a16a818245fc063b8da97d04ec89dde1688193e7a27fe060b0c3508018e438f061f90674722464067ccb063d818f4063ca61690ec185a743a06e5710ec13f70b985180510b95218053bdce657190a8195a642a0728f90ac16f44371bf92c144c8c3800643901f0b95b9158819f3060897c818e436000ca76507b298ca413f4062e3b29cca4100a743004187000eca4505bcd994196b56b7f906185795d941929769573853a42b05d1b90085212042e60860198a742a0729f992c172a98a642a054dd90a81eca640904b0ba75380485d902810b9831806e9f10ac183a721a0401a47335c193d53d060cdac41a26521760b0401d4c94178af7b29d52415a629d4e81061f400ac0642ad064e14e1f99fd96f97b85fc18f27365607607fe0639818ba0f10601892883fc3702c2e610e012cc64ae446a34ebca7e65b06629d528101fe818b60a80602a95ba0ed73b29886413f3087210805ce818ecb3da62a045e3b299524136872e538064c14c1ef818be853a62b042e614e01985a62b042148420138abbb29c8641b3da72a043ec18b0062c96b0187e5b8063d837218e01064e9ffd4e5fed68c6da4e950a81087542807b69d524183a752a04bec7521904b93a642a045c45bcc96e371d681)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1064f5c001a2f068b4dad0a818647f02e332d1a176c5ea1a206b7b443036c0619819ec063c8187806a2f206998521090462744737e926a06e26b00b7622041abb2af00b63250402dd8d81064e07e888b2a150241001a2936506342406798036a1c010fed87804aed8a818ea12e063e0bf0183c7e83251797645e217a069cc197e7f6634559881b59c8196e36406afc1c0182a06789f989aaddb616c106d176c9521090403b615414403b714411a54e213347400fec5504192f064f7f9484241b7d643a0538edf618e8100ed8650761b94ac1ed6410904827eed95409053b1ec365b952c1d86e54b04e0b86418040258c94135886542c134e0019f53316306d980193c7f873b654ca41465064bc59019af237065adf8d8843fae1e017b42a72f1165067e4cc1c065e1ec84982a1886010086212042e188601d96e52b072ea196410ba821806df658e81963c52b06e3b25a812230f7fec950905df95e0b92a3250a810019e7067949ed7a818aa0ee066903fb69e01060bcf85fede9cb904e1c8d6844e4026191c176a6367e806681ff01a6b0b65218042a54860100652120421ff2251c3e404aa4ba76a842a05cf5d876a3a52c1a85c94b06db6a1681017dc3fb6620122f7beb76d95b044ab65790ac112872201e9deec3cc19390ab2f41e60687750ccdcc87b69952413b60780620651406f1 (cond (Nat.blt j 14) 0x4186b1fc22e0cfc0df81a3106196ea7152c16e87f01cbec0062b41a65061a6df190e810bedc6e54b042fadf718e812e03743a263663c942a0400ee067f019b20feb738055944633060942f003259141b7ec96a04006180186287a942a05cea50a8133c065888829f250a813790018a042a06cd4186c78aad9d19c818ee30ba9541090450875418042dd50a014794670e46b294842413f8614986bc0060f599decc4901b281254dae4a983841839067f418370619daef2e9d52411610f8752804fbcefcf94aedc654904b34e0fca7c652a04b900060e1989eb83fc1b23120399a03fb6a6012a00bb0618558c2e550a0100b985404026150c134fb8fa02e51b84c0ee003b6994100edc610729d50241a75c64b0486150281fec6409043a5485902c198a652a04063d063fe4e9d4a810f4065a002e60d01009c44b45e5a9918885d50281ca65409040069801aae06bc01af80a90608419e50618c19fb7ff060bcdf0df4bd01a6633e67b66366d2a30a71b00065422046c4295b00ed955041adc1e01b14af741979794848cba9509044d1906542c14a152d4b317200b873405c86542c10e1065860ea5ca815e0063d82a19060166b06b177000255080137267107c060e41f419f127967337307f7f57f74310a9542804186afec954904ddda0ec9838046d0ad4bc02ea18e010098731053f21aa54a81 0x4183e06cd88b4dec0255014153d17f67f0e12f443406e89cdc18f76f90bf73b972a0419b62676a6079066e829d90601421007210305a8883a9063c8036ea44106be849c1988c819fb7274ef0ba063adc8418e3feda95907fb725641615a7dc96a06593142c10019726e642b06bcd0b0183406cb088cdc4183006de4021cc94172b294cd4ac18a922d36f1553643fb2261f725502410edc988049b47f818ad4ad183b61ce01014bdc85c9c1a6f062b418abedcf98b049b52f948bf25502411faedfc98a052a03b61ca01001ae9060a8021d49410075212041b6d72206388182067e0e76428050992872d484241201a66063c018a40699018a2a76b95b069ced4ac10eda73806e57142c1a76dc5b07fb71424101bd5bdcdb81f89852d418e53af1f90eba7280419aabaed98a048e493e300dc953043bffb6542410ff001ab50fe061d81a3a062e01a70061d018a4068b01b3b06c941872061c0186e061a8b8d3e8fc4bbcda4ecdfc9bc9bc1b882c4b2276700fb281b212283f92fb5260bc3a7225067c03fae9e012362c02e1cd81066e870b87208047a001c840411380c1d43a52b2ebb262811ef001ab506d9d8f81d18f18da0ea50a81077065ac385b847b0006ab418684f2061a8aecfa5fa99a0bcc1862062c01a682e76e80f3061b8d84eac7fc8802d01af906bf41b330a90095325053f419e7)) (cond (Nat.blt j 16) 0x42bcaca9f710a81063f819801f106f0096403072ea502410196f606291c89e901aec06588192a681aea064a1df01d837260a010dc983806086542c12d6a470a8721804021c858143706fb87a4021cc5411402a1cd010a5070069a429a0e590a81070005064e5dcc1ae306b84191bb5106484196d41df4193b061edbe58b5462f0a3063dc3b69ca01b9dc54a069ee50a8101de41937065a4c07b00db95304193476e06af81abc7c18fa6e83018fc06df56b01a74626064e1dd1e801b3f062271b95dc4b07fb6552413b93ffb7102417f100ed984053daa1b716c1b95c42b0540ed871804585a8e1b714a81521c40b0406be5f8061b1ba9dd8ec91ccec55d1801d9418f106acc18ef066064f41b725a176d064b4032e54c152206e2b100a7634057dc1a3b001b2906cb418ec07100cb50305ab41a23769064a7fb715241b96c54b05aa7fb714a416b606dad5e81a625f4163062b01b6f06191b89d908fd656c5f846b062ebb73d52c187dc42a048a7b963a069ee10e8112d13900db841044b49ed8f54b044c03b618e0186dc42a040062fc1aa1068b41857a4e5325bd52c15c0065fdbcd0e1cec18fb6fd43906ed01ba6061841b3923037e39aac50e10e307e5612f81c6066fc68d09c19bb6a326c0e5101aa1063dc18bf069fc18bd7310eda87804a061a8dc96a04b001bb12c2f8197c6f0436 (cond (Nat.blt j 17) 0x106681dc1aa818280ea4630e7621805dbb7168100dc951042a3f72552410774712b45b8067c8032ea1c1363070818bc1af76a97f706f887bc4947ac4a4eb86c42b052c92ebfc98a052c95fd4b0721b50ac10648c006edc18f47724b546b07106132a0a933e37e76606fed8a81af26a42ab066e1fd01bbd5fc0095426041b509966019bf066b419a9065d43ac4e5fa5f94037250c100dc945041c819256a500c542304196a06599dc04a725b552c12bbed9f54b069f258a811bb243f43ae9ce010eba878052947842a190a01b86c54b0721b552c10eb863807aff72281001bec5fb06b8d9d5f8c1bae0f14ed4651771b667386a942a04029cc9011b746ab86ed5b06e3b65a81fed52090658f54ac100f8d2a98ea54a813e70699d290007164c9819aa36672e06f8d7c81aba66c062f1ce9ef01ba5433211acabae9b716c12ff5793e500ba872045b192a54281066b61aa552810b8640806e1b716c1001b7842c77b4818b5733476cba965904ba96f0e0a97218041bb04c1a0bf419a172506ee97a41ab16637b5065cc28decc8667064bc19290e20ec0710a50bc0f72f76f7066ac02ea1c011641a9a8dc42a06a1b152c1066901e42e190a01b8dc96a07b6bf26c10740018492f63bf6fe4237ae065b01f0d2a57a056a77c08193e07d001bb20feda88042cc195bb838e1ea50e81069f43b81a2f 0x41a3ba7b863a0403f80618436a18e01edaf98b043b698e0113f2e606d801c3f06591f881ed8061981a26061b88d91063d819a80668bb73e52c1c86f94b04c0678002e5514100c9545055857e29b725681edfc87a07fb7242410ed763805df218b242c176dc42a069b710a810a76208051d04f14901a280018311322b9060e419f7060d4183763f86c954a054f5398dea1b7252810688c3e44e439038058c006fdc8060d819f4067d818344f56e086c942a051e435d8860121db72568137500c95030419fe139134b96dc5b044dee57102c10b51340bc0b70ee0ba0b64b7066a80060b4183706fd9290b91dfc1c3466306cadaf4388edc2a8ddc19fb68b9c3e51c891088cdc4ef87fd4cc1ab777b4f94fb4691e2a6c942a07fb725241001bed06fac64eb4a10a7077060d170f646f3200098627042a42f8dccb8d79c1e019fd0688419a777b070c18fc1b276b9060ac19e90f906fc86ec882a3150a810c38c1cc2e07f03c4197fb6a524101de1ac818304c3c91ad09828d1f4b8019a416d22e227001be80ba0a236f7776b1060bd20f146a2fc4384e647c0722fb24afd78c1d019fd070b18ec1b236b5060941bee067c419a7283f53ccbc95d54b0472c2c41938192906d9a6b2a86c42b054ac1847dc7d018818fb57f52c1064c325b50ac1963d42b0529c0302d019eb4ed7ff0f7c95dc4b041932))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x7724842410623eda63c92b042911baa325528106af89c01a3c1b947576dc85a06a17652c1853c92b042ea14e01001c7a0640738818bb069e41cf4db921090402e4c941066dc183507399bbc19fd17f067d41d419f9067ec18b11b200864340402619141067f437210a010729818fc062d018e2074941bb206eb81baa007643405afc02994d0100d643405ae5aa41aa706a97b5be52c1068b81c4032e11c100dba81043b588601072f819e30696e906da6e17252c14c1c1fb01caf76dc43a04035d88810eea3652c14272ad4bc284880072ae9b710e81401c6e062d41bb10638d9ac1aa9069d69ae14e81a6b743a069ae14a81a76b93b0614f10ac100db741048dc3b69da01ed7f94b069f7216810ed75380429d4860175dc42a0403be72e3725281069ec3b698a01a6b842a040071f5c99ab01b740019757f30ac061b4186f170069061dc1a35061d4187f062dc1c3e20bdd042625148f4ba0065210046099f1f57b1730655240f517d3b872817c0698819f00fb0fc0fd0019c1875068d418a106df41873067c72e5502410c18d5e05b88c45eced85bc6a97d81a6016ba7b953a05bfc1b6300187a571126488507180061a45a81c3800865370437214e01061061bc1a2f065b5fac1877063fc19b15c19eb34e56e6296253c1a633b446e1b252c1854c90b042a150a01424ba8c95b041b3b (cond (Nat.blt j 20) 0x46c81ebf2484241075e000749431f9fedc929047ac1e93b01a7f0e600192e068e818b8075a4612e065a01c64064e96c41b3a06b808c872e1063f01aa2a6c974a041aa30a874280430edc87805bbd7a1dac1c350712059c1a6b001b36068d818b40759402990d01064d69b261281069f01d3fa6c843a041cfa065841c3d065bd8b08ac1ab906bec1aff06d8c19276f700dc8430403721141069941d34a63c42b0694f10ac1ba6c43b041d7f070b01c2a06cc15d41f1d929db10ec1b76c43b042ddcd0196a6230759c1a6e069a818a600c9421041aa900d954505f9b723e52c1ed8f94b041b7217652c1a6c853a069b214a812bb44188a007542405d6a10a81b75c42b071d7652c136a0eb753806ebb71e81ebfdc7a043fae9a0100192a0709818f6063e82855ba7d95b057a83ae9da01bafd98a07aebe62c1fd92109047853d92b048014d04ac02ea150133d5fc0ba5318069d724ac10feb76804ab7ed95a06dfb61681fed91090614f646c1001be8077068b81bea067b0186a073eda6f4069a81cfd728441a2a0749c1cb3063e81bf6064a1ac018e61e70aa502ea10a014a876ba85a0512092a006bd0a2c2b81b10060a81badf72168106f0b7521804037e06aac032a50c16a406af818f406fc018e0072bc192063a942a053c84a41d200689c1a23ba8c94b04036a10c1a8dc94a040361d041 0x478041e1005c86155071e019a80759c036550412745e24733711bd1bc17c06aac5f45fadf258e81005bc306dcc1d6452a16c1a3065b41b6f5f2322065f41b3b26b069ec18f9066941cbd1751ef2a41b81e61ed36f1e45e0277005b8206dc81c240c812552b017c0197173706cdcc800074e41a78063d90bc1b3c292b8ddc1ae0245065c81b782730e50769c197a06ce17bc1db3076841abc06ad838438aa4ee4ac10c1c750e57a57a377f06dbc1b6b06bd4032a11c1141da706ac9ec8f37c001d36065dc1b35076c02f81ab306ae41a75063cd0b01b391d2acdd01abd1836a10a0106ff85a17ac99019ae253901b783b02fb7321b806db08f4032a1941ca8f94b0479948d3584dd1fddb6a16810b437706bbd4a00074c41d336e2069c018ee42706cd0032a59414a50097647041ab80d8742804db01ab506db41bf7065bc1b2d5e46b94fe0f8076a01ab10b60a27f3a63b92b06a56e4ac106dbc294006d881a6a063a01d7958196c06cb0196a5cde81ab206a98c071a01c660b87a00f5074f9dc819b006ab81aa806ba1da329be52c1075e81b3d7a536f09007e001d2f065d81c7206691cb08c4036a1d010ba0da852807b6be52c10da7538041ecbe81b6eb7da85a04ab41f29d7252c175da42a07b7f29e810e4001a3f062f41d6e2c193f301aa75b6065841aff22f56ca63c52b042803227138)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5ac81b606266e306b99ab989c3ae98e016285e12eda6d842a04186c2ee06bf9d982e6ebb61e810019e838d776586c81981941d41cb806ed81da5067b01ce8067e81abe064f019b806880ae54f109c029d94416a95e700ba632042e98c6016a20065310041b385b9181c625f0b6dc95a041afdfedc919045f214f246c1063dc41741730da8538045c4ef15b4014d16048584006ad01932307ac6a1c6c1ac1cae066f81af217217c5fb06af97e470ba862804594006fd81bb467a67e06cc1acc0258a0197706ac4192f077806959601a01cab067ac01d90c010a97438041d7f06bdc19b106dbc19a9066bc19b9073dc1ba106db41b35073d44ecaa85b04e80218c941060d01de906bc81aec06ae03dc5b002e54941863b92b04ac01bb25f26b37b47a406ca85b5ab558c4ce9b721681c85f94b045b85b418ea16f171005f5106e841d7253817a081cf106cbc1cef2b2272239001d6b17c401ba0075c54dc1aa8064999a57fc7d46c0df92f8197a1be141b7c06bb01aea2e9a86c94b04036591411f8b86d95b047e0acc51e56ad376001d6717830b6c1c7e1ba6244a606df06b0197606a9019226655fb1f14ba32b066901d6d076ac4bc1832336071d14cc5d4a26d234a86d95b04ab0ac41b6b27b0ed943807f725424100dc94705aa01ab437117e0c6b87a418340a95208047c41af91bf1be1b1 0x1281e2a5f83a86be06d841e242459c1df4068cc182f060d46901cf1068f41e3406ce41b3d00b643406db210e817bded9210905bcedb7252813b200dc923058ab617a52c1139b6d853a040112a07959a01b75dba950904e94bfcdfc1b72078067c026286be6a01b14eb53406cd19c0187c061f81ce05f13373f83f100206dcc1d3706e8419bf06dc478c19ef067e5a915914fd4cc1c7967f7a76bf56d560007881d81be6067b819f8066787d8d181bba2e606e2fb30bf04061e85e43b650a0106e06c8422e46323bf6331f65372272fd2221f72286a71f81f906bec0085dc19ec10b90a2c7801b01bb807406f91c1f466337306bb0196a0642237f437b6f306da01b665362242fc2212262276a62250019eb0cb8c9286fc1ac1bb707306f8db1f306bac19690632220720a2073941e2606cbc1b2d12c1a01ac4f87f3061c5bc88954d4bec880899a9721b652c100184300ba8640471bc07006f07f073884505d0f8c1b2c061b851a93a7061f81e310067c6ec1bc1b81f81ce10679c36e98e011842be52a00fedc50513773e006ca4186b0ec943804694e8c187a078b400936c6dc1ac1a81e81cbd06784bc0bc4bbc180dd41dfe061a44913c001b606a06ee921ea066d18e419a806b881960077c41a41e41cbc067f13501db206ca819e0067b01da9141d2406eb81baa17f6b05e85bf5fa7ea537) (cond (Nat.blt j 24) 0x1069bc5799d1eed1ec1ba7079c0187d074fc032990c106ff0fcee369ce817a577506c00dc645041b7c001bef067e5706f766067fcee51cc1a210738c1a73075958e01be77e1069ac934a060d484743c1bb506e8c1981829061dc18bb06dcd3ac1d3b381ad3b06074b53bc1952c64e9c86810b9310804c5d902810087312052b92d52a81d690759c1d654117d1e12001a9d8419fa3b400eda75051b41be9067cd1da7ec4b05f06db18c5ee80369d94146c060841bbf069bc1a63da7e64b041bac6673a50875218075d790ac1da7ed6b041a67074e758f90ac1eda6329041869074b4182706dd418adda7ec6b0403fb194106a84edee75d4e8198a643a051f01d3b074e41d37985a63b06e5758ec13d1a0021d448101973006cbc19ad078f819eb072b64e9d0a8198a743a041cf53af01672d06cb019aa078ec1ba2060c0021d0d01074841bbf43c739769079c81b7d0fed64807b588424100dc623069cf18ac106ded7e81ba900a654505fa92b0e841bb0066e81c36b8da75a04c5fd074a57fd4e1d0a814a300d724066f4ddd0c41bb7070cc19bf070e41a29da6ec4b07b699024106cd403fb114146c517640a041b2d4fa0b9510805cb2569c8681a73c42b0769f90ac1b5da73a0400dbe82e1d4e0137b068b0067006be41a270688c19f77bd065dc1d23078a07b4c06fcc1b7d06decca10881da8 0x10b1061e94f17071a01e62069981da64386403a60d01069adfd5f941ce973fb718a4142f067e02b83076e82c47f4d0075327046524002f1ecc1bb2068c01ee1069b81ce84c1c6495a743a0656e9ce81ba7c64b040076d83b614e01753c62b0617710a8198ec75a04261486010019ec502c9ea41a64070d8706fdbb73d92c106fec1823073ddc8c767a070a4288186b52d06e9c1a25201c39078cc1a37070dcd1664f24bfb69da41ba7dc4b060e9d0a81074983b6a0e0134bd4ffd1f00382b1e8c1a3e070c1ff81cf26fefedc769059d01c2307c0619549c18a7072dc1cff000006f041c32078b01a3006a981eb152a06e95a643a041d65075bc1da500d9834060e990a814e6538642a05ef01cfe0dc753804793fb718241fedc64906a3190a81a85c64b05d53182c146f3f2001fddd81a31073cc1bff068a5106a07a9824ff063074f4fdc007e77566706fd81aa6069e9006967f3bd070f1f981bfe068a01c28072901a30070801c22077981ef137299042414a506ec41e7a063a418a7075a4b074fc64e02f44c53e424a20182f481ba5073ec1e990b53108069d710ac1537641a044bc0079770070dc1a752c1919e9f852841bad1c1d3b983a42b0418e4070881c7e7ae7acb5d983a041d41d714b6001d9db41a2806fe01bfa069cbb7190241dc6fc4b052d81b7c56506f778001cdda81c31))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x41f3a078a403550d01ed5f64b041e2b0095434041b32078901d7407dadf481e2c0f3440254c80106afc1cb107d071dc1c2306a841927066fc1d6b071ac1f2c0098436040260c9c1983a62b041dec00b84340450698c29a6371928195dc64a06e37192812c6074d01e681c8001f2098dc42a0657710a81b8dc43a04700ed950041d2f0798c03ae54c100b98500400fe7f506c881df4075901cc1f3b3c0298c94107f06abc1ca1071841b41d3b070ec1efc076e4c35c101dfb0e20ed985804183298dc43a041e01ef6068d400fa071072881bc1c647f106fc01a6e07bfd90e4062063d03981de6079e81d6007cdcb301db8341f01aac071f8186c76c070074983b654e98ac100985340402e54d010d44c1cafedc6219041828003d41b01c7d06a070fdfb1af81c6d07bf9498a543a06e97192c1075070dc1aa5074c41c3107bc81daf00d943407b67d92c106f9c1a6507bd818eb0bd076f41e71074dc1f2eca62109065ce98ac1076b402e5cd01071c9e070d82fc18a856a43f753a62b05fcdfbc3b660a010729262e94a8198b753a06dd7592c1078f4995d771928106500ca603041a21521a60b04990288052f98ba75a04f071f2e771d681001d7c075f81da00e27b9069d01c660640f606ee01a36060d01d2873460371d0a01581c25ec7f64b050070a81ee5062e82b01dac16c068e9aa41c38 (cond (Nat.blt j 27) 0x41c6006af81db00bf07e9c1cae07b06d133441c83075f87583b654e015002cf1680bf073c02f41cb2060fdcc41ce006be81dbc06b5e30760ea073b01cac0b8076b81fa5079072c01ee8139064897925d6992c14b807b0b97538041868076d81cfe93ba52a041f01f41eb92e107e0e207f069fc280b8c4840164060ec193e070e81ab82c4dc8142ec1cec0b9072b81af6076e019c4b42b1cb4031951410e50739c1cbb0a0073ec30e076e77196814ad005841838070dc1901af3076d52e16a04064ec1ab5204d050d98538042dc1ce80b5072a84a42a03881ce4072902c01f7d062c81da67b20b6621c60b041a7907b755b400883400bf13d060d01c3306ac419371e906adc41300a70b4073942c81ca706bbc1db10601260a5073841ca10ad062bc1da37af0b3726072d44b818f75b9061cc18630ba4ae069dd2d15f9d4f10ac10a85a398dc75a042a4013a060c41aec076b81c3006ab9d12306cf81e30076802bc1f7706b782f01cbe071f82a81ca407cfc193412607899585c8c1cb207d8c1e38078d81e320ff34b30a202dc1f41a7411f06181712aa74c60b041f8861d0281075895cc1ae4004dc182e06ba41dab070b41aab684802b01c7b064c54f82e41e7bedfca9a041ae0ca7f64b0402e60c81060e01daa0018693418670ed9838052075801e744d4002cc2981c75131060a1be81ca9 0x15f406007e0a21018e5075ac192398ba73a06e9b712c11ac0709c01b00629c506eb81ca606c904c81b62074d01bac067073f01844983c01881ce407cc01fad066e81e7c39de42823064897904d0f127074d84fc4b900605ba07ab97bd7c5d07b4551918c1ae5d690ac1975dc4b045a90d0031900c14395ef1d0006b018a3072881b2012e06cf81d3006ea018c1cf8744883b1e073801f2c07ea419b6079e0a77507ffc18fe5e01302c48c1d3213b12a31c5b607aa97ad7b5907735100ca541050f9eb01d334ec06594d526063ed4941d63062f402e5cc810eb973804cebfca9a065f714a814bf12dfb69a81a65dc4b050ac1bfb43145000690187b071e81af812606cd81d2806e81b073c150fa0e4581cb807c901fa1066b81e70973a42b05db01ff6063d56dc49c019504c10f9074a04c4482e9f71ac1456ac1e7f5e05e2381b03b65ce014e1064e93ed3e81d28cba65490418ef074dc18b10b97218065f690a8100a654107fb695241feda40907b6bf12c197da52a05486902c1071fc1d948601a65c42b040063996a1cf7f29d5241fca6549052cc192c003cc5c4186806c8c1cf52018e35a51200ef0629c1c6706b941b6d072f431d90a010e60b000ca747041ca3066ec1afd07407acc03b6a581641af8feda64907f299024100b9852056b41d7963c0629400ec16a061841afc075d81dbe)) (cond (Nat.blt j 29) 0x1063b9f801cc195a063e41ced63e0b97528041bf20ad07589fdc1ec5e01ba806d06e079c0193e0a500ca655055c03801b94e01d94b41a01c15bc1ec1e01f805c1f3a1f4063ac1ba607cf01e207e17be00cb957053b81ea5061063d45d41bef07dcdef18d559c1da5e994a8106e101d26068f880e87218065f710a81074063f81cf8078007bc18e67b806fbc2e194a010a55f6066f01938064c0036d9441301db987b652a04016d1eb063881b7d07daded01fe8068dc19f5281eb7064d41a41e81b02d800a0ec5b07a818e106df01d6e7b30a1074d837190a0100c6541051ed62c18ea07da81e7400a87270418ed06f8c1f670a0e8010c41c107ead1b01c3c073e9a00ca4030690f102c1068c189a086902c1067b5ad0361c86010650d98218041ead063d4192b7c1def85b973a041ebe5ff07b48206f06c0ab06b06146c6801bf062d8197953417b53300c063901f36075074a85806f818b506dc01d6206f881eb4135075901d6606ee9e9c1f22075d83cc38c3b660601064b5fcba632904036e98c12f2e990241ba6c64b04197352e17e06d43f070bc4dd4b41eb700eda7406e9b10ac11735f633398a621a05d7718a81621c40b0401b3062a81ca906c9c4d41b65074dc1baf06a073fc1904a43cc4a81d3906495df028265e70651621370739c4c5207ec018e94c19bd079fc18d6f41eb15f2 (cond (Nat.blt j 30) 0x107f941fe366e00b875205bb5bb02e1c420100a7421041b2a00b9756041b7907bbd6b81831a71c60b065771d281060c43e5ad84b214e9c6c106f801e700032c1d8c4201007071bc0241f6000807d8401c1f6200607d8c0141f6400407d9400c1f660020a2ac0234064ac1be6076e06d83ac307ba8f00ca641046c40075232064a41c2e0e9075f818330a0e5fec2dc6d01be4079c01d700a0c41f7a076a81c3207f841d660758803295141639067c4197f065c419797fd0b96438041eaa07989cee50a8175b943a041efa07cba1ee50e81a985329041df8066c0196e7fa0b85318042e194e01067daa594c6411730dc9658053f725be92c10089860b1741d01a41928063f41c220bd075c818271a807e981fb57ef069c8f965a42b041f01f41e7f065b4407c8d99038088c1dc7853f819bf87b965a0429c2c0281ab9eda6a0429c1d2b0ab0088818f906ff82e41d6e0608c1c019419242c1e41e7c065a81a6e07ffc19281a406ed18b018c49c1e300ed064d82ddbcd9900601bc19019230b81a3221063e01bb3073dd9a0c385a6521090719484241078d65f7196816260b3074c83a4707f002d01d691fd063d0a073dc36190a017c1f6206eb81f64078a1fa5f98a4f707ab85cc1da206c17e0ba6528045101d2f074ad88cd00fa645041964073ebb63e9ac14ef001f7807fd41d81a2207b9001f7 0x1068facf694a81063001fc286173c066f01c6a078f003b718c107cac1cef06280019440c1543610b0421d442010875438041be9201aad73393a641a0418a207598019040c1085420804187e62108741080509d842812a0277eda74190400730a0d41c3e078c01f20072a01e9cd48f41d904201733edc4109058869d7106c1001b41bd406db9c849c769f996c12625fe074ddcbdc9dcc0007306e06d070e01fee22f4fd078a8186f5ed068e003b719410ae78283607be41c39078ac1e2d072b5f801cbd07cec7ec88bfb718641222fed6219041c41a75723074d5b48e061cc18746fa201d6f06ee41b6bedcf65b04371d5201badc54a0475a0ee90a815f606cbc1ef107bd41c2b0668dbaf29fd96c198dc54a045a05b000636f76f81aa061a8400b9830041ef1065fdbf17b1d4b186c15f100182e4f58ac113407ef294b186c1166067f40063741ae26e7070a01eea070a81dfc6eb13707088197c07ba29cb186c12e4ee9ca8126e9f592c106ce48f0079a759070901fba1fb4e906780032984c107ff8032184c1079242821077d07981fea06fb01e7c060c8a070901df607fc898e14f186c1853a61b041b340dc8548041e7dbadc74a041b7c06fb24ee90a8113607aec48ee7721681296d40515441bfb07ec47c93801b290720dc9738041ff9077b06f81e74060a8254c4201071fc1fe9))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x107ad20ea58a8106ade1ce90ac1fc962190418fc5e85e900eda84041a6a5ef003943a83a018e60a1fc1d35074941cf9072bc1b692a6060e02865574069acd068cc7b003660c812750a1807072982881f72068c060879c6ac1c7c06ad81f2c2fb7a37a273573b070c9dc41db4063a818ec003801f636ff0fed83805e97fb188641068940073d01d300638469c1ab277d77f77e7a0070b870639818e8002fc2f039038872a0068b4798283b27000db933041f01f6c068a81ca807c8818b800b9530041f79071fc283d56c0698c1cf1074b42877062fad7718a81b3dc62a0418b907cec6f86881c7306ab41f2377877a77972c77b070a5da3f29906410638018e2002e82d82f02f81ca307bf418b3079d41cff072841d290a1cc1b01f39079c58ec1c7b071becf6a0a811dd958f0021d4c017280b95308054dd8428107bf54e0842813ea0b186c1002d82c82dc2c42bc1941e6a071d0286c071e98d01c6807ccacf690a8100da8440402a108c10b98428041b3626f0b98308040210c081071d81e68073b1ffc7bc282ab93c62b049dcd6e72a50a2c41e6d07cdc282b53a068c418ac62a00ca653064e994a810065217041a720a1a43a41e4287106cb1cc41cbc073e01f76062c5cdff99486417630678c8edc6109041a9773700c7647066171d2c15acf190a81729075ac1bf1736062a7697992c1 (cond (Nat.blt j 33) 0x41f6d07ce7f298ca41068e8eb019a446e005804f04dc1d7f066d90d418e93b40668d307fc418fd2d2bc19a14e25300a3dc28210a396dfb58a8100b762004013d0a4ac4e428a80747c1a67068a7f725964162c961a0402588441fdc9219041dbc00c762207f7188641681d2c075d819ad074f018fc3cb0c1e2a38d07fa01f2e063d18f4eae14b246c10fd004b04c41b01a3f074e81b68bad954a042e90820173ba42a04015080c107f801962063f01b7c0edc648058d93fc3dc18b9852c90b041972063b3f29d964107efc01260a4841d3a07be97bc1af407cb86074c81fae07c9ae8f24ac1258ec1ebd281f636322c03f29d41077e31dbe56c1068f01dfd06cf40122060068cc28fd074d81ef65eb06bc01f2ab86c95b04bfca8659041d2c601dfa06ce91d402a109811aea3656c14e807e981efe07ada8ee18a8163362afc86219041a350dc8648041def003f418ee73ba82a041ded07ebc1934064c400ff0fb0f70f60f8068a403f2a141073cc1da107bb403f2a541074f0197306bb01d28068a0037261010dc874804186d076f01bb406ea81ba4076cbf25486413d3d418ee4eab3d762a0428a000db7350418ffb7dc94a0402dd8c01a3b762a042dd0820107e9c1f753670618c18fe985420907e55082410ba8548072a3e56c1003a83ac6067e41971073f01eba5ea07af8287207de81ef2 0x1006420206eb721a810ba65480420b90a3172065a01a001a606ad02b41d7f06ad419b4065bc1a1eec01a91a01a61a51a206acc1d7e00dc874041939063e81db507dd59a81b6f07e9c032e48c10779819fd06ac828f80a0a01fb407b46706acc196c56f0624280630640069868c297417f17d0bd06ac0297a0a3c41a28076cc1f716a1069c9c741f750aa0b80a9075ec2a1106b500325898100c6325041e270778c19fa076a41aaf6aa4428610a08c1f7b07cd43b718e0100ca621068f194a81a3c762a0418f1067dc1a79076075dc6f95b07f71d9641072efb6548641067801ffe0edc74807fb6506414a8ba7d94b041e390eba428043ae98a010a74208041901a6e0a606a8c016f673fdc9519041ff446a072a818e6fdc86590401730a5845bc2a81a7d067d41da007cf99b81a3f24a07d881dc2941d41d81d68077d828be076c819e9075e1d70d0c1c221b725486410018e300c8732059d83b71ce01005b8293c16a16716b0a5069e01d7b07ced8c01b3507db58b254681fed9519041f370a2dc1a38067b999ffb65964100da963041f3906e07c06c3d047fb64864100db923050077ad1480371d94106a074f01da6066f41b36075b01a72070801e22077f0b07992e17652c1777069c819701028b707f9c1f736e8ee14a8142507bdbf214864152c66a3e5005804e81d68ba6d95b043668)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x41be00708829e1078b81a65079d01bbe077d01dfa0f46f54270a1b81ffa07f98e069a14f01a3243a07652043c4fc0794fac76d94b041a3d00c7632043ec1ee006bc6d854a07b63e56c1007a879c78c7844841af40a6f01e29069801e6f077dc1fb507edc1def077d41fb90a4d43b970a8e81938086210804298842010b621080402190901071f41c730719c01d9090100a65240402d949010a8a41ea0079e81e780670ea07f981bf606fb01ed1a01be60e607f881f0a103a1ba42ac286207fb81fba07dd29db24ac1068ec28840b7ba6c92b041a2442c07ad028624f24ee068c13b001e01bd1bc1b9077fc1a36064c830a4c4286107fb528028755a8ca6f95b051801eb207c066901ec1e801be1ba1b5077f41a340a4c4196706887f29d8a410a1b86065e81e94b019fe5ad0a1c0296400b763206df721a8103f2a152410ea072801eac006e06d41df7068b829ac00c865507f218ca4107377376a852a055e001b40a6886ac6c03ac1fa30b80a3fc1abe068d81de107dfdabc1aa006a06b00fed95041df2068a429a70e50ad0b6076a02d41e0184f78e4a806494c071b01c62065901e685c1a2b00c76530771ba56c10dc6208048064e419f30a30a184373a862a042b401ae1a51aa0e506ae02c41da3064dc19f10a10a0fc2c128d6bc70648029a20a3e59078c41ded068901b7d06ae42b41e7b 0x100a6426042a7f07bd81eee0bd071b01c620f13c02a1d5811c1a7b0da76380419b700da75306a16e52c1073f01f2e07ca01b30a7dc95a07b5fe56c107f9129d88dd074904001ce9078f420a0a5cd418c1eed008a01c640a0d01ce80c1b2a4fd62162c07bb12941862073e01d2207c91db71528168022f072f01ab1078f01ffa72a079b81aa5136952c41b041f276adfedc419041cf4721a85dc4b04022022b22206cd41e3807fd83901ff8065e41ce207ba02a7b067070d0282a070f81e6a06a841cb8cb95219041901a018c19c1e7747c078d41aac06cd5213176207c8d7d9cc9cb4037251810654208057aa50b042c1b85dc4b07fb704241181974666577567ebafc9b0614f706c1068b6ed85a043fad8e01008807e47f47dc1e3f069d81e2b0a284282d07fe42f1381cbe14b706c10ea7638069bb6168100ea874043fa98e01eafc98a0401f91f61f2078981fe40b207f981967072c01eb60a9a55070881ffa070b01e38496069bc1dfe10296a0a1e8282606bc12e41faa5e16ff5e647a07ad11b43902d55e41ce0073a81eeca6dc54a07b73e56c1007d87b41bb9382a664429f307adc1964483188420100c642404d078cc1a6aba6d92b0454e8065f01a367c25e15e35ee5624670be007c87a42a6206580e072a41e31069a01dfd00fc984041ea8a76c94b052f02b57814fc01ef1e81ec1e6) (cond (Nat.blt j 37) 0x4a849e81eae0a1b81f3e067072d029d90e01074d402e590010a3d81d2c065981967067b42a67079b81b6b0a9cc1db0076d01db2076a8c0a480282ea3b972a045edf00db861041e7afed865904283d0a0ede810070ac1bfbfedc51907fb259641962c51b041d78972c51b043b25d2010748a1f7252810a874380400a9889ac9b49b02a3c06adc1abe794e41e7f06d8029e700dba870419e2079b83ae1ce014c306cfc606d8028ed06dfc1930bafed8a041e64002a3e26906cf028ef066d41e69baedc8a043fae8e010f66b406cf04cc0079c9dcdda819bf070c00079c58cdda036a1ce01070d00266263079dc28350a8f81c7d722720070c428694f1118801d2300b8634041af400b87300459028f50a3a4187d174009949888f81e740a0c81c7a6ff6fd070b828660a1ab2a14ca413c283307dc42aac07c8c1efb30b0feb83d92b0402e14c010a3ec37730a0f45801aef098fc1b3d6345300098c8fc1ae5079c0282e73e07a881ab916a07cf1b881a287375b3008e49888ec1aa5318d81929067895ccf068c0192a3828e307cee54b042c1a3b872a068ed50a816dca150681b54dc1b04023c238233071bc025509c107981d841e7a06ac41ef60ea4af070f8186c066b41a2007cb81d2c065318ad49c906cd0614023a23107117106d901e670a09c1e7906ac02aaa066a01cc1cf10739c1cbb076 0x4ba403dd8d0100b9c035d8d0100b944cc02e41f800b8debc02e20699802e106fb402e000765370402e5060a802bb538002ab32be0a5901b3c0a2981ee20740a2a81ee606dc01b7607bc1fa0806ec41dc1e1c95cac1ba51716f71aa065073e28f258a810096421041bf500b88aec9071142a3507c841b38ba3d52b0461c7b7fb54864107ae7f714864131c94182a00af8adc1efd06cd01ee90a4fc28a50a1b41ee10a8730804b0a1f8286e7e007aeaeb21ce811b1ba3c52b041ea806a00b8732041eb3071f403724941bac973a0459c1b7200dc52105ce5482810758ff71482417211e16fbb76ed5b05ffc00aa84ab0ab8acc2a240a1e81eb606d91f9028b607b8028a007a8829345828620aadc287e07ae01ebe06dfc2aa70674fa7b973d0dc984804193f2cc201d3f341d65281a207680dc843805f901c227af3d59d77776190779ad8b146c1076b68ee58a811ac0a5c1dd9373f501db07b3a7dc64a061f71928100a74260568019740779555802ab07ac1ec419fd071b81eea06c841eb606988025485c11b121ec81c3b7ae00aa4a8828380a9f42aad07ab9ebc193600c865307fb719641067e4292807ad02872074d28ee54a81065b5cf0196e101db91819e8ee50a8107a82e77192810a885ea01c3329da81da5072ac1bb6001ea87a9067d41c6607ab0032544c113721cf01c317a6002a6f)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x5cf698a8100fd2cf618a8100fc8c8803f137400fc2cf654a8100fb81bec00fb6cf5d4a8100faecf594a8100fa6cf610a8100fa0b9003ebb63c92b0403eab53c92b0403e306cbc03e1b3c962a0403e012400efacf218a8100ef41b3500ef099003ba06dd403ba070e003b9070e403b7b3c942a0403b5b3c542a0403b593ba82a0403b52ba00ed58eea0a8100ec60ee9ca8100ebe0ee5ca8100eb60ee58a8100ea4ab403a82bb00ead8ee94a8100e9e0ee54a8100e8c99803a663b852a0403a0a3b752a04037ea3b652a04037e83b652a04037b93b842a04037b73b842a04037973b642a0403764a500de12d403770688003732ab00dcc7a4037206ccc036f063fc036f062d4036f73a842a04036b56d00da81a2300da93f0036a06df0036a63a542a040367077e803660788c0364839752a040362839652a0403607f500cfe0e550a8100cf81b2700cfc19b300d818e08428100cf8a98033907df8033aa975329040338ca6532904032f0fe763804032d0fd763804032b72400ca83b1d8e0100ca03add8e0100c983e4032506dc403240e763080403220b763080403280ba31080403264ee00c982e08420100c902608420100c8819ea00c8419a500c804e802ff13800bf81a6c00bf41af600bf02548420100be819a400be41d48420100bdc1b6d002ae400976550400ab881be0002abf063f40 (cond (Nat.blt j 40) 0x187c964a042a1d06010031b8073dc28a20a98019700a280036a54c107d078f42aef073fd506f8c8a001b60af982c770b19428b217d0a3e028a00a9801e620a1e8287c0a1f81cf5389a81e3c078e81d24073f81a272220ac906a81be200b8630042b273210ac941e35075ac1be41b7165075b4029d4901170201e222cd065d428f407ca001d885c1064a82ce20b3805c85c41fb52ad00a642406db5d4a810b1ac1d650a4bc1d6f00a7420041cb82340739429200a7e8a075af5d7a52c1a6c854a041cba0a5a000a2a45d028732eefd952190419a0ebfd98a047ec00a2985c46a82872073a76ea54a41078bc1cf106ed4bd41e292f706ee0286d077dc0361cc81107e42ae00729c3fb5ce0106b070a35dba56c1072ec00ab84bd02831db656c10068c2c340a8942861073af6ea196410a880283c0a1a819620aaf8286816c07bb01fc5881f41977073e45f84dc5ec28380ec873804bbc1d403b26101242ba40fec738047bf1dbb56c1065c803fb54c12f02a82ef063c8037258c107db81f6c07be01cc1d82ca50a4abfa588641061f28f1d0681061e71fa5928107dc40fec865907fb25464107007da0043206bbc043106efc0429ba3d92b04042ac73d92b040428b73d92b040425b83d62b040420079c403ffb3dc92a0403fd36900ff2cf660a8100fe81aae00fe41abf00fe0d8403f706a9003fa 0x16b6a3a56c10a5e41ca4da5e94b0429e217900b17a0a48c7b828ed06be0da01e7506ab01afb0a9c42b3f0759aea54864107ab02ae617a0a3bbb7244241fec9109042ec18bcdaec98a05f8429b977b0a59c5ff2a148641d85ec4b043a40073fc2a6c0a6a81fe0072a82b36070b298b246c1fdc910904006df02aa90a38c79c1d3c1fd0b0b41bfa06807d9c6f5e7c1d650b28828bb0a2e41ea30ad942b2d0a9f402ea554106df81bb6dba95190458402a6108107ba9f07fb0025884c107fb5f067e858d90acc42a7306bb41aea064e02ec39828b1feca95907b6588641eda7659042c92429510a07f7144241cba5109048e0c00edc930403fb25410770a5844078ac70b0245801fe906e80021d098106b9c6b41fb6a72c51b042b21001fe00b0066bc2af63b29a81d8e964a0698b146c107f8c2aa1e990a81da6e94b04007ffec9219041e23d8ec96a0419a7001d9082010b84208041fbbb8d964a0401ab074807841bbe083074a4287f0aca449c1e6706dec287d301f2b1a10a2ac2a69065e48cc8c8890ed089819a2077f402c2a2a780206fc28a706fac037255c10a1f81d2c0b1bdd241f2817e0afb86a08bc1d6800edc53042af5072f01ab10699c2c7b0b90b2076a81dab07ebd8a5506810b407efdc5419041942f1b0a59c1d610ba1f806fb41d3a2280a1ac1a6e078062e81fab07ecc2ce4)) (cond (Nat.blt j 42) 0x12330abd81b3a073bc8a06f029ba0759c2ab407bd0293a421062a01ce306cd02a222fe76a542a0610a442c17c1a6db694a816800681b80a4a81b350a6d82ab01088c2d710b3ba6d94b042af11b60a4fc8a8e901b350b5c81cea0b3c829a50adec4b02aad07689e07ba41eef0a49c292b1f3236075a81831078841c6f141d6b3af075e029b307b8c3c02d41ca91ee075bc1dfe0a7f5db215281002aef0651b40a4f48a0292706cc8e881b330aab42c7106cd42aab0ade42c6307681c07b9c292906f8029a11251702b1101b27a76d95b047c08cc1d67071b01a3c3ac07007b801d75072982ec1dfbbafed7a041dfd07894eec00b1802aec0621b10a4e8894292406cbcdfc1b300a5f85b4ab82b76122075f429280ab9819f600eda91041b31601ee31b10a4942cee2a579d8a81075c403faa54106b0fea87805dbb25681068d5795ec92a041c2c7b07f6fec521904297ba86ec5b06a17b12c1072fc6c429bf0a79c1d2607c9400a3f82abe0a4c07ed81a72e807ae02af00b39428fa06c94dd5de02ae206c98297406acc02e189811eb0adac3dc1eaf072f01ea106ae02a7f0b18c1b27075c8e07ae42af31a70b4d01ebf0a3ef61ba56c10ad0f400fed74042adae72a1882410a1c06d86ff2ea442410728769ba56c10ee3c1cff07bf8800c94150694b246c1a82c91b04d76ec94a043bc38c2b7c (cond (Nat.blt j 43) 0x10a88c600dc9520403b7254100fdc95042b360abc01e38232274bafe97a041e2f078cc00a5f099c2907cc620296a0aca8cd029683ec06980ce4bf401948081101f6f00954240401d9098142a064b82e81a690a89c2b330749c1ca90040a5e098c2807be54b706c10a58c1a3b3341ef0a5b6577252810a8b8cc4cc000a5d49801db807d1ec07407bfc7b429630ac841a310a4fc29610acec2b2706db41b6a74ee81b6b642da823923707480dd01f6959a06cfc2076b82a2b7c2a41ffd06007706206da018370650a6f4007c1eb0a5d08fc293e06da4ee55641b3e0ac981b6a602da7073fc1f682363730a9808ac0194c0010b1e499ccd02d260a6e42baf16006dac7aca0a79c1fff07ff429ddbfa56810fe9538075ffa568100fec1306dbb2568100ec912048f654f042c11f8c1f730a041a428ab001c8784296a2350a4d01b3f3af2cf06cd02afc06d80e0b5f41cf507cf88b0da48b81ebc06bcc2b30076b41a41ef40acb82936101c780a8901b003b2518107fc41b3c06d06cb6d852a04006f1be0a59c8c8293106cf0eb08301b310acb4b22936607b942af906cf47f81d6a0ae8c1daa06607bc42b2b07bdc2cfc07389dec1e210aee4206b947a428a906e0600611301240640631bb4380a894006e1bd0a5988c4293006ceceac72c1b300acb0a22836507b908d0036595410b5e036590601 0x12a0079e1284186b0029ab0ada43948d42de4069090d90dc2a33382b6b0a6f4aa08d0dd41f650adf41e200bc07d9c29eb2b90a6a429b306ad92942a77065a8cf01aa137606a98ddc1eaa076a08f4de0de4de8dfc1ced066fc18e0063c0decac4df0df8df40341a029aa0ada829bc2a70e423337407d902b7c077fc2ec1f662340b78c2b68069e029a60a6a029b20aaa003b6a541068d999d3069c09c01a4406ad128cdbc1c02a75069fcdc01ea8076988ecde2dbb65681376370b92dc1b04dec1ce9066ec18bc3772ad37a00907ca829a2068cc3b61d2010a7acb0a58403b65d81264382d690a6d8a8429fc07d9829ac0b5ac1f3a065c980afd82b6e0ada82b28061b06e01e70076a321b656c1c7ed95a049a0aacaa899498df881bbf062c44d5f803ae90e011ee079aeeb219281326079fc2a60062842a700a9981aa0dc8f95b041d000b82270a6c09ec4077a41efc077cc2bc1f3a0a698fd42a68641e7d420482b680ad902b22079a81da2079a0990984a9002e98d81076e803ae1d811260190b52240a6b49e029a32793bc1803a5d5410fe95480403fa5d0123476ed95a042a61481e763f92c2b610abec1e63079848f4a801e6b3400a5c003fa61014c03fb65c13b50a6989c41de90ae1fd0a507cc0297c0b4ec03aa548100ed952041b8036548c106e2a507bb41eeba86ed5b043fa1d201))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x122e1e42230a08c1ae10ad8c2c6b06ae018260a2841df337947d0a8d512292244b1064c8036dd8410a9f89c01ee30aa9028a23a23bb003dc99d3402a6b0a7bcae81e322660ee07de42bb30b6901d6a06007b0a6d42d231c400a7655041ea80b1802ba606ad41823077c11e88e8197206f801d7c26e0a9f02aa20a280ee5382db715281373232077882c3b06f8c00b481007dc03d09902df3078451942a627429ec2b7078bc98c3ac1f760a6c8a801df7074d8197006acc2bfa086805b02a303743b80a8e803c2cff0af8c032e9dc1076f09ec2d7d0a7a8ad42a3027e07a9828320a6c01d81f6e074d01ab12e10f22620b7c4f46317c07de829e0062e1fd9833e07a8818b907adc2aa80a9f81eb96800f12610b7c01d4e46217b0b3f4d07db5a2e207de429af0a6fc29e900b7651041db33e7062d42aa60a9f0aa82a2c081ea227c0a0b81d3206abc5a05f018b658cf01eb7062dd800b20c0730ef23f0b7b88f8bfc29f50b6510804025440c106390037244c10a790f8ca982a280a6e81daf0a9e01f740aa882d94820100b765304ab41e250e107db02ba60b5dc1d3d0a6a02c340ade88b41aa9065ca18b246c15694744a122d0a9bd2cc1db6339001f6206c0a780aac1e230e82370bf07da82ba40b5cc2a260718c197c26e2b20b4a0036dccc1b7dc95a04acc7e42c320b081fc81ce83bd272 (cond (Nat.blt j 46) 0x41faa4e0066075c08e02c68004401ff907be02e360a9a4286b3670a8fc2a252f0079a04b49f04901faf2b9078c029f30aeccef41fad0af9c29f10b6e82c650addc1ae92244754bf07ae43ae1920100ba434041c45ec18f11a4004a89e42a222ed0a7b820aee81ae607af11c80304a49e02a212ec2c1db6073e42074c802c1ff40a880bac1e631282770ff07ea829ee0aeb8ee01af00aee829ec074c02ea1d2010aa8429cb8c2ac2bab06aec1db44e7068fc1ab432f0b6d01af306bc41a7b26a0a4076b4021884c10ed954806a36552810aaa82a360ba8438041df007643080610e442c106fbc18f80b19ea0b646c1221001fa7081b380a6f428c1abe57f0a7942ba50a7dcb883fc9b8ebc1ae70aed41feb078e83d81fa10aeec2dac467060b01d72064981eb14a30b1a498c998197b0b8812e03c400a20a7902ba40a7d8b843f89b4eb81f7e0aed82bb8078e43d41fa00aee89b82dfd0a6f02dab067060f9b46f6970a9c9fbc60b1a82c2e2eb1ea00b8642046ac2bbd0aa8c2d3d06af0182a2a307da41f75064947ac3b92842c6d22922e00dba510419352740aaa028a63bfedaf95b06e37152813a423507b942dfb0b706b883b01ae40aec07f08f81976003e49a42df807d591a9549fa82a6d0a6fc2b7d46b0adfc29f12bc2683a907de42bb10b69818818390aecc29b70c2c330b0842bab 0x5307ed81d34142b34329061ec2836ca6521905ab89dae3fb5a81d65ec4b04006807107907b0b0881be23c1fb2071f08d0032988c157f0b2fc18680a1c6e3699681071f42e150e010bab2176992810ab883fb6160126007dfc006d781882940150c0810b54308042ab45a3b5da64a04b8c6001ac1c59781bdb0095414044813ca654190429a20a0982e9d5201073c41f7f07e941f6f7765aeeda6219069d718ac15b50a2b421d48201529430a0407593d66910655130630694819e54a986c100ba76505b92e9f716c100ba745072e988641cba6109056f402a1d4c12bc2b30a28c2bbf5b20a7a76e5486415715720087532041cb2985a74b056b42b240b954380402e551015a60b9430804034b0aad80302e660100aee803c2c6100e0b1c80342ca700c0b5e8034c8403c30a6d004120a8bc0402bb400f0aed403d4c0038af00341f7c00c0a6dc02c29b800a0a6e40242a220080a8b401c2a3c0060b68c0142da40040b6c000c1de900377600207bd40079b02dbe0abd42a290a7dc29f52f40aedc4c4a804a0f841fb307ec42be90b5501ffd20af4dac1efc078d02a630b8e82a6d066f81db8144076f81d394f107484ea82c6b06bc81d3a3e60ed8648041a3f862dc1b048e40441ffa14da02a600a7b02c8206bb53981ef90b8dcae829f40aed02a262f112e27d3be07eb82be80b6ed1d8183b)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x482429fb0aedc287f0d87548041d6a0a8f81ff80b4e833377b35e966a0b89ae7b60e81002b82fc38c3942d82c82f02b438254b186c1077941dfe07c752852898f96d44142bb30a1ec29f70aea428540a0c5eb02c790f107fcc5dc2e5d52014a9a975219051b01e000b40a0b0282806ecc1baf002c42b42dc2bc2cc2f963c907d0a0b42c754018dea36ff2a6816ef0e865280402594881965dc4b041af107fa50d43fa1ce0107fb3a3f6da810b4b6d97712c1321002a42842e02bc2c02802942a81d428250b1b41feb0b3ac02a594410a1b870adb01cbc77f361221a42c10b05e883b659601062c51eccec1fe6962dc1b04296bb96da4b042d262ec0028c2c01f41fc2a42b42c81e81bc1fff0b19c1fe107f942cf506280cb7f29886410a1a1de41d2a77d7b3768079f8ccc3b65d601079ed7f801d484c1074cc019080c107efe98b042c10b4811ccb925cb706c1001d01f42ac2882982941fbe064142d382fc2fb1877770a1882dec7734f9074901fbafca6109043654c2017605ba761001f81c41e82a028828c1e293e906100a9523042cec0b2a82c2e0b0901bee2600675c2b6c0abb9320be0029949c127200a6427056d4283ceda610904287b073f50dd842815b473a074f41ce10097522041fa3ca7521904007607206d0730780a006f07e072842ce526300ca421042af023806f982c26 0x42a380a0f828be076a800ee1240f20fd0f80f90f51261217c1937282d690b4e428710a1b4199ea02bf506de81bf400d87340403f2a50100a542704ea82e6a00db83307f29486410729828604a47310b5e3e99486410a2942825070fc3b25d6010abe8eb8361d4e01003943a83bc3a43c03c83d03c43e43f43b83a03dc3ec1f6c00cba6704186f359d41c60060919d818776776380a36a900cb6130429bc0a2c8293a36b3e506dbc82bc0a2e91f82d72102e3c7ab7e30aa8818690a9e0036e9c410b49cdb01d6c620985ca4b059ec1ffa0a8b02be20ac679003a83883c829e70a6e5f903b654a010a2e028be009842604ef420b5942d630a9fc1d3f0a68d9e99cc18310a8a41c3e0038cc94cfd8a029e60b4c800e60e50bf0ee0a6d42f3e0b8ec2d670b3fdefa14ed86c10a9e8183a0b8d028bc7bf07fd99f0ca2e9f196c136867666f7b50a89426150a01003842f42e039c3b82823202b430600a0f52b9ee02ca57bc0828210b58ccbdeb01b710aef4ddc00e00b70bc0e20e60ef0f00ed0a08877deddeee98b106c14ac0ab0a0ed19cffc03ae61017630708840a2901c02dd94a01370b7ed96a050003903882075b418e60a7f4dd190adfc00e00e50e907ff0ce5ed4183f0b8a9ec57c42a700a9999b02cf60b4f0cec1ffa074ed7bc00e80e60e20b05b94a5077a45078882801852999881ffb) (cond (Nat.blt j 50) 0x5fec28aa0a1d1fe82cc2db60ac0afe0182b060b4fd0fa428700b1965da4b042e594e01004ec4e04b04b443ef3ea0dc97580420af0b6881fc2bf20a190013513e082f7c42f0c18266c186007e07cac2bf3004cc4f44bc4a84d42f7b42b07bf90b80215090142e0ad8d0ac7b02f7c0bd982da10b4fc2ce30b2e41ca32f50a4842ae30aec429fdb95da4b044322083bc38428720afc019373e50048c4b44e84d0eacc981dad66a076b0f9d9a660a986c166a0b6004a84944804844ac4c82bad0a1c4286b985da4b043ad9dc1da93a86666676680048c4c04d84d04804a04b01bd0e910b5ec2cbd0b2cc1c7d3290aaf500a5d4e98029908010b10a5d81caa0bdb419233f900654170428eb142a670c20a19cbfd8d98dc01251200fb13312612d0a7d02aba060ec8673679076941c7c66266366400490029508816fe0a3e028b0071e400f712612c0fa1300fd12e0f81220ac063f828e70b5d4bf02971071dc2aab2f6074c4bcffb2886410b5902eef0b2b02cb667a076c82860060dc6119e02b19bc29f00a7b828eed8eca4a0402e109813273f20a7f99802d6a003c82e90c2010f00a58828e8004804984a84a03f03c82cb10a6063e028e1076b4283b6750b29c2ab137a663071c42aa562e0fed848058ac036a10810a5ac1d716620a3a59c429e9668003f43d049448449c1c6e0b2b82a02ec2b70 0x400c460361d4a010030651ac0f00031b00aeac00c40b1006701ced0064428b20050d7ec9fa6b040105d9e80015c1751f500570f0a90046c692a59486410030b7f000c5cded000c5d949800c80a38400c20a00030bb9c0105c81ec00c5c41c6c003242f400828e300231e9000c70860e30021c614d0e8004160165142f206f2a62c61b040084f819a7002241bc00c4f4f9400c4f02c3800513e07cbc0104f41f2f00316700ca956040099004cc4e84f84d84d44fc2fab43e43c1fd4910c2eae0b48828ba985ba4b044a4186e3bd0a1fc18216e60a4cc2a2d004d05ac59c4f44ccf0bea50e41f2c43c0abc823bc3bb5c1dbe073801dbd6743bd0b7b02d780a4c02ae80a8b0e6e50a1f80182004d84c420a2b0287c0f0061c4013e16813516013013a00eda9404b0be950e0c4390adb88061a41a8507cd028ae0a1c82bfc075b298b706c12b052c0b1005944dc5804c84f058c2aec242fa3437068dc2b6c0aeebfb698a410bba8287d0a1e45067065803a1d4e01))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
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
