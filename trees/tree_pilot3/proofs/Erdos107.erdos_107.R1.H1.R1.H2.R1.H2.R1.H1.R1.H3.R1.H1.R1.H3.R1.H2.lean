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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,true)],[(566,false),(2526,false)],[(566,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1005802e98ca01004f83658ca01004f02a58ca01004e83618ca01004e03218ca01004d82e18ca01004d02a18ca01004c831d8ca01004c02dd8ca01004b829d8ca01004b01d8c8201001b003fb700100300fecb40407dc00edcb004006600edca604006400edca404006200edca20405003b6e88101500dcba60400f900fed950400f700fed930401003f724410021000f25403b72501003c003b7244100400fdb91040085003ac000027c100edb94040000008f040372e4810039403b6a50100600edc860401003b7210100000033c100edc7604007200a987504007000a987304006e00a98710400b600ed9650403402a61941001ac0321d941001a40321d8c10019c02e1d8410019402a1d8c10018c02a1d84100185e00987650407dc00987630400a400ed9550406c021d95410190087653040500261d1c101200987450404c021d91c101100876450403c021d90c1001d003b64cc100b008763704024021d8d410040098725040000001f040261c8c100000003c1008762504006700b632404006500a6322040063009632004006100763240407c01d8c88101d00763200406c0194c8c101900653210405c0190c8c1015006432104040024c854100e009321304030024c844100a005321504020014c84c1006004321504010010c84c10000002fc1003210304000000ef04000037c1 0x1008a889e61d94241008a089661d9024100297fb68c241009ac28ffb64c241005dffb24c241007f6a61cc241007f87ee61d8c241001effb54c241007de61d4c241007d661d0c241008f41d7fb648241007c6a61c8241007c87be61d88241008dc1bffb644241001bf2ea44241007b07a661d84241001a7fb5442410079661d042410078e61cc42410078661c842410068a6188424100897e8c842410088fe4c842410088764c84241007fea4c84241007f660c84241007ee5cc84241007e7d4c84241007df54c84241007d694c84241007ce54c84241007c690c84241007be50c84241007b550c842410040f90030ff0030f30020f40048c4b03fb72e01004844a83b72ea01003fc4a03b72e201004983b72a201003e03b6ea201003e44883b72de01004803b729e01003c83b6e9e01003f03b721e01003b83b6e1e01003bc3e03b72da01003d83b729a01003a03b6e9a01003983b6dda010039c3c03b72d601003b83b729601003b03b721601003843a83b72d201003a03b729201002e83b6e9201003903b721201003883b71d201002d03b6dd201002f83b719201002f03b715201002e83b720e01002e03b728a01002a83b6e8a01002d03b720a01002c83b71ca01002903b6dca01002b83b718a01002803b6d8a01005a03b18ca01005983ad8ca01005903698ca01005883298ca01) (cond (Nat.blt j 3) 0x100ce8cde61d90e41006dffb550e41006e72e150e4100cc661d50e4100cc8cbea61d8a4100ddc6bffb654a4100a8ffb254a4100ca6a61d4a4100ca8c9e61d94a4100c96a61d0a4100b9aa6190a4100c90c8661d90a4100da4687fb64ca41005fffb6a4641005f7fb69864100d8c5effb654641009bffb25464100bd6a61d464100bd8bce61d94641005d72ea5064100bbe61d50641005bffb68c64100cd45b7fb64c641005b72ea4c64100b9ea61cc64100aa2a618c64100b98b8e61d8c6410058ffb54c64100afe61d4c641004f7fa50c64100aee61d0c64100c8c4effb648641008bffb24864100ad6a61c8641009daa618864100ad0ac661d88641004c7fb54864100ab661d4864100aae61d08641009b26190864100bbffb0c864100bb4497fa4c864100bacbb7b64c864100ba47eb724c864100b9eea4c864100b97720c864100b8f6a0c864100b849e661cc864100afff94c864100af7b54c864100aef714c864100ae44bf2d4c864100adfe54c864100ad7254c864100ace614c864100ac44b72d0c864100abfe90c864100ab7e50c864100aafa50c864100aa7250c864100a9ea50c864100a96610c864100a8e5d0c864100a861d0c8641009ffd50c8641009f7150c8641009ee550c8641002cffb6a4241002c7fb698241008c08b6a61d8241009d42b7fb65424100687fb254241 (cond (Nat.blt j 4) 0x1012b4c86a42c10119918e1da542c1011861d2542c1010fe1ce542c10108218e542c1010ee1ca542c101284c86542c1010e90de1da4c2c1010d61d64c2c1010ce1d24c2c100fd218a4c2c100fca1864c2c1010c10b61da482c1010b90ae1da442c100fb2192442c100faa18a442c1010961e54c2810108e1e544281010861e48428100537800dc9730400cdf4036e5cc100f811949f7fb65da4100ff3fb21da4100febb2a1da4100fe0fd50ffb661da4100fd8fccdb37261da4100fd0fc4dc32e61da4100fc8fbfaa61da41009bffb6a5641009b7fb699641010cc9affb65964100cfffb259641009a72ea5964100997fb619641009972ea196410098f2e9d964100e8aea5d964100efbb21d964100ef3721d964100ee88f72e1d964100ee3aa1d964100edb6a1d964100ed32a1d964100ec8ebfe61d9641008bffb69924100eb8eaea61d924100fcc8affb65524100bfffb255241008a72ea5524100e8ea61d524100d92a619524100e88dfe61d95241007fffb6a4e41007f7fb698e4100f8c7effb658e4100bbffb258e4100de0dd6a61d8e4100ef47d7fb654e4100ba7fb254e41007cf2ea54e4100db6a61d4e4100db8dae61d94e41007affb690e4100ec47a7fb650e4100af7fb250e410079f2ea50e41007972ea10e410078f2e9d0e4100cf6a61d0e41006f7fb590e4100bf2a6190e41 0x1010fed32a0a81005ecffee325ca81005e50d6d725ca8100fe6eb21ca81010c6d721ca81010d6d321ca81010ced3298a8100fc6eb218a8100fdedf218a81010b6d3218a8100faeeb1d8a81010a6d31d8a810109ed3294a8100fdedb214a810108ed3214a8100fcedb1d4a8100ffed31d4a8100f96df194a8100fb6db290a8100f86df250a8100fa6db210a8100f9edb1d0a8100ed6e3190a8100ee6df190a8100fa6d7190a8100efedb150a8100ecedf28ca8100ec6df24ca8100ebedf20ca8100ededb20ca8100ed6db1cca8100f86d31cca810159a9f18ca8100e96df14ca8100eeed314ca81013d661e8cac1014fa6298ca81014f25e98ca81014ea1e98ca81014e21298ca81014d9d298ca81013b13a61da54ac10139e1d254ac1013a13961da4cac10138e1d24cac1014b13861e58ca81012fe1e54ca8101381da150a8101499d218ca81012f1da14ca81012e9da10ca810148151d8ca81010b324b646c1013e68cb646c100cceeb25468100ce6df24c681013ce0caa46c1013c54caa46c1013bd0caa46c1013b4ca9946810128e1d2546c1012861ce546c10118a18e546c1011f61ca546c1010fa18a546c1013860ca546c1012fdcca546c1012f50ca546c1012edcca506c1011d11c61da4c6c1011be1ca4c6c1010c218a4c6c1011ae1e54c681011b1da10c68100baeeb254281))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x7b6be52c1014c7b63e52c101bdd4bfb67d52c10188fb27d52c1014b6ea3252c1014aee9f252c1014a6e9b252c101a9a1db252c1014b6dd7252c10148eea7152c101486ea3152c1013fee9f152c101496df2a1281014b6db2a1281014aedb29d281009d54c6d725d281013d6eb21d281014b6d721d281013e6df299281013dedf259281013b6eb219281013cedf219281013a6eb1d9281013e6db29528101396eb255281013aedf255281013a6df215281013c6db215281013bedb1d5281018de61ea52c1018d661e992c1018d98ce1da612c1018d18c61da552c1019e52c7b67e8ec101697b27e8ec1012b7b6be4ec1012afb63e4ec1019c52a7b67d4ec1015f7b27d4ec1019b767adce81018921db64ec10128eea324ec101286e9f24ec10129eddb24ec1017f21db24ec1011eee9724ec101286dd324ec1011fedd320ec1011d6ea714ec1011d6e1b14ec10128edb2a0e81012bed32a0e81012b6d3294e81011cedf254e81011a6eb214e81011e6db214e8101296d3214e81011aedf194e81011cedb290e810119edf250e81011bedb210e81016de61e98ec1016d661e94ec1016ce61e90ec1016d16c61da60ec1016c96be1da54ec1016b61d254ec1015ba19254ec1016b16a61da50ec10169e1d250ec1016961e550e810159a1a550e8101691da150e810108ee9324ac1010ced9320ac1 0x45f953109042bc032a413503ee8ca0159953fbad853a042b00724000003f043d11812912e1dd4000013c10feba08043fae86010feba38043fae92010feba68043fae9e013e56e14e11fb1f543d43100dc94304037254c10fd0b733b2f31610b16330a651080402994d010a6543804299486010a65318042994ca01c86d95b04025440410a6310806550c4241009521106614c42415eb12d5a90a6431804b886c10f87db721442410a764280429084201642851b0405f1edaf98b0405efedfca8a0406f8caedc8a0406f6baedc8a0405e9edfa87a0406f2baedc7a0407ad5e5ed9fa6b0406b9ec9fa6b0405e1ed8fa6b0406eabaedc6a0406e8b8edc6a0406e6a8edc6a0406e4b7edc6a04073887eda6a040736c87da6b040734c87d96b040732a87d96b0407305b3b87ca6b0405afba8c96b0405b5b7ca86a04072a87ca86a04076f5a7ed9fe5b0405a5edaf95b0405a3ed8f95b0405a1ed7f95b0406aab7edc5a0406a8a7edc5a040763d9eb75a0406fa876d95b040579ba8c95b040577ba7c95b040575ba6c95b040575b86c95b040579b76c95b0406ee876c95b04056dba9c85b04056bba7c85b040571b76c85b040579b6ca85a0402e3567b8c975a04056bb7ca65a040569b7c965a0406be876a95b0406b9987a65b0406ba6b7876985b0406ff537ed9fa4b04062bec9fa4b040533) (cond (Nat.blt j 8) 0x10feca28041dde842cc1e11d41d9dfc4ceebfb2281bafdc8a05dcd284ffcef4837d0054323042a1c8601a4c872a041b580e82ae402a190a014190a546c1a7c964a0404e22a653c3b60763108058a4fdd2ac88d49cdadfe81874061c96fd694014c40c1c86d53b06ea354ac166a3c2a084201063c82d51b04ed0032188012e1a4c862a05cb02e8842010bba2c631a0509d8c6810ba7428069f21928127d076431807d50c4241431950b045e31b650e8101ded2c09d17e19c885d8c2813e91fb0ba7218069f24ca8100dc9330407e267d776510bc1d03fb2a20146c0feca78043fb29a0173e070490c930fba878043bdcc42c43a43fb21e013803ee9d010fba728043ee9d2010fba7680402a1c88100a8742069db256c10715e74f94e547f4690ed3b73b132933326f1e157b0fb7208043edd0201c86e53b04a906a0dd09901d8842010764328059a0066d66b7b076400fea9404ff0184025d94c142100dc963042f9c81f855c003fb694172b7403b6e80113047c4e04f47af782890a1c914908f88e11d01983c2ea3656c1ba7d95b071db656c1baed87a043fb1da01503c43ee982010fba628043ee9920100a7602069b1cca813b23a6c7eda3a057bd6eccaf1cf646c1ba7d93b04d0a7310804856e0a75328071d764ec1a6c752a069b1d52815284a40652108041950ca0162c002a14c601 (cond (Nat.blt j 9) 0x5ab45b8abc01352281360095432044b0580026151c16a06781ec22e7e800dc843069b210e8101cedce418320bf0e00f04eb13052376d2235b30628818a41310f3067139b86d95b047b87b03a1fb9da9fd1dd002e9d9810ba7608042e9d8a010ba7648043b69da010fea7680418ab32a3247be4a847c6e4062956c95f0a88a818e95b002990d016e56b10ba6208042e9cca01503f4190842016226240ba7528042986ce9d364ec1183eccb19c19a3217652c1a7d843a069b214a811fb852d91b054019d715364ec13f00b74328069b150a81c84d93b0661508641f954219069b210a81b7d854a0610b646c117ea7ed84a04006184183f3b80f3702d12e1eb002618dc1061903cdb9dbc5bd5b869b20ca813e20e900dc8330721764ec1568270a6c854a042e9d5201a7ed85a0615364ec101fb018386f36f50ad0aa4a50ea0784e30eda878043faa1e01077442a52b5e8524a90aa060e199d5e55953fd3a4fecea4b8c98532ed402ea1c2010ba8748042ea1ca0146c46a42e3a8061ad0d0ec1aa19d82e9d02010ba720805815af10d2086542c1265a8d932a042ea0860100db81f01d0842013ed482ea18a01a7c642a044b719354ec1c63d51b05e45f0601b706101eedb9018276e24ba0794740b90674b2000007f041e51f5dc4025d8dc15683ea0a8732804aec8bd3b4ac58d418c1943fb29201 0x43f29d601522ca7d93b05cd407e027e5ea662063f4032e9c411ef575061c59c4e957848f45c05c83ca6d95b052b86d06dc91bb1be1a4408c80061bcea57af29f652c1064adae0e883f2982010fca648045c8029d90015214f7064817dcbedcedcb729f64ac100a7320043f28ca010db99bb89f32b610e81005dc29d0ca010b64328057d99b0bb8190c42011700a75318046c05db2b614e8122301e89e90187b13c061984e54d05e04f45e49b16e018eb061903983944a449d5c84981a802ea1d011bd5630e7060fdc9d8fcde4dcd6ed6bee9f652c11a022a13d13e13f0635f00a7542804184b185063c9bed7fc2e99020116b0c1c429d0860177343b167765168001ec1f02987f0d014f4183936d5a91391aa2b7351016a2e9b652c1202990ca0117a17d5e200643030468068c5a4acc2e90c201187d87014dc18333675a313313263323f5ab2e5bad954a0468c2e90ca01149ba6d95b045d05dc5ec5f859293214e811f100dc853040062d018b20af12752b7ff0756e973b421650b042e908601129320ca814280747322e4014b4182933d579129063999cd8a48d568579418b413963f24e96931d8a810e017a0ba4208068b1d8681426531a05098c42816fe7241721380ba6108069b1cc6811479006f53ff5198d9844a04bcb9c4b829cc820112c9853209059cf1f614e811e00018f6)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1064d911f45ef2342352331f71f8482a85f47d57e418ed16317e627061c419a8067d02a590a01009864704623b2e5ba9d95b0448cbbb2bb61e812ff063bc48d354adca8639042e99520155d00192f067ac037255c16bd62d53f53d5613a50b87328041d90c20142fdc5430905df0cd0c9a1ea50e81230543f2a1e01a8c943a0429802a0c881001972065c0182f060b47916fc89089488c79c7a003b7280107916c1e45e8062f04c97901975065dc03b6a101064d57a48fc9f4036a18c100dc8630418bb06689cc43ec1c8029d944106e00fca72043f29c6010fca768043f29d20100fea760402a1c4811b1065c48065a5de1aa98c17e9490fd14e0fd8dc90805c1b8a0c6542c1ca8d53b0402a0c4810fca31804376852a2f2cad943a0400f81b13363f20018f42e56a91fbca8d95b041a4ab83f298a01062d43fadda0100a862204fbddaa14e8163072cca8d94b05daa10e817381e3302dd882010b76218043f9d8a0156b561006521005176eda3a05e8ddbe94b646c14be0fca528041908ca3d91b058a94c68162a310a047d80064b8192c064c98e57fc194c82011281a05a4061e03b9291da94ca816e5ca5d93b072a364ec10fca54805daa0ca81a54d93b05eba0ca442c176eda5a06dfb696817750fe7648042dd50a0163d542a91b042bc0eca76590729f656c10a472f4f7002e9d4201 0x6ea7552c15bf6ed4b1733577060d418392796ad6ab0af0eda828043b6a120100fea84057a002a6088100a9840054066401a002e1d101074007642004c90b26c095b0c208c0906b00197706e18c842951b04ca5442810b4210804186e4e6a62d51b040182e108201229427310a07698c4241005857d82e10860184a932a0406a33fb2606b96ff73306084193b06847f643950b05b70699d2482f65c3fa1ca0106187a932a041917c00062a58b418a76b5479067b88f98e49f99c41821261066b4d060bdd9c1940194c001829531a042a5c86014ac22418075a3b7014d20a98c68100b872404f0b821080485d0c2810188c19e2061f4187f23707223462f2732382741bd235639064b599c3fae1e01062c019e50679c9d019a200da973043a1f26a6eb1a60740e10750760fca728041d81dc1e002a5c88100a97420419e56c19bf7ee7206ec6a667046a3e8064d08b51b990692f000fca820403faa18152ea754ec124192bb8eda6a04e0e72d4a94982e1d0a010b8721804f46672a631a0590e546c10743108058c6542c10002a18cc1b86d53b0729b54ec10b86428042f192a4ca81a64d53b056bc32b30fe874804087a964a053f86bc5f8076f7eb525729530a042e1c8201017a89dbb2a19641787b818f75754336ff0641af018a01872066a45f85127324063d0f1c190006688183f060f419a0) (cond (Nat.blt j 13) 0x1a6d843a041950420156b0eda6280418e2118a9d0681007bc7d87e07c19e87edfd018b83f60b62108048bd58c7f00067ec1a670699419220649019e61a10a62bc0f72b96b42f82bd2f92622ba6be066c88a098dae8aedbb029c1a6d069a418787aa7767306fa37e62c62a5ba4f44720ef067819913fbf29d96416e30ba730805db0188f00ca870048b8f2a80e1066dd8849b43fc64f3158ac1869063ede3f30f2123a7d943a055e03b69ca0165caa0c6810019b32b0213c499405fc63e064b13b0aa42a1d0a010eda748049c025ba260528278065018ec182326708aac1917f54bc063e063989d91c09de9f64ca81007c03e50a8a9d9254ca817fd001a37063c8aa5a90ba48c81a396ea6bc2aa6ae066888cdde97f02fd3b9cf944627200e24d7f93a0a9c0063cc18f7068d818f1068d0aa1a8cba08c4aa5ab419a11f77795f90ca832805bf938819ac36825ba1ae88c57e82f53b1181d901866068ddaa0aa88807fc32a1c2010ca87480432a1ca01335a8eda6a059a01a3b5a64e0069a57c16b818742ca842a50ca011e72287250690cfcd5fc89402108481632062e88891908840063bc032ea041770060f930ca842806a365928123153a0b72108047ed086542c11fca8d942a0405ee060b2a3650e813b50018e20689418e02776722b72200689dae1aa89e19f019702217685ea0ad4bc72c (cond (Nat.blt j 14) 0x4db8e753981a0d949c87c07c5f9802dd5101b7eda4a051b8029d51011b520193f065a4326126223e23f6bd06bd58bd8ec18f3064cc193927c2f44b9a7d832a049fd3a89f801ec086818b58ec6bc186f6c6b51ec0064c88590c2810ca8628066150c241174640065b8196c06994c8dbf8d8cdb10801a285647a636b1e646606ad4d90cedef031d0ca0100c75440401d90c411e4265412e5ccc197d06ad08c819ff06b881871007432604c889dea1b656c13fd065e44f10c4a854a76d95b041a83b69c2012f300a870205b90182c345c802dd890117207f6757f91a24a117e72a531a0483ee16927d46a6bca84d92b04b063d40210c801628431a042ea0ca01368a83d91b058a0c42810001d90d81185966150c6413650eb017d18881836a84d93b045d9185da950a8113d23576a854a040064d819342eb6e632c3232ee12932b3fe2231ff2202daa99f818245f05fe00ec7550418e7062cd1060bf153a4ec1a42d91b048bd5ed6a55fc8c08c48d32b6152812343b0001931068a0192f069f8b99b84c98cbcf8c19eb5277696f90658c1a7a1f8067941aa8060dcba4ba89bc3d8fd48f8f9419613b91243f97a9069e0c9c1af4061cc1929061b4186b061f4bf403a551413310b65438054b41821ca6e95b06a17652c122122a066d4fa44dc4e07e47e803b29dc11cb9cba46ac6b0ff1ef31d7a52c1 0x10172b2060a54bcaf88e8afd4950fc9c00069e96c0193e062f0187472c67c009531304bc4984de89dc8fd5542931b054b007fd2b02a6064edc94006acc19bc066e8dc5db0ec41b23060d0ea018ae3b206488ea418a006c94dd0be8685280ba41d0ee91b9291fc01d403b69c810bd0e200fea7404d986060e018222ab2332340c3d002dd49010751f90a0001c42fc2e9e8019ea06c849fc1a6c06cbc021d0c4147f6e7061ac1fd2fc6f07c5d2a14e811f23e01e40731f51ef1f34f2001a6f282dd90201284062a0e6700ff062c818b05341ee196e1ca99208428106596a0b646c100186d2e90b742080418a62682690ba864804ee4da46e0006bc41aef06a941af57fc063d01af73672ec1734722bb0663ac460069a15f90d8d91da01a3c2b24767e2064981978066882d94ca01281982d061402dd91010b76428042dd0860123b01fc5701d2a0ca81663748532a0418a2a85d93b046fd1840065e0ea07c4192e063a8cf49c003729dc121fac029d908100a764404eb89b03b69920123133b33d22236863c064a01964216530a053d432988601a6d832a040065c01b611f53138829d88601635661061dc193f3a526e36400f9535052907d729fe56c1001abb06ae41978065d81a6f32d72836d37642a068c95b9ec0dd41ae13303312b613d43c2a5415a10b019a816b32e732068989f11801abf))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x107e07b6b207c066f15b803e3162063a59e58ed8c5ac418f33e03bf064ac19272b6475001b3906cdc19f606bb419f43ab7a63eb3f44a806ac17b0182e7be068a01b3f2bd06aa81b6d063f179818b24aa068991f8eb87a4ebccd0eb1ec01aa42fa4be060a8186e06cf4fb01fc193c3e3061901a4f8818e82c4063c824303b13b32753bc3b22762b3588d01874066a14c0a89116167863a3bb3bf3bd2713e64204742b5001b3806cd819f506bb019f33aa7a53ea3f34a90689418f75a17bd0689c1b3e2bc06aa41b6c7ceb4ccc6e92e4c8818f900a843504ea9eb81aa22f800983230418ed063bc186b3bf06ce8fa419393e0061842ad2941aad4bb0609c5061c4af82b29dba4ec10620f96418e623313d23100b4324056947d9c064948a1d294ca8122e229066898b08840062cc19350652e0060dc18e326826936600b742405f4f62e11281f30f02ba0b866615082413f722f0aa22d22622a5290019ec06b8c19ea3a177c3e106ccc18643b8062f8f8819323b9060e9ed019fe06cd4acc1aa006d8c18f23ea4a0067f11f91d0e90e952d0182044ae01a8ea1008adcd8c186a06380af403a4301aa55bb0629ce98ea0ec49acb061a5929cca8152406b276144d58b9890ecc18b83b20a621080418f90085321069b614a814650018ba27e00a74220429d082010eda428049f0eccfb518693614e81 0x10b9852804006cd8dd818283c27ea4684fc4c006cb81b7a06be5a541b2306ea133224418bd7ff3753ed7f106b94dd9cfc889cd45f402e1d08100ba7460419a90618589481a70629dbac1aef06de83fadd2011e0007642205fa4fa8900feca6044c1fd019aab7eda6a0421734a11313611364a506b9c06204cd06be81af2381afc17584a972a05b847ac6e46805dcf84006cb01b7106dfdfd82e1d0601007641204da8f89f981abaa9b874a045c46dc036ea44106dcc01908441063dc1bb61f472737f7291ba06afc5e1f9c5dcafcce45c90aa546817f416d7ba16a01fdcd947b03813aced036a1d20112d43601e9c1a2f06da01b7406dd8800feca4041aee06b9803fae90106bbc02ea5d8126e43c000006f049981b683b7061e418357f17e94e906d801abd42e0a07b700ba8760436a1920106de018bb5ef5ed06ed10d50bc1925060ad1b428129cee8eed4b4420aac92b7062fcf9c1933064bd1f5e19d1c0067f819fc06d841b3f06bd41ae03b63b37ae3f333c06d9c1b653b4061d818327e64e67b8068c01aac3223f23b727b1f11a00fb3fc4a61e32e54b24b04e206ac81ab822506dd418ba5ee06490906dbceac4914b00321d0810ed8748041c89b848c01d0c8412a7069941f02d0edcb98ed8414acc18bb3e3064bc192b4796a9b614e81610a98c6810019e2067b0ff0f8099419a007a) (cond (Nat.blt j 18) 0x14710649036190a01193e53f41b690d964280402590c41a9643090418f223b4b7267724069a21f650a813840018ac064a01c652a36a406ab91ac9fa64309041a79238761264001beb06f0ed872804d7730639c18b1062ec180f06240006eac1be900a96370418a706c071d8fac1d9086011290074212041a7948192d5e923e068fddbdcec18b7069cd1a003e98d416205e44315c0259094172986c932a06a58842410db720804019484c10d86218053a83b61d601063fc18a50b75218041d50ca0152a5950e4100182f060a42a02881b6f06fd81b91e9e06ec9d063d4036a5c4106ea01c310da73280402a5cdc1601b2a4f4062988b81b42e1d020106f06bb4019509c1070c4e202d5086010542108056a96b81a660097425065d28cac14e8a972109041a3d06e8c8a17ac2821f64ca810018a306eb92a96542905d88a00754020418a953d0b7532807e9950241b7d965a052c000638c1c2023e064ac187d06e801ba830fa6a5d08641155f87842d508201a65421905ce94d82e1d520103e98c4241a963109052a01af801fd5fb5fe418bb06fe02e5cca0100da983041b6d06dd8000017c1dca654904037298c197a653a054ac19b5063a4186906fd021d4ca01973a60b065ce986c16f06ee62a975a63b0401d4c0c16680b9821804861cc2814fc0b52108042e14c201528731a0661698ec1 (cond (Nat.blt j 19) 0x419ae064d018fe060c0182e060c9be0bccbd81be4061a1c8818e822622706c881a702285fa06ce08a723650e817a3261060a52cc36a1ca01228536001c6806ff118d2ec18bf06ecd19018ed066cc1961625060c5bec1a6f2f006efdbfd6dc18fb5230018ae0a012712106fb81be406f982f42f01974064b82e8197e065999b99b01922070a01cb106ef81bac576063d8a9cbbdbc01c4195f00b8722041b7f0feb728055a8d0fd8728040361c90106c00fdc8404037208c156a00c872005ca41b770e1141cb2068d4019508c100fa645054ec1babb7d865a0419b433c4018f6440063b41c2e0b24ac1ad3f32c193fc7d864a06df6592815371053818f35bd0713c006280197063e065981ca32e16e2063064e1981744ad02b81bfa063a81c23070acf4a9221f6592814ea590c64110b527431a042ddbedd9e5ca8c2c1441a6e001c260aa063b61f65968106a06b0018e34a2063e41c240a8070894ac1933fa6421907e990c64100dc643049f1d801fc2c149d8c6810b875280418e65b0064fa65439040068a01a2087d943a056c40061c01bbd063c01ba4064d81c7307e06fa818ba06fec19b07a4770220063b3b68c824100b7324043dd1ed7e2a5908641735091d81a23067eda9d6b53800064a319368ec1277525001bb7064c01c6d2ab6aa6ac062d01bf506acaa508424106ad699084241 0x4197706cfd5a57f402dd888137706fa87b0c1e51419b26b83e31faf9543090550ea42c15e4b6da54a0401bc1bb3f71bd001ba1065e4032e14415fe06ff8dc5cd07981b38182e14ca01001c607d4dd2804e418f462616513f070b0193257240032a1c8106dc419630678c1aaf537394b81975066e41cea7fb73128187b06c941b356b51b50609ddb68ca815fc853a90b0721768ec1854a93b06a17e4ec10054303059fd5cc2d90c2010ed76480419a101fc81a3407385ca01a26524234072ec02d949016e95f3060ae14aa46c17b477443d7fc06998182c5b2c8da53a040070c81c2b454a51c84ac192452a13713106ff81bf6132070801ce9354c8be57997e01bee1aa72a6a206cb01a6e06a80899cc87066d9591888182c00dca8304037290c176da43a057b5bcea17e52c1072cd5a08b03b5d8a01067f40070944c44acb5240738d48c752c5e01a467c069e94bc1cef06fa1c9019f01ff22106ed97881b3e06599cb10897d81cf142b071d419a606c993e81a20220069a018f606d801c773f506f881ca5068d01bf033512c06fe91b0bcd7c96d82a81c7b069c01bf843b2225ea3383393fa1ac117f93acfdcfe108018a2067f29d7652c122906afcdbddaedfb616814230088b1f610e812237aa00a76220489419f7001c6b071a454fd111992f818e206ed90b119c18f0063e04ac3dc1a7c))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x58d11cd9c01aa866063e071812e41bbc0719888721b64ec1263081a7f2f61bb76943a6295684762643b42b23b01f773f06abc00699829d5fc1cf3066d824e8066e99b92dc9898c81a28077672066f84981c6c1ad1a8071d93887e81aa047522a6e05674361e5001ca7072802995fc1d95d95f939c6819c41979066f41cf21251ac1a6071cc1c6b1a7071d4193b068ad6e59b41ddc00da872041a01bb80674726819b45a6658e81c6206f88a06ae00150c9c1061f588c02950d4100dca5305db694e81b7da54a05db294e810747bc00ed874056e4bb0786a1be56c1069d07c00071f41c7641e07c5744419ab57d63123b2b94bd176064c598c196f5af07a066cc1a211a217c071a41b5f06ebc18af068cce57506c56c0668418c19f756b06a728541a049728531a05406ff41aeb0f91f81441f306795bacfd8fdfe550c641543a91b057dd5001c34068d819f84331ef1eb014c6a42c15680da5328057cc0853a91b051f00150c4416b87b40b6431804af819bb42b1e9018e819a60da8538058b41aa51e500217316d070e81b559419605a07819a406d9061e462c001c6d17216c070e41b15901cb6565714f019bd070c45b41c3b4ad166064858cc193f57fbada87a051dcd9419221290ea009543505cfdaed19d4819fd92a54e81001c6907188a0685604a916206ae55858538065fc1ae30e7 0x7fa9d0e410ea7608049f82dd84201a76d94b04be819302e272a861a040072d42ed6cc1d255b40ab5ab068b0413a7b0067a96f19c08d01a2643772407280f941bf8593f019ee6a24eb1e11bc1bb072a06b48c4021d0cc16a5072a4a96dd364ec11ee5f65775a55a4001cb24c2e16c42a16a16c01a33074881d241371be1b8072941c7d1b90729c6a88068e471819e75b966f66d06fac1c752305e027122e5a7481aad06abc187732606addffc22e22392745a44a65a3576001cfd073ec1cb1136142dd6bc1d23067996e19b81bea5bf66c071d01a3822f5b00a75a7071f06f46e06dc1ca41a948727022d44187606ad81aae325068c969819ee188b802dd90810feb64806dbb696814f50679d9ed390fb95b41971071952ec8c07a0fd4fc01b697f33e8001cf9072b420a30b35ab56c065b15b44c9ea0b892c1ba80073e01cac073d82c96a93cd5ac196f0718c2880190c9010fa067b16c41a32316a9684196a56b065f01cfd1301b71b1201a1e91e9803255001074f81c6f071b49a90ad2b41c23065cd995b9c1abf5b1125761073e01b27068e4026189c1063c190a542c14fa0074200053a0db938c1b7e063d9391ca0c9cae92f43b69c6014e436e0ca82180400aa5a267506b841a2b141e8197506efc19e1073d93ac4a46c06a81c77071bc6ac1c79066e419bd06e840254c8c106af81abc) (cond (Nat.blt j 23) 0x14ec27e27c0c1bbc097c0edd6b5a99a91ad81c223f92684ff2aa26a4be4bb4bc064e81d72062b018b806dc01bb006ed93e55c5cd09fd3f5da039c0074d02383b97994bd69c19ab5ced02f819b906d9419fd0679c18b173f37e5a4372366001d330bd353a83b57954b969819aa58ecc1a01c7e066e01d391f31ed072e81cb2081d3506d901a76067f019e67e0062c1cf81caa0ee36f5a30ef37036537f7e41e03a05383a1066b948419bc33133436d36a36c06ab800739954e00ec5e4074d97942f16f01a3d313a49e519c9ec19dadc1d3852d072c47c87b41cbb5ed3b4116a9a8da85acc506ffcfd89953f01a276712a72d3a022a84b906af418b52eb4f606195cc53b00073941cb01f11ec072e83ad78d4b0ecc6f41a665ba0bb2d3a17b1a8002dd91815e35ba074d01a3b2770653f442d4652795a84c98c3654ca010095431041a23074d1abd3e0a8c7428727fca52190402a549810a92108041aae1e5072c90841ca27284b96b04b42ea2af3f42a43f53222a52ac6723eda85d92b05481bb40214c801064f8ab8a9c1b782a62a85ee2a9001b6306b841a79064b4187f063cd2b8a84518bfc19352e71c0072eca703856e41d2b5ba0b15b1068c819f8074b548858079c7841cae072987881cb01b37bc7b6067f019f0067d17888ddaa19d93c48e89f0706d881ae0069e0894192c061f818f2 (cond (Nat.blt j 24) 0x48f0bc800749c1d20604997f906276bb0738dfe43d81bc9fc1a7118706eedaf41c395ff5f66f106cf4d4828c9a43b61520100dc857041fc1ce922a2256af5e406cd47209281a3f075c01cf35653ec6eb5342bf06352077542e4f8194a0b9830a843280418ee7285b843253f2e72e82e62e962e001d23073f01ace4f6504897e8c6236b7072fdfd43c89ec1a6d0643208054ca442c106ed41ce542a6eb5f95f007d6b7070cc98edfb6128152307a2252206aa5bf06cc002d50d4100db9530402e551810b94328041a360759c1cea53c3e36e252b2b6681b2e06cc802150d414f92e5061a6dfaa12812f8ea8f95b041ae92e54e5001d3d0c90f75ef5385b0066d0180ef41c839c1ca8072f019e237d070b01d631761fd1f7073901d3f06db81aa00689819f006c91fb1da13d16b5fb8ea4ec1588ea98f8e94eb819b83ab535376061b0186a33437a728631a04ddd4a8ce819e5001d3b073bc70f55ed5365ae066c9e3bb0705ee0e55e5072e819e037b066b81d61174075947ec7d41ce21f6073901bec06fa01be60ac7e87ea00d54350403d50d4176e764072c0cd9ba16a4595aa1fa97d0eb14f81b6a63adca865904da8cc319364ec13753a1075be1ea50a81329520001d35074cc1ce9601a83bd79c1d395e80bf5bf069814c16a019ac072813d9ae81d3b1f51ef072f01cb41f0072f8f46a 0x1074b01b2e06fd819599c1dbb061901a7e874c93b041ca1676069fd6bd89c1a2b073fd6c0025d0c4106aa81aa8076dd9998f41abe06981a81ce01aa40eca768054e4029d8901166a74c93b05be4029d08014ec0eca428043074dda958a189caad3c02e0a981cf500a6431040183ae90a0176277e4ef06cf81ab02be0019f171a63c5a5a9b762a041fc1b2e0fd074801a746f0069c9cb81a7a57e6743b10076427041865275061fc1cab38453013d67f63f0eba6280504f166806de01b740608b723e56c1001c66067b17074e41cfc5e3558dc1a32379359c9ca81a7600ba763069db64ec1a76c93b051a003ae9d01365071a81b72ebaf98b04ac49b8c391d800679915ee072a0f6310768c1aaa068b19b01a28724068901a70076948f55b1498182e069a01a6a2f4b76d95b057a4ab42ea18601573073d11983c41c66008621104196b066c41aed06fac9acaa01b2f3a4061cc183dc76d93b0772be62c1ecaf98b050efaff71e810ba85380402ea15010feb628041b660ba532804a951aadbb296810019b900da9810588c19fa00a8744041a6b2f553e06ca41ae1063a4193d260367001d2a0748c1cee22f22a229073e01cf61a812962162256a075d41d736f40f95f9069e82901c9b06ce8298c553358a9ad0fc4e6e06be6f03c1c3c4332a2539069909b0b917a41a0400b8741054942e10ca01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1373077adac59c81a74078941962101caa5f4002c10ca4c2c107088187e7ae00fb59b00250c4c1062b11c021d0c60187c964a0590a4c6c15fd0649c2e990a01069c97bc3aea1e016f50029c18a2075b8029d94c106d941bad065ad98c03654d01077d46feca659041a6f072f57b41a71069dc1cb516fdca765904a43446a43872a931a0509021c84201001da80a0061ec1d67069ac1cb95e900cba91041a6c069c81de100ca867040329d94116876cfeca959043b298a010eca728058aa4c68142a42e460001a2f07823c00ca98104025950c10729dd8c8ddafdbcdd842e1cc2011b8061e80068a41de2075d81d01c99d18d41a3767566c0699cb0760710646f3074d41a6f6af069ad880a13fadd96417300608addbb56c167106fcc1b2506aac1d396b3068f41a633a2001d73076fc1ca0068981c41bd9c41a6c3b3067069a18a43b29d2010698c1cad631068cdbbc1d31b86d93b041de94305fb0789dd881aae077841d34061a9fe01820701aa827f072a83b21d2017a75633135257254ed5310eca328041b3866006eb01ba86f6ec8f95b053cd4941cbb001db9071e81a2006b075b57dc1a59ac1a6666c663068f802e1d18106c06768eb01818ac1a2d6e9073841dbc06b8da95cf41aa90619e1d364ec1101aa007291a074b8e06da0351600dba74041c7f2e32a5001db5067067f01b66 0x176f075ec03260881063b81af6078dc1aa8078a03ae1ca014a026d4a122c23a982a31b0403725941075b5ac81bb106a23e23d001aa2079840365cd01071ec025cc0c1061d018ec06d06bc9e881e9bc58e9ac81ae406ba81ab606b076a81cea00963030419bb6794a8001df10ef078ac1e296ef06b881ae07ae6f806ca01e3f063a81db606ae8309cc0a79a9d28018ec4b64c00ee077c02078a1bb9eb5bdc1e3e06c9c1ae162962a063ac1e76492d40078ec1d2206a901def0ed0789dbb5eb01af006db019ae07a958e018f206c9818e8076d01ab848186606af81d6a00c9832041b7f067f563f75c1dbd624071b5ab41aaf078c00329d9c1078b59dc03254dc1201eb006ef440636256263b6066b41821f24ca81067d90c41a3a0eb721805a998ad463c06594180481cd400e7766728076a03ae9d2015419f1062869d324ac163a67063c068d98a18e529a19324ec166866a669062cdf8c0077f5b8c1abe3ee87c931a0419bfa7c931a042ea1c6010feb718043ae9c6010ad001cf2076f82f41dbf062e01da4077ddaf41aa8073d98991c81e730eb732804187f00dc9550403714cc100ec955041abc624062fbfb150e417e300ecb7104f8803b29d410769c1ab168182f070dc1d7f070fc1b75060e47674a64c53b04d8451bf0eb7208041a2372a930a057bc3ae9ca010a1001dff0b1062b01e67) (cond (Nat.blt j 28) 0x49c01834ec7fa6b071f650e810ec730804006bc01af20e5075b0bf1ee01dee2f44f2062b81bb66f8070c8bf81e6a07bcd4c4193206df0bfc1c302a14a030a8c197a0c70649b197692c1001aee06bc04e438c1d6a2fa7b6077b0bc93c018ac06ed1bd81c3007bc54bc193006db81e222fc079a01e79073c81a22067b89fc01c840010a506dac9fdb0eb710804197606fb01bb800b751404037219410752108041821c65da3b06a59486410668c006ba01e330bb07588bc9eb81de42ea4e8062901bac07ba549c1928079ada27706900eb87405af0b001ae61c02a611410b8074fcbbc1de1072ac1d21143421760b053901b7a062889e4006b8c2d81d3d2ed076fca912a4021d08c147c001ae112a00c9842061324ca81984a32b0418a4073d0012606af41abb062841c2d062b5406cfc699f95c982c0ba41d37078d4b9de8c5076e52f4bf11dcac41b352bf075f4ae5df528cad01d710085420041cf200c9850066168cac1001e2306adc1ab906ac44891072ad20ac074ccb8ddfc2b818f92e5078c41b3707988b981ea200ec937041c2406f821d30cac106db41875061cc1afd076c49e09b09067a49981b330096313043ae1d60167506c961f2596812a30754308041d50c601009430307e90c4241063a1fc000f806abc1aad077e81b65061b4186b2bb0789c1af5076a42881d292b9775264 (cond (Nat.blt j 29) 0x41d3a63046076b5bd6a0727069a81a7200a7431041caf072b41cab273163061ac1dbb17aca4d93b0459000c1eee6b100207bbdbac0141e3900b076f00441b3f01017d06d8003d206d840441da300fba910403c1ea237b00e07a803e8040186a00f301b6300e06da00341b6f00c06df802c1bb100a06fd00241c27008073c801c1ebc72f00607afc0141ee00046b4003000002f04006bfdda03c81ce5075e4ca41dfb7e50c2713fc1bb5062f418bb2b4001af406bf81afc76732a079d83c41d78328077e81b767e4079fc1be207bfcdc8dc5988bc42641dba7be53d064f01d642bf06fb0cf4bc818a2076f8be8bd0006bf43c01d773277e332a09aa5988bd01beb2f233c2f107c881dbd2f9001afc16506f801efd0ef075d8c99f894ec193c077e01ea53292fe4fc062e0407ca41ef7070e003258941081d7f06d070e4aa92a419cab01b6b0682ea2e90729c1caf060ec1933001af806be858c3b41d743247e0077d8bf13e818b6062e01bb006ef9c801c3a07bed4e4193a073c0c981e7206dc81b7807899ee8906e26c065e83101dea3326e0077a01dec2792ba276072981cae274060e061c8001af91620ec075ccc8defc1df52fb4f9062dc1baf06ef5bfc1c3907be94e01939073bc1b77078952075f4806d26b065e40321c90100c8722041de732f6bd077941de92762b72730094323041ca2 0x12f52a000aa59f11e01c6a002887d82b02bc2901f81e01c31063941e6d070b479c1c2f1ad1f80065422041ae20b8542804021508810a85428040150c801472629062981c6472d0ba8428059d52ac7b54d5ca01b2b075a4a8c1caf27fb85d93b04007c0a20780a71ee07b7e60719d4cdbd98ed9e4187b0629444f50739db8de9c206ca54ade947905d4007b0a36f27e5079901cae072b0af05eadf6a16810002dd8801069ac1aaf6ee071d4007807907d0750a207f1e90a07e00739801d4c8015be0c65328051998a41f3f074d018819ec06fa81be80629818a4061e81e2207ab019e8067c01c2ac943209041d2b432910b05b9003e551410768fb1be56c1441e70063b0de4407dc41a30068b019b440ae5ac8c1ba062a818be7e27ab6e075a843a069d7252c15f6077e000700741e0067841c236bf7b7072f539c1cb91d4066c5500c7622041e6eecfd87a041e67d85f94b071b610e81b6ed85a0418b6006e80321d04133723e52c1ec7f94b06dbb216810ec7528046bf1d7652c11ab006cc2dd50e010c7543806dfb21681ec7f95b07b23e52c176c843a04197e0ec7628041f3a072952cc006ce0b5c02e5d181072a41da1421a90b055fc5066982e54ca016ad00b9545040150c941066ac05057974d96c6952075f1091ed01bbc06ef85d8183e079a89ac1de8066981bf8076a1df5aa81bfe)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10e50eb0ed0f00e12370e04b96d1d41eae0ae1ee5ee07ebc182f73c239265072c01a34071e81c70071c818f6064981e722402150dc173573e069075d5a8e610842410ab0b10a6feca90907a908424100a84220403b2a18100ea8450400bd0e30e50e80bb0e10be0e45e6734073f81ea6068b01c66220641c6a063f81827072a001d509814b0491b12a860653c1eb90ed752806db5d5281061bdac01c7f2f24ad074b50994c2816ee0095303041825076ccad86dd0dc00b70bd0e20b50bf2290e00b34675e072e068981dbe073e1407a801c601fa4c1c62063a01e64060841ca21e022b4ab341d2206bb801d908410076426041fe9074c01d2e071e819a0009310305cb5aaa5508424172e07790197452c6731ba1ee069f81a7c065b31d364ec1842a91b07b2be56c11f907bcc1821baec87a05e8d0f87801e38002e42b02c91f10f96ddc9419fd076d41cef2c015080c14a10054215041e75070d47bc80eb7428058d422e34b8071c000aa0b00b21fc0a90a60b50ab721067e41db1073ac7070d418bb078dc1c37063ac1c33062bc1e731ed7f4071d55843068c42f54e4c89eccdcc1e7d07a847c86a519df8c68d1a01ca5a7c764a0400b01fa0b30a20a9070cc18b9078d41e71070c47ac1ebf070d418e96ff06cd41cb91a773200dca8104acc1d720729a14aa42c12ae2a77f32ac0628c187f 0x40084b81cf3002127061c400fd07f981fe412412227813112812c1250a19828386663999c1de707794f35d7de071ec1937064d41eb307cf41ebd6aa069e41cbb079edddc186f075d43add4a01b75d94b0429d50e01064e046ab0ba8438043ae9da01262001fbe0f707f803f84a03f09c84ac488480756f5d9071d4192f07cdc1a73079d418690a0c998080778490a18180eb7608041bf0078c03add8a01075a403add9010eb621804192d07aa41cb176d06adcd901935076cd8f41dbb07bf41a3f0b7076dda801c73064f4196f6a31e7ebfdcaa0400f107ee81eb926c0f80eb0a0e8282c63a0097647041dba0b87438041d6918032dd041077801dbc079b819e2066d019680659bb1fd52c1194e01de9073ec282007cc4a63e241a3787c943a044ac1b703af07a881eec296b0db1cb20c68166f003f83c49943997f128c1a539cf0a0941da6076d802dd0d81289076ec1db7066f419610076424054cd39031d90a0107fe81f2b063fc18b5fec7659058dc1de2073d03b1cca01432950b041b681237e60b73108041ee30798d7e9cb18c6815a2008f03d43a01a6507fc81f21632063e41a61070fc00e90f40e523b07ecc1da800985430402150cc1761070f01c3a5360c654380418f7063d418eb079cc1efd068e41c7b078ec1d7d737070075075dc2981d819ff07b941fe60790038c1be4) (cond (Nat.blt j 33) 0x16a06e7060c8013c07ee8ae01845c458c5901fab07be41eef7f0408c4193707de490818e1073c41cbb0a0a01ab3068c41f7f07df418760728c9981ab71f32271ea060ed9a41ef3060c59fc0170166167060065d81974061c01f7c06506ac8196e066e9ce85065c019bc0a653080418e500a652405d9c2b01eb44f8074a01e3e076b94d43add920126101c16269cd81f7806ab81cea07be01ef6146730062a53fc1d3c32306f076c9ebc1eb20629add764ec1062983add52012a8005a5913f5c4bc6065bc196d061a41eeb07dd41ef5781d7706aac19b30739dccc4065a41ef32780eba64804eca9b21d28172b06dcd3e81d372fe06a076b5ea81ea3079f5ef94004f04f84dc18b8062ec18bc06ec818bf062a01dec0eba328049d41a7100aad4164160073901cae06a981a2407dc81f70061a41c7623906aa87986f4182e07b9bf7219641004d84fd0485881fab2a907ae81ee027877faea56417317e37e40b900ba84405eec1fff73e6a9feba659041f3b202ea1520100ca853043062b41e25074dc1d23072f58ea542815f706d981b6e7e6060ac013b07ae41ef10658693254e81060e81ebc776fdc8539049a41b71076ec027f1381c4a43f81eb607ba01eee066073d81ca200ba85604193d060dc1eb977377406d8c1d270769e95324ec10ba542805e91de1ce41e71079adceb723e4ec1 (cond (Nat.blt j 34) 0x7faea4a41065066ec19b907cdc1fe106bdc1d3376d355f15f42dd906010680b7127006541207afea1e8106f801df8078809063c19bd4d070eca878041ab706fdc4854a92b07ea1486413ac57c078c41bf70f506adc01a4066f032a14a0157353800bcc6806b0ba4ba072ea0ec76480418b9005c06801bb8077e01ee607bc01ee05bd5705773e1736066e001a90772f017d16f17a0790780609019ad07ed41aeb0749dd8419af07cac286e0758c02a1914177306888b943dcb91bfcab0b9c1acba01e2e2ea081ee4572001d45e01d81f33060881fb306ba41d2573f00eca740428220ed754804036dd5c107ef01d743327e72dcbdfcc03b29501303b150a01ebfdc5a05fb0007bd05d06801c01b8b9c1bc5985c5007f80d00edba1048fc3b2a12017fd2ba00dca8504c06684197907ea41f29242860075b41d37768068d472b2072501d01d5be16e4036dd541070d81e22079b01e6e726ba8d93b06d5364ec1069d1ca003ae950107ad43ad50a017bb7e7005dc1ef306716d065065ec1fa306ae41cf507c8c1fb7735065d419e100dca7505d814a4cb418b1079062c01dbc07af1ee4007ba41ef1175065e403b2e84120aa5cc81ca6155943b299201004f41fbb2b9172164165062072a88c8193807de818e2078e81d6c074e01cf2072f0282906de81ab4068c81fa0072908a17a59a81ab6 0x1143650ca010c1b390095437041b3a0a0881ab6101862067e818fb062801a7c077c01b3c062c418b0007cc6fc7a4cf07d438c798394390cc8282d435ca8d96b04193a0a0c81d72075d1dac19f80a081db450074324057edef4183f62a061f5fb1ef9f91ed17bf29b652c13a02f67a4b7eca5a04af989d8a9df1dc1ddc00a0e47c03802f819f407df02828064fc2077801daa060cdeec1e3606aa03cc1e8e9cdf800bf1e61e0768064b56d82dd90e013a80f13a906fe01bfc0095213041e3b07894b841e2d57763bca6d92b050a01e8cbd6f592a14e81776079c5dd403311ba1b00ba68032a10810698c1a6166c39ed03b018350768c1e2f06cb4207c941c2f6a606bbd5ac007cf86e02d8cbc7a06f46fc6f99ac1bf2076b819ec55606fd81e36007542205733fb2a4a413f807da19bd95c0321500107e9c50798d6c8183e0819233e2422006d0790cac1bf20f8071c01efa6cfcbb2be4ec111db28ca816001b13281e106fbc1e2f0789c3d4567e07c9d85aeecfa87a04183900c85310553ed76c832a0401ad0ad324feca919054f81bb6078f81c2412206b9001af0a090c886846b8192a06b70bc4183d060f82ea106010a1e428a910192a07a881db4074e82871841950b041c310709db9d7b02dd04201729068c001b40a0806ac2946dc6b06b829c6b4bf8192660bb5e9c1832060e7faea4641))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41dfe0b64218057801ae5065a001f22220fa3730a0e01b6e07dc81daa07da018a7061a41868063d402e9d1010a3b81c370718c1e71060bd6f81f61060c018a4a75d93b04c5271e2007f428723701f42293660a1841d69065e41ef10788c1def076a428e0070c41b6b06db42837064a018ab074ec19ef2ab0a0c419b16a00758401fc1f20a1c4dbc8a043650a1801d68542b02830075802068b0197807bc01e22077b81da80a2fc1c3006da81b6c0a0d99fc1d3a007ecdb87b47c47b88947f43d889c7f03d4332a076c41d677a306d065b540a19c1f633640a0fc283306da41da507db4197d7e60b52f400a864205e8028e707ce17ade95f8c1c32062841e76079d1ef81b227b22fe1295f2007e47acdb08948847d83d43d01f6107594d88283d06291fbc906b941d6f075b44068a6a1b256c1076b827e55ee328007a43cc3c43c888cda8706b8c1d6d068a41fa50095433041dac7ec62076b068881a20068982939065f0186e07cf81d6207ea81fa006488183d0ba761804183d072ec1ca907c8c1c2d07bc41ef3a84c93b04186e061841f36066061ddde7b23e4ec1b7ec84a0401e81fd0ed1f91f0364061a41aa37e75e4064897bc1a21074bc1ee5075f41cb56e47726f0fec865905bec18ed0a3a41c2e062881f3c0ec8218041ae706b94032a09c1063b32b64ca8107ddc01e21f80e81e333f 0x41ba3063dc1d6d3bb00da86504bf018bf07ee8292b073c9da818e1766063a0bec18e9067c0022e3a212a23b144e4d075ec1da568193b077941fb97b70640a1008b88e84a0e844a48ac4a84062998d8c068063901824075e8ddc2872062e402e9d8810a19ccf41876061d0187500ba764041ba0078a01cfe073c81f3a079e01c72077881de407cf01f28061e5a99fe41aa667207f801fba07e06299ec41bf6068b018ab0628cea418a55ea008dcf068ec286306de41db5101fb70828fa5a3061d0022a37d1fd236339077801d76381a3a0a18829215f23730a1b818b5099c01f01fe23ed1390c87c1e7c07ed01879064d81e26061cc022937c1fc231235081fb5341a390a1841b77076cd2338076fc73720a1b41ea33e35fc061c84e16841c63008a07ec89c4888c8dec8d08bc8ac8948a8490c068e0286006dd81db2068b828ff07ab01a3a07ed8cdc1de0076f86065c81e78075d0dc4286c062cd69c1a32069f0182600a7524041e402a1c981065e1eac18f4066f81961179fec821904193f5e306e956b4edc019084c1060e81e705e4324078d802233761f622d0ff22f2250fd36c0a19c1d6f2ccc81db9201ff507f941fb707eb47068d41a33064bc1fb10a0ec186d06dc57941dad07dd402a1d181068a019a4074068b819747a707ee03068b019ba064f41820065a0182a060905c428f1) (cond (Nat.blt j 38) 0x176ca83a042ec1bb81790086431041cbb0728c2b81ee30638c0085901979009c09ccee898c58c9a96078b41b33060f81dbf076f41aed06aa41a790e307fd42e06081c7f072b52b81ee16ad063c8026726f27226216254ee45845078b0183d06bb01b32076f81aa80e20b7206dc906a80e4a806ca02937071077f01dbc069e01ff418699bd81a766a07f06fe073d01e78063ad1a041b836e1c3b210a01062fc1aff628430a051ec013e06cbd1d41e29466066c4183b009ac9b88f898d113e13d3b5101e28060e45069f01b2e076e81aa40be292901b240a4cc1b41df8076e01a7407fc321b652c1069c46c01ca17ec07dfd9bc3b218a01476368009a09ac8ecec8980e13a13b07894183600b6544041a7806ca81db606a802e864a006c801db4069c01fec069b91c01e3a00642120418ac7e807ebc1c75072841eb7063880089a0932d00620eb88dc4dc4d88f8a0a3e028f60a1d418a40628818a3068c43b2a1a0107d06ea01e20074801ca007fa3fb2a4e410aa5e4060c01f35072ad9fc2e018e447b4a006bec1fab062f81c7d0022647ad002131062f80108d56d400c1fbb00307ee00081fb56e8004b84b028a63a512d20182863c081a3c06ad0bb4bb8023123d22812d0a298e908e48c07062a41ae33c1ac18e7075f4de82875062f040c1afd06bbc1962066b41f25078dc1dbd0a3d018f8 (cond (Nat.blt j 39) 0x10e100eca840428bf3a786a953a0402a82b907c2a942007606606af41e3906ffdc68036a4cc10c1df04a02eb70ec81cee4371bb084a0e90df12fc1b3c00ff8a8c1eb1074ac1e7d07dfde801d6f7637e3071ec00a3fc18c9fc1bcad8ff4a986981d81dcaccaa4a88292e06ae81e3606ff03b61920100db867055b64d93b0403654c01066941e7807ab01f7a0a0d1c901ae837e34c33187a432a041cb3075a729354ec1ba6d93b05ed8d145bcc00eba64043ae1d2010eb642805ee0060aac9ecfc89f89dc1ae1377078ac1bf1079c41ea57a05eab8eca4a06e3b29a8100b874005ec1ed000a3c0a9c9dcfb81809e49e89bc1a028296f906af4dccdd5dfff72a564106aa819f60a4f41ea007db9ed8be13d9e95ca544281ebfdc8a041fae4f5b7eca6a05ea8297a7a337e7a6ca3d51b05ca8c428100f9c9a0a8018c9cc1e2006f881f7006da8be020a088d841fe0065c01cb277f0028e83e627f272309a81b6907a941dff06f943b219201067b82935079901e78076d8ac43b21ca013770a5b01cf1072bc1ca77ab07ef46801927064a9ca41b2307184cec027728f8dc589f00321d4410828a766206ef45f81df9077ec1efd5e706a859a01ca907ff418f4079b4026707fa01feb27669427a3e126a1db74800fa9530403f254c100fd953048c01aad069f41a7b069e578c3b439c1ff90a28d8f8287d 0x10020d10a0402d42ccb12b00330e064fc00c4074d80101f3d004259b4010af50d04c8010a073e80102b82b048800c2b44e800cba428c2a58d4010ba01afe006079940181cc1c8018b881aed0050a1d80147980141c240050a39c0141940101b5a9800c28ea0020a5a802bc2b807f4232ac06b801aa4078f04))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
        exists_eq_left, v566, v2526]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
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
