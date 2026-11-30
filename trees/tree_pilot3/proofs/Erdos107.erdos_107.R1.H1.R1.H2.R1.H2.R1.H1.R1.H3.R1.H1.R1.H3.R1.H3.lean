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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,true)],[(566,false),(2526,false)],[(566,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x107c0e20edcb780400e00edca780400be0edc9780400bc0edc8780400750edb8780400720b80edcb680400b60edc96804006e0b40edcb580400b20edc95804006b0edb8580400680ae0edcb480400ac0edca480400aa0edc9480400a80edc8480400a60edc7480407c3b6dd20101c0a20edcb380406c3b6e0e010190edb73804007c0edc638040543b6d8e010130edb538040443b6d0e0100f0edb828040343b6dca0100b0edb42804006e00fedc00401403fb2d0100300fecb2040000008f04000027c100edcb004006400edca604006200edca204006000edc960407803b72501001a002a61d410019802a61cc10019002a61c4101100d98650403c02a6194100f00d9763040340325d84100b00a97650402402a5d8c101300b87630404402e1d84100f480261d94100d400261d8c100000033c100edc540402c0261d5c1009009875504010021d954100000003c10087653040000001f040261cdc1001c40358c841001bc0258c8c1001b40194c881001ac0194c801001a40190c8810019c0190c80101900a63150405c0298c44101500653170404c0194c4810110064317040440298854100f0065217040340194848100b006521004024019085c100c00732130402801cc844100834018c85410062c018c84c1004004321504000000bf04010c84c1004006320704000000ef04018c8141 0x40268a9732190402661f99873219040264269fe63219040262267fd63219040260265ed6321904023e263dc63219040085a8023b26012bcb6321904023923efa6321904023723cda6321904023523aca63219040233238d963219040231236a96321904022f2341b1986321904022d2321bd876321904022bfe53219040229fd53219040227dc53219040225f953219040223d953219040221c9532190401ffa7532190401fdf6532190401fbd6532190401f9a6532190401f70f1cb432190401f5da432190401f3a9432190401f1a8432190401eff6432190401edd6432190401ebc6432190401e9a6432190401e7d5432190401e595432190401e36543219040077feda909040075feda60904016d170a987609040071fed9509040071cba950904016716a987650904006bfed6409040069feda309040164a987209040065feda109040063fed610904012da98610904013913c987610904077fb544241004e261d44241019fed4109040075cb54109040178ed63109040178ca6210904017b1a0f63210904017917ed63210904017717cc63210904017517aa6321090401736532109040171a43210904016f643210904016d54321090400ac0f20fedcb80400aa0f00edcba80400a80ee0edcb980400ec0edca980400a40ea0edcb880400e80edca880400e60edc98804007f0edb988040) (cond (Nat.blt j 3) 0x100ca0cac8cb2e61da4100c98ca7ea61da4100c90c9faa61da4100c88c976a61da4100c80c8f2a61da4100893fb6a56410088bfb69964100883fb659641008832ea59641007f3fb619641007f32ea19641007eb2e9d964100b93725d964100b8aea5d964100bb3721d964100ba87e32e1d964100ba36a1d964100b9b2a1d964100b90b9fe61d964100b88b97661d964100b80b8f261d964100793fb69d2410078bfb69924100ae8af6a61d9241006fbfb695241006f3fb655241006f32ea5524100ad6a61d5241006dbfb59524100a82a619524100ab0abe61d9524100ab6a61d4e4100aaea61d0e41006c32e550e4100a9ea61d4a4100bdc6a3fb58ca410069bfb6a464100693fb698641009f09fea61d864100683fb694641005fbfb654641005fb2ea54641005ebfb594641009c89d661d94641005dbfb650641009c6a61d0641005cbfb590641005e32e190641008eaa6190641009989a661d90641005abfb550641005e32dd506410098e61d5064100593fb68c6410058bfb64c64100583fb5cc641005832e9cc641008e6a61cc641004ebfb54c641008d6a61c8641009ec4dbfb588641009e7b2988641009df72988641009d48a88b661d88641008ae61d08641005ab2d508641009d3728c8641009c84ab2e8c8641009c3724c8641009b84b32e0c8641009b2a60c8641009ab69cc8641 0x4daee31d4a8100e96d31d4a8100df6d7290a8100db6df250a8100de6d7250a8100dded71d0a8100ceee7150a8100d96df150a8100ceee328ca8100dbed728ca8100db6d71cca8100cd6e314ca8100ceedf14ca810109a61e98ac10109261e8cac1011d18ea54a81010821d254ac100ffa1e550a81011a60cb586c100ceed53286c100ce6d53186c10118cda6ccb146c1011851998caa46c1010fe4ca986c1010f60ca986c1010edcca986c1010e54ca986c1010dd0ca986c1010d4ca9d8681010cccaa54681010c4ca994681010bccaa5068100ef4f821da546c100efa1d6546c100ef21d2546c100ea6192546c100ee21ce546c100eda1ca546c1010860ca546c100ffdcca546c100ff50898ca546c100fecca19468100fe4ca1d068100fdcca15068100fd54c9d86c100fcd0c9d86c100fc50c9d46c100fbd4c9d06c100fb4c9d9468100facc9d9068100fa4c9d5068100f9d0c9946c100f94fa8c995068100f8d0c9506c100f850c9486c100efcc86982c100f898ca842c100cf6192542c100db21ce542c100ce6186542c100ed4c85d82c100eccee0c85942c100ec4ed8c85902c100ed0c994428100ec8c990428100987fb69da4100cb48fffb65da4100caffb25da4100ca7fae5da4100c9c8ef2ea5da4100cc7fae1da4100cbf72a1da4100cb48d72ea1da4100caccbb7261da4100223d)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1edaf63b040576987d63b0403b3cad863a0403b1a4d863a04047bb87ca3b04056e987ca3b04047fb74ca3b04046fba4c93b04046dba7c63b04046db97c63b04046fb87c63b040469b95c63b040473b75c63b040463ba4c63b040463b94c63b040465b84c63b04046bb74c63b040477b54c63b040439ba4c53b04043db84c53b040463b7ca83a040475b4ca83a040473b4c983a040435b8ca73a040469b5ca73a04046db4ca73a040465b5c973a040469b4c973a04042bb8ca63a040431b7ca63a04043db5ca63a040461b4ca63a0403fdbac963a040421b8c963a040427b7c963a040433b5c963a040437b4c963a04032d3f3bac863a04032b433b4c863a040329a4c863a0403293edbac763a0403edb9ca53a0403efb8ca53a040429b4ca53a0403e5bac953a0403e9b8c753a0403e7b8ca43a0403fbb5ca43a0403e3b8c943a0403e1b8c743a0403f5b5c643a0404b2987a63b0404b0987a43b0402ed74a863a0404ac875963b0404aa874963b0404a8874953b0404a6879653a0404a4879643a0404a2879543a040175b9d532a0403b1b74c62b0403afb74c32b0403e1b4ca82a0403bfb4c982a0403b7b5ca72a0403bbb4ca72a0403b9b4c972a0403b7b4c872a0403b5b4ca62a040260371bac762a04023e3b1b4c762a04023ca3c762a0403adb4ca52a0403abb4c952a0403a9b4c852a040 0x15bbb87c96b0406ab6ae987a76b0405afedaf95b0405aded8f95b0405abed7f95b0405a9ed6f95b0405a7edaf65b0405a5edfa95a0405a3edf985a040672d9edc5a040670b9edc5a04066eb8edc5a04066ca6edc5a04066a86edc5a040671876dc5b04066f876d95b040365b9da75a040363b9da65a040571ba8c95b04056fba7c95b04056dba6c95b040571b86c95b040577b76c95b04063f876c95b040565ba7c65b040565b97c65b040567b87c65b040565b8ca75a040563b8c975a04053db9ca65a04053fb8ca65a04053db8c965a040563b7c965a04062b876a95b04062c987a65b04062762a876985b04052bedaf64b040529ed5f64b0402f9b9da74a0402f7b9da54a040525ba7c64b040529b87c64b040523b95c64b040525b85c64b04052bb75c64b0404fbba8c54b0404f9ba7c54b040525b7ca84a040531b5ca84a04052fb5c984a0404f3b9ca74a0404f5b8ca74a040529b5ca74a0404ebbac974a0404ebb9c974a0404edb8c974a040521b5c974a0404e9b8ca64a0404efb7ca64a0404fbb5ca64a0404bdbac964a0404e1b8c964a0404e7b7c964a0404f3b5c964a0404b5bac864a0404e1b7c864a0404edb5c864a0404afbac764a0404afb9ca54a0404b1b8ca54a0404a9bac954a0404b5b7c954a0404a7b9c754a0404a9b8c754a04057c987a64b04057757a876954b04047b) (cond (Nat.blt j 7) 0x176a5ba4b76a87d1f418d495dd42e9d8e013a9db256c112006206b62a4fd1fe3e8a4c963a04f0ba7308042e9cca014293f70ba873804ee91f42a190e013f90096435042e90ca011b901d812b59f92ad50fba638043eea1e01baed98a051c1618029d94c1477ba6d95b043ee9ce014efa7c963a04ee4000ba764041a430fba32804bf8df843a64eb01cd4a46827dbad963a071db656c13b34e801cc96883fb2a60143e000003f051f59b91b401d94d417645f53f9000004f04f983fb2a2014744e8009765305cddb903fae8e010feba48043fae9e0126b1734641438c943c00dc96304980ea12f403725441c86d95b043d19b8057300ec863043fa18e0100fec8404052c0bb86ed95a055d95e87f09c00290c981dc9541904290842011b300a76440429d90e013b10a432080429d0ca013e72a1dc95109042a1d0a01742951b0406f8baedc9a040625edaf98b040623edfa87a0406f2baedc7a0406f0b9edc7a0406eeb8edc7a0406f898eda7a0406e7b97fe6b0405f7ed9fa6b0405f5ed8fa6b0406ed6f0987fa6b0406bfc97ed6b0406bdb97ed6b0406e7b87ed6b0406e56e8987ed6b0406bacaedc6a0406e187eda6a0406b3c97da6b0406bdc87da6b0406bbb87da6b0406b96bc987da6b0406b7a87d96b0406a95bfb97ca6b0406b35e1b87ca6b0406b16b4987ca6b0405b7ba9c96b0406ad (cond (Nat.blt j 8) 0x5cb77298424131d4a986c101484000017c14598cde4021cc8810b983280662994e810873208047ed5a9eff72990241dca6419053854c9902c108521080421d4ca01527641a065d698ec10b97528040dc965490402a594c172adca65490459c07ea442fd4d54b54a7b29d96414fecaed98a043f29ce010fca8780402a5cc811e757c46546387a963a042e1cca0101f898c97958c1bd003fb69417770feca28043fb28e010feca48043fb29a010feca78042c02b18913a43fa98e010ac0ae000007f05f942bda802b001d949415745265245204714ee4a37fc7ee06091bdc3fb262010fea8780429803b6e801077681e83b6612010ba863805a0ba8728041c02ea1d201a86c95b06a1bb56c1a8ed96a057982cb7254c641dc952190403fb55415755f606833a3343bc5feba9d54b041cc1d08420100e54350725b952c10a96438050f42a50ca0107432080725394ec14720ad67a3fe842951b0429c842010ba8428069f250a81a8ed94a0650b546c101df57ad3a9aed98d19de995a9ea002194dc15370714af0754c02ea1d010ad4b6bafdc8a050138075ba7d95b0419eebb61e8100c863204af429d50a010a7543804cecce5bf42d0842010ba2108068b19468100dc653045f954219058a03e83d9ea50baed64a0593614e810088eeb6552810723108805204e23eb221141c5084a2c78c0 0x10b2078016b02b488c2f4aadbbd094188384186f282b82c41802be5e994e811900b807e754a63b0432418840aa0a90630640a8432610b0429401eb1bb6e00750169dba90802a42a9f0a70b00600617b00a3001882c01d02913965d6986c10663772944241002907e82d0a89b997c58bc18666b14e05301b60a10aa0fe9858041b0c9d84281985c63b0661298ec1085320804210c82016f67320b97538041d41d80167401f1ed07c82b09e82c056a94b8526067079006510304b0875108041ac025d44c1015dc3fa546012c1ddebc7b429c9d46edac19c11edae4fbdf8cc0fca72804183807707a07807906008d201d54f1de8e3c1fc1ac2841980574061d002e6150100e9854042e5d46010b951080468f69d44241015b82e5cca0100edca0041b5e9478c1f5abcf941b81bc1c01c418e726b1b16a66667ad7b90fca758043f29d201060b661698ac106907298a643a04bde616992c1006430705c5e5d718ec17c1bded6532090526f906208743280528a5ce986c1974a63b043f294e010873108042e5d0a01eca5219072bb59681735742a61b069d358ec10842108045b261294ac10fe9848040175b9eda7a059b69d758ec179ce54c9842c1087210805bf69cb586c10002e5d5010b97548042e550a01754a62b040954c63b04025505410875438065d6992c10854108042150ca014801904041)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x106b0b9843804884a753a056e806366e27f100754350550dd86c1754d63b056db2bb5d68184a532a066294ca816fe0620b98218043b660a01984d73b060a94c6810843108054c5d82c1018a418367741641630be062f019c6f04ec7d44a818ee7e46b567763162d6220fca958041943f2a12010fca858041880329d941ca7ed6b05d9dbf9cf19f329f58ec1ca7d65b046e402e9d5010ba7538042e9d52015e25ac5a26bb0ba53280729f592c1ca5d63b0402e9d1010ba7438043f29520157e1b4ca4d63b043f290a010ce2ee7b69681017d598d6883f1ec16e1a840150c9010543208043bc150842010720ac0f07bd071842a61b0690b586c10b984280663b69281017b59e615298ec1954a63b0695358ec10b98548042f663b69681542761b042c42be61298ac101795fc86c418b072c5ed5155e900fea940418a70e50ff0fe079061dc3fae620106f0f80794578049c8c9eda6a05bb9c8c3f298e0143a0f2008732604afc390d11bc1bb83f25ce01c9eda7a0400be0ee2bc5ba0fc983805ba03f261601985a63b040214c981061f01b42e4da040fc9758043f25d2010b10770b007576c007cf25f58ec163b002801fdb882e400690e87c1a05fc2d0187e6fa5bb00fca94043f258e010bf0fca91805fc5fa489dbcdaa87d43850a52d5ba8abd600965120402a544410c7b41e9989af29f594e81 0x10018f206081bac029d8c810f406c76a066e8db729b656c1caed87a057e5b903f28ca0146801fec01d90d414600678c186201ab819651e8067065843b0298327a6f46ec26d00ba876040063a418b90658dab019479c1a01a4197906a7ed0ec7a62b906b7e646f0641f21611ad065c418677386fa6b03295256a50e90660fca83804198295f8de8dc8ee9f58ac10a9061231282bc1c8394366d6371727660e4220e950a81146b006a87e00ad6f61aa06c1ab0b9820806629d4e8198a543a060a94c281ca5d64b054dd902810619406a1065999e81f1aa41e9cb45883f294a0100a753004029d48016213c3ee60a01060b9fca5a042e54ca0122569cca8185a732a042e5486010b95208046527610a042bc1861a52d61b0406747ac064e59b41bc1b99f01b5b89c818845edcc01e2569d0e815f816f07f12d07d0b98528041ee1690ca81019c0193566906b6be6fc517f5cb01d055f585a743a06629d0e810085322045c007a4064c59941981e26290ca810750740019210629d9a83fc032e9c4116a00ecba604b96e9fb5ac16bf06677f064b19801881843f2a0a0166e7c1821baeda7a06ebb65e81064c40369d9c17a40a373d27000dc76705df109401950cc107600c6435041e0dac506800a7540041d81e01a83fa60a0107298a732a05880063c6e806112629d52811c65be82a731a04b300639) (cond (Nat.blt j 12) 0x59fcf8418f100ed9550418f46f82757637717e9068e5bf0192400dc5130599c02dcc98100b4326041e0ae1a9507662401d90c012a40b87438059f442772662676bb327410a05906542c101c99cfc1d0b903b69ca016e720c9d902812e001ae4b891fd1f51ec18c2e10ca012e274a963a0612a58e8121b0eda848052a7d963a04dd0ae89b068dcddb910aa186810019fc065c9dcd2c9ec59b19f019e20617272ed2f172f2f57b72b242a761a04c84032e904135ac0aea93658e810018667fb75c8cba41a212eb6b07e5062f9b89ecc1a23066f898c036a54c100dc95304ed0fe0f90f88c064f8d2f126300a8632054e6ea3656c10eda63804800da764042e9d8a0100dca77049e09e4af89f1c9d6d81989f4bd91d9a98ac02d0c82014ad6bd0eda4280418e642a751a040060f0af419f70eda87806a1b656c100b763405e929db656c10eda738043b69d20100a87320559dff02dcc82011402dd91010b76438042dd0ca0167700acd9e0ac4f99e9ddaa152816af9854109040063bc19bd060b4182b1fd1fc1775403b6a50106689ac1b9c036a5cc12ac2222b006284ab5bf9bc1bb9a9419fe2b4289cf729d964127f16b1f41f615dc5dbc0254c4413bb31ea87d03fb2a364ec100a86300406366344f21f400b7324047c82dc8420100a8722058b40066c8a9db95bb43767632622cad963a057e46 (cond (Nat.blt j 13) 0x12e76206a80b82f42ef4b67662fafc9510904196d6f12fa0e466d001a7636b2bd7ab7b97bb87a964a041dc02e1d101075073001a2f066941ab410acc4c48b5b2c01950dc17283312784ee4ec3630b20712b97bd5fa3f02ab0730ca8748041cded80068b019a2062f8ac04b88a98062f018ba6f0069801a3e3612a92b73c18272e24722ba001a2b066841a6f068a42cc03f2e9812ae2ad22812c14ad4d8dfbcdeaebfb26817a2c96ed5b05c90b981835c96d54b04076f06aaccedbe89c01a3a7e927d6ec5f42722a82733e42a0001a25065ecaa449c88d13e90c96438056916883fadce0131cd443380b7651805bdadfb69a812a3062ad78c0068801976062c9680f90a904887f8c0ed963804aa81a6e064a5f91eb8f85cb5bec9f0c9c32a18e01101e0ab0ac0bfcacc1879060ac19380aea86d54b0450ae728641a0402a646127c7b8ba9ed5b049f13d019346f0964d51b0400792418736ec2a37a72750ed98380432a1ce016b643c7f1001a39061e8187b2a407e067fdd90ca8cb0a801a6406988cb9fd1df1bc5db019a300db96104cc402e58d8100ba93305f25fadeb5ffdad9aa13b0ab2e3658e813225715751c1c82e0c82010ba3208041941aa46e56af6a16e96bf6ad6a900a983005fbca2f00eda83806a1f652c176927e001a2f061fc19f507473a3203247623287e46af56f56b7a64e5 0x401d50c416a047e0609c5843b6a52013c3b65d60194a532a065d358ec12226e2617987364291b16c88d4193e0702322742330eca858043b6a16010eda75804b064a152084281717faa0b586c11f50678c0279984c63b041937068bc8d50fc3b25d20101fd002614dc1063fdfe43b6a56011327fa068951bc187e2f300985470523380b95408050fe61758ec1da65409051064bc8d8189394bb0994bdc02e1d501952a61b052f5acff729da41c95d63b07aff726810feb848050a6e3b69681066c85cc07e62202ae16c0095324061254ca812722b609521080615254ac10b98408043ae612013ff0085402047a951d8428116a066a407bd0eda6480418fd2bd00a6545052e9f843b6a4a0106198197500543270421d50a012ac008542205ab8b846907887a42e4842011ed2380ca5428046ac6e86b24a94c68101950842410075425042e50860153b01ebd8a05cd521cca811ac1e647f1f50b853280401350b52108065690ca816791b3016e8ff93e91f81f02e1d4e010b8754804b81cb1ca9da802d0c9010b54328044accb46ee57298e811be0c95428040068e41a7d066cc19af2bc38af44ec8dc1941a370e1401a3506ba81ae606ad018f72c1a7150f00c765304b8cdc419627e773233b00c965704032ea4413a639ebcf7642b333e2ee00fca950402a591012ed2f3063a8bd432e22e6))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x419a87b7fdca619041923365b8eda7a04e0feb85807725d06410ae001875576461061f41aa80638c182237c068c0183806485fe81b3824bd4dce612986c17b1487974a61b04ca10428120365d0e013744b0061808901a3c5a9d3586c198da73a040061b95bd0e81b310eb985806a5d042410b97438051eb71d0424114329d0e01da7410905d06982c117c06880006198bd01b68493567432063c9fa47b0186e069e538c186c00dca73040329d0c1060c47c81cc00618d5910bd7c818ef7e8061ac1a7606d94f41f987c9f894a1d06813650b81f52fb00b532407590c824166326400183f0d5810adae01b612cc063adf8818ad66e4b438de04c9fb018f95ee133da64109040060f54f90a5ad81865069c01b3f24a063a5f8018ab06ca0706ab084ac4aa66c0ed985804dd4b7e915f844bc18f65eb1304aa5904241fa641090436590e01470001838270539424067cdac402e6148106a99290dc1fe8183f069a8037298c166706ce02e614e0100875320418e07b766300b532204490eec2d4c82012b2067fd50a186c10db532804af800001bc100ba956048c402994dc1060bc1b6100743200402990d41064aed76992810a20a64b354da63a043b550a01001827062cdea80150c8412602ee0084324057d81af0065b0eb42819801aea060b41a387fe6b60942108041ae7a975429040150c981 0x4029d04c13e106abb293586c10608e60e986c10727320085311041a42d4c4201069e1cc6982c10018bdb8eca7a056f52a018e406bbc19b87e1064a81bbe26b641928ca6ed4b04f84f8819018a2076410804f94ea44c01aaf76fa72d41b040062e13a56e529018e006bac19b47bd267667371077069841ae13303a712e3b606a8dedddb5fe4ea31f690e810605ba0018b65b74a2062f81ae906de41a81bb606da418a9062b4da8425ca45068fccbbb27d92c13b331fd863211c3b40062d16d528018bc06b9c1b7706807e06ed13d53cde0eb832804d9dc98697a643a041cc1a3b32ac9ed64a04ebc87f297ca43a04bf372bd92c10e70018ae06d856bd1e818b606b841881baefdca64907fb2992410e400eca9404bdc3b25d6010018a95aa475062bdd0730678419bf4ea00fda65052ebfda9a0400629969d1c818ae06ae5a07800eba940548818ab063cc1ba7234008752204329cca010da7328050e4a9818ec23c0b106994193e229061a4eb43800062856891b4192d0609818a906ad0037299c106e881b01b41823063b8182d3a762f301bc5087410805ff8019040c1dc6410904e80dedbd08c1ee81a286a02a100187c57d46806cfc19ac6a332a06df81a01a419287ff222062901aaf4f906288367f63729d0641061a08a42a80061e95ed19818a206ab418e80609ce858a45b4e064) (cond (Nat.blt j 17) 0x13610eb5208041b2e063a8182edcaf63b040064bcef4d9d8c13edea068908d0c50c83cd1a029d6901a01c631256be3ed06fd0193706d8819285ac064d419bb06ba81c312be0ac0ae2b7063f04d44f8d94ad86acae0ae59a8aeaa1358ec142c06006e431760b054a0c428100192b3b936362c4f77a417e3ff0ef4640a3064070fc485ae8fa4193306cf81931329084e82d0d84fc869d9b8006cdc192a62b4f6064c81b3d0ee7a34630a2328063070f8481ae4fa0029d0c410aa0698dbb15a803fb5941068f14e71d358ec157c0688d0a50a8cfc5e81bea3e72b6066c41ae0da4e63b0419883a836150394365d06010ba74180418f3543a433330084212041b20062f0bd5ad9b0019223e87f7178421a60b05798da42a04bc80063fccc456620b54208048428310a050a1cc6817c0063eccb4021d088100a874004efc02a109413270b54218041af4821a60b0418af6336a92e898ca32a0403728cc10018f30b706ab0197d5f44bf06ed8c0709c3a5a88ec4ecc2f41b622a23750a01edb8d974a058cc18e1743a61b05d0e982c10aa0b5528431a04021040810b981080422fc1633b37e2001ae9218430a0418a467e0098214066368ca810018e80ac5e94b4761063c01afb065d02e6146010b1061b0021d0c012af00a9845041a6a0a70653ea3fe3e73e827806074b8d2401bc937e38cf401d0c581 (cond (Nat.blt j 18) 0x48e93c4e8c58953658e81139071f8792a5908641b5d964a040065959994c4196d06de17881967067c41b200719cdf4a3f307e071e44edbd108cf064a0900a7435043064c4481da5a9c6fc7813b15369ce8137d43713c3795ec00196214866352e06bf4c064941ec1c761386f14201260709c196a06dd4193b065a019ee2f13f0171106f8dc0dbd9f4f88dc4dc8dd00210c8013e346423b0a11e9b8eda4a042e16841b2b3711b51750722ea51500193f66052b065945b8306be89064881e0196706dc848c3801a790709019385bc067ac1c61377104ac4b0fb4dd0dd45910ccde44e539c1a771ba33c76400193e218fd4a81dc1c721346ed1227b7071804a84ac19ea06384fb04c04c4d844c8196606dc4196406be4dd83067a05b46d90f0ef8684db05bcdd00064f4763e529076071c44cdbb0485ed81c3f12912a067a418e03eb12f130360131065941b700658c1af83750087542041a6a061e419e616b1631b43b343a36a3bc00193b63c52706ff85069aded0196306db81c3d1271280679c18be5b80ef1250e50eb873804506fb56bc3ad4ca01760064a83b261601064d45c05b8381cec187500193763852306fe81c01c6b12d6e63f53f70fb7b0064fc1b6a0eb36f1214701aa5ac0af24cd4d0e100eb8540419290eb542804fe0fa5a819e0e845b7f72982410bc742a60b04fe401508081 0x12e4064a1aa81a3f001af7067d01be506af818355aa6732bf00b764204b8c1a6d065d8006bd55d81cae578064f41a72530067c81be3067a019ee072c13b01c6e1bb56c10b864380480ef739ba9541905695a919b99a99a14fc36a1ce010eba638055894e2ebf66281ba8ed5b056b3f65506412b20019e906ee938c1a63063c8aec1a336680a95428055f8006aec98c1cf506a841cf3281ae64e123856b0765438041c3f068a819ec5720648dedd7e5ed5bdc9c41bff068e037f74b7064ac5909c85b419271f7067d0192d447b7d965a04006ae01ae3235070f55c1ed41c236f55f72601d2f95a019f6067a81abb181aae064a41a3c162b5d864a049bd6d05a83b61ce010648c7ce1f659681067bea59506410649c006acc1ab606de81abe230070e15adeb81bf85f27b023b00ba963052e158819e44af00b732204af01a673002d4c9812bc0b73108047a41a690043103043b61ca011375aa47cb7d865a042e1d4a010b754280419e400196d071bcbf04e59b83a84e94e41c38067e419bb06ad018f0241b7006ac01aae06ab17917896f01ba61325a45617a613c12d1e3478068b45063c89801a276fc06bf088436190e011325a52600ed8758052921f658e8100196966a535070d01ab0141aa806aa96e04b96816917d019f5071ace84e06db04d44d818ec06ab17801ba253d7a21377a4))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x12ef0087434045f53d024fd5204fe4733ae4f93ff79bb00067e81a22070b41aa6091e93e069dd1a96eb4fd1a03ad0019f90ad072f10068841c2c1e4676067fc1aa547c065f11f8365d4e010679c306c881b2400b98360512b8618d819ea06f8955df6c19e406a859680067d81abc0eb7538041cb8311e819fd070a13e0af4dc018626371d5064117c623ebfdc7a050c400a6072f53cc1ec519bac7101b3506ccc1b31669667661629070acb94acf7259064106aac1afd061e14a802e1cd012e42b80019ef0a3a985419042e150e014ee00654130419f406ffd9a419f2069e01caf061952b81d3a06b8956eb6e34e52201b700dca65053caa5d506414a300b98320402e60d014eb0eb9838041c66008532004021cc801b8d975a041967066cd1a4a9588c19b706a801baf0feb83804037190c1462427610a042e4c8201204066b41a6a98da75a05d52986c1003b6a4e012f193a742a069d7592c16e53bb0018f606b9c1a63162001831067801beb4b94e9da6541907e99506417e162b6255ed2a94ef277069c01ae22aa27e001cb00c1afa06cd81c3e101d2b06add68568d3dd69419fb065a05187067941bac069e402a58c8124b001aef06bc01afe06cd01c3c00db541041d2806ad01c7b276277501c7d57e5a04f4065950d950a810a654380402d9500127506e981a7310600a76300402a58c01 0x418f206fba597692c1c96da4b05d900069a03f02d15acf9002a60d41069bc1c7a06bcc19ec074a95a01be8073c02d81baa23207d06d8d5e12b81ba14ff76656b56073729d52414dfd54813fd580ce41e81bef06fcc1bf1071bd2f81d3b00f654505da9de0f8c2b15b958c19a6564065f95c8365d4a014c1829068cd71d5b819a3062a418ab0eb93280402e0c90152e2803b69541982a61b0663694e81432001a3e0a556100a753505d4e986c14c647a66b528c75d64b041bf473e064985fa63690e810b82108050b20a5cc681001ceaeb8f65b0469018ab06297b1fd92c11a71c18c5003a01a34068f01c6753556573306cc13b01a81b6e1ff06a8b72990e4153953a1a7069fcdb419fa53b32b53c53d53353e7fe0eb75280454ff4fe4700739418069f1d758ec100eca74043b1d4a01001a2e06d981b6466deb7fd6b051ac00e0068b01a34070fc1b284e406206d981b6f47306ae019b13bf068c81a7a3a7066bca81bf47a10c01a7606edc9cd3954c94cc19f3537641a054d0214c4201535317640a042e9d4a0198a752a05fa802e6090192a731a049c000b8068901c01ce9068b01c37067f5cfc1bab3ed06ac019a9525072075e81b26075e0015085810054316041bf9064d4193356a6148641a985319042bc037285414c02e15001085420804037184412c1bab06ea41ba72627ab7696fb) (cond (Nat.blt j 22) 0x54ede895f0e3c600a7640041c16a16a402e990c100ba74304ee81a67068b42e994e015a857f5a46365aa07247d07806c004c81a7e301b2a077d01aa6072c55fd6bddf55dd2e06841a2306f8418f71b946706de94d819a34e50b42696fb06a901c3907584182d5385783710b2202cc61440b60b75a10b8073f42e42e82ec1a21069b548ccfdaf41b3a0bd0a51e613586c10e022cb8da75a042f41a69066d4384012f069ec01d504c1070d5505d82c106c9419fe060a0db01bbc063c86d11893801aa1072b09901b94c82f01c2607090036984c157607f4f057d004ac1a7706c8c19fc06098da81d6c5310ab074e81a7f072a95e16a1dd95c15c4500b7541043add0e0106dc54b42ac1baf06ee12f09802d504201067d55dce3f006952d076d01bfd06ffc1c7d1f740fc82ed5f55c819b5573066b56851060e419c1a635d5f819b3062e418bb493560701ae4556467001a731270e10bf57406b841a7b072981c0506ed969018ec77256c095e01a2057a52d067d15b95d8cec7d81a15c4e066c01874004982f81a7a072943801bc406db94a8197706b80b0ad0ae067ccc9504281067f94af299042410048c1abd06bec1bb4077941b710778db99b91f801ca806ff8506b94a8c484ba019f22e3985a43b041be16590e8106fc01c741418a622d1af2e30fc578d96410904056c067e83f969018e6 (cond (Nat.blt j 23) 0x1070d05fc1aea79addae58b41df1077bc1b33069f9906ecc1d240d75438054450a02a150e010fd201972163d95410905b9be55042417e47ae7a676a0b76418058b83b5d8e013f73f6071f1d91506a42c176da54a04006b880150414106bfd88c3ee1ce011a75f900fb98405dc01a6c00fba910771504241061bbea55024100c954305ee1de99cc00709446a8069b5a981dbe06e899841b22073cc1afe06c817f02d90420122012e061a84cdadded9e81de99c44d0fc19b1de1b883ae9ce013e867706ca8006ad81c22076c9a8da9d7e41ae76a50065432058ac01d94dc10075430041af23a706bf01ced00dba91041a6606bb41db906dd5ad0fb5de9ac4193c0a95438057ac38c1c7106d901abc3a7068841a2b0688ce997a59acde8f9c1ae6068a7f69d964166900a9832043f6a0e0106bbc0701e245af075e41b3a068ccb7257230739ce841b68060f41c3d2060b7543805eb06103275064d018d7982f83dc3e2995042413a06fb6e337436d06ee002710bb61e984d00078816ac1b36068bcdf4021d51017a8a654219041837070dc1b2206bd81d73077f02f41a35797849c01921132004ec1b33068b0de81836070d81b6106bd41d72077f41afd4e148aec4e4c8002d509010b74108041a282f9619072b09acbed6c0013806ab01cb706cc01a294969402d9504106bc41be606dfd6d018fc 0x10eb7328041b72081927660001c74061073818b1bdd1f01be106af1195fc81b7307591825a72c06d841b710eca8380515403b261010ec86380456706e16e706f9b721906416fa0eb863807aff72281001dff681cb96256f066606ed8182147506ee81ab543e7eb06db01d3dfdc9519052072d1bcc1b336783b406d841e2906cdf2a190641dca8659043aea1e01179ebfdcaa06e3b25a810feb878040481cb15fd6e863e241bae7f906d901d3506acd1b41bb206ab50d9f8d9adbf41b3206d881c2e73a952a05acc191ae80401caf5fb6e606d881d3346b06ec01aab4347e1420379180077d0f072b97e9b941b61074c91a81baf06aa90cdf8066fd432510b04ff81ca96e863a06ca19b4ea43b258e01064b8192cfec951904ed8dd403fb2901001def281ca95f56e006ce8ed4306cf01d2d07295b918d81b2406ea81aa56693a5077e81a6f069941a6b064a4eb45b4ef0988ecc5b01abd073940077b82241ca85f46bf06cec1d2c46406ea41aa442d7ba3f96e363506c8d9a01aa80c2a0fa1bdc1cb0069b8eb00077b480729d7cdaf81b3a074ad18c1ba806a8d0b1ee4fe1bcc1b280728db898d01b226673a306cb01b3006cd81b3806a9c1cfd239069fc015040c10a97328058a5a9dbd01df9069ad0d81a67064958a1acc2e9c86010eca72804ed81a630ca87280436a1ca016206f53b9001c36))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1854963b041dec0b8542805efd6b83b4321d5201061c80078a41b7174b52b078bd0d4306df0381ad1cf99ccff01bfe074b419eb00a653504d9c18703e90648000789c8901cbb06dbc1cb96dd254a41e2d43300a985505cedac41e75074c1cf01bb3061b02f41b34079fdde01bf70da86380436a1d20106a9002a194c136206de0cdc197d062ecf9d29dbd1d3698e81067b81c6b0ed7428041cbd775a86f95b0400798ce541e27078a41e232be06dc1cd01e6e73806dd9cf0b101bf846e060c41dab73e0669c18e30eb432805c8803ae91010669d0a41db9001ca125242900b9646042e50ca0106af81aa800964370419750dba328043b28ca01bad964a052a9be81db26f4001e392c1dff077f4ad01b6672a72e06db1cc9a801df947e46306fc10ac1ab946b065e40201c7a00b6435040181ca40086435040141c3700764250400c1ea1003079a80081e6b001e2f06ccc1ea806a073a52941ce5635720676078e9c901bea06df01b720a206d901ae5075b5aa51b8f95fed0e818c18878c306f901aaf06a94196b6ed1e206da01aa71fb6ec00eba84041b75060c01d6a06cf4fd80071ec1a01ce76336fe06de81d6b06ba528c1be806b8d1b1fe5a859d1f06f90182f068eda071dc65c7064fc5caed96a0402a18d010eca87805631a001911fc1ce362f6fa06f901abf468581c73b7ed96a052 0x10feb728051d400aa0a8072ec9c41bb26ff7a906f941df06be46772f0074324041ead0748c1a3d5eb5e9068764437067dc19fb6a407ca1aad490021cc90106b8802dd8901068cc1cbe073ec1cf9065dc1975065e41df30eb874807727e9ac13c1c3c070d81d48420100b7524046d81a7f062d41d35111b723b69a81283b21d2010b07ff001c7d080301cf306085be4fbf25768ec1069e01d4c820106dac1d79952da1b06e3b65681b7ed95a050843fadd201c85da3b0429c04243be547210a042e150201001e3e06e981d01e68060560079911a9806ec43d5ba5dcc1e72073b87096381ce672f7be42277b067880078f41ba50c67d4fc1e634695c1bb00f46e8772079a4dc41ca0070c01aab972a61b059d00072884079941b73181a3d0c9720805cac01d880810c0078e01ba006c235694e81e3e464481bab0ef6e376d6a242b079901e6206dc03076901da65e844fd418a0061d1aadab40078dc1b7f06a23406d06e819539078f518d106ea83b9b89db01c2c0798da841e6106dbc03725cc1181ce236a6b0eca620905a941c28061f58d8192d63c63e0639d1e18816c002150801428751a056d97e0365d5201001e3106de419419c8b93533078dd0f4b06e903a1af1d981e6507385cd19ed09002594d41070941e3a7ee076f88072e81cb87b076db8d965a06e3659281063c11c4fce13258e81) (cond (Nat.blt j 27) 0x16f0060e50f5bc41d38b8eca5a050f4329d5201ca7e63b056b6529cc681077ad1001d37074d41860378438379003ac3a41ab707cd81a7707d801b23070981e316ff4a8072a91e41ba1075ec1d7906cf55e57f47801a6706ad41a230629772bd96c166a6ee0b972080725f596c172a610a050c90cc183b3a307795ba800e60e42ad07da41bf906fb9cedf941c21078b1be928c0108408162762507ba41d3f0a46f30065415041bfd0728c1ebe06fc82ea1520100a985704fc80250c9016bc3f077c46f07cb98073a8e281ee9061a41d373bf073c08a9bc8df01a6d63b62a676071f81d2e199ec02e610814334343f46b567b435436101b76075c1b86529d4e815f16f706aa419f7074898fc8e819fb6e342bdc97519050a4007d801be57327bc06fd8fc4018c40c11e6071edbe59c819baa975319059b83add52016e094a732a046fdae01cbc6b95ee002e01949fc1be072d7b706fcc1dfe071dc1ebc074c81dd1981a264653ff464a9754390418c1b6d3ec42d43e6e800a6103058c01860074a81e22060c81aa2360972da1b0589c1db1002d02c9dbc1bbc7297b32c1cbd06a881bef077e9ba11c5ce4c07ae01d2e069a11881a225f65f46af071ac1c65063980321d54141bdf69950e41654a63b07e9950e4107588183a060e0182e0b75328041dfb00b874204900b87220402dd9501202ecd (cond (Nat.blt j 28) 0x107ce04a9f95ebdc94183c4b80a243900a432405207bfc182877e07d88182c060a41ca21aa071b01f6c00eda950437fa081938071ec1ced53806ed94dc056b200126076881ca1079c81c7707cfc1a7807e0c1f670758419fa060ac81340a1063f81abc00c9535040079982c41a7607cf403b2e84106083fb219641071f41e6e071cd3b81ab600dc967041f01d6e201a21060980075f1deddf55941ab6076a00074c02b01d77c8ed96a041bac77407ddc1c7707cdfaff662810c1c6c060981f7f654864106ce80071d81e67079c44a818f712c001f28071d41e667fd069a01aaefdc9659041e44a01c68003e0afd8e98e1407bf01c20075c9db42ddfddc99cb01cb755307d8c4672064a8243f4a447f06eb800f7070a8290af9206ffddb1fd81f6c06cbdbe4299bc9995dc51ad8070c81e3d7b206b9cfd5b89ccd2941ef10708c1a2706d95cb5cad363963707bec1d710b6725503064a41c25556101f62070c01efd35cd1cd8c081bf726c7296fb06bdc18391fa0028c3d8af41c2906ff9dadfd41c2f070c41e3c7b1441f6b06b98fd1bc5991746a2c1f6172a498e18d81efa075c02d5c91300a651504192707bbc1c234d4954a61b052881c20068901b6272a06cb1bd9db828ca73173366e47b07bf002e611010b94108048ec1d3f0fb984805af1cb508509509cff98a5bdc1ae90618c1bf7 0x1170feca6590729bb56c10fec878041d6f079b07c8ed94a05fe01b6b001de416507dd05984fc3cc18697bb072a4606fd01cbf7e07f2060e1fd15d55cc02e19101073801eb1642951b041cb540606be16c819ee06c074b5fb81c604fb7ed061901fb507df41eb617917bb8ed94a04bb81d6a0799f25354ec17f37f1001dbf075c85801c730ee076f4585ed8789a072f01ead7b73c186107e901cba074a81f7a0749819715a50818337bc6d6996bdfad1070f419fd061e00076f84e45801cb1302e1d0a01060fc1fa207de065019ed1418750a74208041af4004320207654c8241077981865064e01eb2001c6d0e8076dc4d84ec1f747b007480196b16f072881cb42031bc515fc4076bcba81cb607a9c1d24061b81aeb060b9f941931070dc1872001c6c0e7076d84e81f737af073fc196a16e072841cb31c3b618e011ba495f4036a19c1076b0b9c4072cc1ea4074850a99468100a742204192c06b98186d7e0070c80076cc1d661340e2135072c01ea1072801cae00ed98405ea801950801060cc1f76072901d664ee0ed8748054fc18fe063f365508641076d477ae00a87420418220eba748041c780c27fd0fd283f0012e072a41e7a073dc1a38067a01863061941c2a001bab0619958419a50eba42804007ce41c3d0b87a01ac10182e071b8193b071f81cf053b06ee54e800b7070f01da8)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x14600ec982804f98a542a04f07ecc1e2f1f207e8c2b16842d771908641078841efa07eaaa5d0864100754200401d508814f04eedc975290419f6064b16f76990864106b77c07ee5ef81ab7dc954390772950e413ac7b400eca540403add5017b00ec542804ac315358ec100698dbc4d46a0282b4418a707f072e01ce34310ec984806a610864107e901e205720a6077cc1eec7ba56316b075941f7c6f3232d65421906a550864167d066d83b2996016b522e530077e41db20eca74804a99dcc1faa3fa6fc7757370ec7548041aa7403b65d201067f1cdc03725dc10b87a30dde1ec0391e80aa5ef371d4c641003add0a010ec742804a84ea000c18797ae0714e10eb87280419ab06ee4894007e981df6076a44945dc5c41eba17806f7ed07ec4187b061e1fb81cf3073c41ce9072ec1fbb06607b91fc8191281a7e4603b6546010709540608c037255c17e106ca81dfadc542190418ab5e3066fc1a25067fc1f48073061c86a4187b074066f43b210a010a84328041a7f0eb842807aff262811a0c96fd5b0721354ec1077c40077b05b45b01f7c169077a85b83ec1cbf065690381bfc06c8818a4062841861074ddfe01c6a061c5f8c1cb164a963a056ec19ef29491fd91d5ee5ee01ce67e77f9073a01eb9061b41fbe07e98183f7e87e97fb06fd55f1fe97a03210ca011d7845fc032a1c01 0x1079ec2a9bfbb29842417f77b90688950a986c17f90c97428058bc2e9d0a0106ae4c9c03729441ecaf65b05fe419b9061d9dd401fd1ab1fe3e51fc0a80a90f50a7063f41ffc079e17a83f81ac1d3907d909381da7202550ca01060b01a3f7ea6b67e12fe0095315040148408100531020419a2a643109042ecef81dac527431a0401a41f73be1f6074a80150c80107f063d41d7f060cc3b41ff4079c17883d818c1a3c0798c1d3107cf0182a0768c6ec1fec98a765a05a06bf44fd4a06d4fd019fb00b8654041ab725d0e41065bc1ffd7e90799c194be5cf1df41adfe819f706785b073cd356a0eb98280401ef1f11f017e07b07a063c018255ae07fbc1e6b5bd0f1078f8f1ac56d54edc1d5082010075424041a21067c69950c641067f05ac4f559c2c002548541065bd90a8c2c1075fdbc81d0c4201a6531090447655368ec10ec9528041ee073a001c277ee00b8724041ae22e1829531a0401711e21e31e43ab06e06f06d0638dfe16841fe2078f96c03901e3100c6535042e90073cc1cfe07ca51b0e0ec951805b32629d0a8121ec81aa306884b89300eca6404193c00c975405dec2e1d46010759c1d50ca01a98543904f17c063b8ec65a0401b73a11ba073d41f2007ee01e3406db81f01962066f3729d0e41078bdfcd4d43b29d6017a57627e7005906d86c0df86dc18018b60739c1cf2) (cond (Nat.blt j 32) 0x100d8537041da107eb01d7f078941f34061e9eccbc8015084c1069dcde17c8286d067b41b3f07aedefc55794882f71d4864173d06c89ea56e08d51f0e1a6073e9db8ec8187a0818753b71a82400ec065884ea50a986c14b51d1e40428261075d03a81960078804e1eb818752ed069cd7b819e907addeec1d7c07e9d4fd906d075841dfe067ed4c0369d5201060e403694c8106acc1cb166c061f1fd0cdde90900282842523e075c439c193d077f44d5eac18722ea069c17ac19e607ad1ee01b380a0d02b1ca81d7707cb01a95c8b11dcdcde529d4a8172a16b7a20b94208048b46605f9907ce9d981c7e473061c92bc0239422075b88eda90390193a077e84c9ea0186f2e7069b57a019e307ac5ed41b35067a53e654219057dc1d73ca7e65b0769fd96c106ab19955d5df56b07c10a14c6814e4a75d61b0769d4c6415a1061c819a907ccc1836675061b41b6d079d802322312340759d78419bc0bd064cc4ac01d084c1078f06ac1d6e07de418670065417057bc029d0cc100a742504029d0dc1060a0029d5101060fffb2986417e707fcdfa1fc5df9fa418327ad00fcc8a86e41d3f22c0690b60b70b5064ac18605e90a0a81ea65f812c079e41a81d3c00a9853041dea0a084488e7782b7a85421907d95086410075421041a3a008754604fb1fe118421d082010a0b819ae06cb1dad509842c1 (cond (Nat.blt j 33) 0x10b7527310a042d401a3942da1b0725368ec1943da1b041caf0b263200286e2b7ec8fa6b041a250ec87580402a42a32a523212e0669018b96620a28c1eff6711a507bc838c980019509c1078c41dbd062cd326406eb018e00b106ac128cc62006ad81aa61f31f5652a31b042d85941a251ff078d9ea42e42e82f41e3800eb95404818ae44a803ae1d0152e07deff68c42410eb72080715368ec1072a8022a223b8eda6a042d01e79001a3febfdc5a04ac40460279239062a0488197823e0788828d78003725541068818a41eee7e1010f88909dce0a2120065d8287507bc598c5dc1ee423c078d81f650a1b45b839439839c9078b801d4c901062948d9dd96f419fe07bb1efc182b061f5dfc1b727a0009531404043b27322107ed05ac3f419730a1c81eee6601740e107b841daf07ee81e330a1a82803f83fc2c41a43883d43d8d0e30e4078ac1aba00975450453aa0085424048c853e5062b81a7800feda3041d71067b7f698424153f062881a74010d89bc9b83e0196e1660b4060f17f83841aed067ac043526e26d076843dc196d076a41fb4062881dfb23307a165061f43a150a0122d06dd403a1d50107946b0679828760e207b802f9ed5fd81873069c01871feca76904dc428310e35e27bc001d7d4317af00985450579801f542f268075ec3c419670a0f84fc2d83c803661441 0x428bc07a941833371062dd9cc1a6e07cf018b91671683421d482010065203042970060f84f41dff0a0a81fb20c018c4041063d018bc0a97bc225060a1fb42b402e04a926f077d4b885ac19e1077ed7d8a9c6e41bcd13f0ed95480403654dc100da9320402a50c410a2f01f386aa1be07cac1be00a2d01e7d060ac18f236a06bc0da418af66b069981f34062c44fc5805060e01df90a0916f01bb80a3984dd9ec18b30818ef0b24310a29028c182f2220a2062fc2901875063d82c01be243962a00af49a81df0166066f01df65f10a2ec1f376a91bd07ca81bbf0a2cc1e7c1b4060a818f136906bbcda018ae66a069941f33062c04d81ded062da50e986c10a20b4310805ed01bed060801e404a12ba077b458c19b90a2c01e791b10609c18ee36606bb0d9418ab667069881f30062b4183406ed01a680a3881d8fb41df50a0801df307ea001d50981076a975219041e01b7806dd818be5ec6e52a95f57fd62c4f00a2062df69d486411f9075b5f8509418ed075063a10a87ec1f002b52af2ad26347d2b62b41ad13f066d428b407cc1a886d848c1df107ff128c1816f920fb0628c1afa0fa7f76653b75bf128fa642190590a8c6c1078f41afa06d981b60068f01da2230176064811e43ae1d601079981eb872100b764604b0feb75806dfb6528167a07ab41fac161650ca81063ac2e148201))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x46c01a260a4941fa16f322717407dd028ff284c81c9ab9f803b54ca0100d5322040354c901074e85843e41b6806d9803b695010a588036948c10a3885c45c8025d50c1b75d62b061d694ac10b201394bf01e312ab2fe2c0250c8810ed93280403724dc100dc53104bac02e611812272c68819f8064b5ad803594c41078a01e330a0f83b81eb70a3b87bc18653a40ef0bf0f017106ed9fc41b2a0eda6580402e1510100c7533042f4e801f6906bfc193206d9c18e6063a018f6063bc1b6f06498186b0f3065b01bab0f7012ecbc8a84bd01e2717d067cc28f207db9b807d01f61078bc283a064a1ac4ae41eb30a3a87ac28402a544c1781860060ccdfc0150854116b06c900255044137c67e063881a7907d9c18e4172173148009543104b84250c82010094314041e87f01bac7e71710b4064ad4c418ef063fc007880bb45d819ec078a0283307ab0790183a06484de41aff67a069d57ac1f633780ad07ab81fb95270e800dca530550a982c1060c01ba306281be002e82ea277077f45cc19e90a3a01f646b61ea07cdc1bec0a3801ea91e1077541837063f8dd81afc375062ed9dc1a7207d8018bd6a712815490394025d0881062fc182e0e50eb9428041ae80639c1a3a7e10097512041fe50b2012b4b989ccb941df916f067941dff5fa063e818c6f41cd137206be028e407d81ac87981f33 0x107f064f0196500d8cd941ea00a2ac1979722065d84e419660a4ac18fc6b1071a402f152b079dc7b41a6307c8c8ec5062c419783f006dd9bc41aec120477079f466786be0a5881fbe73026407ec56071981c41e7f0a2a828327c1d22066852c8189b88035d4cc1065e403694cc100da75105b859dc183a061ac49818a613d0ff065c802ed360081b47a41a3f0a4f81fba72c26007eb4293623716b0ab6c3705f44d4297007480297f1ae1af1b00a3b81843c83b81ef70f301498bb0cfd106c1e8068f8293d07ee5cac8fc1e7a0a2945ac1e3f245a82ab1b54ca81687a04cc1cfe0a5f403654cc12b51ac1ad0a3ade009543005fd401d50dc100b9756041b2800d7531041abf0638f29b5cec1013f8b901e6a3371e0068d858c1e370640799c1e720a1f4bf01ef6065ac8b818a43e312f1b40f806da41af10776e406c0f106afc03614cc107eb18d0282207bce616986c113306fb5d8818ea0b98418041879066b8021084412eb0fd427751a60b050a81cf8065bc28f40769109ed3694e810659ddc4ca14428100cbc6e01a2e0658c898c8060ceec49c1f6406ba402e5518106da81afe12c07bac007980ae93d0cb4bf86d81a2c139101e2d06d9da4524d4548904e01e30f54ca81075804841cee0a3a8192500b8746041aab07ba003292b74f132a5ce3c03654c41009853304e00dc53604e1fe) (cond (Nat.blt j 37) 0x100a7533041975062b818e76ea98ca54a06631d528117247762f4b500dc4dc0dcc1ea61fc069c81eae0a2e419a73828bf06bf419b706e941f3226a06381c807bc28e74bc07f8019ad070d419642c1fe9073fd9c428ef730078a46062942066918b819747b3064a819ab072ac1c776b04ee6bf6e76be00dbcdc81ea51fb069c41ead0a2e09a419a61ee07cc418bf078a0506290d0a2f81afc066d81ba46ff0a5e85a828e64bb07efc19ac070d01963281c780779040eca538051d47c0aa0196a1f60659c7d6e7b29e814b106384036c36f1f8069b81eaa0a2d419a32828bb06be419b306e841f2e266062f1bf029771670a38d2e01fbc066a41c31065807184d44001ea136e1f7069b41ea92428f600ca9420418662af27b33e00da4db070a3807d41a6b07a9c28b20a2e01af64b507ee419a6070b8193d101c722630659b69d086411f0065851c4036836736a079f450a2f87cc1a6907a9428b00a2d81af44b307edc19a4070b0193b974c63b041f7807684197d066b41b7b07efc1cf57260a584980036a1d417b07727b16a2766076e01961076d819a0064f8197e0659a63294e81062e05a4292d00d90bccd987bc1a650a5901fe0732065e9c8c1e7f07c94293c23d26607ecc1cc1bd8071a0867a1c18b33f21bf06de01c0fc5bcc1fba064dc1aee064e43077f0aa04b0196062208494193f (cond (Nat.blt j 38) 0x402c28fe00b681ead00c41cbc02cecddc80315ece0668402cd071d40292579064b00251074f40215dcdd401c1ee800607ba4014287b0040a68800c19bf003571086d80081aa80040a1f001ce95ac001c28a8008079f401c28b40060a2d401428b60040a2dc00c2a25006210304037b37e56507ac49d489c1a7d1aa066c81eb90a39190a49828ea481b2807fd19f019e2066e01bb0065ac19ad101e7e0a1a81f3b66d06a13d98ca75a0419276f917517b06cdc2c81bb92458818e2428510a04cd01ac037a37856237b07ab960a3ec8901a7a07ad828e10a39c1b254e407fa019b5065a019aa066941ca32721e8066bc19bf06eb41ff107ca069c46f733b57a066881be1064946a01887c41b7f0a695285b903063b06a848a63150a811f200de0de4dd95808881a78066b41f2607ad028bf5028e506c8c19b30659823391a60a68d3881fe6066a01ca15782701e6066f41bab6f506efc7bc28f90668c19a006047f6f006cec7c4053f07aac8841a7707acc28be4c28e406c881fa70658d3841fe5066b019bc06ea81fee063c81d240a480c07cdc28660a5b89bc18e57250a6806066d539819ae0818712a6062f5bb16c058818a2136066a45d0af04f4007aa88801a7607ac828bd066ad20a38c1b21066ec1ba907cd89b818e47240a5fd3801fe41419b4071d4af8296d07fb419b6065f51f41977 0x400c20600036400c1d800d40031018c01190030620035800c1b80087d000c1941bc406606b06929550806a073f110a7a15f4190f69d328ca81001c0906b2ce003081a3806decf38a1cd06b501c867400818c075e241b1506f201e653d3067581801a43ae086016a118188b3c1cf60b842180400b70aa7b5002c41f41e82cc2ac1f1ee0007507106e068d8007506dd40071070d000ac073d400770ab632002ac1d8193e002a81b94bc00a906d068ac00a20aa066fc00710a9066cc00670a0065d8007f071063f8007036e0019dd4e982c1002981eef001c42948614c2810028d9a40073067543760b0400a0071521760b04007207bec06828e600189e5f9001ec1b9de8007ca81968001a1ca803a2069bc007c9dda0040ce8007c9488405ddb40681aba001f22063d007021d086010156bb0018002ea5c410126290030085210040116b5e0b2007065681a2400606307388020190c067d001c19428f000629afc01cf7670061419fc0063de0649c01cd068a401cc08d58a71741d9c019306fb4019d0a3c8018ee419e8))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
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
