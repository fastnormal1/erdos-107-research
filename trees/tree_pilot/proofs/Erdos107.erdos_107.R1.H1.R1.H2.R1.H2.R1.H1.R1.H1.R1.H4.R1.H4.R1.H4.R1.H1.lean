import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,true)],[(308,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x402c03725941003d403ae5941003cc036e5941003c41bc032e5941003340094003b41ac032e58c1003ac02ea59c1003a402ea58810039c02ea580100500ba8620405c032618410150e100b98610401c03add94100500db765040440325d84100f0b900b97610403402a5d94100b00a97630402402a5d841001f002a1d8c1001e802a1d841001e01ec0261d941001d81e40261d8c100000017c100edc5304010032e554100000023c100cb95304006f009875704007f00b965504007d00b96530407402dd94010000000fc100a98420400640098747040062009874504006700d754404006500b754404006300b754004006100a75440407c029d500101d00975440406c025d508101900975400405c021d5101015000002f0401d9518101d00b96370406c02e58d4101900b9633040000000f04021d8d4100000007c100987250401801d50981004007542404000000df0401d508810018002d0c80101e00943200407001d0c80101a0054320040000006f0402e5854101900942130405c0250844101500742130404c01d0844101100642130403c015084c100d005421104028018c8541008006321104018014c854100418010c854100248000000cf0400003bc1004321004038024c40c100c006310504028018c40c1008006310104018014c40c1004005310104000000bf0400c841c1 0x10b975480402250a975480402230d875480402210b875480401ff0a875480401ea0a765480401af0ba98280401ad0a984280401f70d754280401f50b754280401f30a754280401f109754280401ef08754280401ba07654280401b8076532804022a0db43280402280a8432804022608743280401e308754180401ae07654180401ac07653180402230db43180402210da43180401ff0ba43180401fd0d943180401fb0b943180401f90a943180401f70d843180401f50b843180401f30a843180401f10d743180401ef0b743180401ed0a743180401eb09743180401e908743180401e716d07643180401e517f075431804016a07652180401680d765080401660a7650804017709754080401620765308040173075420804013e07651080400f300fedc50400f100fedc104007400fedb50400ed00edca50400eb00edca304006e00edba504006c00edb9704006a00edb950400e800fcb950400e600ecb950400e400ecb910400e200dcb910400e000cba960400be00cba940400bc00cba910400e500da9840400e300ca9840400e100ca9820400bf00ca9800400bd00ba9840400b000cb9750400ae00cb9730400fc00b98710400fa00a98710400a300edc670400a100edc630401003b6d9c100000027c100edb630404403b2d94100f00dcb6104034032e984100f00ec9650403403b258c1) (cond (Nat.blt j 3) 0x403a0ed6320904037efc6320904037cec6320904037adc63209040378270cb63209040376ea63209040374ca632090402b3edca109040236edba1090402afedc6109040232edb6109040262ecb61090403302aecb961090402accb9510904023ccb65109040374fec31090403722a1edc3109040370fea310904036eeda310904036ceca310904036adca3109040368cba3109040366ec93109040364278cb93109040362fa93109040360fe6310904033eed6310904033cfc6310904033aec63109040338dc631090403361fccb63109040334ea63109040332ca63109040330ba6310904032e2e4b96310904032cfe5310904032afd53109040328fc53109040326ec53109040324cb53109040322ea53109040320ca531090402fec9531090402fcb9531090402faa9531090402f8b7531090402f697531090402f4f6531090402f2e6531090402f0c6531090402eea6531090402bce6421090402bac6421090402b8a6421090402b6c5421090402b4a5421090402b265421090402afe6321090402ade5321090401fb0fea9880401f90fda9880401f70eda9880401f50fca9880401f30eca9880401f10dca9880401ef0eba9880401ed0dba9880401eb0ea98480401e90da98480401e70ba98480402310dc754804022f0db754804022d0ca754804022b0ba75480402290d97548040227 (cond (Nat.blt j 4) 0x100bbf6a550e4100bb72a550e4100baf2e150e4100ba6ea150e4100b9f26150e4100b97f9950e4100b8ff1950e4100b87b1950e4100afcde32d950e4100af7e9950e4100aefa9950e4100ae729950e4100add182e5950e41010f8ef32e594a4100ed7b729864100db8ecfb7258641010e0cdbb6e58641010d8ed3b2e5864100fff2e1d864100eafb7194641010c0ebb2e59464100e9fb718c64100eab2e5c864100cebb2d88641010a0e9b2e58864100e932e548641010fbb2d08641010f0e832e508641010eae9d08641010e3b1908641010d8cb32d908641010d329908641010cbf9508641010c3f1508641010bbb1508641010b32d508641010aba9508641010a3295086410109b2550864101093d95086410108b99508641010835950864100ffb1950864100ff29950864100afbfb6d824100cdfb729824100aebb6e9824100bb8ccfb725824100ee0adbb6e5824100ed8cd3b2e5824100bf0acbb6dd824100ca0cc32e5d824100ca7b729424100ab3b6e9424100aabb6d9424100ea8ca32e59424100c87b728c24100a93b6e8c24100bf7b718c24100a83b6d8c24100e80bfb2e58c24100bf32e54c24100ab32d94c241007c72550c241007bf9950c241007b71950c241007ae9950c24100dc8bc32e58824100ea3fb0c824100e98b9fb70c824100e90bab2e4c824100e8bf98c8241 0x404a4edba8690404ec4a2fedb7690404fbedca76904047eedba7690404f44f7edc97690404f247aedb97690404f04f8fcb97690404ee4f6ecb97690404ecfea97690404eaeda97690404e8fca97690404e6eca97690404e4cba976904053746aedb8769040535ecb8769040533eda8769040531cba876904052f5324e2cb987690404bbfedca5904043eedba95904043cedba85904043afedb6590404b3edca659040436edba65904046afec9659040534432edb96590405324b0fcb96590405304aeecb96590404a7fedca3904042afedb6390404a3edca639040426edba63904043afec9639040524feb9639040522420edb963904052047efcb96390404fe47cecb963904043c3faedb8639040470478cb976390404e3cb876390403f4edba53904046dedc95390403f0edb953904046efcb953904046cecb953904046acb97539040463edc65390403f8ecb65390404e6464cb9653904043dedca43904043bedc94390403beedb943904043cecb943904043acb9743904032ffec643904032d431edc643904032b3b4edb6439040329fea64390400d098026190c100c952c10bb2e590e4100c97fb150e4100c8d097b7150e4100c84ea3b6d50e4100bffb2d50e4100bf7b6950e4100bef2e950e4100be7b6550e4100bdff2550e4100bd7b2550e4100bccfeb2e550e4100bc7aa550e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101bd90add468101bcccadd468101bc90ae4c68101bc10ad4c68101bbea2d0c68101bb1d0a986c101ba950a986c101b9d4ca986c101b9a50a946c101b9190a8c6c101b8950a8c6c101b810aa5868101af90a9d468101af10a94c681019ba1ca586c101ae210a586c101ad9d0a586c101ad150a586c101ac5cca586c101ac210a546c101ab60ca546c1019821ca4c6c101aaa10a4c6c101aa1d0a4c6c101a990a5d468101a910a594681018da1e58c68101a810a58c681018ca1e54c681019f10a54c681019ee0a50c681019e5ca50c681019d90a1d4681019d10a194681019c90a1cc681019c10a14c681017d99b909d94681019b109d8c681019a909d4c681019a15098c6c10128d50e982c1019d24c6982c1019c94c6982c101981086982c1011e590e942c1019b18c6942c1018e9086942c1018e10868c2c1011cd50e582c1017a21ca582c10198a0c6582c101981cc6582c1018f94c6582c1018b1086582c1018e94c5d82c1018a1085d82c1016b90dd94281016b1888c9d94281016a98c8c5d9428101881085942c1017f4c85942c1017f10858c2c1018a94c5882c1018a14c5842c1017d90854c2c1012e3fb6ea641014c7fb729a41012d3fb6e9a41016d12cbfb6e5a41016c94c3fb2e5a41016c14b94a7b72e5a410149fb72a5a41012abb6ea5a41013a92a3fb6e1a4101487b72a1a41 (cond (Nat.blt j 7) 0x101daf71bb0ec101fc2e5bb0ec101996d53b0ec10198d953b0ec101faae5ba8ec1018fd953a8ec101b936e798ec101d8b2e798ec101cef71f98ec101afb6df98ec101cdf71b98ec101aeb6d798ec1018c755398ec1018bf15398ec1018b6d5398ec1018ad95398ec101ac36df94ec10189719394ec10189655358ec10188d536e4e810188553718e81017fd536d8e81017f553698e8101e91c8ae5b28ec101c82e5728ec101bfae5328ec1017d6d5328ec1017cd95328ec1017c6d5324ec101bdae5718ec101bd2e5318ec1017aed5318ec1017a695318ec10179e55318ec101bb2e5f14ec101db1baae5b14ec101ba2e5314ec1016f59e2d9314ec1016ee99314ec1016ed53298e81016e6152e8ec1016de952d8ec1016d552e98e81016ce55298ec1016c595290ec1016bd52a58e8101c921d658ec101c8a1d258ec1016a615258ec101bfa1d254ec101cb9ab2e5b14ac101aaae7290a8101aa2e7190a81009e5bda1e590a8101bd21e550a8101bca1e58ca8101ce1bc21e50ca8101ce58cb286c1019f2e4b186c101cdad0b186c101cd250b186c101cc9d0b186c101cc250b146c101bd19cae5b0c6c1019c2e570c6c101882d970c6c1019b2e530c6c101c9990b0c6c101c8d8cb0c6c101c8a90ad86c101c81d0ad86c101bf950ad86c101bf10ae9868101be90ae5468101be10ae14681 0x40061a1ffb6dfb1ac1001874d97ec6b040061cae5fb1ac1001870a97ec6b0400638ea1fb1ac100186cd97eb6b040063d1fcb6e7a9ac10018f2061c32e7a9ac10018307eedb8ea6b040060d9fb36dfa9ac101fab6fb29a81001860a97dc6b040062cea1f71ac100183ca97db6b040062bea1f6dac10018ad87dca6a040060d8183eb97ca6b040062a6e1f29ac101eebb6ff16c10018bab96fc5b0407b6edbf65b040060d32e7d96c100182ddcaec5b0407b0dbaec5b0407aedb7ec5b0407acdb6ec5b040062b2e5bb16c1001823dcae65b0407a6dbae65b0407ffdc9e65b0407a2db9e65b040060832e7996c101fe7723996c101df36e3996c101fd771f996c101de36df996c1001866987e65b0407efdc6e65b040772db6e65b040770dbeca5a04076edbec95a0402bfa8dcb5a0402bd87dcb5a0407e8b97cb5b040061a1f9ae5b2d6c10018667e4b96ca5b0407e2b97c65b040060c261f196c101efae72a568101ef2e729968101eeb2e7992c101ce36eb952c101cdb6fa6128101cd36fa9d28101ccb6fa5d28101cc36f99528100e869f65928100dfe1f65928101eaae5f152c101fe261f152c101e9ae729528101feeeb1d528101fe5e8ae71d528101fdee31d528101dfae719528101fcea6dd528101fc6a2dd528100dae1ea5928100da616a5928101f921e59528101db7727b0ec1)) (cond (Nat.blt j 9) 0x12e3729531a042e1c8601010d92899693911a9ed019652b4382ea152013818754b15ad0fdcb78042ea1ca010ba8748043eea1e010fda87804af0d807a8036a1541da8e65b048a94e17d9da02e950a010b7210806ebf71681b7c542a054b80064b10a51d4230d4b743d7a7064e0a9d294e0d1ed1cd0cdb25ebcf1615f1010a11d0b312d90f1e9819372a65a00fdcba8043f6e92010fdba88051bdeac7173ba8c65b06eb1952810fdc988042a150a015e912bbac954a04cd803ff46b0648803f72d010fdb988051e4026194c10a85620a86548046d42a1d0a010fa874804dd6a3f71a815760018a4edbfcab0400628b6ebb26c10018a0dbaea9b04043dedfb98a040061f36eba62c100187adbeca8a040061e36fb26281010d76bae62810018ff063bf73aa62810018fd061cb6faa6281001870dbeca7a040061bb6fb25e810018e7dcea97a040061ab6faa5e8100eeea372de8100187cec9fe6b040061eb727f9ac1001964db9fe6b0400658818e0cb9fe6b040061cb723f9ac1001871dc7fe6b040062936dff9ac1001925a87fe6b040060dbb6ff1ac1001936eb9fc6b040062b7b73e9ac1001866ec9fa6b040064c018aecb9fa6b040063e61ffb1a8100192c060ab6e7b5ac10018a3dcaec6b0400609b6ebb1ac100183a061ff727b1ac10019240608b6e7b1ac1001862060836e3b1ac1 (cond (Nat.blt j 10) 0x1066c9e6d2fc2d02d54fd394182f06780cbd8a41f899ccb41fc032a1c01062b0f803f721e01b7c854a04037215411bd5b167500e65450428dee828404ab4f7062c4d06b0a3065d98552cc19250aa0659168c2b82bd4e41b01e01972060d52b49b87c64b04c9818a6067a81c5782df25528100dc955055906c96b19c1b81ec2e3150a81331829531a041c02e084201217430a0404a34ef40d065a929450a60a74b75fb0640629424ce3b73c0060805ea97529049199a401d50801011fd3ac1dc196a3094a7063e41f92c41e028828d2cdff53ec180e2394a306285fc48ea9743907aa5d4e410b9742806e325d2813fb061c612594e81a97e65b05e8404784e41403f7290107a07b4f3191e41c11ec8c57bd81ee32a5e813aa0b874280404744e057406d062d01dc1e13c1ed12c090096540042a59520122c476061d02ea5d2012c025d0cc1749653a05717b6a50e417760ba942804eec046c4b85deb01941901937065b51f1f9818ac06f0700f84fa5e45b22f6a7996c1da7e65b043f69d20114dfe1ea552810ba954804186946b74a963a0404654b10680694f34797e3065d0b8c67fb0b854280481760fdb878040061a11892b81941983b96a001950d4131e85a062851f52f43f72e201358a1da1fd9fc2a1f196c187a965a06e1f196c10fdca88051810f82ea5ca01b7ca95a055cbb6a54e41 0x418a4566568062c01cc3fb2e2016b15b71f5469064008742605d0ea9728043aa5ce010ea9748045dc5d72faa5e8146a00974310519438c36dcca010db742804371d0a010dcb728057fc02dd0c4174ba93a0402e9c88131d3298e816fb4af0df8cbd72d398ec14207c05275b947172a631a0402e508812dc1018bdcbe654a053e3f994c241019912908c018b80b95428061f2a5681374006f57ed6c5f97fa98c2411dca58c6810ba64280421c842014e9006e15e860ac062fea653905effb2e98e4197a654a051e61ee99681062b00067e93d46cc03fa994152c061c9698025d8cc100b9742041dc372dd20146d46f06b85edffa984241975a63b065d6986c13ec46e06b8bf9944241cb7e65b04f88f80372cca010dcb428072f994e81cbea74a05fbba9fd96c10019e3060b93d06e01c58e94f15b003729941dcafe6b0402a584c12cfd513cf85d2994e810675a822eb8c654a0418ef061d7f99502413e01e6b8ca54a0404be52a0e107f0e217a0b6066a41ac1a139819380bd065dd3c16d870fec9880403b2a4417fa0f85b80fdb848041e4186e32992810654558018bc974a63b0404b85240b00668c19b90650624e60b14e8060c82ec2f14d15998c1ac01e4e4bc75a961a05d6a582811418b80a5071079b8ca74a042e1d42014280db8428053dc04b24fe5b20ab212d82a590a014c2a4197c)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x10db9748043725d2017b22e40097603055ec806684036d0901b4c973a06d3254e810db2108055bd5c6cb1cc6815343a2c75e63b04192700cb8cc19778016c5cad98d7dc193513d00b8742050a81b3352c4e406bc83814c01881ba40629839180e7542b57776017ec1ab45af07343abfb26810699403fa59415e7072066bc372e06010dcb828041d402e6088172463c0097613042dc90076310060a58c6815250a96318053c02a5cc6011ac0755ed677fea94390436a08601a8b942a044d986c0066956856e56ec192100fea95041b70060e9ff803990d412f364906bac2a5d0a010ad00b9540041b204f90ad3ce142d32fa5d281fe9753907a5fd96c14fa76006db81dc2b8077347306db5d46582c10ac46c0ad015dd7ddbc5dc419794ab129743960b07fa5d0e4117c0d87428052ca8e97b04a872a7996c1142a5574b953a054b51af2d798ec10dcb54804acd0ec1925015b9881ba1be819c1af406381b430a0428cc0ca8108042851a018fc0dcba88052872eba5ec11240ba742807b2ea5a411230159cccd79db8568403faa4c1065a019b80ca9748051e43dc21d0820100e653504506ba41e81e5c06060032dcd01077063c91e3d95082410fbea9f65b04000b7422050d947f6018f54f403fb2901064f81fc03b2a4c1062a43aa59201176174066b019a8062881a370db8748043721d201 0x45c837a75bd067c459a1f29968116317713900bdc19fd067c44d81bf662de652109044dba994c2410ca6528045cc063506fd1b9d3842c19b44ec2a084201138a8b972a047e43a43b00101a7c068d0032e1d417ad6e9182a96bdab41a02b6dd314ec14721227401bb0f75ad6e30800087631041ba6001ae1068b99c06ddb919c96a8d382bcf17a720406f8516c1bb19bc84c81ae54c4c1ae81a7b2a58e410fdb978041976dbfecaa04076e5aa1ec066f80066fc59d7ecc001a280eb00feca60403fb69010e80a563e077066901abb06ae41a6e0780760740fecb28043fb2d2010fecb78043fb2ea0160021d08810a22261ab008742407b25d0e416611a816b48b066d44f47062f451af1acec6530905b8bfaa58e415ef06ad04843725ca010fe03b2a596413c1cd0f006ebb74c63b0403194d410e71a700db974059c003a106aa1ce5cd46dc288c9c19a90e6575529062b6e3255281c74e63b0725798ec1cafec7a05d2a54e810ca7428040061b3faa5864106eec1990bc217a1ae56d0668406b42ee066c018be0040804fc52a06dd8186806ed0187e06eea46d8c28106ce8006bad589d981b690659802a5d101175066dc35635670f3174cba963904053f069e9706ecc187dc94e63b040325d0010fec7480421431d1d01a79060e8007d0f3066941bb3001ae306d841a28b97e65b0725f996c1) (cond (Nat.blt j 14) 0x4e841b3706d99c9c36e6120106eec182a06af8192c5e4774069c0fc819a07fa06988186872806ab01aaa06aa0726a5ed52c1243b6a5e010da964804ecba9659048edfcbaa041a792ca001aaa06a989910f8de81a3c3ec0618aa1ed52c106efc1ab3071e41bb4064956f41a69065e41aa187db64a069f6d928122a36d9281a84b53b043b6a1e01069cbb6bee6c1d8eb64a043fb61e01001a720da842804ac43fb69e0136c2a884db53a043b610a01001c3452117917b01b801b796740ea0eb06aa84f8186e7266f46ac1a20ef0ee067c97c87e45068b10b81a7606f27b226066c9cf00194c4c11f67cb66712c753960b044a021d4c6011c06704dc896e146a8067b8cb81aff23155ef1ed97c81a2617b5c500ba97106a5f196c10dcba780419b51761aa16c01ae01b7166c5ee06889ed1bf85e97a838838c3981c2b4f80e7061991604125122a87b65b049c82a1c86014e61e75fe062886378019a5ad42fc381bec38d5316c4d070a13d56ccc9dba41af822a381ab922f1fd285b4361c8601201a6a06ed908a1eea56817b37ad1723a1f71968116f73e4ba87b954a04dcde9c187d1ba1a2065cc19ada9c642a04a0ba9218048650c281001b6666106ac403b2e9416f25aa1f467816e5be1e57ba0b80b90b97318040372e1015a60dc871804bedaf47f8372e1e0112c1ee72eeca9439044dc19a3 (cond (Nat.blt j 15) 0x5a01da03061f19e01c2f070c5de0c836dff16c11ed77b3ff1320600ec0fb01be8fc1190c061a81ab2462062e01c2d06bf0506cd0fb8ca8c90e87db54a043b61ca01069916801cb1062b018a00631ae3c1ce1ea58a8101d89bd81af406be1dc8be8be403f714c13c186506ab500c1fa9f715281474062c1001cfddbd406a07090187306c9c197562d261773101aeb07b32bdaecb8a044a6e1314ec101cf10e803f29541068cddacbcc1c22db6fc5b04183e06a99db87eb6fc5b0503f14818a90eeba8c54b04406ed5288036e99410dba8780407357690ea7652ed0640f2068d438407346e87e876400db982043fb662011dd06fdc186606be819686202347b006bd818f806ab10c019e076606e84928bd96ec5b0436590a01466061e01a8f06917a06ae212a54e8184ba53a04a3e0701a2e7406e172d7e173d00db98404036ea00117573f06de83fae620100fecb40403fb14c1060f18e01bad0eb7428041bec7a506bac18ed06a8509419b574ba53a04ee01a2655bf1413d7ae10cda9ec5b076bae5e810eb20006de8311e841a7d3ff066b41837633062f41ae13ab28b30006de4032594c100fc655041b6006f95df81ae4063981a7a3fc066a81834630062e81abe06b80a5342bb00ba87504dfe9d2d4ec10da74280769fadac10feda8804e8fb5ff1ac174db53a043b5d0a0101bddeac1b27 0x4b5a422e0fd00b973404c3f15e353d01ea1cf04060981b22060068b818ac06bd018f67b83cd8018bc6b806589c89c901b68071bc1c71548b85a76dff96c106eed0ad2fd5f41a291be3d4e41c341284117b11f106a8c2d8032a5dc106a99276a1f200182306bfdd068ad5f568418b96b57b57b7064fc1c6c7657ad22b604a9c8c1bb765a0ae0e574db63a0419fc01e8dedc1ec18a906cfd3fec5219056e0193c6fa060801afc681a287b20706fe07119c80025908010db9428055e88903cc365cc6010db921804f916e0182801df5cc5fec1af77af5403f2d58100feb570419fd7af07306884187f06b9c18e97ab0db98280418ae6aa064d1bd1bd81b3a1c8804ed4b0ff92c95c06c60a5cc681070983e802a594c1a8b732a07fb2996411e03680a5a74c53b041a751e173901ca018a86a4070e5fc81b38064e96a0cbc1aee3019fa56c47206889e91ea01bc3e41ba636e241e82d36bb2de81067ac1dca2662e20bb0a2069cc192977f6b574ba63a04006fa1c9418a56a1070d9fbc1b35064dd694cb01aeb2419f756956d46f067fc192b06cc41c38070e9e85e8c1c403b19541070ad099091d3714e810db642804fb87d01ddbb01a43cd0801ba0edfcb7a041a6d0db9728041c82b369fb1ac10678c1be9d2d8ec12b90b207901da5ff5de5777d070c0406760206006144189d0686418b1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1064ec1841ba35270e20f8072c8192106ed41a236bb2ef0db983805af13a818202c5942c01b78a8db94a0436a0ca01205fcb8aea314ec1142d403b2a501b8ca94a07b294424167e01906dedfd41c6052f00dba95042bc07777e30639c1b2f07b064c5fcd706de4186106cf41a69396f440fd0b80ee072a018f706eac19f96b12e5084f029c1b6b18191fc45298c407e27767f2581b74061801b3c07a069a0d5bca7db94a043f81b7787db94a043e96e018e406cb0192e06dd13e01d4197a31cf84801a380eb0729418f406ea019f66ae4be064d9fd11148f828c3f04fec51090763b1528147006d981abe1c82280ed01dc5fc5106dcc18e106ca41d4192bb87c54b048e9fa9fb0183a06cd81a621d6d9d5b406dc13d01c4197621ce83f01a344ba00ca513058a59cf63b2528187ba94a041b61a84b63b0612a58e812210e600197009cd1f9818ba06c881b81924281b6a4ee06b6bc5f827001ed418697697e5062e41b2106d0648c906da53b41a81b6b060cc1b2f068ed6c4db4db003f715c1068e12c8192a0a9071ec025908812b70665ef51cdb6fe5b0436e1ca015ab063f61ee952816b626a0fb0fda87b64b047e42f81aaf4b97bb065941b2f2686f35ad6ef431122ca4d53b0515e601eb4182b06c9c1941a335a506bedef4196772524b0a419cb5cac1a7d0096322040258c9012c36e4ca01 (cond (Nat.blt j 18) 0x117a2f4a96dc3b05ca594681069d1ab00224769231062840060d81bee2d2d1f99d1617f000b6435048241dbb069a5beccdc3066d4616a06f841a05d0fe41894b84c63b041aa601e5a10db6548041be800b6535041bf5377076ec9a01a697610018e40638836a192010739036d8c201076d01a620db63180436a552014aa06d801c7137a7b600a95440402a5900100a954205ee500dc6548054a019a22221f5103b69920113e00da76104dcc1bbc0a33c4bc1a7812d03fb6a5a4113c134edaf65b05b86e7f1968100da5440436e90a01069c81b7eba4c63b04006bf8db0ef32a7d96c1021f6e56810db9548041b646e401eb498c4a44ac4c007b827e0751b71210ac002072b8ec00063e81874060a0182606d881b700ae065901a7c06a06eb01857c0a115812081ba2302fc4b449807f5072f097fd061cc1b6f0ad069ed7b41825063e41b610658c1a41ba952d0aa066bc185dcc4d41a6d0ea120072e8192906ef41a2b6e32f70609c80b9134edfcb8a0407f37a74f11dfd41aef072e9fec187106db42ac1a795eb0608c18f706cfc196106706e9d4ac2a019ad7ddc44cc1a6b06ea57bc3f81cb80649c1bbb068a5b853bc19650e106097f2a596413b006bc84848f04884901ae812900da9630449bfb65964106df003b6610184db63a044b407ed7a17fd061ac1b670a5069cd85e706e063c41b39 0x16ba7e0002d81d2200ca967057e0ca483ed7a40747a8465009742007f2a58e414f40ea842804427806e9d19538c5d82e9952011a9970c6c106afc00af060e0365952013e62eda8b654a041a5bd81b7806af06cb65bb0ec11700018a0060d10e0196806c801af806bd019b600c6313043a43a01bf6a7b1ac12e8073201b41df6ffb1a8106cec1ab71803b28d414f406be084b806df2a52d8ec1cba95390436a50a0177b018f18e83e5de80067dc19f9ba9c65b055f01b7606bc92ca12e98e810018743e20b106a06fe81c7407b57800dca95043725520117d077d81aa6738075f436e616016a3075cda84ef95cc1c2313c0dca878041d681c1ae406b8819a6072e6e7b196811bea7dc65a045946a06afaff19681daec98a0763ad52811a706fcc2d00061a84fc5d41a7e73036c6380eb0ab0aa1a41a7084b4281706ef000708403190d410da85480468cfe2a1318ec11fb06fbbb27d96c10acd8ec64a05abbfb1842410018627f63b007f601be86970694f02a813716d077981a767283640608819e646e4ee781b6c06ad18b98c02a54c2010a95318043841dea06ba9d46d82c173753f23922c0c1bf53ac176a8db54a041bea17c2c5f41ac07fd2e31fc1650f11660117ec0634ba08a1c19b64ea00183b0664b9166075881ab306a95dc5cbd6a4df8a06fc4ae852720638ce843c020688df8c0065)) (cond (Nat.blt j 20) 0x107feda9639041b6f7f9001c344b50e4060b81b7a728014942f80062b0036ea4010718c1c61070fdcd42a550a01067caa76d9681a95dc3b041a41ec1b3006ad8cf9da88f82a1c820100a8724048f45654c31b055058c2c15f0729410a046900063b85d60a550681729541a049b468485d8c281064d40063a83d4193c1f5581b347be009653207fb194e4106589aa9ad0193c06ab81b7a066c01a68061c18d90ac306da01b6006ce81a82e01b220b706d5604f406d9256e98e8152306f9dc0bc06a1ed56307085289bd5fec00f16343653a04291670b04a1532060141a460bb00edca1041b2900a953307fb294e4177f5ff0018e20ed0ac37c630071e10946c01cb606ee01be253c2f9065a85dcde82adf2b30018e10ec62f0ab32256306ef41c777d0906bc1902d81a7f2a54e410c6bd498365d0a010659c5d0ddc2a1f0c1af9011f07b81bbe06501cc59a9b654a05706ef13e00062ec3995ec3c002610c411e53f506de018c9e802e6158157f00db9800569803b194c1065fdec4025508817b8068d802e54d41069ec19296230fe6548041afe060f003fb19017a73b51c1cbd06ebc32a10a01072895b003728d41069b5200ca650041aec07a651a30b05c84c810a5442810018ad0b807490fc17edebc6e0fa040c1b2d06c941aff06ca41f5907c4e94b906eb6a56d8ec10a13c6c94a01be6467 (cond (Nat.blt j 21) 0x10af00ca31305ea25cb0c6c10a8529a8dc97a04ee89c2df1952810b03bb32472ba31a041c3206bc0196e0a40ad0019310639419e513c0668d3a53a08f01f41b7b060948981b296f36fd0669419a706bdc1be3069067e484c1d3923f12624a341ab167f0739ceb4306a3af2e64200b8eca9539041c302bc0019e3064bc19f706685bc41be106bd419a36fb23a07b06de41823441d3723d124181b271c82c1aaf062dc7f440da97280478d5e16c81c2056800eca6504e981c290640a306e941ba90a2067070b55a4013706780192c06bc819f4065f9bb81bbe06681be08dc1e01b7606080e074d08e8484306c904148062d01aac67a3ab3e61fa06990c98be46562063081d73568566070b01c280a10a206e900136066fc192b067cc197d6ed06ef41af1065fdbdc8d81dc1b757ff341d332391200095436041b220da93280402a50c41101aa8676062c0e9cf881a603222f50f87428054f5e3683780f01f50610a2081c235a907d06e8c007606b881b62078778079001925062e47e81c71071bdd8c1a21067fc5d436a1ca0126e36e0ab07091580f8c1a2600ca9650569c1bff1b806d9c1abf0668d9528c6c1654a30b0563bb219540a0418661a3738004a97065e4206a206800129578062981a7e66c461072d0df4557a23a08284406dc83a08f8cd46cc19a60088c1ce7701b7506dbc3ad4a40 0x436150a01101eb107ae02e5cca010739453f75eb63b069e41a6f438dbafe6b040076cf63b196812e5233006801975074bc1a3d7b326a1e50e01f6073841eb53002594d81078c819fe00fec65041a6962f0ba5328053e802950c4119d85cfdd8c36d50a013f4061d99881d2642afeca4390432e21f27a97a7070d418ad87ba64a041af6001cb7072e41b3d062950b01af50019f606f80c2ac063b88658c2817a51ee00196a068c819e0066f08fda081c6a446072d1ea0fa06e93880441e2764032d9441734066e819be06fe81a300c1eb706ae8187e06b881aa606fa01be006ef01bba069f82f43aa54a0113c06f5b10f4071ec1cfd06e667077e978cd849b4cd03a87f52d89ac0063e81cb07a40b10711e70f106f3b0075b8ac018c006594d5419b723a727731068b46881de095ba93a052c802a54c41066c4a072b41cab7a10d95428053a99886c87dc442157e065f819ec06edbfb18c2412d5298c2812a006388185de878c0064fc8b40329944100a654504032a5541070e0197206e801af822b6dfd9cd9ec65a041c019e53f5775706f8009c98187006af01bae66057606ed81d00064e459018ed2419ab22e2640a506e8c182d43b227077e419a96fb725066b419af06bfc1beb07295a9d1f19f44c90b418e13b80601ba06ebdaacedcfcc1833060dc48c1b73fec95390402a58cc13a8))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x107395a841b6d2e00648406701f11a82a1075e88940065dc37f73a257e5bd32d00a875304ba10b14b45b4b98ea40075dc1d6f222d7ec94a040361c8811c087ec65a0419c3a1d0a010ed851805cb6146817ee1e70fed728041d67d7ec65a041eaa0078819b706e069fc1ef707bb81d23074841cff7f51220e2074941ab300a9654050068c01ba477e00c654504031950c106ab01aae071c97d97d08908ed38c45312696385fc06ad8aad1cfaebf1ac1072c6a5ed96c13e90a5068e82f84d538d6f8cccae03858b80065957cc8857c41aad46b2fc2fe0f87218041c7462c2fa87db65a05794fe41a3d5bb06994ad44c84dc5072bf2ea50e41a9b642a04c8036a486010019ab563dbafc6b058f11a5906ab1ed18b01a2a06d980294c0c1063bc8654c2817e022b0019a7064ec1ee7073d41a6f0b20f27e530d381cef073c41cf379aa51217dc036e5541666b9dc65a041aa5068fc1a7b06dc52b81c61068c5aad347c5a34760dc9828041ca04b32eb0cfb94984bd3e93b13f83fb2a2015202fd43d07194bd8bd0bd40073b81a7e073b01eb92eca8b542a054f0bb0c89ed52c801ab066801934073a1a801cec069f01a680ab0eb7be146534073a97348848d44072804acfa8ba82b81f4badca58c281a8dc65a0418a406cf9db00065f41ce706995eec9c87b53d41ce567d23253500b985404026150c1 0x42dc1922063e0207ea0197417b101dac17f46a067d81d20067901ba8074b860019ff22a066cc1d3907ac81ebd0b6064841ca907e9c2b018fd6e132a06906dfc1ba1725071ec63e006ebdba41e336ff065cc2a5d4e01063da125d4e81076a5d9519c19f3073f419e1074af29d44241751a60b049d81ba1073dc022507bf01db0074d018fc07e8829c18f8074901cb00875328043078adbe72dd44241063c00066ac1eaa07decfc6a36e5e813e32fc47c2a50cbe8be4433e073db2e9842416b1062acbc002aa2a2071a0ecc00669cee8bd85f8cec0702072f8b4ac0019f11fc5a91392c3076309c818eb0a8063cc1f79070a5cfc1da7081caf10607ce91dc0067c07ec29c1f49c418ee13d070f96a04e0adb7f65b041d0a2e42fa063c41f770709418bd4f107dcdac41eaf1e84e377506ff51b418391ab1c01f9067b818e80a5063c01f7607099cf01da4531072b003f194c113713374b653a054c81d78a8db74a04f94bc59bc1b2363316eca6510904b842f45958641ce8007d09a818e3063ac1f7107085cdc1d7f6e93e33b652f46f072a47164073a5a941b712e4064940067a04c002e1d44106c009875105007d07a901ea606b881b66063f01b6006d881b686e607da99d1ab1a99aa1ac09ecf808d958c18ec3b353e4a507db81c7046c46406ff0688026144c1201c391a37b3266060bc2143) (cond (Nat.blt j 25) 0x48cffad94e41331072e9ac08b06900075d51e01ab9065d40069809ac1ba27ae077d81ae825e901dac068a0b9c02610841068a41a2b081db93ff06ae45e0fe0fd05881a35132001a3e067c89a41daa7a22ef06eb9eb01df406898b941a2a079c01fe6073989060e0f8c196e829651a041de34e31a2ba9c54b041ee306fd1298fc6a2dd0a8106b94ef086594281066e0af41874001aed2647a7077bc1ae10097426041a2007dd0abc1ca257a23f0ef0095316041d736bb079ac1d375b1067ec42e80c1dfb076c41fe1072ffb1944241065992894a4b881a602b1074c80068d419fd5ed6b906abc5b9494f841d31068a4067a670075905d80365d1011ae00975130419620d94208041a109d44281008e86074bdacdbac577dd9e654a05dc81de4076c05e0032995c106ad652e94e8167216e072e81d3c065801aa40002ea5dc1074a9ab81e3e06ea8196006e91ca81fae07c981d3a076f99c01c7e7f8076b0407499b903766062f80068a45c5bbc5c8be1ba57841cc1af13ea219b5bcc1e3d6ad245cc1efd074f41db907ae072aa76976d064fc1ba307eb41c7d7f7076bc1dab76f1ff074a419ed0c1d256e3dca610905d9018bc011a8a88ece9d318ec11e4ec7f65b051c41871d9ec74a0400688c19b716b6e916c2f26e300db9760765f996c1074d41eb06eb6d9dc03a994c107a9dbc01bb032b (cond (Nat.blt j 26) 0x1069800069fcaa820a09c3075fddfd80e906ffc50699cdb5c8dae5aec1d7b1fa069c42d98f4197936e067001a7e081d7e77e5c3a01bfe135101a6636c722077e019a006a0666b836d075e98f01a70001a7d77d5839c1bfd069948b44d002614cc118197e066a9a2fd740069ec1a633a6076bc02ea5c8177a4c41310e407fc5a849532a041bf900b9745056640069dc1e312a2068fce881ead069bc1fff1c1a6d076adddc1d355eb5b20a9653805f901e22078b002a1d10106bf41a734ac0da974804da819a4072b1ffc651090436d94e011f567e378001a71068941e2b27c07fe41a3937c4bb081da5771074bd7956b1efc1dfd0789c7c01af9072a52a019a1001a70068901a3c4254ba0708819e407fe019c1a3862862737b33e068e81ea220a07e9c19a023a06ed01ca80065103042f81d7f073077ededc7b8032dd4c107706fa01966dc7f65b041a4bb83073848ac183b062e41df3077bea771d28106907588cecdf00069ac1a33339068d5ac4833a0eda74804de8007d94dd402e5d54176206ee82c800699c19fb068ccff12c5e068bcbb81e7907d9c1dfb0097422049b4b9c1f240b0073c0da4da831c03fb18c1065ec1d31072dc1833424065a4b3e6001ef307a80be9af81d3a009b81a63067ddaacce81e7f7b1077e41aeb068accc41a2d076f45a9abc6f43068e5af52b41d391e2373 0x1060b18810079a88b4fe97e4b2e500ba953041aff081b3739ce418eb077dc02e706dc12069c01abc5fe388acfe01dfc079a17dc92e306bf81c680fa8428055060a41e2798c654a04427b28025d4dc10639cff01a27077cc1df106985b8c1ab143a5bb5ad4e34e482b731a053981d2c074993060f01de200b881b6b069ad7e4af81c63077dd7c81d71075cc1a277e984b953a041e325b800b8422059fd6815992d11a89c402bf28b060885ac02e5d44100975330431a0081d6e77277c4ac53847f00fd419e562766c001d6e06ca819e472c66b001b630698c62ba4f97fd079957c6a2e5d281a8b954a048b17cc1f6b16606ca47991880081f6f002076f4006aa81a7223a2c1fa82b11613c65019ac066e0cac206806b001aa9068f4f141a7f4f3069c48e4a07e9cac0580e4c19b73305b80e43ed0a007e941e3d076e41df107aec19bf075d41d2142a360a8b632a0402a10901741ca77efb75c63b04006a941a39069b4607e8cab01ded2350e02c1f3437363d076957cc1a6914dd03070841f429c0372dd81325076b01d802ae241f320768c1a67076c41a6b101fa12aa13a72708197d06694197b0a0ac2a42e81c2b1fe001aa2069a8dc01da208dc4c8c1a9f9801dc941a2d63f075f41a73001aa02ab069a0db81eb27a0643a81c207ee078d840c2828081accc419b0065e81d2806842536f526))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x1077cc1cf11c806194be1ee5cd5ead0bf2994c2412ab2a32b017f26d078a0006eeccc81f8187507af41e7f0a1e01e7366929d9c3b1952013bb52032d4f366c1bd4bd2206e10779003194cc10689dcec4c1a88e996fc1aad077b719484241073b3f194c241fec5309069ed94a812f0b9ec54a04369c860172b3fc42500ca41ab2075078e81ae26ab00dcba605a061ace06f0dca8480424387d781bd96fdadd3a4032607207ed0186907ac52c53a13d41b3d5bd068b41d6f09a4bb00c90c941c41bc1c01aae061a12c139c64f40709819e01c8079c8286b852961b041ca50688c40a2841a69851960b054d41a207fa6700dc9848055cdbd56fc18297b57bd079cd3d8197d5e2001b41aaa4ac4e300b9744053bc1c21066ec02e610010dcb848041b350688418ee1718ec10648036e14a01078a41ae900bec19c1981e2c06ad0d060f81ea6079a02861633cba960904d2b2e9d0e41752961b041fe70dba54804667eba7c65b04bb0029d490100a74200419a9067ed4981d3d0a1c6e9718ec1066a802f2781e23cba763907b2e9da4162800ba976072ea586414b442906a9c1831079e41e2f0c21fc0768528d1f158419f7074dc1a6b46667e42306b859ccde0500bb5907a998a0286c5fb0ad067c805c01d94c01063b8f1f94a0077e81df617753e074d01abe2e5463670dbfec9a04006dc8ba41dfe (cond (Nat.blt j 29) 0x15350065301041a6b077dc1e2d078a41e272f8074b41dbd2e8060bdfec1e6d1aaba6d63b045ec5cc00e2376062e41f216a46b10655b7073ddeedf141abb0789c1e25532060ac187da7e654a056b97c1785d883f6d0a015bedbfea7a04037206bec1cf30614af71be5aa8706ae440798ea71952816ae00a9422041afd366001bf806be02ecdbc18b207be99f5aa9ed01eb0101aec4e225a901b3c4fa666658e1ae5a9da981afa635073a8a5f6953a60b0418230b9531804006fd42e0db01ef906bd5a91b5ad5a9f1952816797b051006e8818ae6a006ce13d99898d1ad4ce41ef66a64f75da897e9281af428e4076e81db4075b802990d4100a653504029950010ca654804606bc98b41ce20ca9548041da900a95350418b8a95e63b041a7372b931a05cc17816f8898006facd881aeb451fc1eaf0a2a19e99e41e330dca548049a95c63b0694b186c172a531a05a841b01aeb0dba5280400ca97280402a5c88106b943729ca0100ce0187b07b8d9cd9917ac1dff5e9001be00a333718187a66c101ee26656724e30d9bc1e7866e4ec265077a93941da007bd92ec1ab446d077f979998d2bc206db81b9791af1a981ae400288f80cc9aa0788006ef81b2a0a133510187807b819b41e7666c76c76a15699b88efd490cc402ea1dc14f666f1e03ff4e022356a0779c5068adcfda98ea978c1ab1 0x403ae95010da5428041c78001a2f952c31b0419f22d48c03e0641d311ff66900e9652041caa5bc0a3a4192c064c1007e98a2627b0ecafe9b0403fb2941077b257b192817f100ec95204032a5481077b419ff0689ced036e54a01952a31b0419e90075212053e4034f0749c7d41f710728403ad94016a167b141caa26e7fe7fc7fa62800ecb5204036e5501060b88e4fe0196e067901d64642a30b0403b1281d2200e9650047bc03ae548107de98e01c66071e99ede88037255810dc54280419a27a607b981eec4fdb7ca65a0403a994814f8534077e81be6069f000c1c7b00207ce1bc803a80f40a0d83cdb801dc1eab074315a95dc1bbf7ed63f06abc1df1077dc506ac598e9d718ec15ec00a9742043729d20106cc003a40f00a0c83bc856657306eed8ec1aab0a3f5fa41aa90700736bc0a4845903372781da7101a2b141b316bd4e0079d4266122766a670001c2c0ef0a0c4e8c3b81b2c1c1aa806f0a48058d595aec1c95c81bba63a06aa828fc37107699fa3a994424170032984c1068a036e9d20106cb5ae52f01e716b76e32f0073f6546982c106ac0183406298182e067e01ef0b4ca53a058f80070981fe506c983a4df41a41fac06c4ba063801f286b46ab6b25be5295285e36b806da99d019c032d94c1062d4da999402d950815b6194c4ddcfc489d0a5942811fc069c50a54c281)) (cond (Nat.blt j 31) 0x41f3c0722606aa06207bc81ce43dbcdfd152a407d801cf0063e1bb81cbca7dc95a054c81ffd0cbedea41a2700ffc1e01ca806fd05a41d7023e6a8073a932a207cf81cee063d9bb01cba07006007bc01ce235bc5fc829296fd6f807ad8c12a37256817a70689428fc079cc1c35078f54d13a214a4c6c10738848803fc07506e941d6d07cedda01ce7409fc8eddd8400dcba20569403f6e90131fbca801a000703f9072075a81f38765773341ce823807cd019449002ea1c01081989f8a1019403f7070161075a08d9a801ce22c9e81f360739818ee6e4072c81a1807ba01cba15ba5fa81c2e7ec067f9cf9cf6e372568100584fd41c7e06e0759828ff6f36ee07ab01d484201201d2f07ccdd802864072fc1948cd9f5507b941cb700ea95205b95f989d81ce2063a9b801cae0dc95280428fe7200a2d419b7066c41e3b078bd4a58c68106ae81c28522423ba8c64b052c00068072e9f981d60070a81ca0067c36bf2d68130006606f884dc1901c763ed074f88b19d81f2c0a3dc193a78282b4818224dde953e8301dfc3666ba072d9ddaa36d96810d3bdce36bfb268176500184fa818c283606efdffdddcb07aeccd8acc1937074ec28f46c8a59ccf0a0a10481f293e5241df956b07afc282257400eb652041ffc072d003fb594107c8e9f6e56814f9641fb2071f9333fba9ec6b04036a5581 (cond (Nat.blt j 32) 0x41baa079901e66079801e3a0da7208041a67316e0032e1541b8ca95a041a2d06fccbba9ed50a815a4ba8c63b045063ddf8c1cf9068b403729581064b02e7fb2a5a41067976ffb168100036e9581521073d21e950a81001be827e07df8987b542a0568419bb0688c0372d581d8ecb5a042c01be367e066f4372e960167a068d190797b5dafec5a0407a000fdb84055069b61ed4ca810789819b4066d803f6d5010fd54280400ad17e06ef41c6b068edde818ef061a41d2377907dcc192b2b0061e49cdaf763f99681060a1ba4ad8182677a07be9c81e801cf2073b95a5a995d850a5f59d41d6206f81067221a7ad010c82a41fe10a1f82ac28c1da306a07e073f41f7107db41f6b2710a1941ac290399aec1ffd0095431041ce807207c88df41cf4074a1f0a7723060901941d202b4064a1bf81cecb7dc95a061f7256814158513c5060919b8fdb7a05ded5c403f6e1815636a006ee8a0a5dc1d3c7b252a1ed8ac17a6001c202ae07bf09a81f6a7b80792b11419c1a42071996a96d56b17c41f20005d01efb26907da41a317b30cec0bf0032a1541068f819f0077f800a106ec4aac1cf719dcd99c9ed5dce941afb079c41e77067b41a230752a666a07bf4006ec0c99d8f6a7f9ac100fda8405dfc3f61ca01a87b95b061ea50a816612fc6640679c1bc042107a07816b0d90a0d01cec681d72 0x120707c8c1f210f5ba9fc6b043d8eba5a0579c0edfba5a07b6bf1ac1241a6800bcc488ce81ff34af069e41a630792178c7002a230063205042a2d2f112033807fc52b41ea907ad41a77ba9c63b041aec07687a932a056fc02e4c941edfcb5a041a3b0ed54280400a0ec4941c3507b07f9dfb0bac5801f01fe5065ac1feb078b41ce3063c418e1074941da1075ed600db8700435ef7f873f0a96ea1b6301c386ed3dbf81d60081b000a0e41c33070dcba41fe907907f95fa8036a1c010a76e8341d3e00a5422051f8398d074a5cc41be513c078181e3d069c46d91ff6bb2568116afec943905cd41bed21a430a06eb250a813401ef00ba973041c2f1c5a4b85cac1fe10a7e55258c2815b60ccb029bd00afdca41fbf07dd578c1cb1069f40070b002ea50c187dba5a0436e9ca0172a941a041d3072a06fc886950281bac642a0436e88601003c07841c20071b01981901cae069f9ef419322f3062b01d662b6720077e01bb4062f01bfc07eb81fb60a68dab41a7c28da41d0ab80361c9015b84bb0742b377c7e36b50d82108059d19d60ad4c68100ba822059da0a94c68107aec1ee107ad46801a6f067bf5fae96815b42f7feba9690419f3d8feb5a0401b806fdc29ba07295d069d5ed019296cba81bf357d00ed8550552ac1210098537041ded06eb436a0c6010628018b007e99eadbd01aa0)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x401ef07bb401ee07ce002bf0a08401eb0a08801ea0a08c01e90a09001e90a0c40073e1eb800758d8e800758818fa001cf5063880073d1aa00073cdae00073c84bc0073c4372e9201001cef269001cee7fe00ac1ccc0077b19980073add840073a9ef802ac5ea001ce87ff00aa8186c001de6060d802a80b974180400738c8cc0073880372e901001ce000dcb86040074a97fc0074a57dc0072f0a94027e00eb97404027c0af00297b47b009e003261441001d21469009d402a61441009d09b0027300a975104052500a865404027000b97460400a5b803258cc1009ac8f4026a0097535040268261005d1ac404fb37d0028a900954350400a29c02550cc10028a50e6001cea6f5013d002594881005ac019508c1005a00194c8c10059989400a8f5c005941afd0a7e0cac282b4e77220db9508044cddd028a60a7d402e1d5410f3301fbf62d06b076b402a540c177d3710a3a81fba07ee01e72076f81dbc138642a10b041fa3b87ca5b0418f0079e81ee807b983d01abe872ba1b04d8801c8408114192c079d9ce254b286c10d87108049d01a78063ab63b2568106ecc1f295f13c18e70028ff0a3e428f27aefeca309041a7506bd4d06be4032710007fe47a402e9d5413fc075c90d43ec3e40226ba9ca6b05a841af007ae01eb40a88c1ae2337fcba96905bf0be41ff94b507b0b906acc29f4 (cond (Nat.blt j 35) 0x1010b4292d1635e92362a20f90abe06f41bff1828030abb01fa7078a41e270a0b41d657786f31fb07885bf41a836a14a0107ad11a44b0b22d06cd81ffc010ac292b1bb2a00f7161101f87a819660da87180429e43240a3239471117982b37064070801cbc46707f901be4229227dafe65a055896f0282d07efdbe4e1ac0a1001bfa42823746f00db952042d04ac3f41fc36e1c6012c753f223225079f0406006ff01cb8065c0192d00c63230402ea154117d07ec01ba052a0a2d82dc283606f8019f60a2e9a950b44a8042322c0f10a48d6fc2c01e02aee0ab881f7d7aa0a08c1d3b0a2e47c4180ba41ea91d18028b3765532065ddbcd19363ae5681652c31b041b2b07fc4042022f4671429205bc2290ad0750abac1efc0a0a803b18d41072c42abe07de5e981fff074dc28b51ed70b96e17192c143b0828ae76052d07fb81df2065c87fdbb83f8006dcdcf41ff5177227002f01ba2585d4192300ca0eec02343e9008cdcf003247b1008c4c9018e000c8cedc03213ab00c81e8c02ff0639402fea97d65b0402fc6ed00bee5f29968100895bb405ad063e4022506be402f6975c63b0402f40619002f206ebc02f12a400bc4abc02ef1a9007f41caf00bb4a8402ed7b4007e41cfa007e5509842c1007d81cf9007d81e68007d41e69007d01e6a007cc1ee9007c81eea007c41eeb007c01eec 0x14f94ad57f72c070f01b72070a1cd81ffa265065068ab6bfad68100357c071d01cf6070e9b7d4a5d957064ac1a3a77b06c060a03904c40081f400a1e01fbc078f81e3a1290a01364af0acb429621f226b5fe342a730e7077635075e9b8c8c0c066b11fc625cc81841e3806db003fae9010fea8780437ab078d02830a8ec95a049800078d890a9bd8c4287407c0a4f81cdafc4c87b88066a2ea3996c11244aa47a5f911cb5c078cc3fae9e0106d9829382370abec283c3d3bc1ce42f4065dc2ec18a616e9f0cac107adc1fe52320028700780a4e8506f1214a7078c8406690d7270a9ad8b5aec2e418a4078d1c83b6bf26c1ba8c95b041eb2001e2f0e40abd828370a1b41d42b2207ec420bc075bc8941d0bf41f350a4cc3f92908c81e31078cc2af806ce41ebd31ac1ca81e255fa187001e2e0a1b01d029360fd4a35f223f0ac8438c4a870d3c829f428021d48014e873863b2fb1f426006fb42a028317bc23f739005078b0286a0720a4c03ed2848bc29345f00abfc3882af30a0d01fae0abd428e07275fa0788bfb658e415fb6a6070941f31075ae176d92812200ed8528041b800a1981b829300f747d124078a0197a0c21029ba6fd0a3987bdedc28c00f647c0789c286506d065e6a36e568146b0a4b97a88dc18780abe42ed385cc58d1a847b48e4d0a106cf9ed5cc81eae2380a2d82822)) (cond (Nat.blt j 37) 0x1076b88e01b24ca8e65b072e3996c10feca78043f5df028b3070fca904073fe1ee50a81228076b01ef63c1b30a7c542a0419be07b22b0a29c1be5008c94d43567481b2e10187d0a2980060502b37060901eff0f45498019f20719c5a43e9c077a4a0a1c445340fa872805595e849849901b2ca8fe65a041afb07efda941d7d0769507019663c3fc1c257b616c4e60618c1bbd0a28c0741de61c286e0729003b2cd81401efb0f0448f059c3d980f40ad8c1c73073dc2837072b41c3700eb6340403b18d0127a0a9bd2fc282d0e006f9c1af7083cc7fc1c2106c9d3768001fd3847d4036e558106c8c407eec6d450172c2b2e7fb07bd83acc237067a41c3e1601620f14c3bc2b81af4288f01b2407ee01a6c07ac01b7e075d81d7e00ec637041bf74be1f24ad06ed470acf47ec3bc307cdc1cf10a72108040075f6086582c1b8c942a0436e08601019dddcae1f256c1064dc3c1e9c6f8007bb4388322e1148800ac073b82ba80a0e000ac8dfc02b250a5b41874073b42bc283700b0ac89fbc2b3507ba82fc38c394021d4901071848a8580282573800da874042ba6070902834073a81ce4269322daecb5a046907901be900ec9350401460abf5fa81ee512f0e000ba851042e41ee207b801bf007f981f740a2b029f80a7d829664a31f67b122506b8819b7070b030a0d81a01a3c658889d5ccc19a1 (cond (Nat.blt j 38) 0x10739000829e11330a7b42be80ff0afec28ab0fd077064c44ac3c04b44a44b02b790a8b41d42b3552e17a06cdc1b3906c941b7d1a606d844fd684db428f347f0619029211b30e74a506c8d8ec50a1dc287518757f004c09c0006cedb94a0f30addc29eb0a6fc2a2b0af984a83f449c4c4f0a3b428f3064bea16d8ec172b1850acc94ac5dc1b3406cd81b221a306cf84f0da91f018610a3f86c03903a9d0a0106bfd8dc03aa5d010a1c82870a9ec65a055e400a6e83e04942b726773e407ff01ab00a7f1eb0dd428e410dec00ed0a6e43dc2bf312b0e406bbc1a6906bac1ffb06cbc287f07e94f8c1ceb0a7ec02a109817ef081d7c7b2065c0ed05ecfa58ec1a78076f029781380a2f01bf23b7002bf5076f43dcee01d75065bc00750a6997f402a1d58156800a872205ed41c78067c43b69ca010ba2ae063f4ef5ee41ff50fe0a7d4ee419e1076e44bced000710702c4944a44ec1caa072981ca80aedc3f43c03e84903ec286cba85219042beb008752604287a0e4074a97dc2bb10aebdb1ad1360a8741804029d09010a87108042b31a7b954a041d280ac882b204f906c881b2406bc01fb40758828ec10036a14c14e407ddc1c2f5f867706bb429ed77fed8f65b05dfc0776667066a57b000671210630fb1310acf85c85c01f26060ac189c267067e57bc1c6e6c87f307fb01f6c07b901da6 0x10e306d6ea00b9544042b330aae8286e079c81b2206be82a660a3c950a4d82932066fea5358ec100a95400520b0dc182437f0085320047b0582a5758ec10db8328041e2b068ac6062a81d3b062e06901abb4380a4ac29e70718402e1cc41077a019be067d8699094183da8b752a045e018c3079fc1e730a7a5d6a58e8100fb9ae8fc81d7b0038018c2b310db8548046f42b6c00874200419b810036ea1417b700ba8470469818000bc1341707a97b90c2bab06888029d4cc1079a8facf9c016e063f4029d08817b4079d0fb12f4706981ac4193606ae01a650a3f8187501a0ad6b60aa9c03b6a441066ac29f813606bb82922078f8283a0b0c829e607a9858058c2bb00a9902c36166077f81884e018f20a8e90885ade91ed019f8374067f018753c1b78074d85ec90afb05f018fa7b206b00a7320065d318ec1079c036e8ca01daec97a041a3abac753a06eb254e8106ac01b706640a3d8192fdbfec7a04186b0111630a9f83f04b82c2a138061cc306f92eb65d2812c1a3500f12c0b0a028b81390a8909069901e3c0fb07588187f06d8818a3a4c953a0429ff0dca428043d772bfa6c100b0a2d05e43f6dd20106494036dd1010a698186b0a7e840c1a3e078d83d41d3c061e402e9088106cec5a8187c00ca19f4ec81d3c006061a01abba4b953a06eb25d2810a7dc3c0eed1d58df6bb1d281))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1063a42972004b04ac2b8e0a8f41d31101e3706af81d33141feb1200e6069d01be90dfb85a81ab413607f8c8cc6d06cc6e81fe936c12a06d8c580df0183a06aa16d36bae568136306cc0293c128071e000ac12a07ae41bbd074b41aa90022c32320e3079c029b01330a2b1fada002b7a0a7fd80049c2a4f1ac0a4c86a428f01b71b9242a3806fa88902bb30addc707b881ae407ad81bba06b801abe33206a8552a58a8100ba5420419f91be0afb01de20ba842805d942aa500b85460418bd067c01be06b6dcaf65b041a6b06295aa82f400a30c2b301ea7e300ba853041aa81bb1b80b00a301400a8751045cc5d06c8e0a7d509c21b0079950ada8089ce841a62062f02a69003f45cc5c86c429f44320dba848042bbe076e4036ea081074801e261031a717a1ae42867d2a26ea068fd09c19715ec066b21ff196813bf0a58d0a8053a0669000f70f816e16d1ac261064f088c1fb70ec5625761c6edbd4da168036ec67212d060a4680bdc183c2bfd8fc65a0419a6072f82960003d43d95d1fcc03b6a1017a9074b0bd8ae028f00b0c4282e265a5db94a0498c03b695010a3a09a41af6072980079e49a5fbc00730aaf0036ea5c1079fc1a6e068c7b6a58641eda9609041a330ba9538041dae078d099000ec1e90ade02be50a8e42a2d0a7ec3842a790b0d05dc5ac5fc1ebb13c0b19c28f7169168 (cond (Nat.blt j 41) 0x106ca429a7066b861640058438c5802b60635075e01a47b42a72070e82a3c1e00b2f0296c077f818740b29c6f47a9cb48d81bf606ff01aeb0dc842804546700b8544041baa06de01b260ab8029b00a6a819ab84ca63a05bc0581b9aa1398ec106894292e002f84ec1907a02a6d070d41bf106b982b63107d42b3b630075d460a8cc2b370a8dc6ec2cb70a59c1df91e91e572806fe45068d41aa50a6bc76bf0aaecd082a2f736061b56f829a70c00bd1ba0b2d81bec52b068a01de6002f02a350621b90b2d42965077dc1bf7068cc2b6100ba872047c879ae32996810a6adc902b330a8bc2b3700da872058ac1d701e30a9a01c3006fb01ae106a8026ba0aad8781cc419710c1868062e9ad9ba9bb1dd41d78002e06d42cb11bf53906da41ebb0778429a10619c1a236fa542ab50a8a41970a94c63b0418b86b46e86ea773075d800b6134133182b330a8bdc1b30b2bc293f077c418670b1e86c429a31bd1e07200a8842ba40acc489d1bdad80372a4c100ca953052d88a41beb06edc7b47a87981839063d82d5dc81d6b075a44a418e00aac5abc69e1f6a528100d854405abdae018616bf5b20a49c012f0b122c0aeed10a9801d34202b7f1c1e3a1f40afd045c6ec6b8f0b2a82afa07ba81ebe07ca81ae60a4e81aad33a85a963a05b981deb0618479c2e14c60176e06fa82aae069d818e75ad 0x10a9cc00c2a7a0a71fe0b3e829aa078f1dadd581a780a9d82b7a84ba93a043002b60069ac017b0fe0a9dc2907ec2cf70a69c1e39268741a750bd0adec18af0a7adda0b1829e100eb6320403fad94122f0829eb6fd741bad0698829e55ff0a9b5cb17bc19b4002848981be0b9ea65a05dd800f90a991d8c1fc8902070a818610a9c871f60b3c829a2078d0c1400f8070a418600a88429fb07aa40294c4c14b76310a3d029ac071c82a686f8ca6da3b0400f5070981ec7c82cee220187068a4557606e988d41dfe0a6f819297bb0aaf801710a9b402610cc10791f00b3b0297c078b81a6a0b21fe73d22a00db872041ab964192a0a78db6f3003c41c220771ee0b3a87f08881a255720a3b81dfa07a81edc19e5068810f10bc1ce4001d82cb41ed0b3a429791eb221165062a419ff43b06ed41ba50738c29bf0a6e5bc47a028ed06cf41e7f0a9bd0b93808c0016d0ef075c95f81e78070b819ea004a94e63b050a829ee6ea0799001690ec0a9947a42ce50a5d41e271f31f607ce41bb506cc41c270a9e429bb068f86e419b600ea95504ba87e65b041ab54ecdcfea8a0428b20aba01b26064ac806684eb41a7e282a3a068bc1bf80a6b21f295281c84e63b043fb21e010058c2b6a0ad882a3e06b1e20b2f8296e0788018761ec72f0da874804a075a47ec2ae909ba01a65063f07e42ae3068ec1b37)) (cond (Nat.blt j 43) 0x56ac1ba206ea019f3068941b82aac21d3294e81071a401390aab81c6a0bf236060f41a38062a41bea0a4d81ee80a8881eea065b52909e41d2c477004e09d49ec1a2f071b41e3f228230072ec2aa907b842b290719c29330b4d41ee943a43b078c49e801370ad882f48d02a260aa89e84ac01af70b4c09888f82bf3072c88a01a38060edecc9cc1f3c42c0aad81ba0101a21069c4193b06e901e2e00fec95041aa72781feb4ca63a042afa004d160a9ec8854d81976062b41a30a74e63b0773fa9e81006b82dddec1b41983c08f09a03078002ca722d0b4a48edfd81a64078e56c401ac12f3c2b2c07e0aaa02d48b02d280a6e01e6a77906b06406a982aa42362392667f4781af60659c1cc1de60aa81e9c19e7062f8193062f7600a7e1d89fac1e41dee72c002aa10b42bd23923522b06fcc5194109adea89f41970072a4187d0a7fc28ed00eca630418310a9f02b387a52018bc004b01c3d0b22bb2372297760a9dc8d8ea65a041bf000eba630403b698c100fea6004e2657a4277065a81ca3061dc29f90a39c03f298c1060ac1b3a0acc818b687da64a0401c4941ba00a9f88882cfe0a6b81e60681a7c0a9c09f81ae52b422f0a7d01a3b0a9b07c84a9b5270a7b828e06280a3b81967061f81a21102b307eba87c64b048ed7dc1a6f066f32bf996810a9c00104895c81a2313d069a019ba (cond (Nat.blt j 44) 0x106edd5b019e90b6901f6c2a55672e206dd01a78073881be607a889ccba419f7072ea13254e81067e82b770749c9b81ee1dcfe98a0439001a46944d0221784070e42a6d072e429a50accc2b310b2b01bf30708c1ff116b0a99c58d2e0193d0a8531804c915cd49c1f660ac88b881d7c56100c2d806ac5ff89b09a02b310022c19770036802a14901003309e0008b2780030a89401c2a680060b5cc02c2b7a00d1ea00c2a800b27d00a27200927e0080b4dc0202bef00b1ee0fa8548040247b002a151010071ea06d880187a41b750051e877a0041e70ca854804008af801e50b70af90a94a0a2906e86e420b4bcbe81dfc0f42a87e2069d019290078c91b86621b90a28cbb42d8a902ab10af8c30a2a41de30a9bc2ab70a8d40298c4c10f21f80a7f81c2c4337e0061dcea99ac1da0007845902a311c6d81b2a071fd9806dc28a10b42a287da95a04036a5501420076ec9e840609cefc18740649763ee968100dba91041a2232842e3a50a89d9981da5004fc21b12e62e80af27d0aaa82bbc1f71f20a5801f24004f86ec2b82aa90aadc391ea09a08ec9949bc2d370a79c1e790a90aedc2ab30aac41c6f07a782b3b0ad4c2a21442a2d38f0ada41a32069b48182066801af70c89c1a780aa940068e0306fd82a2600ad41af52250aa8c5069fc013b2b80acd02aa62b406bec9f818b4068d81aac 0x400830a00740a40609400828c1cc1d41d81dc31dff800860c2881c81d01d41d9406f7eb00307d0a6bc00c79c1cfe0020b3e40081b8186100f38a441b462611e4581e81c0906f06c07fa41c79073e42aad066a47e0becbe8036e9c010fdba7804182406fb2eb215281065cc1c3606ce01cfa7eb0aa90481fc83ef6ffb228100230183500307000a84220400c1841ef70031bb073e80182cfd0077402dd49010061c7a401ca1e70062fa00706806fbc025d06ec4021c1fc0070b5bc0182d70006701d260051ae073bc015006787a852a0400d007b90008e1ff00a063752227060591786a4e0ab00a87200470a6a41cbd141e2b073a402a1d541073f81be23ac1bb0aeb81e2c))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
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
