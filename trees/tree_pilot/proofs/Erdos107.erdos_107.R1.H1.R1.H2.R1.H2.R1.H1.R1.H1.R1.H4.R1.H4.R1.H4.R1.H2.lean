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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003d41bc032e5941003cc1b4032e58c1003c402ea59c1003bc02ea5881003b402ea580100500ba8620400c02ea18010070e700b98610401402a618410050e300b97610400e407500987650400e207300987630405c032e554101500cb95304006d009875704006b009875504006900987530400b300b96570400b100b96550400af00b965304060035d950100000027c100edb45040000008f04032e514101900987470405c0261d1410028402e59141001fc02e590c100700976400400e200975440400e000875400400be000002f0401d9518101300a9832040180261cdc10040098735040000001f040261ccc1001b8021d8cc1002c001d50d81002b801d50d01002b001d50c810000000fc100a98220400a700754260400a500754240400a300754140400a1007541204007e007431504007c007431304007a007431104007800643150400760064313040074005431304007200543110400670074215040065006421104006300542150400610054211040000006f0402e580c100000003c100876030404c0150c0410130054201040480190404101000541010406001cc40c1016006310304050018c4041012005310304040014c404100e40010c41410021002cd004310304000000cf04010841c100600321070401000c840810000002fc1003210004000000ef04000037c1 0x40270272964310904026e270f54310904026c26ee54310904026a26cc54310904026826ab543109040266268a54310904026426695431090402622646543109040128cb62109040237fe42109040235fc42109040233ec42109040231cb4210904022fca4210904022de64210904022bc64210904022965421090401a90fea9880401a70fda9880401a50eda9880401a30eca9880401a10dca98804017f0dba98804017d0ba98480402230db75480402210b975480401ff0a975480401fd0a8754804013f0a765480401710ba983804016f0a984380401380a764380401f30d754380401f10b754380401ef0a754380401ed09754380401eb087543804012d076543804012b0765428040129076532804012607643280401e107543280401bf0b754180401bd0a754180401bb08754180400fd07654180400fb07653180400f907654080400f7076530804006200fedc504006000edca50400bd00edba50400bb00edba30400b900edb950400ba00ecb950400b800ecb930400b600ecb910400b400dcb910400b200cba960400b000cba910400f300da9840400f100ca9820400ef00ca9800400a800cb9750400e000a9871040000005f0403b718c101300ecb6504044032e990100f00cba610403c03f2594100d00ec9650402c03725941003ec03ae58c1003e4036e5941003dc036e58c1) (cond (Nat.blt j 3) 0x100dc4acb2e50824100dbcbaa61d0824100db7f990824100dafb190824100da48f32d90824100d9fa990824100d979950824100d8f1950824100d8699508241009f7b6d84241008c3b2d8424100c889f32e584241009eb2e544241008ab2d94424100cdbfb10424100cd07cbb710424100ccbf290424100cc37290424100cbb6e90424100cb09b32e50424100cab29d0424100ca2e5d0424100c9bf990424100c93f190424100c8bb190424100c807cb2d90424100bfba990424100bf32990424100be8b82e590424100be32950424100bdb9950424100bd31950424100bca9950424100beb2dcc424100be365cc424100bdb25cc424100bd2e5cc424100bc898a61cc424100bc3b18c424100bb86db2d8c424100bb3a98c424100ba8a9ae58c424100ba3b14c424100b9b2d4c424100b93294c424100b8b254c424100b82a54c424100afa614c424100af2dd4c424100aeb994c424100ae3194c424100ad8ae3f90c424100ad0adbf10c424100ac8ad3b10c424100ac0acb710c424100ab8ac3ad0c424100ab0abb2d0c424100aa8ab3a90c424100aa0aab290c424100a98aa3250c424100a90a9ae50c424100a88a92a50c424100a80a8aa10c4241009f8a82610c4241009f09fa5d0c4241009e89f3d90c4241009e09eb990c4241009d89e3190c4241009d09dad90c4241009c89d2990c4241 0x100d83fb72964100cfbb729d64100eefb6e9d64100ee7b6e5d64100ce3fb71964100ed7fb6d964100cd3b729964100ec7b6e99641010e0ebfb6e59641010d8ec3b2e5964100cb3fb72924100ea7fb6e924100ca3fb71924100e97fb6d924100c93b729924100e87b6e9924100cdbfb25924100cd0bfbb725924101090defb6e5924101088df3f2e5924101080debb2e5924100dd7fb6d524100dcfb6e9524100bcbb725524100dbfb6e5524100bbbb719524100dafb6d9524100bfbf2d9524100bf3b2d9524100fb8da32e59524100d8fb6e98a4100fa8d87b6e58a4100fa0d8bb2e58a4100bcb2d94ca4100cefb6e9864100f88ce7b6e5864100f80cebb2e5864100ce32e54864100ba32d94864100b9b2d8c864100ac3fb72824100cb7b6ea424100ab3fb71824100ca7fb6d824100aa3b729824100c97b6e9824100aebfb25824100ae0a8bb725824100ea0bffb6e5824100e98c83f2e5824100e90bfbb2e5824100af0be7b6e1824100b88beb2e5d824100e872e1d824100dff6a1d8241009cbb729424100bcb2e5d4241009bbb719424100bafb6d94241009fbb2d9424100dc0bab2e5942410099bb729024100b8fb6e9024100b87b6e5024100affb6d90241009cbb2d9024100d90afb2e59024100af32e550241009b32d95024100cf8ae32e588241009a32d94824100dcc8cbb7108241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1016c50a1d0681016e10e1cc681013ecc9d94681013e16ad09d90681013d8c9d90681016c4c9d50681015a138ae5b282c1016a96b10c7182c1016a0c6d50281016996a10c6a42c1015ea506982c1015e1506982c101681cc6982c1015f96810c6982c1015d5086982c1015c1906942c1015b9906902c1015d98c6902c1015a906a582810159e10a582c1013821c6582c101591d06582c101589506582c1015aa0c6582c1015a1cc6582c1015994c6582c1015915990c6582c1014ed086582c1014d906594281012ba1e588281014f0c6548281014e94f10c6182c1014e14e90c5d82c1014d94e10c5d42c1011ed4d0c5d94281011e14c8c5d90281011d885d90281014c4c9d50281014bd4b0c5d50281014b485d50281014a14a90c5942c1013fd085942c1014914c5902c1014894910c5882c1014814c5842c1013f94810c5842c1010bffb6ea64100ebbfb729a41010affb6e9a41012c90a7fb6e5a41012c10abfb2e5a41012b90a0e9bb72e5a4100e93b72a5a4101087b6ea5a4100f88ffffb6e1a4100dfbb72a1a4100fefb6ea1a4100f80fe7fb6dda4100fdfb6e9da4100f80ddbb725da4100ef8fcfb6e5da4100ef0fd3f2e5da4100ee8fcbb2e5da4100ee3b2a5da4100edb2ea5da41011d4fa7b6e1da41011cfb2e1da41011c72ea1da41011bd083b261da41011b4ff8f932e61da41 0x101887b6fd92c10188b2e7d92c1018ea61fd92c1017fb2e7d52c1017e76ebb12c1017df6dbb12c1019fae5bb12c1015d372b992c1017c76eb992c1015c3727992c1017b76e7992c1017bb2e7992c1017a76e3992c10189261f992c10159b72b952c101593727952c1017876e7952c10178b2e7952c1016f76f995281019916fae5b2d2c1016f2e5f292c1019816eae5b292c1016e2e57292c1016dae5f192c1017ba61f192c1016cae57192c10158ad97192c1016bae5f152c1018c96b2e5b152c1016aae7299281016a2e72952810169ae7195281016fa1e595281015ff6e398ec1015f76fa54e81015fae5718ec1018895f2e5b14ec1015eae5f10ec1016ca61f10ec1017f15dae5b10ec1015d2e5710ec101492d9710ec1015c2e7290e81015bae7190e81017d61dad4ec1016921e594e810168a1e590e81016821e550e81017a9592e5b10ac10158ae5710ac1013cad9710ac1014fae4f10ac1014f2e728ca81015d21d658ac1015ca1ce58ac1015c21e594a81015ba1e590a81015b21e550a81015aa1e58ca81015a21e54ca81012fad97106c1017da10ed86c1017ae50a986c1015821d6586c1014fa1ca586c10179610a586c10178dd0a586c1017aa10e546c1016fe10a546c1016f50a594681017910e5cc681014c21e58c681014ba1e54c681014b21e588681016f10e1d0681) (cond (Nat.blt j 7) 0x5b98be4cf4b30ffc026180c12b05f6278182ea10a01218fce842ea1ce010fda878046d76a3992c156e01b81b88bcccdc41463f93251cab4827737d00986430483322fc60c0a86438044bd5ac06bf2f033400fdcb4043f6e62013f4320009760304a9c2e5d0e012700783623760fdcba8043f6e8e010fdba78043f6ea2013280a87418045ad5dd7b6eb150e81ba7c65b04031951c137cec65409054fc1acaa468c3e1cc60101b97b6ff2ac101b8f6ebb26c100c87b7ee628101aff6eba62c101af76fb2a28101aef6fb2628100be76bae628101bfdadf6faa628101bf72faa628101acf6fb25e8101ac76faa5e8100aaea372de8101993727f9ac101cd36e7f9ac1019b36e3f9ac101ccea1ff9ac101a97b6ff1ac101a8fb6fe9ac1018e3727e9ac101cae1ffb1a8101ca61ff71a81019ef6ebb1ac101c899e76e7b1ac1018f99df6dfb1ac10198365fb1ac1018fae5fb1ac101be99c76e7a9ac101be19cb2e7a9ac101be61fb29a81018daa5f71ac101bd6a1f71ac1018caa5f6dac101bc6a1f6dac101bbe1f729a8101bb61f6e9a81018a998ae5f29ac101ba6e1f29ac1018ef6eb996c1018e76e7996c1018eb2e7996c1018d76e3996c1018cf6df996c1019ba61f996c1008ae1f72d681018c2e5f296c101ad18bae5b296c1018b2e5f196c10199261f196c101897b6ff12c101ab2e5bf12c1 0x41866951a60b05cae54681153f32f990e81cb5e64b04372cc6012e9009c8414620062d6b10643d4fd3ddca99068127073a642a0421c84201087321807d0c84241321540b07997d0ec16a6018e403fb290100eca93058fc9384a7fa9952413cea1bb83fb26201720621675272faa5e81fe6540906df2996813343f00b97318065e990e81017ed9d44cc1bc03729941422019b59cc03b194c1cb7e65b041ac3fb2e20100d94ea41dc1881e11ac3e4bcc1cdca0185436d6e354dd493673d8a42cc03fa99410fdb818043f6e0e010fdb87806e325c681b8c943a0449cc1753e152197a641a04033d3a164c06b06f0703b33e746338aec1882a590e010630ba8718056d57acaf45b40399514163eb7ca41a044ac36dc420101c98cdcded3181a41a90f4da41acbc41b0aeceb543391598c6ed6f42e1d0601a97e54b06e32a5e8100cccddc190cdd8bcf00fdca404cd0181bd4ce9ac03f7262016e20630643bb383f72de015e03e863a63452df2a56810c7bc7c56a6a57992c1016f58c5000b87320402e1cd010b8732804bc03f6dce01ea95409043e93e92a89b20e550a810b83218040325369599b5760cdd7e50acaccdecebc3f72e2015eaeda975904b20c9c2ea50e010ba9738076a7952c1da9e64b04aa56955e58ad8a46fc2e1cc60176e1f196c10a53b5021ea596810a96548058916a80))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4372ea2010ae4970ba97280400e14257dad5cbc1d5ec14bd0ec1f0ebc186e00b743405ca91b110ca7318045076cb7e64b072df90ec100fe645058f000bb3ff76f5293ad4bf6af729ecb8759040372e90100cba850402ea1c811203fd0ca94380403aa50c100eb947058f0372d0e01ecba9690419500667a14f436a6fcecba7590772bf9ac100dcba6050a528402e5c881068154c88919b16d15b0ac819dca5906810751bb1bf0ba5438041b0029500c107200867e6f879de51f0032991c100cba4104032d904187ba43a041b86e019038c2f59916b1591f72b641a041941b003e86786f26fc6ac13607507676473e6b4078777359a1988ef0029951411f90ae29a6cf4f117d137221375fea610904372e1e0187b943a043aa50e012e34dcee50a8187b942a05206932f643210905cae5068106601b886c01c41d92f0c3325beb7ca43a04801a801a41a9ce01b1cb9aa11f03aa596011292002a590c15244684642281ea43c37a0fecb78053e57e45fc1949ac036e5d010db87180436dcc6012e8b7ca63a04cc403b46646ba67806106272c6a23fe6a072a1226be2740db8738061eea568106806d4bc3e816806f06187ba65a05decba60907b2e992410dcb72804372dce0195a643a0402e9c88100b97320402e9cc813330d87318045f8c1760b95438042e54c2010b9532806552982c1 0x437260e01839642a04016053216b6fe169676734063b52e86e5ea81bc2c02bc53e8065c9d884a9ce590a810ba7318046891a3b2a5d24113376d0ae004f14b859dbe85942adcc1e982b0d812d82e5cca011760ba7328044cc1e41a1da82ad9804882b82e9c860100186947c1385a672c063952c86c418a53fc4201a54347a656236a42a53a52a56a0b5061cdec018e30f3062e10990901bc0372dc810ee06300cb870042d85945f4036e1c0100b8722043fb21e013373673390fed87804de9bc1bb85a4ff04f72e3992c12af2b3cb8e65b0402e10d010b8541807217992c1d85e64b04b0dcba780503c5b82ea54e01ea9f64b04fe43614c601853962b041d4c86010ab4503837214a01a85e64b0773faa281029ee50e81a7b842a0429cc86010a721080428c076b52732f4ef52f060e1dd41b32eba62c185a964a042ea0c6010ba8528060ea58a81852961b044d81d48420107b010e51bdba53dcc0ac0685630b03e33e77634f955c9436b56b31202732270760b33ea57192c1404f429d2063010dd584f853d5395b9dd85dac3f0bdcd3d100ecba504184297b2a55241ca9e65b058996d9ca550681739542a04ca02e42e8b321960b072a790ec10ba932804042e5384640a53b8061dcb4bc7b573876234eecb732905a9c3c8bb6df190e810e10a87318042cc021cc9015f0a87b65b0790c84241) (cond (Nat.blt j 11) 0x4035f9418e4673065a418635254ff5fb5e55bd4de00a96030402a584c100a962304ee12991f9dd1dc87dee1f192c10e01f91b70aab8da95a052882949282b02e82b42f04dc2f405397a5064f8021d0d0166c06588ed9fe069c4b5ff818eb060a0193b062e402ea1941062d100dba6580402e9950116112224ec5db5dad3953846e07919f598478c29060feca58043fb2a20149afc8886bd7d4afd1ec1f82e14c601a85c64b0428c2c42902cc4b82d00eca9609072a7992c14781e9014b44c15cd5ac7f1ed4ceca964904052b5a700a9652072e9952410ff1c02ea594176472437614e90e8ae1f10ec156d00a653504036e61016e712b3f301491eb914a6a65ec4b05bfc3e5aa58fddbdfcc788a9c5d477abdbfecaa047c55a13c0ec85c9ca97c43b045942e0b0ed164005e03d5db1f99fc17995a93c89c95e9100a964205ced8eda9403a9914137a3ae722342943944b0a16e1bd133604a8588beca6549049ec71600e90b4a97e43b05bd2997f92c1dcafe4b048ea5f290e810dc972804013d0ac7e3a65e43b0404b17617b547747143bea6540907b2990241126162123012b94f1cb8db818370a800ba643042957d428d1b404ac1687fa4ee56a53a73c7b07b60e6444804fc5985cd9f9c98db090dcba380429402e9cc410a200a8736041fc2a1cca0146e3ec13a065d82a0c86011ff765 0x107106d0700db8538044c44844c84886b005ae065ddad17d0de9b814e02a9ea8ff0fe841461fa068a018f96f676c1c1a01b08241b84844c0a131016b58a49b819287f9066c81d9b8419b7427769061cc1960066c003b299c12d1063517248b419756b25f23786be5360a87a83fa0a96308042a58c6010a96328041a237676f100c65350418819ae1710ec1853942b041983e44a0c85902c112801880995b7f0061a81937061901866061d019a77bc7ba5345306489dbb1ac09f1e332701806adcaa586810ef3d0444943d44983d868007ee0669c1ac19697b273e061898d8036ea5414a95e73fd7b722437b32f2a31a80ba8438046832a3992c136d1c07ea3fc173060f8d094f81c8fe9ed08b41bc8b007e906688199ac419a77390618c1930060f4183f061b419a000dcba104182634e3d03f84e67b47b246ea7192c11fe27387a943a04ca120dca8780468002a1c881ca8e65b0403b2a1414364838836dc8601b7c852a06df214e810f50e50f60e617001ef819776da98197c3f072e060e01925060c818340618819750feca7805f4dfef2ea59241cba9609072ea58641cba962904fa5e95e8c0319514137ca87c64b047b898c6dc36ea1e012f823e0dba72807257992c1ba8c65b045badf254e810a85438052b6e17192c10a85318042d42d85803983969f214a810db8528042b76ffb2281)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x59d419fc062fc18bd062ec18b91ee0fa00fecb4047f09bc3fb2ea010feb9880419650670ec2650617085b60ea062b857d5e032b62200f26b853c53e2b2165a97e65b04a9498ccb402ee7ea33a0ba65380405f2060f818b45f8062d818b806388ac4bb44b47f8ac8990cd18c829cb2ec061e9dd1ca9fb831be1a90f2eca9759049843c17e4b8002322344a023322f1a5062f0d019ac183b067c818b5062c55062fc18795e50a04b2ea1d6410feba8804b8836ea0a0100dba8406ea7b1ac1067c47d0aa81ff197992c1c65ec4b04b89da9c81f915aa0a5906814770a973180436e086010ff42f2290c6c48a08ac5e818b1c65e43b0400db972806e325ca81dbfec9a04bdb25f90ec117c7b7018e8182a0678418a40628040658c5c03ea1ce01154fea3fb1a8118ad8ad0027c0a9653804a845b002a1cc81007531205eb1eb8da0ac0ae836e9ce01001822061d86ac19251c2b0894187c065a418780629819bb63207f066c1dc90d0197d6ea7e6067801f99064c49dca0660a4196f02d562b40f100ba870048c59dd8f58d57ed6cd3fd3e53dd0c69f250e817ec7ea3a606d3acb8dc95a06eb7262810fc0fd1310a21331322691341af135018b5ff418711a60648003aa59c10a61ff0784c9c419b50796e4066e90a9db018760658c18720628019b30670d0b1fa15814f0d0656f86bc2a806a2a406c 0x42e50ca010087426058c0d848d8caf2f995281071063dc45e95b532b2f797a654a0418eefea65090402e4065901aaa061801934062b8196806af01ae01a72bc1c3ca6e54b048d19e4af0b30d2222af15e2ae001932062b928818aa062b0196606af832990e0115e97a9bd52c11468818e82ac2f06c7fcaadca594681001ab606ae850ca653807a9944241ea6520905550a9c02ba06ac81ab622b670fe6510907f994824173a652a0512a3001926062891d98069c820652fd47e4ba7385e4018f57069cc1a7d069c41935069ec1925062843fb15201060891d0187c06a88193806ab01ab06343e0b87c53b06e1f152c1532008731204cd021d0ca0100874240520db831804de1257b19482412c5067b9cbd99db856ecc902d42ea54a012b513300a965107b2a59641660062e80063e41875469061ccbd17c5ce594a81274432651b0550c84241b8c643a049c07f403b191417ae1f8428060a078c18b412c018aca8c1989ec025cc4815f82f90db9318044a17f418b16e3dcaf54b054e11f00627062f57c418ef061a4186b0648c1a7b7e35a17212ea4675e7062cc18373436e10e01230b8c654a05bc4ea5be55ec9e02e9d0e010f874380418ab365ec65109053b1ce5946810ba942804af32a7952c100ca97506a5f152c10fc7770b9741804bad7a806e35f3069982e1d0e01570017e41865) (cond (Nat.blt j 15) 0x1066dc1b25066ec1b3300cb875042e81872fec6509050a509d094365d06010db73280436e552014f0060918732951b042a81b63c6521090400bf080102002061c58bcafdebc2ed3d40065f018f84ec06ba8dccced4c13d18e9eb8066f78193d065ec18f5341ae906bcc87796e74b56ad5fd3764f32ac0dcb8280550622793a807a268a8b943a0436a0c6013e265aa8b742a060add06811e40a82108042800181ae206bb01ae06a45c1936066901aea065d018f0071061c939019a806bf01b203230b60720736a25a423e0743a70750764439c29daa01dcfb93882a0e843842ac1e01ab30de9b2ea5964163132c0018ee4e2829651a041e8394bb41ec1f01f4bb003b190c1060a89d03980068c99fd2064c4197f06b94196f063ac1b0186d4ef00976330418e800763120418615ff06bf5dfcda139462fc0af77167b1375fb297ac021d0c012d2e836e5ce0107e67f07f3787770e4067c325f952c10dc9738040068ad8f17e9de9380d8dfa0196806388197c06bd1d999c92899e899dde1f98dc17a979802ea5cc10dcb83804b2345385f436a2e5ce812b01bb0a9743806a2d952810a8743804980aa94f83ea10e012f2df952c13b283b742a0571ad571019d81a21632064f818b8064b00372e88163f60372e120126c2eb00b984205ce5a9d994f951d47e8d8d6f56bccd92cc9b17a402e50c81 (cond (Nat.blt j 16) 0x16f83fa66a6a03fb0096a30a77f3062959fc025d0c810d9743805c47356506b01a801820566067b81970068881b7a66c00973150418bd7e77e50097411043725d20106a061ec1935061b580ec432951b0406bd67b7fb5613e406d067e41b3f067a419670dcb5480418e857807c06de01868065914e0196806cc83a1d06013f55f30e806006e350ca586c115991ce5906810fd19efc78018b14802994041214e018a4feca509051bc06b606789fd14e81b2c0e30ed06ce8ef419f606db826e846a4620ff23832d797d0ca990b706d0ad06e501b132b00019e1064f41dce52f53779d465018f818ae732961b05ee4036e5d817006b1067c41b69061859bdfbcee1abc1a3132510ca0563b07b7b72ab2869d4bd4cc197fca6510905843a1806af66d7ed5335e73e93b6062bc19eb06ce419ef06d9dab41b7d337181a2f323a8ecb7a04c943aa10e016370f10e21b4060f6994842410760ba654804a95eac684197901aa8f07106c819a019b6064c8c00974300436bb5230db943805152a4384006a706dd41afd7e53ae066cc192d0f00697ad43b4334eb6373e0ee50a8124882a2dd0e8127fbac654a04237007b065a01f003a300a973205a98029d0c010dba438040061fcc9c1b6d63d7bd066ec1b29061f58a42d1e94c2e8b7c654a0436dd0e0100c6b863a7ba5205b60db84280419a70648c1929 0x13203a33213b17cce84a036a0ca01063c402a594c158c8838819f677c6418f46a04ea060f0076b068cc19b30a05a75a91aa0b50b776334e741ba106eac1b7f0699c1bbf061942bd0b8365952015aa00ed96504843f132133684f113acda9ec6b044893ed651090418b31c03719441067c0037295414ab4e307707201d901a2c066a02b82c1cf061d606de1457a1a306de81ba457c066b01a6006ee00259010106ed418ab444060f509968c898361d060143812b12c0674c1944d4a0773a52d5f83f0d060c818aea9b654a052fc19eb06e7fd07301d81bf02a82b1ce0036e60010fed9880500073215041a25066855d40259018117b009650405b853c41a293bc5b70096432044b47f4bb0488dbcbb4df4b0ab3260feda880418bdeda960906a2d90e810da943804bb32ea50241066fdfc42e990e01062f19a12c818240019fb065dd5ac1bbd08182d6b96bb5af26d37701bb81bbc0097434041af6068b41ba5067e4197b078061ed7e41975567068a41b7706e84fd15c47d07e909cdd6a36e5e8112118184183e0b60622e67ec1e2066e8072f6eb07b0689c1b6d067dc19754018f75a706dd41a2b06e8c2ac18eb6a906e9c1829061dcfc95bcf181a3f0db98480465f0063a19d018e612e2436e5d2011f0061e41bb7371064fc3f82d1ea8dc97a05e0da842805f9c2c419b52e11bd001ab57ec))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x13f90054323052ac484eb803fb194147752406c95eb01be80a406de419e41af06ac01c2876e0065101043dc18a9063dc6bc488d00653250490f1b7c653a0449049448cd9c3a861711a316b1402a5940100ca65306ea7196c11650058063640ea76d01da03e1e901b71066f069c6a03ec03a994c113e10c01d98186c6f4069c819ec5aa13a7bc46d4fa067d01aa606ff8ee42e5cad946810b916616912f0bb43a652a054c0cf8f8c384395da0186420f8807630f377f06db019b71a21a30f606ef41be77b95e7171069bc18696f1067a569c4dc5e8fa93dc03fa984147c46906ee819f0069f81bec06a881bf606febe99486411660b713852d00ba613050ca986c110cf0388ec82c8ef82cea2e552813380bb0bf762060f82ea552013bb01cf01bb606f80ec0e9e0adcc6810be4af0f3a9e654a043c10e4cd1cf82dc2ec07396e712c0e937606ec41b41a65067856d41a7506f8c1c2730f85ba43845b8de25f195281f65210907994842413a100b731207b3d9528157c4a63b600ec94504036d0d01b3c942a0436cc8601001a3b066dd6ac1a6b06ec41bb941af42a16c419690c1bfd0bc08186d5ed1643b7001bfc6f86fa5ee2ac3b601dc5cb41a39066d56a4e6bb0a6063a402590581066e16b02e82f1da124c1881ba40605a61af06da01a6c06f914832961b045006510505bd01a3c3ef5ea161 0x41c2d071901a627ba7b6067a81972064d8df0df44b509c4fceb419a2852941b0436a14a0185a943a06a16d8ec12ac3bc0018257e1321067d5ebc9dc36a14e01064a8e89a801a60068f81a3c85ba64a06a16d92c16345683b82c1aac76a2b4001b6131f069b41abf06b9c1c2426a066f46067df5fb1968187dc65a043fb5ce0100d873204006fbc1a680708401d90d81177066fddf402594c010ec65380436e54e01066a01920739541a0407f600db982042e036e60e01481a6006ac81bb106ae01bf713e1725765ac00b975507fb19524106688193253e560070884dd100d973204365cca011fb23977276c00d763705bbc19e5063e729950241063d83fb58e010db6538043ed94e011f80a9541805283b5950241063ac03fad9c1069c8bfaa3594e81435a97b64b042bb6a7996c10da97380407e312d06aac4bc1a237bb0a50a60b506fe434330d9731805ab86e5ec14b83a86e8376863801f85df44ac4b5ee428c2902cc1bf7070841bf506aa41a210688c1a2506af41c2f070d41bb90b15f706f0628dfcd4c54a5785cadc95291887b1bd52c13b91701ab1aa0641b34232c1cc0194c14176572d17997c643a046c8b9c4b56f20ae50681131a8b972a04dcaeb250e8111dec98436e8ca0132a941a04036f16f42900ca64304077206fb01bf67e85f61a0069f81878720067e16d85993f9a1a9) (cond (Nat.blt j 20) 0x106ad42a1be420749d3841af93b7001bf1060e02e81ae806d881f1e33106ad1be12c53f41bbc42e5f416413587da95a04031950c100cb65704032d51c1069e81a6e068a028c1b687780053215050a8806c86a5ed0ec1a95b43b0436a5ca0100953220490da9328052d419db92ea710ec1425427002b9232506aa1bb01a2077042306af01b360704a587db95a043a1cc601069901c7307913e5b4192c432ad6b8676069a81a7463697ba43a040729531a050de56d90e81067b80061a4d9429cbf81aa16e547306ad41b2f47513606ce46cd2b9ea4321090699710ec165ca43a056ebfb290241ecaf43b04029900c1321a40b04865902816e90db9218040060fdf071d41c7f071a41b7f06ea8cec4c81a6f23a06b12207d06aac1b2506fc81afd06c841b2f071881801857e69f719681d9ec65a043fb5ca013a34710feda780436550e0100d87220763b19681daec98a0436150e0148e9c806b815f046b2069c81a6e7e67e252e3b19281065f419610eb852804ed8e98edce9d0c4006be41be6070d81bfc064e58f419ab065941a392ae3a61cbce16e98e8185ba43a0419a75f9632a41b041a2c6e467e01fac1a7b06bd41be2070c818ab2af19aac1bf8064d58d419a7065841a312aa3a20c8a85b43b04f90b94afd3bc006bcc1be006bf453b0c43210904aa19ea1658ca8101f981af006ef41afa 0x16ae0db971804cd13e9823f064dfb1bf92c1fec6329041b634b54f90ac1150e763b25681953c42b05f8060d8710804b9c97750018aa72606cc81bb6065a81bb46f406bc019344320a087d531a053e5ccc2a54c60100953120402a595012e24ed770064a8025cc8410a9320805c64c828106dc421cc8201ba9c63b042a1c420147aa87b43b0400638819280ee1a5060072ac19f433d4336fa06c981ba800ed8550403b655414270d95318041c59001c35062f9cf81924701ca7067c0ce50bc1ca96f606c881ba61c1ba4064981928201bbe063e818f8064a9124ad8ecb5a04a0ed8708057060b14f718a81fec6209040070c018b9066fc1863063fd70728819eb33442a064f5afc1b2f07291bc41afd06e8402d9504106df8192000c9643054063cc19232836d4c601201fce141b28736b53c42b05e9fb7f2d68106c88f53db62a04000fc645059b7b7f1968124b0018af070e019336e706bcc1b75071e818eb87db65a041b76064a8026194c1066cc1837063ccb071d819bf3283fe00d865405ac81b22fc6532904aed8fc6b041afc0ed87180599d995de54f6d0a81953b42b043b54c601edfb95a0400629019aa060b818ea0db9858041c6c066d4bf8fd019276bb06b9c1b6b063fc1b690af071b859819594f10ac106bd81af466ed96ec4b04ab21f659681eb6fc4b04f9b63ad9681002edf332)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x116306a9838dfc0394bc80063cc1a3d76f06dec1bff3019b306ff418b306dd41bf373d065f419a106eb54341c237b137e16057d4e957b53a073908365065dc1be13e84a54eda73b42b053a8369cc60110333f16406ee769fb1ac10018ef76b06ddc1bfb065e419af40913c073801a39062bdeb53941bf937a53610d84197306ef4f913a539c032d944106698706ff95e15d9aa2a5b712c136c06984c89ed40068d9da01b7406fe05341bfc576066b1ea95d018ac56573a06ea1cd81ba6073ec1e4e073f41cff065e06844063e0197c5372c196806ee9ac132bb7f2ea8132006eccdaaa5f6d6c100192d068cdd941b7106fd4019500c1241bf8572066a1e995c018a8561065c802594c811340d9653805cd01ba273006e804d84d47b4bec025cc8c1ed97329042a2996d0ac123206deda9d4b9ea5eb5cee90a812fe068901878652a40b040063801a2a06289cf01b6806fb00259504106fa41b6106fc5cb41969073b818ad24dfd5a03e1dc5dd4dededd4982e1c86010d87218043a1c86010a87218042c41c92cddbc193b4b5509a72ea5524106ea0193e52a0b86720ba0bb0bd653a40b05e948654c2810bd001c72073b818fb0688418a572506dcdc841b71073a01b2d073f0196107906ce401d90d010738c1a2c073a41911b41d8c8601374065f54c9902c1653a42b051a1f2ecec65329041b6a 0x1067dc1815f81b25061dc1da50654fe7a5067841aa1066ed406494a47618032a59416fc07088ee772bf12c1069d41aed06dcc18b1652a41b05f981826729631a056e80065d81b20061c81da00604f97ae06ee81c3e067c819bc1a2fca6539072994864112e6700d96528041b6f2360f3001972064b95d419b2066e11b9ea81bb606bf0186e075f01a78074ec1aea701dfc166432070e1df01b7857e56a00db872055dc36e1ca01b8ca65a04183f13d463066b538019b106fdff2a5924166a4b507e11ce9cdb63ae568195ba43a04006bd41867075d554ee066c41b6706ae5eee54b106c10db9528040069b9e801bac070c1d481df4063a019e406391dc819ae074cc1c667e237617d077995f53ec19a45ab17397b653a04e98c849d1946902c16e406988077d06ea41c2d063074b81b6f23000a9541041aee061801d6e3939c19e076e06da81d31074cc19aa067c9fc969c8181bee066c84071881c3e077881ab02fe3a36e66f8fca6549041b2d63f97ba53a045b407b365ba43a041b3c72800325ddc1ba30709c19bb06ba4183b075a538819ed7ed5a2101be376506d8419a50669c1cb83f0a65b43b050070f05a41dbc0e906aa83acbe001ddd41ba10709419b906b9c18390759d38019eb7eb5a00da9658054fc1be076206cf819a20ba65280436994a01065ebfb699241da6ec4b041be22a2) (cond (Nat.blt j 24) 0x10708c1ca7068ec9426065a41b69062ec1de90a9562141a6d068952ec1da806cdc1e691b347f068a76bb2e281190e11f00066f429c1e671c182b435069b5fd41c21071fc1a23072941a390f406b8d09019670f2060b69f6e568106d9818b8077994fc2a594a01069a59f12dc1da406ccc6bd1ec1a230eda87804682a36d96814774334bb7f2e2814c0065cc19fd50306af5fbc1bfb071fc2b02841e63064dc1a33071f419330a746806ed41b2756d081961060c55a55a95ad7e81a2d061bdcc4dc4a3f6060840066d819720688019fc4c036ea4014663bf067dd5ac2941bb3a96db4b041d7300edc4105ee41bb5a96b43b07f6a59241eda964904036a58c17e706fcc1b39062ac1db906ad41d7806c9c1e41e391a3071dc2901e3b064bd4c81c71071d46ec1d7c075f819f3075e81ca906084e5630a97328059d9fe0fb4a0640ec9528069f725681a8dc95a054a58c68117046806da819e6fed964906176d8e8100ed984043b614a01001e2f12f060ec4ed7a000669019607bc06fa01b2e062801dae06aa81d6d06bf01b81e2e178067a86c60ca506c1071ac19ff071a5ea41ba5075c01d72067ac19ed072e41c2706823717c7c9070b50d2a5ed96c15383ac07400da974054d45d2a2d94e8106788036a1c010da87180419284e5061b93bc2b84a94d8ea95a06a5bb12c1017cd77b306efc1c63 (cond (Nat.blt j 25) 0x405019b9078ec1cf3076c01e2b0075310041e60078a01e38073b01dff073b81cf0073d002150d0100875300402614d41859543a0616590e81077a01c2f070b41c2b0669c19a30064323041826060a19e41b3e06c89e915a018a25fd0753208055a0be17c95e15dca33f1bb00dba7005906ad9cf1fa0193826156c85b943a07f98c824100a7324069f6e1681060c95adbd9cae0c681ec9f64b057f6df250e810019ae06691eb12b0c852a41dae7ae541bee067140081d746b6001db5076cc1b7406bc018227f006d8818e6070b81bec077d01cb2072b01a660b4079d15b46f946ab410c41a78065d0806f981be47b47a8a7db65a043406bd16e97a54a706485db43a040074f819e7076c8506f841be37b33f216906dc418e3077c42c55a9ffc1c2b072bc1a6344d069d41cad7b113a00c96450403f2514106bad0b0196f06585a995dc1a2b06245bb7b6bf26c11b652b53516701fec1c27072ac1a3f343e81ae942a065b43e0193f6a4575068a4180f072941ca906db418bf077b41dae060bc1833175202067fdeb4cb46a54a81e41a250f31ad5341b50019e27fa070981ca8068a01caa068f8c0f906ba10a4196c0f7060c85d1f00dba9705a891e0193d573347b81daa06ce42ac1e6b7c1b6b062f41deb068a41a2b1432751b3ba8c43b054c4fa82c81a225270f00740767ac0019bf0c1ae57f7 0x1067bc1c7587b953a069ee54e81a8b953a05fb3fb18424163500a7322041b16d998c02a0c9816383af5b6b82c61b0418fa00b8720043a99a1cfc1b41b00068e11074f1753432b1b6071a01c284aa201c72071c019e8066f81ba006cc85073b060087436041bf3061dc1ca3073e52260441f0197f4f31fd079fc1afb4f40a006bbc3b614e0185db64a04006c88c95eb0c066a8186206ca0cb41872369001a33260075c57955a11ec70739419b52023ba3b8061cc1861071fcec41cf533d07807af55a41b3b072c5ba400719019aa32606c900068c419c1a0c901c610086436041e2f007643004bd818ab364089b4186d068e5e9ced9784186f066a41b29001a2e0652f536306e9818aa23b074c8d071e81cf2073c065e056347600a87340419af0eda738041c41b340c1bbc7e43aa5b7732941b041ca907ad40079b8192a6e0560001c75073bd6f5e941a7f01f074b07079981e64078d81d20073f8d31398506782a36e56810818a35b95bb7a3069f40071801c3e00b65450418375b90628d6dc06c8079881e32241cf8073e81cfc073f81e60074980372a0810749c036ea08136c1e800dba720431a5066230a87c65b056c8187e061f01832070e00593b81e3d078b44078ec1cef073d41cf7075c01ae1069fc1a75065a56cd6c4187b062ac1c356a27f37ab5f85770b03d5e5ca14c6815fb579)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x5b981d205bc62d073f818b4001ced0758c1d656cda41a393ff4bc3bc060e41a2307606eac70b97bd001a3c073b01ea5076901d2a418d81a76425691493079d8da01a3833200873260423fd0f2062b4197d072dc7018366068d81da2074a03941afa73f530067a0ecc1e60072801cea075901d6e20767b62a6e30db93280418f306adc9fc41f07b9c65f43b07f19502410759db84006e9018ec6e007598006ff41bf915ed406bb14006bcc1ce3074f47e01d67071c4197b06cb49e54b3197f12c1072b8c7b206fe836d90e01002ace33c068b01d3a226075e01cfe062f818e44b30f066042e07bc01be01e77b0fc65109041bf32e6062942a550e01002a0b00eda84043b61ce01072ec1d35060841aeb1f0074cc1d3f3370689c2d83b6a0e01073caa2d50e8162106ae4032d5141068062801b7613f071b81bf006e9819ee063f129d699ac02062d818be4ab074e18e1ac9abc00a2071949806ec18276aeed9fc6b065f6d0e816350ed97280400688c1d6b066060401b2906bbc1ae7069e41a35067fdebccf819b1066bc1cf73b12a522d2b407a9c1df8072cdf0670a874280465f857b681ebc067a019e206692152582c16b3fec6409042e150e017eb7ef67966906694025500c1528065881b623e507bb15e019ae379001e019fd270072b41d277fb074841d3106ff418bb062f418ed701c35 0x16331f06322ab5322bd63e2bf85ba94a059d55c400f52c2a0193a073c818a2073dbb6be62c10da8438045068981f2406e801b741ae183078e5df4036e9941572007066f01b6c075881b7e1ac56cfca9609041d637b5003bc5064d01cec073c01cf43ed061e818f21aa069b2ea3192c1074fc33a253dca9f64b041d607b2003b02064c41ceb0f577356c53c003ac1a70076e01d3e06e0fb241ce2101f8193087a964a041ced073aea1ed92c1668538564539067f0006b379069a41a79074d4f075e41cf5090bc1ded06dec18e70689d0d8fc418273f006aec00e7381da807bd81dac07c801a8de01a680c1f3a6f433f06ea92841bbe3f90db65480418ed06d9cf901ef7067e40069a83941a0dd81a66301d76073c81a76074f01da607bb01ca0201f41cf43af071d81db2074e09433063913b4025950013f4076a41f2106fdc1801ea30eda848043ce0ca546c1343661a87b54b051cd1f5bb59d90c01c2e06fd8dd11f000e0076b41d33081ba33ff068bdca8006990188dc01a60075c01cec069c01d36076801ee6071e8025d4d01076073b4ea01c6f076ac1d31a97b53b050ac18bc4e5076881efa075c03b5d9c18e653846f067c00150c8414783ba6e80638d0ff194c8641481bf02b97e0001a3f75454dac1a3b0ea0769c1d2d073bc1aff075a5d908d53639069e43094d84002e41f2c) (cond (Nat.blt j 29) 0x44e5788bc41dae5e02366ab0634f387a952a0418235bc004ec182e063f0182a062c002e1090113666e0b8210804da0500cba810418250ca8528054d803fb294167d66f06afdee80a82c61b06a3250e8100a8320059e8d89ff4013106ad81a64065d81d2e065e01de007ab41efd07e919b4020c8401069955d0612c00fec9506e3250a81775e95f64b054c802e0c48106285ccd790e841a3d3a2064e4012b0610be065c01d2c064901d28074c019727fa2be4ef4bf56666e32992815b074af888cc0c1d7b67866287a953a05fc16a40769dcaf64b041baab8ca43a0419ff00495b0b8065a81d26063f81f2607cc01c2207be01d3a065b01920069f81d22074a81b6a065a01db407a841ef1077f8bdca811438272635fec6219042c43068dc1a354220dc9438041c6406ff819260ff10ad8763f567158f47f0006bad812206a9c19670748c1d37065a418fd2f45e7074941d27076c41e7e07bb81ba92b52d0801c6306ff4192500ca62304032984c1118f159254f18ac1953a62b054e4b907dcac9994b996919f5afd5e5bc8006b983f41aa2065881cfe074c81964063e05f8bbd7881a76070b81dac079e41db66e3532961b059a0af654b186c1952a61b0568c7ccab83614ca0157f2b46ba6ed003e01a7d064f41a6d06fb41a71070a41cfb064fc1da7079d01db107b901ced073a4f9003255141 0x13b100fec450418ab0ec643804192a060c4bd175a139e95bb8cdc3983a6e7b10e8187fb65a055acde400ac641aa52f2774076ac1dff078941e2f7e2063b5d99ff4319e89cf0d062bc18e71003a990c177476a76f06fe9dd9ddde9007b5076a41f6242d064b52078841e23078b59995f0ba818ad06296997992c136b768a97c65b041be10778cee41b198c017107699ef418e07270c1e207266e409cc0ec01ce2069c018aa062b8bd8bb0196601ec41af56e3077fc1e297650c1bbf06fd4187f30edc1a6324badaf8192d07785cdc1a9da1ce40076901dfe073a81ce4069921f29968187dca5a041bf0001da1077ec1d6d10687fc65a050841ce428006ccc1822075fc1df90788dcc1afc2dc19a900fc64307b1bd92c1dbafc6b05cf2997d92c12001656fa6b8072d8196095ba64a041caf061cc02e0064d01d3200589bddad41caf072cc029904c1064d82db6ff29a81071ec013f061c01d74077b81df82e16b42fd0ac0af065f09ec18f60619818a62ac33b077d1db8013e07406b8c1d7307cb0fdc1eec074dc1eff077b41eba0779c1de9077dc3c41ce30668c19a5070ec1f3f0758c1d3f074f41d3b06adc1f3107da419375bc06485ea81c6f062d769f996c1067a07c9906fa01abe061b818fa069c01a6a069a11c1a0ea6ff67e6fe66a67466d35c8cee1aa5aa035214f11b75e651e9178d6)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x100dc986051c01dad0b00dc8738041de8079881999e1e99ea0186b078f81e60079b01f7f06fe14a17f0e070881c38063899ed7883ed9818fcead298193472f5bb09efc1bc1d2a074a01922769006c9de1f81c9fb1bd0ec10fe067c04dcce97d82ea48601a9c632a04006ccc1b771ae67346a0769c2a9e8490778c1e3d5f77a2103d8e8c743a52306199db41d2966f076cc36590e0106c10b3367b29a813287283a83e77b87bb32d079840078e81f7732637d7a9075896f4006dcdda41daf0749434bd66f4660768c299df45061881dbf0798c3c81a497267b632c7b833008cbc197f0679c40f7006a4cc0cc4cc819fa333001b2d06dc41dbd07dd99b51901da10a477b0d1841e3707dd01e3306fb53f56dc1860079841b27061b41ba90b877d06606addd9c1d23072cc8bd6c1e981dad063bcc8c1ba70f0067065f41a23329541a05ecc3d0ca419e4001dbb078d53b4de818f106c94186b77b22d002ec1dba078c01e32078d01f7106fa820ed4ec37906cf81926079b8980df56d01b644273ab001b290ba076e41e33078f41be907fd401cc8441007321305bf5bf8182c7ae7683600f2066edbfdc857f4bedbdc3bcbe819e100ba9370508ffb6a5a414b33781263bcbac653a049c42a54ca01001b6606006ab1dec1861076c81f6b436078b01e36061901821771201d7c00fe6430403f99041 0x6e1f256c13bc222001f2d06dd10078901e7c079f81c343818791d9065c1db14d9db8207989466a001f2c06dcc1bb74aa0779c3a81e23079ec6065bd4d44d81e7d6b37e1061dd4e8d61dac02ea0c815f5070c818773e207b99a6c1ea60607e20a06018fc070f01c72832a61b059e04dc27f80a80758c1ae1064ede8801eb31ec5fe4c86982c173f370068ec4dcdd01a29373170001bb2287a5ab92941de20e57bc077f81e76079e0f844078f019018818f81313367be079f8029950c16c1bff5f027006597294c8641001baf1c7983f01f3c336338076c41c2b1418703be468112881dbf0e2062081c271ab074cddeccf0ce81ba53ba2a100607c9c1c2a10186f077e81e7222d00ba653057a06001df807ebd7d41b2e3ac076881cb61323e1063a0006eac3e026a747e076ec2f9ed4ee01df7079c4573d6e017f1ee06cb4186b072cc1d3b1a200206d90007aa53cc006ea03d41b641bf47b076e02edb077d01e6e111c43bd8e81ebe73e0da873805cec61a332b074ae5e994e81772333001ba50f21bc478076d42e18077c41e6b06bbc1aeb4ba7377ba33807d9c1da7330121fb1968143d074d0ca8cc5cb9dc2a56d92c10749c006e881ef706cf86e51d41db20b5541dee079981e683b100fec6304032d94c1064e1cd16fdcd9db0fcc1d2012f066c8006dfc1b3b07cb81e2500ca95704ea81eae) (cond (Nat.blt j 33) 0x46d01866060c41b366b4ba8e65b05790187906edc18b80058c1b81bb20a280f701cb807988182c06ce01af606d801eb607ebc1fab42441cd03c01b3c7a972b0d873280418a8060e018b6a87b95b05ea883c1c34071e81cb006ed21f725681062b9ff81afdeda954904032a54c1079dc3cffaa5524109eecdf5ffc186107898187306788197e2247f70019c8981bab064dd0f01cb106ce5eee5ca986c1075b018fe0678019e27f52227ec7fd001948906078e41eaf4c19353fc063941fa2072bc182306cbc1fa4079de1f6e96816a426b00a972205ca9506817b6ba5c64b041d6b007fd0984f01ba052f01f07df0fd41e3335ff41f3a07bbc1ca9064dc192f06ca4fd81ae77250e1061e9fcd0e418320730e901e1fd06e895c81f7b3f40a1c02872064b01b7c070981ca2424078c8c3f507aa01ea67fc072a019a0062f81b28070dbfb25524106cbc1ae56fc063ac03b2610106389c8dc881b28832960b056b83b20c60106bc02f0590187400c87340418247ec07c077d5fc818320b9531805fddfe1ddc283c09eb1fe8196e07589fedf9ddc5fbc05c7d82e450649d0b0fb81c3b06188182d57ffe65309041cf497c653a041a6d6f70ec972804182057606089ffc006eed30789c1e79079fc1ea107ef9add2b81deb0ee7e510fa4db4f914e5fc05b4efd8901b210769c1c7f071e75fb25681 (cond (Nat.blt j 34) 0x41bbb074bc007fbc1d2e071801bba1e0002ac1bef07f981e7f079601f2307e901c210668c197b072a5281188511f9c19bb07295fa418b6077841d7106287997f92c11e106b901e6806ed01e2a4a5063c418a207af06c42061d5ef1fa418a3737071c81eb2060f8187d001876061dc187807bf400a806fb01cac07f8c2063c41d8197843f066801bfe079f01ef007f95b06199d101bf03d3062801863063b01bb2061803d8186973d07ae0187f073a800a717c075065dd1f01cf1501e7b0a97e106ec47ac187d6ebda8e65b04006fa42941cc1f7e0728c1fe207adcab01eab065d50f01cef079e41eef07bf527e306488192567756806dcc1862062281871060a818727b90b4db9f43b06a6e4ca811002a4c8011e7471bac643a04023f3e86a400a921206eb18ca810dba21804023b73e73a542a041d3b6c006ef81e82068073901b68079b81ee4065a90c477b43dee018fa73d063841838341caa06b801c7e07ed41be2060b41cbe21d883008e060670738c1b670638019716c182d06195fddcec1d3d001e08dc1e6c060d8198196846d07b801ef00a08c5071801cbc061801b32060e419ae0609c277306190183f2fb074d819f001ff01865060c01837003064073801fb300a9755041828062e418bc06d8c007fe03d8007307c841841963468072f41e670075210041b7e007210305486582c1 0x400c2077f001110640042ad0a964180400866bb0021e0344ac008a53d0021cd5800ca1bd362003341e65003241a34002281aab0040d6840101ef500407088018f005480112940141ea600407aa400c1eb00030a28400c1f2800207cdc01ad07fd4e07ca01ef647e07a901ea006fe3fb69da4122e0da743804807ba0457306890cc2e9f152c1ba9c54b05a9949c327907e94027247952206e941e751a22018fe0069c9c4647806fc81f360a2b82a50ca0156e524075ac1a770f173a942a0479818b9061f18a8047506fbc1eff079dc1e7f06fb4193306fa41fb417e06e855b018f2069cf2a7d52c1070e01ebe001c3526c47306fb54a01b81f310a2a41d7f06bec1ab1178))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
        exists_eq_left, v1111, v308]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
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
