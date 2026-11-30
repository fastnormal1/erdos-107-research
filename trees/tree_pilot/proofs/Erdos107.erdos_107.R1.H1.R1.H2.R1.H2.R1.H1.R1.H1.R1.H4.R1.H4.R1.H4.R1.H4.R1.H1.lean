import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,false)],[(2219,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400b30ba84380400b40a985280400f607653280400f407653180400f207652180400f007653080400b200edba50400b300dcb910400b100cba910400a100dba8404007f00dba8204007d00dba8004007b00cba8004034036e610100b00db98204024036e600100700cb98004007400da98004007200ca98004007006d00ba98004007300b987104007100a98710401c032e984100700ec9610400af00db9650400ad06f00cb9650400ab06d00cb9630400a900ba9670400a700ba9620400a500ba96004008e0035802ea188100d0a000b9861040341f802e5d84100b00a976504006300e876304006100d87630407c02a1d84101d400261d94101b380261d8c101200cb955040000010f0402ea14810000000fc100a9852040100261d54100000007c10098753040000009f0403b6d0c100000023c100cb9470407402e5914101b00b9643040000000f04021d90c101000b754104038029d504100c009754504028025d50c1008009754104018021d50c100300e654504000000ef0400000bc100765420401002e58dc10000001bc100b9613040540190c541013006431304050019085410120064211040240190c0c101500731010404c018c40c101100531010403c5004310504008500c00000ff04010c40c100000033c100421070401800c841c1004003210204000000bf0400c84001 0x4987b1908241008fc5ff2d908241008f7a9908241008ef29908241008e4896e59082410078bb6d842410088478f2e584241007a06ee61d84241006ff2e544241005bf2d944241008bbfb104241008b372904241008ab2e904241008a06d72e5042410089b29d0424100893f99042410088bf190424100883b1904241007f84f72d904241007f3a9904241007eb29904241007e078ee59042410088468f2e4c4241007ffa98c4241007f7298c4241007ef2d4c4241007e6a54c4241007de5d4c4241007d6994c4241007cc7a7f90c4241007c479ff10c4241007bc797b10c4241007b478f2d0c4241007ac787a90c4241007a46ff290c42410079c6f7a50c4241007946eee50c42410078c6e6610c4241007846df9d0c4241006fc6d65d0c4241006f46cfd90c4241006ec6c7990c4241006e46bf190c4241006dc6b6990c4241006d46ae590c4241006cc6a45b1950c4241006abb1084241006a3290842410069b9908424100693190842410068a99084241003ec3faea201003e43f6ea201003dc372ea201002a43fae62010029c3f6e6201003d03faa6201003c83f6a6201003c03b2a6201003b8372a6201003b03eea6201003a836ea62010039436ea1e010038c36ea1601001d436e61601003882ea61601002f42ea1d601002f82ea61201002e436ea0e01001ac36e60e01002e02ea60e01) (cond (Nat.blt j 3) 0x100ad8bdfb6e9da4100b943f3b725da4100b8cbcfb6e5da4100b84bd3b2e5da4100affb6a5da4100af7f2a5da4100aefb2a5da4100ae72ea5da4100bc4b9fb6e1da4100bbfb6a1da4100b8ffb6e9241003a3b729924100affb6e99241009d3fb259241009c838bb725924100bebfae5924100be0adfb6e5924100bd8ae3b2e59241009d4acfb6e19241009d4ac7b6dd9241009bb2e9d9241009f4ac32e5d924100ad72e1d924100acca9b261d9241002bbb7295241002b3b725524100a8fb6e5524100a93b2e5524100aebb25d524100ae0a832e5d524100adbaa5d524100ad32a5d524100acb2e1d524100ac09cb661d524100ab7fb19524100aac1e3b719524100aa7fa99524100a9fb299524100a94ab09bb2e59524100aa89a7b6e58a4100aa09ab2e58ca41009a32e54ca4100a9098fb6e5864100a889932e5886410019bb7298241008f7b6e98241007cbfb258241007c0183b7258241009e08dfb6e58241009d88e3b2e58241007cb2e9d8241008848d32e5d8241016edca40904022dedba40904022ecb9740904043b7190241009a08ab2e590241008bc88a61d902410089b2e550241008f07fa61d502410098088b2e58c241008f88832e588241009c0000017c1edc420904026dcba420904026b1f9cb94209040269ea94209040267ca74209040265a974209040263fe64209040 (cond (Nat.blt j 4) 0x1010c90961da54ec1010c108e1da50ec1010861d650ec1006e0ffe1e594e8100ff61e590e81010fd086e5b10ac100ffee5710ac100ff6e4f10ac100feee7290a8100fe6e7190a8100fdee728ca81003c6eb24ca81003beeb18ca8100fc6e718ca8100fd8fa61da50ac100f9e1d650ac1005f8f961e594a81005f1ce594a8100f861e590a8100efe1e58ca8100ef61e50ca81002f6ea7106c1010da50a986c1010d1d0a586c1005b9ca594681005b0ca59468100ec61e54c681010b0fb5509d86c1010c4c6d5028100fa5d52982c10108650a982c100ffdd0a982c100ffa506982c100ff1d06982c101095cc6982c10108d4c6982c101084fdd0c6982c100fe1086982c100ff64c6902c100fedcc6902c100fe58c6902c100fdd4c6902c100fa50aa5828100fccc6a5828100fc4c695028100ea5d52582c100f85d0a582c100f81d06582c100fa60c6582c100f9dcc6582c100f954c6582c100f8cee50c6582c100ee9086582c100efcc659028100ef4c655028100eecc654828100ee4c61d028100edd4c5d82c100ed4ead0c5d82c100eccc5d9028100ec54c5902c100ebce950c5882c100eb54c5842c100eace850c5842c100ea4c548428100c9bfb6e9a4100d94c93fb6e5a4100222100d88c904a3b72e5a410049bb72a5a4100bf7b6ea5a4100aec48bb72a1a4100ae0483b729da41 0x1014814f36dfa9ac100d8772ba5ac1013e94e36e3a5ac1013e94db6dfa5ac1013cf69fa5ac1014f361fa5ac1014ea1f729a81014e21f6e9a81013f14bee5f29ac1014d2e1f29ac1014a36eb996c10149b6e7996c1014936faa568100ca773a9d681014836fa9d681013fb6fa5d681013fee729d681007e6eb25d681013eee729968100ab21ea59681013d3b6ff12c100be772bb12c1013c36ebb12c100bd772ba92c100bcf72b992c1013ab6eb992c100bbf727992c10139b6e7992c100baf71f992c10138b6df992c1013836d7992c1013e71d7992c1013de9d7992c1013921db712c1013ce1d76d2c1013dd2e6e5b2d2c1012dee5f292c1013cd2d6e5b292c1012cee57292c1006b6ea7192c1006aee9f192c1012b6e5f192c10069ee97192c1012a6e57192c1012fedd7192c1012f69d7192c1012ee5d7192c101286e72992810129a1dae92c1012d61d6e92c1011b52e65aea1281012c5d6e99281011fa1daa52c1012b65d6992c1012add6a59281012a51ae1d6592c1009cf72b90ec1009c772790ec1012a51aee5b28ec100596ea710ec10119ee5f10ec10128d196e5b10ec10118ee5710ec1004f6eb25ce81010fee7294e81004e6eb254e81004deeb194e81010e6e7194e81010dee7290e81004c6eb250e81004beeb1d0e81004b6eb190e81010bee7190e81011ae5ae90e81))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x12fd57e14c8db5b22f90c1f036e1d601183b451ccd869402f506f06000fdca40585af2f652b2fa57b0fdc98804bfd3d8cf58184b12e8f14cb6e32a5e810fdb85804ddee325d681016fcce4688ee5f1c928ae805be2ee0684f13b82ad4818cfed4bca9dd5252fc78aedf3381a13a63ac4c3f72d601b5c943a0540c9432806d7250a8150c9002e1d5010b87528042e1d4e012b20b853180616590e81853962b052ac2d4c8601a97e64b0590c842410da9758042d484201752961b0405ad2bd5d2e8b9d380e9cd2aa24c9c5c13d89f03f72e2012e055d2a5828187a964a06e3250e810b8740804a8436e0c6012f1016992ccb812e4e8062a30ba743805490bfd2f042b9166443f69d60147bda7e64b0405a24af5214b52e037c0097603049f82e5d0e015e4eda954904b84be45889b82ea5d6010ba9538042ea50e01269da9e64b0421d4c601471759643a0402a800fdcb40444aa2f14a42abbafdc9a042a590e010be46c01284ab929cbb92c43ee9d6012a71340168bb6ff2ac1016836ebb26c1015fb6fb2a281015d15f36faa6281015eb6fb29e81015e36fb25e81015db6faa5e81014af727f9ac1016cf6e7f9ac1015c3b6ff1ac1015e21ffb1a81015b36ebb1ac1016ad5ab6e7b1ac10149f69fb1ac1014db65fb1ac1014d2e5fb1ac1015b361fb1ac1016855836e7a9ac1015fd5872e7a9ac1 (cond (Nat.blt j 7) 0x120db0bd8a0a82617250a812c298a6ed30d17d0bf4f34b307e019bc2a56881c401d90c813ac0ef6b23fc43c2e50fa57b3a20ed4680ee13f0ba6a000ecb45054c1eeca97490569da00b9752041ec3f6dd6013650b9531804f43b3b9060974a60b0656990e8107e0b97308041f1b8e5c6982c1085c82d13a12a01a81cc066457743e0e43a20fdb528043f6d4e0152b971a044532760b041c94edd0a816ef5641ae001c80214c901321740b041bc063b37912c241ac1a90d42ec29dd076432804f4e54a306b7c1b01b41b81bfd0c84241e432109041baa5f90ec156c1ba9bd0ec1321640b043298ca01007d8fa42ec7c81b15a02e8fd7fa9902410ca653804cc802611f35970a12f30b80875308042d9b6b02fc0b3eca954904372a5e010c32990e014b7475509e5559764006523c3fddcafe6b06546982c111add4494bb257992c11710dc95180403362374e0ca586c132b951a04021cc9810dcb32804ccbe643a0494a40188039cfe81b08c478c025d90c1126b8c643a0403b191414a44624e0859642a049a4a0da97280436a5ce0106b729641a05ce590a812bb0a008721080421cc8601087532804c85502c1017ccfb41cccc4c0b97528042e5d4e01527641a054dd90a81085210804214c8601321760b042e5cca0197a643a06a5f10ec13395240069ce80ce148c02f7071713e8d846a81884 0x173843862f1f90ba5328050a45ac48f29f992c1434ca6e64b058a1d6990e8112300a6432048c12f4880ba0dd8dd0de82e54ca010a4190a0916b0b9731804372d4a01137375b5ca73a047d036d4c6010110db932804984ca5d0681010808b458c3e14ae5068107a0a400fc0a8dc885a03b1a081912f11c193a306706906800fb85aca883e87983e03f86cba960907b2a582410dba978076ffb2a8100fa49f43d47843cc58839940ac73b759642a0421d4860146c6fa3252e916437b751960b0480e4521960b043842fd40db973804fa72ea55241318860ea54a814650b8321806e325ce81009cc4e03e1d4e011724636f173d0b9328751a0436e0ca010b0b8c953a054cd0e02d036e5ca010dc9728076ffb268143b00edc9ac4c02d14e590a816e92f42b81334a317aecba969050d8da41d036e54e010ba9728042ea5ce011620ac5260ae0ab0b00ad01a898ec2f0ec80372e1810ed0dc853804d2b112c0a24c98c2ed6cd6b43f6e0e014793bd3b300b9832043fc3f5b890b01fd8c58a43fb2e2010fec988043fb2a2013491381c2842883b0cf848c48829cda002e54c810dcb5380424fc4bc0a12e60a20a30a40a600ea01e32d7992c10dcb31804bdc06750af00964320437250e011300ff5a03a70f800ca943056b403250c815a407310ebc3c9ad4ffd0fcba11ac3c45882f5f5c70a14633e1)) (cond (Nat.blt j 9) 0x50b801f807b233da9ec6b043843fb6a2011725f35ef0db6438048a802f1a95c64b0436e94e011ea47a01cb11d5300ca96205b9c3b2a5e0167e0ca97580432a5ce010a6cae643a04a95e88ca4afcb8402590c013223701e71e41e616b1a92478c2eea57992c153822f2252a91f9421429341b436dd4e010db731804c2e95300dcb72804f90f81cae5068187b942a05cee50a811621631650002594c010b042343b00a96030569949d4ca586c11297e263d01189ccdded1ed9e99c8552d4ad47122427e23e0f91b342217f12100ea643050bc6dc5882e990e011b27d0b14946819a83a4ed81883ad4ee50a8123d06b0050db975805dc0bb402a5d5414e500ea6410599c9bcaacab4bbc6d02a06cd794043a47366a46567252b2304281a7407009743404566546226f4fc00ca64704ed0ec0cb8195edc4f4ef0d3620a50db921804acc8f4865502813aa010d51b99b549908cb859743a04365d0e0166343e1a06e16a34706b946800ca975046c9691588b1ee4aa7190e812b10ba9318042ea4ca010ba753805d3fa1330095312054e5d0a81010ac8852812c1ae51918ed9ed1a1ac498d98d488a8c9e4b5e52611e197ba43a058da5ee9928143e5a75651a90fed9880765f992c10d9752804365d4e010d9731804365cca011251263f30b74fe160010c46e85d003b190c1a97c64b0403ff420 (cond (Nat.blt j 10) 0x10dca758048a0032e9dc11c8992443b5d4a010da752806dd710ec12ed6b10a700fc64507b5ff1ac10310c842411b83bb0a963280404f97ff625753942b04da1ac99a1ad97cd8d81b419dc404b89e0cc03c403fb59013ef87ba43a05d6e90e8137b00ed9430403b590c13036dd4a014e2752941b04361cc6012e00fed8580617650e8185d642a047c87c46a807f400eb64105facceda95fc57dd8ed798181a7217692630608908ccd4e00dba9504c89e98f8bf2a592410e96328049a03fb61e01d85e94b043614c60185ba43a0614e50ac10db8528041d4c8601852941b045f41d484201012f9bc1bb8bab2ea5924100dc08d48d007734bb068301e8f479539641a048dc1dc3b98e03c01ed5fc07aa07814025d4cc107c00a9754056882a54c6012274a200ebcd2277ea148b43a54c60136800e95450403a5904101da4eac92237e678032a59c11d8b97b01c09d89c836dd0e010ec0f60fc7bc7a25ae2f16370db53280423b03ec1a81a71a91aa1ac0159003a590c15a70e96538051f405613a40076430047edef9606806a2c400a96430568c2a594e014790129802a54c811fa0640a9753804ce0884e986846fd2fdbf92a42e104381c31a21a008de0bf894360028c8ec3819ec5f400608cc9c8428117c008732404047f0bd282d41fc8d401fb0da9538047c928890cdc4bdc36e8c601 0x1232fec640907b29902411aa01685dd9fc8da003298cc1ca6e43b0729bd0ec11a62efec6f43b0459cca8057c7a3263859732a04ef10a9c99c8058cdf8056b57a7a12462d5d81d88420126e77e62b26085a962a042b406849cc1836395ed5bd577573536102c850e577e77c254d070b37266742ca942062c09a86cc8f89b09b4800b7f35a27e11265ec2a963853520efc59d900ba972056ec3aa5d6010a975280438402ea5c0156e77700b974505c819b852bf0e90ea6bc6b80eb2f4018c94bc2a5d0e016371f60660a9732804ff4053e0ad6be67c6390a25c980985a6498898c18c00ea0a50a30c025d4c810a15a707100182c30ab14a4ab53cd3c53ec28c2843e892b82b40ff2af00a975204bc8dd94fc36e9d60113900ba94305db0eb90b140bd0dba328040294c48132a741a054e9d0a8123901fad4cc44f343176d0e00a40f2146060ec1839242882a18b95f8dfc1a5a8d8fc4ccbfcbf4bedecc3dea36e5e816e8060c88f9b25a7f00ea960804b9ca7653bf2cc34e3c8d90588d418418114932ff6e30b951501fa179d4c01e01d82f43bc3990ca010fe6438057e57ddeb9eb03c8036e5d0100dca9505e981c41834060c8032590c107a0a06263770616e967b63712b6e1060ac1810a5475db43a05d908d927e80ea965804afc03aa50c173c3b675a943a0616a50a8185a943a0435d90e01)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10c3f1cee90a812ec017c0186d2fb1266aa065b9b91085e8df852c436e546011c372dd6010db751806dcf10ac1759631a04b995d21ee98e81013b1d6e98a8175ba93a05d6e98e81621a40b055a98ca902c1759621a0436e4c6010875108053a1464c828100afc7dc025d48c10638dae18a10b5ba42c5ec53d45c8cd5d6e90a815ae3ee1787ae2294e2016ed9c8a2d9d9fb5fac18755f4cba63290402990c010dba43805b8a1d690ac108af0ae84d0cbc7c1ac83ed6a44c405b67ea062b9f98bcc30fa016d418fd118e9791facf159c037e97e55ee1322b82ba2f285a963a043e000076434041d8c860166c164064c1781f9ce9c18f906a5bc0e806f3272403b191c17647a246e097321804317e7bb5f051d6990a812eb1a12b32b1029d710ac1a73c42b045f82e9cc6012ad57a2af6a52e7016d019d6e1efc182937f62e063c4b0ec641805ec85c56f5d88ca0684d90690aacab4b95a8d5e06951985fdcf0ee805a75b60609d8b018a437d063bc01d9090123e22a005321304c9d906812a1696f5ed16bcbc42e9cca0100a97470402a5cdc154a948e829c8eea4c8424143e1ae17e4763c300eca6504cedea45e16d0bfc05ad7a22198d784c86982c100a9641046883219640a048e05952bd2a4e4311b20791005a977e3706731c037299411b0077ca7e43b0405a677b36d0ba6418042e98ca01 (cond (Nat.blt j 13) 0x42bd29dbe9d99594ab002594c816303b61673630a985db73a05a801bc00f57bc7b67b04f03b90fb64380403fad9c1060f0637714933e0085212046372060bd9a8fdd9d1ec490db821806e3190a812ac00cb0bac182c0b2066d40064b4186d061a58e807b44e80ed7a80985218042e14860133636b060a19b49ac7d8fa8f8803fb19412a1018c0ba019780ab07c782b02b4e3373418a6061901860060b8192830eb4ea4ca59068136c32527b1f30db853804cc8f98b9c4d0ba13a802a4c8810f7521082e8a889d8cfc800183c060ab6e7d0ec1a9b932a04f882c0b9c02a484810dba218054e94e02ed3809c43725d601c97e43b04062572016912a0bc3296e60bd0018bc065b01c120a0007532404280aed0064a43e5bf99b91cdf8418a11e77bd52132f38c9cae037b77b52f843500fca45044b44fce88a2cf884d0062266c138062f45e999019277bf4ff061fccb51c4197e4e1975c43b04c10032a59413f7060ac372e16016f111c019a04d018b917666006084187b63eca632190418285216e98e81133eca964904361cca0100db85204de08bc4a98f763b25e81003f0acd2d9d658ca8100193c0ad37136d5f91b8060b0da0eb0aaccc4ba8bcc195ea00062065c818dab86999593c4bd8254c86012f708dbccbd7dc182a0019706ec63c4615e1061bc6d43944a1eadf94bf469c18ad16a634 0x425d486011ee0075212054fc7b9cc019b17a66f64fb061a419292e8061fd6a5a07e3c7ac90db87180436e1ce010dcb878056a0032e15416795f576400db95404ac94ee90a81b53c42b052d81876014dc19a90618568478c799bb86e8193f1fc6e64f3061dd4ae1eea56813dddd2d254e90ac1653a42b0594a902c1061c4bb15fd694ded99c025cc8c10be5a600ea018e9214c4781ba06d019391f66e0063edde03e4014c844133906390cd46894f0d5bc009531404938025484015221c991dbe99710ec1321a40b051a969b72bd0ec1014a86e5b846b419321ef6b94e6060c018f4065f0183465a432a056de1ee996810db8728040526065e018305704e2060b1af418b277e76d1b5065b4e1b01b232f0c18261784a40ba43280405246bb5305325b087db95a04361c8601019b59b8192d064f92066d5e065dcd80d76a6e66e26e06be6bc065cdae1ad037260e01060a9ef1de08c0aa4b5a25a43786e34f206f776065865d690ac1244067b019ea665325210a05cca506c10653e12fe27f47b0697fd019a1bfc196e7745a06b322c0609875640730b872308bf45c42acf80187863a1ac1e201c88021d4c810098531042c216e9ce816a77390765ec1fa001923064d1be8850196d6b2336065a5dbd5ecdbd3a5ae1ab889c29c1821759432a054f9acdcfc029d90c13650d85218041ac0361d501)) (cond (Nat.blt j 15) 0x10065325041a0fd801d4c801142e994a0108192773023b1b447001c85ce42e9d4a012fb01bd32e994e414e714fe8bc53a7f2994e4100ca653051c7fb194e412e94ac00adc025d4c410688d6c158018a2062a1481601bb5e901a24067a9fb9de96848c1dc9fa1ce9ce15dc89018f132a33400a85410419a826572f395d1ddc1ac1e4183a7e172b4fedbafe4b04d81744b90187f061ec18350d965280589989195ac283b367b29a81063d7fb29524157e19ae994e902c1005321005ca54c6813e006e219530a057c8ab80064c4192d5e3068d59bcefd946902c15a862e2f0001a6997106c1064a17818a8ef08fcef8057372a064f419ba06794182f2201fe2221f6065ed4bc18797ba067d8a5d6fdac491fc1fb0c7dc643fd85ec4b047e006be57172852d061dc193b51ee155bd6af62b1c5316066e019e3060b47f87f018e9b8ca95a041828952a41b04056e7b5725064e125ba6ac066d419e0060a87ec7e54a81874107dc7d9162895ba43a048107f07c01975062f47c43810e4bc07cdbf81823d8ec95a04b01ae1add5adc88193539ec8f5b76a96250655f140036e1c81066c419bc060987dc7d47e47b4197222f062e818246f54e8652a41b047bc1869b8ca65a06e1710ec15756f41ef0db95280418bed8eb95a042e1be8ba03fae1e016f57fab8ec95a0654b106c101ab818f90612e7 (cond (Nat.blt j 16) 0x5191ce5c941807d118d8ed1842e8c860100a973404bda8f190a8100a953005d983728c6012ec6f4002d41d51eddf019e3066008752404189344c84b43d25485902c143a094d54c50fce988cd2e09b96bc5ec183256f6e9063cc45ff009d419fa39dfc03299141065a418f711f88e908c49b05e49a418e356f729631a0418f0a96c43b0407650661f733576f3294baa75c43b04cc818ed4f542e002b01b11c9dcc19ba060cd2c4bf0ccd4b88fca6409047912dd3cccc001cbdc90aa06a538752a04014c85c1008753605c95ca418e1061d4230bc418b13a053d00182d060bc7ac1ab142e064a10b0dbd4a0032990c1062bc6f86a400c99c19ec73b7019340a40641e9dbafe6b05395fd1dc9a0618c18a36a32a842c4a737a21c84df01aae1bc63b5ab2f92fa01cbdcb879c2881891067dd2063c0193e7671ef1eb0698deccdac8880372dd8123c0dc75280464294a4008753405bf418264a833f6e93785a71b8ba9ec6b041926083c03c4183e061f909034260018a3061854c9906c142242401ef9c9c19377601e407b6d185d8819a13019f24a075c643a041a2c57226a0639018bc0da96580445e522775a963a04032e9d411eb0018b6062d0fdc89432aada9ec4b052ec7ec888052e2241f722001ed9bfc6e01cd30e875280419e700e76470418bf437738065fc361d4a010096522042a594a01 0x43ec2ec2a81a700ab065a42b021d4820106706ae4182b62206294f8cfb45066d8ba844a24a44a16f047f063b818fa063f83ad94e0100feb65041ec19a0004ed1f41b22065e40060e418273bf1653ef06ad57d1eb53bc1ab10918d5d1ff418750e01246be0018382b806098fa0ef8590fb81ab4062817f419ef06bcda8419e91819ab114dcaca6521907299442416bb6e947b47a47d0018352f8060b48aea7194e810ad36e19d85f80bd80060ccbd818311fefeca649042d002994c812272f366073e1ba001830779144f0f98197d2f30ed0ad4b37b42d4b4306ab0d7fa2f22bd3ee066a55c4ec1ef0182e0ba6538040777065ec19b733b23411ea15b5ec0ef0fb019a7b8c653a04eb418277ad1fe06688077522e0e90a9078068f81e419374af7b01cf5293419b5065e46339232839752a05e955a9eb4ee4fa419a446877f3ab063b1384281eac1aa306681ed5fbcde94a990681b8ca53a051bc0294c94100a208a43902903e1d4a015231e00648d2a5ea9fd098c9f83061a9ef1d843fb2de014e6270001aa0226067fc03a591c1064a036e50e01062ec196f0bf07f009641604df138c19600628119c1ae95e63283b7002f41f528de90021d4881066b8885ecdddcee11a13e0de8187c008802ec1ec1a81a3006b064a47060c9ec9dd94a53fd3919a52e519c4dc1a7c4e02ac6fb426061ec18bb))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1ec7f64b04fb14a5d0681752c61b0458367b1d68166c0d9543804015cf80181a27008063c4020192d007064b80201b2200a67c00a06cc402c18e900b7b900a7bc009066a402019aa007066ac01819ac005066b40101b2200306c8c0081b28009d04bcb2060819bf37f060c16c52f4192f064e42b4df0006aad394a12e1c452e067c89cc18a506095fa55c91c54ad2b402e5d5014ba7a77a54bb52b462064b41937064c5191284ee8372a56010022ee7bc060894d007b6184a8326f0679819b47ef27d27e0629418297a44b8277064c0192a0eb6438055952379066dd8b55cc192d01d4a4c6c14f7064d41af4063d41af200b6314041b220018687b11250e526a0720b4069e82d41973745d019f932b6b114187c7fc7e05735690695234b12221a1061801ae6765470063ec192567b0c1a257b63ef6f533632d00a931005d88ce9dd08f40009641204ff4ff0c4a74aa4a94ac0018647ad6419fb06bfc5c048438539dfa01a2f3fa063cd518dc49a8ea0025d458106085689f9419bc7b70b8107b0025cc40177b08183a2380bb62751dc418706ff01ea9f8c19ba22c566066d0e8defd4a807a92620fd0bd0ac069c82b4196b08999f8819b97b44f606ae0db55fce9115538df901a2b67f675381838066cd595ef8e894a40060fc19787a841416b009543005d063dcfd019f506be5a9cc8419ef260 (cond (Nat.blt j 19) 0x58064b0187062367d5b206085fed5855893a0182f06838182d2755ae5b34605a1065cc1a6d0699d79d9dfa9fd92c1fea621907fa98424156a5a97a4281923064858dadf29928197ca64a048fe16dd0a8185b743a048d3727d92c10d4f95e94f4e52ba61a058e91891915b803f9753a62b051898e00060d81eddec2e50ca017b67aeb8ca43a048da16e50e8185b942a0455355727b553653ca42a05d4e90ac10dc5318058b80060b9d4a986c143d62e436438b5ca43a040060a81a81a41863068e818353ee063ed881a8833c025d48811351786a96a53f8068d58fc18ec7ab77d6f77ef26900182806706806606206e061841a38069e018337f6575577060ece3c1a64067a01a6c481aae3f607f097432804fbc1aee1f33f4068ac7068cc03729d8144183b3f50dc7438050f1695a9419354ffb1886413fd3f719fc14a15954a4fe5d4f18ac10d9531805300182164180183a068c57ec2e948601069c0183306b9c7b18d818e37a277c7786ee859742a050b148d491e8cfd1ca4e8cfa402a549c1921a60b0407fc6c1835068b01a6c060bdfa8025d0c810da9438041a36066e81a3e101aa03e80710609559cf89485d82c106de02068958bc18bc77b7756e742601fe175566019e8067f01831068d019b8068f01a28069a36a3992c1069f72a7992c1060acf950b55d8196800ca74307fb184241 0x4ef0fb4efc0214c9815f35b30039cf0ee2c3883c03bc3b4e88572406cb16e821d0ca015f587ba64a0426e4065c48f0182e003ac18ab06aecdcdbfd2fce94186b0018aa0ea1870e00bf383c02e9d0a010a743280469818b372606af0edd0f5485a743a057add4e58ac15aa5ab5e70070bb7ed006069a001838dbfc018389c90014389cc4010192500306ec00081bb1002f5d09184196e6f5061accf80069b02f02ec1b6d0b60ba70f982a550e016f75ef6ef3f806599add7b0183b061a4186733c524060ccd1818a606abc1a7937762b141bfa5a0060f7f988424143c953e62b052959f76ffa56815c00b706da02f42d82d02d490658975e806194ce0182d060bc2e9d0601062841aaa85a742a04187306bb4ff41a735e96e9060d483f206185ac58b4cc96d8d855e4cfd4a9d06817660dba5280696e50e8167a0da53180494ba07e07f0a1daec75a04006d802bc28c2c42902b82d4294187057a0ad3c193a5e0060f4cc178db8c182f0a9432804fac183a6aa00b943204cd0ff41b7c6e36e73350ba531805a9018715ee00ba436056cd4ea58a817fa7f85b1c97e64b056cc18332630629115b45b2a5c943a049ad785ba42a055b16a15ad4aa5868152ba31a0437294a0146edcafe9b055e7a5fd92c146e66600186106cc82801ec1f81e82895b01fc29c1862061e81aa3069c41ab1061b01874)) (cond (Nat.blt j 21) 0x42ea54a0106c8c18b553372d5bf66f5310e307ea73e62b0401470e2008138069e00241d418ab0080760629801c18b100712d068c001c4b9cac019a98015abc01018ea003066d80081b7e001a84884a01b675263bd5f5281c6825c845062951fc2066b8186b061b4fd0be9794012106912c129122241c671018a817e76cca62109041a6d3bb5240628d1f41b655f373ba62a04bf978800fe0690fa06ad449818818e60650641840605ea00854340443fb06e801b625f006ba128419a96482cbb4b9d7d13e7f2a582414fa663066a8fd4bb400600630fb12308fe41b7e3b652f63a47706281db91fc19a701f062121123063843e8ed5873752e06bc4ea5dcd74f5639061fc0781844803d83e43eced1773652d47e5bd08ea161bd00180495d0f8703d418c3c848018e07c3f83f5e06cc54b11f56f121d4f85d58801b3d5eb3b306b8dbdc834615dacfb988d78c0215090185ba64a04b98b817b43a32a7d92c14f363c24fb8b9807048590f46018bb0f8062f03c5f0fa0f969bcc90d874380549d1e16dcd432961b045bc02ea500106ca94dd7e4eb13d5cca586c10db7328041aba06cd06062c873e22ea3e5b7ca43a057e5bad6e41ae156a0e03f24ec2beec9f64b04f98af805110ec0f90f30f4062d018b30f00e95d4811c56c065f406bcd6801b315bf3a7b87c64b0472b5cba6109050ca986c1 (cond (Nat.blt j 22) 0x5ddc2988bb6ffb1e8177c005f41a418c5d019370b806d0b416d0bb064e019c5d45d960a70a8458f818f3065c970087322055eccf99dd2d41961067eda8cd11ab10c1ae0193b26272a961a059e58e616e9ca8133766512267d76a0a143256b538005a42dc19419340680b30630b2172171064f934b2065b81879062b53ac223f67763712333c33666446566367c33d13e0a056a002d85c82c85c18f45c4190189d6e50e8106af5dddec456bd6b9ea9f64b044ef73fa9e8106cedd95d7290e810fa22300192e1630b116c0623614e343c07967176363106ce6176dca8113743ed8eca7a0400ab06016316016c685a42b5c0aa064ac5a98c418e6064d4e8589c029d4d01007532605399ee8192d67e67d062892f1381ad12fd0dde98013d0ab0a7169071355d82064c8192c4fa7b90029570649c5984f02a8595407031ccad86c10dcb73805e892e5d91fa0db4fb802e9d0413ef0145d20a607e13b0a1605885842951064f41b7c4aa87b943a041ca05fd0638c506cd41b3177518ff436e9ce016257764293ed0da7428059dd2af6bb25e81062f1de17a018b07e64a3004f44fd30a1062fc192811dc4192273a942a05eb8dcd3bc18b80097535040137063e8d07a07d404e58944ccc284d019bf0649418bc4b4ec62109041a41ba906ced5a19bc18b3062d5990dc12be9cf18ac16a46a04ac12366d 0x400c21351e612c0034dad400c7a1c9c00c2ec1a8ed000c38c196b003066b4ebc00c189c8000d012a6ba00312c1e853d0031e7686cc00c49dccc00c272e003554ec00d3102b4009f102f8014767e0050b41bb0a90040b41baea62109040087902a9afc00c50020ae0ac07c006d0d6a725c841b3300ea945040286e03e5a90b1b71b93530fd10798a952a1efdfe5c95c841a869003fb294106a6a826d5ed7bc00ecb750400a80a6186a46dd2065dc2ac3d86d480f52c6d01d929c19b167a6b90b900b5424042e5edcde0036e14014a66a46a517f5f437e5ab0e10028431b31a71b167e146b06c99fd04dbe5148191bdd417e541b7f59ea4008c3e90040a7064b401019713a400607f6e50050ee5bd0091ae7f90080790dba63804018300ba965040101c260030709c02e9d941001cc69c6945e43a41ec1d468d9c06905f896710b87418059fc1bba6ea6aca87e64b06a1f192c10680689c19676e6063f818e46b816d0b8731805206db773faa2817760dc8758061f290e81005e8193d06f0721a306906d0e117617317d06c0b90bc17c0e00ad065e1d06edd395c67e0ae5c81c1b7106db5ec50e42bd9846a8363a4fb532a61b053a1ed81c6b063b9e4e17c1824626005ec1b42e82e01ac5e45e81b6b7af06ce4b43546a00a752405b90029cc801423060ac1829)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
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
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 1 3 4 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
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
