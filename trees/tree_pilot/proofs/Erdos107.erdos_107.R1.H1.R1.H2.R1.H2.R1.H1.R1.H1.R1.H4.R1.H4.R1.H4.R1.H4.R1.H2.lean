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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,false)],[(2219,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10029c2a610e01002942a614a010028c2a60c60100400fedb5040000009f0403b6e5410029003b2e5410028803b2e4c1002800372e44100707e00cba9104007100cba8504007200fa98404007006d00ba98404007600cb97504006900ba87704006700ba87504006500ba87304006900f987504006700c987304006500a98710401c03b2d8c100800dc9650400ae00db9650400ac06200cb965040084002a5f00cb963040340326184100b0a500b98610402c28c02e5d84100900a976504006900d876104006700a8763040065300261d9410018ca0098763040000010f0402ea15c10000000fc100a9852040000001f040261d5c100400cb947040000008f04032e5141001a402e591c10019c02e591410019402e590c100a00a754304020029d5041006009754104010021d50410000003bc11c01d9508100000003c10087633040000002f0401d94c81001b80250c541001b00250c441001a801d0c441001a00190c4c1001a4025085410019c025084410019401d085410018c019084410000001bc100b96030405c0190c14101500643030405401908141013006420304044019080410100064105040380190404101500731030404c018c404101100531030403c014c404100d14010c41410021402800003fc1004310304000000cf04010841c1004003210704000000bf0400c84081 0x401ee1afba87609040133fedb409040131edb8409040072edc640904012dedb640904016fecb64090401f81aecb964090401bc16bcb65409040068edc630904022a167cb64309040064edc62090401ee1a4cb962090401a2cb95209040224fec420904022273b710824100883b2508241007f85eb2e508241007f3f9908241007ebb1908241007e04cf2d908241007d86f2e590824100eedc61090401b816ecb961090401a0167987610904016acb95109040127cb651090401ebfec41090401e9000005f07b71042410079bb2504241007904ff2e5042410078839aea504241007832dd04241006fbf9904241006f3f1904241006ebb1904241006e03cb2d904241006d85eee5904241006f7b24c4241006efe5cc4241006e449a61cc4241006dff98c4241006d439b2d8c4241006ce614c4241006c46a7f90c4241006bc69ff10c4241006b4697b10c4241006ac68f710c4241006a46872d0c42410069c5ff250c4241006945f6e50c42410068c5ee610c4241006845e65d0c4241005fc5dfd90c4241005f45d7990c4241005ec5cf190c4241005e45c6d90c4241005dc5bc3e5950c42410029b2d884241005bbf1084241005b3b1084241005ab71084241005a32d0842410059bd908424100593990842410058b1908424100582d9084241002b43f6a6201002ac3b6a6201002a42a614e01) (cond (Nat.blt j 3) 0x402b217eedc97690402b0239edb97690402ae2bcfcb97690402ac2baecb97690402aa261cba97690402ea174edc87690402e822fedb87690402e6ecb87690402e42a5cba87690402e22a9fe987690402e02a7ed987690402be2a5ec987690402bc2a3dc987690402ba2a12a6cb9876904027fec98749040160fedc6490401fbfedb649040260fec964904023e13aedc96490402e4feb96490402e21f3edb96490402e0276fcb96490402be274ecb96490401fbcba9649040262270cb976490402a2cb876490402a0261ba8764904026aecb954904023dcba85490402771e1edb7549040275ecb7549040273262cb975490402711e3ca9754904026fcb8754904026d231ba8754904026b235c987549040268fec65490402660f4edc65490402641f3fcb65490400c888026194c1009809e88c32e5952410098888eea1d8e41003abfb718a41009d0697b6e58a41009c88a3b2e58a410089b2e5cca41007e6ea1cca41009b088b2e58ca41008832e54ca41006f72d94ca41009985dfb6e58641009907ebb2e58641008b07b6ea1d8641005c7b6e08641008f87d32e588641007cb2e548641006bf2d948641006b72d8c86410059ffb6d8241006b3fb258241006a829bb7258241008c0587b6e58241008b8793f2e58241008b078bb2e58241005a72ea58241006c06fb2e5d8241007c32e1d8241 (cond (Nat.blt j 4) 0x100fc2e4f18ac100fbae5710ac100eaed9710ac100faae4f10ac100e9ed8f10ac100f9ae718ca8100ee6a16d0ac1004f696e60a8100ed6a2e5ca8100ecea2dd4a8100ec6a2d94a8100ebea2dd0a8100eb6a2e4ca8100ec61ce58ac100fa0ebe1da50ac100eb61d650ac100eae1ce50ac1005fcea61e594a81005f5ce594a8100e961e590a8100e8e1e58ca8100e861e54ca8100dfe1e50ca8100e8ae4b186c100e82e4b106c1010910f25068100dc6a2d906810108e10a586c100eb0dce1da506c10059dca59468100dbe1e54c68100fece8d509d86c100ff8c6dd028100d8ea2d9028100fe8c69d028100d961d2582c100de5d52582c100faa10a582c100fa1d0a582c100cf61c6582c100f96106582c100f8dd06582c100faa0c6582c100fa1cc6582c100f994c6582c100f90ef10c6582c100ef5086582c100f81cc6502c100ed50658c28100ef0ed10c6182c100ee8c619028100ee0c615028100eb0ce5509d82c100eaccdd505d82c100ec94c5d82c100ec0ea10c5d82c100ea5085d82c100eb0c5d9028100ea8c5d4828100ea14c5902c100e98df90c5882c100e90df10c5842c100ad86cbfb725a4100cf09b7fb6e5a4100ce8bc3fb2e5a4100ce0bb86b3b72e5a41009d499fb6ea5a41009cfb2ea5a4100ab898ffb6e1a4100aec987b6ea1a4100ab08fffb6dda4100ad3fb25da41 0x1008e6a372de810139b727f9ac10138f723f9ac1014d2a1ff9ac1011e7b6ff1ac1014c21ffb5a81015911d76e7b1ac1013811cf6dfb1ac1013a365fb1ac1014a361fb1ac10149aa1fb1ac10138aa5f71ac10148aa1f71ac1012faa5f6dac1013faa1f6dac1013f138e61f6dac1011876fa61681010ff6fa5d681011aeea7196c1012d6ea3196c1012cea2e5d681010dfb6ff12c101492e5bf12c1010cfb6fd92c1012db2e7d92c1010bf6e7b12c1010b76dbb12c1013eae5bb12c100db3727992c10109f6e7992c1012ab2e7992c10108f6e3992c1010876df992c1011fe61f992c1012ce9d7712c1012c61d7712c1012ca1db6d2c1012b5d76d9281013911eae5b2d2c1011b6ea3192c1011dae5f192c1011be61f192c1011cae57192c101286dd7192c1011fe5d7192c101186a1ed92c1010fea16d92c1011e69d6d92c1011dd1861d6592c100eff6e790ec100c8371b90ec1010d6ea318ec1010fae5f18ec1010f2e5f10ec1012910eae5b10ec1010e2e5710ec100fd6d9710ec1010d2e7194e81010cae71d0e81010c2e7190e810108ea16d8ec100ed6a5ed0ec100ffea1ed0ec100ec6a56d0ec100feea16d0ec100fe6a2e54e8100fdea2dd4e8100fd6a2d94e8100fcea2e50e8100fc6a2dd0e8100fbea2d90e81010b0fce1da50ec100fc61d650ec100794fbe1e594e8100fb61e590e81))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4ab82a1d4a0153f6d4163167682a10ca010fec988042bc37261601591dd0f003b2514107e5002590581853942b052d939803190c41128c97e64b0721f992c10dc9758076ffb2281752961b0419ee9718ec1a5b942a04294c86010a521080590c8424100c8c58cbe54b4f8cfa464c74bc3ed20a9dd015a4c880325914100c96470437250e0113f26f3bf00db9840436e1d6013e7b87c64b04a816015c92e0bc54ecee4c94dac1909ac4ec3842fc19419c9f41982a54c6011802614dc10662635ec4b03f5985e64b043c04f81b1700a83120436e8c601015b0ecde2eb2ff1357c9dc9e4f265103dc3b41ac2d490db531806d7250e8100a5672f04d3acbf0b0742b82e84a943f4200a96438054a1906811ec2aa2ac0a8721804036e95010fecb5805ca5906810db521806d725ca8100a84ba55814f8f3902bf3a92f748026190c126c0a874380432a76c2a190e010e847d009f4b94b30e948d5390afca0fdba38043f6e9601bac943a0460fd985806eb26168100fdc9404037260c1011e94d0af49d43f72ea012b200fdcb4043f6e62012e80fa00a875404de4025d80c10a87538048e42a14c6010a854380616590e8146d46b985c64b042ac3f726201012fd2c76ebb26c100abfb7ee62810149d2b76eba62c1014972eba62c1012a76fb2628100a9f6bae6281013feeb7262810128f6fb25e81 0x4288c80fa87e0ca10d91910064780372e1813a713b5bd3ab60321d4a01515254c49a8a999e95b55ad4cc6e06c06d32df98ec13c2e50ca01a5b842a042dcc8601342bc2b82a94adcc681cbe975a04372d4a01018956f0398d9990fecba804efc7b533a12cc471379343d8cc41dcbd4df4e2e900dcba4040372a10100ca87304372e960106506ba5b873a05a9cbd0bb0553f53d1aa2f73fa62812bde97f64b04acbe973a0400bc5fb5b233c3b61e428de002e1d4810dcb75805198db802ea5cc10ea32506b2e93710c8741804af0321d4e0112374407a0654ad232df992c10dcb31804acc05f30b433400dcb8404dbc3fceb5932b871a05f0dcb3280539b2f990e81017b956682ff22b4c007c11308000dc98404d916b805ea3e937357d3690790725200097647057ed1a8e98e90e814952e51f82a594e0100fecb4041cd30aa2fc0feb98805888594eb53d82e86eee1710ec10600a963280436e14a01852941b04506f1fb23f0753218041d484201321640b04033d57137fb87c43b04bb82a1cc601016ecd901a8ce8025d90c11a30fa8758042a82b03721d60156d7c2a8b94b8c1ec2b0a4fa0711f50ae2fba9fec6a042a1cca010db985804d4af00ec645051b4c9d9068133e4e3537642a056dbfec9a06e9710ec1077016b56bcce0cb85e028028960a12ba0a32bc0723260a9743804026180c1) (cond (Nat.blt j 8) 0x436e60a010631b6b8c653a051dc008ef8067e6353bf4270b2381ed3ad0e4fcc5c099c29ceac3c5ae118d648f3fb06006100b983204c08753080421d4c601087532805ca0db42a5d4e01370360751960b04a8dd0fa8318046806991894ba0add4681839642a05e00a832404c85502c16c03b36726290a606f42d40f9c1ed2fc590dfc395ab10dc372e9e011402ea1c413ed06100b985004594de9d6590e811621bf00eb99b58904b852d90a106a3e20764ba13f37a0e06a743200ba9530509c8d42cd7dcfc41b44f44fc1fc2dcddd3ac3f058296d90e811610e31765615220b9539642a043b803aa1c1f41990908c92d8d897d98c003ad90c1b9e643a041e47b09f01d01e0332c22a32613a07375b943a041b806655fc3a64b23ba06e1373720b83303361463e2209338285b81c4c32b741a04d0198d7e8e901dc1812c0ee01b04d4dc02d8cb8cd0cf168c7a09d002e50d0160c0a87418042e1d06013bd0dcb82804372e0e0100b983004cc036a0c60116506882b741a060edd0a812af0a82108042a0c86010be018dcde15dd5ec306b50fc888090a04a41293ac6731fa0b51fc12a07c18d88cb0812b85b973a04063537606948fc07f8707e4a212736232e008743404021d4d812705730b11b800ecb850616e50e810dcb85804062f5e662d0f0370063311f028ccc16bcbe0e91812133c (cond (Nat.blt j 9) 0x407266f34af6e54a106d06e16d07566a5e13632c414323f23b1720db9738047ed3c8907917401c91c8829d2b4d8421cc8601739642a05ef47905a4f07466c433425327640a0556a56ba4720adb73c42b045b02a0c82010db7318047d139c214c860132a16c01bf1be90f5ba41fd295aed1dc18c19198036590e0100ed965046cc032d914162d5f50684780fa2e21bb1601671c80670a00ac7c1ac406a218640a041e0d951a45f42e5d4a015006f46e30796f607847f13d065068427ec6fe4b05887b1bf12c16226382bd1b65f0328641a0436e0ca010600790a506b0964328056b036e086012f65f90ec1d9ecb7a042e5cc601b75c43b050f44e216590a810c214842010b21ccec006c219640a04b12a0db921804b3300109c1a44d100d9752804ae149d90681527640a048d036e5d6010a8520804ab216e4ca81a5b932a042c0593d0c84241120ec6f43b06e318ca81011919e90d8036e60010fed9880403b718411f11f90d97328043fb6a2012b9da9ec6b0436a5d60101a81acd60fa5af12156e33800cb6430401d4c8c120973d3e0a5906811bfb19024152c1e81e40db653804365d4e0153057447a6c36e5ca0120d9406ab6e938014c85417365a6532641b04ca59068156332d0ef00654030545d902815021c8420116306d2fc2f42a047247c0d97518046f4042c3e41802e60881 0x4188183e005320104b195f1480025d4c8112e0db9538059c8daa0a550681174444e60ca546c1004b53adc5ff4b77695250b9743805149f8cda97c8ac04c91c1281d4a582c1fec95490513f8b8c953a045b85a04c4022b321760b044c8e8c03190d0108b311a97b004f33730db932804025cc88101dfd4a17d12b01e8d885b1cf0d99cf93e8798183a4ae06d48021d4c010740db853804c28cf0ea841664ee3360db9838060e5d0a810148c2e5d4e012c036e5d015e143f083f06012e036e0c60113947bb85c64b0406b662d07100182e3a0104f1b9c3fc00f427bdaecb7a042f0037d0db7538044e0be04d804af4f773b0f156f076321805bfec632904032d8cc15e0060991e91e0cb84e01a5b72a4e60b20b34ea16c476005321004d06e1ee36ba5b743a043fc2a1486016aa6a847f2f1349a5b973a04365b85db73a049bc60039c3a25cf18ac1d8ecb7a0763b25e81b73c62b056981910d804e94b12f91ac859742a0400e11ad538742a05ef5acdabc8c57a3fb188241753962b05d4f18ac12ab4ab2f3539742a043654c60100953120767b1d6810db931807b1fd92c1331011d19e5fb96a1180bd83e1d0e012650d8743805bb8be12c04c9cb41e89b09c83fb606010fed858041e8036a048100da8520769fb1ac13bf2f10da7538040369d50177f0085434050d03694c6016703294ed8ac1)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x114ad9d64842812b400a542406976e4a81152e9bb007722b0759321a047a5db93a06977192814686b201db86a8db94a06976e528127c00a543404190aa407f476a7f15ad1730fc3e914fb55854fc9c0be9d8861036e50e017394fc061e99b9998d77f18d98a24aac749cfd42e687dc94a0407ee7f15aa7670f953e26d00c964304bd9cfa617d92c13e85662ac16e3e4378243b6a160115f8c40db9748043e5ce4b80aacb30988e4f287db64a04187363f019b0ed14a09b805a326666fa8db97a05498eca165d0e8103b6be62c1edfcbaa0436a1d60157300da8182036c727edfcb8a061f6d0e810ed87580405785300716644fc0ea3b2087432805eaced5eb55a44d44d93d467a71f62f707d00b97520436a14e010da7528043845f8ec14909c4021509016ab12126b01ea15901b58f93c93d9880ec8ea1a4f4532761b04ca14c681008531204ae80214c9010f4089ac1885e0f9018ccd819001675253a30fb1dc335ed97539045d8e91c8dc853f1a910ca586c1263250cc036e5d812e836a1a962aec9f64b052c6e3250e811a51a101c90584df54bcddc85fb37b00953200436550601009543405b24ee8ee036dd4a016f84f30a7fec610904291d4b186c10036e54a01a8db95a054a5d06811796a83e7014f04ccca54c681829531a0511793b013e6f13e433a014e418696254b91351361373bd 0x132a23c0af528741a04ca1d06815f91a927bb8c643a05ee4bfcff0bf81801880061e018766211fb5b914b91b84bb15e5fe159d7a4da96943c15a5fd865a35713ad62f060dcc948e4aac7a90cc92f00655f93753e132e589e50bccaa106810dba32806eb190e8133d7b53f6016d41874061c97f47dcb81a9daf4ba15d5fd14a5fc8021d4c8136557e5a062a2ba3a85b000b98520498c187700a875004192c0f30fe33442c2ff0ec985804bf5d5bd5f136d3b90dba75804c9432f32be53b842a05f88fd40061b56b9ad8cfd5e96a98903bccc14c819285683a20fa5661a9ee50e814c29cc860126c4eaba7c64b04abd4b54fcbfaeb25ce81007ac18355f15a91b737d1c02e611813ea6e07a76fe1fd2683febac642a0486a102810dba2180401e60618c18616ac2b75647e35323355703265283785fa2761b500fec6504aa54ec6e423e57a273847f2b02ad0018615a22a823720a111fad7190e812ab23b2ae321740b05cd4b90f983015fddf8b90efcf94b8cbd54ae1068123800183c1bf57d3f75ad6a532e5690b45f342553566166f3323214e582c177b7793be46c231a5b943a048a80294c88100a532404af08a402a0c9812bd2e51ff2bc2e46702b8852961b04cdc02e1480100fec95041d48bc8e0bacdfc36d4c2010018225bb6f54ef6bd6f34c9f85c4ca214e58ac12b229da5d650ca81) (cond (Nat.blt j 13) 0x4ba8885d6d90e817ff5fa3677a21f81203620bf0f7063b90e85c1fd7b7f2de814370ed752805d76d0e810018ac666062a88fcd22c3917f700c86430402190d81063f081d1f83b89886c44b11e8187416b3e40bf0eda8080418f457b477065804b9ded4ca586c1008e840ea853804eaea3b2de815e147512700e98ea0ea57800007630405ca0193d3a43a67760a85328043ac07ed5be0b572201fd8187d2331ff1a84750ad402e51a47bd1c436f5091cc2e06806905bc68806387f5061fc8c826f43c2e11a02c0e957997a069ce982b037e9102f05324181f87018ddfd0187b061f88c4e0b74671ed46f0af3a45e55e77ec1fd1a64733a50ab0db984805f9c183c5a657e3380ee191c02a1d42010b90a8751804c836bb262810790feda580402681780b016717c17a0018a75e86226f063e5e43bc3795a01031fe19f9d0a822772782e53000b837a3770057af5b00b73780018a40628889c18e263b3662eb3b97e677e1b01f61fd1b27b01fe5b51b346f4fb0c01d4c4c15b822a2212311f426b018e423785f32283762353f3018a818a12245e2062a500608dffcbb49c8021d48813818286e96375f15bd3b53722e75ab347dc95fb15f89de86b46b07c86c0bb87e46f5eb9eb001d900812b22e20b97328051a46c05e51849fc7806e4c8c6bc861d028100187c5bd5f76e55ed36e5a90f456d575 (cond (Nat.blt j 14) 0x4036195016f16ad064a01d90ca0137b537640a04c7390c8424126e217640a04db08614c2815224fe113f17273009732404025c84812615704f426b4664600628c9bc4cc026512e759632a0436a086010875218055d9485902c101aa818ee7a26e4632063f5ae9ffc19351418352a127d23823e137206a89d84a45a044f6236729631a046bc18286af06175db63a041840063ac032d91c1060c4182d060acda803f191411f126746fed7fc6b05e740063e8cc818b36e72418f24fd00a9743060a5cc6812e056922d060a81826a96dc4b0769ff12c1061c0067e0639418f506f2cdfc182b0f37e55ac12e17a1d4b0183707533c2253eb2a806200853260418d1941817fd99d9cc57f01ef3621206a3061c10dc2a5cca014e60a975280710c8424122e2280018e0679060c88805d4de818260ee7e0832941b049bd49036a0ca010ea8328049e84e50b90aa56d90e8176713c2242b4019d018ba062ec18b80656df0609599818a6403b08e914b2064b1c16f617c974ae0fe512c0488f292a8222a249f9eb18900062e59cc18b7060c01908e418a54b169b7818243d0064ad7597c59945b92b43f534af1213894a95f512566923163d4a30d974380466340f5a8db75a0418640eda83806a76dd6814fb0a9543804dad2887f04bc0062d03948b1f3fd005b08884a89d8d90da47e80623492943d4187b 0x49ddcc1fe9db019385003fb11c10629021a04b961dc5594bf87ddab55cc0066d5dd9ae0be94b018ab57c27534186000cb41305ce5fdda9c3e1cc6014a8008732404021cc8812ed7660a62be1cbe0be4be81a216a8321532b41b04ead684bb8372d4e01eda964904032d9441060d9d998a0ad436a5ca0173d00bc08061edcc1fb99f948818a157225bf9c91d80192c70d5762ac261975c43b048f88ac0064edbd10b1da8600fdc470403fb5081061dc19286e42b02b172c7ea67a4fe061f55b850619c5a9cf0ed803b710413928c723a2e085dc43a04bb960019366ef2e976506495b84ab4ab9ca5f9d9dd3ec187a56b0d8731805bf10d41863166065e5ce003fb10c1db6fc4b049c094a847e0d96538048d0ae88d8ba55ad101ba81931064b81dc1941875415a838402614cc106c6f97e1060f818fb402e8fa8187613e7f55bb060c018a26bb2a76ff50eb99c4c061c81870061b81c0037191413ac076210805de4737d3e30daf558d1fc361cca0116023147816922f012c52ec5a4e9d0fc42a40b4d96ec4b0697658a81012b10d05a45a80061e835d90e01060d4021d49811ef589cceac052c5281a0859732a054a5cc6811ec01aec1922063fdcbcad5e6eb7b3060c018ed068581866a75b43b042aceec186712f060857a05a819751b6063568061cdab09e0bfc1f9e0d8532804021cc98107b))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4182d069cdb9dbd48f5c8ca6e57ab1295715772bc2a02660f34686e30036d90e014f9063e06f001dcd1623709ca051e1064c401952366f1065cdcbdefc021cc48123e064dc1a6e067f81a26101a35060f818286e07a61b72f22af067b4ac8192b064a44915c0adc89c9e4ce4985aa95c81a2a7fe0f47f60ed75380559406fc2b4065a9ee89c577b44f00019ae091c9cbddcc1a34068b81a2a6e16b32b03fe2af064d08c8b91633c7232b21bc5e5064b1cfd3cc0065fddc8196c066ac6c018305646e0590069a818ff4433c2063f418fb0713fc4f02a42fa01cdddc4182f6bf54f065b5ca4bd4e2f6065ad58c1a69063f900da7318048f096e226406384186a7a03333fc0953218056cc2a5486012af5b476212b2ac5ec2ae2036e546011ea23323b65cca41009751006165cc6813220a851080407a432873c06406b060d0a98aa002dcc5014bb22d00b971305de8025cc40157d26e0019717a076406089ac8193e214d801cc8541068ec18f0a73b42b04029cc481062c9cdc183b17f066c9bf5dc46a9cadcb418fa0eda318052f9380036a0d0117f0a97318056917f89fcfa8c85ac0ed16a82956f8182c00196a066e14bc18ae57f7fb2f473173317b066b9be5db4193927820708699c9dca418f64bb4bd0ad17d5a30692ff320321322068a1abcca1d9d6a4bd8bbc186163300bf14b818ad57e (cond (Nat.blt j 17) 0x464661b163600a743405cbc182b068c93b8bcea36d9681feda549043b6a1e0101167567943b0da87380402a1cc810f372716b0a7521805ce548681061fc3b69ce01a7db95a0407782819ff0629018aa72c27473647c119b90d002a1cd013b737a061bde9dbfdebdeb47f4ba87fdbad5fc02e500c1061900066e4700a8752047e019fb0648d8889fcbcc18ff77a064bc1aa6065c50d86858a1e813b83b69d601a7db43a069f6d8e8153b62f064c800819ac00183b6f360708b90ecd88d6a4186d0037221977647b8066903ec3c41927772008753404dad4941c81c43dd7e418e033c5f30619defcdc87c0d8019604a252333936c7b101db0d9845418386f07b60668019a22be2655aa5a613d0f90ef00a753404ebc7d4d88192400a7322041bd7d86ac3d53f818bb3332f93323a900d8d27b3065f4197f066f1108aec98969c3d83b0ad8cc8183b2b552132b01e89ec8197e083d50b41921062dc18bb293c006ff7676fb26328f06980186941cf4372e8e01060c9ba9ec01a786ec10bf0ae4795ce5906812bb062f9ac418b8064c8197d068cc182712d1e67ff2e00f656f2a200ba831049a4a57a0fc00c7ad13a73977d7a772d1e6064d82063f818757694b04fd2be36242901d89ce1cb079419356f623e065e1cd037fc068c1ab09902063edd997b93e8df8076173772b1e4064d01971 0x4616b77047b0d85318052d4007452a6a46b6066a51e80073141968065a8bc436148601528d85ec4b057943fb61e01001bd6397f41a66062d4196c063a5ac434750075212051d53b9ae9af98a058c006889eec1b54317ec193006990192276f47e5dffccb8d47d66d3aa5e7065981a667e17eb4bb0609c6893d41a6e4711419640658178403f251415a4edfc98a04721ac6176d0e81061b85f977f6648ec07b776f06977546c4085f7064b01a60063f9dad1e937fb32a251e59a4e981a627bd7e717e4f1069a989c30dcb878051a45f157f45c8e407b5067197d41a607bb068f818fc39da51e117f93281d1dd99d8961f6d9681620064a4e8df9018ac7fc46e23a2370ed8728043b614a014dac11061a85e2176d8e8101ec0188976e36e76417d47c4fa4b41330e7068ec1a397e03663237b6063dc18bc1dcca506c16a1471143a52ac1861117ed1a9d658c681234064b48da1f6d8e8101e5b8064dc1933064c43a007ab753cd1dc47694af4f512e068d018f273f0e2361752941b04ae819391f2062891b44c518d7da1658ca8101ea1969cf05bd1c8a901aba0c1a335e84324f206a8418aa0923e83ab065d45c16e0c8ccf8b9405e73ec63b1fb0658007a6067a8e81806ae1ce85b51a5d901a2d3257ac064d418b2065b4f009875105fc57958d59e5fa4187d7ad43c2f84772a0067fa94ed0ac1)) (cond (Nat.blt j 19) 0x419b6069e91e54a91a599d5d54994ad4954b15e5580ae40099b00069d82c419a6201ae506af5c9d3bc2062fc182d56863f4878807fe0b0061d0188772606a8019a9401abc0669419a719384794ef52d14e01ab1158f9891ab818f65f413b0611340607aa0a7531805b62167d0feda780436a14a0157501fe9e0ac00db98204ee13f022c1abf0668158539558d3f5107040ebc4c000aa0a9064fc1aa16384a256056206bc418fa106fc34e21be00b974504cd0eb401bd6361ed563066bc6f800a73ef10193c069f91fc1af2064f818b55a17657672b40a94328041b26432c61b040069a42901939069ed8c81ab2065e436e50a01062c54e9d846d003250c010c1967002841a66065d81ab506ab5bdd2fc55e3069e98bd4dc21b21d4e018af0028019ab07f498b87954d94e802615141065f91dc1ae606ba94dd2e46e89c46e54f52fd4e819a626a53b5651bb4f11bc17000dba52048c939d6f88a807eb07d3dbcc1a6d06ac5af41aa9065c81a2d5a94ae1b23aa525069f8b20a1c9bc31b3066914e17844a15946e821721254e7061f44a4006aa19e01ab02f510186e001ed4cc6bc6b1d4e50ac1062c0df807e70792c9ac6b92a86bd2e419a04e25345bd124561a5d963a046d400777e524183b0689d2a01aa31ac4ff069e05859432a05688e8c1aaa065ac196d6245ea6b8674062f0484747c0fa (cond (Nat.blt j 20) 0x15c2e99f818a2066cc193642a5135206f07ea5a91d0b433216ac73e729531a055bc00ee0a075e436152559f01934453f9bb9fa01e8186406c89cc01afa6488d5d81aef00da8720474c1f9db5ce41f763b256816a84f3065e8bf13ca54b106c10018380ea43206bd916e8678064c0d4fa6ea7e4701ae5554ece33306ac4186006290f06af01b6a4ef067fc2d4ea06226da5ec4b076bb256810da871804193b767953c42b040060cc1dc39484f56e5319cc192b06bc5b8d3a94c9902c123f21ef95f4f4f50ae061d836e5c6011f856b06b90fcd62f4a85dc4b069f6e4e81062d419376eb761719320a042a1c420101098182c06ba894ef142a0187037f66c060d0192406bc9c80187807e0ae06cf80060ad094d06f0bd30466b060cc192306ba5aec1af16ff061dc80db9418041aae066d53b458819ab6aa4fc678393842c8f1f80da872804f7274bf4e24e1002e8a0b906b98506bb95c018130648023be060f99c9ec049404210b90609c1ac8241ae5113a81aed56f7c72ab48182f1f51f6063fd3e53cc7cc5e81f834e0523270267272a5dc43a05cb01968002dc18251c1a463ff06b8c24e806bad5b5d14aa50060b47cc7d13dc7c8d3e47d4809c8192b2736e1001a7b0b60678467bc3fe0639018325b056d6644ae3ed7a81e71fb4f000c6436054f4dc802614d41985c43b055b88f5dac19b8 0x10020ca42a0032cd3b00034c1f001031b900512153a005381e8010f16176e528100223300192b0687bb0050689d6d8014b0096217040103e56c400c3e16b800c197d0036a400306d9000c1aeb0040627b70030669c0081b2700183e0600f006bf1b521)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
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
