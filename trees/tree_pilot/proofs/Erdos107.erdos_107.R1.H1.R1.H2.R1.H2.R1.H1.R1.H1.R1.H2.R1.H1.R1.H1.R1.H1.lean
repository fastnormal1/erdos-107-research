import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,true)],[(3021,true)],[(1930,true)],[(2219,true)],[(1110,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003982ea10601003f04941d9506010048c1d94c601002123002e82fc2ea1c201002f42ea14201002c42e9d0201003c43e81d950201003e01d94c201003a81d90c201003d01d948201003981d908201003c01d944201003881d904201003f82dc84201003f029c84201003e821884201003e01d884201003d825484201003d021484201003c81d484201003c019484201003b82d084201003b021084201003a81d084201003a019084201003982cc84201003901cc842010038814c842010038010c842010038403fb700100500fecb4040102f403b72d010000001fc10ba00edcb20400b800edca60400b600edca20401803aa610100400ca984040000003f04032a600101100ca9740403c032a5c8100d00ca9700402403ae1d0100a00ca87204020032a1c010062c02ea1d010042402ea1c81001ac000023c100a98710401002ea198100000027c100ba864040000000f041880261d941001800261d54101e00987450403c02dd510100e00c6540040300259500100a00865440402002195081006008654004010d007654404000000af04a00765420402c0261cd4100600765320401001d949810000000bc10076524040000001f040261c14100e0062102040300148400100a0042102040200108400100600321040401000c840810000001bc10032100040000005f04000013c1 (cond (Nat.blt j 2) 0x43c08ee61cc8241003e2550c824100bfeda10904027fb644241009932ea44241005fed51090400ffb4c4241006988fc3fb72e01008f43b726201006b43b6a6201006808e43b72de01008dc3b729e01008d43b725e01006dc3b6a5e01006d43b2a5e01008bc3b721e01006bc3fae1e01006b45bc3b6e1e01006ac5c0372e1e01006b03faa1e01006a83b6a1e01006a03b2a1e0100698372a1e01006906a43eea1e010068869c3aea1e01005887ec3b72da01007e43b729a01007dc3b725a01007d43b721a01007cc3b725601004e07c43b72d201004cc3b6dd20100217e005c45d82ea1d201007a83b719201005c82ea19201007983b715201005b82ea152010068c3add5201006845802e9d520100216d005f85882a1d5201005f43b195201005ec3ad95201005e436995201005dc32995201005d42e995201005cc36195201005c432195201005bc2e195201005b42a195201005ac5d035d95201005a45c831d952010059c5c02dd95201005945b829d95201003a06843b72ce010021630048c4a02ea1ce01004982ea18e01004902ea14e01004882ea10e01003d82e9d0e01004d84fc1d950e01003dc3f02ea1ca01003e82ea18a01002c83b6d0a01003d82ea10a01003a82e9d0a01004a84cc1d950a01003c02ea0ca01003902e9cca01004b41d94ca01003fc1d90ca010038c3a02ea1c601 0x1008d9094c428100de08a10d484281004effb6a5641006e3fb29d641004dffb699641004d7fb659641004cffb6a4e41004c7fb694e41004bffb654e410058f2e194e41004affb590e4100bcf26190e410049ffb654a41005e0cc7e61d0a41005d8cbf661d0a41005d0cb7261d0a4100780caf261cca41003f7fb54ca41005b76610ca41005b0c9661d0ca4100b866190ca4100783e550ca41006fb6550ca41006f05ca6150ca41003bffb6a4641003b7fb694641003affb654641003ff2e1946410039ffb68c64100397fb64c64100ab66194c641004d0bb661d0c641006ab6550c641002f7fb648641006a0b9f661c864100698b97261c8641002dffb548641004dcb8661d48641009f66194864100490af661d08641009e66190864100693f95086410068bf55086410068371508641005fbe9508641005f369508641005ebe5508641005e365508641005db25508641005d2a5508641005c83f261508641001e7fb4c8641004e0a8e61cc8641008fe618c8641003d2614c86410038e610c8641004ebd50c8641004e3550c8641004db150c8641004d2950c8641004ca550c864100197fb6a4241005b49bf7261c24100187fb654241005bdffed540904016d0bef98540904016b0bcd9854090401690bac9854090405ffb64c241015fed53090400fe0b498543090400a423d9874209040)) (cond (Nat.blt j 4) 0x4aeed3214a8100ca6cf214a8100aded3194a8100c96cf194a81009aedf290a81009a6df250a810099edf210a8100996df190a810098edf20ca8100aa6d314ca8101084bcddaea0a8100ffdd2ea0a8100c8150ea4ac100a990fe1d258ac100bc90f61ce58ac100fe90ee1da54ac100a810e61d254ac100bb10de1ce54ac1009ee10e54ac100fc90ce1da4cac1009e10c61d24cac100fb61924cac100be0a8a1524cac100bb10ae1e590a8100ba90a61e54ca8100ba109e1e50ca81009b1d2194a8100ae1ce194a81009a1d218ca8100999d214ca81002a724b546c100af21cb246c100bb8fe661f0c6c100b8950aa46c100b8150a8c6c100ad0fce1ca586c1008e0fc61d2546c100ac0fbe1ca546c100eae18a546c1008c610a546c1009f60ca546c1008b8f9e1d24c6c100a98f961ca4c6c100e8618a4c6c10089e10a4c6c100aa950a4c6c1009f9ca194681009f1ca18c68100881d214c681009e1ca14c681009d9ca10c681009c90c9486c100ad6152842c1009e950a842c100ef25288428100abc8821524c2c1007be1064c2c100a815064c2c1007b0e961d2442c1007a610e442c10098150e442c1007d214a442c10078e10a442c10099950a442c1009dcde61e54c281009d4dde1e4c828100e909ccdd61e48428100e886e9d208428100e809d55208428100df90e084281008b10c9442c1 (cond (Nat.blt j 5) 0x40079c96dc5b040077a96dc5b040075c96da5b040073c96d95b0403abb86d95b0403abb86ca5b0403a9b86c95b040377b7ca95a040375b7ca85a04036dedaf54b04036bed9f54b0405a7a8edc4a0403ba573987d54b040379b8d964a040377b8d954a040561a8d654a0403b256b987c54b040363b7ca94a040361b7ca84a04033fb7ca64a04033db7c964a04033bb7c864a040339b7ca54a040337b7c954a040335b7c854a04052d363b8c654a04052b331b7c654a040529a7c654a04052737a533879654a040339b86da3b040337b86d93b0403bbb76d93b040335b86c93b0403b7323b76c93b040331b85c93b0402ffb75c93b04033bb65c93b0402fbb74c93b040366874c93b0403b24fd987c53b0402f5b74c53b0402f3b7ca83a040339b4ca83a0402efb7c963a0402edb7c863a040333b4c863a0402e9b7c953a04032fb4c853a0402e5b7ca43a0402e3b7c843a04032e4e7874963b04032c4e5874953b0404a1864953b0403764e1879643a040326748653a04037c543d92b0403a6954d32b0403672b3b76ca2b0402b1b74ca2b0403632afb76c92b0402adb75c92b0402abb74c92b0402f6874c92b0402a7b73c92b040360873c92b0402a3b74c82b0403684a7987c52b0403664a5987c32b040335b3ca82a04027bb7c962a040279b7c862a0402bfb4c862a04032db3c862a040 0x6a1b24ec13f658c8641962d51b04218c8201471335005b90a0ec96d54b050c9946c11be005ad3f5156e0fc93280554723aa3b656815eb56e3f9d9532190520fc9538046dc6d42e990a014e3007432606a3b65a815bcd964219043f259201ec96519042fd68518f72544241932d51b04aa6a3b64e8153d014a12f98f0dcc98c02a195415be62914fc13ba99724ec153e011e054620e20be0624bb4ec42e3702600e05745bc0fea64807724c8641a64c93b04042433c0fe4b75ae3b40ba011f7aff72a81011efaebf66c1019d51e6ebb72681010d7b6be62c10178d0cfb7ea628101787b3ea6281016ff73ea6281016f7afea6281010afb6be5ac1011afaebe5ac1012f509fb5fe5ac1012f7b1fe5ac10118eebfb1a8101186ebfa5a81010feebf25a81012dedff25a81018e50f6ebb71a81018dee3b71a81018d6a3b71a81018cd2bedfb71a81018c52be9fb71a81012aedfb69a81012a6dfb29a81010beebb65a8101296dfb65a81010aeebb25a8101286dfb25a81011fedfaa5a81011f6dfb61a81011f69fb61a81011e6dfb21a8100fc6e36a5a81011d6df6a5a81011ccefedf2a5a81011c4ef6df2a1a81002bf25bf96c100ecfb6be56c100ec7b63e56c100ebfb5fe56c100eb7b5be56c100fb6e9bb56c10028f25bb56c100fa6e9bb16c10178ea7b7168101786a3b71681016fe9bb71681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x15f266f1710fd0aa183fa58a010f2064019b401d0c9012ec2380b30a3a85c93b04bf406eb5ed66a0b34f00076426058fd7898c51b47969f255281229f2592810a3964d53b06593b4ec162147100d532305794bb018003254d413a95d394cbdb627a7c962a0401bf2eb6610aa4e707f344f44c57fd78bf94c864107f4e024c88c998916de9f250a8138f006f13893e829d39028c80e400c9655041efb2594a41204e17e98b16f403fb55414a107a4bb781b4bbcad4acc8ac03f2488163663006de53f92b04bfcb8f25394ec15af1872001b50a04bd07906d56700ca6510564d8d96e4b801f4ad8ad18b17f90e97247781d3b2594e411315f35eb0744b54a52fbc94d53b056ac3f250a01a8ed94a0650b546c1001e52db72588641141b005a15292fc4241fcdc93109057a77254c6413720003aa19410b8065066962d31b0579418a99314ec1a64ed3b07714c86414a85a736cdc653190406a506d4aa3b63b01401d90d81090c41a90ed0dd43ccf55b8b5eb3673818928cb9d25767801a03ae06b4a86be5fe109f055f236a196e9f3b01d3f5d005fc1a929c18d754ecceb43f25520119af17f01d0c4201279dc95219057b8d9b72594a415b568eaf6590c6414f75c01a30644a142957a1d78cca7c963a043f258a010d5b1580af50a58076320804cf0042f42b562a8ed54a045f909001d8c9815bd (cond (Nat.blt j 8) 0x10a00b8a84c53b043dcee8581a8b19394ec150023a12556242c47643200ed95704037258c137e37c36246207462d67c642951b0459cbff19354ec1015cc4814f43e46e58c08cc037194416ac6b64e463563906fa7c953a052e52dce9c3ac6b51d403724cc1a74c93b043ec1d0c820109bf56b43ad2a0053562a22d6a7315bd5b44fea1b656c1c65d93b0719364ec162f532910b054a7197646c13a0428651a059bd88a9f190a81a8ed64a0590b646c1014adca1888f8d58c6a403fb694156400da853043b94ad0c428d7c8884b519ed9cc7792a529d3f538c2ec5e42b9a851b4da73c92b043fa9ce01135167dc652190618f64ac132f5e8a86c95b0405fa399b43a1494037254c1242850e0be19e92d0d990ca546c11b75faa8d943a0403b71f94275e80e45210b52f3a74c92b053c0037248c173746107b0af43f481f19a4f841f58c534270d5d02d004fc1f65340e14fe0ba17a282b9b210a909179510cbc01ed9a0f801f18c12426d964329055c82c805f16f70054321042f93ec43598d8f41e0bbcbc59c57d17812b42981c02801f030b0a86c53b04288290ee02cd3d0cd828d8e1301bd17b801d508416600752ec66e298e8ff81c17956e4cd92882c41eced804f56f20c2e93dc2cc29d7d052599d7a98e51d4a095b01908fcf01bc53d17a403fb65416650b84f50b10a547320f247ac7637 0x4cadc8c67337313e5365c65d92b04ac130da849e8584035948c1523011d918aa0b646c15af015c159aa365528167c007f85e56d8b2475204fe7ba4dbe0ea9cb0585598216b4ea26a3f80b46ad0b501ec123a94bb12d0d1cd6bc4f8cfc036544c16f03f0004d82dcc8201963d52b04b9c04662a84b61735b0009521005be51c538c4b5b8461640b327700a992d003b65541223184c85894fdc8ced4546f6bf102c49d402a44b21f46712703a20eb7438042dd0c2014a21c6f91b13cb65948641a86ed5b050e194a81016901edc90e1444b45ffdca852904929bad5953b4b00d9523059a4de805a107800edca0056e0595689bf056655fb13e52e56652643c42262a67d25bcb72a08641569a65d93b04da06b83fadd201032a3b56c1ca8d95b054f02a88d32a3552c16ebcaed98a059ad2b8ee805772715af13c355e41b96c49204d41bc7d41b5bcc70a85673730a72bf7ab13a00dc951044a1ac82a0180e91a903fa9d201965321907e54c86413fb2e11e356b0701b3864d91b057a4076e5a91361c3fb29e015720feca68044b41959b9bac3fb2960107300fec9104285afd989ac49953101b0e0a90a3097902f0adc29c01310fec9880403b254c100fe955055ac49c79c5cc483aa1886411200e90086420059fd8e8566436b0bf00e953507257b4ec1427fe9310905588eb02e1a901fc00ba)) (cond (Nat.blt j 10) 0x100ed9840403b619414fd5675272ed46f00dc641043d1db8fc8062f1266676691f40e50ac66b2791a200eca67041cdcb418818296a906168200206248dd5a01bddcac18018276a72aa4327a82362dcf9ca468c6fccf81b44f4bf1df831e3a8d964a055842843bd1a54bdda43c0fb403241ef62c4f61750c6a06ae50f546c12f31e32a176362500014c40411e246576513253b4ec1c64ed3b04f8cf9c5c46f5884bbc9f405ac62213d942d31b045b0f8402fc2f822c1e762400965330772594e41178c65ed3b053c4ba569c6da5934cac1370a86d32b05cd4bb5cfd2fc4dd7ec5b45c5194ea5cec066f2f677800b874105078d8ea13b4ec11ad4ec5a26f71b100d932306a134cac118fd02e10820100b7424052e1cd17d10f8700bbddc48fc6e97ddba0aeca33d33b1a800d953505399bc46af6594c641ea86539045f1a9023ee3fe1b52f401d8c943d292cc0364c4c1a85ed3b057b404a62e82386edda8643905fa19a1da47dc5fc2e94c5331bc1b80acc2dd0ca0133a079008532005b908a85d93b04fe1cf02dd08201428531a051e2594c42415bf428310a06a0f646c1016b94811a10a82dd04201011e9ab5499b84a88ea84d92b0402550d4173053e42e2344fc0b40afa84d93b042e10ca01084320804ac42adae82b56d42c82b8dfd0b5bec04742261e64ec4e4637245b82a5482a1764ac1 (cond (Nat.blt j 11) 0x43b6152012fa2a02002a5954100ea96e04a5ddd4e8183013430b99aa198018264a80a206c4cb2fa00a8645055cd7ec18b57f3061a43fb21e016be438520a0518c7c8ea95a04ba3ea548641a965219049e04983b6192012618b646c143a00e856bc4801e418ca00eca83058d9ff10c0182612a00d965504aec3b9afd4bd5a57c418ab7e96f5060fdad4bbffaa59641fea910904ba618aa46c163e434c86d95b043f7e5948641652a90b049d5c9c00706818277fc060a5155d9465ae5a65a462e4766f9eafd98a05fcc197faa14a415a87e4fd95219047e8488dad0943d3faa0864153800dcd077c06b1cb8ccfcf065ea8f96b042b418733e66f3f96530907e594c641fea8539050614c2814e80b201bd14ac500d985505fb8191fc1ff45eafdc8a04d7fa7f100dca81043dc3e5cd5bac8b96d17f98d17d93c9be85d1db48f1f898e8fb03cc3d0a80077818185fb5febabf7268129fdc30f377a6e90098501058cd8b43d802b6078fea864905b98186601de9d84d91c7f5eafec9a0403faa54100fea850403faa0c100feca407faa1024100ea84307faa10a41fea843904be7aa3d52c1008540104021500c100e854404021508417ac76800fe85505e8faa3f56c1ea8f95b056b56bd6df2a3952c12f2a8e954a04a87fa548641fea865906a3fb1a8142a6e27ac5e67330772f22003b6a001 0x11c5edad018a0101a401948541652d91b0493e876200298280036a44c136436c2f4fa96219040064e9bd9be05bcd25cf8186214acd5d0188ec807fa0095425053e2df654a8116d061e45c8183f73b5e153f1822b05717cebc03faa96510907e59442413642f46ba7a6651a90b0405e1b655281fa9510904ce0ba0073d3f362144187917d0eb0b507c074062a06bdbecd8c84ef061c45a802dcc9016ac6b02a55b8060d8032e584153516662d2b26f332d50a9959c2e590e013a496da54a05300eda5506a1b552c172d00fb18817e85ad6d8a061c85d83902b81d41b418ac72233c5ec60ca05b0182800952050474c0254404157e060a96c05859e93e81866da8651905295ca403b6a5416e4c8da95a0654a842c10168cf957cc5916bc5942f429c1b8198187a6ed26a0095217058d818f0060b802dd0d010628dc33300a95150419c3aa5520186a954a041fc2c45060f002dcc98166f0608c4d9697659442412735340b8643804dc4000b7322051cd3af21ba56c101ae480ba954805ad36a5486416e100ed97904d56818a018e206080183c1600ae0787d7061d8f3267a366c4b4566060c865b613b952da1b04bc58944d44df21bb56c146cda862190586f300a910305ab803b15bf13077e5614af57b060dc4ed79dcc82a41cda4818666b94cbb5abc037244c11e14aa46c1852d91b04032a44c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15b5271535c8d943a0400b7862a51b05ea1a880467599ed0f44fc4a43c03a018fc76f0649c380bb199c18b96312ed062850dd9dc9cd0e723b65a81011959ed443d13d1270ee0e6063e9db419250be1433a167943b09584ba818b762f2eb061fd0d49c400659c4f04983b4395310e819e90f019240bdc8ed95a059c4b8c18f81ff76b06384bc5bf578cbd818adb7ed54a05ac86d80063a57fcdcc943d063d9da4ec5aac6b880de8422341b2571062fc067c6605a453c0629018be06f6f826647a3fc267017f5aa4036a48c1530b7da54a046062d419341c18ad6293b166f43324b899e54e56850aa54681062e818a0b7da42a05bccfd405f80638803b6dc816a3b74d92b0418b0064bedd764ac10629cda50cedf6a52812db810b2df6552812ba671531579062cc18796eda9432190418cfc2df650e8101ead0c8186866012a0f40bb0b30639dce8e8803fb2981062dc4f5e9c6ec6c01bcd8c1f1f0b323636d54c00541010418705f60b8410804699afc18ab14186b53f4ef222865a91b07197686c176d729665068c6da95a04042b5f50a80b2377096f45f5dacc9d98dee45010a829cde02c5ca3f2a44241a84d91b0594aa46c17677b532301791099cb018ac1b0502a0d888e98d06957c03f83a02bc29cdd9df01901c418bb72e22b283dc18c025949c1677064c4186f063941f8025440c1722 (cond (Nat.blt j 14) 0x5cf1a8018fc718c0ee0ed18c6a42c10ed742805d3698e8101ca97981928632a91b07e58c864157ec5da63a04eb40062b52c019ab009542304025909c17c19301a617013712f065b9f904908a96321905cddbb41925c86da3b056f804abda8653906196a4ec17e967d3f5fa965390658a8c6c137b6e73eb865da3b04017d16712e126064e9eb4aa93a4f00b74360551bf064a88b92f8192606591ee8fd0f00dc851045062993dea54c86412362751280bc3f87e24e43e63f66ba86da53a054caa46c101e951fc03fb64c13c19201761601270ff064f83dded08c45063d86f06bdca17c9c898d818e20f96e000f965505dec48465f91bd653d91b0594ea46c1060a4dddeed1846f418741bc00b063f05c84f048c3ec193a7b057c5aefd932190721764ec1018d45bc4e44803e0192c77f6e12a127c20187c064dc3c1eb4f9c19c196e47346346d4f9063bdc8dc857adbed1bd0b5ae403721541fca93190499098a192a4ec14a63ee46626500dc865043e499c9a0187626977106b26a842a91b057a018b653a53826dc8ed64a04062e1681320f90f106495de019300e9063d9a99f468303089d4e4666ba73027a063b93d80063d4b0feb738043fadca0116512f0f60ee064888a5dd4192d0e67a33bd1c18b956956556b063ac18b74b772772b725320c8da54a0723b552816bb1bf0d3fc66a7427 0x419b7060b5db4196b00b4324054c83067d418ae062b15a8187700b863304aa1141b060d5cb418806b276a065a17a019a97fc73e2fe572064f819b4060a91905e81a96a818f70f42ea7f201ac47ac6d45f05d019a87fb73d2fd571064f4be02901975066cc1829463065e54dc1f4186927d58b7a52418ab2e6179060cc84f937e09da579c19670695a9063d83ccba5fc400a322d065e09f01868065d07a86d05ec5cd1888c088c19366601019fc063d6df5d4e810702a52e746913146517571d3694e810710019dcce19764ec16b6432fa9310904f8407f206f07472e5ee63a1fd064c004f34ef00c932505cb17b18e07ec192e001862061853a47846ac5c85a8197e7f12ee30032550810619c02615041061a01e14ac1c47cc8c08891d549548419690669dff549c5b54ec9e833460609c223922a063c004e622e223062fd7e8193e22422567c2267e422722801396a594c641617d88887d5ab01928a963109058ec04e2275060e1be9e90f2201f3064998e826aa1730683be061c00f96310904a3bcb7da63a04067c062ec6d868059c4fc19737e62e35220686c1bc7e41964268060d11b13f1ca0ba14f0192806580197e7f442e066e5045a524772063854066f41874060fc03215081060f05c86d93b047e5ff0dc8da96a05bcddf614ea46c10c0060c8795ea47f19942ac04b81419301f61e9)) (cond (Nat.blt j 16) 0x13a84b8065e81972060b0fec183c3a9a84d53b059f4a88197db8ed94a057f0ea805374019af443a0193c066e48bc7e47806e019ec060fc19f71b0067985c00372a44100da9520528c02a5944172400dca6305484763d5a35250ee17694c864176c964a53b0590a946c16380080669c89c7c46e06c019e4060dc91038019341d2ed48d3fd9b659368ec176e00606695edd48c8947bc6d86b819e2060d4700dc9570725768ec100a953305da9c819a0037294414fd002e419aa2201ea1b11a9066f4183033f62a53a3f10149c7fc7a46c06a019e71a0060f51dc19ad1a90c39518c38818aa2b1062f52fd3fcbe9ecdba5aa41867065fc18235b1c82da1b040063d87f479c6b869819ba060b4ca824fb0af26c0018e45240b506699ed12133065a19c9d989ecc387f07986b46951d019b323f5722c98832f75818640649c28cae0be85e82a11e01822472424ca9d91b041b8291400187b522065e9eb818a300b74220418f823f0b223c56d22d26a66f7630668c7e478c6a868819e1060dc18b9062dd5d4d2b4759e419c542106c0c186123e700214c881063fc056b0dd95cddf84fec406b0b43108041a004fd1ae79b940062aad3698e810a10656e30018ba061cd3e82ac8d55995a089898c18ff065f1ea880eb7328050ac4a0193d66773b2ee067c818782700db73280402dd8dc11ef1b91a0178 (cond (Nat.blt j 17) 0x134c065e8b06598eb90ccbd4bd9ead2dd2fdd87fb248641864c92b04df97e418f20628c18ab00ec874043b1d0e0108bcda8c039ad372a19641dc865190418b2066c3b2bf66c116c74ca91a046d8077b5bb067bd0980215b01969770ecfd98a059b402594d41d96532904ddc19e92a44323f957d57967b061fc18f557100eb864041920ebfd98a0772194e412f04ae0019eb23d2271ee1e6067e92d4186d0f60679dfd5f1818bb2ef2a05b35b13fe73d065a1284fd4266763967742e56f56d3f3063f419af0bb0159019ea14bb9e0f527f5b273c4a006798ff41967278965da3b049d96bc8ec8947b079019f8061ad2cca849d1cac19a7d96310905ac1ae8ee09e55a81866063e803b68d410b8062840560683c419652382221e91e1067d4bf018680688018766419b87e65362fd08ca1cc9df1ce0ca5a91be96c14c019a4060c94c8ca98a03b8cac0069894fd96019b77e5535379066a54ec3c019642372211e81e0067d01867067fc6e12bc9061fc9e54c440fa194bcff4197d089949cc99cdfdc9ced418636ad3b90668d7c402362201e71bf067f86dc3bc19634ae20187e2785300f9154b8036591413e400ec8650565419b47e2532668066f819f12f8061901974064ff7254c24123a5a93bf014e84061e944c19b27e05302321fc1e31bb5260eb666067bcbd818620678018723fa 0x16fa2711e4ecaf96b041979017a02909947a9be12f89b94c000a3068fdaec1a3b061dc010c84c14a20f1632154d84067a5be84f05bc1ae5065f8197c0ec8548057a7b23e5ac16f61330178c1fd8c4dd8ddc1877637629269114ac05e207e061c91f98c1f93b2be62c14f94a510fe5bd4dd0dd58d7b23e56c126652800184ea1c068a41a376e1068cc196236978cf5db5fb58b41a614a85f3063d44064ac19234ab4a300ca85304fdb723e56c16f1371001e17c018f27ea068f98a18a9af8e00fec9507fa4c86410c19bd62e06e139061b89815c019a5670dca910904d988f94a405b8061a179801d4c9810689dae5ee4da979dbac1963484fc5819c432f2a365ac1401970674060a80063f41c56d403fae941063d95b089b6a148641feca919048d818f252000ea9360403b68cc11290ec5b24aa0690178c18e57bd068c5ac5ec403b25901064e06066c5b888dcaf98b05297f7214e414fcfa93219040321940112201edc1a2b5f7744a0183d53f065d003b2a541335063a805b7064cfaff65a81ebfdc6a044b4de407620606726225fefdc921904e4e332d0eb7408051b9d88ca802a084c10638ffb2886410019f71c1ab31019e9066fc0194418106ab01ab4006520504057c1fe006521107f65946417643cbe4197d38055cdd5e47ec19f166d67377d06ac4af419f33ed962da1b07f6588641))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10ea62e06406290db03add0a0133e069c48771069b48a93b91cd5b4188a85deffb24c64100ca933056fc3edd0a0100542010418754c1a24062d419aa464064dced95e4684ff08d01a2c065a49b46a92f8d90010c8081676f953209046ad5ed49c4e05c800e262676a06b9018b206af95d01ae827c064f018b008d56e4fc148cc1a6601894385da49ecd76500a9615041870066f1deb6a594641fa96519041934060f06b8ed96a048a53dc183d772365528119ed90a144281063f7217646c1017f42e6597686c10a30b2063e09ade81ec86c43b210a01017e95a09c002a544c106ac41abb064bc2a88068e41833da95109041922001a2206be9ed57dc2cc186d4310698419f20628c19780054211041a78069d01a726f26ec47b46a52053600fec9704280b999f4192b194c403b6558127637407e061e9c902a90bd4f0192286c954a0721b696c1065bc8942881924064d36a5886410a353f01eb82b01ed9e019266e6522060e8182c254f837202765386a809337d4418fe060890ac00ab064c54fde274017b82a8cec9d594a442c15ebfec91090418fa2603791e6064b8197c10006591ea57ac29c19612f706c8c1a63068fccbc6f5bb5afdcb41b4ed01a01a35354ad49c1dbfb24ca4106098cb59b81920101a6c069a018207f8065ac19b93693f37b4063e0ddc192c53a0d4e1926f6a0270 (cond (Nat.blt j 20) 0x11f83ae1f5001aa412a0a4063e819ef06390eb0188dfc1ab20692019b07c3851a90b0419019418b97b1077063f4ea0aac18333e40019e512806a899b0606cb019a20a206388df41ab07b006031f88ea819c19ae0fe0f35a8062a0de018c19018b807606889d7ba062b8406d3d6b018418fc0c9d48f42e1442013af6777e52fc6bf3a6060c4aa4f8801260a70a2070067e81b09d00669125063d41929063b418213b21ed0659f21364ec10a50a00a406e067e01ac1a89c80069f599c48c1f418bd37806aadeadb1def4a5a731ed5c063cc19e800a865405d3a47818b207006984407ba85c91b042063ac19253f23a0065cd0d4066447f0c1972068f42bc198a9c07f97fb068f2a3255281001dc18b737206a95e95537f1c19b1065dc1b217790800fc660081aa052123d4a60755a0018fc3ef72594641ca86519055f419bafec9519041c41a9fd000f7071062c4de4f36c069fd60639c19bc103b0021944c15a2fec8519041f0197b5a90a822c001b3b0f406e062b8dd8c369069f1377c47206a881a784f90d683721886412bd068b0343a0e9065e40069b18d83c81b018ac37428d9c1a7a45de81a762334f747c57606b2aa7727a42cc34e0628818018e2066dc3b3f65442412018f5062e4dc06e41d94dc032a14410770ec7428043b2952015a274c853a07fb2a42411a8853a90b041a67001a64 0x106ae4aec0254c8413fc729069b57cd90699c19edca6521905681f93f724ca41dc6f95b041b30068b4197206add28d5f12a15b7f7244241642c91b04006016b061b5abcc09c8c1a67069a418b57317bd4e6066dc4b44e94d418e34c4a0cc419e7067c43e95ec06ae7c5a8186c069981a6858ed4d6a42c6067c03081b2673012c1395ec481a6006799357a01e6ad701a6731a8ca1419ef00ca865041bab068b41a64064c8182032e439095c81a3e5b85e64a0063b806ab1674cec8283f724c641395d819e20180619c595afec6539044843dc03b29941132068ddca402994cc106bfbfb294e417e1679001aba50581500954030419b766d639060a4192d12406bedbfc013e6a2068e8a3a93a8068e3fb254e414e1dc9532907f7254e411755bd0ec962806e3b25a8106bf41a2f066d55995a5df772994e4106b98032a19c1066f43d17a76a594e411f4066b018ba019e4837f067ac19e7066a419a1569c965329041b32061f9c999801af800dca95072a594e4106bb818f45e0063f8037195412be5a3a95dc3b0419acfdc3219054fc00d9b80081b68002065e018be061d81ab43a10019e806a959bc4acdec29418fb06394198eb4e8018c19c1ab3062edef5ecc1e41a8f0689c1a257e5496bc1919ddf9c906cbc19b1066944842f81803d96ac18ab062c4707009aedb8c5cc2b029c2ac1d419ff)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x106c906d41b01afc06fe01a7a232a3716c112306ac858d1e0182806dd95d41babdca9659042841b196ed06fd02a590a010086422041aee4a3066bc197106bebb27f56c156fdc96439056b98c4006bf5bc828c6b83f546e806506bd41aa806ec81ba7068d01a28067e8a815ddfb81b701c032a55c116afeca95904afec9659042d3f54c86416be060c92e0acc1b327b67b04b9ecaf54b041af206694006fbc1af76ec07d1a80f739b881ba1067d15c5fa01b6a06a881bac068889e81a2e065894981b3606fac1a6d63a00ca9520402a594c1feca65905adc56bdfeca51907b2bf56c10ef962a51b046dc1962060a9fb95e81b2a778006841d01d819a30659c19650608c1aea00da855059c3b1be96c10688dacc1923a9642190719368ec10ec642804017b07006ef81a6071106cdc19650658c346c068844bbb2be56c17fa6b2001aae06ba01aba6bd17906c3c1b3506587b1be56c106588cf93b41b2c3c1ae914642373006afc1a740688070b11019f45ea0bc4bd063f9fb01b3a065f01ae14ad4b14b2b8ec64a0419b94244b2a84c93b052c81ab3001aaa6b9061dc1ae4068175301ae60095415040254c441082b05881a23241b2f064ec8ecff9cac1aba12e5a35b5183ec1a32067b5cfc1b35065dc1abc4a85a14ad5720ec20006a9c1ab36b606506888806cb8193e068a13f0193a4e706c989 0x46e01aa1007e9cf83bc1c3d06bd81abf0b17b20a0734141bb6065901838061b15d41a66fec952907f7254a415e25e10e072c06ea81926069d01b76628a964329052fdaa41a7d1b4003ac1b6507c730165081bb8065881836069896fc00ea681a6707b72f06bc5006184920706cf819f1102f41a716254f727d52c153e0ec94380401f2067b819e606cdc3efb27d52c153ba7c943a0400e41ef28183b0c20a606cd81d5ca4f5b0501a6106bb41882a16b97b98fd9c43e0180187706606de53f94b005e6060067b01b37001b3c1ed73120183906bac1c3006ac8180906ef81a7100da865041a62444ec1c828de901b3306ba01a7e068e1880186a7bc7666f8379fec5219056b019eb1fc6b16af6b906cd2e3aa5a815e9c964319041a65a64dc3b056c17e3f70c4241007981c2906aad9feca859041bb6068ec1f01b2c081a77068c57e4873f35699acc00b91e4241a9bf81ae00dbe13c83b7f72546410ab5f3068fc00b77261e20b507906ca41a1bf0037255415a2194fdc96590560e700dc96507259086415ee4fa15dd01a3a06bed6dd39c182e46bb8ec94a0419d5c0850006cac2c5c806f02bcf06ecc4ac1bff06a841aba4ad16bca8dc6b042a4947f060bc1b7d1d6f7719086417706ee0ba9648043813d56c81af6dca8439052a9194197800fd95507b1bf56c15e8060068c800aa6f9) (cond (Nat.blt j 24) 0x177026f067e002619041068cc1a37068c56a5db6a1b152c13b9270070e01aba0a933006ab9b9b21b552c1a96f54b05466c001afc60498b42a1853fb57a76776b0f2068d41b7a0c18e9101ab96e5dca931904c840581afa244910a040d5e1da41a333f976506fb41beb061dd6a98f1e94006be448c85509c300dc986055d9d9c1a3106dd8fddd8dc841c3c067f418e5067a41af276906ebd8b13f8bf01abd5ec63b5ee5e706dd01939066d4022c18485306b801aa6070c8193e06ff41ab05634e106bb41b75065ba19324ec17bf069dd8e15d01871009532304187276406f981b7106eb018e2066c9790193600206db800819fc003f0e2270fb06fb41be906684197306bb01a7331d84197f2c19bd071dc1bb528197b06e9418fd215b93e0506d80406aee18b246c117f0bab7ec95a058d41aa12fc144003e4b22406498806fa8197e06ba45ca8521904873d065ed3d1cfc19791a806f94fb46adabd8cc1a7f2fa7ed73b852a047c6e3b25681003d488071019b6071c01bae06f98197a73c15ce819761a5065e03841c24176069e83b218a013e9003cc506f903738065d81abf7345653e8070881a78003c83c47f418ff1027370be06f8c1bb306ec4192b7e106dec7b019711ba06af81aa30c01fc7600f10c1bbe065a01a68060f01be2117941bb2064a97981b7a730065c0606af5abb2a194a41 0x400c216f7f000307365a9801035f3003062f400c1c07d40081c31001905a49d01ed806e501b41a3e7ae101a76069c1eb03071e01afa06bb83c43b09a50ca946c106fddffd9e0f9818fb06fec00621675c1e5806c06a482069b81a3c7ac26617a06b901bf666b0a1677060a0fe96f02944e828c1aee07f6a2001853581e059912717b5068edeacb1de8c3b41af726517906fd59d818fd57f06eb9e942c839da841aed080077543ca86539040341a140753818be06fa81bb562f5774fb00b8644042c6e1bb56c15ff06a8803c1c9006dc72990864127fda64219040329d94107d071b81aec06b8819e61bb00d06e1818472672c1bb006fa418b30b864280468dcf019a4067a01be206eb41bea270627ca53209059a89e418ed6f706fb418710d99192a54e816230b912e06ba8015acdc8d5c81a79002489ec0261068181ab506ab41c61066addb4197306ff41c320688c1ae5a86dc5b0401019802a194c100313277300206bf4054206a9dd9c197d068ec1ba4004bd4081bf806fd86e418a25b56677b0009072804b88e41809c81a61067cc1a23067d419fb5b777306eec1be7101ba27ed5bd5f40fd5f20659403b26101152da19294ec15f1070ec1abb063ac1ab1065c591aa001af2181c7d404ac8d819f05b406f901a20)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
