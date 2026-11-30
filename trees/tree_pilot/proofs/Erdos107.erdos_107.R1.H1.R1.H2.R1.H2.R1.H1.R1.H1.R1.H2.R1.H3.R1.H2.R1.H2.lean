import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,false),(666,false)],[(291,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42ea4c201003f81d948201004f003fb710101500fdba50404c03b6e941004d403b2e941004cc0372e94100f00edb9504012c00eda9504012a00eda9304012800dca9704012600dca9204006f00eba9004006d12200dba9204006b12000dba900403c032ea00100f00fb9840403403ae610100b00cb98404024032e608100700cb98004018032a60010046c02ea61010000000fc16002ea6081003ac036a5d41003a4036a5cc101200ba9760404002ea5d010018402e61c410039403b7190100388032e98c1002f4036a5941002ec036a58c100400ba966040000008f0402ea590101100d97650403c02a5d94101900b87650405c02e1d8c101500b87610404c02a1d94101100a87630403c4009876504034000007c100987630400a100da95504006300b765404006100b765204007e00cba47040000000f04021d91c1001d8036a4cc1018007653404007600edc260401c03b6494100500dc92704006906c00da92504006706a00da92304006500ca92304006300a972404006100a96240407c02a5884101d00a9524040000002f0401d9490101800a9321040440210850100f00542140404c034c840101100632120403c018c840100d00532120402c014c840100930010c850100728010c84810000001fc1006210304000000cf0400002fc10000002bc1000009f040000005f04000013c1 (cond (Nat.blt j 2) 0x10feb9880401a10fcb98804017f0ecb98804017e0fea98804017c0fca98804017a0eca9880401781af0eba9880402660edcb780402640edca780402620edc9780402600edc87804016e1a50ba98580401a30ba97580401670ba87580402380edc65804017d0ba96580401610ba86580401f20ba76580402300fedc4804022e0edcb4804022c0edca4804022a0edc94804013816f0ba984804016d0ba97480401310ba87480401690ba964804012d0ba86480401650ba95480401290ba85480401ba0b7654804012813f0ba983804013d0ba973804013b0ba96380401390ba95380401b00b765280400fe1350ba98180401330ba97180400f70ba871804012f0ba961804012d0ba951804012b0ba94180400ef0ba84180401a007654180401250ba931804017c076531804017a07652180401ac0b842180401aa0b742180401a808742180401a607642180401a40b542180401a208542180401a007542180401a40b932180401a20c832180401a0097321804017e087321804017c0a6321804017a09632180401780863218040176076321804017409532180401720853218040170075321804016e1710c4321804016c16f0b4321804016a16d094321804016816b08432180401661690743218040164167064321804016216505432180400ad0ba95080400ab0ba940804006f0ba84080400a7 0x7b6a54a4100e936a5d4a4100c83661d4a4100bfb261d4a4100dfb6a594a4100bdfa6194a4100bd766194a4100bcf26194a4100bd3661d0a4100dd36a590a41004bffae8ca4100dcf72e8ca4100dbbf6a4ca4100db3b6a4ca4100dab6a5cca4100daf2e98ca4100d9b6a58ca4100bb4b8a61d8ca410098f6e54ca4100d836a54ca4100ae66194ca4100cf36a58c64100ceb6a54c641003d7fae9824100ce7b2e9824100cdf72e9824100abcccb6a5d824100ae7721d824100adfae1d824100ad76e1d824100acf2e1d824100ac76a1d824100abf2a1d824100c936a59424100c9772e8c24100c836a58c241006c772d0c241006d49ea61d0c24100ac7fb64824100bd7faa4824100bccbdbf6a4824100bc4bd3b6a4824100bbfb2a4824100bb772a4824100bbb6a58824100bb36a4c8241002c6614c824100ba36a50424100b9b6a4c424100afffb48424100af7fb08424100aeff70842410030f500982110402b72b92bcda921090402b5fe621090402b3fd621090402b1ed621090402affc621090402addc621090402abda621090402a9fe521090402a7fd521090402a5ed521090402a3fc521090402a1dc5210904027fda5210904027df65210904027be652109040279d652109040277c65210904027e0fedcb804027c0fedca804027a0edcb880402780edca880402760edc9880401a3)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40434fdc9769040432dcb9769040430fea976904042e4b1fda976904042c4afeda976904042adca9769040434edb8769040432ecb8769040430dcb876904042efda876904042ceda876904042adca876904023cfeba6590404a0ecba65904047edcba659040479fda9659040477eda9659040478dcba639040473fda9639040471eda96390403ec46fda976390403f6eb876390403f4cb876390403f2da876390403f0ca87639040465eda9539040463da975390403bfd98753904043fda965390402f2dcb94390402f0fea94390402ee439eda94390402ecdca94390402ecdcb84390402eadca84390402e822edc984390402e8dcb74390402e6dca74390402e442bda974390402e2da874390402e0ca874390402be3a3f9874390402bc3a1d9874390402ba37fc987439040089c802b93a737c98764390402b9dcb54390402b7ed954390402b53f8da954390402b31bdd9854390402b1db754390402afd9754390402adc9754390402ab36c98754390402a9ed654390402a7dc654390402a5da654390402a3e9654390402a1d96543904027f33d98654390403bd3e0feda9290403bbfeca9290403b9fdca929040177feba6290403bbecba6290403b9dcba6290403b4fda96290403b2eda962904032d3b0da97629040337db87629040335cb87629040333da87629040331ca876290403a6 0x4fa261358ac1017a6a4f58ac1017932a754ac101796a5b54ac10079659354ac101786a4f54ac1016f32a74cac1016f6a5b4cac1016eea534cac1006ee9934cac100ed261318ac100eca61314ac1016c2a7254a81014ea1dae8ac1014b61d658ac1014ae1ce58ac100dca14e58ac10149e1d24cac1006a548a1924cac100db21524cac100e82125d4a8100eba0e5d4a8100df212594a81015f6a5f486c1015eea57486c1015e6a53486c1015dea4f486c1015cf2f4c8681015c6e34c8681015bd928c868100ad13e13b61da486c100ac93ae1d6486c100ac13a61d2486c100ab9392192486c100ab0cba152486c100aa9d52486c100aa1952486c100a992fe1ce486c100a912ea18e486c100a88c9214e486c100ce2125d468100cda12594681012d61e590681012ce1e55068100cc21258c68100cba1254c68100cb2125c868100caa1258868100ca21254868100cda0e548681014952961e4c86810148dd64c868101485964c8681013fcbfa124c8681013f5d24c8681013ed924c8681013e5524c8681013dd51cc8681013d5518c8681013cd4d8c8681013c5498c868100bba106582c1011b61d2482c100baa106482c100ba21258828100b9a1258428101389485d82c1012a4c9d942810129d05d94281012952f085d94281009f3fae9da4101383b2e9da41012fb72e9da41010dbfb65da41) (cond (Nat.blt j 6) 0x405b44fa984d53b0405acc4d863a0405acb4d863a0406a0876ca3b0405aeb74ca3b0405b0b54ca3b0405aaa74c93b0405a6b84c63b0405a4a84c63b0405a24e8984c63b0405a0b84c53b04057ea84c53b04057c4e2984c53b040576b4ca93a04057884ca93a040572b4c973a04057484c973a04056eb4c873a04056cb4ca63a04056ab4c963a04056c84c963a040566b4c863a04056a74c863a040562b4c763a040560b4ca53a04053eb4c953a04053cb4c853a040630876ba3b0405f085ba93a0405ee53a84ba93a0405ec53a74ba93a0405ea53c54ba93a04053484ba73a04053284b973a04053654b973a04052e84ba63a04053254ba63a04052a84b963a04052a74b963a04052874b863a04052a54b763a04052284ba53a04052084b953a04052074b853a0404fc84b753a0405ec876a93b0404fa874a93b0404fa864a93b0404fa854a93b0404f8654a93b0404f2874a63b0404ee84a653a0404ee74a653a0405b1875963b0404ea5af874963b0404ec3f6854963b0404ea754963b0405b45a9876953b0404e25a7874953b0404be424849753a0404bc422849653a0404bc748653a040624cbaed2b0405fcca9ed2b0403baba6ed2b0401fd964ed2b0405f65f9da9e62b0405f45f7da9e52b0405f5a96dc2b0401f5964dc2b0405eeca9d62b0405efa97d62b0405eda95d62b040 0x40060d32ffb6a81017b3aff72a8101d87b3ea628101cff2faa6281001829da9fe6b0405e4ebafd6b040060976a7f5ac101e82a5ff5ac1001821da9fc6b0407a887fed6a040060832ebb5ac101fef6a7b5ac1016dae9fb5ac101dd325fb5ac101dcae5fb5ac101dc2a5fb5ac101deb21fb5ac101de2e1fb5ac101ddaa1fb5ac101dd1da661fb5ac101d9b25fa9ac101d92e5fa9ac101fa568aebb71a8101f9ee3b71a8101f96dfb71a8101f8dda21fb71a8101ce9ef6a5f71ac101d92e1f71ac101d8aa1f71ac101d82e1f65ac101cfaa1f65ac101cc2e5f29ac101ceae1f29ac101ce2e1f25ac101cdaa1f25ac101cd21f2a5a8101bd1cca1eea5a8101e9f6a7f96c101e976a7f56c101e8f6a7f16c101e876a7d96c101e8b2ebb56c1014eae9bb56c101def6a7996c101de6a5b716c101ddea5b696c101de32eb596c101dcea5f596c101bbe61f596c101dbea5b596c101bae61f196c101ada1eea568101b9e1e59528101dab2ebb4ec101bba1dbb4ec1017f2dd3b4ec101d957e213b70e81017cb2d364ec1017da9d364ec1017da99364ec101cf32eb58ec101cdea5f58ec101cd6a5758ec10179b2d358ec101799cc6a5358ec10179ae1358ec10179add358ec1017929d358ec10178a5d358ec10178a59358ec10178ad5358ec101892e5f54ec1016d32d354ec1016d1bfea5354ec1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10680feda78043fb69a017ae0674b77340683710691b300d6327041a93a579c1ad0f92c0183b47c06f53b13076d070da86329048c5aed63209058b42dd8860118e3b50b841080481fb58c42410ba73180401d8c4010198de95f3680601bc06178036594c13c1ddc998c8000431000505cc8281da73109076a1cca410b873180406a352bdcb9629057992417620a0539c18419551d886810620109372a58a416ae749621a040530ed9652906df2a5a811c06317734509177af34cd8e1aa3df0b8061c8fed6a06e7fb5a81cafed6a043fb65e017b2bfb668166e0fc8748052cc3e9587ca65a052f01842e595201529a96ed5b05bb17e006277690fecb78051c5bb83fb2c60132a0fecb48045f40354c9c10fecb58052803fb2e2013f466d6236335ab3ee6796630620600fca868043f2a1e010fca848076a1d0a410e20b87418043ee1d201741920b042d50420132e0ba7548042e1d5201da8753906a1f596c16fd383f29d2012003b65941ca9ed6b06e3fb5a810fed988058e129874f07306b40095201056fdc9f2a7b56c1011ec03b59541256f08c5ac36a194a41242e195201b8fca6a04000ca7650729fb5ac1ca7ed5b07b594ca415b42276a8dca65290404293bb67e63c36f2f10b741080405e27220feca78043fb2a20142b3b70ba7408058dcda00060e3b2ff6ac1017c3affb6a81 0x1760da75329042cd054c828108741080400ef0f07ec121001d86a14d1bbc18c1883f2e1e015c03b2e141543f2d060100b54120402e104813f176018e0ec0fed658045932dfb5ac10b06fe062ddda9591ae03982dd48601da8752904052a39dfd8ac5f9ae4da2a1758ac1a87d62b043a09470ed9650904ec403594941cb8d65b043802e1486010b875280519403bc0645220b71765a106606285ac5acd9d4e0076210041a41e473e706f0b87218042e418701c392a1f54ac10b967e7b67721c3901ec3b080e6001813f82cc02e1d101061f12f5eb818c5c55f0180185ab11c4183f6ae6282251f327300d6323041842a4766f064181942cc8074dcb965904f841a42d0186b0ba6548042f82d19e5ec5db76994ca410be0750e60b86538042fc03b14b77a8793dc2ac19c19818418818c007612e07b013d42a59a0fc41a800b206d66701fc9ac8301a85f8c2841f41f82801f11d0e987a13fd720300feda40526b0019fd3a9d9da858951a9bdc50a40a63fa0a75ad2b62367a109b9c3f81a598c07ec4a13b5728722ed96329072df65ac100ad0db16a4067a7bc0754e57620771b55f667c72e6f46be3ed57e3a92e3526dcb9329042a82e402e58d41ed93209058ed9310905cdb72a4ca4111af419018706f90b754180659504241013b55e16982e590601416320a04037a66f434060883fb6a201) (cond (Nat.blt j 10) 0x45a006fe52b7a27b86e6251d51401862009621104025884c172245fd00358c9410609d580aa8aa0ec8181806b00d6535072df596c152e1654260b7520804280025480c1733065cc8e007f65e6181dc2942e15060110e884f1580dc0a7b3665060dd2d10ab72e18e410b864180404ff7ac6ba4af13b66213c32f013f9dd4892e1f596c153b06837f013f1ea5adc2060cc40c4e0613627c5247c037f36756563e7b04af013e9e9c206b0fb4aa5f763d7773280b22803773670096323058ec04f77a456d7e66b2541920b044c9ead580df0de84c0182d4fe0e365064c828132163801cd42a5ca53b95983fb6de010bb539579060a9fc8f0fcb728043f2dd2010fcb7580402e5c88100b87400402e1d08100b9740049badd358ac15a61f16343290770e7cb9ed6b04dd1d2594a810b66e26d00ea45468025d4841549621a057dcb952905deccb18d405760ad52b7fc1bf5ea72607a6fa4bf0fedb88043fb6d60156300b764004400b65400402dd500126a3222f65ab06b0ab69cf5ae42b58a42f8d80d88a737564625302dc00a75257f65655e40a87200746f44b94818e04e71e5643f2e12010fcb818058988f4bc402e150413f82f80a70a90680b86b5366006532704019484c13021d48601dcb752904c88508541080421d5060133872d53a5fb0b97418042b00061f02c82e5d52010f15be 0x10aa062ec5009632104025cc841532067b418b11bc0f3236b87d63b042b45b80607f975a0060b5ceded5b8ceb03fae12010c6ed5846e432e106015a60151fb6e03a950182c5a9061f15f4182a4350ee16c0c183e6a62b1749521a05df5eaca902d045b420a88076e4c7e5af92060a828569c19b1060b90c5cd818fe0a90fedb4805ebd7915060bd6061cc4cbfda8a072ffb62812884e47f56751fe4fa76d00e066b55ddfb93850b432e192010cb874804197827b2b92356720bd4f776e76ab75d62b072dff9ac10cb75480400096542046f05cda03b6194a41865a93b04c8c18644bd531920b041d8c420101c952b8fc16d1ffd3f81d5ab46fcde0073c5fa77e7aa563064c5600ba8700418317f77e10bc4f06fb5f44ac3ee3e66291ae0ba7418040254c9c130025484c1060f9012e12d2b71242840764108052a9fdc6bc21711b03859c04fb4af6ac7e0012a9fe44e02c848b6a14ca41ed95329040254c4c10b85318072e3656c1017b1df772e58e41060b92d43f41d5042016275ef183f9ee41a9faf6a190a41ed96429072e365ac13776048c3f406f16795a03647eb0661ab5ebcb7d95b041803dc0065e5c9ddd43a41c4189da418418b7285dc03b699410ac1e300d9624048a80365948100da6520480a4cb8ed6b043060897f0e8c2e1946016714ba014b5ee9ba13061915503e1d0601)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4df82814e80060d052657fe00fedb405807f0639c5f003fae9415e3061d18ec18b647d00fedb604193f6e35fe26c443f9eec4dc480187b6ef2fa0c401fe98065818ed7951ec18b4061c9507c063907064f842eb6e25fd26b403f5ee84d83fc187a6ee2f9419520a07f994824101ed5fdd510193b48193d079061c43a019f8061d5788186f77d0658c18650feb878047ec1b403b6e1c157030b723068bc18a1061d4187f07c07e062e41c01cc1d0dd018b753007507601ec8f064e81d8186e0e5063d97ac19f506580c0fdb878047e01a85a03c802e190010fdb748043f6d920100edb65042c01886068a4186f076062cc5061e41e0187306adb7e96b05bb3fa58ca41cbfe98a0405b60618d1b1acc8f06ddeac05b5061891b5af8af5a7b600192f06b5b4061858a818a35b82ba0fdb848057acefd0f5bd959d58c18681245fd2e70bf063b3994c824100192c5b1060a189c18a0064c8c66866608adcbd57bc3f10cc00628d9f4182f0b25b00609c7a8742e6f35ee3be3fe060b432dd060167814401f8c3ac1988b019317696245ae061f418252c18a10b0259ed98c182d207a10b15b97b0182b159ddbc4ef0ff032dd0201da8e96b072f6a1e81014d14c832e1c6010b87518041b19a429c18af4b200192a5fd061d80255048163b27e0a900d9657040708896901831067b57e818730e16c1833 0x11e7064e03a418ec33327e060e89f002e1d5015344be5f21bf062cc6eaa1718ac17a0060d0183200dca8204bd8b998f0af818a3109b0af050ec85480617298a81010b509fb2bf5ac12ee0fec9880400638d7c0186717b0619418af060c427bb2755fc1b800182606306406acd3064801a61060f80294c9411bc064b49b019fe391061b72a7596c1061e8443328b064e9787fb58ca4100b97340418bc3a701d782e8b243b6e1e01062c88fc0372e1c1ecfda8a043b21d2017a9c87d65b057c46b40061c4fd10a93bb2bb5968106080059fe46c0192113a0b22606818b5064941a3c7bf624630062cc187d0eda848072fb6a2815b426019d950d09855b898d90658456ff63a2b22ae2255244ae13c7ff7fbfd6532906a1318ac1060f5380fb818a70fd17d009521104182e063b8cbc00ecb74805ee019f7062f82f418b81ac2230c1974063e03f01a6e32b329060981822a84c52b05398183900d062d818b0fda652906dfb69a81b8eda6a043fadd20126500fecb4072a194a416e8060c803b2a1016e90ec864807aff72281dc8652904008196d0026e000183b061cc18251a430197b24b289b003fae541ebfed9a05e0659de957a8294186506890187d538062843d01925181a39062b4bd01b02b069c3ae1d20122722c0797300b7399875a93b048e018ad064a4283fa54ca410638b61ba56c107f) (cond (Nat.blt j 14) 0x6a5f196c1063a818f8dca6329041e4b801e92c81e1fcca949f58c98b3257b4ac1653d21b041877001e01a7706309ea8f9caa47e400b973a06bbc2ec1dc189eed4d1f941a7e0a50b87408046f44d4b8c2f4193807d064d81920639749651a04aa57c81af500d9621041868fed962904b94f90b9f2fb662810610a70ad60e069cc03b5894100dc65304186ea87c65b0418bd2a146e061956e9d24c428149d254c681101935b7ca95a0402595001384f13e800ae3f75b106e749510a05458c82810019b513d7e9b8ca95a040069a8036994c1064983b5952015a1fb596811331f00fe8748053c32a1d4a4100b7534042dd4c601062b178d4c5882c126f0b731080418b85bd0c0063f4abc18f32a0063064066065011cd18723b5968127800fec8407fb298a4100183c068ec1905f41f41ae7161061a1ef0c141c4400c962204186500dc965041a35339062e018a41c18be7261e22a6776001d85e81841e89ebfda8a041b41841ae1256b47bc196027f068c54f419018a0184062b90c437e23a11b35fb541760b05ea48cd7c94a8183d060ece00183613b063c018ba5f35ad5292a2060f158c31be00183513a664520062e4183b5acb7ed65a04a806f1584006f060cc1c05d03b1d0621386d4063949c951e213b5878c6ec8560c85d62b04827e060d9384a062d818a8661001aba00a63250569418f4 0x44c44b0006aa9cc451c19e412b20900032e51c106cd419aa066a1cbcccccec9fd6b041969dca9529072a7f5ac1066ffaff2a281dc9531904492dfb2568100dfb2df996c1ea9fd6b048a32ffaa281003e0ca019c384012606bfed652904ee0384182557e06b983bc1b08a0680cb84a019a306106684196b2f563e06d8418b53330dab8295b06940183f062fcb8802dd8d0149fe9fe0294ddc192e6612f2064f1d2ff0ea4e70e93250048cbcc1ada880365940106b8c1c8a00cb744046062ee997486c12a553486c127b0668c183d00a9535058841a2a062c01ca1d698ec1072060cc0633066881aa028b2f81a9567068a01ec183a06db8ea95a04ba46b41925ca853290400f906cd41b6006ae81a7f06bf0196d065bcb90b9cbd419311a6da6542905953486c1562062c41d8540da970e8003d95bc1ab706ae41a7a33f594c6416403f65941062baa5bb4ac1b96ed2b04d94bb838c0359514100da64704406bccbc4037290812bd0649c2a4ba8f0b5239ecfd98a05fa8062e0086531059d4182406ab76994c64157406c9c19694b24b6c96ed2b0403b261810af2e4ca6ed2b0419202b6063c9677c653c21b04037219413a3062903882f400e51e823e1602ee0658c1aa07b36f43a63702b2067acce0888bcc2d802a5d5417be6ff22e067c3594c8241260060842c37194ca41b7ca65a04fc8f)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1271060ad7c818bb00a963507fb658e4106a9c3b1ec1ee01a37067f419ab009741105bff72a58e4106f881931066dccd0eac43a2b5ca94a054a5a8f28fb4ac1064dc0067e9ec7fb28ca41160522161001b3b1642f3069907d4e8c19f806af81a6267906fad2851fc18f47b9065d0197273773506e9198cbc0ce01aa031bdc18b206690d066c8510b065a1bad8cc196c47b2bf56c13ea87ca52a044f8013237814017606ce7fb6596413e80e03724f6fed531904017353a52ec96ed5b058bffb548241011d41968067baa1f14ac1065e772a596410669802a594c1feca659061f298a811311303bc2e2a96fd5b04193c005a5a8019ef06ca8b881a331e40679c18691250ae2b90653fa06406ed81bb4064dc192f062ac3f00299494108dd83f16e5bb4ae819ae4293f33e3061f019343bb62f0fd065c9ce419a01213691223b91200ff0019ab064a459c035884c1064801bb3062a0192c22d5bf009865104af81a2f1e006bac9a0db85a019e36766345b0007521004ab81a702ba06d8c28994f70ac1636653ed2b058133b7c865a06df2596812d89ea1f18ac1065ac19691801d4c4011f032700b8654058bbae3f5ac13221332fa6a9dc95329042c502bd2ce88006eb44ac1eb594c4241004310204bd9aac6096dc3c82a43cc187c07b52b001961065bc937e10700192200c6213041c0fc818f3 (cond (Nat.blt j 17) 0x101bf87b81b1dc12e03b6a16011791e5101bfc3ae3b65a8106fb81a753aa00b865605c9c18e22ba067d98b4df006fa1eb062ac1a1db01bf70669419a7964c21b052ec19f437a6a1065e17a473f53f606ac89dc1a72366b7eca6a050ac06f71e71e8065069a1da41bb4069901a34069d81baf06999858780fa46fd100eda8204f3003b72801665eca932904197167c065fc1b275e43f000d521304fc01aac649521a049c3b2a54a41069a8cf81a72b7ed96a046dbb2994a41fed93090569299764ec1a63d21b041aa32615f8262001a3a00eca86050885812b04dc03725841479006e4183820187337c065cc1a6163c6384764200d2a81ac41419b106794606a8418bf3f4006e0183747d4a11c187237b065c8037195c163a6363fe4a8069dc964290403b25841066b419e1b8fec6a041a7c062e8fbc01b21b306bfc5fd8c91f0196d964d21b0401b0060c06c4197306fac9e019fd068c41a2fb8ca96a0528c0321d0810fec748048063a0342117a062891dcc94dac99949418683a10f916e3e92ad43f062c829c1a7617d066801a6aea9fd5b0401ab47f00ca964045f0eb0df95e95c15b82dd8c6010a7c7eda6a07698c42416e5129006991e81a27728068941aad7bc5e2173064e45e0ea8cf0dead721d281068b8ec9cb406b41a516f3ae0076410047fc1a2206d9cb7001d504016b4137 0x47fb23b65a8109dbc62b44882f024b9c0237062e418b82a07b0067ad66ae066ec7f0b94321906013fddb864290419ef0cb865804b9c18f206bf01af8065d8dd40233067dc1a6f49aa89f1eb0afcb801afd0cb87580418e47671f77692ae068db86529049883219520123b009654305db019b7062dcb9c31d50601c7ea95a04f903b1d0601db86329057e80062b08b13fc1a7806ab01ae673f06be09b51c1c84ffc1c2b06ad02dd906017660639402590441641920b04ee81bf3066fc19b1066b418b9cbed97a05d72a5281069bc3b21d601061ed98c7ac19b80fec75804ee81e8193f001bfe067981aa242d42e27f3271ee0a0070f832eb10de9d46d1f5093dcfdc7a8f847a418f801cc81bfd0679418a22230628d0b10b49f8c981fc1c3d009762704025c84c1377681bed069f4ba01a6d06a841aaf06fa07ac1f81c2606a8c8901a7f06385300da96007f6590a416ba6aa06e062e4f8819b90076540041aa637a42c1c7d7aff662811a8060e81b2937a15fe819ab0f00d0dd0fcdeee3b29a81001b3f06b8cb9c19ed070e72a7f56c1001a234684ea066dd0001877069e1de6dfaa5a814b4a93ed2b041807e81b22373141a204e70a80613419ee0688819b4066c81abe063f3abf72681a65ec2b04dcae3fa9a81001871062c8a06da019a0434741b3606aeadfb25a812bd0678daf3b27f56c1)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1064c1c6550281430064947c0006be09f81ec18f96eb1c1c610fe187a419b606e901ca8062f56cccac1ab600987410418f006b8dec1384ccc192d442e1d420139d6504281b7ca94a0588ddfc3f81a340018f80766e6066c41b7f0728c18b85ae3260f80668cb80199fc1f801929068ad0b8cbc0276277068e818f80756ed23b06be01ae456b06d6751c1b3006b803b6a1e017ee0649cc8419a7068a4c881b3f1084e05dc064c403659541641b383223b5d9541090419b306be40068d818f4063cc446706ac01cae33b0e529a8cb31aaded41b3a08c80d90cac1ae2064c019b406cd8ecc07a806bd52b50b92b9fe90a0ca40063c81a3406f06700b7644051901aad66e56406acc1cab3386e6063990383b2e1e010ecb758043b2dc6010bf00b87520402e1c4810b86218059e818fb7e22f5065ec19fd2f623006ccc02194841dcb852905a81ea81b2f0ddf899099b7218ca414a37ef3fd2fe0018e706398bcccdf72190a410ec8658041921066941b273a40018418bd4adecbf98b0419732aa7ba009809841a2406389f062dc1aae06b89adc8943fb21e0146022d2a87b82eb067ccbb01b291818818fb06c8e1e9952810cbb0837fec8652904ef1ae8023e06aa818f806af9dcc2b4ae019f8301a4dc8ea96a04023a23c067f996b12a37b32e62e706c901c64fed93290419ed2018eb6a8 0x41b7d06cbc74a8dc93109040258c44137206e9c406cbd1f02e18c6010f4065eb6594ca4106e84ff80065e819fe06e80ff402bc064f4af42e9ca83067d41b3d4c1a6b06b9c1934067073cc193a06ba4752c2ec0698507f03695217f26ba06cfd1e1bb03c6e3aa5a8112b0e7069d80069f4193a0b8441a6906b94193206c8c196b06dcca73038d94d981ba37280c19e5ca965290418215ef46f367370001ced2b8069ec19392b90b672e30d8cd901ba10065321041bbc381a6606b88192f06c801968062073b8193506b93f72482415262e6068ec600d9321041b3606c8833620640ea2c49403b4c941069bc0064cd1a4fcc1b76065c0196e06c883a32a190a413a3001c6014800ba876042b9f90ce8192e06af4024c80c1dc93209041a3d63c06bb4006ca0ab840ab48192106d91bedf8418257a53a606d98f141bb20649401d04081141ab712f068eddb01b2d0a520df6e1bb4ec1001b252ab0a83c18fe06bc41b616f8064994071b818b60678c1a2912b06ec41cb5063a978131f620182206091e801b63060303ae1c6012f206dd818ff75c64c8281234064e500feb718041b7e5e3542630b07fb4c8241719420a05da0006bf8192334c070a8285bc419bc06ea81cae0638d6e4cc448c19ae2018f706ba81b3a0739c0258c9c1068d5518c8281150d50dd1b5d65906817e806af4ba42e1c4201) (cond (Nat.blt j 21) 0x1a85c63b041bfa4ee071c0bec1c3a0628418e506bf01af8fed610904b907063d0036a5c41a8d975a041ce677e53aa75c62b0518cedc1b2800d952407b67d96c101b365d3586c106e918cc1823062fc187b47a7b9b8ed95a041bb7953d62b0404d049732506cbc193c070ac1c7306cb41c7d00ca963041a24069f98a46c01bec00653200418e006bec0314c941a96c52b05ae9adae1f14ec16b706cb12f81bfe07183f7259641061b818b256ea97c52b04dbc1baab8ed97a056b25cf58ac1fed6209040141c7800db967040141977068880101cb8003072e400c1ceb0065e90050728402ea1c81003072fc0081ce0001ab1065bcbbc3b0196c06089d91cf01afb06506237937a06edc237b53306091bb01b71073dd1fc90b506be4a06598ba14f81b372fe065fce94df18914a819ef5048c1b6f0fa13e06aa40065b4c741841903add8c1a704b337206ed1106cf0b06ec0206db81b3a0e6066a033be71cb41af847e00196c703a9ce81801ac18c19f7068952f12881af7060d0196406e9402eb28187d10b89f00da961047072c81b6b0ba641804388071f0e6065981af52f80eb841805b8d1e0032a4cc1536fdc93290402e42e50f92bb0ab6280024c385ce508cef81a2206da00071c4b8cb892641cf94c381fd8db0196006bbdcc1ce01a65069c41a67341b2106bb54c99c0193a2f206d2419fb 0x100feb84041b355e60029028c1b3837643d06e8019ad071f01aae069b01ce406df81cee073117941ba419fb52cc025d5081537621a057f41bf806384cd1af404ff7258a4172506df8007e07c3710a3062d8aedfe81b7f1cac81bed141b2b00dc213065d3486c1b84c21b041c8efc007a07f06dec9ec9f2e3aa5e817773bd00dac19ffc65d21b055981b24279001b2b07707636906dcc19a0071bc1aa17b84a2068fc44305360657e2067812a41ce1070a549c56fa7746a6188628329256e01b772785f206c8d29b18f486c1749631a041be32a806688a981c73001d01ccd98189efc1b70065f41c6c069f9ed51fc19bd4a6068f01cbe1c1c260e8410805bd9a8803a1d10100c63250403718c4162132206cbbf718ca4153152e5b006ef41b6f5ea47e2a2065f0a801c6d001b81a8c701b6a065dc1c66072b81b680769418a5062c41db706cb8019441c12f20dd9ae1318ac15f706ca8006a073accec1bc1a41ac1aff06d9c19740718d97b6472069d5eb01be306dec1bb300ba846043b6e12013ac0ba4108057f56a418f906c9bf719424106080a9c1b6506482a325d6817a9565351bcc9c1b34a4c951a07727d96c10018818cccc19419ccd01af7075a4cd40258858106cf8196b070e907ad469069b1e8c1bba066ad1d01aac06dc803b6e081b8eda7a057857b48b8bc909403718cc16a06e2))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x5ed41c3a06ba81e21063ac193d87ba64a053f400e93bc0ee06db0187506a981af4060ad3d4b6ab7a50c96318041843210420162378506ae9ba5b841dfa073f81ca20076202049a41bb36b85f287ba52a05994321c8201001dea06de03881bf00e30e03b60e83bf501975077c81a7a47d2ff0c965180432595201069a95081b6e320060c598418a15d68400bd3b10e51f77ba07906a8d6817816358001b7406fb0ec82fc2f03901aea7ff4f2060853ac1dee069d8eeda5a106fa01bea061ac1a7c479074a019ff2c1b6c1ef071e81ab2060ac95707bd7b9feb962907f298ca41fea6329047cd9f155f836a664081a41c2b002e01a7c062bd5ec3ae5c6010c97548065ee99681067994a01cb700ea82dc186306f88306d9079c1c7206aa82063bc03a90b33a70bb06dac2d41968470077941a6d063d01be1081b631ed7b006f069e55d96d850c00b50ba069c81de42e12bf675363397c400b1074e8aa29d7486c1522063a4ac1ac4006efc2c81c393a50af0b7063c0026104413adfea9629041dbf0699c1a6db8ca97a0485eb33d2b906cf018a72a31e6cbea94a061ee996817a700cb84004321d52010fec8480723aa5e81001ba306eb43b2e12015657a50029c1b3b0a60a9073c41ba3076067c019b0069bd2e41c7f06ac5fa12c81d5446006089599110c898e98e18d01bb906fd4bd65d3086c1 0x1095b018fb06884aa199440a0004b41bbdb8d652a053b54c4fa41bf6141cb6c8ed97a05bd81f598803f7474291db2fb69e81001bb8078a8fd92841bf20ec0ed00488fccfd048049c1bb7078a4fd4b5c1b2d061894d4186407d0e30e46a43b5764464072fd6cc1cf3065c81966079b01bbd0e7062a818a27b0071a419ec0cb854806e1758ec1b85d62b041cfc181c7e070e0032a5d010f606188329d52010f4a75d62b049ec1868063bbfb594e414e152547906fa839039400ff3ed06cf59f01da2061f019b2064f039419aafed650904006eb43e03f4facd06c8c183a5240730789d2c818a45ba38706acc186c06fcc1ba506a06af48a01a3e5b8072cc025d500106ba81c6e0d6a10ec192f679fed651904ea5bd1cc81860064d81d800f20fa0f53e80705b707890406ac01bf0067068ec1d3e068d41c200769cdb8e8ca00dca6705ddae325d2810b666d3a6001ba70f20f10f7201bf306d5b406fed2b0706bf418344fe00ba76504506ac81a375b15f10d9cd9b50d432e5d2017ee7ea5ae501beb6b0001df60ef3e2075d4187b32b3a232ea75d63b041b7b060e07f9bb01ca92bd003b43acf803a83c8332a081af8060b54801c3c07407a06de88901c9f9c3910c40068fc3c51ac1ce5072fc19ee067c9ed81c3b06f9c19e806bb41e22063b0193e0d3fc0068f83c01dfa46a06a8830739019ed) (cond (Nat.blt j 25) 0x57acfb81c730ba061881dfa6bc3f563f0059c5985b10e8b07c06dc818a757a0e2077b41a2b071c99e467277e9b8ca74a0403b29941c63ed2b069d3486c106fc00078bc1de316243513f19b801c69068881aa807706db41860241ac7062915b82f41dab06a881c3d14183c3e80a70708c19a60c96218058841ec3071981c99f4fbdba5fd42a5ebc1a6f0aa07583fb54ca415b02e2062b0016413c067ed6b55bc18ab73d06cb01a6d567070c95a41d3e0b35af004f81e2b070e42e41a22071a420670c1cc1b69062815a81df06b2068d01c63635061e019fa3eb06fdd7f95b9cf01a6c3fe074f4013d078a84e81dbe13c43042f0660097623041c41b67061f15bc187e5680b70693ef0ff00da63304700ba842041828060d1ef01c3506bd419f0068c0182e061d0180406fd57f57e9d2988681072a18e43b69d20173606b062880062fc19a9072981dbd771a73d62b041d25004d50981c6213a42806a3e806d801877503ae15201742bc02e1d1c1073c03b17911dc3b6dd20106ddd1d019a2065d90b81d2306fb418ba062c947e07e2071e419fc0ac1c19f2062d019f066e065d02a419e2c8ea93a059073f9cbee0f58ac10648032e0c601066e419770c852180418b2c8ea95a04006efc4c41be112c3ff12a0a7062b2e1f58ac1283ae086017c1b35078d41ca90718cd1fd122061b8e0c87218045 0x10c494032e10810a3006b9dac3eff7258241070a5ba801a61a74781ac47a351e418a116006da81bec0628c1d6c1818e9075e82dc516972943a7ed5236661a00ac6a74260ba54180559e95358ac1b8eda5a0401a21a44741a81a31a024187d13c06d981be800a96330418e4062e82c81bc6b9398021d0481068940215048163f06fecffc1c236a0067901c61252418520a050da7520907aff69e8100207b88ce001781a00a47d362c066fd0070d003f69941181ca509be8d6b64270f473a011a85d85e45f8289162a066f41c3a0ae06e9018bb0780664bd381c326e385ba62a061ee98a813fd13006ef01bc1a2706f9018e3343ace00c8754041a20069005c85e45d45e81c2a074352e41f989819b9281c2eeb7fd6b05af82a41c353fa06dfc18b60eb84080402150081062c81d330ed068d81bf32f8073841cab754920b0418bd56b0eb754804675ba62a0438d5e50c41c62073f9084006d192c90e43972fae12810e2010f45a45b05c42841d445fd066c01c2d3f2066f04941bb169b074a5006ddc18ae06b6439d49c18f4063b01b92b9fe9ff01d3d072cc1a360e66e0061068b018ee6a8066b838c19fc6ec06ee418b800a65350549c2fcf88321d4a017419f4005a45a0d6e107e06dd018a957c060dc183d094913005a05945b41836301c41f41b73062a15ec38c2072dd8ac19ba070a41c21)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1074adcf003b54d41073eae5bb56c106590a132e1d4e41b87c65b041df5428001ed8888627ca753290401f00781f3079073e0a06ff8193706233f0b96318040298c8c1da63209041ceb16906fc58f8193c00653130445fc087531805881d4e58ac1007c47a61d6e8ec113f077a98ec01ea0704bd1ef1e66402a58dc1077881dbe06bac1aef062cc1d38073901c3800a930305d064c2c12442357f17f3073b03a1d060156e87b964a0401e81e11e9076f41aea072ff72dd8e4106b941cfc062b41be407be41a2f0cb7518041ebf141f24075f41db7065ea9974cac175ba64a044d18bd7b558000651bc1e4076e01ae1073e018a906b941cba06f801ef5068ac1ebc0065323057c01d7306d9c2e994601131425087510804006007b801b2d1b81e04ae1bb06128c9c1efb0ba6218040369884107ffed6429051ac03b58d411b000da643041daf0ed1e006ae01d7763e07b84890025d0841065ac19690759906588281006e12981ab7735076b119801b11b31b2612906dd2943881da5063a818ac0818fe06ffc1a6052e486f85d1cd1fe119401b24a25971b60ba63180418aa169766dc63109041835072b81d6c0639c1d70076896dc19448c02e9950120197c0655b85b7072842b1eb01cfd1365d04241974d62b04c0719c6e1cb8047c1b0070f91075a019797a91641a20a21b74ef068bc1a2b 0x4a078981db2cb9d63b0772a54e41fd63209041d634e5014a08d8a23752a23c0bd0718803b72c017aa06fbc1afe06ba81b2a071c53a41f653bd00a9603041875061b419a106ad41de613b57a0a2060c41923064a48b8193b0ff066f56c588c02a5d1c1532a60b041d6c078c81e2e065dc1a4186f660076a9506582c10047bd00307b880081ee7008ad4842cc8b82d01f4de81941c397de4840759cc065c8307da8cf81de907084197a060081d29070bc18c1858ecf660381c3f07694022c52022d22a0b223207c3790644432ffb4c424107da0cf01de706ffc1978781c37065b01d7b1b90677be13c07594197072c75fb11841d3d6165c1e2b43e008a01e8188a0717bf7a9074c85c067a510315fa46f803298cc1001ea4074b92ddd9402280ad2250ae06db81dc3b81d8dd1f070cc1a662346418fe636070bdb840781d9f95ec50f01d28769002ac1a282230ac06db01d5d5cdc9ae8325cc6010c97418041c2b6bd0088c8802a02a41c8dbda070b92fda63290524c1a01d3b065987079fc1cfd401c2373e5fb4b014196e51762f558d15258c68100975330432e55201070b801fb0a31fe4f106d36a541c29137a63d52b041bf037f078d0e8001fb0a11fc1f922106b0e24c1c27064f0da01d6b1a95deb803718dc112b074d0193f6fb069068e489ca31eec187d0628d0c06b803714c41) (cond (Nat.blt j 29) 0x10741272ad5e506c841cba06d00a80a949f04995cc1922241926075fc1fa3078f41b6a0779c1c650739cb072ac19e2077e418220ee1a6063801eb1078c40259008166d00641010498c373d27700dc621041a25064ac19fd075e81921261525078c01e7a06c849a01cf4015b8a843a818bc078b48f818e25f800a741404025d040107c9802a5c4c1009e09d81ac3f95ac9f41e3106790ffc1ce53f7061b01b6a06c98fe16f018ea0e626f078a418e0009741204006627606827b060075eda0819e20738db901b22075c41e6750006526f27adb632090587803194d4110187907e875b63b041f62075b47b01e71da53209052881977061b400605632755018f6075bda281cf74a10087536041e600073203046072d418f0532760b0419b7061ac1f78077b0025c80c1732960b0765cc8241073843889856b80268701d641e306bfc1ca6064f5cca982c10172670ed60018c80c1073a4a401d6b071c419a8076fc1e2d0798c8a81d630dd5258ac1075f81ca406ca53901d70626064c44073a81d6073c078c13c8c380264509a48071bc19a6076f41e61228075841e3f0798d9c47b87c63b06e1718ec1078cc4bc20b01e1061f81db9009981b6f0097535046c81ce1732920b04023e39140390fdc63209041c68065fc1db6078e88841d3a078e07075881d3813d734071eb72e58241064a24ca982c1 0x400c2076d000c2ac1bb40032bc06ef400c1ea900207ab802b40a707cd42944e41cbf07e7c807c9c1daf22e22d7ab076c41cf106ea85ec19a22c19ee076fd5847077b460e8574062c019ba0d4c6982c10e6002904e0ac828c2941f332b75a507c188b01dad076dc5e41ba8067b1ea5d066801f25076bc9076f54fc4572cb9d65b0419b9072f019f1076101e20741960b043ad3f818b6563063b002af135072e82077a019f3681eae6e1067b5af00134078088a01db3076a41b6a06691906fd01cb56bc76700ab41f44c9680ac81f98072e0c2700ff0fb560009631204c0798c407cac1da90c1db71fe16806fcbfb18ca411b953906094013072d06f919e01e3b00aa44b95f0aa01e4aa8826c0f72419310d4f018210fb23c501cb406de4032a1d417ea076a41824065f866b606fb81de1067b1ea04004b0a9c1e60067cf714c4241061f802aa2a60750b70b10b0ca87539052d81ea300a8c4a4e072b9cf08c01caa077c800649030802a1)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v666 : CC8.value h 666 = h 2 9 10 := CC8.value_turn h 2 9 10
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2477 : CC8.value h 2477 = h 9 10 13 := CC8.value_turn h 9 10 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2477]
      cases h 2 3 4 <;> cases h 9 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
