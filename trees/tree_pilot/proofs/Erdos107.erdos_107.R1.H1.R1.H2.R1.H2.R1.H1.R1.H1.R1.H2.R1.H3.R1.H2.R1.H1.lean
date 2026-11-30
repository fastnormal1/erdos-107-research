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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,true)],[(564,false),(2477,false)],[(564,true)],[(291,true)],[(666,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4012f1390c4321804012d1370b4321804012b13508432180401291330743218040127131064321804012512f05432180400e007653080400848c00f00f30ba92080400bb07652080400b9076510804012700fedc404012500edca40403403f6e94100b00edba50400fe00ecba50400fd00edc940401c03b6e4c1003d403b6a541002f43cc036ea481002ec3c4036ea40100900dba8004024032e610100800da98004018032a60010040b100ba984040000003f042b802ea6081002b002ea5d81002a802ea5d01002f8036a58c10029802ea59810029002ea590101300f98650404403a6194101100d976504006100b87650407c02e1d8c101d00b87610406c02a1d94101900a87630405c02a1d841015100261d941013000001f040261d8c100284036a54c1001a402ea55810019c02ea550100f00c76540403402dd950100b008765004007800cba47040000000f04021d91c101a00ba934040000002f0401d94d010125402ea488101000a97250403802a589c100c00a96250402802a5880100800a95250401802a5480100400a942504000000cf0402a4c94100000023c100ba9120402c02508481009009421004020024c8481006009321004010e004321404000000bf04b004321204018024840410040062101040000007f04014840410000002bc1000009f040000005f04000013c1 0x43fb71e01009c83b729e01009c03b725e01009b83b721e01009b03b729a01009a83b725a01009a03b721601005fc8b02ea61601008a82ea5d601005e02ea1d601009803b719601008902ea59601005c82ea19601007a832dd9601007a02e9d9601008d83fb71201008d03b72d201008c83b729201008c03b7252010059c7d02ea61201008b03b71d201007c02ea5d201004f82ea1d201007b02ea59201004e82ea19201007a02ea55201004d82ea15201006b831d95201006b02dd95201004cc7802ea60e01006f82ea5ce01004b02ea1ce01006e82ea58e01004a02ea18e01006d82ea54e01004902ea14e01005f031d94e01005e82dd94e01005e83f2e4a01006a43b2a4a010069c6a83aea4a01003ec6a02ea60a01006982ea5ca01006902ea58a01003c82ea18a01006802ea54a01003b82ea14a010059831d94a01005902dd94a01005e02ea58601003982ea10601004f81d9506010026c0144e00144f002e5094100316800416900516e00416f003170002171005945a02ea48601002d82ea08601004b81d948601005b83ad08601005b02e108601005a82dd08601005a01d908601005982d508601005942e8c86010058c2e0c86010058431cc8601004fc2dcc8601004f421cc8601004ec218c8601004e41d8c8601004dc2d4c8601004d4214c8601004cc1d4c8601004c4194c8601) (cond (Nat.blt j 3) 0x1fd95439040275db85439040273db75439040271d97543904026f2fa987543904026dfd6543904026bf965439040269e965439040267d9654390402652ed98654390402ff2eed9876290402ecd98752904036cda965290402e5f9865290402e3d9865290402e1c9865290402e2f9874290402e0e9874290402bed9874290402bcc9874290402b7d9864290402b5f9863290402b3d9863290402b1c9863290402af9865329040332eda96190402aed98751904032eda9651904032cfeda90904032afda9609040328eda96090402a3326da976090402b3da87609040322eda9509040320da9650904027998654090401f32fceda91090401f1dca91090402f6fed21090402f4179fe921090402f2177fd921090402f0175ed921090402ee173dc921090402ecd9721090402ea26a98721090402e8fe621090402e6fd621090402e4ed621090402e2dc621090402e0da621090402bef9621090402bce9621090402bad9621090402b823598621090402b6fe521090402b4fd521090402b2ed521090402b0fc521090402aedc521090402acf9521090402aae9521090402a8d9521090402a6c9521090402a406598521090402a297521090402a0f65210904027ee65210904027cd65210904027ac652109040278965210904027c0fedcb804027a0fedca80402780edca880402760edc988040274 (cond (Nat.blt j 4) 0x4047a47d87ba92a04047847b86ba92a04047647976ba92a04047447785ba92a04047247575ba92a04047047365ba92a04046e47112164ba92a04046c46f83ba92a04046a46d73ba92a04046846b63ba92a04046642e876a92b040464875a92b040462865a92b040460874a92b04043e0f1864a92b04043c854a92b04043a754a92b040438654a92b040436873a92b040434863a92b040432853a92b040430753a92b04042e653a92b0403e3875962b0403e1874962b040220854962b0403bd873962b0401fc853962b0403b9874952b0403b4863952b04022e849752a04022c849652a04023e839652a040431a97d51b040426cbd321a040224849751a040422748321a040420548321a0403fe547321a0403fc546321a040421621a90b0403ff521a90b0403fd262821960b0403fb721960b0403f9521960b0403f7621950b0403f5521760b0403a93f3217650a0403f3feda969040232feba7690403f2dcba76904036afed9769040368fdc9769040366dcb97690403643e7fda97690403623e5eda9769040360dca9769040370edb876904036eecb876904036cdcb876904036afda8769040368eda8769040366dca87690403b5feda9590403b3fda96590403b1eda965904033e32dd98763904032bd9875390403abda96539040278327d987439040088d802773353249876439040277 0x10178b6a7d96c1017836a7996c1016faa5b716c1016ff2eb596c1016eaa5f596c1014da61f596c1016821eea5681015fa1aea5681011f76d3a4ec1011ef2d364ec1011f65d358ec1011fe95358ec1011d72d354ec1011d4dfe61354ec1011bf136e0e81011b7136a0e81011af136dce81011a71361ce810119f136d8e810119ed3698e810118f13618e810118713694e81010ff13614e81010f7135d4e81010ef13594e81010eed3594e8100fb2d72a4e8100fa90ded32a4e81010d6d32a0e81010ced329ce81010c6d321ce81010bed3298e81010be13298e81010aed3218e81010a6d3294e810109ed3194e8100ee14921eea4e8100ed948a1aea4e8100ed1481daea4e8100ec93fa16ea4e8100ec13f1d6ea4e8100eb93e996ea4e810023b900ead3dcfea12ea4e810023b800ea13d0fe5d2ea4e810023b900e953c4fe952ea4e8100e8d2d21daa4ec100e861d6a4ec100dfe196a4ec100df4fba1d2a4ec100decfc2152a4ec100de4fb9d52a4ec100f9a12994e8100f991d61d258ec100fa1d5258ec100f891c61d254ec100ef8ba212594e8100ef9d2594e8100ef1d2194e81011fcef951d94e810058e59364ac10058619364ac100af261358ac100aea61354ac100ae261318ac100ada61314ac101292df2a4a810128a1f2a4a8101282172a4a81011f9d72a4a81011f2132a4a81))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x405350096212042dd8860166cb7ca96a0401a13285311a843948c992acbe1960dcd2bc7b16e9444f296d0ed4bb130694a946f00fca8405d0095210054cf65d0424132e0fc87480402a54541682d5042014028c1ed2acbf03c5a56d009654204183a594ca41686b9b01498bfd0b90c168c3fb2c6010fecb48049d44e03e83d0b840354c9c100d932505399188ec16b43fb656010fed968043fb65e010fed988072bfb66810feda8804eb8bf8d80bcc2e1c86010b87548051e82e1d02014750b87418043ee1d201dca872904d98ba42f801d500810075410043fb2a2010fca848054d8c4f8da86529046ed6541907b594ca411c5dae3f29a81dca6529040ca9ed6b06e3fb5a814300b86548076595024100eccef72a7b56c14b00199fb2ff6ac10128faffb6a810198f2ffb6a81011ffaff72a81015e7b3ea6281015df2faa6281018e36a7f9ac1016cea5ff5ac10178fa1ff5ac1018cb6a7f1ac1016b6a5fb5ac1016f721fb5ac1016eee1fb5ac1016e6a1fb5ac1016df61fa5ac1016d721fa5ac1018a1196ebb71a810189ae3b71a8101892dfb71a81015ed7faa5f71ac1016aee1f71ac1016a6a1f71ac10169f21f65ac101696e1f65ac10168ea1f65ac1017d6e9f29ac1015fee1f29ac1015f6e1f25ac1015eea1f25ac1016d29eea5a81016c95de1eea5a810179b6a7f96c1017936a7f16c1 (cond (Nat.blt j 7) 0x50f3617a4ac1008c43c0dad3c13f801d4c8c106c2e06ea4711af1671270cb8748044016b5a84ad83b58e10ec2b0da13b52d53ed941794af86b4667f67d0720cb8648072ffb6281cbfda8a044891b15c019c3c81a06d87e65b0403a15aacbfed7a0439cd8939d8c90d52bd3d47cb7fe6b04777f994ca415230740621653fd43b1b156fd75e62b04ca41c401fc1f91f65a337c5a54ab0647c18cd981f803b2e1c10e806b4300a13ce5e25ba372df65ac1ed9642905714b854b840a533b52c4fe6bd06f36f739652a0486b2df596c1015f50ac036589c107bcb8d93b056bccfaa1f64ac10a0325ed9650904b9803594941cb8d65b04c007a47bd5d87b11f92075cb7d93b056b56cb5d93b056d14c0cad8c9433767b56452e00b875604efcab194f64ac14bacbda65a05642f3064ff4b32b23756ac4330ba7548052db6a3a5ac14750feda7805ba75d92b0400f8a87d65b04f9c036589410b8752804ab0bc93fc2e148601a85d92b0401bc1b946e18ca43f2dd201341a8c81294452b753962b04ef02e1d4e0126640ba118d4b448c01bb1b54fe2f96204ae0fcb84804c903f2d520167b4224a6da7e96b051972f69d6812c78e1d698ac1064018b8c0b86218048f2a1b64ac1cbda87a0401aa4d96cda0ca47cd5d8a18fc8ff03fb596010a7cb7ed6b040258c94147563c1e070d9d4942dd48601436 0x5ae12ec4b05a86d93b056b15d3b6190a414394775b366fcb7d86b049e0c01898a84fc1694ac8c56f6ef6b44b76655bb74036a19410baa65d92b07a5950a41068009ed8883f6dd20152c5723c036a1c8157f5650eb0fda878043fb61e012aa42556b0cb74180432dd520100a9635049a2df6a1a8126bb7da85a055898e8c95980cc4cbc898888540cd43d948adf699681dafe96a05d21486814a3069017d4a9402a54d412aa1478c1b0026f2690fdb848043f6d52011343af56e5626e827526f6323271fa2472a53e3086b019c013367e4a13ae56d2a43e25b90aa4fb06906a442e194e01ed865290761ba56c15f64e45ba46e1aa3774b80b6d86e52b04026962c12e67947c0065327041f0c017b09949909b4bb44b19dd1e83ace9d4b13d18c18b98b09a48e01e432d5060114eb81843c9d5258ac1363547621a04be92aed761ce81160008fda0cb8548045f8c95c84023d06e654d92b041a43f05bb2e365ac15805e45306b623d6202f51e826312246672a1f22fb200258840100b9615050b9a914985e02e9952013e9f9653290516a8cb8f96b0533028f61ba4ac146600f23c0fb37667b529302e9d4e010cb75380402a1d5c12ad2ed1e2190c042ee1f596c1087521804ced2d96805d800f542d4bd2cc7c3f5146b175d85e62b055f81b4ce404bb5794f916b4754b9199f49772ffa628106b)) (cond (Nat.blt j 9) 0x12d88802dd8d014a36b11f13aa279019e8bc17d0bcdad82b03d986f91b84335b87235265a05e67b34f01e000d9620045982b94b44800399494123a2366603fb0ba52180769798ac127c103a02ea94f98ac10751ae1fa96c13670bd017b5ad5accbb8af45e02ad0d002e32e95be1ddf57c17b0badab8e8c9d8dbc9c8290bbc80ee409286c1bed3f95e1197b6594e412270db8748043842a82b06991e07995dbfe96a049b53dcdf82c84cc2cdac4288aec36d506010db754804f9002bd2bf6672e00feb8480439c900fedb00403b6e1c11a76f24f556f5775b54a536e2f05a912f06a46b5b10685ad0692b13bc33c2b56a53626ab07b2614b30f60aa56ddb8f96b076ffa62810cb8658043b83f431d486014edc7da85a042c8ddc9b002b763e56978a1c61435bd5a31292ea4655ab0640632169fb6dd4e4113a6a400ae0ad4ac99843108141adc06c17f6ea4ed0740065325043b42c82916a01f854ac1385a400accac020691833fc696addbd7dd9ec184d98dc098c1981ac2c002b22b1143fb6d201605ecfd96d558d6a5088e5b75f52ec2693a0db7e96b04500e9655058fd4b402ad17856050ffd6d0df4b2680d8f94c94b18936a3a56c100aad8cc5d8ff56c8afd96fc53e242e994e0147332ceda65290432d94e01cbfda6a072ffb5a81dafe98a07597a4ac14b9018b909cfd55c10c803b6a141 (cond (Nat.blt j 10) 0x1b7ea65a042dd5060101ae8499054c82813fc00cddafcce0dac3958a0dbc3b1990ffc03e595414e95a16b7669f95410906df2a1a810b7410804cf5d21886811f53ac00cc8562600cb742042f4c958ccec0ca5be5bfc3bcfd03f9787b6be5ac1078c7da65a0406786b832b32d6b532e6265e85e06d700feba505d81756130a94036dd001303fb5d2013132b14863bc33e5f717d0b800e9635052e17f82d42d97e8bf81ed0a4c89bc8acbfaa0ca416f72bf0e73b0d7ea85a056e1ba0f9c2eb1f614e8112100ea5ac0ca133dce5053a149f8824d28e1ee46b5f072d456e18b0cadbb839045f67eb5286439c03a588010eb874805e644889b82c19e09e0e8d0cc3e403a66ad32032640c736354dc03a4c94127a00db840043fb612015f87b762a6263256e83bd2b00ef1c2f8036d90010fed64807597a4ec115c9085af47cfe96539048f87f992a6db8e96b04ed85ac3ac2e9568ff800871e243f5fe721156d17c9ed98f0cd5b88a4733b73ad23c2aa0ad0b20f700600fedb405cac03fae5411bf6fe00fecb6056a17b919c1cd7f1bd0ab8cb41affa54c2416a506957966b00bc4bcd6997b160fc1be79bfc34650715fa2ac4bc3e306906f6f76a4fe95209055dc19d9a402ef503e86f10dd7d96b17a837ae63432d6bac7da86a051a8eb8e908cca842902a43b802ed483e1a4d45e8457d8bd435e0 0x4e9cbdd90ecb848046ec68c18383202f200b8753050e8ecc18a27a9009620204c0095212048c8321486010628c0321d5016f718881a8ee365d6814fb4f527e0fec84804acf23b656811654f58ac10029c6946987229a75d62b07fb58824100eb42918f58e510ba75280528c32dd4a012ffcbeda7a0488dac80369d541fed632904ca32fb65e81fed960907b67d96c14b800da95105bf003aa36d6a161e6ad3ac76f1654f476e329968122d0ecb54806d7298e8176e158d18b19d041e687ca65a043b21d20128ba9689bd92c406274b466b5a5003b6a160143e0b85318050a5ff87d47850ac7990fd4dd886810eda7580579217298a810ec853807b3f6a2814bcda7f96b059897886fc06fe6f937937706a430399f4df1cfc4d508802a58dc151998ae325950641625f965429042c45c58e1f9bb6fe62c15ad0edb7480698f24ac10c7a0ff88884cd1e16e55bc3b69960100188dbc3fedf299681feda639043b2dd201cbeda8a0406f136975bb14d8fecdf58898d83b6a1e010f65a34f777e77200feda5055998e075a000dca830589d61b966141800dca6304cb0446d0dfddf899e0c0b75408046d55c51a8763732f42201bacd8db98d90d980298c9c146a52f5fb57d874c92b05888dd43bd8c9ec8fcd8b93c0cd8e72a3ff632a90b07fa98ca4132ac86d92b04d303add060114fde59504241)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x10ec73b43a7fd1f36e56e16bd725b7d965a04984e903a5ce03a88c48a0321d4a0114be41f4cbc2a0ebf23b65e810a90aa53d561b8d952a0432e0860100ddd8bde8d4f8042a42b060ec1c100e57344337f61ec06f3daf9ae8019484c16bb6b50ad6fd6fb00ca961059c91d5c6e214fa9c98206f215e49b80427342ae129d4a8100ba75304381cbd0b9fc479dae5be418750bf0792260628c0ca9d65b0772a5824177a53501bfcab00372e1c1c87d65b0428803b261010aafec960904da54c1dd404223fc0a242d0eda84805c952a8187f2764ac387f08dcac02d42e1502012614b55211e00a30dba1584ca9990e6b45653bc46f2a50ec85480429403fe421547630a052c8187bc975409050bc6edae37258c2416636673376afca7d96b043f29d6010eca758072bf65a81ecaf96b058a89ee9cf64ac13b501de5df8fb8fbc9a5ffd4061b0cd0c8018b717f26b638a84c62b05a9cf53e53c6eb3af538fdca96904183a6ba42522b0eb754807729d4a413b00d8c98c0bb3adff5ac112f00fa4ef1ec0cba9cf58ac1b8eda7a044b003fb2d01ebfdc7a07fb2a5a41c75d62b0403b29d010ec754804076f7e43e00b6325062a08060f49062b1c848e9fc0500dcb8204500cb842046993f0e43e3b721eb492286ab294913f8a9cb2bd3103403bd7e176c0b30623ed7ed0edb848041d9b94f91e9c5f4183f (cond (Nat.blt j 13) 0x478018f517413113e0edb548044c51a2d7698e8123177b2f82bb52e0cb53180432d486012e7123b5da62a05694047f4791275361347a34a2061948ec1fc1c1d43b09cb5ca41c5caddb5dac1d9b8dccc2b40479060a11f91f14d44981bdc244c91884cc19337a67a24a1061914e51993ec3889c419653f0064a45e46c881281296323ba732dcaf96b0430630b357b23e5ac13ac0f9011c41867064a87b7ed96a05ac329764ac1a53d92b0518804724770608418764751680bb064f819221ab52e0ff0684f426a54032e110112a43246c06188192512b77a764064e42e440ac70dfadfb6968124f72932b3330e22a94f58ac143e011cc18727fd471164761064d8ba82d94a83ec191100cb744057061f43fd7e849c2d819394ef2653e4322326063f46985b5df10b8192100eda8205dd418ae0a900eca86043b4c06c196378b7ed65a06dfb29681dc65419042e87ca5d62b05c800ebfda8a07aff7228133f078fc6540905bf2a1f196c10119818f536e39aa830118d1950ec1831063d08a876793092cdb4d6a9954c62b0407e57ed461439060bd38018f20f806280032e500173a73e67a2c2988d4192900c952504ecddac8f04f03d43d0b9b2df656c126b2685e4fd65329076594ca41ebfd98a06df2596810feb74807b27f5ac1b7ec95a04043243343612900cb84005cbd2d14a018620770e4 0x100dc6530419b906394197b5ba4e7061850fd4a0be86cc6c8de07e94d89062b5de5df479f71be56c100d96570440e30b5eb8f96b0721b656c12b20019b406380183c0a1b7eda6a05cbe98f64ac10018a11e84f54375201f23a9065cce065949ac19b1062f41839064d1693f7194a41c65d92b04ab0036484c1728b8ea96a05c8c2de98fb4ac1c65ed2b042dee3fa9a81b8fec6a07abf72681ecafd9b05c96dfb29a81a65c92b04066c17f7ee2001d950010999819374292b33785aa4ee062d40061b46e418e7061c86061985f5fb13ac18ae2a47b6369066a45c57f5fc8029949410e70b8066b8ac42940254808112a3ea4a2dc6520905dbea31952810bb77800186a4e40619c19be061a06d0186d061b12f938c5e019787eb4ea7c02550401009541204d8656d5068100a954504010c40810659c2e95060131eac19a02685f23345a4009631205400854120402e195010cb8418043ae106013beb8ca95a06e3b696816fa432a54c62b07b58c4241b8eca5a04dc404b34b21a34aa387bc036d950126f33100b541204595ed12cc187662dc965429044e998cfbddc7b6fe5ac133f6e60edb4180401d5048100875450402e1d5010b85418054f215324ac1128cbda85a05dada8c5d9dfcedd0cd1a459558105cc8281012945d929928d4f04e9ea52a0186b26152e12d1c18ac6a15ba7733e5733130)) (cond (Nat.blt j 15) 0x4186f56300183c2675746e9063a1dc8197d062e0196467d7f000a53250403e61541edaf95b047fc037294c11ff53cb7da52a041869379cb8da6b0432dc86013266a2865a90b0405ee56b4ad576268368067a57f82916a8ff019bb2e1062bc03b6a10116c2200ed8648043b2d92011fd3e324037219c100dcb65051c11b8186012e00eb74404bf83f83fc18f75f4063d45062e5f841881827fdca9090772be56c166cb4ca52a04053d4a725ee5fdc70018ec53c560079062912895accf47d87d4eec3c85888f419b02b6061e818b0067f01928065fd5068ac69818b40eda528046e0032a54c100da65104037195c17b6a84c52b0658f14ac17f0fdca9590772a542416690ba6218048103fc5bc3f43c7fb2a5641fd963290519c3a06d007ea067c018fc061e1e204a63d52b0729b54ac14f800fd5e94fa4401acd4c07941838061a81a419ec063e01874065bc182a3b733a1a58f54ac10f57a30f7ec9fd5b06dfb25a8101abd4b0194187046e5373291e21e13a7229065f0a881834565065ac40678418263b3060a0cdbf6590a4100d9655043c0181ea83c818ba0613e8014a418b51fc46b5342260625683ba065e49fc186d4f7303b698e014ee203843c2dfaa5a811018b75157d676173972997b4ac10fea6380407a47a6ca6d95b06a1f256c17b803f6994a41da6f95b0418af77b013f974ec (cond (Nat.blt j 16) 0x106a80da0dfd6c419a71fb1fe72a4a12251dbc08801abf76300db87505cac4912dbfb584241fed6509043064994a1ad5aaedd7586c12371f500aa5b8dfc88b46940066d819615b42a82c7e9254021c8481069d52c01962062e0187e00fed65048a08897a0fe94bc7a4fb86882e9cc2012202294001d4c081749652a057a7f994c241c87e65b04e8c18366bd226a8d952a0400819e70019ac5aa064dd69d6a09f839018ef5e46263c1a70067ddb89da5ed5c893dc7c19c891ad007652004193a6bf060907070069ac18600638065ff0c7b4e9c547057a1781f4065b92985e47e65cf58ac10169c19345a427b30385785afc6a9d9819384f4060881b8183e11599ec9af45069a41a6d66f6ff23eb8ca97a050b90dc8bd7d889805a5064c968968c9e4a0bf5bf6bd1a8764064d93c8182006c060f372a596415fa7af6ba0097212041a65062a1e8019a9067c3fb659641069a19a9be87983b4e811a4021d04815f91ec0c87218045c321fb56c1974d51b07fb544241009c15f02d818bf067b418f92f31c18a323566c5ba066c819a677b6f2213cc910192d6a67f934e74ca52a04187e2acc7db86a058b8837a015e88c819a32340b3062816dc18be5fb6292f2266cbda86a04372dd201009a82c019e72ed4b9063cc19f55a22b43742743419acfeda65905ebbfb65864108192562432e47d33d0a3 0x41aa97a617b28eb1ee418b7567063ad4f4fbf2e3a5ac1641860063c8192023e7b41ee4611af060f87854d92b06dfb616812ea47ba75c92b0418bf724ca8d96b06a0f64ac15e101e8d8897f01d9882a1364ac1065f765950a4153406490019509c1062b4192b1654612e13af2ea002068e405f85fb066888f86a1471262e2533a87a93a7063ad7cc19e9098e051e04e11d90019a13c19aa67b6d8c4eb9ec95c032d9520100cb864040065f97dc1b583857a53ce8d7bc19e562a3a40639c18e9634da8f96b04f8c006b5f406a065f17d4ba1630d3a028e9d9c832e14e010cb875805e84dfd9c8cec1aa20668d7ac19e16263a00638c1a637b92a12a2edaf98b051c7eda6a041829375853d92b04d9b1fb616817e53bced8f96b06df619681017a41857b019735eb0622bf357fcde418bc7b227a27b008742504182900b874304032e1d0107d62037d6b817600cb740048ac186c061e0186806190193eb7d852a04193f748652a042f76a3e56c1ed8f95b054e92a8f8c3fb1d201c7ed96a071fb61a817f9624016f419675bc5562202231ff06398ef4e901a605e54f672f198dd6c14896d9bec19a84a6066901aa536d066b08a8c6f57ea6b5136e1d46413ff007521004186a00e858e822251ab22423d0019bd5b90658d148abd6e018e24f200da87504ee18c87e81a3b6f65e00668d6ac197f4fd))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x5597723e5ac1019e43b59d1a0668c19eb3fa7fd7018f75450659c7ac1e8193b5adb8ed96a0403f725410eca87804ed81cd5800366067e819ff6720e9675670079066ed706bd41b3842000ca963053adcedce418b4065e32a7f5ac123a5a1dc654290418b600fdc65048b854b2b8ec95a04ec0dad4eae1f196c17e04620eca84805bac9ec066d66a067dd99c3859ad391cc8197157b062c5ad0192306295cd019796e8a85c92b0617b24a810eb8548040372a081ebfca8a043fa152017ac22d53b064bc8899e92f03a1d52017290198c1a599419b70638c196f21fa7fb2e1a412f706af9af4032e18c11774b94bc1ad062a418a306c99293b23f5ac1ecafd6b05ca0b9498c0331067a98f42d18e9980190196afeda869055064b41b224b67240658d5b418a36a6063d41877404954d62b0418a0cb8ed6b054ed388a5f94fb018f18e419e6636064881818dc2c0192a06bfd2cdc84196056a06281a8c18f2061d1c8c196800d98550403659401a8ed95a072fb662814bd26e5f4378b8ed95a04400edca0053d08b41878477a85d62b04062e4ea00feca406a1324ac10fea848040066d58c18b4c842901af36f5064d01d1bdc193c3bb069e8196c06688186676b2a5fed953904036a5c41a8d975a05ceaa1f656c1069d18fcffd1951a0006895eb0f2fc62962b07f3401950d4106a90036a18c1 (cond (Nat.blt j 19) 0x57cd7d7fb299641fdc96590419ff5a3133001a3c06ac04b0183a3a90bc6a8069f019a8439068a819e23c7c0b5393002590d4106c957dd2855989066ed5a15a4ec97ad7942b36a1d4e4100764120478c03658cc1964d21b041931069fcc9818e3069849d81dc6b07903b8eca6a041b94dc7919f8788000ca653047986ec18e81e30048c1a336ac6ad065fc6066e40259500100a9645041afb47767d069c5c910b8399ba079c02994d41063cb698c824137737037600182b6a40fe0ae6aa6a867a069b81a10ac1b2a0ac06b101ab9063801ec18e20aa46f1b3065e17a0036594c1060e419370a85bd46f22e222065cc19a1065b4183566d41388ad1c0a60658d5cc2949bd3fadfb2168101aa02ada95a9c3ec1a0190ce8c85cf81b213c50c19750a85bbcaed96a048b419703372b6060c80065ada95a882a43e41ac1b6806bbcaf5db1da86a59858fc7bc19a9065f41a6d07a7f04e54e2323062e539bb3f662816f32a6001a28068b5a8da803dd9f4b064066b419f506c8c19e924197106a06d990b904fa76a768066bc19a75b10e70780639dba819390dfd09e963ea1358ac1019f19ec18b9064d5610f841ad388bfddc93840365d541b8ed97a040064c9ed55a08fdc960905ee818b17aaa8c975a051bdabd2e12d4007f67b0ef676678647b41f0182b064f56bc4062cc197f18eecce01e01939 0x473e05720f9066dc3e82a03231ecfd97a05db4cdc00ff06a81bedbe1be45bc19eb496ec90679418a7067fc18e30eb865804192e2be2e07b172b4a5067a03ec1930a8ed96a043faa1e01eafd96a04ee8eedfeb6a18ca410bf0638019ac064b8ecd5ec3fb21e016bdc8ed96a0401676f3069f4a0b86528048e56c819e26266200629828419e006ed5ee4bcc85307b52ac06283b5950241654d62b04197a5655ee33406edc19fa0edf2a56815ad07b5a501bb03c8e854c96f32ffaa281ea9fd6b040069d5b95bac4fc3bd7e425ab5ff061fc19b906eb9588192f7320668419237b2067dc8c81b6152b57a3694aa52c066cc2802dc28c192b064b418305bd5e36a773a5b95702ed5b7001a746e713e0ee6e46e53bb6ba06ab9306ec41b7132e7b7368067b9eed7e037bd065d0af01970528638064b8d814a819ec1627311ab2e206683727d96c15b34295e506b33c663001a7206b9db944f0ee5b883b01baf7b5067b17d97f088c1bec32c06dbdae01aac00a965104036594411621a9064f9cbc197c063f8b205068d019feb8ca96a04032589411b41a5620b8ec96a046c40069b04d839819e60a006e9418ea5397f5570a87d62b06a1f14ac10648019220780a413a67c72d56533d07f00ec01a695ff5bb0610639ccc803b595417f163813f00972100419bf7b401adc38003b2e0c13fb3b62f15fb)) (cond (Nat.blt j 21) 0x1420863c92b06dfb21a81067fcc9f723e56c162a006cd506e8058cf45cf5ef818ff064857df2e194a41063f03ad95201067cc02ea1901ecbf98b0403ae1901065c9490fb49c109019faecaf98b0772be62c100eca64049b03b1952012fc2faebfdc6a04196926100206be800dc940101a600030698401418bc0050639401019f40098651040081bbd001ab017f067ec1897ad9068bdcf12d819f9062ec213401c9cfec5f81aaf72a7281cd0615ea601a2e73b4b5067e04a44909c59066e15ad5b019fa122062e84ec18f40678019623e7067a04ad7b8ef4457f125b7ca85a06df2196812ee1250af5f2001b6872472706ab05ec4067dd2a1e295d95d4196d5e7541a2b7384b2067d418b7128063c419bd064fc1b7d2c19f1062cd58158c48fb3f69e8106780d8448dd7298a810b0330001b6572406aa4fd5c841aac1781db067d16ad28402e18d0106afc48510689e1d364ac10fa5e27334ad067c018b21334419b0123063b019b8064e81b781819ec062b94ec34ac577cbed87a043f569819bb6bf0fe005d0fc41aa57206fe0d75e0381a247314ab067b83fc3e819f00f8062c04c4f066b9df43ed198b984c0cd803b2dd4113b3ed001b3f6fb06a8dbf9bf155be301a2272f4a9067b03fc1b723419ac063a019b4064d81b7400ba8760419e7062a54d818e57b41019ed064cc193114b8462e3 (cond (Nat.blt j 22) 0x447a55eb0037a44390027a322c01e88f0cda803b2dcc13b9001be30741f647306f07234a06af01974068e019ba065c06bc197206756c46c2aa101b302b85240feca680419b7caed98a04006f80a1f347006f06c1c1ab9065b46b0a9d1a41971068d419b7783fb21a0100eca81041881aed067ac994186c067fc19fb067dc1af1a6d852a045906dc19b2b7ed86a0618f64ac1001bddd81b07b51a81a44458c6a1b596c145206c9819f0062ac19f606ba818650b1069f01bee626202e419ea62eed6fd5b058e57a9ccd7f0006c06906706b7731ea066601b24341bb512e068b019ae08e4050c19f4062a47c0e98ee01ae80618c1ae4624237069e82cc626426800194189dcc5e4c06abd0fc19634286c006a7711e87720670642c1bb3068a819ac12c581b22067d81ae800a86510442cd637067c418a642606b9418600ac069dc2e01be96210c19e518ce421ed23406b849842c0994077006876f1e6062065501b202819f0060fc1a763018a506b902ac1be8620a87d52b0419e3fda8659058d108def57a4fb6a5bf56c163b03adff56c11260eb7218072a7f56c17b6006f8181d9dd301af816a1b656c1a86dc5b076a1942410679419bf061e81ab9060d02801a6b06ef42a17d407634d6764201af4067a01aba00ca853041be1069fc1a69064dc1834067ec19e3066fc197dca8d95b07b23e56c1 0x400835039c28400c3a5807f00306cc80101813a08c80103b16a86e95b040101841a6e00420193fa54ca410037ee062f8008182500206bcc008989c880103812f89a400d2f403fb65410020651ee1b300306ccc03660941001b7106dbd2e07ac18819680bd1cbd00364c841067f019f61af00ed3250419b176500ed535041aeca86ed5b0400df80ea000c795b0f500206ca12c800ae4c2c82b0c50406bdc3067d47f0ad0abc1a3d068c41b31ea9fd5b0400b049ee8e288c42cc8442b3faa5964106b89fedbc01ae07f1062a654f64ac1068d41cfaa3e56c1c7ea86a0400c8b0036a14c100206ca80081a3700206d8800a90a51b74a4227383060c81973065c46e45f07832fb69a81067a14d000c28d5ec00c1b7c00506fec019e9001981e90071b067a0071ae07edcb9659040181e94cc015e991d80)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v666]
      cases h 1 2 3 <;> cases h 2 9 10 <;> decide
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
