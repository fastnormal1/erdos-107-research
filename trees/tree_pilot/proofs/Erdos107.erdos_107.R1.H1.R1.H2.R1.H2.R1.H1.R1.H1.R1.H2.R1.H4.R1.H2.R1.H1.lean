import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,true)],[(292,true)],[(1930,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x402ea58c101400f9865040480366194101000d98610403802e6184100e00d9765040300365d84100a00c97650402402e1d84100700a876104009f00407d0098765040000000f041e80261d8c1004a0032e9541001bc02a1d501001b402a1d481001c80261d5c1001c00261d541001b80261d4c1003e803659481003e003659401003d803259501003d003259481003c802e59501003c002a59401003b8026194c100600f765004010031d94010000000bc100a76540400e700cba470403802a1d10100c00a8742040440261d1c100f0098745040340261d0c100b009873704000000cf0402a1c8810060098727040100261c94100000007c1009872304006300d642504006100c64250407c0299094101d00964250406c0219094101900764250405c019509c101500643240404c0190c841001e8035884c1001e0031884c1001d8025884c1001d001948481001c80194840101700842120405401d084810130074210040441a8019084810026403819c0190840100c0054212040280150840100184018c848101f006321004010010c84c10000002fc10043211040340258814100b009620104024018c81c100900961010401c019041c100c007210104028c006210504020a006210304018014841410040052103040000007f0400c841410000002bc1000009f040000005f04000013c1 0x10b965380402780a96538040482a610e01006fc2a1d0e01009d43b71ca01006ec3aa1ca01006e436a1ca01006dc2ea1ca01009b43b718a01009ac3b714a010000000fc10a985280400ff0a975280401ac0a8752804023f0d9652804023d0b9652804023b0a9652804012e0a865280400f30a973280401a00a873280402360edc71804017c0a8751804017a0a874180401780a873180400e70a972180401740a872180401ed0fb42180401eb0eb42180401e90db42180401e70cb42180401e50ba42180401e30b942180401e10a942180401bf0c842180401bd0b842180401bb0a842180401b90c742180401b70b742180401b50a742180401b308742180401b10e542180401af0c542180401ad0b542180401ab0a542180401a908542180401a7075421804007b0a975080401280a875080401260a872080401bc00fedc40401ba00edcb60401b800edcb40401b600edcb20401b400edca60401b100ecba30401af00dcba50401ad00dcba30401ab00dcba10401aa00edc94040240372e4c100900dca9104006200eba9504006000dba91040785fc032ea54101c17d00cba9304017b00cba8504017900cba8304017700cba750400be00ba8740400bc00ba8720400ba00ba8700400bf00d98750400bd00d98730400bb00c98750400b900c98710400b70b000a98710401002ea59c100000023c1) (cond (Nat.blt j 3) 0x72548424100ebe6148424100eb7dd48424100eae5d48424100ea7d948424100e9f9948424100e975948424100e8f1948424100e87f4c8424100dffb4c8424100df7f0c8424100def70c8424100de7e4c8424100dde60c8424100dd71cc8424100dce5cc8424100dc7d8c8424100dbf58c8424100db718c8424100dae58c8424100da594c8424100db43fb72e0100dac3fb72a0100da43fb7260100d9c3b72e20100d943b72620100d8c3fb71e0100d843b72de0100cfc3b729e0100cf43b725e0100cec3b721e0100a843faa1e01009fc3b6a1e01009f43f2a1e01009ec3b2a1e01009e4372a1e01009dc3eea1e01009d43aea1e01009cc36ea1e0100ca43fb7160100c9c3b72d60100c943b72960100c8c3b72560100c843b7216010099c3aa1d6010099436a1d6010098c32a1d601009842ea1d60100bdc3b71960100bc83b65960100bc03b2596010078c2ea196010089832dd9601008902e9d960100bac3fb7120100ba43b72d20100b9c3b72920100b943b72120100b8c3b71d201008a43aa1d2010089c36a1d201008942ea1d20100aec3b715201001c82a615201005c02a5d5201007f42a1d520100ac02e59520100ab82a595201006842a19520100ab43b71ce01007cc3aa1ce01007c42ea1ce0100a9c3b718e0101e0a9853804013c0a975380401e90a8753804027c0d9653804027a 0x403b9432d9876390403b7430c9876390404becba843904042cd98743904042ac9874390404b8cba543904042698754390403734b4dcba929040422f987529040420d9875290403fed9874290403fcc9874290404aacba54290403f898754290403f698753290403f498743290404a2cba6519040322cb963190403ee9875319040479fed621904033947adcba9090402faecb96090402f8dcb9609040333474cba9609040368fd97609040366dc97609040365cb876090403633bcf9876090403613bad98760904033f3b8c9876090403b6d9875090403b4d9874090403f8fe964090403f6ed964090403ae98754090402fb43ccba93090402bccb963090402f7ba9630904032af986309040328d9863090403293a29876309040424fed6109040422dca6109040420ed961090403fedc961090403fc2aacb961090403fa2fd37698761090403fffed21090403fdfdc21090403fbdca21090403f9fe921090403f7ed921090403f5d9821090403f3cb721090403f1d9721090403efc9721090403ed36298721090403eb3edfe621090403e93ebfd621090403e73e9ed621090403e53e7fc621090403e33e5dc621090403e13e3cb621090403bf3e1f9621090403bd3bfe9621090403bb3bdd96210904008ce003b83ba2b1986210904008cdc03b53b72b187621090403b3dc521090403b1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61d64cac1017c158a1e594a81017ba12594a81017b20e594a81014f21e58ca81008b950e18ac1012ed0e194a81008b550dd8ac1013f151d94a81013e90dd94a81014c21d2586c1014ba1ce586c1016e9ce594681015f9d6108681015f14e108681006c550dd86c1015e14dd086810169a186a42c1016ad6b5886a42c1016a5486a42c10169c86a5828101694869d4281013e21d6582c1013da1ca582c1013d21c6582c1015f6086582c1015edc86582c1015e5486582c1015dcc86582c1015d55dd8864c2c1015cd5d5886442c1015c5486182c1015bd485d82c1015b4c85d82c1015acc85d42c1012995a485d942810159c85d8c2810159485d4c2810158d4858c2c101097fb6ea6410108d593fb2ea64101087faea5a4100ffd583b2ea5a4100ff54fb72ea5a41014f372ea1a41014eb72e9da41010bbfb65da41010b3fb25da41010abf725da41010a7fb61da410109ffb21da4101097f721da410108fb2e1da41010851ebfa61da4100ffd1e3f661da4100ff51dbb661da4100fed1d3b261da4100fe51cb7261da4100fdd1c0e8b2e61da4100ef53fb72ea5641013f372ea1641013eb72e9d641011a37261d641013db72e9d24101193661d5241013cb72ea0e4100dcbb2e58e4100dc372e58e4100ead3b32ea58e4100f83725d8e4100eff721d8e4100ef72e1d8e4100eed0d3e61d8e41 0x4072887b965a040728cbad64b040676987d64b0405e3724ba9c64b040722ba8c64b040720ba7c64b04066e987c64b0406fcba5c64b0406fabac984a0406f8bac974a0406f6bac874a0406f4bac964a040335b5c864a040336b5c764a0406eebac954a0406ecbac654a0405a9a9b964a04032b75b864a04032975a864a040634875964b0406e0632879654a040630987f63b0406bf54edc3a0405b3876d93b0406bacbad63b040628987d63b0405756b6ba9c63b0406b4ba8c63b0406b2ba7c63b040620987c63b0406aeba5c63b0406acba4c63b0406aaba4c53b040567a9b963a04046054a983a0405ed54a873a0405f2875963b0405f0874963b04067c5ee879653a04067a849653a0405ea879543a0402bb758643a040676cbad62b0405e4987d62b040672cbad32b0405e0987d32b0402b2b7d862a0402b0b5d862a0402aea5d862a0402aca4d862a040525666ba9c62b040664ba8c62b0405b2987c62b040660ba4c62b0405ae987c32b04063cbac962a04027e63abac862a040638bac952a040636bac752a040634bac652a040632bac932a040630bac832a04027275b862a04027054b862a0403e454a982a04057154a872a04056f43a872a04026875a862a04026674a862a04026454a862a04026253a862a04026354a762a04056a875962b040568874962b040566873962b040564) (cond (Nat.blt j 7) 0x5bf7aebf66c101bec183ccbafd9b0406becafed9a0406f7bafed9a0406f5060db2ebb66c1001835dbedc9a040060cdbc6ebb72681001830cbaed8b040060bb2eba62c100182dbaedc8a040060ab2eb662c101dc7b7ea1e81001827b9edc7a040060932eb65ec101daf2f6a1e8101afeea7f5ac101bd325ff5ac101bcb65ff1ac101ae6ea7b5ac101bbb25fb5ac101bb721fb5ac101badd9261fb5ac101fcb2eba5ac101fc6ebb71a8101fbf67b71a8101fb6e7b71a8101faee3b71a8101fa6a3b71a8101f9e9fb71a8101aeae5f71ac101ae6e1f71ac101addcc261f71ac101efb2eb65ac101acf21f65ac101eeaea325ac101ee2e9f25ac101ab6e1f25ac101c9261fd96c101ec2a3e5968101ec32eb996c101ebeebb7168101eb6e3b7168101ea36fa5968101e9b63a5968101e935fa5968101e932eb656c101e8b2eb596c101bc261f596c101df32f65968101deb2b65968101de2eb65968101ddb2365968101dd2e365968101dcaa365968101dc31f65968101dbadf65968101db29f65968101daa1f659681018a5daaea7196c101da2ea3196c101d9ae9f196c101ad261f196c101d8aeb26168101d82eb25d68101cfaeb21d68101ce9cf2eb25968101ce2e325968101cdaa325968101cd2df25968101cca9f25968101cc21f25968101cb97bea6e5968101cb2a2e5968101caa9ee59681 (cond (Nat.blt j 8) 0x10fcb528043f2d4e010fcb548072df652c10ed00b752206d7658a81b5d963a0402dd50016f82f752943500d9325076a3a5ac1a86d93b043fb69e010b86328069d358ac15750ba743804150c860143f0020ac6c191f9805757264858d8453d5a0a75ad0c03b2a1410ea01ec5484f4f30eb5737244058587c3fa60a010fed9880538c1883fa612010a479d4d3f0df98b0ef9fa95d0ee9a5725a80fca658052b72a3b5ac100a86540402a1910100a861605b826134cac100a821005427b279c8fed6a043f21d2010fc875804fd8ef9bbde7c1801854f94b818818c05656f60fecb58044c93c03fb2de010fecb4805fff2d358ac11a5cb7d64b05a8dae403ee91012b30735ef3a50a1013a94f9581bbc3fb29201101c403b659414bc7f9ca4d62b045fda98053c6eb0feca28052943fb29e015383665f466753c3a20fec988055d43ee886010783b03a623022c26637c4b600fed94043fb58e010fed658042ac29f27fb5a810fe9838043fa616014f20fc9748043f25d601303ee9d2010fba75807729d0e41dca754905acf66150a410a85438075950ca410743218053f93b82a58ca01c96ed3b0403ad72037937533567e0a752180429d8ca013bf3bd4f95f75b90a8321805d0e58ac1d97543907660c824105432080400619b2ffb6a8101c8f6ebfa6c101c841862cbafe9b0406e4ecafd9b040 0x463818e86e700b8544041c36e3996c107dfe65409044c818006270b313d46d169060803f6e1e016287e72403b6e9414f76a13bf62f1ff656bc79c2a76e3a5ac10fdb528045b54ae186816a00c75218076dfa5ac133e0fdb7580405fe0aa1344641606fc57867267a4b6074073062128124507f87e87b03fb61e014418f05a756b0a11670cb72180432dd46010cb75280432dd4e010cb754804bd802dd48413a936f4bd2e15254ad00b532407613a4ac100e93250432d50201b5d843a0761ba4ec1b5da84a05d618ca81843a92b057a81e005ed07912343312f67d5f7062c0d871f65928176300f0f10f50605eb07656b062a08bdcd8fe5be901b507712143112d63f67b6af6bd57752b4f700ed96304cf8de09c803fa59417627725650aa54a962a0769398ac10cb731806df695281b7da43a0769798ac143a962a042e9486013e5442f4ab40398c9410bbda5e63b056f42e94ca010125bd3eb6ec06853d00d65250418790680f24220fe630060a19b018697b56ae432e3592c1cb8d65b05cb4d5664e632e84a962a04985ccadf6a12810ba843805d8210e58ac1854962b042ea15201a85d62b042e1486013b6ed96309049f616a58e810ab0b85328056b405ae68390fd03c1e9c3f2e1e010fedb78043fb6d601594ac18685ff62763b7a21a7179cb8d96b040365898100d9646043f2dd601)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x49c87d65b07aff7228100c00fed9306ebf66281ebfd98a06ebb6628116c0feba48049f4cdcbac29d4ca011786740a4321804000dcb72043f2dd2011b41a24b601bcd9ed9cd9c4183256347f42d7a0064c83f469d2dc6cdc85bb5b9418bd0fc07406d78f0f51eb26b1bb271075235381c41e11d58a5d6e99281863a90b04031d51017e574ba62a05d3614a81748632a0432dd0e010fed748040298c94153033422e75ba63a0598f135d4e810c432180406640f017a4aa1a66b80ef4403b658412630675199418240667dafc39c6b5b841dd7af6dfe5ac116a064d56c06f14d0ff819236a63ba75ba62a041b836dd46010db75380436dd52013f052432852206a7bfc5da64a07176a1281c5db74a0769ba4ec184a632a05d2e98e816341330c532180610e98ac1c5d843a0406367f5144f17418d02fd6d018f127877f4627630791fe0e016a47a1766a86e46f872663e5be53e06c3aa3a80682bc5b07ab7bd06e06dc7da54a041c41cd0dc28c4bcbfc1d01d41d98c44b831cc8601071c7da43a0406327f14cc63043e73f0bb5b00751fa0bc1664761726a4061f1b8018296ec63a296f14f019ce90ae1e9dee41a41f0607d85a962a0447a2077c7da84a076a3996c1197b41941f04dc1d0284062c43a73b0b75ac0711f6196e02e05891c85b9a814e0ad1ed41942e950201061dc1dc1881824 0x5e98bbad3194a81ed6f65b04186527200eba440400ae06888197c6bc6b818182d4780609cea17d8183f0669c19a54e24fc061cd1e83b6612012e9fed6509049b81e834343220eba218052f40065e1ad018236b8060a55e8f911d0183b4fc52877e5f24be067f8019509413a34a106099dc4192f00dc76705a901978dc653090423e54f3060b005621daa99e9e99eb819fe640318c94100c532504eb07d41d0280ed846b21d1c91b8d21f060d55a13c88bbf719424107debfdc9a04053d00dc75505ea371fd96c1180194c94146c1c3ae60e016003f194c1560eb9fc6b048941d4053677a062edf8019737a07a241ab0bcae1f196c1b4c653a04ad1bc03ae1d2010701803ae610107006beb9fd6b04366306101de9df07991b8184a6a66a2d97f65b04bacb94abc1a9bacbc97d65b043ee90e01335001c12b99919b13d069403725c415fb3819e907532180718f586c1009532504dd06f46706f9198cc00319494167906098af49a4d952a050ea54a810eda438040067061e9486d3260e81b4c953a0403725441432ed9f65b059c400624ae7e73a0fed653905abc037194416cac8ad0ad82a54ca010a8532807fb654e41853960b069f654a814ad0ba72180400a93218048009532706d3654e81009c4e0ed9748043ae9d2011a52a933d39a8714f58ac10b432180429cc860130fd8d8ad321ce81) (cond (Nat.blt j 12) 0x418e1003f4a8c1a2c7e56f94e1063a0ee419683818e2b84c62b0419f943c1b70699c38cfd81a3557072e06394ee9dd01a2f3edf2a1281067ca8d65b050d819dde3aff72a812640757610feb84805d9aa1718ec11b90b9b8ed65a06e3b65681c95d63b05a8254b586c1a7c952a040067b90c5ee5bb46b09dc1a204b5062f0eb4193c0ecb8780418b93ae7680688cd90a883a5db03fae9e01b7c964a06df215281650a5a23806973573b0b0c85d63b06e1718ec10bf0eb852804071ec4196f0626bd6e506781fa42a10ca010c80819b807e061a41867061952c95a18c16e018797bc4fc42253a063062534426061b40081a3b59be54ecc8c620d24c2807e60649c18b3061bc183f007521105bc54b43b65d60163863663262e6aa73c0bd06e0bc0097425058bc2f4e9c07e20648c19b90629c1828066edea819686dad9af819a0008754504ce41a58dd3d4b73906b2730ba00ed98405406f7b42c3b61d2013ff33f00d875304afdc9609040371d5c13f62580b1281a9aa82a007bb063f019b2062801821066d1e8c196151abdadc1a6e068c4015041c1068b81a6b00752050401d50141062d418b300a754004cbdf72f06119ba54acbcc1989a42c0b7ab0a50eba54804fd8cb0cd93a37258c2412cfbe1258ca8143a4160a900fd96504185a841fc00b2066a418777b2281833060c51f8e894c86 (cond (Nat.blt j 13) 0x100dc8750403725d41dc65109043c03b0c892c018ff063dd5c9ed05b8ca03c692e5ce8116b01dbddc85c018f153a062e8d91d90031948010638418bbfeda869041ae20e64680699c3b69d201101930539062c558418ec5eb0618401d94801063958f1299ad168018b2062e802194801062fc18e60a30fc018981abe00b98420420e1535463064b81a6001df0182e73c0819b10c0069d819a842106c064b0016606ae8182a7f87f6581a225bc76e5151ad3ac7620819d780b907f82d01aaf7344c1a730059418797f75bb4c1ab9060a41a2176d506b0eadd854ad28dde4182b739069d164237bd00b874604ff019233b65b877277606ae81bdcd1bc018f25358ac1b84d62b0403658cc106aa91f4b1f87bd10025509c1954d61b055f41ad2004fae3655281b7c954a043e81a6e3b652810fd7a92a60b732180650f58ac1b7c943a04013700ecb820432e086012bb203cd5cc9004d1f996a83b6e1e0106a9dfdc19ef73b0085425045e4de1cb81a65065e418a06fc0f900ba84205f85d95fddc941a6000b874404fb9ea1cf910eb8218056a46e040602b5fed9609043b15b2e3654a8101ce9cf2e32952813b2e3996c100fecb407b2bd96c17b215e99006cdc9f65b055956011caed65a0467af372a3592c10048ffb58c24100d632504c6ef0feb878041b89f80068c9a8c1ac6dee3259281 0x727f59681b7c843a05eb321358ac1001845cd2a81977001a6a069b0189fbd9623064d10cc18337ed3f706cbdd6210aa42d5f979506cf018a17af06ba91d419fe62f7e9072065f83d14183cf2bb6628157e0ea0eca5480419a40b313b00ca756069f255281019c81a650699c6d9d7ea061f1ea81ae54700ef3dfa145fe064bcfc8da018aa42e060b9f90ef90a985fc0da852807b6be62c1628453b97a019284265f20da9528041b27341a802e61181065bffb650a4116f00dc943055c7d954a0403255001b4c952a0419740c743280418ae0658dd2a54a817c4f018e9a9d963a04fd05c831d4ca017f7001a391a83dee865f006484f90ce818247bc420060801afc5e60095425041b287b50628433371a0505940321d0812d5a81ac196f001a34068d8694c7b9061adde57e40258c1416c19677b60097603057ac18fa063f0fedfec4c8187d00c9742041a7d0ef0fe4fa063a8d06aa16f002a084814e100dc97704ef0cc818744ba067844a01af40098603057941b8fc56f552a54a8106bfdeb03a43d0ff94880372584100dc95304037255410751390ab069d018e11251701670e976901df18d91064f41b2d3c18fb063e559159818f36e266a065e4192b063a018e400874200418bd0eb9848052c81b235e65ea5b436c56c5b02418ff0638018a8061c80321c48100c972205d3194a81))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x11ab1391631f5340350061e029d9d01b7459da018e87fc2a9060c90f07e45ad2805b14e8591ec81924060a0183447436914196206399fd01b2f4ba0b70678da4ee543961b0550e58ac10a84318047e44b4186b06bd87e07ad1cc03018740a3060b81b7206b8037ae10b250e07d425801fb28288182d06dc4b061cc1abf7ad00c985406152586c1190d47c87cc1a3a060b468418bf7ed3dd859b4594d945d5484182707e00d985107b63d96c17ff0f1062fdfcc2b819ba2a600a8430044986804b84e07a803721dc100021d518112e001e41826062e1f98873a08186a66606ad84f8cf85b83522001e01825765469639065a80077060881b6419ce018b87ec27900ba544050a4186b06acc19310608d18598c29819b20619d2c44ec4f021eb060f418371b10fc001ab206199e801d5ff03a0182246006d8818b47e2954c62b0457f3062d5fa43735063e41afc7ff0a4066c178c5e8aa018f5064cc8250a56c4a1e6066e12a4b0ff73a961a04c1e034e3dee90001a7c069e87ac1c9ffd0fc18b17bf56306be90f5fe5ff428819ae06cfc1b6c06906d6296336310650659001d50941582a550e014614253f158186137b06194f1a11a23869c4f45d83b660a011e12a3064b98883ae90e010b84318043ae10e014bf5a94b365431090419af0be4a00eba738043d5cea08681ebfc98a046d42dcc4201 0x1267077062fc3b8187b064b4183b061d41bbb06ef56fd2ec1f41bee7af066a4191bf44e943f90eb5418fd0638d39d1a53b566588cc5c6c98068c01a226214c196b061bc02a1480128774e63c43a852a04196d46d4b57a30b20f91fe4b3a4d962a056e02e9d4e01060efb63e5ac1baed87a040260062b888cbcc18a6062b2617d8ec16c2b03b694a0100183c23d0e4061c41923073684c03850fdbccfbc18f306ecc1b418b506f90a2cc062e538c02dd5181068957d8e6b07e606ec0eb02a18ca01390fdf842e9d52010a74a80ee008e45064f4186106f584b0380186d063fc2f52e41bad43b5f51a43e947d6ef3eb064b4014c8481228008532506d3214e8100183423506b484a02f01869063ec2e52d41ba94375f11a03e54356eb3e7063ac1bab065062b41bbcfed910904037244c1b54c91b0402e95181067b02e950e010da8628041923777065c5a8dee43f9884183706bac19b8066a0193716b677547632a05fe1dfad321ca81a4c872a041e419e3064883b69520146b1418770053210047ea94f646c1b4ca53a040b4d963a0697658e811f52b8061cc006edc1b7a16b06de018ec0608042e006b803b661601068804f9dec01d50041001b755dda418e97fd2aa069891061e42a018350639dfd59d418330b80679019253818291a943d1621fa16c4a116d16536d17d52908ac0c5311311fb) (cond (Nat.blt j 17) 0x13b200a8c2cc18fb12a6f77419a306e804e81a66087c07bc19356f9353a5494d8c542900a89c065981b3e062a91139064d1be0c066d97807063c018ee14d8cd9024e800a8426c19b55bf1818ef065941b3d062a50063b4436236313806ffc2f01931066841aea0b1063e44a018b50659c18754f3062cc1a64061f4ce45d109c6c8ce148c18fd1e51a500a81a066d16f85063b8196406cf018a83c18ec0cd84d881bfc066816f040b0063e018e8127062d13c89886b44dc19326f62819ee06ea018ae062c81bf46be6ba0fa165063f0cdc3b2e120116b42517323d00306fe98065f818ea5ba0b74328042b418f50639449018b14ef066c56ec18eb23f1aa06fc5f95bedaec18f90f7162016065f01b79123062c13b84cc1a3f1018780096325056dcf98cd8cd4cce12a54a817e26b8009e53064f41b35062848120062b4193f061b57bc18a14ea4ac112f064a9bb83b6e12010679418610a7063bc1aae062943ed2fd2f548418fd063e47252eda9453e226774b853a041843b6dd201065a6df694a8142e2e9009cc1be70a3063ac1aaa34193706cbc187b0ba8528052e818f8feda909059fc029509410f70629019360f44f4063f12c0187eedaf65b0419214b16e5065bd0ee94a817a60edb43806d3694a81068972f6952810639edf295281068cd8b9d3694a81061843b5d0e014723fc001866 (cond (Nat.blt j 18) 0x1843d92b06d7210e810018fd2ff00b8644041ae10b864380419e506cc01881be30678d79c03721841b5c964a041c2e063cc2e803724cc1b54c93b0418ed66f57906b8a1d318ac1874d92b0419790ed87580721b646c1c86d93b07723e5ac1375064fcfb4182b643a92b042dd0c6010eb743806d729928196431090403729841edaf96b041972a84d92b06d72a128124f8c1b310aaba8d96b043ae94e010feba58054ea18681ebfdc7a042d4c42013ad71d0e810019aa06bd4706ea019a8062da9d318ac167b064fcc01a2e0066a04f41c63fed9209040258c0c1fed930904186706bc0037258c1455882dd4860106e8419a1062bc1bea573069e84ac1b3906cfc1ae846d3a24f94753a9cb7d96b051c80372dd41066e419a5065f503e65213ae06a882dd8ca01066a31d364ac1ca8d96b059e152e18e810fca858041920062b0eb803fb29c1da8f96b07a9fe5ac17e90ea7438043b1d0e01a74d92b07b3f69e81003b2dd6010649cdc93a55fc3b2d520106a8d8e800c1bee00206fbc02a706fec4f81a6a12e6fb0b7063fc1841abe0669c1973065ac1ba406d8c18af5861f41f352b064cc50c24ef4e7064b576b52a960ab4df81a7036e78192300180196a06d8818ae1032e14a01502d418fd12c6f9066941ba213c069a041f21f1529064bc18a1365fd96309059a06990a90801a6d1aa 0x40067d81a32068b81b790ab5ec26c4200b106626e06406300d941a2d06de02a81c2b068ac1939071d01b3062106cb98bc1a81ac1c78064f44901be1541b01b57957fc1f41b2a700b74d93b04306cb0006988900d9c1879066b50ec0360068a01b730a5070981a2662c00dc761041941c72064dfb5fe5ac106dd43dd0dc1f41d41d019e40ee07376a74da62a04033c06c941be6068901b6f0a1070881a22626061062071bc19340fb5bc06e8c84ac066a10d83066061d03f01b41dbadfe5ac1001a2206db41fc1801c6d064c96e8b905eb8f96b054e41cd3a400b2338064dc1a2006dac1f5e071ac193007b07c7c1818906d41cbb07a072fc49418e25be07e06ff819fe064b16e03ae18a01199070c01a7d068ded721d2815364e607032432aba7d96b0771fe5ac14a4068b819a0743c62b050b40064c0cc9506bd56067e81b6507706fe019f85fc5d807194192a0f106eb96e002dd50810740756191ae072d01cc19256a7071816c6dd318ac106bed7b071019f45ba066c9e0dd067427066065f019b642a0657edf69928100cb8192c00ba8630419bd401af0067d46a81cb006f06d801c81bf3067cc1921a84c62b041df2a18c2413e5422065dd094b2332480019290ba8628057fc39c3ae9d6017304b8ebaf98b042e94c6014f21364ac10feb75805b883aadfb61281065bcff42d4c8601))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x41a213a500ed01a7c06f9c3e56d81a7877cfed9329041c3f5b7062e45e98ec1a310fe071bc1ab35fb4a84704357a598541090419fe0b7410804e85d20c8681b4ca83a0419401283ae069d81be10f362e43e0e600dba8105da5d94fccbe14f56b425fd062dddbc192b1fa066945d068c5b5bfc5b001263ac069d01bbf0f162c7683f243c06ad1e8840f00ef7ee547630a0697658a81062886807dc0123066a0ea41ab16297650ba5418050e01c6e069b86100218c94117a061fda9c7d02c85f7fb618e416f800e941aad47c067c44ac6375065f4dded3218e81182a42bc58c03a306aac036e1841b86d93b0459c19ed127547321a04dc0197837213f873d92b042a805fe0b75438045b818b1739069855fc037c0bd068c81a641f9073fc2f81baf0bf0e00a3064981b7f0e10f16220edb758057ec3b6e96015a0071801a60065b828818f2e18c2416160c1a8021d08c1759003c4ddc1a3f06ea82f01c3d068f59841f01f41caa065bc4d998d9681f81fd7f42f4196b6ed072981bae06d881b606334c1a63068ed884fe419f90678c2951c523fa0ed843804f7780ba7518042dd442010ed7518069d718ac1067c02f49067e16e82ea146010ba853805dd02dd4c6016b306296590c824106d518320a06d72a0e81a83d92b04036a0fa07f77675da62a04036807e067b83e01f5dd213698a81 0x1069fd1c93b9995b70695d069950c959001723f8067dca301ae0070ac4f57e81abc063f81bf1070bce4a1060e8197854a932a0419ef66754a963a041cbc06af019ea76c543a92b041ae9069c59ec4ec2dd5060100b7544041801a791a31280aa7ff12765a6d69c1baa1b2741b5c075ac1a3100fc85b01aba070941c29201beb47b067a8413700b85400402a150813885fa069d969068049567fc2500a7284d98b99d81a6c001ab700d96240419ae074c403ed16706ad41c201325ef069fc1863072cc1ab3067859b51f41ab1063cc1be625da4a2d9dc1a6f6310c85218041ca80708c036a58c11a15258ec14a742ca85d92b0419e1069bd7cc5e43f95f5fd614aa42c120e0cb5208041f98944b41a6366d00580f981aae06fe44ad7a01a78060f01cac06ab019ba66647606aa818ec06efc0295084176100ba540043b6d5201701c6f5e71aa6312019256215e17ef13a0cb5218052cad7698a81066e418250608c3d86b84941a67cbeda7a058a12d50e51f55218c681548632a058a9ec298f646c1068a45a4fd94a001363bc066ec1aa406fbc4858f15071a17816f81aa00638868d9901a3a5fc62c072881aa206fcc1ab0068e19885cc489e91df819b4241a6216c0f10737e80f00ed754806d3298a8100ed874055b41b701785e34767ab0d3a86f93b041d30067d800d8632806d3618e81) (cond (Nat.blt j 22) 0x10e60ed7538058d43a93b41ab916967b060dc3900432341a2a072c01c61065d17919c18c018a8060f81ba006bd81d63067f1ca82e990e01432009643504032dd4010b50c1ab55e91644a4b7da62a0401a742d17306bc59f41af906cb41c7606bd48061bc5c41a2525f00da863054847ac3a52b81db1069e149851a24a243306290182eb74d92b043fb1d60116006fc53931fb6128112900032e1d013c2b0006bb81c3916b6a6087dc1c3d701ca4074e52bc1bff06fe5bf84b01aea06af16e00068905fd095706bb41c3816a6a54b5073ac1aeb070f1b0728c80fd1f7071996dd8ac1c2a06be41aa10c2b0bcdaac5ac506fe01e1f855c440819fd07c7e71fb06cb49c9fec19753f5061bc1a6b06ea9c84017e0688d0901ca21c3f16d81c2906be01aec070dc5a41aa06aa16a071958a8bc96073a81aea00dcb6605a8c2a8306fd81dad3258e811b67be7ba1f406d801c7e26f0dfe07e07f00068810841c7f103e56cc1ab706ba41c34166129127128074d05941863005e90801ae8070cc595a812c01b281e700a7542059bcda87d46fddc46f801783fe401ae6070c458c1ce406b9019f2774070d54620481c6706b881ab028966e6a806490187406a801bf72ec6624a74c19f60618818600085421047a8586e1364ac12c5064f98e97e818286d52e98a810cb541805817176a686e44bf2fb61e81 (cond (Nat.blt j 23) 0x100b7525041ce7064db2e150e41073aae170cac1069a2e1718ac10729add718ec1070cc1a76069d14459f1657c432dd0ca410fea758041be667606190029d9101071a807c1c773c3063f372d50e41526074c4abc2e80747d81cb9064e0032e5941069c4c543b62b041ba2060f001d48481070a97a01d6b071c81d355350a900cb963041c7d06cb8a2ed530cac1b54c63b041a6a069a00372594166b241aed117801977075b81b713660fea74807abf6e28166d001aae06af2e5b70ec10618401e9441cfe064b01c6906de01d2c52c0739c19aa5b95742c1c7506c983b6e6201b54c62b041daf069881a6066263adb9fc6b041af106bf402ea1541065f83a950e0100ea65407abf6d681eafdc6a06d5370ac10688401c18e4dcb5429053b81cf92360051152e58a8175b964a041c3b002075d000c1a3c002072fc006c981c710801a2643070d8385b8c1ab9065fd9ed8ec18690cb54380418805c1b23071b86803070b802dd50c10bd010e41a3706c854061ec5f41a3106b071b05f81cff06bfdae48071801c3e06bbc1ab506abc3804fdc95c8dafd8fc3ec4f83f07e0406bf41afb16417173918a0be0f50a863080429d8c20117616463b5e7425006c10d81a34441a2e06bf81c6917b073f01afc13b1f56bc17c061e05e81a01c6d6a66e006ae058d2e01dbb3c77700086430042a190e01 0x1003853f84305238fed3209053d989004fc0bf060e019fcfeb963907fb658e414f3234001baf4819e7060d402720b906c23e062e81bbc077dc944006b8401cc84c1071e41e20c97d32b0725f58ec106cb01b3cb96ed3b0418e3009b01af30b3077f01d74066238062d01bb63c1c3800764320598cab5c974a04206b90ea8186a1006e76bf0eb97480402670b00ae061233062bc1bb106d96d726128100dc9670725f58ac15a5dc64329041ab906adcc95ea5ab452488c0074941c41d6a074a4032e55c1075ec1b7d06e859e772e1ca4106680197c060b91c19b01ab45f3eb8fd6b0561ff14023e074842941ae5066801e6006a07598032e184106c229062941ba706ffc1d7b0778018a757e072b81cac063ac1955077c8df4183d77f7a307298bfc2e10c2011bb6271bd46d672baec98a0403ae58c11430ec8438047801b75671065d59948d4900c88c06ab81aaa6a6566bafe98a04007d0639002dd4c411f81ba3a253a962a0418a0068881c67842960b04c5d08281001dc1b6d5e4064d57a3b23f5ac10a9643807f590c24100bdf21398ac106a82ebfb2281ec9fd6b040074c41b6d0759c1aa306a85a85a9418c3ae1d6013daa1c001aae06e065a489c1b41cea00b7547041a5206a88f7a4754b62b041d63075841c2406f9c1b6f06da402e1d40100b8752041ca000ba752042a148601))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x10ee73a73206f883ae5ca0106ca402ba121067f01af4073c41ead064f01e37074942d0a981922070901da1079bc1cb006080206b881a2e066c01bf6068f01a360750b30634eb00480ae419fb06bcc1cf007ab0193b078d81d240b32a5064841c2307680c27900eba54043ad486010d3a0f982c12a81aab06e9c19a7b87c63b041ce1001db0077b01cec209066ac1aef07aa01937078c81d2007a981e3e00a972605a3b8065e819760669002a4c801477072f81cbc0eba32804206e881ba006190183a06ec01bee06506901a8d29019b506fb41b2d718ca81067c3f718c2414b4001de553400976330419a3081aa5065f41cb8060dd0c81b7b6f567f00ab03cd4c83d5af01e7d0a6278063d01bf66e452b06fa019b642500dc97304196d06246f00aa83c419ec0f35300a4276063c81bf4075c41bf0077a01afa7d8a9a94a078fcfa8e31fc01cf30b843280428821d0ca010a74328052e01e2a7e9408993d11e81b7506dce61358ec1984f63b05490de0ffbb67d8ec10eda758041969a7d932a040075901b280b006bec1e42cc1c3d642a41ba70b6073ca5d30cac1009fc39819e107926b0639c1be9341aef401caa0087431041a22073a41d65076e81f81e33061fae1f18ac17e306dec1d92b8d301dfe207b8647006dac1b69c87d63b041bbe6b223c4f6feb960907727d8ec1065821724ca81 0x106dd41a2f063ec1c79074c91067c59ec1b419eb062b41d2600be8e1601610f42e6065881c641c1d65078d83ea16e58a81078dc5069ec1a39581db272972706dcc1b712782b90edb858048941cb477aa7b964a05ddee9f71ac10759c3bdbb01aac57406f981ce273c6766ee569004ecbd44f01e230ef2e1064f41c3fa8b964a041d3f84b962a041df206fc41a6b06b9436346730678c1cfc0a606f85b9539419e9074a81d2887b962a042bc3ac400bc44e15dc1bef067067edbf419ff077a83acaf41939070ececc3082b81d260130c2e0ee81955a8ac0006d941b637397330b53b52af001a2073a46c06d90ab91063001a2f076a04941d7800bb04cc1b260e62b8064d01c360630748c1ebf065b81cb8441b6607a8418324019286e4260071b08072da10f18ac1071a440a2060d41c27074b01ab7723066b41a27068969325ca816f60eca438059f1bac0068a95b8fdc1de1520067f019f26f40c3b2612010689dbdd3b0a9c00689019f20a1679001da82e512c56b06bfc1eb80659c1cb16bd0bf2b1064b41c2f425079881d300f4984c62b058941be23a61419f26819ee6f00819f072e46206ce8a907640068953d02a403b2608100ec98604a842a53cd4ec1b353ab00b8049c2e8ab01928070a81dc3b25d20106fedbdc19fb984d62b05ba81b326710b5014073d0206cdd8f5ae04001d7f0eb) (cond (Nat.blt j 27) 0x14be0aa283b25d6011dd658ca81fdc9639054bc2075d01a3306ae41ab71365b70068c1ac4d50896db25bf4ec1c87d32b041bf600ce46801e751393650709c1c2587b963a042f44c41c7a5b25220bf067f83800fec9609057067f06b5c932a041c21ec9f63b0405b917c7695b20b80e007084300cc85e45ed6e04b0bf8197a071e01c7c079c0ac429d6c55fd2ac2fc19f80b96328041bfd062cc2b90902c02bc03301771764c4a8bf01978071e9d075ec1cf2079b9ac19c4309da01c6c2bc0e71dca01cfc065e81da1066f9a2b12af6fb0fb7660f92b7005d4cbc5d84a4bec1977099c01c79701d7a0720c1ba3005d05d41e25071e01e6c0700f47262ad073e98065e01d7f00cb45d05cc1a69739078900372600106998498be01974071d993b6078ad9841d770b96438041ced079a446be2b70e200ec96305c881cf6065d01866075ec19b8d6431090532ec6f42b00f2005b85bdca83fc1801876181d6900c9c5b5b16e7296e59281241dfd07894480bc8196e071c01e64a5c984a04381f061b41c63071841d6673d068ac1a61068fdcc5ae1c9c3b29d6011036a46397293258a816bf0fa06ddc006be819f206fc01d2d062b0016806a85bcdbdcdb7fb258e417aa06cba9f258a81067d55b001650eb9628041df610306fec03261081430071e95001ce506bd41a7d068ec1db472b4f52bb77d520 (cond (Nat.blt j 28) 0x12f61c791d5258ac11002e9508107ae06dc1bf87fc7f40eb975804037c1e30b01762f20c01d508c1067946fcd9c19e30739419e1066d45cc4e86d0037a1e10ae174366067881ce42f0077d5518193806798507de81f785f1637321a0401cc84813a400a7634041dae20193916f1365791a800dd86f42a85c0bb01df14401d50cc1361066f41fb00c206fbc3d42e81dac003d82ec03731ba5f91bc078d81de8077b8e063dc1c3507eb81df016d33f066ec1e7207710512077f0d5b41af37f5084ccb072cc1ab300d06bf068c4b41ab2065d9e881da9332069a15dc39003711b81ba5f71b7077b0c54b963a043f5df01fabd963209041e6e0779018f3070c45a4cec19b7072e41dec0085433041af2076e41af8984c32b041c6b14be54fd110700ec984044c850ec875804caca401ae3076881a61006cd7c03dddd9cf41ac3d13a1bdcca97a40072cc1ea707295bf1e841a6f06a8f66150e4176a0ec98580419019c03661ad07a1ac160332066b81cb007a901ec1e65073061076c41a41e3d071b01817141ae606a881aa06f306577200fdc95041c2307085cdc2072d4bc5fb5be0195d9c1880072b8a73753600fc984044a41a396f4323075e88006a06a4d8818ba07d982a50c6010719c1e3813b32d066a41cab078a1de41dee071f4bb43e0025d0dc1070a81d6b3c1a81db1066a8ac4e3200a9 0x10678d7156b02063bc182d7e4073dd1f9580023b3f407207fd81dae074a9cdc1a6006bd1af1585ce7ae3d96c1062a5cc3d950ca41064073d018c01253ef3f167723806662d063a462403b72c0106bc9ff01824062880372e1c151cbd199cb51e01e36c8d954a0401213eb3ed06b673234062629063942a548601068d801d508410097522041f2a72cfedb969041f7e078e8192b07ae94f41fba07880192d0739c1e380649c1e2e07db0026109c1065a01c2207b955bc03ae1d010eb8718043ae1ce010eb8548043adc8601068bc3adcca015418bc073e01ea1ebafd6b0459c5b41c35fd65429041aa0069f81a360668b25758ac15370eb710804700dcb82055d0187d7e9434fed95290437ad4656fd5260cb843804066006a801ca6b8d932a044d801ff06ae003b2e0c16f4535072e5488743f460074310805e9cc6a58281069ec1ca1b7ca31a06df24ca81ecaf63b044e41ce256053f00f428b7c543a041864c54d62b0403ae00ba852046b41e741b1001e6f06bb8a0e01f33ac07b80c1bb07ad01c26070906f81d68073e0182a060883c418241e6072c81caa0eb985804f0778b26150a41c9754290419ad074dc6f819f177e07c84182518192906cc5deb1950ca417770eb543805cc403ae55010608002e550c1074f4196d001f23074996d06dc18241b8003077f000b60798c017b0800b41e7)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x419b507fd801950dc1064b01a41a7e06a06b07dd1dd82825079ac1ea35ad1e106bd01aaa067d8182506be81d2007b00f6535046c002e084813bf0ecb218055324ca81cbd932a041db7074c71764ca8146b5e800c8523040372944122c464064981d380ba821806a364ca81004f509c9c1abc9c829d0a41f99941921781a737c1801f6976b06107ef81e7a065ac1efa57d07fe81e600659c1e6e07eb018819a9681b2b060d41bf306dec1b65181ae9069fc19eb0618557fa76c0053211041bddbc2e14c6015795a4004e89b5ab09bc291e07b07eec1a70079dc196807bdd5e819a607ea5d9c4060c803fb6541ed9fe6b041b3c414001ee642326a4216a90a10a0941e18fc19a3069b41e7207ee0196707485908752180418fa5d907d89d901e7306590b5ba281dbc069b95bc1fa5763762765074d9607bcc8c56e474794e00b85438052eee3b2568111cec1841fe51f7070f9ed2ebfb1681070c54ed2b0404741018bd071cc1cff06d0098dfb12943071c9e567b8c954a041cfd079901aff73900fe89856ac186273f6e200fe49819fc18f13818f37e87e94a2062ec1831678073ede564524004b19f8fd8fe01b3a07623f07dedce4c62906d634063c0d06988e3c1f3873a401fad079a4193a07ba55b01fe9078bc193c073d81e67065e01f201baeb8fe6b0403fae541071a97fe65429041b2d 0x41e7e22800aecaf41fab0f24746fa0f607cb41b7e5ed2211ea57806cd87a0197606d913b5ea81e7f075829765ca81067d53bd598047006ed0aedbe0ae51c828ad2c1df807ce41df607fc439dab81ce2069c87d888c1d706a2079f5a8c888806ba05c41d3e067d15953b96b0700edba005bc17a87b81b2d06cde9764ca811ef87d932a05e942e9c8201bad875a04196906ad41862003a91b0acd8f5b80196e065a03b81861077e81ab4011a41bad2b46f146b0e92b2103801df107cc87bd9ed9f1a9c0258c9c11f71f61fe1f4068f1ba58898ec1966065b0183f754932b041ab1077dc017c4662af06ea83991a1bb82f5a90196007d07ff419a607ab42801feb067a01ab2066b0284283907ae41eb707e075981e7f066a81fc1f3907ea16f1ea81f19e418c282900543240547d7f932428a20601c99dea82a14c601141d686200c1abc1f21fa5fe1f06e5985d32b04006e981e7b0c1d66675163074c81d306e35ff5fc00eba7405af47a42847a81b290b1001bb6061e81ab816100aa118440758c1b6506ed5ca41ab77a6074bddf803594d4100283f060c01c2106884043c06e80a95b910f82f19bc2cd9e819360730a1e570053213042a54c601101d2a06ac81bb21f07241e67a1c95d32b057b569a5534cac1002e003b6a541075917aea1758ec15a277f954d63b057a0027c27e0b34356bb) (cond (Nat.blt j 32) 0x107fcc1a710dba8007dcd2b92c0bddcd849590a2b9ac9cc81a667260a2c01c726ec069078d819aa2b00a0bcafc18bc101e3e07fc81af8066b9a069c018a52be6e9066b06853962b04187927572e069f428740748c1ced2a606190a95483217b4ac1001f7012b2f4062e448960a2adabdcbc1a63723066078cc1a3b06290af04bc407b901aad0c9cdcb01a7b481d230748419af2a43ac0fba5480418613b32a206be018f8724012a41904801e3107dc81ee222f6bb06aac1da907b80282a6e707ecc181cac9a09b41cff012a92a0bc44a19b418b60ff4c28a86ac72c06981c8018c1e30068e018a16e6066903f4aa8282907ec81cfa133073d8021cc9c10097325046063803b660e0172652b0788660f18ac16dc99fa1bf81da46240e306ed01bb82687200ec8548041cf9c85d62b0404a34a106f944843e0c0a285a95c941a396f9701e29068c4187a6bf065f43d8a8c282007bb81fab06ef4507df0406f8c78261718ac1062c96c41e2c7226a7854c62b041bb50778c01c5266011fc19a1b4c973a05ed01833a5c972a04187f56b001ba8063981831073c9af660f58ac100b843e19adbe8197a7bc985d62b042d81ced23b011d91e03b5ad11077f8197227807fd41ee3077f01ff71c1eaf0087527041e25102003d0206fd85d53bc04730f36b16f466f286c81d7306fb41c674ee06d941d63 (cond (Nat.blt j 33) 0x106306500282c17477b33c173175341b2d060901ce306ed45a893ac060dc2837078fc1af32828aa068ed52a086810eb5418048f0193b075a4a0eda538054ea0868107bc049c1b3b07af41bf5078b57d41aed4ce8ed4f18ac10b54318052c90c5d82c1013accd05b1dcc5ac57fcfeda969041df816172806798036a1541077fe95358ac1064b01d3e0139c4f9c942881e6f0678d41c206d941e77066ac3062e48079f41e6306fbc04e632f1667240678018b753f5a6060a968819e8078a01c280139539ccb850a007ce92201b3307be84f1c8c1e6d06784b9c1eb30a0a41b2f376614824196b430a050dd482810138458538cca8e1386ff07c079a419bd0a1802862063ec1e3db43c62b0427616bc5667360608c1824066f95b018b1062dc1b6e06ca81e70007d52fd3844fdd9cca8ca01e81f343001d0c84106cb01ef30054321044d1bec1e65066e4afc1eab0a0f83dc1f7806fa58e08d41d003b6e881101ea0079b1d4e58ac106ce54d2eb65d68100c892ec1ffd06c8e14a582c1437521a04c5d482810b431080404b44b673c2ff1362fd7c1bc1e3c12b0a2d1ae01a64062b41a627250a2d81c786f2066c0ad81ee70a0d5cb0707dbc1bf206f818bc187106fd818ee22c074b01e3006b65bdc18ec0097327060ca582c1441b7652507baf21f58ac172b06bfd05cc82810b5410804ee01e3f 0x1076b81dac0b71418700d6e5dedecb29798ac10bf0a707fa1ee01f705b50718dac81bfb0e70170a2cc1eb207ad01970ca5d62b041c73071c58941963064e418ec00df419f6068d81eb00a85a701437c1b3071d41fe67260ea7b5068e41a350718dacc1c67061dc2c45c97edebc19790b2076a405340a1a14c997ba51337b1b2068b8cd070a1f08175285e4196609c943a5ed01a34065e018765fa171014cd22f97b20b8068d418690a80818e83297ab065fc037b37945c98ca41934a5c962a057fc060286452e1ae54ddd4c1ed9a294f01af207ad81a2a3302dd2e58e8107bc480a1c41b7700d865007fb594a4165db74a045b41f819214f8fed85290419797ae06984193d068dddfc18f52f12f5222322060e418e0321075f55f321798ac10028607af372218b41d2307485a881e277a8073ec2f80414994a1236f38dc40194c84153306ba41ead06884c9dd2a58e810075435041ee707b9419e7008754004286606db01a22064f05841d818f9078881e7e575068e9ce5de1dfc193a6f80a1075e00181f6800a1a0369060c40294842e5486010093651f5008364069d801c1a2f00607ab00141ee10043611fe00307fe00082866005dc5d4cf85b0f060981b3106cbc1ce5071b41bb706db5be4b3ae060e4283907bd81e6112d06bd41aa506d84454a832a041f27066082c01ab406ac81b62))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x13e66bf07fa1eec1a7b2a9065d04a81be707cb406fc66427f264233078e83eb2174cac1002987e8f8d5f01e7a0a18c19b236200dcb810447fa0a1c01cfb27a07484036e1dc126a5f300b874005ff01f270a2ec1be1135565078dc1aa5065b003e10a2bc2882807d81f5ff81dc1e0efd5e02861066b80372a041173072cc1ca16f0324064c85d019af2ed67b070b41c3d0b96308049981c41b386fb1a207bc01c66079883e41fa106be0bcfa5fd8ec12fa66852206b857c5abc1fb61262f4a4c932a0418aa07bc2eba5d681069df2b64ca810097527041bb90eca218041c320659729f996c10ca721804007706c1eb3b41ed7f33b60a5ade993c8294c860157876e06cb01b2006c9aa2e58e8107be5cf11a836e952017b9065847b11c4197a066801c6606ed81caa42eb5d873a041c79065ed59ad7260e81b5c873a044b5c973a042c826bf064841c28076f01f7d0b400197507295f903ac1dbb076e5301fa8197407290ca8ae83a41c6e7e300785584ea81b558c1a9dfc3f5d12756f7657b97e5a4b963a041b2407ba01a3c3621b50c1e680798019720a0ec385f881f20767853c62b041c7507a8c006853e5603a73a87e63a9124695b01b2207b981aee064dc1a3a3606c1ca0441b200a40075323041bab30b1403fb58c1ed8fd6b07b67f5ac1065b8a0018ce894eda7e13a4065c4ca003fb59c1 0x10018eb738012b418eaed9fc6b0404ab06ad8016b06dd4016a06dd8016906ddc04a47f7004f1ee4013b67901284594d9404a016487b964a0404a1d96fc3b040062f0ecc013f0f400ac88dc013327500ac0a9002af954d62b04012f1f500ab07d401322ab654d32b0402a96e5004bcaa19530cac1011bc4ca96e58a81011b44c0cb8012d46c063b4046b12c06588046a12b74a962a040468129064d80467071a00466071a4027c46506580046427b27f0118c1c6801188193c01185a8c0277672009d951d0ca81017d84f800fd072ac0061e81cf0001879073f4043b061e0dfc00f1061dc8d8026efd954290400f326cdc654290400f11fb003c019bb003bc98c0061bc1daf010c4186e76100186d0789400e566200391ed800e363b0039da8400ec2b2003902a50ca010038c69005be063d005bd0648805bc3bc016ed69c05ba066bc04227ad01084197301080dcc03ff00d96350400a3a402618cc1002e05cc00b300d64350405ad7eb002b079c03f45b9008a859805ab00a52120405a900852120405a73b5016985a805a517e0168828df8180c1ce406a88283d066d028e219dd402e9d50101689680fa48802b0fa028418287be069f07d4e89b881ea01ddcc1aa2063906fc22ac104dc1cac2f8002807fcfa02a5dc81aa10638c1aa70a0c9fd5ce4207c001e7e2647fa0c057d0a93e557f07e) (cond (Nat.blt j 37) 0x41d6c0eb07de01dd8e40364c881072ec36e886010b77fe0622f10a4ddff08004943ac1fa712406ad418600c3a0ea01f7707dd419280f8060f019ec0a50ed12106ec419e607eac1b9fd09c49d0183006084f07ee41836060dc1873430075bee324ca81001ab307e94306a36b081c79301926067a8007d906069e43a91b028819e9003e4183c07e9c1a390c0358c80107d88407be03a028019e746a069dc5cc1baa0e7001dc1c75067801abb0e7067981fc00f42429710a1d8282807fb01fb8072882901c640a7901ab20a3c42c42941aae06794183907e0e606ea8d9820761c19bf07e9000b006ab4183806ea403258cc10f40a9f83ac1f3e07cf01a7300fd935041a3f06a8fb1bf4ec106096e3b19681001841e03801aac07006e7e706f060bb2bb65681060881fab060a41828004e03b01b747ba0bf0a38c3dc32d0ca010db4328043ad0ca0100b74330418ec00cb74404036e11010a38c03add10156d07116b0758c287e1c1aa3076cd0e460818f224dc828210b20a6d41d08bc2e41f3106dfc1a660002e9d1010a2c82a82801d370b007cf41bf370d5fe0ac7ab0fe2223f007fb42d018be12000ba756043aadd728ac100f0f00b5076a829c1f41bc8074d02b41b7207ce82c41bf064a1ff0a9002fc8ac40ef0a4981ecf8c016b1a5005a87d801691ff005a08d4016d270005c4cd404af7ea (cond (Nat.blt j 38) 0x10fd0fe0a1d81baa0aa0659c18e2061fc1a2b0ee0e4068a04b039428c29311380ac2ee061a02d8186912000206bcc0385209443d9fc44075881d3e0ed0a1d01c3a0a80e70dba438042e90c6010ef0f10a2c018380a99c398182e0ea0a4cc292d07d0e106890018d12c07ce43cc480706ddc1ba10a30b207f94287d3340e8060c000c3d40081f3b00212a00206bbc007fd01f830800720c1f3507a0041c1ff207c1210b777c074e01d340f30e30f20a1a8be41c3006df82f41bba12307ee81f42a8187407cc0193a124001aaa0700be07cd5cfc1b3d0030ab940102e400c2a7b0020aae40181f301200a0881b3807507ed01ae60ad73a078e01fec0b90760fb0b12f30c4a82ab406ab02f81f7606cc81fc3a9d5201064cc1d8186d00407cb81b360737380b70fe06b901fea0740f90af2f10ea8548041b2d0a1bc1f2b1200f207e8c1aa4064d5d2a18e8107e064981932073064c03e41af80b3061d428600b6003c44982a6612340287d0ba42b19aec1aa20097430041dc1bf40a0f81d82aa112b0a8dc1fae0a7c828e707dd82cc406af0807f983b0186807006ed82a4182e0f5323063e4498bb418ac131073883bc1f7e07df3b23d8ec122b061a81fb7064a41879436075d61f24ca8100c0b60a0ec29ef0b00074324042a7d0a38c2a610a1e01bf007ea82a2f0ff073069f43f83942ec2e01d72 0x40083605370003143ac01419c186a0055082fe004541aaf0051340060fe0060818093f100707dac0182abb0070a0a401828ae0062d6baec95a0401480e10041c4840142bc014e0e4005210baed95a04010f0031280021260030933d128b075901d600ef))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 1 2 4 <;> cases h 7 8 10 <;> decide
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
