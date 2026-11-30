import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,true)],[(1725,true)],[(1690,false),(873,false)],[(1690,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x402e6194101700d97650405402e5d94101313700a97650400fa00d87650400f800d87610400f600c87610400f400b87610400f200a87630400f000a87610400ee0a40098765040082840082ac00ea0a000987630400bd00edb5504006700a98520400e900e87540400e700d87540400e500d87520400e300c87540400e100c87520400bf00a87540400bd00a87520400bb00a87500400ef00a96520402c0321940100900a86540400e400c76520400e200a76500400e000976500400be0ad008765004007b00edb45040000005f04032e90810000000fc100a9842040500261d1c1002dc02a59101002d402a59081001e0021d90c1001ec021d5101002a801d95181002a001d951010029801d950810018c03b6cd4100000007c100987370400a300b96350400a100b963304007f00b963104007d00a963104007b00976370400640087536040062008753404007500965360400730096534040071009653104006b0076534040069007653204006b00964340400690096431040000007f0403b6c94100000023c100db92404000000af04036d890101f00a9622040000000f04021d89410040087526040000009f04021d49010100076522040480258c9c10100096325040380258c8c10080076512040280258c5410080096313040000002f0401d94081003009630304000000cf0400002fc1 0x4988361d520100980321d5201008f82a1d5201009c82a595201009ac31d95201003f83fb70e01003f03b728e010089c3f6e4e01003e03b720e01008c03a1d4e01008b8361d4e01008b0321d4e01008a82a1d4e01008e431d94e01003b03b710e010089021d50e01005d821950e01008c41d950e01005dc32e9ca01002c432e58a01008c036a58a01008b832a58a01007d83a1d4a01007d0361d4a01007c8321d4a01007c02a1d4a01008902a594a01008882a590a01007a821d50a01007e41d950a01001f032d8ca010079021d4ca01004d82194ca01007c41d94ca01006f8321d4601007c82a594601007c02a590601006e021d50601006d821d4c601007941d94c601001a032d88601007982a588601006b821d486010048021948601006ec1d948601006a03a1d420100698361d420100690321d4201006e02a594201006d82a5902010130cb930804017c08753080400ee086530804017808752080401a7076520804017408751080401a307651080405803fb7101004f803fb6d4100334009b004e9000edcb40403803b72981002fc03f2e801004dc03f6e501004d403f6e401004cc0372e4c1004c4036ea54100000013c100edc840400b500ca9840400b300ba9800405402ea5c010039002e61d410049c0372d8c100594036a59010058c032a59010058402ea5801003fc036e1941015) (cond (Nat.blt j 3) 0x4032cb987209040369edb420904007eba9420904007cba932090403a8f9632090403a6b96320904033ffedb109040074fba9109040072eba9109040339edb410904006eba9410904006cba93109040274b973109040376b96310904026d986310904032dedb2109040062ba921090402699832109040268973210904036a96321090401f90fedca80401f70fedc880401f50edca880401f30edc9880402fe0fdb9880401ef0fedc780401ed0edca780402f80fdb9780401e90edca680402f40fdb9680403350fda9680403330eda968040086f803302730cba9680401be0fedc580401bc0edca580401ba0edc85804026b0cba8580401a50cb98580401b40edc7580402650cba7580402bd0db975804017d0cb97580401e60da97580402e40fe87580402e20fd87580402e00ed87580402be0fc87580402bc0ec87580402ba0cb87580402b80fa87580402b60ea87580402b40da87580402b20ca87580401760edc6580401630cb96580402e20da96580402e00ca96580401fc0ed86580401fa0ec86580401f80cb86580401f60fa86580401f40da86580401f20ca86580402ad0ca76580401600fedc4804013e0edca480402690fdb94804013a0edc8480401eb0cba8480401e90cba7480401230cb96480402a20da96480402a00ca96480400fd0cb95480401660a975480402640e87548040 (cond (Nat.blt j 4) 0x1006dbeea50e41006d3aea50e41010f2e61d0e4100edee6190e41012890e261d90e4100edfee5d8a41011faea1d8a41011f10cae61d8a41011bffb6d4a41011b7fb6d0a410068beea50a4100683aea50a41010a2e61d0a4100e8ee6190a41011b909261d90a4101187fb6cca41005dbeea4ca41005d3aea4ca4100ff2e61cca41011fbfa58ca41011f3b658ca41011eb7258ca41011e3ee58ca41011dbae58ca4100db6e618ca41010e0fba61d8ca41010afb6d0ca4100582ea50ca41010c8fa2e61d864101097fb6d46410108ffb6d0641004e3eea50641004dbaea5064100ceee619064101098ef261d9064100fe7fb6cc641004bbeea4c641004b3aea4c64100ed2e61cc641010dbf658c641010d3b658c641010cbee58c641010c3ae58c64100c9ee618c64100fc8ea261d8c641003f2ea50c64100f8ffb6c8641003e3eea48641003dbaea4864100dfae61c864100be6e618864100f90dea61d8864100edfb6d08641003b2ea508641003aaea4c864100fdbe58c864100fd2e58c864100bae618c864100eaffb6d424100ea7fb6d0241002fbeea50241002f3aea5024100eb8d9261d9024100e87fb6cc241002dbeea4c241002d3aea4c24100f83b658c24100efbee58c24100ef3ae58c24100acee618c24100df8cd261d8c241002a2ea50c24100dbffb6c824100293eea48241 0x1017815da1da50ec1016fa1db6cac1011e32d36cac1017d258f6cac1016c1536e4a81016bb0f6e4a81016be9f6d8a81016b7176d8a81016ae976d8a81016a6176d8a81016b21db2cac10179258ee4ac10178a58ed8ac10178258ed4ac1014ea61ed0ac100abaa4ed0ac1016ea58ed0ac1014d261eccac1015f21daccac1016d258eccac1015e21daa4ac1016c61ea58a81016be16a58a81016b5d6a58a81016ae12a58a81016a5d2a58a810169d52a58a81015a94821da50ac1015a13fa1da4cac1013f21e50ca81015e90dd94a810158a1db6c6c1015ea58f6c6c1015e258ed46c1015da58ed06c1014ea1dacc6c1015ca58ec86c1015c54aa58681013aa1ce506c1015b18ca506c10139a1ca4c6c101186192486c10138a1ce486c1015918e508681014f909d946810158258ed42c1014fa58ed02c1010e25cec82c1014ea58ec82c1010d25cec42c1014da58ec42c1014d18ca502c1014c98c6502c1014c18c6482c1014b98ca442c1014a085d94281013c3fb61da41013bbb6a1da41013b3eea1da41013a9283ee61da41013a11fbae61da4100ff7ee5d924100fefae5d92410138bee1d924101382ea1d9241012f91d2e61d9241012c7fb6d5241013d3fb658e41013cbfae58e4100fb7f65d8e4100fafee5d8e41012caea1d8e41012c119ae61d8e410128ffb6d4e4101287fb6d0e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101bcfa1fe5ac101bc41a6e1fe5ac101bab23f6da8101bb761fadac101baf21fa5ac1016d2a3b71a81016ca9fb71a8101b961fb69a8101b8e1fb65a8101af32a36dac101aeb29f6dac101ae17d17c97db6b0406b66bbc87db6b0406b46b9a87db6b0406b26b766d987db6b0406adc7db96a0406ab6b387db96a0406ecc7da96a0406ea6af87da96a0405686ada87cb6b040116a000d6dc010fd400d0a8010e8000d580032e6181014fda918ea61f2dac1014f1a8a1f2e5a8101aeda821f2a5a81019faa1ee5ac101a872b61d681019ff2361d681019cf2b6d9681019c69f6d9681014bea32d96810199fb6ff92c101997b6fd52c1019ba1db6d2c1019b21db652c10198b176e52810198f1f6d9281019869f6d9281018ff176d9281018f6976d9281018ee176d9281018fa1db2d2c1013da972e5281013d6972d9281013ce172d9281013c5d72d9281018d21dae52c1017a261ed92c1018c21daa52c1019a61ea592810199e16a5928101995d6a592810198ae5bf4ec101982e5becec1017e7b6fd4ec1018f2e5bd4ec1017d7b6fd0ec1018e2e5bd0ec1018dae5bacec1018d2e5b90ec1018cb25b6cec1017da1db6cec1018bb25b50ec1017ab176e4e81017a3136e4e81017ba1dae4ec10168a61ed0ec1013f661ad0ec1017a21dad0ec1018825ad50e81017921daa4ec1017895e21da54ec1 (cond (Nat.blt j 7) 0x404c3d03e15b1cdd6e9eb58a1eefae594241009654504d3a596e52c10feb988072bfae6812f22e43ae341d8c42011555132fd076431806e50c4241eb4310905a06e003a9cd03b924d45400e54700e156172c5757695af7a25fd7b04e307546e63d4a04760ad2ec0740bd24032a1cc10e22c1c01f14d93dbb6594241965b32b058b9654290550763208041d8c86010c8632804301af139c1ac1e4047d46d2b5591e42e12e82911dd5900372a0414f700fca84041c8a076432804bb032190a01b9642190415084201b93210907acc842410ca9328076a7acec1011c8b46e4f7b94320907ad0c824186a943a055002b51b91a10e02a54a5bd1894186e5950e4153c730965b43b041855d5da2596d0ac16610fd9748043f6592014315c2810e4a8403f6e9014644a506f43e4ed5a55cfc8e90150c820176e590ca41b97432904c9432190e010ca743804cc4ba41d904201076421807ad084241b942109043f650a01ed94109046da7eb4b076a7ad2c10fda75805d6a5068101080606f4220734f30feda78043fb6a201a75db4b041c83f29d60147d3400724232792ad42d5ea3fd06e5226f60fed9880429d8c2010a762180429d8ca0137f72f36b0fd965806e5884241b9653290414c8420101bdf2bf6e681001cf2bf6e281001972bf662810018f2bb6628101bbf2b6e628101bb72b6e5e81 0x100b96450404f916a56c0b40b55766384f73611f5562dca9439049759432a07f90c8641001d90c2010b1eb9430907f90c824187a943a072a7f92c1013bc5815882a82ad5b1681781ead8b8182167c060bdcf53dc1dd43002e594c1075b965219042842881dc1e03214860136833a0a20a34859f6bfae68100fda84041894e41c01eb23fada81c8fda6a042a2d97ad2c10a60ae85a642a0428fb6990e41013904d56d5e801b188dfd8025949414eb13a171243faea20122e22a4663663ee3a61be2a6654932b0431d90a010c762180590a4c6c1621930b041f4013f4bc12d5e17b54e40a72201330c7632804012f5374ba12b5bf7b3414a44cc230a0a5004b9be8f5281321364b912a5aa7755be7b252c0be7f142b3a93a32650097327043fae52010feb978041802902fc73240e10a00e2054321806e5c842410a50c8721804298dbc2a42a82ac2be1ea50a810049875204b112252406c06d56263e7f10b60c1917c8fd96a040124153f84a1dc84b12bc4814881a81ad4b14d9a13ae4c8241eda93290418c7d401210b553300fd984053e84a003f6a5410fda858054e9b952a43e93f01901954995e82b861f5eda763907b6a50e4100943230428c6886a018fb6590e41003e49a02a50a92903d578dbc9b527630a043214820123a85a932a07b6588641d96e32b072a7f8ec1076210807f8c84241)) (cond (Nat.blt j 9) 0x137cc5d873a0405a21f3673060f84a9b856ec31d9020100c7644043841b4025900c14fb2f176a52812170c542080403150901964210905b642910b0431484201714fd6f9d4aa46c10018330ff25a5bc292212e590e486c1015d479999818310fd7f75ae4890c7432804010c8581874a93b071761d281283150c601e96542905d52a4ec1456cc0061a95b46f98f818290f55a6965432907a590ca41eb9432904d22c5af0c543080431508601643920b05d52a4ac1eda920904000964230558c6d18d19a1ec55f25d508641e9642190590a486c1eb9421905aba7e96b07b6a486411ff854a93b05685d4ea4ac100c5434043150ca010c5320806590c824101ddd4d869d89dfc96a43c43c89202f8186e07f07d63b060bd9d418686e3061d94f82f44884802fd3d92a0584284380384498588e91ce849c28c32990e010c76438042886bc1a81ad68c412a12c12b87d942a0767fad28100fb7b6990a41123069016d96c82e8ffc05bf76a52e17f5a10e90ea5ab5ff0605b55b35b10b9109e8ea02a01b48abae9d8e410076434055c4822e012d48ec8f51854ac5f15f839839d6a17f1de559001d8c8810e00e1547632a0551d8c6810c873280432150a0138ceb964390489488d5900321d1010c8741804321d0a01417630a0509d8c6810c54108042fc32108601c5da84a042fea12ccac1008b5fd87 (cond (Nat.blt j 10) 0x1274728063f1884314c42010eb5f21b022d537642a05c6a8009642105cdca9429044bc027367b455c16f888d3a13c81934064d97f89bd9c46e46e81bdbbc18ba6376b50c43208047b41d0c8201070c4d763a04794895a8803659481fca9329043fb596010ab0a700da752043d43fb5d601007641206592c86c1b96410907fac84241d63eb2b075dbacac1c54d63b0450f10098df062cffad8ca4153f5ad1f24b77f94e10648d7b48f9af8183b6262ebc5d964a043a93307d89547621a050dd88681243b0ba8010c4081417320a0589d6e2ea1cca41007631204321cc60101aad7908d5ad418325e2472378623ca9db2b04b8d6dc321506013b60bb017848c8afc86b22e3626061f4182f5430c84201ba7432904962014a98543290549832150201546210a0405bb22c2b90c874380418286b3181c8aea1769d2811d7e08ba87219047dc8016dc8a1aa018256b07b54671a9543762b0432150e0106d85d974a050dc842810fed858053d87c70f61ca810022231b12002241b45ad0608d8b9e9c791ee50fd0acff4fcc4e86c87f06d46d86dc29d90e01534063914806e010c8420117e43a762a072b6592810fca4380405a91fa6ae062897f16c57885918e9898595f941f018e147d07b0742222200feb968048d831d8c60100c7634057943951a852a252243e4a83ba3b8653942b0431cc420106d 0x44fc067f2f0770063b5cd9de002a4c941c3da92a07136a4a810bd30813b16417716101bf99ecbb01828066ed964842813286b96a22f12f373d76b064d818e86b37311ee13e42e0c7620804031d890100962030431c84201242de590c864112212412513d13a0b9170654910b0659508641eda91090431084201872a91b071361ca8100b9c18ba0790bf7673e4c3d762a07fae48241d7eb96a040062ad4f819a06fb06299b9c18330bb66a2bb76f0097531041962062dd9c4192e5bb3f507d3c1f01b08e801d90c011351750af2e3249d09cc1a1bbc89c1881d084201ba87429061d2a4ac16a4129439210a054e48428185a943a043214c201019a1af5bc4187c0b1064941d0607306323112d2bb1ed16753406085980ac418b00fec758044421c76eb2b07b6a50a4106c5402b1065c8999991ae5bb418780ad064841c369fadac106e788b04a0ad87a0588182463b2ac760064d1eb819756ae26067431934b6e2226965b21b07fad0ca41068235da9eb2b0432a50a010ca92180618ea4ac122ded921090717618e81229864d92b04622520066a6ae1be6312a27360659c8ed4dd886813b17590e810076212045f0ee9489afc1fda84817d22622419dd64eb2b072a7acac1c8fed6a06192a4ac11fd00ff650ec86c1063138064001e18949ca9eb4b047feb4209041d9082010178d3dc1939623)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x17e706591a915c10f94858c2c1734eda9309048a4fd12b08e04cc4a80066d8ad0aa90ec7a1abc99c0190c8c12e27772bc01b1626f1362061901a2b064fdbe52d482e7009642506592ccac12f90e223123d36a5cacffacc82412b02a4516320a055a43214420172d859321a040064b0192b6ea33b00973230478d31f00097647041827064d8b825d0842410042103047943d149d906811fa1a16a50a811f423372323f232ba8743904a8085d0c281b9643090406e816622133b284c49c5b80cc5ffc19f26beeda940904aec8e458403fad0c1feb42190419ba429217640a0403f6d1c12a7278272229fd4321905d861ea4ca81ca9d43b0406b73287a8065cdafdde9ce8cb8b1fd0c76418047dd7c0ff8413c16f1f6672624416320a05518c86811b60018c842016201f22721361f5426310a059f4072d6b03216b8067a019e65a4067062f9dcdcccc9ccf9be44c47c45f5bbc19ad20408c416a049007a0065ac18fd6ab1350c4321804516301dc1ad4c904b44bcc9818f90b80fe6e6c5d764a04db818bfae502410058c400c8818f50b40fa7600af3e57ffae4ca41003cc4e2152a4ac113167c01af0bf818f10b03336e4062cdbb9ca1da03d9a94bd9dd81961060c819e56be73c77e30b1281c02ea48c1feb92190590a90c3dc3904e1713b5eb436210a040772063bd7bcd16900c432404595017b 0x5e882e82cc1a2c0700b82802e4c8c16b6932b41b07facc86414ae23d2fc2ac23e2603e132606a32526d209952736247bb17590a8112192a4ec1d64eb3b04c844e4026f2ff004310104c9d127133d00ed419a10677bd0b10aa7f1065f06c5d80ec41831061fcd95da1de41e14908e8b91e48bd8a988e0eecc80bfc01d9088123e2dcbd49d8c6811e64b8c5d932a07fad88641ed93109044871769ca810cbf9b753d13c1dfc5a72b31b0400a072a931a0421c84201008f0b841a73069c5494a1e4074310806e590c6412f02f926332feda941907fad04241009641104c9404f32b3063e0681cbce80186e0698418f0065fc3c4197d7376695ab47b5a947777076e221524cac12ee2ed26f12b3a9c76eb3b04a9fb6a4c64110d526310a050a4c42812a9067001868065dcc153841948f801797283797f906790187b06988197616c1671ee5950241006541105eb6592cc6c1ca9eb3b0450019644e72a77233746c7f45d1fd019bf065c5fa0763d57d46b7e27622e74231671fe546310a055098c6c1feb31090421084201962b31b052e803726fd36e3fb1fc7ee065acc89cd87d47e0af4ff47f9cf1bb58beea1cc641131427310a045fc077706b06416b6fa36b7eb066d81968733212f8a067d4fe07e452b01f20032101047d1ba4fe47e8036a14811b11673e01a8feb643904cd807bb060d41a28) (cond (Nat.blt j 14) 0x54f3176a4e811b027a753941b04c990428177900182b0664aa6382066ea4fa0cbd0506b88ce87fc3c05c8ea81f56c15c16a03c8bc04d94e9886502c11371ee1600031818290644a863611ba13e0ce07f4196d7ac3fd067f05b9ed108d09c184b57c17007b07c5ae329410a05bd4d854dc01018270624a6634064310805b953d4cd41ae75f57e86af1fa7a93fa063a01abb065a819f916b067ddec41ae12ef420424215e41f81e4ca5499042813270018247d28d8c5e9cfe018e606ae5ebdf80a56b153cd3bdcdcc85b8ddcd0910894990c6812e812f216430a044c08b56871761ca8100606aec18206d7bdf897c5f911fc7d019647a33f4067cc59418e2067c5eacce8ba4fe8ffb1dbad2c17722fc00feb4504190ad8c861650ca81da9e43b04aa80597b1efdfed1e98a18f07bddf8fbc18f106ae019ec7a63ce243dc673e52a76e0032100047dcfe12161db4210905cd216508681516420a042bc0159c5de4fa8187e069c8192606ae5e85ec9ff0fc8fc19650c2817e91f26363ae5a8176915d84595cc55c47cc6000190c80166d7753e6061e81a6e77d7ae068e019284af7f83ec0094302047b94316420a05cf5cb55b47bc314c860100adc43e8068d004bc4b86686be06432180403243252b400932050473e8c76db4b04024c40410ad73300941000407e67fa1ba7693ba7bc060e818a8771 (cond (Nat.blt j 15) 0x50909bde8829c8420176d73f26f43a872a04fac9c49c00068e5fdc83fa46c061e10b9aa4df5cfdd06b801a2346426a7f946a063f818f20db3ffad8c64176a4374242394a8589a1773c60046c7f518fe11a8187646242c6a737b73d24a6730feda580499dfd919c193572e3a20b90a521080697660a81a5d862a047383d004672637f2463064c5fc0182b695630061c50f509da899b8f21ca8df82d4737627a738c5d982a0717618a8100a862404a0a82108043be60acc6c101fa9462a061ad0850dc90a8632805ddd4b599dfad0f018bc2e33a23a1639388f01824b4321090485d8c2813a63376715770a86428043ed0858c2c1d86eb3b049ff17619281001a247e23188818633f9201aab674067b90bc72357e4435063a418bd06be9ad9e91cd87e064237b44741478cab46d4fb9ca88954ea18a812330ca530805c994dc84281001a207be217f8183f3f5067a90adac82a18c6015b300eda85048bc02e60d4106a907c4ff1cbc1af37f623b1ab6a3073210804f987ac2a188601d86eb2b0407b942a062f81ab27f2060d81c59dd98d2d5345bd5495038bfc8d08d8c43615c9402a509410642108054d9086817ac1b55b6234010c81a211e006080183a63f35bc5484d85aeded509818ba06ab9fb88c44d76eb4b07175d8e811b227c10577d01ff418372237b2423062dc1aab7eb5b422e0f6 0x10b70863218055218ca8106c9df4d0c18068915cda062c9ba87b32b058063c418ad4bd013981b019f200b962507b7ee6281fb9210907ee588241062b81a624be06af418b06a9064f1706cc0361886011128418ff063ac036a18c163fb6a4e415b21b242142b013b8191aec037258c10628c03729d81196ce9db64ec1fed943907fb64ca41a76d94b044d8ef90808067d0928b01399d5703f933af43210904024c844186b432a05895afc0250c4c1a76db4b04fabee590e41067b69725928100642010429508201012b53068b52a41aa8061ec1b256740649c03b6610106689acda959e55dd795fb4fb8cbfb6bee6c106d6f6fb3210904fd803b6a1013f1a85db3b0403ed8d41ed9fb3b05ae41aa7ed8fb6b043b69d601c7d864a0436190601a7d932a04ae4019084410ca720805ac029508601476a5c874a041863002067a80060981824477069d818f7277551427479069e818a547143b6a267424847300ca756050a0911b3bb3bc2fd5677b10ca542805b70f84dc9ab16ca976192811367804508d1d418a1069d81820111bd0946150ddac81a2c46d349cc18224730649c1b386f442c0640681f37f25f60a53108048c297618e810670027fd390811c8187e43467b6af068a509909d0a41b35011cdff0d3ff471061f50cd9b19e9ab81a28069c908c6cafed8a050811a908c029d8901))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x179d015b03912818b4181da418697a95a7062962b30b041892f87e81a3f5ea5e864b321a042e585ad69b00bf01bf506fe019654ed53306b0699c1dc1ba906ad41e81c1c5ea079065b4194d0ed965804547c63162d73b3ee743b65d6015e043f759321a05280329d46010a75e4015982f01b2f06fc01bf35c19680720745e55ef06e901ac1d41bee064c92882b428418c1888a65b6cca8121a9b25b4cac16c8060fdcfe176d0a81255f1086cc2c13ea4b30a2296fcb87c964a0419213421d0820138d3c053f0b506fa41bec401961068ec1ac1b56f97a01b7d06406e2f006f9d38549df064acff1cb01ccf47b0a607a6c88a5ad0ca8167f5772a4c24173807485d942a040250c0c1574421930b04f892ac1e8019080c15b685c964a071f6592810c742080418f60854108069d2ccac1417620a04329d0601014bc29dbf81bbb06efbee594a41064c818fc4625f75ef5f3c76db3b05c88199cab72a4ca41769063c95a61f6d0a811be42342b321a05d524cac14630ed8518042150860106985d964a0400648418bf4f3067d418f5517620a050f46d824381b75e92a9001b3f4c842413b2a74cac1062f616a48681013c54841dc9bcef8018c85814a2067f001d8c80106cf41901a6f6b66ec4eb065a54b0361cca010d8721805106ba0ab818bb2b74f306128c00fb935056947fed863907fb619241 (cond (Nat.blt j 18) 0x439d59c19bd5bf065896b43b6a160106e944b019b000eda820419723314a04e206afc1c2106eb81bac06bac1a2f066cd2b003721c01437071f4dcc03b2a181071a41d0dec00c841414fc63b2a387d932a0518441ef0b387db43a045c06e8952f26b18c86c82c1063a80132062bdedd7c6596d02c107e465066f72a790ec1004bc99a5936cac10ff123da9fb3b05b7cbd0012c5290754a0062c6a536cec1004a81b7d06880d94db98bd0d81b7f065c91c5f8c7901a343200c8531804c851f12c81aad0719818ee12a4f6cac167f3f2593f53fa16990e8145489491b3fa3401267ff0718c1ab8071ac1a7e06de41bee062f4186900b62030486fe0aa066c52d88fc28a4c6c82c185a931a040064f84881b7b57a0f4065e1acdeed795fd403eea5410639819af0eda83804193906ca419ac5b13f1965db4b041b7406ac4197907192596c82c1062d618f6cac12842e4c7eda6a0464f74f940fbfb67ed2c1003e81b735720ec065c1ecd6f4193306dd41b7b33b3eea281153d2ea190a41a64db2b053bf23b69a81013c894692c0c7ed96a0723b65a812b900c8634053a7b3ee6281ecfda8a04320c82017af4e94ebfb42109060ea50a81da9fb4b0400ea87db32a04880186e5fa4e40ae496a7db42a05db400e73224f3539069b41a63066cd7b97b17a838b2a76cec1064c1c087421804186a7aa703 0x11f41f01c197e00dc861046b697218e81018801bec1a6060ed6c94bc18a5007621005fe05d1ff17dcf0ca7218047bc7affb618a41065e0150c42013be0097434055e81c34a7d864a0418613a257bb984209042ce9f610a81ed8fb4b0405f617c626067c81b765f216b7f3069c01c3d0743218053b0290c860156906890a072dc1cb5064fc186d13c5a913116a00dc93304182e061c0182416b3b40d87418057c019fc172a365ac162c54a863a0432950601001a32066d29321ce81a54c93b04183d20ec00171069941c324e2560067ec8a018200679c1b6b5e706f9819b906f801c3952d123006321204b89fc43b048321b6cec10f90d8541804494af848dffdcdc499dc4329d9201fb93209056a0af419ac0a5410806972192810178c5a41b635bf06ef819b1138071f41c31070cc18e0065a14bc4e8021cc90173113c0f713d0f213e0ff5770d8632805fa1ab0192206a8dc9818f85744641a313752913e7f416113f0d8642804588fe06956e1fc458c19a6164001b315ef5ed165066ec1a39070b41c2f67e00dcb330402d8c8c12210cb321805bddbd43b03e55c418ef6756fd127067994915f04b019a206ab04b46844fc3890fc19b07bf017a458418be7fa7e66f26ee6aa87b432a053f0494c86d02c16720770f6066d4013e0638c18230a72755390179c4f59d82901c20fed320904013b)) (cond (Nat.blt j 20) 0x1299c8386ea150e41062b98959f41a2066b066f8010c810107e06fec1bf97af062f41d33433ba75439045b47b8010c4001a74db3b0419e816e0ca7318050c85b29cf6cac1962b20b0419a9001bbd66b1f167b7a8062d890699c1968077874db3b041dd58418e7062942b419b5074b41c6706ba01a740a87418041cb042a5be0a8541806e6150e41854cb3b043b661601068b418621ad661073078075cad965a041d41d801e97a0062b818bc77006580182a1a0063a0187e081955c9217706e019887a0182906bc01ce6062ec5fc183b061f41abc1b7060fc193f0748d7dc19334610032102057e08c428c842014365f63eb062c41a700629c6d86e18f81a6a141c19ec8a42a190e010ca54380475baa5d964a0401e21b463a0608c1bbc679071841a6806ba98e01ae20688a8f21ca81a3c862a069721ce81064a180eda5380478c6d046bd061f7ed908641537421a040229761d28142d0a543080401b806ab01a2e062ac5bc186d428062bdda4197d06ec99bc1c37068f98b81c2d068801ae05613ae4ff6381a81aa630070c41a3c1af4c19f8405cc03b619411adfed63290403718cc111ad1ab02a1d0e010a5431804fbc01b2060941bb5fb643290403ed914100c64300438c1abf5aafed64290403719041a7d643a0697190e810a73208046bc1875065f4fac01a9067fc1ba3660070a01a2f (cond (Nat.blt j 21) 0x5e0649d9f97ec1c71071d419650aa06ba1bd0989ff41929068dc1daf074b41bbe06e901b6a06da01b6406d880150c8416f56e97226bd00b9755041a81a7778186e550ca410758c1c2906fbdb86ea10ca41087320805d401d670758c8070ac1bf500b520306e594824177ed48424106884183773a952a05f8198926b7a7d954a07b67ed6c1009981c67064e41f81abc6e82367f1063f6e5d48241181a38431520b041c421d0c6014aa066a7db53a05e531b20b0419f8009801d77064cc1e01ab66e2230064e57c46060e41a397072432994e0129d008f91953b20b05e3c19f408431080421cc420106f9c1be35e9976cac1543621b043b69ce010ca654805ce988681500235063a99856f81c38064a01b41aab6b72257e0063b1fb018fa066b019fa075c82ec210c860174194191ae1ab01a3b0eda848043e9a941c7e00b985505906ec01b2806c901b220ca754805b89a9d9f41af3172a76d6c106ee07b952109040254c9c1001c73070b81d6a57b067c8025d4841dca95290612a54e811421d0420151054c828126e5d4ca4106e9c0226063e5e069f1aa07d818ff196ddffc19ff329d76cac184ca63a047ca6db2b05d29886810088418f4641a776a31f17b80639819f6b953109041ba0a75db3b043b69d20174a631a069d2c86c1a63db2b0419f4007e81bf9065c55ac18ed481a7067c1ea 0x107506ad03bc3b802e0060dc1975627669066dcac046bb6bd1f4a7d942a04795bdf2bb65a8106d89a5af71cd80065f879c3e46df2a3adac11a306d81cd000729c1cf02bb06a075f029c1970622664066e84dc1cbe072f019ae0f306cc5cf4aac186c065d1df904df89149ac41aea29c9c1d28071a41bfb06f841b2d0e87218065d6c82c14af1b8069c03a14c601dcafb9b05c75ad1ac819786af0e8643804787a3f71a8106cbf1936cac172a85c643a041af5001c7e0739cac83a81b287340618c196b06128025d50c1a95db4b0419a32a06b707914606afc1f1edda981cb3061072c47ba75429041d70065918e29976d2c1582076881c2e400073881c792ad060f819660e506c8ddc01e5c7b46a363f00dcb43069d72d2c106ae81d24723072b81caca75b94b0402a5d481064f97c18c819a072b065f01a20069b819a20a3975b43b05d6990e8108532180510ca6218043068f019e8431b20b04187d63500a8c9cc691fe82a46b617298e8175ca63a059f01ae367e1b56f7a6d942a041afa1a61ad009fc6076f01c81c41c27060c019380b706bd5d8828254ec86c1b9653190418c1a7606ca41a32a76d2c107a75a942a055b19e06959d80076dc1b41b01c2206ff1b07b009e41cf2060a81932068f81d730a95318061ea54e8164bca6db4b04e73a642a0419ee590824106ff0c5508281500272))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41bab06900dcb230418ab061763069fc025884c15ac16d76437d0832108045b5ca03b659201061fed921904036a48c15d1071841c27070941bff543a92b041d6d7a67a40eda54805dfc3ec1c310fd076f402e6114131c9421d0c201710d484281943b10b043cae5d4864106bbc1ce6a62db1b0694b6c6c183ca62a060f294a81ca6db5b044e9ce994a810b8015a018ee1240fda7d965a041cbe0b600bfc1de056f06099ab0bd84d84b5013c13d16253a762a04d85dc1db9b6f706e88193177606b94794182356f0854308072365968156f070829cb6c6c183ca72a040067e01bf906edc1b3906c8290f2cac12e377c0a43108041d6e06fbc59150dd86c10a85438044f49a15a01b37068f9dac4d4077e20186b0748c4b01b6a066a40190c9c106791bfc2fc2899006421305ba1588ba61f659281a7d964a048b001d0c8410fd09d841b2f06bd8ae9dcc4f44f14ac00668c1cf10fb6e706b854a85b407772ed073f018760679019a2066f81aa4068c018fe00b62130418e50a86308042dc1e80190c4c16e053a138085431804ad1fb81b291b073976106db402e72e8383b29d6010ca75380419b90fe06cf1da0ad81d6b0eda65804af01ce8061d8197e7a8076bd3f81aaa066f81de56775f1101a7c068a018f4062f8329cc201675a7db43a041800065dd2e019e113e13f073943076d0214c4201 0x4006094dec6cc1bf1063b81932069801af206d801eb8c93db2b041a7307ad465ea1ab5f31a37a97a65b57ec06ee81ba12297fe2301ac1a55b806dbe1cf6cac15b90a87318040377075f81a6a36707ad09c0e06cf0d36e1af06fb418ea064b81a3c064a01aee078e018ee06307ac81ba67b106fedfbc8f82c40329d4812001d50cc15e563f7641a11625ee07084ad8bb9e93b2bee6c100fed95056b94e81a60008541204ba09a5ee16c03b21060117f84ca73a04036f06b981b34079c41a6807aa9d9002550c81764009654704187207e5be0a50717660725a9437630a041c7077b06685b5bf06ccc1cc1c80061c988dd85d800074d8da85c018e15c1d7107a941e25073a01c7c071881c60070f01da97ee7fb7f97e0063bdee01b7106cbc1ae1063d41a3d071b81c2c7bc06884ce8032a1081139284d9788599de019c59e12994e8154a621a040194c9c168019484c1073b4029d48c1160ca5db2b0459a13294e81161a53db2b044e44e80074b168cd736843cb2b05200874360520f20dd0ea4ac1741c2300cf04b55fdcd520fa06d0064303041c8490197006cc03cc1b22121ca9db1b05cea486812847681211240096540044d81c2612212aa65d92b041ce101afc53505e4452073d13505b550ec01efc1d21335078dc1d3c068981e70075901d38067a8197c06ab018e016d074d8c9419ec) (cond (Nat.blt j 25) 0x46981d671a70019f71bf541920b05ba95058c2c1072c8cf41cbe74a953a05fcc69c1d7f00186c076b87e81c38066ec9fc1ab306aec1eff07a8d51d8c2816bf06d7b01f2071b43060dc1c231f60a8540804cd818db941be733d0616783393b71ec00186906ac01ab8078c9b898a17c1b917c49d418e43aa2a606ffc18377f90718c03be1c1ee506c8402e484c106dd002e480c1069ac1ab5077bc1ca4061ad0070a81e31072c9d52486c10708c183752b54c763a05906482c16e000ee02901ab107bd41bc1e79601c600619c1836078b41c2e0708003fb614136e060ccb671f96543905fd8c7f42c1e23071b9fc01c74a4c763a048f00290c90106cb41bb5fb93219042908420154d863a055903b550a010e8542804b854b93b0403ad060f01e2206fd41829079060ac1c23364078801c750bb5fe11f9c1c6500da86107b63e5ac106db857a000ea81a39072a81beaa5c764a042950ca011f61f0539f964329058ddf9c563233f3a4854b92b0418ffedfb85a043b550e010149c6f81af0a3c762a040060ad8063e01b41ea3069c81ebc06d986e41bf7063d0b1ddd94777542c467b0081ba80c18251ee01ee9fc81c24076fc0060a4dfc1af61ba1b706fd41a70069e01c7f06efc1ba636aa8c965a047982a935f12f1066cc1be006d95fd21cb6c6c11bd01ea1fb81bbc06e8cd9c18201ea1e95b8 (cond (Nat.blt j 26) 0x173e0ff2c1c61070e46a018b6074f81cb227feafb98a061d36cac10fea758047061e69fb65a812a4a53cb2b045e8183e060a0182a361009432704cca97250e8100dc943040250b98b9fb49b80061eb2976d2c106080029d50410018ad4255c0190c48106bf41e37078cc1cac062cc18a2381c72074b81c7a078fc1d326f63bb7fc06cbc1ae706484ed41e41cbc060f81c64a5c763a0444284794731bee5086414796a30a532080400043103052cbee504241fb942090419fc67e0a5321804006290fecd07c881bb206cf8181f1019f4863b21b041a35078b41e29062a41878101c68074901c70078d5d4e486c17f13fe3aa27306e070e41cb1060cc03f8077fc1af1677081aeb0cfa00062981873079b01c3f00fd81aef0a7631805e998d41eff06ce04a81bac1c0190c881066941a2523d06ab402d080c12c18b67a5170a6db43a04afc3298c20107a061d41bf80618c5f04b84bcfa05ac1dab075c40194c0c117e07ba1ea80061e4fbc1df606b801ae8069f82ed807be41ef606e981b3200b632105306acc02cc84c100b320304f06afc19fd06794ef02c9df422dcf48d03c1f88edc18f1070b0acc1826061901c7000fac1f26065d86801dab0096521041eb22e706b8c19fb0076302041aa007c981ea40759c1ce1072fc2fc186d061e81bf01bf36606a1b91261031e11ec74a931a0401e9 0x1dc9fb4b0418ea3b65a810612abeafdc8a0721b6d2c1021936cac11b82a7062cc0078d91a8507c066067ec1b232a207380192d6e2070fc1c2f07cac1c04dc1b6362807da82063781c71063b81d762b706206ca40469101ec19419fa06c88a841cbf064b1b841f2a06f066f01e7006cf10e41c3e06f809bc1b626270f507da41fa4072a4a9818bb1a206188187808cc0da8c28ab070018e000da877041d73359b1898182b011981e018819f706bfc9f81cbc064a5af81f2706c066e41e6d06ce50d81c3b07d99dc81bbd070ac9b019bd06cfd8903c81fa107e8d507298a8c18a0062e01cea060fc18be32d3674c90ca531804aa002a14cc1a54db2b041f351f7229101872639075b41d6917e063d018b1061a9a987a08b1cea50a8112a22d060fc4cc980183da64d92b05cc8046012f06095fa4182466583a642a041d691ea062d41bc1d63069d04ec1c26139001f3e76a18186e073a9a845853a92b04182136717d72e23b53a621a04186b5fb060869d36cac16fb432010e802994c01061a41ce51be53a942a04183363d53a642a041df1075847894e98c281062b01a6b074e81bfd060cd4d88428112412f131010d01e3b06c9d090bec19819e506bb49b01caa063ddc981ce233807cd1d801bab06fe41f6f0753208046b8186432d061886f86c46bc0077f90c818bc06bac18f56aa0669c1f32))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x100da86704192f065c00369d9c1074b91f1df928c19301e8063e0dcc1cb3078e81db2073f81ff107eaa996c42c1a65b20b06e994ca41071c01c60224062e81a78062e0c947c0ea07cc8b99b4df818a47c18a11f43b41f50748c7d818ff1f7073ac04a8081d7e075f01d7a064dc192a063d01b7b4780129c1ba00b93c1f64076e41d7d060e41936068c82070f81bea23c06a80990183801298e075f01937075f8192a072b41935068c41b3d27706dfc2e19901f636fe063e0187f076e018380065431041f7d00b965506e550c64107aa81b7647307cf8021d0d010719c8d9ed01d740af07ef419f92a8063c09071dc9a0526b73a951a07fb654641a6d954a05dc05f49f45011f88de9f6d5281237fb5432904026617a062a9ed05c806ba060ac42a7237178179230011e42ac2981f7907a801b7207ce81fc19f027f20018c85c16b8060a4291bdc3298c6010a107a801c3c068a01b6a2af7a32e006cc119c1d25064e8dec18294be060a83063ec1c7e063a4889ae8a921e990e8122a2a422246d2231f0736077d88900475073d43f8736287d943a07ed0c4241379001eb8472063f01f33078067a42901f7207ebdf801fad06e06fa41a232aa77e06cac1d20073a0dd819356ea341e752418a307706285f906e06ac18e4072c81c792ec2e8063d81cf20a87218046061b0186e3a5066764067377 (cond (Nat.blt j 29) 0x41968065cbfb6a4a412418783b506681cc91df2a750ac142907fc81fb106ecffb484241fed32190588c035084c10629c18e6068f019ec7f900a068dc02a4c90106294024c84c1007065bd39c01d8c901069ec1a2106eac0141969073b0193d061b8eacea01976420003065ac02dd8dc1002078c804e16da07e891141eec070e01bb42f9074dc19634b10eda648047f2e990ca41ba6543904182f012f4d59706ed81ffa07bc01eec07694193b0e7074cc1f6073c0758ce063dc18f9075841d77065c0f06e903060901a76fba7629041c21071d41d2676c06bdddd0cec04bb07fe01939074c41eea543941f3e07584c063d41d3f065b8d06e881eee063dc1d752c1b6a761065a81de50768d407fd86a41c20144070c19b0776d076841d2576f77377b0d874280418af061fc1af7742a91b041ca201cc418e91327a3101d22012dc193f064d41d2d07b9910e107ce81d3d2018f1074ec196a241ff21a506ff01ff406df81eea063cc1d7146e1c1b6673d075fc7950072e3e588424146e761ba7f96b0431d08601075e81cfe874b92b05dac361d0e010608c5d804b12c1fec101ee0074e4192f0bb0749c1f34076fde8c1d3700dca660418ea074d01b21066c7b7eea28106ed01c2e06da81aae069d9cc1fd818e0528012b81fae1c1f6f201fe907ae41c25068fc1ba12e67ba06d9c1d3c074901ee7 0x1066f1606a9c18f6063ac1920281ee20065211041eb31c800b931307ee4c42410719149c23d1358d818f9079b4c001d81ffe07ebc1aa3063c818fc181e76066881ebe07ab01ea80649a9976cec1337571338063dc767a06006490987a654a051c0053307fc819f663206ee0d0648c1ea7001c94c81ffa07eac1a7f063b818f875a932a041eb9063e447e918507fb018f3064b11b474fb00b642105d2a4ca811cfc81ea13314ff332014b81fa7066c81d3507990762d2b3201bb307a9018fe0018fc5432109041e7a063b95964b53b06e594c241b532109041e7d001e3e4d89d9b4c85502c1062e41e794ef75a943a04006552507df9306af92bc1d7b0669c19a9074b0197d060c41eab4bb4e13eb066d91811cf2a754ec1672072a41be90a1b2486cc2c146163a75a921a046062fb54c84241d432109041e7646d13106e9402d0c0c106788a91b063e802e508c11ca901e6c07af01ea62092818ed01d066953f419a10749019752d29c1d73065fd2e4f8c19ae43806f898d01ea3072890ed1ac28650d76218041ff8069b41a65fed7639044b0182946b06e803b5d4601067ed6063d5d76d0a81421530b041eb607a801e660065203048550c28100965240418e4001f6d083073bc04d99c187c381abc069801c66001f27493c89a81f6b24307a881d68759210a051ec18c1ba4013c10065d01cf7)) (cond (Nat.blt j 31) 0x55b15b7aa3edac1066bd6c8ac403fb2901a7c832a069f24ca81ec8fb3b07727ecec10788849509005714be43e53643106a8805700a0e02064d90f01bf55ac4ee064c90cce4a81635615650019f70af56f6e3064ac1bf006ae0186906fd1a8d4e50526441de543206aa8056d0ae067d95b81df006f9c1bfd06f876bae62815640c192962406af81ab6fb94329041bf1523068bc1de2015ac1bbe0a0cc2063d01b340a51b9077854880067c95a82832064c01b33065d9d894cc3e81bef42a42b069ed4bc0067c42a55a5007bbc1fa8067b41dc1d70066ec306ee81a6a0bb076fc19eb0a3068b3fb6a5241760073941bed53f3e506ac52d4192452d42a069e470159c1fa6067ac1d6e066e41d4282f281df3077c47064b41d6606cc0329cca0173e3e30819285a252b069e41a7753653d2a4141ce342800291594282d064ac1def00b6431054b81be953453b53e47d427964db3b069f6cca814a35335370019e95610a1067941d68063f41aaa06ab8183b06f991f19d5090010c84810db421804007e07df419e20759419b032e07ffc192d0818fa062bc1838064d0053d07df019e10759019af0ca752804287306a4a00a1edca01d35965db2b04192c063d12d87981da30a08c192152c06c9018a2733066ecee14ad4c81dd4d5aa14c0a8819a9001e94e93941ebe0a0881fb306806706bcd3901db0 (cond (Nat.blt j 32) 0x15a75b35ab5a1067b81df62f0068a005b50f5079fce5a5601e2b0ef7ad064f819e156107cc56c01f3b078e41dbc068b41ab80689d1f13c41c10c81aba537093bc18b206c8805b40a1f0197a07a801f323a40c1c79321b50b053b81d2e0a53b63b537207c942ac05b2568141e783b5401c41f3a074dc1abf521b30b04ba7db52a065ad4ca81070c805ae0a1d81974079e8286300a9740041fd3a13ec2a82870074c828f50ad0e20ab749532a054d0bdca953904e8dd2a54a811e70095213041ea307cd41962001f2e2c1dfe0e2064c51cd1b02870065b819b4079d14f81bef56106adc1ab306ac5583d4c8424157852e07bf7ee594e4107ce81ea00065201041f631c1a2906aa01dac067dd4b4507c8cdd5505882c1a75b32b04dec1e6974a921a0400e1101df70bb066b42869064a8196707c9d1b11941be80c1a25076a019f307bf55f01aa44bd06ab15c81de753a77906aa1ef1d7259281077a81de84f74e04f9063cd3e019f64f6077893cc0077941efb57a07fd81e770788dee819b93b2076fd9dd5a95f0057e0a19830649c1c3306d9d4d47b0057d0a19418a90645503c3077cc2064981c3206d994d07ac00bc0a190196252606d9400ba57b0bb0689418a738d077ec1dff07c8428630b500da8700549819a60648ddc82a1cca01064fc1d76129465241bfe293dc5ac3a9c860143b4af569 0x1a75b43b042f9b850065fa1729ca81078f01e3aa87b43b041a6d063d80078d81dfd281a7a62707cf1af80078c01e31069fc4d4282000b96430402e991c1063fd64a40a2ecd4f300fba430403f691c1281d2a06c916eee5bd52c123e22e50c86415b4f54321905ce81b3f07c901b2b065fc90b80a399507d803078b81df5a5c962a041a715fe07ccdad40078a04b019f907ca93b01c33068981a3e73a079c01c316ba078c01f2406ea7ee9d4e410852108042bdac80078904a41e25069c57a4c4e9fb96219041f2407c991e428b0236074841d7500fdba0041fb7066a428a6070d81c32fb965490403eea1c1078cc1f2d00fca83041e78079881deb0a0941ae5fda7649041c6a36807c0eda728041b33063c4286d074fc197307e801f6a931b40b054990c2816f16aefed430905cb40077e96f828a607d903063a81892f81af15a8081848b01e3406e9c19675a352b066801c6306a8400fd065e59d01b2e072003f01a645bc07d895c828bc6f01dcc020a3ac1b710f60728518405bb0fb1819770a2dc0194c8c10053212041f65070e81dff72d07cd428a1563078bc1af4071f99dd3e019720a9321805bcc1f3207ac94e596cc868172906aa01f353ea0a0b81a744f1076f800f65b607cc96c41f3c0a1f99078b03c019e2064fdeb9284197c47a081a3a0a0bc1eae166612881c3706da418b3)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x123701b919ec06e35e9001b6c27301b8559406e006e84006da725b6d2c1001b6506ee806bc06fb4006d941bf4001b6406fdc006d8f276d0e81001b3f06fe8006cf81bff001b29a4c972a0401f3a5c632a04006ce55c801f087a632a0401ee85a632a0401ec84a632a0401ea74a632a0401e806694006cc72536c6c1001b2d071f001e47f60078dfd006a2feda9590406a0139019fc1cf4019f98e8067d073d0067c073fc067b07480067afed7439040678fed643904006c8372590e41019d01d39019cffb54ca41019c41d72019c01d73019bc1d7c019bbfb64c641006ad9ad9e8066bfed4319040669077900668077940667077b006660a8019941e2c006903298ca01006883a18ca01006819ec017f066a8017e069ac017d067e0017c7b0001ae500dca910400a1b802a5d5810028233ac00287900986470400a1eddc800a1e8025d90c1001ffd4ee005bc3b4016f008632004016d5b9005b01cc016b006532104016973d0059c02d8c4c1005992dc016200b730304016200b630304016162106dc819bc0644b26e906f801bf65f8074929f650e8133e1d0cac42c1525077983b658a0106fbc006a9c4f419290604ae3c1b6e068a81d6a5a90a3941c64581d3606cc0eb96fb4b06e5bf52c126907ce419ac5e03bed0c86417660e407cc01b375428f206107db05068d01a6c768079f9ba01f32 0x41ba7068ec4a85841ca00f372107ef41fa50887ff0a033e544c43ac007d9c1c7f0f1171079ec4884a40369d94146906de5c9029aa0a2ec283307dfc3a1cca010a9c489d7e6596c42c11320e7661863db1b07a3f69a810e8005ac40b9068d048c4e81c790ec08394cdce12a0e4001efc16a962b51b042da58ad06c10b6079c83e41a31120137071d83a01b771e00e9062d8292e4b02b04eb0d08dce9946816fb0c283a07ff8e340461284942fc007bdc2cc1a2e1650fd134071cc39929c7f41a370a1d13a03e070a1a82f8610d001b79164079b83d41a2d0fc133071c83901b731bc1250e5062c82a3a0a8b8283f0a0f41cbc061bdc7f10eda6280579c1cbd1371201e5341ef5073d41cf30b14a51fb068d428724e60f60a1a050bc00b41030402d440c1248b965419042831001a2813f0f712e073c42b52847dc286e0f20a1901cef0ac079a43c01c6d0bf06db86dc38298f6c6c1a73db1b04f842dc4e4fe1294e73a641a06e5944241064ad0c9442c1325410a042828754a91b040137079843a10981c650b706d98329d0a011ae0ee0064316041aa3241e10cad46c14760a11ec0a1c40194c441084bc1af72740a088601ca99068172a651a069b6d528143fb543219041fff004b439429b20c28221290f24280a1a828cb531b40b043f12a01c3406b01ed9ca98c6811272f60a001b99ad806e5) (cond (Nat.blt j 36) 0x1029d724ec127207e993f001b91710032103041f6a0a3d428e70065313049b82a6c061cc01b616e069fc6941ce41375c2e85dc4d41902b84d84fa610c864107afc599207ec81fa107de41bf60a7ac28b807fc87e9da5112313c73b3c7a7c943a069f2d0e81a7d843a045c05d85c42bc2b42b84ac1ffd0e968025904c1062bddfc68a97218a815d9f0d801fe733f06f8cc800072f46bc59c4c100b32c3f44d9100b4311041eb813f07dc81bef0a2c401d4c84107ea84b429cc42010ea7318041f3d441bb2060c05cc491de5200a5324042d4cea972d0e81c6d943a0428c5b00079dc2841fba631873db1b045943fc01a5074dde16d005941a6d1a413c173072c848d207c12407ab84d41bb31fc0c29ba07f947a4406da72bee62810e60729401a213a069ac5c41cb01230c77c00a6dc1fe247873506dd84fd1f01f059400043215043c90cb6c6c10a7983dc036d0c8113c001bb113d069945f04d05ac1caa0fb281d1cac1faf07f9d8801ea612d0fc06eac7d018ea541861503a83a4b06806ba81bfc00b3103043d258b6c6c1862db1b044a044bb069ac18fa2c021cc9810085326041ba006e88182416b061d47e48bc28b406506617313547207213b001ca40f5101ea012712e06f9032a50e010a69c1fac068c4036a50c15fe13866706f66363f063e000f606ec01be107de029a5005c8b0e0 (cond (Nat.blt j 37) 0x41e2e071f8183c0a0c7ee50c2410f70121a11fc06fa018ef5155819ec191063e82a5486010c025949c100f1f906f9428f2681b787a00f17ad063ec18ec0c1f23106c49c82070a03918cc1920063e8a5e2170007e01be4063ad0452067a0292f062d429333829d90a013018f5601b7677e0a9f13384e83d81f210076420041ff307ee879c1c374360ea5218042a1d0a010a852180403a9d50185c962a041ff007090316813b964b30b0418f706c801d6023e0ea0a08c0401b6e776063c47bc1bbb1a726a0c18f006bfe1f658a816676630a0840078d56ec39c28200028ef26e070b41bfb07ec000a9c0c1c02e50c4112d1711ea06ed818bd0062105040190808100421010419b700642120428e117e0a7f01d620709c292b0a39c1faa071d81b65063a0ab89dc28fd0a3ac18a3062d029210abac1a3b6f1007941bb117d0aa901b6407c94207584292a0a39092700a3a801e406ec028bd0a94328044841cf11630aa881b62075ac1fea777769139126076b69ed0ca817bc5fc32fdca7649041c2207e94006aa46a87801eea1711781af073b85804fc6841b82e0b06eb1d889c9ee428bb0e20a2cc80a9ec1b6d0a394513663d00b6403041da9621b40b05485902c17b70a488ca81d3906ff9dc41fa1073dc1bec5f7001cea13b06a0b413c0e109dc12dc8d01beb07e801bfd221072f99982d81fef 0x106ee03a190a0106cd29936cec1070fdbf828650a1b41ca4071a54f4283553f85c642a0490092345c8a01d4e06ecdeec1c7312c060886141c696b8076b818f91a3074b06d459329b6cec10a8bc1c620a5e02ab8063dc1bb51690a39828e25e0072841c66070f1cac28b22e084ca62a064cac42c14e81aa001c4a06ebd30a39428710709c1c3d079b81e7a060ac5981bb106ec80102a23070241bae177488bc282c07fcc8801c70063d028e40a1b05f81d27864db3b045901bb006ebc18291c1c33c64db3b04006d181bab7b3062f0f1b60a4ac28bd0a0fc29e31260728029ec079a81e760a9a06ac588286f0ba06eb84901badb97421905ee9a8c182632f071818c81e730a1b05c549d0c681070dc037190c17f70a09a97190a8100a0681f006bc089c1e73078dc282a1431ae1260729c1cb70a498283a0a8dc2afb120121225078d47f41b680a1a0186a06ffbee50c6410a08c18631f77f4003066079c42aa11050a4e01e350a0a080aaa85cc5a01db712d701bb206dcc18680a4a8010c41411f8061840064079bc2a7f0065433040150c8810a4c01e310a090406ba88842aa60c1ca10a9a45dc5bc5905e650ed02c1076c82e44a04b449018630a3ec6801b6e1e8062b47d07f41c2f064ac18a5062b0a8828f51e5001e2f0a3f828320f90789c30a0a81aeb01f06b9c7f82aa36951610c1e6a))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x428ad17407ad0c8428a5752931b04027807e888a4283c072e4af4297b142b3522d17b0a1929f2592810a743280418fb0a0a01f6c0aa0a3427630a04193d0799c1f651ee16f0f00a2a0027407df82d41dc1b81bf3064901a5d082838072d429770a4a4197206b064c878c1d6c6621aa0a106fd81fc1bf5002a3b0b406d06fc9fe81a01cb216b71a076273064072a17f8406fd01967064dc1bf51bd1a5075ade0611a90ca6408042925964b10b041ca41ea0a3c14a018000610a9b01c7f642c41a81bef7f7065072bc5a0c8c6c87f86cc1cc1b3927007de81ec4ec51e71bf064d4192e0a5ac1de80709c196e5b2063f6506cc2c12f172a941a049a81c323af0a6a5506cc2c101d0a9a01c7b26c07dd81dc4dc2a340ad06606fadfcc1841cab1645532ff1ae063f01bd787a642a0432990a01063dd495834bb020abd44002a818c1be87f0781ca81611f71ac063e421d0ca01063dc2ae007fe81c2c13f264002a01841be6063ddfb9c072984fd00a8bce48a2e226707dc41c8c071c8029908810eda428040369d0410688dd2994e8162c1a723f0ed7528044e418ee07fd06c99f9d5364ec10a5a9094c428100654230568028f601575a642a05899fc400a4e43a1d0a01481bc05330718ee99486410a4d82b2d001e5206eddefcd071dc4c02a2c6c8e08b01826289071b5af01db2063f469cb141bb9 (cond (Nat.blt j 40) 0x41fb11b3061bc41a60c28fc073c1cfc1d7d08542080419819a207ab05f88cc0072c01ce607ecc8dc00add49b5a856981c41faa075e01c3301a0640a581ebd9237073988e0293e0acac2b3c1ed0acbd9916065ec021d09810658d12280a1a01fac1ae3b4242b6b0a5b49a2d95086410a7929fad9681074b003b69d816730ed75480447ba542630b041c81ea3753db1b048a401e333e17207f22801b0ac88293507e90698eb02937078f87ed8f02860005421305e94f22d072f078d8e82b252ad07edc8f8c948b8f9c1ba30a8a86079cc5cc2a2c119b59b29d76c6c16280a6ec8954cac42c1006f8af85b654ac42c122200f8950ad948f41845cdec128c1a6e54c82415e80a6e004c2b6323b0a4bddf881bc0abf9f226072d4292d0acac1bf4065a01b690a4f45c4317e1e22be32d4a10a7940254c4c1019b4293b3be44292d77c181bf20abe02b293a22a017b064c01ca4c6d42c162a1f832c6310a7891f998400a4dc1ce30a4d41cb50a4853dcf0a4adde842231a50a4a42af62a20ac9e13258a811b384a932a049d81b81c05e01bc7e4df94dc007af41da9071d828e0006848acb0acec8cc9f81fa80a3e4287b0a1881826072fd2d02933754cb3b042afb0a28831b307de5ed8193fa4c762a052a000a0fc1cbc0a5f8817e0a1e018230a6882b200609402950901061a0307dd81eb8075c819ac 0x449428f5065d41d762e4062f831d0c20185c742a06971d0a810a3b028ea074801bae076b41f350a4b81ce4001e42ba92a10a7ccbb0a907bd0072e04d4287e1428e90a2e028b0061d01d81d2d0770a68422221018a60f9063a0480283600283b07ca41de30639c28fe06294795d5258ac107c9028f3007fc1bac0628c02e8301cb40750ae949f4296f0a5c41ff22792a07e006a268073dcd80a076a02848076b01e640a7c42a2d1c780507ac08f59d830a7ec29f76a76a8079a1f85950842413ad0a5f8dec0953210904de9381985a9400710a5ac82e4072c04079802a290c6f0296d7bc066181da407fb89d49901cf333c0a7ac9f018e0062f9ef5bf81e646a46a3077f829f3621b50b04de08e18fc02e227a0a0b01dae066c0be429e70a7d4be8006e0adf89d8296814b841cad0a5a9ee418c3076841e81e39073d89841cf027912a0a1cc79029e866e1f7086e4282b062f418bb060801bf17f1073d028e0019b47d818747646a9076886adffc1ba3008fc1cee0abd429205b6072d81cec072d01ee323d2201b70a0b41873062e69f658a816f8007801a82b7a2720a598181ed5f23d073b070a7981c3f07684bec3c96d028e20c1ba006588ac4021509017ec0a2ec1cef06df41d7c0a3f41cb3072c41f241fd06cadfb400681429e4075fcaec1fe526c7829647b3748ec1cea3330a588286d)) (cond (Nat.blt j 42) 0x4293522407d9000b6181ded0ae9c9329789e019ee2622bf2a00a6c02a300ac941d6a078cc1f650a3b49a429aa0a4a81d38062f41ea7077ac1ea300ca7540419ec2fc6419ea076c01bc18e71f3427610a041db3961b30b043b694a0107af400b12af1001d90d81078bcc8d8272067a02ba83a92b927a0a6b02a2a0a8b029b80abfc1d64079ec1f3f0a39c19b00a6901d3233607a8419e75019e5542931b0429b90a6b4d0aa8c1ee8387b4f076a80321589c019e61c2067941ca3079fc8dc29b60a6d01d62074d15d829a000c81526f0679460c1ea02a02772bb0ad0a69c4063e820a6d41d610a3901d2f6ad73a079f01e3a0a995b81f1f8002b02a26509d8bfc310ae818f914226e06790ad49a429a62355c183e076cc1de1076d428fc0a48028fe061061c01d32070bc04c9d42ac2a252fe069e9fdd0a1886cc2c10add402d90941076d01da20a484027b0ae80becacd026a932b31b04e80ac09c402e4c0c12b40a60aed8ab829a00a6882a20063d41bbc2890adc42a220a6b82c8021d09010608019ba542930b041d380669029ae0a68828bb965b31b041d250a9dc786546cc2c1075f423282316a30aeb0bc42afb0a8a019a02603af002b792498cde8284297b2f42ac4ef72a951a054ca4c6c12ee0a8947a8ca80189801f829f8642b31b04a981bb32672ab063b09c02bad27e3af076d01da8 (cond (Nat.blt j 43) 0x1065a8491088bacca508c1e2ea54cb3b045d9edc00c7073f0010e072d800d35418b500207bf4008a35684008bdc05482d23420a5c43136071d81ff4073ddf981aa15a92ae2af7e700b5d9356443d41d6a0a6d01de326c07fdc28b707be41c79071dc01c91900a5bc296200ca7610425a60788c1fbd175372066bd5f01c7507bdc02521c500a654104192906edc5e41fbb2700a64308045c80149d00101e7a0030a19c010e2640072e80060a884018297a0060a7e40142a660090a5bc0254a80201d7d007076b401829a50050a7900102a350030aca40082b2c00cec3a02a620702b22f66c1f7925f064dc1802063d4187a077bc1dfd0a4e0293c074c81f770a5f0033a06f2a9067fcac4bd439c2a61201936741eba79a0a7841ebc142b780adb82b38075ec1e640a3f89e81d696fa5eb079d01e7877407cda596cc2c10a8f81a2700b65250432948601076b40581f740a4e4cd81aca9419fb14ab4468bbc293707dc82a390a7ad485cc2c106c1630a5801e7507dbc3b61520122e01307dc429363330682a2067e102c2b670a5d01d2a0a6b8553f072d48f01aa15258ac10a4f54c25cacc6c1547210a0403c1f6d1c29700749829aa0ade4292c0a8c82b63302bad0a4c82bb406427e3b52e50bc0a8d818019f1a42b31b041de20a854280402950981076e818fa852931b042cc3b614a01 0x10030819c1cac0031c1e66003381a41cac0036c1fea002182871002789f40081a41df30020a78c00c1941d7800260488025d31b71359820754297c0a5bc43c196d1274260d1064a42990ca0106ac01fea1a80076ca69945252971d8a81))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690, v873]
      cases h 6 9 10 <;> cases h 3 6 9 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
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
