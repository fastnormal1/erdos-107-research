import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,false),(3038,false)],[(1385,false)],[(1930,true)],[(598,true)],[(854,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101900dba850405c032ea141001c003ae6001001b8036e6101001b0036e6081002d8036a6101002d0032a61010038c032e1cc100494036a1c810048c036a1c0100484032a1c81003fc032a1c01003f42e402ea1c810034000910027000f80b400ba8700400e700eb9620400e500eb9600400e300db9640400e100cb9640400bf00cb9600400bd00ba9660400bb00ba9610403c032e194101100e98650403c0326194100d0b300b986504024032dd94100700ba7670400620ad00b9765040181d802e1d94100407400b8763040000000f0428c0261d94100b00f98550402403a6154100700a985104006900b875504006700b8753040441dc0261d5c1002a803e59541002a003a59541002980325954100290032594c10028802e594410028002a59441001c41f8025d9481001bc1f0025d94010000000fc100a98460404002e1d141001c802a1d101001c002a1d08101c00987450407402e590810018001d9518101e0076544040000009f0402e1cd410018c02a1cd010018402a1cc8100d00987350401802d94c010044401d94d010000003bc100654370405802a1c88100000007c10098725040000006f0402e588810071001d94901005000002f0401d9488100000037c1006542504024025944c100a004321304000000cf0402a1c0810000002fc10096503040000008f0400c840c1 0x4026c0fea87804026a0fda8780402680eda8780402660fca8780402640dca8780402330feb9680402310fdb96804022f0edb96804022d0fcb96804022b0dcb9680401770db98480401750cb98480402340ea87480402320da87480402300ca87480401ff0db96480401fd0cb964804016f0db97380402280da87380402260ca87380401f50db96380401f30cb96380401e90d865380401e70a865380401fc0a874380401210a964380401ee07654380401f60fa87280401f40ea87280401f20da87280401f00ca87280401bf0db96280401bd0cb9628040103cc02e9d5c100313c00213d006ec7982a1d4a01006f437194a01006ec36d94a01006e432d94a01006dc36994a01006d432994a01006cc36194a01006c432194a01006bc2a194a01006b46a835d94a01006ac6a031d94a01006a469829d94a01006b82a1d0a01006b02a1cca01002c42a58ca01005c45f81d94ca010069836a1c601005d436e58601005cc32e58601005a45d81d94c601005f82a1c8601005d45c81d948601002e432e60201005e032a1c201004fc5b01d94c201005b45a81d948201004e01d8c8201005981d944201004d01d8c4201004fc1d88420101000fedc50403803fb70c100c00fedc10402803b72d4100800edcb30401803b729c100400edca5040000005f0403b7214101d00fba850406c03aea141) (cond (Nat.blt j 3) 0x4e80b96618c864100df87c7f94c864100df07bfb54c864100de87b7f14c864100de07afb14c864100dd87a7ed4c864100dd079fad4c864100dc87972d4c864100dc078c686e94c864100db8787e54c864100db06ffa54c864100da86f7254c864100da06eee54c864100d986e4ae2614c864100d93b10c864100d8b710c864100d83ad0c864100cfba50c864100cf3250c864100ceae50c864100ce2610c864100cda590c864100cd3d50c864100ccb950c864100cc3550c864100cbb150c864100cb2d50c864100caa550c8641007a3fb72c2410079bb72e424100793fb7142410078bb7254241004d4adb2e1d4241006fbfb710241006f3b72d0241004bcb8a61d5024100bd7a5950241008ee61950241006d3fb70c241005dc6cbb714c241005d72e54c241005d46bbb7148241005cfb6d48241005c7f2d48241005bf2e548241008ae618c8241004dff14c8241004d7ed4c8241004cf254c8241005fbfb704241005f3b72c4241005ebb7244241005e3b7144241006daea54424100ac7a594424100abf25944241007d661944241006baea50424100aa65950424100497f14c424100aa32cc8424100a9ba4c8424100a9258c8424100a883d7d4c8424100a803cf94c84241009f83c754c84241009f03bf14c84241009e83b6d4c84241009e03ae54c84241009d990c84241009d150c84241 0x404b3376edc9659040374edc86590403b0fba8659040370fedcb4904036efedc94904036cedcb94904036aedca849040368edc86490403ec46ee987649040364fedc549040362edcb549040360edc95490402b2ecb75490402b1432cb875490402af462e98754904037afba6549040378eba6549040376cba654904046ffe965490403b1eb865490403afcb8654904036aba865490403afe986549040328edca839040368fba6439040366cba64390403a7e986439040320fedcb190402fefedc9190402fcedcb9190402fafedc5190402f8edcb5190402f6edca519040334fba9519040332eba95190402653e6cb875190402eeedc6519040429fe96519040427fd96519040425fc96519040423ec96519040365cb86519040320ba86519040365e9865190402befedc4190402bcedcb4190402baedc94190403aeeb874190402f8ba654190403f1e9654190403efc96541904033598654190402aeedc9319040331986431904032beb862190402e6ba86219040265eb95219040263db9521904032798642190403e0fcb32190403befe932190403bcfc932190403bafb932190403b8eb932190403b6db932190403b4cb932190403b2cb832190403b0e9832190403aec9732190403ac37498732190403aaeb632190403a8cb632190403a62a8ba632190403a4e9632190403a2c963219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61cee46c1013a298ee46c1015ea1cae46c10139298ae46c10148618ae46c1016fa0cae46c1016f1ccae46c1016e98cae46c1016e10ad4cae46c1012d2a0ed46c1012da98ad46c1013ce18ad06c1012baa2e4c681015921ee4c6810158a1ed88681015ca1ca546c1013b618a546c10169a0ca546c101691cca546c1016898ca546c1016810ca546c100ecd59a1d6506c101386196506c1012fe18a506c1015e20ca506c1015d98ca506c1015d0f9d4ca506c1015c8f954ca486c1015c0ca194681015b8ca190681015b10c9d46c1014e909d94681014e15a0c9d9468101598c9d506810149109d8c68101588c87142c100ecd4cb102c100ec54cb042c100ebd4cae42c100eb54cad02c1014e0c86542c1014cd946502c1013f21d2442c1014bd952442c100e8d4ca442c1013da1e544281013d21e504281014a8c85d42c1013e109d94281013d885d9428101490ddcc85502c100dd4c950428100f83fb72e64100efbb72a1a4100d9cef3b729da4100d94ff7f6e9da4100d8cfefb6e9da4100d84fe7f2e9da4100ed3fb72d64100ecbfb72564100ec3b72e564100ebbb72a564100c80eb3b72dd64100bfceabb721d64100bf51fbfae1d64100bed1f3f6e1d64100be51ebb6e1d64100bdd1e3f2e1d64100bd51db72e1d64100bcd29bf261d64100df3fb71964100debb72d9641012d7fb259641 0x405fdba7e53b0406e0987e53b0406acb87d53b0405f2ba8c53b0406a8b87c53b0406b8987c53b0406a4b87c43b04037d74ca53a0405eda74b93b04067e874b93b0405e8a64b93b040625864b93b0405e0a86b53b0405bea84b53b0405e1a74b53b040672874b53b0405bca64b53b0405f9864b53b0406a15b4a8b963a04067f66a87b963a04067da4b963a04067b84b963a04066487b953a0405ed86b953a04066d5a8a8b653a04066b63e87b653a040669a4b653a04066784b653a04063887b943a04063687b543a04033974a853a04033764a853a04063d74a653a040660874953b0405bb864953b04063c879543a040635748653a040663a7d652a040624b87c52b04056fa74b92b040620874b92b040566a86b52b040569a74b52b0405fa874b52b040560a86b32b04062b53ea8b962a0406295f487b962a04062784b962a04062d5f087b652a04062b83b652a04062973b652a0405ea87b942a040530a8b642a0405e687b642a0405e487b932a0405e287b632a0405fd74a652a0405f0874952b0405ee879542a0405f7748652a0405f55f2437652a04047fb52dc1b0405fe471532dc1b04047b852cb1b0405fa46d532cb1b0405f8a32c91b0405f6469532c91b0405f4432c51b0405ef965c41b0405f0463532c41b0404235a4875b91b04052d865b91b0404e8a83b91b04057e) (cond (Nat.blt j 7) 0x5f82e1fa5ac101dba1fb6da81019c69fb65a8101fbdb9373ae5a8101fb76bae5a8101faf63ae5a8101fa59975fae5a810199dbfee9f71ac101d81ec2e1f71ac10198e9f72da8101cf21f72da81018fe9f725a8101ce21f725a8101eef2b6e5a8101ee7236e5a8101edea36e5a8101ed58d69f6e5a8101ecdcba1f6e5a81018c5ba6e9f25ac101ca9deae1f25ac101eb6a32e5a8101ead8ae9f2e5a8101ea5c921f2e5a8101ee725bf16c1019ebb73e56c1017b32dfe56c101ce365fb16c1017a5daae1fb16c1019cb72fa56c1019c372ba56c1019bb723a56c101aaaea3a56c1019ab71fa56c1016f5cfae1fa56c10199b73ae5681016e5ceae1f716c1016de1f72d681016d5cdae1f256c1016cdcd2e1f196c1019eaa1ae56c1018ebb73d52c101cbae1fd52c101cfa61fd52c101dc6597b12c1018cb72f952c1018c3727952c101c92e1f952c101cd261f952c1015fe1d7712c101bfae1f552c101bf2e1f152c10198aa1ae52c101aa1be21dae52c1018faa16e52c1015cdbd21d6e52c1018fa996e52c1019ee196e52c1018daa1ad52c101c858d2a2e5928101bfd8de9ee5928101bf5ba21ee59281018baa2e55281018c69ee5528101b8a1ee55281018a2a2d9528101afa1ed95281019b1bba1da552c101793b73d4ec101896e9fd4ec101ba261fd4ec1016fb723a4ec1016f372394ec1 0x12daeda95b2adeda8659050428651a0500ca84280432d90a01da8e54b056e8feda643907b6d90e410ca6428072bf6da8101ee32bf6e281ca8d96b041ed0ecfdc3f29d20174a952a0402a1d0010742108045d7a59086415ae0a86428041d90ca0147c01de4794907320063c636db9e53b0432e4ca0101dd5fb76a3a5ac106e0ca86280432a0ca012f6da8e53b05d8d8d4064fc003f6e1013e34772fb208958ed59c485d84182887cb53a04bc828003721c010fdc878043f618a010fed878041eb61ba56c16ef00af8fa042ee0618dbe8c3642f0397e03f6dce0107b00f983f6e0e01663403f72ea011280e44f653e3f200fdc94043f725e01143f714e0152d0efdb9ec5b043f65ce011f54f56f10054725b45b02341b01ae6a66f00a8320806a3f71a81338327510a05b8d7bc012000dc655051bd6accd46adbac07320fedb88043f72e2010f60a00fc5a846c1a83326e801ce3b73faec101cdbb73eeac101cd3b73ee6c101ccb72bae6c101cc3b73e62c101e9fb7ee628101cb372bae2c101cab72ba62c101e85ca373ae628101dff6bae628101df72bae628101d82eb72e28101de72b6e628101df5bfb73ae5e8101a9dcfee9fe5ac1001825edfb96a0406f8dcbe96b0406f6dcae96b0406f4dc8e96b04067b6f2dc7e96b040773db7e96b040679da7e96b04067772fba7e96b040770))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x10feb83806932e0e8100c863005ee85883f718e0142342553d6b70054103055da9f1952810eb0a7410804290c820156f3fb7650003f72d01469061802d820fb4675b57a906481595eccff405fe76e73872e061064a818ff063e00260c8413eb3bd3a55ab52727b345d5e946eb9510905fb158032a18e010ca8648057809f1fa08063c9d8828d0c9442c100ca8db95a0478436a18e010da8648056ec9ddf8c3063b5cf41fa550c8241015a47fd0dfae50424100ec4efff6e54641fdb94190490cb95380432e552011f3832910b057981d0c82011a36270c854380400619d7a42d10dd1adba429d815afc2981f018396fd16f0fdca7805fa96edb910904272128734e9d785a27f00186416c6fa73a4680a400b983205b941983845a538c3f29ce01061cc183e4a400e983505db402a1cc015bc06d4be27a7b672a5645c1880060fd785f8d0bd06b74630fdb8480402e610810736bf72f6f96ef6b90ca853804021cc8410673efeda8549076a3a56c1da8eb5b05a80329d02010087541056c96a9eb098018ae270007432604929d2a9375642951b0610a546c106d3ce00da86704f5e87504524c07b51396e76f17277710608d08403f6e9016a84340706b236033a06d0fdb538058adf061b003a58d415aa268532edb954907b6e546412a01ee00965110587a1333331ed96219043f698a01 0x11429c84201a7c832a045ec2e000a007306d33077c2262241350b72c3530085e94064b42c59e0042b06b6cc844b429108ccac18714bf6e96ed065cdf94499dbc07b032e06098182422053a1f41ae7ec7ac12d064dc3b4ef8fe19d849ccd048bb6e542410ed4ceed98ff95086412e4964e53b076e7952c12c2190c6010cb9438050c6542c1007e82b47f04ac183a0760690633267723c192f63600eb957059b5994cac9060ec49087fb1eb0a40ad00db95504a4aa009810107b6d442416380ca810804ffcae43ed094320c420100931030404fe28bc0614183c000372a0c11700f4db9fe5b058c406680ab0f806f2806fd4315ad075163064fdebc1b81bccdc3c00666060c07b01fc7b83f5d9018e01a017a17617816200feba4043f71d2017e87ec0a7738483218ca013c3cc1a85005310104183200a6513050ad5c41bcaec19397a90743108041a16e83a4014bb420643fd060cd285aadabc19357a70e87310032e5420107000b953604642e06507601fcdc9d8b5194182f00eb9550402e541014250cb952804025440410095321041c1791f00ae6a1bad6c162601accfdd95771fd0608d80019644ac064bdf983e001d8c8010d4eddbc6e57cc0321cc8116410042d3a73b90f700cb73205b803f71ce011610018b2392c9ca8d0650fdca48046c54d5394ecce8c8cc02e18d4106490032e0c81) (cond (Nat.blt j 11) 0x5284d6a1dcfe95a04718be869c18267ee3f4dafe96a045f418790da6328055a65c94b051d56060f418e73a19543109041f800fe954804bd818e64782b04a0061f036a18a012fd86fe95a049a8dc53a0418372c3f0c17817537d383e190a0100372d920123a067991d11e8372d4e0100e9435072d7a52c13af1f6bfae281da8e93b06a372da810fda74805d2a0ca812fc16a0f10c5b45b0dc804717f17b92fd3bf0f016916c642b91b04dbad93a4ec10da6428076bfada810019795f86b84bc376061c804bb1a5651b90b0401a64c03fb2d0100fecb60403fb6d8153600fdcb20418e6531203314b57851942a4186b36936f7a56b1062ac197226b43d1eb16c545b961e9439060fdb606ce9f218a810ef0018297f323d23b16c0ee1b30b62c29031e722d126fe96219044fc18a8014c418e21af1b17f1060ed70a1feb9109053a0da819fae7ed6c173500187e67609fb88e08d99c859c3a46b87882c4b280063d4187d66f00a9636042a4c820152700ecb93056d803fae54163308183f4a94355e507e1bf07f00187843606690da10c94d8418bc858401747a700edb97043802a81f41dcd98ce94d05061d8320c820166d66900c8634046e04f48ba1f2d8e815af43101a902981e41cccd9e8874fa5ae33c43277267e064fc19332381b81390fdc728044e80321c88123a1b442400c8534041829 0x142523a0d863280763b25a8100be8b2f80760a8632807fb6d4241edfcb8a061b6d4e810ed86480402640edb64805ee6db714e8100183f069fc19370638c18e15b5daecb8a041ab500c650307f2d942410eda72807abf2e2812ec0fea728043d4036e54c123afed950905ebcab65b714e8100ff4182d429060c7b2d94241cb6e53b056a528c192b00db0a42c52e1f106aa43fb2da0107c00b9640043060b16995d32e794ec10649d1f400dcb6180402e58401066e80372e1012af00dcb64053b8fb002e54541064cc025884414e43c4079061b0183443a1e41a90dc6428041fb6bf2da8178675c90006b1e31a61e174a862a050d81d83721d201dafcb8a054cb9fe5b0721f94ec16fe0018ad062ac18ed068bd2f4fcd38c1adc00cb851041e802e54cc100953230418207b872c526524064983fb256012f7067b0ba4b9c02e4854100b9415052d7b24c82410fecb880418293313f10dc86280403b2d4c13c03250d412787c3fb69e0133affa568100feb5505abdbbde7cfb44062c57c86e95b041836bfb228106106233d1ab1320641ae1ad3b3012cb2a3a5ac11b20feca78041870060c1fe1290cf0ff828c4bc6a06ac184eba9f190a81062c64e53b076bfb1a810018743bccb6e95b04372d8e014a8449a92a9200ecb5505ba4032e94412b0063b91f837298a013bd2fd2b7066d019f3)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10680b80f1fecb959040067f589c19bd4bb064ac3fb6ea016b237400edb84043b6e1201102950e819b80ed8748058861f714e8125cc14b980019ed0b6067dc0314c0c1062918a81874db9fc5b07b67f16c1062a15a064340ed96480419b1962dc1b0658f706c15ff5270842108040964dc3b04ce85c964219049fd3cd3ec3fa9d20106493abf6e281003a990a0127da8ed96a041960063a14ababf6da81b64d53b04033b2f52ba00acc5d9ef81b3146446606f5909108019a262e0a84208053e7b2588641962c51b043fb26201fec51090400c763e2b6060b86631950b040064d818be4fedafc96a05000fc9550418a200cfea3725a812a7dc9fe5b05ec5eacc0db6428053db6db94ec10a82108060ad8c6810019aa0052101043cc18e306b9018ad1419715bb5f9cb651090418223f80dcb848042a10ca0147c0018a3b64c53b052a0187c062811d91a91c10b10a0032d9441061e4032e54c10678c1b02a81892f93c32dbd4ec100cb6350418723d789886542c14eb00cb93107b27d4ec128fcd7459062a46062cdb6b6e7d4ec15b426487dc32a06db70ca810fd87180559c0061c01872238edbf53b04c961b6cca810a86218040061b81872274234062e8c98c9072610a02950d86218046cd2ac007a066cffb25424100c95030402e540c1304a418b53211a59314ec1061e86bbb7f2ea81 0x1062f4a0648c18f156b1232090e6062fcb061bd49c1b3c0e500eda850463f4a86dc5b042d88a3fb6e5641b95dc1b04a5bd06ec41bd9b41a6533d060ed49c006f32f1fc3f4001a61063ad594bf419ff009520104024841010be062dcbb95c10b043c0032e5541061953f41b320bb6fb063e418b33bd865dc1b041a6066ecb95109041a23521633068f43cd30f60f45b5065c41aae4b706c106c3e00dc96480418cae15b4bcc0068c01ab3065c818e253c12e06e999a81a204fe63000b95170402d485415f8064d019320ad4be4ba207103a2e57142c14d40818d51ef4438c3b159c9d4006abcee063210f00e8062a819603068c3b0006ab81aeb5f5065b418bd0aa06b9c372dca0100b972204372d8a0106dcc032e994112506df598419f7064ad2cd3d402590c41064b2e5314ec14b5064954c58959bc2bc3e9c86542c15c1a22195e0032e4cc100cb935042b818fc0b70be0e44a0064d83985e43882da1b714e8186dc32a04187e6600018ff1b2e7d4ec166857200edc19ab0a7621b50b07b2e54241fcb9509042e4192e2620b64ba2ef0b7d8ecb6a0400db9108043d590e546c13b40dcb828043c40372e0812fd06da98b819e44e2064d81ed6f92f01a240092102056d448034b952b1f02b527a1702b706616a0ec0649c6daecb6a0403a900dcb9104eb81b6662a067801afc064e83b69d201) (cond (Nat.blt j 15) 0x100a864604dac1baf621642950b04da03d0cb72e108641fcb951904598006aac19e506f062cd5ac19f12818bd5af11913e06e881b70062b769bb16c1da8ec5b047f819eb0e55fb363001aed00dcb860419e106abc1a7717e437067b419f1062e56ac1b3743d0a8110d76bb26281167207ecb9219059dd9ec5fc1a6d001aa443a0a8067a818b65a80a5066f81a018ac564123066e0ae81b2600dcb660418e7067cc1ae800952050419e4066b0b895817d14e8bb0cf18ca542c11361370c290c809d87d85e43b02845ebfb2e464117e1b6061f06d400feecb951907fb2546411a50019b60649968018018a406dc43e83ec192e0e007a07b483236067890b044321a413612c1a813213d068d836190a01066f4aedfcd7b41a7f3350612fa0029c2a1ce0fe8006bcd4e41ae0066fd0a403b6610118300da964041ae01ec066e42cd7a4cc40eda950904036a54c11a013c0019b9126061d50e419e3061ac1a75064a508c36a54a0109080cb82b8cb0ca81f0788e986fc6001a3d067841869069cc19b71240649c0314c8c1067d81a780b706bc94c019b2065e8ac178b6bfb2681527329fec32090448c2a8fa078c387ae7f16c1b64ec3b047880066941a8f061cd4ac1b600e9063f42bca7293eb00edb8004406a9c19ac065d92c96f03fbb7faea813233fdfeb950904290f806f400699c19a14c2ac6 0x100986470419694ccac1b2906bc40190c98106bb8d883b1c817f8032e50c1cb9e54b072e7d52c152d22bec9f54b0455642661ba1e3114886f03b618a01761b710e8106181a98012c22b2bc4af001c3733a501a76065a14c01b3d065a94c81b3f068901b260659019663ba34312b2bb06a912c0fad1e06d2e7b15281165167006c13f01a284aa16db9dc54a04036e50c1065c0183aed9f54b050cb142c116096dc43a043b658a010020718dbb5c9d6ec1abd001c2d063b8a069b14a01b35069bae57146c1076068075214d436190e01186981832067faa371528196dc54a051f83aa10e011301b6fed95190400fa374068f51fc18e53ba1a3001c250076430041a634ff0a86438048b841ab0f71f637147a0019ef06bc419356bb862c51b042b81add32406ba818e23271a9083d47d0dbd1e001a10609c3b618e0186dc54a040067a81aec1ed0dc863805ad418bd0a906b94bfc0738067a01966068f801b577106cb803721b94ec1dcbfe5b0418ba001abd76747746d067e41a23068b5c063bd1ac1a7b00a864404de0bdcf3f61223290dca748041bbf06eed6f58b4c94dd5b33af98421907ae108641842b51b045c0025441417f906aec51e33eb2b2feb95190418bcdcfeb8a061b2d4e811007ed3bd865cb1b0437219201001ab0460067d8f063896d019ea074062e15c06066f06f02e90f81bb4)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x7ae5502412f900fecb505ef43fb21e0106db9ce0206c913f81a764f06c1afe061a80061bfb21952410b026d01aec1abb5ab0669c19ad066c41a69066adb57506dad5bc1ab5069f53f41ba256b59694b11cedcd5cf47ed09ca9cc891c4194ec11dd900eb945042b8197c26b86cb43a040066b935a26b806ae16a019a4601a7a06dc13e819a856c066c16b833e7062892081b62064e81f8de91c91e963ad0ac0076b706add69c19a35c1a7906dbc19af5ad3e64ef26b069cc02e544c1062801970066b01c6406680de8ddc9068881a704720ca953804af436a10e01dcafb9b06a32d5281069a8008c6b106ac5684197d441a73065fd4f41a3f06d8419a95a70669defd18d194b26207772b064cc406cecdd400669819a06b006ac1680197c401a724f42c6066a1698196a068f81b60601cc3fb61a01729064c419a906ce4dcfee544241951cb0b050ec37254e010361b952c106da803721c8100dc86204ff61b2d52817b501a981aa6065d14c01b69065d94e81b6b576065c86070d01970065753981a3e0ca8438041b634313bc06df0fe929c32b9dcfebaa0406a306a8c197b579573065bc3065c41dbae7d52c17242e9001c627c1aa1065cd4ec1b68068bc1b31065d54f419795777b30690660818bb061060001be6071841c6e781aa0065c94e81b67065d14f01978576065b81970065d81aa2 0x15f15f35eb06db4f063cc1a29dcbfe9b05dd818bc4f64fa4f806da032d90e0106b8c02d950c1654b91b05952e42c1060a818a8075410805f8c1825a8cb53a05906e42c106dd5ee5a951d836a0ca010fa83280419e70dc8728051b6a3fb5a81d65e94b05cf8ad1ac8cf4006506c8d7941b3f6ff06bfd7bd4fcd981ab70678d3ac03a591410019b9061cc453d06ad4ff01e93cc18ed573062b419b3dcafe9b041a0019406ed41841aff06d8438818ad5e306eac187153f53d0d19d2c4fc0275f7800ed0cfa5ea005e1062ac1bb17a17693e3feb94190418fe06e8803fb6d4144197932b0bd0eb0019b206eb81bb0701afa3274f44ba4b035153a53806cb8e0dc8538051a01b3b65cb94a042ec192600865430419bb06e8c977b763063e4d0b9065d41b7d7f3fb94109041a66941b10b06172a5281068d9e6f606aa2a172d2c10da8528052a8a8819e847c941cb0b0437250e01001ba52fc06e8c03b6e4c1141b3052c4ae00dca700528c9e8ad434a5060ec9f4006d901ba006e89ba01ae85b8381aec146072f9e881b3863666a63c768061a073f606dc844a20c1b2e2280af06de1d889e42f61972d2c17af067b40520526061f01a7e06ca13e13a01b2643b061c11c8006d841b7d6e506b956d4b06ba4025950410095315041cb977d06ccd8dcfc41a7f06df7b2e5524152663076206db3fae55241) (cond (Nat.blt j 19) 0x1065f8183c38bac4b4006cdd6bffb6d52412b82bb001a81ac1b3970032e514177606dd99982f01b7a0b300b954104032d5041260073ac1c7a069f81924066898881a2a061c8e981a320709172dbb9b89ba1aa3b2d9524100cb6530419f01fe00ecb8204c87fb19524106fe803fae10100ec96004186e2de8258b106c1963c41b041b7a73072e47a0fe8728049a08815949a418e92b201d074e0d0b006db97e01978063e8f788d81d2306ee8fd818240609819e8063c818f006d883fa60e0100fe9840500fe87380472f700fec95043b258e01775fec41090418644e67ee72eedb9419047e14f41967b65dc4b0407fbecb65190418e472c0dcb738040441d2c072d419f407199206c81cf81b3e62e0a406d881ecbfc03b2d881066d41f0fa5ac41bad00f41cf01b3c62c0a206d801e402e5514162306e8423322c1b2f072c9abc19f100d0a006cf98881ba05fe38489ce81b3a2067226b46b2641baa7f6065a81ab05782330dcb83805c8d2ecc9d50281327410a041827874c91b041a7e017e41ec1b39cb654190437f0067e81ba46b4001e41b3706cf41b276fb6b3b65c94b0419f800407706cd57e41b775f706dbc506bcc1d292ae06db4ca01b69201b3b06b941ae36ff1e02f7fe9421904c93197a52c13212ed779138001be406f88cc0007306cc530638c1b7160199cb41b2d5fd067e51 0x4eb41bfc067a01b7807b13a5e036a064a81ce467f2e506413c18b5441c3f068dc00a70a806dd81e5f7b406ed1a903e81bb80f1060061138075bc1c24061b88143b69ce01064c419275eb6315e1fedb9490419e27e2268061b819b60ed8738059a400a3073a8407080186a076981d690750a427c2653645e806eedb94090402550441060c8187a061a94c81934530076060e1298006ff4186706e841d685d6941c96855a53e03f69ce0106fc8e8418320b5001f81fc1b6d07012f0f106ebdc95be41e19fcb654904032d9541cb65409041a38062981c38181a2a068a018345e6b94c41b0419af3375b55b7fec941904233a1cbbc19e046d0178578cb84b9c19a906ce45a2197712c127d06e8800766f106807706d95e8c1ba36730e906e9c3801c2d0628c6060c5bdc26b7064dc1a63069841be906f9491d6e56f56941b374f85a32bf06f841931001d5e881ba26720e806e982fc1d81b642a90649019c5060a8d38f071acccbfb2552410d6bd6c422bd2e3063fc1b3512927a24b84722106695ecc03344f52e92be36c06f881936001c8cbc1cc1b61064cb9410904182626a77e06df99b83901ba20bb0c8cd2b01bac5b85b6493cccc9b2e7b95ec4b04da55fc193306de4006f071941c2607006cf8184777c06df19b03881ba00b92092b82be063e81b3012410baee57712c1fed9549041a7e)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4cca13714e81001aa30dc7328045918e80329cdc1067bdb060dc18352e4a7dc53a04029cc9810ed872805194186600184189d0667a1069f4e06afc1da006af41bb14522f32bc3bb0feda48076dba56c162f633069fc02d90d41a7db63a06936d8e81a7db64a0429cc820100a43240429d0ca01302908420176306d941c6bb65c91b0418b4018541c6f0ee4566802550d4106ac99f0ea80190c9c100fdcb304be81d7163406ee0e8c1a6673606ab81d6f06e88025950010096435072e550a415e933133e073b95a81bbf4bd72f67b4e70074324041c36632910b054d4cc7fb24424100cb9130590b246c1842b91b0763b192810da8428043610ca0172e002294c00101d7e004069ec02950d41004076e80141c3a00543220400c1c3800543200400b512806f982d81ba40a73d8073d97b89194dc3ecb9419041909c0ca89a41bff0708c19ed065dc18e14a8071ac1a63002ccd72e0b406e89f801be06b012606f903f4025504c1061b4186b7330fe248af2e550241069b818bc701c6e001ce00b00b12a91003b6e9012522360a106df9ef01bbc6ac12206f803e4be0b1880db9538041869002b42b87417901cee72807f06df1ee81bba6aa12006ef83dc1b6e36e0eda70804ec01c6b076cc1bfffecb949045fc1c680c18660619018ae72cfcb95490488d60699c00a90fc06ee83302a81b6a 0x10a3078d81f829c74f4072e1f881bc1cf2064e81b20077841bf2073e01c283f306ad81afe0095313041c0ccc1bfb14bf0fec18818d9d41a7b06ebed9324ec106bb62c91b04196936d8a8106706877e063f01cb2001aff071e41cb707907e136078c428824ef072cc1b01a81afb6e53650708cfb81ab17a122b16f441af96bb076f01af706fb4e95aace9d7241c169530689ccf1207184007d1350a106b06906be9b90d901af8076e41dbb32e101cb2063f001d0c8810087435046077a98d19a99b8d8c1aba7be065068901ba82f56c193271f4fc004c81e41d41e81f81ae106606bddb841db806906a06ffc1a06077f81aef062a41ab906f669154c41b41ba7081bf33f33383a107294888e001cb207413107d067668114c1af81af6076dd9e81bfe3e906ab1df1b80ca80372e98106fd4de56c873a62e5525071fea1b2d6c1001caf06bcdaf41bfb3e606aa5dd5dcc1c254333e0004b41d41e5ed01841af0076c41af26bc06fe818d0b0d80762e08fe8fec18a218192c52c7a077e070910c8efc007406006bc5aec1aed3e97fb1be56c1004a81bf706000fecb307b2e442413bd001af0071a81bc49c1cc1ab675b06bb1ad8cd87f05800321d44106ba5aac1dac06b9c1bbd06fcc1be734dd59ec7d872e57770605750c19f732c86dc95a041c30001b81c0184183d542c91b041887a03b610a01) (cond (Nat.blt j 23) 0x41df8076b4a06cdc1b2f7e70eda648042073b8b52a78e801afe060a1fc01e283a1002cc1dab077e0806cb41df606cd4df1fadfc41afd2aa079e82071ac73b806c9400b2077d41b347f0074b01df706789a90b84cc8ccc23b776c768073a8cd0197633536a06990186236c001d7d0b1077d819e16a3077d01b337ef2e03324e67e906bec1d25074ac1da9181b2b7e30609c193f06efe98b706c1061f002a589813330a9210804b9c00ad076941df200cb657041b26077bc1b2e3752a3060881c346ac26fedbfc5b04ed4ee4ee00079882cc4069981e2f07390389480192e6ac06bd01be4edbfc9b057dc3b6e920152e7e201adc1a6b06be4192b7a1073840081d6107488eb046ac066d019ba273001d720a5075c44070bc1c63070e41c2373f7653ab06ca41ba92bb2e96ab068b4186906bfcdcff2590e415b0edafc9b04cc49fd1a800a707306c901de56a808ea0a070800072fc2841e390a613e074099dd9d41c8a073d4193d4f7072ec1c2b3f606ae5ea41b236ed3ff55780e3b42f306bed4ccea1eac0073981cbe13d0a5078e02802a494f6072e9f901c41cf4064f01cc1b226ec36c0778da981c2a3f506ae1ea01b20077841afe06fd043360e20f942a06be8fe930c2bd8f8e98ecc1981d63414c96fc1ddea96b0e9cea3fb24c641078101e4d901ec1e81f41f1eac1f8013b073901cbc 0x438ce99336f62f6f4098e4606d9001ac0f80e23a548db819f720c62e6e506e7af7ab0749cef0183784b953a041c6206dc01b6e075a0372552010b384db63a041b300758019a806ff82ec1c8196e2cddc00eb1a80be398a9cd41b657ff3a136a067cc3fb60a0100db82205afdbb43fb61201071c81b6c3b95e1db9ed5b04ec01ea706cdc1d61074f4196b07485ffcda8df8193106fedb86d8b146c13aa06cd02371065a01cfe19e800067b4036e108184b632a06136d8a813a8001cf70e117e33607a841965073edfe41da400da765041cf85ec874d53b056c14997b4df0017b0e7074c02f9d0b1270071a1a64a6e63ea25fd8777877e06d881be23af066e0e841cee060d01832062897b0fb15e840862f6069c0ea0ca0ad4fa0ac000e60bd17a0719c2c09bd96096e53e920677771df4eb819b73a0073b41be1062841b61060cd7acfac18315790c40dc962805fd019265ad2fb5e83bf065981c263b07a43ba327001c2b065a579c1be95ac2f22f3074c401770e30ba0ad595181c64649b1b88f9850dde8eac19b437d073a81b3e7747f27fe0fc06cd1fb8fa1fa95d82c4e8d798ac4ab17a0f916ac032544c12f1069ac1d2f3232f00659c1be701098ce9ac819b20699a1f254e81062b41b3533a6e9002fdaf8e881cf00f0064e8181ac1ab01841a64078a8294e8dff800b5079b42f8dac1dfa))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1066a4ec83d419464650ec43a0049878c3e563bc0693a53d7fc1ee6066a81d600608064751c1eb60fda72805be56d87e53b041cae33a06df818360fda648041d7952f2c1d7d3ba379060ec1ba7061e4fd01a2b3785316e10e8a4d872a043c019a45f3074e98c0efc1832569006f84843d0a3b70643a05fa07b841d77066941d3b52d241d7b3b8072accdc1b7b060ccfc81c25072d41c7d7bb060c418e537656862d5f24e83e046c004806f43cced818cdfc952c217e41962527101ee0066901d3a060e0196a06380f981d76075e8edd07fa072a8fc4f8d3840372554143d070cd0c9a47da7db62a0400fd077a46e860f03b306037c529154c97d81ebd075cd4d01d77064d41bc1c3b6e486410658019a0074d8183406598c7f606e80187234ab81ca65ae42646bd86e53b069f618a814784bc42d7b2377466001ee00719419ad066fd8ac1d61062dc01b50f8201ca232e06dc81b7c061b9b0eb072e81cb06fa3fd4767201cbb0196236d181c643e13330c1ee25aa42b0ae43a5320db93180400f61b30e94b1060a070728018206f63fd072a81c72060994f5184da0369906010ab43764b931a054b801b00f310398ba8ad800f2081caa3f7077d156f4470072d01c7c32806db01b76061a032bf3fa5a4073f9ff01abc3f9075a0193c32a006b83c420e43a750dc01c6106d94ba18e8ad001ad 0x54e01872076a01da6065c819f00a73108054e16c80076a94696068a0036e908106fa41beb4e0062c72dbe56c132936e4e8100fdb9307f6e4424100fcb9704197a06dda936d4e81a4dc93a076ffa5681071d41b71064e7693a4ec1241dea77400dca42052fe932d4e8173477a001daf075f4d06f8d2d00254c0c1fcb9309041b71932b10b04372e56017a1071ae93714e81064b000c1a2b002068f80147d003f72dc1003068ac0081a3e007c04f0498fa42c81d8ec8b7f37f17ef075ac1ce74200cffd288187b0664f50729c1bb506ecdc9c1dad067079d03e5bc43e02067bc1c651220b9066d42e848401ef13b0750b129fc1fc81ce6092853d1fb8ffc494ff81941bb2079cdbc03dc187a3e83b10f8726076996e01b760fb007b81ee913a0b025fb4ff9fc41ce50db95480448cf981ccebc1a3806bb1df9df1ce01bb2063061b875f7075a81d6000fdb950569419b306bc41b79071a41af567ddbfec9a056d3fb194641a4d963a076a3b1ac10f00079c4cc2a427e63f70fd7418683f6075901af2066b80129077d47983f0efc1b0ea0aec1cb306eb4fe8187f65262253553e67207ba41d7f066b55801d630608d10768c196d06584f801ec1f0e24306ddc03fb15413ec7203623eb4740079170fa3bd06a3a6418801ee7066ac1d610608474765333cfcc183f065c5810807adc36fb09f841d3f) (cond (Nat.blt j 27) 0x106fa8c001e23077c46f06d42846cc03695101070c81c360749949c1d419d917e68681fb81d3445ed0507606f981be40770787bc736daeb95a05fdc1ce1077854bc19a319d8d93714e813720ed6428041bb9006dc6c06b81f09ac1c2e0635567ea074c01a6a7f2070c818b613f2e442417b7076f61b2e568136e73036a5a1006b46ac6c86d018b329eb40369d101070b9f28ba6db95a04196b0074320041de207ca01efe07be81e7c076b01c283d07e4074a81cfc174176070981ebb066f191a4066d8456426d2e100dcb93049b91d2132e4e81453524722001de30731a50708c1e79076a5c070a4036e5501070913e40372d4c114dcd4f81bb15686b14ed7a3181d21073fd4acff07001de8077806ac1b01c0689700a64330403699101073d05b05b81a3c06ff9ed01c204f512419a062a019b4148b14f019b0cbfe95a041db906eb418e3593994e9591ab53a5583193a4ec1073f01cfa5263f7ecbf95b04017e077885f019868c6941cf0445a05a81a3858d066c0483f6e4c6410628c1bfb0ca432804032951017b5073ec1eba73306fdc1eac7b372d2b2075fd198036a110184cb53a04727932f07bb4207ba53d45cdbcc4008cc1bf67ba07adc1bf46abdaeb84a05a8c5c54e837210a01daeb64a04cc7adbe56c1005e05e81de1542b91b04196e06691df29f2d4e81a7cb54a041c3413b 0x10669018f60a96ae181aae0086422056e01947bfb6be5ac14690a1329060a81d158800bc201dff7f9077ed8071b41f2e071bc1f30071c41f324b27241b406aec182106df7b63e5ac14ba1a8007d87c41ebb0bb071b4183119db560da4328041c6a076d9aa06e418b006aa002e9d1410a27c19ff5b0a42b91b0569437290a010608c2a801e80b42a51f11018ee063c01c6607c9dde01c6807ca5e89ea01c6c074f01ead076f81d7e075a99d5c90197a07ce818ec00dcba404cb9cf5df418376a31be060841d9c99bac1df5077cc1aa36f377f7b35bc067ec78d6b01d363ad92810701e5001c610788c7b87941c6307c91dd41c69074e54e802a54c4106fe81bf87e87ac206edbc0307599cf9ce9932a4e8172252d7af06fb41def670060cc00b0078c81e20071a07ac7881d36186e5bb94dc1bf67662b8071982942982a0a0a7073c819b22c1e3c7ec25da81df22bf064c83b29920159d9e98b2c6c13a20eda428041be900a6420040077ec2ac1e2d0718428028428d4c81bf1761142881ced066bc18237ab7e9070ec1efc76d74dc53a043fb5d201731074f4dcea32e5681064a001e27e7527078b59d41c25064ccda4e001df60a01e10a20a6070e01ef9772070d81c3c52d06e181e2c67463e06ff818fea4da63a076dbe56c117f067a002d8c8c106f869372ce8106d91f80ad8b062d81926)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41c321037ac3e407e8819f07386fd3e96b714fa81ea23393eeec865190403cb9c1ea46b707b9dce01836077901e247ec070b1cdd7f5cd8be55dcf8803c8a43dce2e66e36760728418370778c1ded075d41d716375337eb0c03fb2dc13e63353ea3bb00d075c5b850cbae7d4ec106ae9ce402ca22e15afc1db507a9dde50d046b73bc7abedaf98b053c50be613d4ec13b9075b40060b01b3c07691de001c8188a9aec182d07a8c1ea507aa41ea7075fc1da300dca7204ee03729ce015a4060a55f41f7507e90cac1ce306eac1af742e065cc7d823e17a377b42a063aced41d690040dcb1ae01db807788efc1e7409bbc1a6872a528075c0ef4010ce8ceddd4cf000c7f019720022201ec007e81ee82232b7075b81c7e071e8183e0633d606489377a1c186a7280d0063f1ad87c41ab67263a932e4e8106e44eed03b75ee77d005071e0183c45de01841f393b0060903060c81ba806b901a2c067e06f42a81a7c7b60da7328040077d03907d838c1c76060e8f7763ae060892063f81c7a0c18666a8071d002e194410ac3a77e93b75b74715765285773e8079068a56c400e235d071d01f357ae071c81f33071d81f37069b81d68078901e207fefcb92190426ff066ec19730769dca06e11bc1abf0609461b113e007c87ec3807e4b07889ff0e063e018fa071c01f31071c84077981db0076981d70 0x1061d8187006bb1fc41ee27352a16a6a4dc73a042840082840079cc18e70639430638c1e79079bc1e3b101cf906207d841867060cc18a3142b1fd41d8207b9418a57f8060bc1981c710668da801e237aa7e5002063881e3a0c18320750639818667f4079b81842ac1e64079c81e7c0b407289fdc1f2e062901dee07706c89ea56fdf9019e2078a800798c1ee70ac0018e2079d81e38073d8329cca01081e210af0669cc001c01cba079a81a78078d9c841d2c5c1e6e07ab81f2e7e008b061d1f85a9dee0d07d001bdc801d2b581e6d4706af7a40617b7061a402b2475005fd3f402b056700db05e0abd5b002ae56d00ab42d15ec00b15eb002c05e17dc03673f100d98da00365377005d16e801745f6005cf2dbf96c1005c72e7f16c1005bf2dbed6c1009fd690027e066c000a4066ec00a3066f000a21ae009e828592e54e81001fc19ec009dd3b00164fcb943904027406fe80273fe9643904013f438004fbf2d94641004f01f0013bfcb62190401394bc004e01d6c004cc48c01304e7004d14cc006b6f8001adbfc006b37a004c12e4006743a00199dbc02690a9432804026752b001882a19020100991b84012800fcb9504007c90032a5901001e3406201a3ec008d4025d9001001f3e00b8633040230225008bd1d00237225008d86dc0483e8ba5131b981838060e81de66b96be73a7b2) (cond (Nat.blt j 31) 0x42641f7606d80a060a19a4009519fb000c28740030a38001096b30047c2b400de0a6002741bf100571007807b07cb9abc1b78072901af40072c440e6d924842810a50bf0097437043881f6b06cec1b3906cd57ec1f2b07606fb528c18e556d06706b56e00715834b5c1c220a107006c3320aa07d981b74075981d3e0a7076068b14a01f2a0645e106ce81f6a5fa0a40bf62e06a0c1b72069d95ecaf95b01aa0fc962190418e706fa42a0ad16d49d800c558807f06dc81f2833006e075901881c200a807407d914981f267fa066a1efc00c2b80142bc010283a0060b50060ad0050b40040a70030a100207bd40309201a16d4406ef83feda869056988bc0286066081f3e53f4f8074f01941801d345b3077981c81eb6079d81e6048197c06b06a981901b1fb9ca5ecdaa5553b009141953dc1d3b064701d2f7c1d33067e42cc1b01dd6c81de5071181e8207e881f2107ad41e75078fc182044197b06a06a95006306b7ed7f37287b206bfdbedaa1407953a594f80201e440640700a2801f360765b1067e0507e06380036a19416a01e707ce50081b6107bdc19790680697b072644018367f077081881d018be1e607ce01c99074b019f606e06ca01e15a4ab07f17f169182652a300207707bdc1e7b06d842c59f81981b82831068942800101bbc06ee01c6c07689406ea01801aba6a507bd81e7a 0x10020c1f67003181be4002281941b401c3)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v598 : CC8.value h 598 = h 2 5 6 := CC8.value_turn h 2 5 6
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v598]
      cases h 2 5 6 <;> cases h 3 5 6 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v854]
      cases h 2 5 6 <;> cases h 3 5 6 <;> decide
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
