import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,true)],[(3567,true)],[(1930,false),(2765,false)],[(1930,false)],[(2765,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x101500ca8610405c036618410150e800b98650404402e9d84101300d9765040440325d94100f0e000b97650403402a5d941002fc0321d8c1002f40321d841002ec1fc02a1d941002e41f402a1d8c1002dc1f80261d941002d41f00261d8c1002f002a61581002e802a61481002a402e1d5810029c02e1d5010029402e1d481001b402a1d541001ac02a1d4c1001b00261d4c10028002e59581001f802e595010039c02dd95010039402dd94810038c029d940100384025d94010028002a61081001bc02e1d181001b402e1d101001ac02e1d081001b002e59101001b4021d90c1002cc01d95101002c401d9508100400dca3604000000ef0403728d01001ac02a60c8101a00b873404000000df0402a1ccc100000007c100987330405402e58d8101300b963404050021d8d41001e801d94d81001e001d94d01001d801d94c8101500a98220401002e1c98100000027c100b8724040000006f0402e5890100000003c10087623040067007652604006500765240400630076522040000003f0402a6048101e0076516040063009321504006100932130407c01cc84c101d00732110406c018c854101900632130405c018c844101500532150404c014c84c101100532110403c010c854100d00432130402c010c84410000000bc100765020401800c841c10040032105040000008f0400c840c1 (cond (Nat.blt j 2) 0x402310da982804022f0ba98280400ba0fed7280401bf0dca7280401fa0fb87280401bb0dca6280400b20fed5280400f70ba85280402210a985280401340b975280401ee0b875280401ef0b965280402380b765280400eb0ba84280401e60b874280401e70b9642804023007654280401a30dca3280400e10ba83280401200b973280401ba0b873280401bb0b9632804022407653280401770dca8180401b20b875180401b00b874180401fc07654180401ac0b873180401ad0b963180401f607653180400ab0ba72180401a40b872180401a50b962180401ee076521804017e0b875080401ea0b7650804017a0b874080401780b873080401790b963080401e207653080401720b872080401730b962080401bc076520804016c0b8710804016d0b961080401b607651080401400002fc100fedb404000000af041a803b72d410048c03f729010019803b724c1003fc0372a581003f40372a181003ec0372a101003e40372a08101700fba840405403aea10101300dba8404044032ea101004ec036a6081004e4036a6001004dc032a6001001a802ea5cc1003b8032a1d41003b0032a1cc1003a8032a1c41003a03f802ea1cc1003983f002ea1c4100000017c100edc650400ba00dca660400b800dca640400b600dca620400f400ba9660400f200ba9630400f000ba9610405c032a1941 0x1c9321090403aa98321090403a8c7321090403a697321090403a4e6321090403a2c6321090403a0963210904037ee53210904037cc53210904037a95321090403786532109040376e432109040374c4321090403729432109040370643210904036e54321090401b30feda880402b80fdca880401af0fed9880403200fea9880402fe0fda9880402fc2b00dca9880400c6a40372dc81006a06943fb6de0100aa83f729e01006843fb61e010021b200b885f43fae1e010021b100afc5f83b6e1e010021b000af05e8372e1e0100317800dcb620401771740fedb680401720feda680402b71730edb9680400c5c00372d481005bc5b03fb6d601005a83fb69601009bc372a160100ae436a6160100adc2ea61601005883fb5d601004fc3fadd601009943729d60100a803ee1d601009843729960100313a00dcb420401391360fedb480401340feda480401320fed8480402370dca8480402a10ba98480402330dca74804026e0fb87480401280fed64804022d0dca64804016b0ba854804016b0ba75480402640b875480402650b965480402ae0b765480400c3f00372cc81003ec3e03fb6ce01007f4372a0e01007ec3729ce01008d83ee1ce01007dc37298e01008c82e1d4e01008cc2e594e01009f02dd94e01005c02e5d0e01008a82e1d0e01008ac2e590e01009d01d950e010079c372a0a01)) (cond (Nat.blt j 4) 0x404e0a9632190404be3b998632190404bc46d87632190404bafe532190404b8ed532190404b6ec532190404b4ca532190404b2f9532190404b0e9532190404aed9532190404acc9532190404aa98532190404a897532190404a6e6532190404a4c6532190404a2a6532190404a0965321904047efe4321904047cfd4321904047aec432190404781a8cb43219040476f943219040474c9432190404729843219040470974321904046ee64321904046cc64321904046a9643219040468e543219040466c5432190404649543219040462754321904046065432190402f1edc76090403390fbca976090403eb3afda876090403e93adca87609040125cba95090400f3ca965090402e5edc94090400ffcba94090400edca964090403bd3a498764090402bdedc93090400f7cba93090402b9edc63090400e3ca963090402b5edc53090402b3edc43090400bdca943090402afedc920904037298752090402abedc91090400b5eca91090400e3cba91090402a5edc61090400afca9610904037f366987610904027fedc51090400a9ca951090403609875109040279edc41090400a3ca94109040275edc310904007fca93109040336987310904007bca921090403bafe321090403b8ed321090403b6ec321090403b4122cb321090403b2ca321090403b0e9321090403aed9321090403ac (cond (Nat.blt j 5) 0x100acf2a590a410168d5aa61d90a410128fb72586410139fb69d8641013a7b25d86410139caa72a5d8641015e54f76a1d8641015dd4ef2a1d864100a8fb2a5464100ac72ea54641014d72a1d4641011c7b7194641009ef2a594641011b7b7250641009dfb2a5064100a972ea50641014a72a1d064101197b7190641009bf2a590641014fd49a61d90641010ffb7150641010f7b724c6410099fb2a4c641009d72ea4c6410098f2a5cc641013df2a1cc641010cfb718c641009b72e98c641008ef2a58c641011c72a18c641011cf2618c6410149d3aea1d8c641014953b261d8c641008c72a54c6410108fb710c641008b72a50c64100fffb7248641008a7b2a48641008df2ea48641008972a5c8641012e72a1c864100fd7b7188641007ff2a588641010d72a188641013b52d261d8864100fb7b7148641007df2a5486410089b2e148641012b261d48641007c72a508641012a261d08641014bbfb0c8641014b3f70c8641014a8ef7b70c8641014a3b68c86410149bb28c864101493fa4c86410148bb64c864101483724c8641013f86f72a4c8641013f32a0c8641013eb29cc8641013e11c261cc8641013dbf98c8641013d3b58c8641013cbf18c8641013c3b18c8641013bb718c8641013b06fb2d8c8641013ab298c8641013a3e58c86410139ba58c864101393658c86410138b258c8641 0x4c9d9468101c90c9d9068101c88c9d5068101c80c9d8c68101bf8c9d4c68101bf0c9d0c68101be8c9d8868101be10c9946c101bd94c9906c101a959a61daa42c101bc8c86582c101bc0c86542c1019fd99a1da502c1019921ce502c101ba8c86502c1019e5da14828101b98c85d82c101af485d9428101b88c85942c101b80c85902c101af8c85502c1016e55bfb725da41016dfb6a5da41019a55afb721da410199d8afb6a1da41019958a7b2a1da410198d8abb661da41019858a3b261da4101587b725964100dafb2a596410169fb25d924101694d9f2a5d9241018dd7ef6a1d9241018d57e72a1d924100dc72ea55241017d72a1d524100cf72a595241014bfb7258e4100ce7b2a58e41015c7b69d8e41015cfb65d8e41015c7b25d8e41015bccc72a5d8e41018857976a1d8e41017fd78f2a1d8e41013ffb7254e4100ca7b2a54e4100cdf2ea54e41016ef2a1d4e41013dfb7194e4100cc72e994e4100bff2a594e41014d72a194e41014df26194e41013b7b7250e4100bdfb2a50e4100c972ea50e4100bcf2a5d0e410169f2a1d0e410138fb7190e4100bb72a590e410148f2a190e41016ed5fea1d90e41016e568261d90e4100b972a550e41015f261d50e41016cd5df6a1d8a41016c55d72a1d8a41015cf2a1d4a41012bfb7194a4100ae72a594a4100b9f2ea50a41015af2a1d0a41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x407ea75b962a0407eb7af876a92b0407ad875a92b0407ab874a92b0407e57a9876a32b0407a7875a32b0407a5874a32b0407a387a962a0407a187a952a04077f87a652a04077d87a942a04077b87a642a04077987a542a04077787a932a04077587a632a040776875962b040774874962b0407ab772876932b040770875932b04076e874932b04076c879532a04076a879432a0407e9437652a0404e8b52c91b0407ec53ab32c91b0407eaa32c91b0407e8732c91b0407e6632c91b0407e4532c91b0404a1a93c61b04047fa92c61b0407bea32c61b0407bc932c61b0407ba532c61b040477a96c51b0407b6632c51b040473a92c41b0407b2632c41b04046fa92c31b0407ae632c31b04073d721876a91b0406ff875a91b0406fd874a91b0406fb873a91b0406f9872a91b0407a2832a91b0407a0732a91b04077e632a91b0406f187a941a0406f2873961b0406f0872961b040776832961b040774732961b040772532961b040770432961b0406e6872951b04076c632951b04076a432951b0406e0875941b0406be873941b040764832941b040762732941b040760632941b04073e532941b0406b4875931b0406b2874931b0406b0872931b040631862931b040734632931b040732432931b040730632921b04072e532761b04072c432761b04072a532741b040721427651a0406ff726 (cond (Nat.blt j 8) 0x41867865a93b0400638e1d2a4ec1001863864a93b040062fe1d698ec10018bd874a63b040062ee1d294ec10018b9875a43b040062de1ea58e810018b587a953a040062ce1e994e810018b187a943a040062be1e990e810018ad87a543a040062ba1d658ec10018ac874963b040062aa1d254ec10018e1062a21da50ec10018a6875943b040062921e550e8101ef77278cac1017d2ea74cac100187ba87d32b040061c98dad3728a8101796df6a4a81017f2d76a4a81018c2d36a4a81017e2d76a0a81018b2d36a0a81017d2d7660a81017cad769ca810189ad369ca81017bad765ca810188ad365ca81017aad761ca81017fad361ca81017f2d3718a81016aedf698a810178ad7698a81017dad3698a8101696df658a81016f2d7658a81017c2d3658a81016e2d7618a81017b2d3618a81017aad35d8a81017a2d3694a810179ad3654a8101792d3594a81016b2d7690a81016aad7650a81016a2d7590a810169ad770ca81016ead370ca810168ad768ca810159edf64ca81015fad764ca81016cad360ca81015ead758ca81014eea5f18ac101fbea1f14ac10159eea70cac101faea1f0cac101fb261f0cac1014c6a5b0cac1014bea570cac1014b6a530cac1014f2e3258a81015ead3258a81015e2d3194a81015dad324ca81014d2e318ca8101fb6a6e1ca8101fadd6e1ca8101fb216e58a81 0x40064df727b0ec1001935dc9e63b040064cf72794ec101d9eea790ec101da2ea770ec10019efa87dc3b040764ba6dc3b040739b76dc3b040761b85dc3b040735b75dc3b040764b65dc3b040766b94dc3b04006786a1f64ec101cdae9b64ec101caedd764ec101cead9764ec101d82d5364ec10019b7a87d63b04072cba9d53b04072aba9d43b040066c6a1f50ec10019a8736b5dca3a040734b5dc93a040768b4dc93a0406f7b7da93a04072eb5da93a040762b4da93a04072ab5da83a04073eb4da83a04073cb4dc73a040724b5da73a040738b4da73a040736b4d873a0406e5b7dc63a0406fcb5dc63a040730b4dc63a0406bfb7da63a0406f6b5da63a04072ab4da63a0406f2b5d963a040726b4d963a0406eeb5d863a040722b4da53a0400658ea1f24ec101aeee9b24ec100197b876c93b0406b7ba5c93b0406b6b85c93b0406a5b75c93b0406b1ba9c63b04067fa97c63b040064cea1f18ec1019eea5b18ec101aa6e9718ec1019dea5718ec101a9ae1718ec1019cea5318ec101a86ea714ec1001925a87c53b04067dba6c53b04066ba96c53b040669a94c53b040677ba9c43b040063eea1f10ec1019cee9b10ec101986a5b10ec101986ddb10ec1018f6a5710ec101ab2d3258e81019d2d7250e8100192685b963a0400649196e58e81001925063a61daa4ec10018e7875a93b040)) (cond (Nat.blt j 10) 0x106bf81873b7dca5a040061c6df725681001879b8da95a040061b6df6a568100187cb6da95a040061a6df719681001871b8da65a04006196df69968100186db8d965a04006186df659681001af1a87c95b040061a6e9b256c1001837a96c95b040060d6a5f196c1001ae9a87c65b040060c6a5b196c1001860b8c965a04006b8e1ea596810019ffdc6ed4b040060d2e17b12c1001827ca9e64b040060caea7712c1001ab9a87dc4b040060bae9b712c1001823b76dc4b040060aee17712c101ffedd7712c1001826ba6d94b0407fbb76d94b04006a91fe6df729281001aa2060c2d772928101fd6df72528100182cb5dc94a0407f1b7da94a040060a2d76a5281001826b5da84a04006092d769d281001822b5d974a04006082d761d28101f96df71928101ff2d771928101faee369928101efedf69928101fdad769928101eeedf65928101fcad765928101fc2d75d9281001a67a87c94b0407bfba6c94b0407afb76c94b040069f61db252c101ee6e97252c101ee2e17252c101e96a5f192c1001a39a87c64b0407a1a95c64b0407afba9c54b040068cea1f152c101deea5b152c101eaae325928101ecad7259281001a67068ae1daa52c1001a29875a94b0400689e1d6992c1001a2587a964a0400688e1ea55281001a2187a654a0400688a1d6592c1001a39068821da552c101dbeea7b4ec1 (cond (Nat.blt j 11) 0x5a00b83240401d8c8017705a4641843f69ce01a82c61b041b01876ec63209043f718e0100192906bc16b43f7216010fdc8480418f95bf67d060ac1cce0fdc318047a003718d4100c6312041a31070a54e95e94f1bf9a89ab83b05f01b64066e41b7e067854c94d02e14ca010b8432806a1770ec1a84dc3b04197f067fe15318ec1854c62b04150c82010542108047842c61b0418650018ec441aad066063e81ae157e0fdc828041e59bdff5cac0320c8413be068841bbd209d81ba5068942e0c820156d327610a04906180032584c1a83c61b052f02e0c4201a8c973a04186c5721872019b90018e37233b7068d01bb6201aa4741c56fc18276ad0698885d8c2810763108056bc2e084201061a03f726201bafdc9a0660b0c6c1066c80066dc197b3b01ac6fc001a6bbafed9a04006ecf61ff1ac1001bb1e87f96b04006996e3fb5a81001af5da7ec6b04006bdf65fb1ac1001ba9d87ec6b04006aa7723a5ac1001aedda7e96b04006baf29fa5ac1001ba106d96a1f71ac1001b7f06d8ea1f65ac1001b3a062e6e3729a81001b38062b6df729a81001b3606de61f729a810018a9b7dc96a04006dd61f725a810018afb8da96a0400628edf6a5a81001b6f87da96a04006db41b31a87c96b0400628eea7b16c1001877ca9e65b0400628aea7716c1001b29a87d95b04006c80187fb8dca5a040 0x5b3310af33f0ab0668c4cd9ada841b3a066ac906d981c81c03a01881f0eb42ea59601060b02e18ca017750e30690764318041e81ec1f42d725950a4107b6af06bbbb14c4241c953109041902ea54e0100197d07a3290a706f3613028c197b06cc83f6a160112a662066881a23067c5bc1ba01d0842010752108072a1486410fb8528046904341d908201072ec64219048c1300197563f0722f106150b321c6fdc3a0403f7198132d4ccdc03710d4112006de05d84985b8e808bb2594864127255086410fd6528041d50ca0106a8595370ec100196c0692e8603f7252012f707570cbc1c4196906c801971241a7e142150ca01c94320907b10c8241491001b419650659c3d41afc065b7b1950e41c965439076a7b1ac11600019630602bf3c3f7256012fc00dc535043f715201066064f81af50659b25508241ec54209042ea55201da9ec5b040064ed82ff061064e41af006587b10c4241c943109076a7b12c10ba9438040064d932b200dc935041af60782e17ee3f71a81065881b295e600fdc84059f41d88420173e0fd8628043f7196010fdc64804ba4bcc2f57d41ae4064d5300ec6450403b19541069a9ff5f86a5b70ec10764328041a6a0ba96480619370ec16350b86428042e195201c96421907b1950a41600064901ab9283f6a0e01771064843f6a0a0166c6a6060d0193006ef41a3d)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x419dc070a41a9af5e85b8c37261201241cbd06cf448d9a04ec0318c8c1ec9641907b25842412b982a961a060ea58681072941ae806bb91b44e58ecf704aa10a4c6c1a84c63b041b28001c606ba6f06aa4c1c200097627041c2f4dab5087b258c641062810138fd931090484a34a1242d48420131406c942a5d0a0106bf0abf25f952c11f0ec9643907b259524107106b87950c4241001bf60d106b85180ed02d0842017050e506bf9e2a9001bf43b03a66c0314c8c10e306cb1ced9653904a987a01afb069f509d8c681547632a043f406790ba9728041bee06ff803b6a54167b00fda95043941adf85a972a05ae421484201124527631a07b64c424106ba42a5d4a0182a931a046f325fb16c1377ec9653905f06cac006ae01b7e06cb81b60ec97209065cb0c6c1bafec9a0419620ba932805ca4c4281eda931904006dac19b6066f19f05902f01ba1066d019b80b337a441af31fb6a58e416a37f5292a40310c8c106abc2a81b756f20f70ab964c32b07b6590e410abb8fd96a040066c1ab0b0763208042b0cac1b640b50ad071a00261cc4106de419b0066b019b40fdc328041e403f725010fdc978047064fc1969d97ec3b076a7b0ec10fd9728053c325c8424106be000669828ccc82b019a413406cec19ac060b818203ae0630019b306de98dc1cc19a56ef0747b10750a23210710e7064 (cond (Nat.blt j 14) 0x41bed074f01b7d074a81b750b9310805900c6321041b591726c318199f80ac02e50c601063006fc4c9f954c62b057941b3c0fd8748041a00742961b0418802dd09012bf0018e60a00a1074e818e85bc73a071841c2906fdc3721ca010076202041f43fb25e010dc9748040325cd810dc9728043725d60100c7323041bb90610e60e8da9e63b043981a257c1982ea58a01eda96190439fb6a59241eda9659041be406d981cf306cf80318c4c1fe631090508f6a7f9ac10feca880403f6a1010fd872805247d0ba9528059a8d0f907d875c32b0402d4c90106c85d5258ec1754962b04684300b5434049bca9c51c0e64310904196767b6a50e410ba9428042d50ca012a2ec94219040752931b07b254864106dae1f72568101d887d02e54c601e6531090401e51e3112ec1b6a06a18006ce41bff074c45fc1baf061f98641c6446600963230451e31e10dc9658052e01b670b763280419994a4c6c14307fe001c3f461ec9620904184914bb072f206d9cf0842108041a612a58a814a606addccaa0b0c6c1175066f4076829ca50c68146d205cc006000c9645041c37439c96e43b0590076434041d90c2010ad16eec9430907f90c424143aba9fe4b040060742931b04ffdfb4006c8c1be9073ec5a4186800dc934040324c8c100dc936041cb90619d4edae41be000dc83604036a0c8175acc1c39 0x41bec06fab6a7996c1875c63b0729f996c11bb06ef5cc1d294ca810b753280729798ec12ef005fdf902901fc1de8065d99a888c1bcfa02ea502010eb1fd00ba944041a6a0c18ac060801ec2adcb01c6f066981c61442d8ea94b82f92ca4e63b04d94006ce05ec1d34077901972065c01de60782be0ba9638048982d02ed1e963209044b80298c8c10096321058ca442c12a300ca6360403718d0100a963107b6a44241070801bac68029cc841742a91b07fa508641065a81c3f070cde5205349643209042e90ca010b7432807293a4ec1334001961635220063070e8727f064eca6219042e9882010c8f58a4c42814f2062f80eda3109050105e400bf0b76428053b88162005889dc03b29941ca6e93b07b2990e410ba642807a5908641642931b045f09a7fa4c424106dd6dffa5a81dcfe96a05d0a8c6c10fb742804cd00964310907a50c42410b76438053e09a329ba52c1001aee1317760ba9738041ce900ca94307b6a5024107ada9e64b07727f92c1732940b053e81bfb1d3a0195eb98ca502c1629431a049b02e98ca010a306923deca63190729b90ec11fb0b0001ae212500ca96304183727f9ac106fa7f9908641001d6a063e17b069418f676676a0b00b1456a96b17f81883fb262010ff65b9c2dc8420100b7624048dfb25886415ee072e180fe65a0ba9748042ea5d601075d41bfb)) (cond (Nat.blt j 16) 0x41d0c420143b9654319057b000096215046edad8be4006194d94bd0193106295eb56fc1cf2008847c04841ec1e6a067e1bb0a9419f606198186a1270a307bccba41908420123b17f09421080479bb6a50a4100b432404713e00feca404cfda96a130cac10fea848043f8186b0f862d00eda80045841c61074d87e65b041c3e001bb41f70798019ee6e60749c1db06e227b064073a43c07e0a8ca00ca953041931062af727f96c1119254ca816adfe53209051c8007ab8857d16d327ca6e53b043acb980254c401fe53109040078dc19e5060cc3d02070d01ce01ef2200769c4c889899c5006e5d524cac157700a9323040078cc19e16b74352260075402044576eda93090419e9654930b04d070c4bf001e60bf07990584befb298c2410bf0a62ba06c88e2c1ea100c93110480ba6508042e994a0100653010594b246c1e965219042dd4c2010a6337005481cb1e953209040180254c841181caeeca6539040066cffa550a41654932b04b0ba654804006dc46d1ff41d24077f419ab6a30dc8748056b819a80bb16800a63210579c03298981282b99994d078d97642be079eda9519041c3e06ee07a0181d5298ac1071fc1bf53026419aa01fe41be400e95350729ba56c156d9653209061294ca812b297a4ec12f8006a1fb42b85dc03b724410ab062d9fe02943bc1bef066c3f9950a41 (cond (Nat.blt j 17) 0x1069d01a68d65ec3b04fac1d76661c953209040ed96319049a765bb16c137307680ad0042e4ec075841eba32907de8ac962109040325954176c0096525041da0076d818b5005210104025940c1c965109041b60061c0186e0759d16361f72ae072b41d79064c32594c241217530a0404e307ac41cf60708ccd90959072f81d3800a9644052f801d50881079ec02a59081072c4bf41e603b43aa0729d306fa81d6108b287c4007db41867a742109050854c2c1421510b041ca7ca753090729944241427531a058ae594c4241001c3e073a81bf70788d2dc1ea532a077b0eac1c7e281be1074e0706f9c1dbc06fed2bd10b84218042d508601184621930b05886542c107d06ce4a5ef57762323006fa41caa074e0fd4b242c00070e41c79077f81ce506fc92c81ea032584a963a041be184a632a0403298d4106eb5cac1de484a973a041bb8074bc1c3d85a964a041db206fc470076212041d634cfb802595141101d41b3173956f061ac2a3b6a54241a65c93b057e41d2e06efc0070bc1df43ea076b41bec071bc1c75076bc1d33079d81f3400dba9104024c814184a932a052bd2e568eea7f8ec106df01a2a1fe06de98b1d83b6a54e41727521930b041d3da65c32b05be42dd48601652930b04eb505d48281da6e32b042e10420184a621a040078b81c710b854180551d88681017842e94ca01 0x107fa329948641078d41ded06106d90032994c107de8021d4d01078b402594d01ba9530905206da00254c9c106d941b6306d8418b5481991dc025480c143e168068f10b01bf6072988d14f1ad819b877b1be56c1a65c94b041d753698f24ac15f787da63a057c82dcc820100b73220402dcc9016002d0c9811ed06fd81bf22b2061981864281824063880361c8810b73108041dad075d59e94e8a2fd0d743180403190d41d7ec64a0400095323041ae306cdd1a4c06cbc02a54c412ea1bc3c1bea3a997246c1a63c91b05bf0ed8aa018b8076959c94ca550c42412f40b743180699324ec14e1001cb3078c41c700a606b901f3d007632604d80025884c1eda9219042e01dae074d8fbd9ec0329954106c901cef07eacbd08e02f5e897a01cf500eda55041e2e06bfd5dc28ca3f1159dc1b27da6e95b05bc96fa98b246c106bac1bbd2bd532910b040074c0fa41da8078a01c67073a819f13fdba9fe5b0402594441061941af7077d01cb69b94ec106f91bb298b146c1001da307cbd506bb258b146c106c84ad59b419eb3f7329510a041be0019a41ae943d49027322b3384fb073a01e223a70da964804193c5fa066b0ac8b9cbc1be0c3bc00d964204037258416ea0739daf86b432a50afa84c52b041a79069b473f1075f199c800036a10810fda848041cb9dafec9a07fb1886413aa6b672c728))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1075e545d08281a74c92b040061950864c2c1061c82dd886014a14fd5b70754218046d96f8413301c9c1986073bc1ce96f52e547f1018690619c1cbd065fc1cbb072e59ec4c41c395fd076816cdcb41cfd07e8c1cf7da6e93b04fd02b01862318396e0021d0981001f6272407399bc8b891f01f280a1901ca80076316041b6d0ab0620096531041cea322079ac18220076210050e0dcdc864c2c1721940b0439f65884241e962109041c2f4a34794714695a9723075d81c35070b41cf3073b449cfac28c46818290c1f7deda6309043e43fc06e94bb5631be0f96eb32a0769004a0075cc1f76074ee610842411216990a8100854260490fd01b9037214a01181dfc0076420065d084241161725d2810e207ce01d7b0b8542804c8000a0c1689b916987fe59084241217430a04019508c11401d50cc196543090421d50a014be002150c6013735625780b85218041de6527431a04000742120438402dd08c107d84007c80b881df90c1caa072a1b919c81bee064d1c86542c1060841e2a001d7f43806ca81fa3068078e5b80e3a712129b881bec0698019a046c072062d98a550681579069d41bff32956167166f6e5076a10ca542c13aca64c53b0422e70640018f60778d5b9ac190a546c1643951b043e1fd87818c6542c107e919b4fca0a98c681001b2107de9f37e075d90bdaec1dfc (cond (Nat.blt j 20) 0x51fc2cddd15a1d90187e070d922373f307fa14988077b48b8d1a23fc1f9ed93209053bc03724cc106da0452e27d06ec01b7697a4ec11747fd23fa52c91b041cba0081f3654c92b041cb81fd23c6e4171001da61794f35332b430fd467fd12a001da507e901dbb00a865305637532d3e947676b0aa06a069945dc28230096303040254c0c1254f4406eb41b25062c418b51f7062cd0c01de843b3e807c892b4ca129c1ee80618e12994a817f83750053200041a65077812edefd3b54b4490ab80075fc1c281ab06ac17d0287b3e4007432404dbcc9c5c41baf7337397350ed07ae01de40075326041d4c820142a1be07bf0f885c07812845c50d4dc01dbc4a74b74e95292aa00c962304fa83fdfc800a1d91b00150c90107e981de911cb8dbd51d8c28106edc1bbf1939615298ec1075fc0077981fa336746806e841af96232f91b50097313041b7436b00a9750041825068bc1a2d076981d7c074c49068942e1502017a8547210a0551cc4281a72c31b041cb7001d6f07dd1cd81d55068c0cd8589006de97c97f17e81c70061f81ce006db81d221355ddc0e079fc1e7d4ae061b1dc818220629859c1d2c075dcb941ea35e2061c05a0d0764218069930cac1281f7a079bc1da116d07bb44ea152a4ac1162379642930b044c01cba4ae57ada7e32b05da459d5ae1698868175a621a042e144201 0x17ba001dfe1f12e62e5642a91b0401d8c941074c402dd8d012b0138001eec46c0b754280729950e410a0cd4dc0071f950a0da595086410054321069d508641079a01e645331e5605101ef807b8801d08441067d06d29970c6c17a906dd59fc19e3074e41f343fa01eb19b01b74140008743404ab99a802dd510143e542931b055a01b6c001ff107e7b30f20b206ab4ecc1bfd0a1ac28e84be4313bd07406f50282b00a65350440c8067901c2a06eb14a9952a4ac1078f800a3952ec1c41e3907454006abc182d0fba62804aabb6994e414ebed96209041da25200002a594010c1bee06d999c018f2238063d11c41e374295220f5141f29074a94a4c42813ea062fc1f2401dd9de9df1952a4ec177712f3653f1078991e41911b93fc1f604eb426a62c31b058aa4c6811afca65319043bc1d4c4201060cc1d23ec9310904590183c3e1fec32090400a2d41acea879d2ac1def541cba76e1158036994a016e906fdc0194c8413ad2610789ddb8006806f9d2072dddac49519028b23fb65dc41dfc07cd92ec94f1075cce9c7912a1e77d201fe307899d52a4ec13ab0779c1bfc06fe13b148b6bb25a814e92ff076f3fb24c2417e8854a93b05a9418151cc8281060266a72c91b041ce100ee41841be02c1cb07640fe43d0a2acfd1276a077d41f2f4b4ed96219053a41d6b00eda65043f41b6e37e336)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x40074b0d8e90f246c1527310a061690ca810b852080400669402e1cc411a900b83260559860a5801d250043103041834ca641090769ba52c1527641a0418a542c00c813d98d0cde90b246c182a431a04587693a4ec1428062dc075ff8ed41f2b63e2f8001c41823071b4287707ac02867108ad7dc1eac084cc8a41e6406bdd6a4f841ca3001eaf542631b04606fbc19b7430060075bc5dcbbc0078e4283a06e0eb4e71c282a0fba658054f42ad5cc1df514029d90c100b764404c8c18250a1c4286107aa81e6c2297fd0719cbf41cf53254f03246c1c752f506ee568d5adc7f7078f85cc1f242eb075ac19b32f16373ae0a512d061542761b057c01ea501fec1c651ee1800a0e01a0395fe84e43e41af43fa0719028b20a0b0287207100a975205c07c9196a592813ce101ff2570078bc1f69659210a041bf1063fc20126a206e881b22067e018283b4001f20301901c6da65c43b0459cf092ec42f53b26a0060981b200001d8c901064e9f801c3600206bf57b4cb01be3019f1fd81af8072f95b104bec96431904cda58b0c6c167c22c07bb41e3b075b84a41fa76b43f142d7e406293fb0c42414bed64ec3b054c0007bd8029951410e906b90184025d0c410074323041af4674219d81f3707b9c1e35759210a0428bf07e801be1525063bcfd14ec1dbd0d4ff299086411f80f306ff81eed6ac 0x107584006ff81b7e66e062901c64077b92f0182c329410a05ca504281066c01feb0258b106c10a1139077b8289cd01862094b818c1874077a99a800a680ea01b796f94e40618d4f8207db01eba1a85b14700a20648c06606fa5204f7010cc1f8ec82e54f84d8186b06cfc1b290609c1b7b4b50c297e2a93a64e206ddc1ba153c098fdbe53fd3d8007da41eb70a08d6b92a43010c41ec1c3b5376654f9061bc0060901b2606cf05077a01f11f93bd1ad99018fe061b81f54a12fc00b50619dbe49bc1f6e07b998ec28200a2b56945dc3cc9b5acc1ea80b54208041b3a5ec0709909cc4281473c96310904006112e52a06a07ac81863072b41ce3072fd7a56fc1ea407fc89089ac9a58d45cc00b032f061881a6406fb8186830cdc1ce05b6078e01ca4073897a01f2b06907ac41cba00a9636047a81c3b12c1a0181f600075420058d1bb8183007d9c1d220a10fe060d17c9880cb97076a81868066f01d384eb27fa54c93b049f4197d0ba5428048e429297e657782a531a040072f17881e7d0659828a216c14390047e00fec9504d94d90ef83edcca0133c779072ac0072d01cb65ac078b96981a3a06f90183e0094327041b3f072dd6f41e7807c81b8c1caf072841c7532c08c946b5585df41d2f38183f001ca0076901da0067c8791321df002dd0d0131984183d3c1d2d085b45c054384418e7) (cond (Nat.blt j 24) 0x41bf06b4ed43109054d00340258c4c10bb06ba428ed0a6e99841efc0c707f881f12ac1a2585a974a0429201ea001eb94fc63f07e8829a00a1c01eaf2c03250d01063aa0a50c6814755ef639633da9e43b04fb928c07673bd63b0a1b01eab0a6d019fd57c101abf067c4fe8fec197362d63763100dc93704cc118c0250c0c173f067b51f94d41813078cc192d12e001eb2009431305d8cee41ab963707bc828f30a1a01ea707de828660a6c019f957800a9634041abe00ca9330428e14234690a1801bb70779d5cd0f9c94ebd49989c88834e31b838d3d2ca98b106c1064a8007dda0aa5068173e06ad028630a1bc1ea645384eed9410904e0a36b307ea8cb59fd1a80622061f9cf06f72590c241643940b072990c241623076dc2f86e000a69419e60a5c419ee171416fd8b12fc1f6f0028e37310097647041ef307181da81dbe4743ac07ead4981aac0819be06ab819e044fa440789018fe0ff0028e507bc81ffe4e40788c3f841ac852931b07b6990e414a4063f400a5ad6e41ffb72c4b5159064c2c1077ee0a99068107667e07df401d480812ff6712b100467072a654931b041d5042010028bf07de01a949d042810028b5079dc5894f91543951dd5a8ef8a43f1a400eca95041f7d30fe8810ad0ec4190c4201061a41ba106ebc1c314f7429310a052d419ae07fbc043b0a509bfc1879561 0x55e002590c414af5260a8cc18b21c28fc47d57550aa44ccba15c0aa948c4d14d92fcb801fff3a27ae160195f81a2c07dfc457b00953130428640708c5cc2e194a017c032d5ba629531a055d4006ee41bef5294231680a0895f56dddfd6e16d8006fb81b3c0a0b42a21084845a14a028210b07b000293706edd5c01c53fc2a2c07606fb41b3b0a0b02a58c60100c9635041a2b009642704283f07fa4025d08c10a942180428ad07fed4cdde01c242274f722f07fcde882a55fc1ffffec5439044f59ec006f981b340a09429f95e17a42f80a5c81ff900b8540053fcbbc4fd4802a58860107de4aa0007b9419350a2c81939201ee906f8c1b310a08818ab259c589c1bad0a7b81a374b700c96430505654f4535065c035b52f51b90a0dc2ea4c601066e54f41e79001be0199b829f35366240a7ac1af82750ff2b4276079b189419a400b86240429b6068b41a2b7b553b7b116b56020aac92828227bd2d2a95a81c2f07dd01f384fab8fec6a04b5f556da64dc3b04fbc006ef01b2a07fec18a40b76318059a429ee5315ff06e9429e6068bf2a0842414aa4ff22f0098213056b01e655357af26f06bc5eac197d16500ba92204196a5b346153900b9320052ad0a802d4c8412a207fe5ed002d948814a0560070941f6a07cb93c17b0fa4f9c35385b10615b2b8fda6a04057f57e0639568006307e4))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x166a66807ab99bc00a4b8e322064f4287006de7b65946417300a6881cb807fdc1b7066085a963a041fe00a68c02e9d58107f8c2a651e6069b82a25079901bb667306fa82e908601664a4d982a0615258ac154a962a042e950201547610a07b658424107a8c1aff982c61b0428610dc985804dcc00a5b9ad81bee070902932641b7266800976370403258cc10a18426a07f6071079a81d667ac061067e828355fd74287753c0a5e0296e6651ee002a346b3070841f2320609efdc0a6b428340a5dd4ec1fb632a53c4f032b76501507c887140258c9c1071b41bff06db4283e1428ee07c9418e70a8c95d598dac41be90e3241ce756200943120402a50d41067a50001c6a06ff01b6a0a0ec20a8bdab85d84bd4d8282f7ba0be7be017b981f2001bfa06da0283906388181aa1ab0f418f81be4071a17d528d5ed3b81a15f474b5097b4507af15a1598006f8c1bf963d06d9c283806385aad3b419d5f01c3b52b0a8e0bb82921062dc2a2c2ae1382ed24abd6817841dbb0a0f025a4528071a41fae07dc94d18c17e019bb5f642b6690a513a0661392e5001c286aa2ed06fe18f14e96b028233a61dec85905e16b56894b81a30066d01fa30656682e42e6138001ef96a9543001bf671a901b640a0d42a21069a97a533291ed0a1ad6067b95c81eae001bf56da8ca06efd8e41b630a0d018bd4e9063 (cond (Nat.blt j 27) 0x1070fcb66f0076432042863060901e7c0a19c1d2e726355a01e6e3ac07388296307dd81f7a2428b367906ef81e2000964130725904241ed9641907b6a50641327410a0418e70b53208041bb20a0d5db81828c965419044800064d0197e079818e40101a1bf41cb90096435046a02f01df6133074c99bced028a9065a8287d2a30096425059a078c007eb429653a00650a9fdbe81c68073c018260a7d829f40a1ec283707fcd006ea8292d6796b24c4081974074d0cb01df413133913007ff568df804bc06f9072d41cef079f42a260a2d028a60a9e19b01bef075c41df357d0a8f8dd4ee819bb6ac3320638418a956e5a6076e7f65842416a26a3001faa0a58818230a7ccd073b4283406e9c29f167607fc0292a6af401f670a1e0df5bdc01d084c106ea81d6e2c5d41ff9764736073c81c6c73e33d009651307b2594641368427510a050856b32594c6410b8420807fb1946410a2872a108641077fcc9c196b07f80287c6b3327510a0418a60b432080400a4ddfe029e800ba746041ce10a0a01b7b0a7959a840a1b166eb0729c4981a67304a0207794488ca98f9ec4287812007494484036654a963a05ded3d000a4cc1bf24394c292d06fb01cbe06fb9ad9ad01fb707e84c9c03b65941a4d983a04287506580d881dae0a1cc286506df057340a6a01fe91c4165123a5dc84a0695358ec1 0x163334286b4be2b66363a66e90170a5d01fb3355b0e07ad419bd078f47ac1ffe14ba8aa428e4103066c48981d794390a3a01be516717285a962a042a220a2ec590bd84f86d00066ecc08d100072d1d98ae41efa0a4cc00656ac2270120a5f56f93f04c07a968019b8087430804fd4186b1740889456aa0100a5ac297b00dc980041faf5fc12d07ab41ae9068dc38028fe009542304b9c28bf5b71695ea0a2cc0066cc1e331e10ad1ba165061a4030296907ea002590cc15600a5d96dd3d659314ec11e207aa01e301be0ba62556037924526c007643104fb45b025ff317bc19a566c07d959ad8b5a898e1a8028ba1640a2b81ffc5e56f35b21e4069940576077887897d250b0c6c127901884dd460a58c1fa20668019bc5fc3bc077819a25970cac1954c32b0401d948010a2d028a813e00dc46d828af0a09cad59ed7b81de0076f018745f8157a19942aa907cf988ccc9acd6c81e3e5b76200a2fc2831065e81ab267a6276ec63036a068e00073a41c7b07195cb41e01d6f1829a36764715fc56f0ed0789c5901e82c56a0dc1a817c55957f538c1d690a2e9ca5be4193907df57a7b698c6415e6579119d06e0f90150c4201065e58e428240a8bc398282e3650728489488c03b14d416598428bb5ff078e80079c4c01ca01c603c2d4c0d7e4286509e81bd01d74074c8193e06f8028b5001fba)) (cond (Nat.blt j 29) 0x4183c07d74a632a04026e068801e6a07a0a1846f8990bb9fd1fc828a92e72252a906ed93b81f6e0019ff079a41e428603b86ee3f2062c4372592010629909028a10a494509099fc9fc028a732e2e51fe2232a7077b01bb462d07db13b001019fd0770a6d01ff30a1d82aa75428a6141e7500963250419f433b07af852ba0b24ea842a91b053b400740a1ccfdc9a16f400aa8c28a2441cc28720a9d429b007fbc1c330ab4ad067ec4082bd7d96f0ff01db1220065bd2a00070c89067a0fc909d4c2811800a4b40194c9813340095325040259480100fb594e442c11ad4e306eb40076b11b01bf6651930b0428c0067b81a0282f0a19c1e6e1fc2428f73a76bd06280efcfd00190c8410e70a9b428f4108ec7d0cb0025909811ff191ec2a760a4ac40a1d4015084410a06733e52a40678c19bb0a1062d41da717807dac0067a81e6a0640a6841fe00a18c3816b4f9c2801c24102a740a965480428723b607b07d47d06fbc19eb07694da419b90a48001d4c50107d005f02a2d0a1c0bdc79d7d81db30019e6079987d0180297d07ef028275ae1895b06b40064326058bc1eb3067ac1ab6a7952c16a506607af99d428ab067e8be3b6a55241067941be70a3ea59710ec17b66370a8a028e116c1ba1cbf007630da96280436a596010a1b1380add8ddac8e9dba80066f81e3e1ec60297507ed0253b (cond (Nat.blt j 30) 0x10764108047bcdce9930c6c1002aa607b061007642604995f8c9b828b62b53326670e10a7f8283d0690096541042901a680711600a5b41a660a29c1e341ac6b0078881dfe068e9b20183a060e02965192905091483847d41a6c65cd14f8fb018ac019e88d88f549d0c2810e6643910b043a1cc41a695800a7e428380a28d4d01fac06ff8f948c4d2330069c29f80a0dc28a20a4a8444518c07dcc1f717af0fe9658059d41a6656937b57022b006941df7077ec28ae0a7d828350a28029280aae4e066f41a2f0aa8c293e0a2b029f827298c424107f88e631910b07a58c42415781c01d0c58107dadea6ebfa5a8166f22b1e3563752941b07fa504241223001e256a10a7b8282d0a1e11d4422885a632a0698f106c13b80b01e407dfc1a3b21c8d4b4eec187b01d4a442c122252506fbc0078819f0837f4f57f20ad56e198c6502c12af653941b042d4025041c1068d418bd432910b05ae4007cfc1f3d062ec187f6b8068d41f25001dfa006532304294286c0a3d001d50c412b2654c93b053b077bb7e546826d1eb077ad19c7b01b27424066c5d887b400a999b286941e720a20a6fc1ffe0a1a401d908810074321042c89d08b4019084c152d52c078dd90a486c15f30a1cc1e2a07781dc82aa4077f81df223f2227a02050d6d4ab022681e53340a9a81b2e01fddfd428ac33363200186a 0x1061e594a502c13ed06ae819fa0e252606a98ac42bc00fd0a8e828790a5b01f7b0f35b2632076ac300965440429ad0ef064d81fae078883a44d01a323e63e70001950dc13f314032a4c41874c93b042424003dc29665a3067cced4f981c800f6078d01fb41f0002ab90a1ec3d42a320a1c42b81f560b9069f42981c41d151750a6899ecd98ba4a889e509028ea7f7079c54006531304c1821ec078d86fc1960068d0b5a27b307fe9afc2b650ad8cbd5da01bb606bd07e800aadcd91ab82b01ec1c829a04c5cd9e4b9ca809dcb0aed49e5fd428e80f30a5881a67069b47d1abc1e310a5e0186d069a54f0182b060e4207dc43a4ffd6a01da13b123b06edc8f02b64067cdec88f400a1e1aec2a2f0a1b8296176606a809bfa50c8241069f56b03f16bd94a506c107ce81bae142b613bf7af002ab36b80a807706e0a5f0f16f6753602e327c2733872753fe7f1079ac2a240a3903bc2a2c0a1ad00b3069dc2801ac28b6060479147c01e2d00931030419ea56607efa14aa46c142106fad9d97f01aef06cbf69b90ec136d57157b2395f657456c6e9068e98fd6a800a1c428b20aacc2a280a19c78c1e2d064dc1a2b00c9327055e07bc1ff06b53796732eb73e1f006bb000a2f83a42a260a19428b00a4e1e9c018c410106a801a3c068c18e00190c0c15fc078a47a4010c4001071d15d00310c5c1))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x42a3300865230402e1950106188186c09cb028a20a1f93d8f9c18aa0028eb72e0acbc2b3f23d56773b4ea0a1dc2e9886011604fc0619818a8dc9fe3b053fc287101cf59942afa6316f90ab905882a7f0a2fa5d484241965210904014840c10a79029e85670a0fc183d0619c2be2102a2e0829fc070cd3bd3d4287b66c7254f65610028ac0a2a1cff6a794ec14ec723074d40060e8f88f8d0892a93ac183e06b901ffa0a2a93b029f90028fa06b8428a32ef0b0844ec2a780a2dd3b483ac1bb0ada41ff7077ec196d06fd4019500c1216430a04036a51415f40a89c1d62eda4309041d334029f42d485902c10a6ecd06ae994e502c14aa004d02a710a2c0293306ae82b720ed0b30bc0a784f3a506ec81bee1b067d1e51660a88cfd96ec1d38217640a04025901410096403040259404107fa01fe206af0196a4848de9029e122d532009730304db190e4c2c11d485cc2c1215430a054858c2c10a6c01def0a965280485d5028152c0001d484813e706ecc2af10029419869829b30bf1260a5d53b0307a9822b3065882b52002901946942f849429744eb0096211041ea46bf7280a6c42b02a610a2802a3f06aa802a5880106ef42b85fc6d04d41b7f0dc962804297d00a6320042a225fb7e00a6d056fe77506abc9f10f258a810094323049ec1a3f06aac9f5af96ec38829a4229078f41d41f7f (cond (Nat.blt j 33) 0x5bb9dd02a61ec7f96b04dba17b1ce814780fe8528055b50a818a90a0fd9d83550ca0147ed5e874a04021d0d410019370aea4cd0021d49817b70718829fd0a7b429ff1bc0abe429380a8ec021d4c41061942a74076b41d75753a92b041ef40a2d01cf607ad029ab1050a2b81fa8069f07e828621875662090019330ae94cc029fa7b40a7a829fc1b90a6e02a3806cfd5848942bf200b8430041862076a81d7207bc828b2073d14dd90a81532610b0428aa1f60a0f82e150e0100854250558001508081642910b0401b10a7a82be80a6c02aec0ada42a300b1dc28e50a3bc1a82bf60a9e02a6a0dc8738042c3b0076322041d71076c428ef0a3c42b690a3dc1db70768c2839076bc1a6d66985a973a054e4286a4ffa9b430a052b00210c981075c0010c404146d0d3f86d029bc064954dd950842410add918000ad8428eb663076ac1da30a18430afd029ec0a7a93fc19bd1ba075bdff6595042410a48829f50002594d410a3d818fe060c0076e66c01db58d4076c57801dad980076adc6f94b04076874076707ce800a48c032a594100292166100292056e002b2700b98560400ace4026194c101cf803f711410028f962e0028f800ca9350400a3d89a000a690032d8c41002b2d00a76370400acbc78c00a3c0032a44c1005a02aa50a3901aee0a2c0e0aba99add8d8a870affc2a3b428 0x4c0b0801c1eec8802b3d0a5f08a05b84c42dd9060113c0aa9018fd0649c19217341e200dc94504a941bb80a481fec187200c431504287d06ee47841ba50769c2aba1743b04216250ea0adfc006e88806c7b71fc0ace429780a9ac2c2a0b0a01a3c068b802195041082be70af9419790afd418f90648c6fc899cc01ba312c076941bb50aae05c8ffc6062e82c6c072e41cf13ae0a1a40068b01a3a06e80606a7b51fa0acdc29760a9a402e14901370062e020b1dc2aa20a9f819211bd22472e101ba10768c1bb30aad8ff45c00068a81f32129526410a0428fb001a28068d82c631ba22172b6b2060f41b7e075f849c1da006eb8b985b0183b73a0aacd39418f406ce8ea57f800657b01f50acc829711bd065bdfc02be10a9e8db1d1820689c8801ea76b1075dc1bad36a7b116b005065b82be036b0a9d580a0c881f40acbc3721d6010a9e1fb86ec18c2b300a5bc6b05c838149d9028117a7350a9fcd9d924c428107cbc3e81d331330a3940065a82bbc00b8522042a704c282d00b532004d94014c80815428c7b42b280770dc8658042ba80a7ec02a594810a7806cdb0aca029670a9a82c300aa91d075c5cca442c107fa81fe807fc01fec1f566272d062f819fc074981d32853a91b0428b907bdc1aa9076b42a2406aae1769ce81073a2993246c10b531080418bc4e500d85220616990e81)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x42be61e3010b59ddfcc2827071d51e4006580eb82fdbc9fdc19a40fb754804006c06fa828a806500ba954041b3f12c1be0abb01a7b621001a82b9fe4a064f14bc1be80a299e8c18c7dc196007df1706fa81bee068f043b50ba5208041973068f41b3f474061c8214c82010a4b06d400670ab7f61c193952c06f9428a306fac1a395fe005432604015084812390add829b577e06584182106eb5e1f2064ed990192d481be51e1181b5ac42929663102abe069b42dd50e01061a41970065e828aa6b40b8a5c643a0406c7bc6f828260620b0d8299fc48d82b730a6c8ed1fc86a41c14fc1be43b90a2d1bad3d002350adc829b10a57f0061660064a530b2b1de9694e687b86f41bbb0adc02ba02270a6d42ab40b0bc2a7a0a9a0ee4efdbb1c842bff0a1f428b37203ac67e6b3652910b04a06eb81baa7fa0ab842ab90a98c1ffa21ba44005431405da801508401067b819f26aa6ac002b6e0a6b4192543f754d93b050ed39829fd0a884fe819267e073a071801c24d7ec96a050fffb244241002c2d1a0067a41ae57640b43108057c4007fd4293376d526310a05db81f7c01ee418ba5f663d06b841ff300d1e10782280ad9429a40b6248cc1f38064c819300da9608047b9cc429b50aac1ab82dd90201009640107fb25024100865210402590841d8ec96a041fb7070bdec400ae146e46a01ba6 0x1069dc193e16c070b46a828fd13006df46a018b0064f47e800a32370ac9c19a006698197c0ee0b3e818eb077070a81c240a1b82a89f82bbb0a7e82bb9282aeb6c90b39c2b690acec7101ff45a40a2d8be96c50ad68c18e00a1f0292206db81b6a006432204af59a95ed6a5bc4182d768069a5bd4296d07785bed6941da1777874c53b041e3c0aca402340ac90197d104b02b380668c19790b3dc18e8070849ec2bb80a7dc2a7a0aba81c2300c9530044858a5ad0037255410f72b1077d41df70a29c2ba4063b429755a55b35647e1060a58881c7d5b2002b350addc293606b812d828a600c9534043d4007b0abfc197e00654250520ade8015081c122d065d819720e40b3c018e11fc0a02740aec429f00096533041ef96236a446d62907bbc1ab707ec5df4216042d062d51d11981c770608c0549310a042869b2552810ba640804007322707a0be060a49b82bab0a7a82aed06c7b300965230594a486c10b38c1ffc60196a065d0196e53d060d01f7a07ea81fe806fd828b43d1e8d62f24510293c654910b04af52e295324ac10668000659d4e81bf30a2c49a42ba60a795eb81971060c41bbd065ac2b7e6745b90a0e59cc80c03b14fe3b0065f80075843f899c2ba20aec88e429e70ae9029e343167b150ec282d47e0ba910804197e065f1abc02dd498106eedcc02a7454006a819e42af1) (cond (Nat.blt j 37) 0x10b4b04e41ea913706288b9c2c240a98c2ae6141819666602b3406ac4c990c9442c10789019710a6e99b9ce802e50b0882a610f10610adf81ea7382d2a0aeb100b5d87897d44dc2cfe0ad90580292d0a39c01d4c8014419b8075d0197a06e902cb07380ff065b9cf03f007c2b7c0b3f03bcb8c2ae20b4b910ac90210c42010087523041af50b5f850b39c2b2a0b84308050dd4828108196a001e7a076d81dfa0ab0a6c802bd0afe82a390abd81af506be44d929d509cd41e23077f419732e9001c84acc9d5028183a642a04197000ae42bf60a8d439550adc81e7b0096515041e7c009641104b882cfc0adf801d8c4810b59c6cd798bb9bc04a02cef126061c42ab50b1b828a4077f802a5cc810aae02aa60a6a43b0196b0085320043ec28fc0abd42af906ba019b2079e828b22c81612994e8174a653a04210c82010abe82d6c06bb51ec02b00afb42a2c5a1eda6519041b7f0da643804bb81da60a4b02af706b9800abc819ab2002990d410da653804ac818ff102af40abe01ae50a4bc0079c02b3b0754208051c18df299506410f7067b9ce990a81eda64190400b3802a81f860ba94180436a5060173a941a041dee16f0073102042ba8001e42948e48a03c0183b2a00aeed30b3f82b290ac94197e066a019a206ad01fae0c2b310683e75790acb41c2a074f9aa00194c9c10b3c1de42c21 0x10a7a81d647a37b30acac18ac0fb0a5e83b028b2060cc1ab8001dc2bb407af42d341270b3ec5ac18b62fb0acd02d320b0e02a770c1b2d3267b7079fc9a5946502c1066c02b7f339079e801250750aec81ebb3312f90b0d82a757330620b4f85ac2d320b3e45a418b407af418cc9060b1edda4277176d066bc19829390a5842b3a0acf8306cb419f707afc28f706d06a002b77168124074142c7a065b430b4f42bb116a7680a3f81eba079802cc1e62502b370acf42e994e01067e57fc29e7002baf07ae8bd82c330a9c82d3b0aef41841eb87c8062f85a08a5db81e3e07980739eac2e990e0100bd02c310a9c04801c02bad07ad9d07ae1e2ff0b4e42bbb7c6062f05902af30adcdc1a80acccd227006310305dac29ed2c4a843109051b4206c981e3007ae0916b67106cb82cf80acec197d07ab800b3c42cbd0acc82b200a4c42d21065ed9fc4b9e9800b4d42bb76c2ba907ac99009631104888bbc2c2a0b0e8b842a6f062b068c2b2e0b680287b1610b5e82c2c0a9ac2aee0b6a01ebb13200a7435042cf40b84318059d428f30a3bc19e106ab41824082cb90abf02cfd0bd002ba507ab82bb30087535041e2907ad4c5d4428166b6696000aca1195e464063980405f0ba02c250a9903d01902ba107aa9107ab122f3320722102d330aca41afc07ab827000630ae802d320aca01afb07ab42b26)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x428f2069f807c2e250073202058f02c6106fd0021d48410a4a42db90b932080419ab0b68428e60a5982c610063202040687802ce00a4b01efe07c802da10a1a028741ae0b4d02b7f0adb42d660ae9c293a0b1102d3007206dc801d4c8810a5fc1aad063c9fd5f07abc29250a8cc1bf31a637b0a78c29b70b954380448c1b60069e000b78970a4a42d7e1ab0b7a028e12320b6b429610b2802ab90aee82d250aef82b7a4b02890678c5b470074320042e50ca01301e233b5071ac1afb0a484292d0a4bc025cc8c1067f01a240fd8528061765ce810029af342a2d0a8ac1eef752961b042b793c1b3400297107bace0a0bc00b3f129c2b713829200b5d46882dbf0a2e02da40a4e02bb10da9438041aeb10297f07a9c800b5436042a2633b56e537610a04296d0a0aca002b3b0aec428fc0b5c45f82db50618c183c1c90a6e0282a0a2b949d84281081f2d002c710aaa82e484201062e5bd81cf3074841e31067dc29ff0a4841bf3001ea0432610b0429ff002b350b3ca15258ec1060d56ec36a5d6014af0a08800ae882cbb3230b1b82c3e2f50aa8c5cc18be12f07f0b5a02bea0aef02dae06e07b945d42db436e0a2bc2cb5241a2d068ac1a290da972804ba436a58e0166000d8732040361cd010b3ec2ba80ad902b3200b865604025cc8410a48c28ff00d97360429644730a39990691250e9 (cond (Nat.blt j 40) 0x10a3f0007f064f13fc28b90b6ac1981842bec06f06b00752130430b8bc29280b7d029a80b8b42c370b39c2b200b0842b82a7806f07d0a4881ca800a9735041d829770aa9c1e81a6d475062d99801b610a0cc00b3942afe07c0b4882c395320a3a97081939067ac29261120b7f0193a0b5d81ff470186d175062e02aa6001ec1cb90a9842ce40abf42ae90b0e828250b5d42c2427363d0b95218041ae406ae17077d02aae002def0b0801e42c360738540a8fc28e707fa42ce20abec2aff1ff064d81cd10b1f1294f0b5cc2c220aeb19b16905c82aa3382d2700d96330551c192a520101aee062914d00310c4c1065d819662b306edc1d50c201240652c31b0535304b63fb1a810c18a1002af8074f81d7007ab21f6996810a9e54b403718dc13a1f7196813805370b95428041aad0a0c400adfc1ab8075e1edc18fe074a13d01f24535067881bac0a0a00072a428b90a1e41ff507edc1abd0b6d82c2a0aee829a96b7075dc18fd064842bfa0748c207cf429ef0aee01b790019e07ea0a0981b3c001a41ca70b2c82aeb0c287707fcc02a595410b1d42db30a9a1ad01ee4075c01835002dbd061064902bee06700a96350428b407ed82caf0aba02aec1ec0b5802bef639184fc2a7007be01833075b802dd4901074b765bb0ec106ab01e7e520061c36bfb1a8106ae7b1948641002e5482014b9 0x403150d4106f982c2507ea81838075b82c6707de8196a7a7076901ca407b882ab0002ddc0a7841f82c700b4f42db10aff020abfc2b29073855062a01ce906bdc1af5060899e41d6b2790b0f800afa42bfb0b6c02d9b0b99c29600b8b029b40b7e41f41e0018c81410a6fc2e640b1c02d3b065c82bc1d560b0f02c3a075a500ab8439401d4c5810aab840700b7510805ff818a007e9c29f907cac1f250a3b41b270da9538041bf2062882ab25a617d0a8f01832075a02c61301964075f81db007af01902aaa002e600e10b988293b0b89c2ac8dc29b10afd96a02be40b6ac2cfa0accc2b3706bf41af106be4fe429630a69c83c1cfd0738c1eed0a9d429ab00dc631041af406e066fc0319514156b06cf403b10d41d95ec3b0765bb12c1077882bf9064f82a2ac6542190419be78006ba82aa40aef42bef0b6902d300b8fc1f7e0a7c01f2200531030428e306bf41aed0aaa42db50afd818790a18c2aa106ec41eb307ae41c81d750a8cd950c4241064e81d1d0a546c10739c2c3606d8c1d3f6b4002beb0b6816b018780c29ec1f30aa801ef66a9070f002dd4d0107ab41ae90a9f400b9532805fb828fb06b8c00afbc1be20a8805b41baa06b880127066d0283d06f840064f428050a6a819c1882c390b4982a705200aec428ba0b6b02bed07006c093dc28e6061c418b2062e4e901b3e)) (cond (Nat.blt j 42) 0x428f806bc01d2207ec82cb10b0e41fba06db029220120f50b5ec18fb063f41f6d0b0e819f80a8e4183c00f402cb1443d09f02d7a0b5f02c770b2cc1d680b7b002e995810717b8074941a3706488a00c6535042c79131076981b680b2b58e0183d0b4c41b2c06cd82b702c18f8063e5486582c10b3f02c3e0aba654b186c1a52c61b041b2b26d0a78c1c3700e64350769798ec1062b01e21075ec197f432960b0550a586c106b1a60e90051c3a82d700b1ac29a00b6e158c1a76a85c63b042d280ad9c1ff9eda96090418b9752960b040082ca30b39430e60aaa829e006b801a230ad900083941a3a066c429330748c29a50ad8c1979078f42d240a0fc1abf0b2901e390a1ac2cb606cecb802c6c0668c00e4142df40a2981bf80a0c02dbe0b1b440b2842932074b01a819a10a4526431a046f2a50c42410a4f01d7c06db019280020a3f43842df10a0b42c2607ed42c6a0b6ec2d670a08c18b2061f41bf50a9fc29bf0a7ac1feb0b8902ce0065f82847dc7b42ae707da4cc42c7c0b1a01d7570182c4400b4a42b620e00a70b1ec1942e710a7a8296a0b8d8a0a9d828ee0a2c0282c07ff81b3807fa02ced0065320042c2e0b9102deb0b0b01fb10ab0dcb429f3073e41cff063ac1b7bfec5109041ef007bc82ce9140077a41d0196f075cc1f7f0b1b000a2c81bea0064320042a3f0003194dc1 (cond (Nat.blt j 43) 0x5b075a028680b5fc2bb67540b6cbb698864131284036a590100a9626042b7b77e07eec2a35066f00372598143d06c98abc196185a943a041cf10a7d403a50d415ad26d0c2ce90a7f81f780b08418a811d6a592810628c2aad06afc058dfd347a0a8c01b2207880193d0a8d02b763f90b7982ebd0a6e82e3e3b53b6063f42aac5a45b007998463c754a63b059e82bfe754910b059e98f02afc002b731f2064f41abb06af01bbf061fd6ac2afb01244824c37b0bae4af02ebf0b6c02dae2b0074d829b200ba636045066c81938072dc1cbf0a0dc180192d0638c18f80b4c81f7d064e4193a0abfc2ce2064ec1aba07cd41f3306ef41cb90ba32080690b186c12a3063b01e3f0a7e418e4da4e63b041db257c640341d3130282d07fec2abf702c700adf55ec02a50dc106f80193b064d04842ab0074b028260b2ec02c214dd02eb8201ceb064c819ac0adac282b07fe51bc2abd682c6e0adedc981beb064e819331200aabc1d2b0a0942cba00a0badc72a60b6811b83718ca01073a42b69064c019aa002eb70b3acd0bad4400ca6330403298c410b5f0ab41b60075d018670050bac80214c90100875370429eb36c075e58f81864068801b390ad8c2b3f0768418fd4a16a4ca8107fc000f70b5f544c2cb44820b2d8419ae419b40b7942b3d06db42d360add50063ec1fef066fc04420add02d35 0x429fa07cf02ee607bf01e7a0b59c5a84b41faa62c0a8b1518c428106cbc0328c8c16bd0a3981e28854a32b045b002d50901070a81ee80a7a1d650828157f426310a0429260b3ec00732ef0b7bc2df1142c320b8cc2f200700a1f42db40afac2efa0a99c2a690aec41fa1067a42a650a98c2a730a7cc2eac85ba63a0419f3069bc18f306a941b38065e41e7207cd01974079801d200b1e42a240a8d04b43231065f01afb070981c320a8801ea4d94ec3b04d0ab942cb40a6842f08240164065e1ad419376b60a7a8006f0bbf01b02ca00b9f830b0b82e2f075dc1a02c760660693b8496b41d6d062f820aeac286f065a42b210b2c82bbf2c1d7b0708c197e065dc19360abcc1d6f0a1a42cfe001b8be02ea70b0b42efb06b0b1fc2e7d0098531041d750660b1d100a8bc4a070640673b6062e16ac28770b6b82be5067b84f41974079b41d2d18d9d50c1e2d065a819220b2c3990c82410029e107ddc1f6b065b42b3913d0b2b8297b0b6326410a07fb104241001a1f0623b10bbbc2ef5067a4196f074a029e62f20ba84b0a8a848c02e4c9012f000c96360418b50759169018c1d700b89a1650ca81075c616a50a81104e0196c008542405aa0192a00542130429380a1a01ea64ad13100880196b06ba81bf5064f4193b0b58bf98c82410acb8ad250b186c106fbc079560e9c2ee30bb942eeb))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x42d670b1d524790b38419f2065e9cb152dd8a81631079941b22141a3606cf819780c296d072fc01950cc1067842a264ae06ed82bb407a98283c001931064c81c670096423042a6001ee0182e0aed418ab071942b7300a942504dc0a9c2968064bc00af63b06c982d600b1b8b4720b9bc2f3c0ac1918c1b82d6c06d68e060cc1a300bdb5cfc50aebc2067ac192e078fc29670a0f4f002b9bdc2e2806e901bae00b76430418a757643e060a9c882bf706e9cd8a9b250a810680a4c800ab077dc2a9ac419e70a28419ba06eac2bf9064fc1cc00aa63606c842d3b0b1a4fcc646d0b5d418266760065421042e23069f0297743a101df50a8067942f2806dfc1ba30a7f699724ac1081a35077d82caf002f346e2063a01aa40aedc1be572000cbc2a68062c82cb1062cc1b7c06e80183606ba0c8400a55c2cec0bba8026148410b18c2e640b5bc28ae0b7942bfc0b8882e203200a5a803298dc10b2b110b4d98bc193d0699428e90acfc4d01de1066942a65282bb10afbdf1802d95041066c42d90ca016610a4cc2d2819ff430b2a01f2f060c81bb706efc1ef1da6ec3b042baa001875068b019660a3b4012f0bcf02b7e56c0ace81c320ad8020a4c01a7333e0b59dbd01eec070982ba83800b9fc2d240719d0858c2c112f0b94218042ba507bb4007a0a6f82d650a5802ca3067ec1abf069dc1e3a (cond (Nat.blt j 46) 0x10aa9c8f8c802d82d7c0aac42cb40b70b506dcc2b61003a82ca90664ad0baa82f770e70bde42dad0a3d02e2b0b1899d90cdc281e360e906ac81a260aaa01be006fa81d640759802d950812a8201a6a06cb81ae606dc801d4c901075802caf081cf2072e81c68067d53ac2917d82be25b95f907b881be23f533f0aca800e76730b2990c01bbd06f9c606cb14ac28f10b8a02c3f0aa9403658d41072c01d3c06cf42d774a94773ea06f82dfb25a810c03698d4173d0aa818a419e6065d4193c0ac002aa30b2881ca907af5f9c193c5b47ef06cbc19e50aead0d02ad3981b225f107b002bf60a2e02bf2065d9cec1cec0aa072a02c307e606cb800e14d9b41b380b5c82ca0752902ea10b6b0da8c06edc1be1062ed6a81aaf09ca8183e0b0ac2beb0b8ec1ab437607d4b5067b81bbb073ac1f8cedcd82be772b061d5cb01ca700381c2c1be000da935042a770bdb02f02c7e523069fd68d6a01bb50aa84da1166b06cd82d704a20b9fc28e90b8802c37069801b2406af0019484016e807e981ca80ba882dab0b39402e150810bdd02ee506706d981963764191b8f841bb706ac01aff659320a05964c42810aee4187c6b407ad56e769bb12c106abc03fb11410689000b806ee16841ce2072a81c3806794cf01e68074065c42afc06db82afa62b074e8cbc2bb206aac1bb2965c41b0400b6219881b2d 0x41ec29730b48000f84f00b6ac6a42aba078d82bb40b9d02cbb0b78c29be0a49029340a5a829b8081bad0b1902dbf0b407d881ec2c220a31ab07a070e82cff062a429ba001eb707ce42daa0a8ec1bad0b1cc1e3506cf01af40a9dc1fb90bd8c1ef70b3f879c6a81aa40a09daa41ba00a20afd418bd072ac5f82c710aa941cb700ea9650420b4e41aeb16106ccc05740a69c1d670b5f02e508201ea64209041af4072e469c00f2113a82e6e0b2d42e390b9c82f7f0ef0a3f02e330b1a82f790abc82ae80a9c81e3a0c1a7306bbc1eb6067e41ef207ed01da4076e02cf90aad82069a02ae40ab881b2506ed81bb80b1b81daa07b806982ab80a30aa902da32b1067f01e2c06dec1cb2072984ec2aa013d07c902d350a20ad982b800a7ac1df3076c42f220b6881b7f06d9c1ba006ea02bbf06da800ade02c2e0a3a81df20b68400ef0bdf03b02cae0a106b533182af30abc42c2d07fa41a650aafc1a290a1bc1a7006bb02aa50aac419f6201d3d074ec1d75075f41dbd078f42cb64f20b3d81cf911ab0197e0c2d6206f9c18ff0b1d42aa9d8eca6a04006ec41da50abac2ae3065b81db3067bdbc4ae019397e10aacc2cb60b90b706dd42b63003b03a42cab5300a1b01a260aab819f3075e93bc1cf60a1f1fd01bb0076902aea06f881be6202ae2065b42bb4076c819ee064e0025040c1630420)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x49f40129442ee911f074cd0f839dda830bc84227c7b0370279074d42d620bdb02b6137c126065d4cf81bb10adfc0077b89d82b6837b52d065d001273c2dba6b306df82db8382d6e0b3982f6c0bb9d1c10cc29214a506c16230aab81ea61d3a430a9c93fc2a6806bb81a6206ff01c2606b994a41976125074c01eaa852910b051d818324b606dc42e224a506ffdfb82ae5064c818294297ac073adea41af836c6e763e005302db72c2ce30c1c244e4069801e700ab9820b4bc19300048c42c2db6282ce2081c23068fc1eb3079bc2ae53fd0bb8d8802c230b5a82f680a00aaac1c3b0c963c0b00a30668829b900488a0bb897fd0b81ae2065c81e6e42d06ee00121242db4202ce0082fc18a52e1070841cb50b6881a3d06f07ac429b90a9cc4d40120202db31c2d670bd941f42aa86ac0b2fea148424106d902ebf5fc0aaa42e7d0b9ec1ae10a98c6c02a7f00a9657041c36070d02ae00aff92a8192b2ed0a606ed02dd482017620a5ac1ead0aaa559419e43f70b7a8af42072c42aab0a9bc2a44c42a829af0b690000b6546058d01ec2a029ad0b68800fa0a5b13c81af80a8f82ee206ab82d77003e429230b8e82c710be982de42c29b90a5ac29354f10b9d429bf0b2f080b6b01abb0aed46a81e370aaec2069e81bae0b1942de00b506d941f6307c0a6ac2c230b6806b01f81c3b061d4193a 0x41d7a0b5b42da70abc8a80016506d154f42d244710b5d82f747c2066d419b15d6a58005901b0453c0b48c1987071914902d6f965420905c94010c80c13320058446c2b350bde82fe60bfa01a42aeb0baf42aa50ab8500b6b02d245a90be48e95e982ae90096527042c30071d81b7a0b5ec2bbc08e8c19a107ba82d67069a56ac1a270a8d801fa5770ac841def004f980acc82f770bf8c1982ae83be0fc1e8282da70b3fc2ecf642ae61a31c2aa20b0b88c802594c012635370c21f80abfc1deb5622250a49c2d760a9b46c800c8b82d7f004ec2cfc0f7069a82aad073bc00a9a802a591410f00b0d40138101802da10b50ab801c6e0b3e530f6494c08c01c38061bd3e02cf70acd81a720b5d51902afa0ade0f9c1de673e065e54f5d76a4e810668c2cfc0b0841a39322321082a69075843b82c330019e50748819aa0699401350f30b6f8f0bee9d008521304352c0b5ec2cf306ab42ef44601018b823e3c19a40b5ac2d21070a81af453700a963005cac1d3d065fc19e206eec2ba9004c9a0bab81a2e0b3d43004c4b0ac9c29370ef64bc42ef106cbd0f57d9dca14a586c12c2d61066801a2c5330bcfcc062d01d3a0b8b5fe48072882d6910197c832910b055cc0214c981004b550bbb480634620aadc1bb50adf42ba30b5b82abd102b6336f0b8530804dcd4dd08281004a849d4bccfc1df0) (cond (Nat.blt j 50) 0x514944ce35524a0b78029391a420506fcc2a370768c2fa5070a840b9e82e38007630204296c0a6801c350b1802b260b1d86d01b220b6a42e295ee842961b041c2e0101a435324b48e0b6f429361a114206fc02a34076802e290b6ac1e22077a81ea60adc02b3a0ab902c3e06cc41fee06cc02e6b070b41c3900c44a4900043205050c9d82c10b7881cfd075f42c610aabc1ebb0a4f42e3200a20224730e06da02b7c0adc86b81ea20b68c2e312740a4f01c280aab82934075f02de10030b5880082d770030bbe400c2eed009573009071a80201c6b0070a6c801829e70050a8d00102a6d0030afe80082ea80020b398017106b507455a42d6806ac819bc0acccd081c71531077fc2dae0aec55d80170301e1d415a02e270bfa090b4bd306a0abe818787bc7b5202b6a070f075a8078a830b5dddddd52a4ac10acd42d38005b81d8e5660b6d402a14841eda52190480d6901e3c0b4ac2f2c478066f01a0198f0085421042d6206ab019b60acb42af707ae41bde9c1c7b0addc016a0720abd0a5620b4a4d5c2e210bf883061c9ed843ae0bca91d819ba0660b6c42faf0e70abc82d610bd902bb80afa02be62a30b5c41d7c0abd82dab2a4005a41c42af3255842d283160b8802fe100982110418707b400b854404eac2f27473066dc18c2e640c2d3e00a96320418e60b5f4ab89fc182f0af902be6 0x400c20b9dc00d20a9bc00c6a9806ea000d7073d40082f700069d0))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 11 13 14 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930, v2765]
      cases h 7 8 10 <;> cases h 10 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2765]
      cases h 10 12 13 <;> decide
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
