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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,true)],[(3038,true)],[(3567,true)],[(1930,false),(2765,false)],[(1930,false)],[(2765,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10038c800edca50400e11803b728c1002fc0372a54100000017c100edc8704010036a60010000000fc100ca9800400a00e600ba8710400b300dca650400b100dca630400e300ba9660400e100ba9630400bf00ba96104024036a184100d0bb00b976504007c00c876504007a00c876304007806c00a876504007606a00a876304007406b009876504007206900987630400aa00b87560400a800b87540400a600b87520407802a1d54101c00a8753040740261d4c10028402e59581001fc02e59501001f402e59481002f002dd9501002e802dd9481002e0025d9401002d8021d940101f00dca4504006e00b874604006c00b874404006a00b874204000000df0402a1d14100000007c1009874304006500b964604006300b964404006100b9642040000000f04021d9141001f401d95181001ec01d95101001e401d950810000003bc100dca350404002e1cd0101100b96360403c02e58d01001b801d94d81001b001d94d01001a801d94c8100400b8724040000009f0402e1c8810000001bc100b962204006000765260407801d9488101c00765120407c030c84c101d00a32130406c024c84c101900732130405c01cc844101500632130404c018c844101100532150403c014c84c100d00432150402c010c84c10090043211040000002f0401d940810040032105040000008f0400c840c1 0x10fed87804022812d0feb87804022612f0edb87804022412c0dcb8780400c4a80372d881004a44983fb6da0100884498372e5a0100312400dcb520401231200fedb580400fe0fed85804012f0ca985804012d0ba98580400f70feb7580401f00fb87580400c3d80372d081003d43c83fb6d201003c03fb612010048432a61201003fc2ea61201007903ee1d201003a03fb59201003943fad5201006f82e1d5201006fc2e595201007f82dd952010030e000dcb320400bf0bc0fedb380400ed0ca98380400eb0ba98380400f90b975380401ae0b875380401af0b965380401ee0b765380401a80b874380401a90b964380401e807654380400bb0ca98280400a60fed6280400a30feb5280400e50b9752804017a0b8752804017b0b965280401ba0b765280400bd0b974280401720b874280401730b964280401b207654280400a70ba73280400b30b973280401680b873280401690b963280401a807653280401620b875180401630b9651804013e0b8741804013f0b9641804013a0b8731804013b0b9631804017a07653180401340b872180401350b96218040174076521804012e0b875080401700b7650804012a0b8740804012b0b9630804016a07653080401240b872080401250b962080401200b8710804016207651080401400002fc100fedb404000000af04c00edcb50401403fb2941) (cond (Nat.blt j 3) 0x100e945872d4c864100e8fa54c864100e86a54c864100dfe614c864100df65d4c864100dee1d4c864100de7994c864100dde994c864100dd6594c864100dcff90c864100dc44ef2d0c864100dbfa90c864100db7a50c864100daea50c864100da6610c864100d9e5d0c864100d97990c864100d8e990c864100d86590c864100cff950c864100cf6950c864100cee550c864100ce5950c864100af488bb72a424100aec883b7298241007fbb7258241007d7b6a58241008efaa5d824100acc7e3b7294241007dbb7254241007b7b699424100ab47cbb729024100a889e661d9024100aa47bbb728c241007b3b724c2410078fb6a4c241007a3b71cc241009e09be61d8c24100793b71c8241009ae61d08241009ec783b7284241006fbb7184241009b898aa1d84241009b098e61d84241007de61904241006dbb708424100ba7f8c8424100b9fe8c8424100b97a8c8424100b8f28c8424100b87e4c8424100affa4c8424100af6a4c8424100aee60c8424100ae69cc8424100ade5cc8424100ad798c8424100ace98c8424100ac658c8424100abf94c8424100ab694c8424100aae54c8424100aa594c8424100a9f90c8424100a9690c8424100a8e50c8424100a8590c84241009fd50c84241004e83fb66201005ac3faa6201005a43f6a620100313600dcb720401351320fedb78040130 (cond (Nat.blt j 4) 0x100dfbb725524100df3b7195241010d4debb72a4e4100de3b725ce4100ddbb721ce41010bcdd3b7298e4100dcbb7258e4100da7b6a58e4100dbbb7218e4100eb7b65d8e4100eafaa5d8e4100fe8fc7a61d8e4101084d9bb7294e4100d93b7254e4100d8bb7194e4100ce7b6994e4100fe4cfbb7290e4100cf3b7250e4100ccfb6a50e4100ce3b7190e4100fa0efe61d90e4100ef661d50e4100fb4ccbb72a4a4100faccc3b7298a4100c9fb6a54a4100f9ccb3b7290a4100ef0ece61d90a4100ec661d50a4100d9661950a4100efcc93b72a464100ef4c8bb729864100c83b725864100bdfb6a5864100cf7aa5d864100ed4bebb729464100be3b725464100bdbb719464100ebcbd3b729064100e90dee61d9064100de661d5064100ea4bbbb728c64100bb3b724c64100b8fb6a4c64100b87b69cc64100b9bb718c64100dd8db661d8c64100dae61d4c64100b83b710c64100d9e61d0c64100ddcaf3b728864100aebb724864100ac7b6a4864100abfb698864100d98cf661d8864100cee61d4864100ce661d0864100bb66190864100f84ab3b70c864100efffa8c864100ef4d8f728c864100eeffa4c864100ee7b64c864100edfaa4c864100ed6a5cc864100eccc9e61cc864100ec7f98c864100ebc5972d8c864100eb7a98c864100eafa58c864100ea6a58c864100e9ff94c8641 0x1014d61ca986c10178a4ca986c1017820ca986c1016f9cca986c1016f14ca986c1016e90ca986c1014a61ca946c1016d98ca946c1016d10ca946c10148e1ca906c1016c18ca906c1016b94ca906c1014a53f61da8c6c1013ee1ca8c6c1012ba18a8c6c10169a4ca8c6c1013d61ca886c10168a4ca886c1013d21ce586c1013ca1ca586c1015f20ca586c1015e9cca586c1013b21ca546c1015d98ca506c1011fa1924c6c10139a1ca4c6c1011ea18a4c6c1015b94c9d86c1015b10c9d86c10159509d946810158d5a0c9d9468101598c9d9068101590c9d50681015890c9946c1015814c9906c1012ed2be1daa42c1012b61cea42c1014e8c86a42c1012a61d2982c1014d8c86982c1014d0c86942c1014c8c86902c1014c0c86842c1011fe1e884281014b0c86582c1014a8c86542c1010ca18a4c2c101498c85d82c1013fcc9d94281013f485d9428101480c85942c1013f8c85902c1013f0c85502c1013e8c85042c1011f8f8fb72a5a4100ff91f0f87b729da4101080effb725da4100ff8edbb6a5da41011b4eefb721da410022720023ba011a50f4ec3b6a1da410023b9011990e91bf72a1da41011b4ecbb72a564100ec3b721d641011a4ebbb729964100eb3b725964101194eabb72a52410118cea3b729924100e9bb725924100df7b6a5924100f8faa5d9241010ece83b7295241))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x6d530cac101392d32a4a810088d2d2d729ca81008861729ca81012fad325ca81012bad721ca81012ead321ca81012aad7298a81012dad3298a810129ad7258a81012cad3258a81011c2df218a8101282d7218a81012b2d3218a81012aad3254a81012a2d3214a810129ad3194a8101192df290a81011d2d7290a8101182df250a81011c2d7250a81011bad7210a81010eadf1d0a81011aad71d0a81011a2d7190a81010d2df28ca8101192d728ca810118ad724ca81011bad324ca81010fad720ca81010f2d710ca81017ed7be1daa4ac1017b61d6a4ac1017ae1d2a4ac1017a61d698ac10179e1d298ac1017c57961da8cac10178e1d68cac1017861d28cac1016fe1ea54a81016f61e994a81016ee1ea4ca81016e61e98ca81016de1e94ca81016d61e90ca81016da1d658ac1016d21d254ac1016ed6ca1da4cac1016c21d64cac1016ba1d24cac10158a1924cac1016aa1e550a81016a21e54ca810169a1e50ca81018ad0dd94a81016ae1db286c100edadcb286c100f9ad4b286c1018a14cb286c101898cae98681016855d61daa46c1015ce1d6a46c10149a196a46c1015be1d2a46c10148a192a46c1015ae1cea46c1013fa18ea46c10159e1caa46c1013ea18aa46c1017c9ccaa46c1017c18caa46c1017b94caa46c1017b10caa46c1014ee1d6986c1014e61d2986c1014de1ce986c1 0x405bcb76ca3b0407ad876ca3b0405e2b85ca3b0405e2b65ca3b0405e0b64ca3b0405e4b54ca3b0405b0b7ca93a0405e0b5ca93a0405ecb4ca93a0403385eab4ca83a0403295bab5ca73a04032785ca73a0403255e4b4ca73a04032384ca73a04032154ca73a0405b0b5ca63a0405bcb4ca63a0405acb5c963a0405b8b4c963a0405a0b8ca53a040574b7ca53a0405b2b4ca53a040570b7c953a0405aeb4c953a0405acb4c853a0405aab4c653a040568b7ca43a040578b5ca43a040564b7c943a040574b5c943a040733727876a93b040725875a93b0406b8865a93b040721874a93b0406b4864a93b0406fd875a63b0406fb874a63b0407256f9876a43b0406f787a963a0406f587a953a0406f387a653a0406f187a943a0406ef87a643a0406ed87a543a0406ee875963b0406ec874963b0406ea874953b0406f16e8876943b0406e6875943b0406e4879543a0402a1d96e32b04052ab54dc2b040528b5d972a040534b4d972a0406eccad962a0404f0b7d962a040520b5d962a04052cb4d962a0404eab7d862a040528b4d862a0404e6b7d952a040524b4d952a040522b4d652a0404e0b7d942a0404f0b5d942a0404eeb5d842a0404bab7d642a0404eab5d642a0404b4b76ca2b0406a5876ca2b0404b0b75ca2b0404aeb74ca2b0404beb54ca2b0404b6b65c92b0404b4b65c32b0404b8) (cond (Nat.blt j 8) 0x100182fdc5e64b040063a0182ddcae54b0406f0b8ea64a0406eab7dc94a0406fab5dc94a0406f8b5dc84a0406f6b5d974a0406f4b5d874a0406e0b7d964a0406f0b5d964a0406bcb7d864a0406ecb5d864a0406b8b7dc54a0406b6b7d954a0406b4b7d654a0406bab86ca4b0406aeb76ca4b040061fe1db292c101aaadd7292c100187b876c94b0406a6b7ca94a0406b6b5ca94a0404236b4b5ca74a04042185ca74a0406b0b5c874a04067cb7ca64a0406acb5ca64a0406a2b8c964a040676b7c964a0406a6b5c964a040672b7c864a0406a2b5c864a040678b8ca54a04066cb7ca54a04066ab7c954a040668b7c854a040061d9d6e59281001837060ae1daa52c1001829875a94b0407bc865a94b040060961d6992c100182387a964a040060861ea5528101ffe1e995281001820875964b040060c372bf8ec101dcf727a8ec100ee765ba8ec100edf657a8ec100ed7653a8ec100182676bdcae93b04006091da772b98ec101d836a798ec101d9772398ec100eaf65f98ec101d8771798ec100e9f65798ec101fe1cf772b94ec101cef72794ec100e8765b94ec100dff65394ec101fc1cd772b90ec101ccf72790ec100de765b90ec100ddf65790ec1017baddb64ec1017fad765ce81018aad365ce81017a2df658e81017e2d7658e8101892d3658e810178adf654e81017a2e1b28ec1 (cond (Nat.blt j 9) 0x42e1082010fda7480453dadba58c424100763200509cc4281062a5984056b064d9cb02ea5d201742960b04056e0658419a562300a76130418684ed0b8432805a5af0fda84805ef82e10860184a932a061298ca81067e5aa599e12a58e8172253b5273390b42108040066db72bfa6c10018fe063e773aa62810019b2dcafe6b040064cb69ff9ac10018e5b8fed6a0400638edffb5a810018efdc9ea6b040064b94d765fa9ac100197dd87ea6b0400669018e9dcae96b0400639f723a5ac10018e5dc7e96b0400648018bcda7e96b040065cf61fa5ac1001971c87e96b040065bc1963a87e96b0407a2b8dc96a04077ab7dc96a040778b7da96a0400659e1f6a5a8101dd2df721a8101deae32a5a8101dbadf2a5a8100193f87ca96a0400659b72bf96c10018a9dc9ea5b0404efd96ea5b0400658018a5dcae95b040064f818a3dcae65b04006287723996c100187fdcea85a040061f773a5968101d8ae372568101ceadf72568101ce2df72168101cdadf65968101cf2e1b296c101ceae32a568101cbadf2a568101cdae329968101caadf29968101ccae325968101c9adf25968101c92df2196810018e987a965a040063f372bf92c100183fdc9ea4b0404a5d96ea4b0404a3d95ea4b040063d01839dcae94b040060df723a52c10018f0060d772b992c100182cda9e64b040060c771f992c1 0x13c2e19520108cf4196203a54c82414ff13387ca53a040280321c8810ee4f4424067001d8842010b76fd3fc0032a582010ca96280432a596011221200fe0096301043f721e010648c2dd882010b76218042e18c201652931b056d98864c2c163a6cfe400618d7a98cd7fce00a9636058b002a58c417236bb23e7bb066d5a9d88432a5d20106990192a00b9324042e4c420106088e068b82e4842016e93bc0a5742961b0418fa32b110c64c2c17002a50d0116b002dd0c6010b94318046d198405e3066d8186a5f200a7643043f6a0e016764ed0af5ea6247780668018345bb00fda840419418f14e45741fe5fb00cb6510419e47180669819a477a6785f25b30ba6438052902ea5ce010ba9328042ea5d60157b2a32a100b7326054b002d4c9810b721080418f30b52108052fe1f2a4e814bc752961b0419340fd8728043b21ca010b731080418bb00742000419661f1d87e65b0761f992c1e65420907990c42410b95428042dd50a0107543180655298ec10f100bb878819fb0638c2e0c8201327410a054b3a59042410169019772418b52e062b2c1c96cd79c3f6a0a017f65ea6e41bd4509c18be0688818f22f1e96430907a590c641217430a041d0c42010b8210804b82a631a04057c065bd6fc029d8cc162200a7623058bce06841fb4fc019b1061d53e8f3610a986c1427631a05d0a986c1)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4187d72a610a0470fdc7580418a1752c61b05d0b186c1066bc19b72ba1fa2e4062063019eceec1e819e207b1ad6aa3ed6b23f172a0c76328041edef41f02a55f16545d83f71d2010fdc728040329d0810a36e20a000fdc840419bf3ba00a653105bc0e1930a30794f107a064f83f61d2010658e1f6996814ed241b81ed94aa46c106474c652a05bc006a72ac4cee0182f3b0063066aceda1f29928187ca54a0590aa46c1542a91b0419ab403e0180251100aa61f29968141952a4ec101fc55c87c21f290e810018f10ca632804032e98413a4063066ac1905d99ecee8a819cd3065fc1d0842013a92a72a900e964507a59086417ea0764208042e990a0107643280590ea46c13a50e90b86428043cc6065ec427a1ba075432807a5950e4100196c063d949d8c681282b1b852880006542107a5508241009542504025948813c037244197948591984e91b85fc54b9491dd401d0c9814ad00743130418f93ae3f71a81256ec389d0aa46c16f9631a90b048ac3982d0c42010b5420804d85509d86c1063e4db06a109d4c681e965319040184e5ad8b0ec3018f64a11a507521080403a59541e96521905ddd0f8196d6a300d8c2dd8ca01065a402a58d411336b047d066918c0dcc1d8c8201763007632604e5210b86328053f02c4150842010e2547632a050c018eb0075402059b85e7a5950241 0x4025940c1069ddbc80009653106a594c241778217530a061f254a81069c80a965209065968cac10075202041928064901a7e965ca3b061f24ca811fbdc9fa3b04006bc9bf8183c06d881a2c0076422040190c84100976370419f30097431043721d20106cb4d42c0ec00a94350401d8c8810eb0e917d1fc068bc6ade9dbe50f03cc1a33143bc19b9268fe96539046bc3f72120154032a1081063f86a400ea1418fd2e474a932a0403419b3424060bc3a43721d6010c19fe2e51760b5421804006ad8a6f8770539060b05e41a2643700e9635041ae700b975605df16c419be6670b9532804be9af0ff9090c8801d50c4107c061982802d50ca01424165fe9643904bac685cb8037219410bd0818f1165566068cc00b30a107901dd5d9d4c01823170067f56d019a73f80bd065d419eb06af5ad96dbfa58c64116e0ba17d06eacc0a974b7b26f085c632a050b946bc08ff0be85885800067c0adc5b82ac06e15b06ff00c8733043f720a0140032a088140900c872105906ce41a39062a44f401cc800182ca91a05bd5af5ab1080ff82ddfe419f751bece13c165101ab3067842e148201527310a0403ed22907531080428c015bc21f2a468172ca91a041a3400721020406b26a500ca72205bbc3f72160100ca85204f883ddac5a80fd0fc9fb48069add85bbdad41f14c21698ca81068a821484201) (cond (Nat.blt j 13) 0x1dc8f96b0423be1654ea0032190a013b09642109042f800b76308046d12f46dc02a4c0c100c006530304a081af7255c81ba90259484241071215430a054864c2c106ab4aa1f06e23e06ad42ad0854c2c100a5425058a82dd086013a7001aef34e07d06e9cb90182527c000298c0c1066cc1ab77bd06e841aa5069854858c2c128b2e92e53657be3502b73e57290a810019fc06de0032ea44106ce4a821f2a5681481b7e06df01aa0069b01a3c00ba6560419b70ba5328042b002a54dc100a75370419a0066918841aac2c1ae025ed019aa0fe06ab8c0b75218042e5486012b13f53b5066d0197695a432a059528cac151f9819366a1f290a81421a30b041d508601002e98ca016c197f063fced9bf8f008a652109043cc18fd7a9953a60b052941880070b07965a73b04fea9653904a065d41971066cc1a7d5f24ea548424106ad001d4848106106abffa8c82410633a3010070a01abb069f4014c4041065f0197aa96510904ed9b801a7713d063ec029940c16f372587ca32a041aa901cec3f726201965a63b042e659690ec1965a93b05e99eb8197c065921d7292c15e40f0a9654390419fc23149606a9818fc214868c2c16fc87ca52a041aa00002a594c173887ca63a041967069ac42487a1875ca3b04b063d81a7c965a30b05bd8006fd41a78069aaa54c42410659e1f254e813a5063a8d (cond (Nat.blt j 14) 0x17e57e300a96050402a5404106781fb402a580c1066dc1aad854962b04906bd81a6200a653504da0da82e14ca010b7532806172a4e815330dc8548041abf2b8754962b048fc19b600a973505ef81b310002a58dc10e80e2a96542907aa59424100a6537042d81af22b100a5435041a3f0fd3fc52e0b743280406cbe01a2b1e5001b2c06690182c7a1525107aba5950a410a20065425041ab22bb06c66733907e001be30f5068841b277f9538068d4187163a060a5551342006bd401d948010096525044121e9621090419f60076212059a81b37001be2065f1ddc1af0521730b042e1486010f906ae81caf7f23f7531068b85fa590c4241060853e9dd9ee0ac8af02dd2066b58a21728ca810aa06ba0037214810fec858041b30069b01b6e4cadffa98c241142d50c601b5ea64a04dd190ea42c14f923e00197176a7f90f64a04f80f106bb5085d82c1008c05d85dc5a0aa0c98006ec0025951414ee276ea965490420e0067c819ec1ac101af22bf22d7e45233ed06880ca45cca9c5d000ca9638053ec196a06bc1d8ddec07b04ea06bc43846a41aef2bc7e13e63e85200e7067f4a905b4a4f2001ba6068d01a7806bd18ac029d8dc1067941aed067ac1aef071f0028c414160a00cb76104ae1fb5ef53993f085d8c2811aa067e01afe631066f019ba0e63fb00f963504a81d728c6810741260e1 0x1063cea50c4241101d90c601073891811901ba5129526431a040061d0186a066964a53b07b6590e410631418e506acd7e81a3d0668c1bb300ca327043b83bc000a96430418a020186506106a81bfc1c3606c801c6c06de869429c522a964ca3b041a394d8868c2c1461f298a8106ef40068d018ee4371c8068c82a650e902c10640002a5914106dd41bad0629c1af7069e4372596010ec965804ee0ed8d06ee462292be141a2f063a5485902c1216430a042883ddeec9430905bbd0cc5e406f200964250401d9080106dcc7ed1085d9bc818e50f30e2021f258a8106ebc85d902812e0964a30b061d328ec10689806ea665a90ca8126807400652110418b342206ea43adbd1ba818b516e87c942a044f6a508424147c0764218041a3e964a32b0406e307e123181fc182506a98bcc1b74120062b81a7c965ca4b04206d849841ad1007bcffdb841cfb3fb3311eca964309042c81ba50e31330696e20f43c5991d81ac4d81ba10159c188d06d98306dc01b2806086a5950241001ab42c2e81bf2565060683a1ff419f635fbd0067988941abc069c9237937b4c2e150a014d4854963b0559460dc8528045809dc1b677b20c1a777fe06ca6a5904241001ab7859432a045904d4fec0060a8037261012e506783aa59024106c8d0a01a71161001aaa53b582c01be8402f81cbca9621090432a4ca01))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41aed06bd5dd0325086011fa4b74e7ea94209042bc8590828127a2f04ab01d524cac12bc327064b80062d02c01aef770632171ea963090459c0062c86201d7f712f9380588261ce85a07a40072881b6c062c42b41aec147075f9b4bf1f260391dac1cb806f981ba20e10b85418043c99547621a041af60b82b685c962a041aab0f61620018ad0a906ba00254c8c106bec1baf0a417b06edc78c1b2562e583a12e0000421030418aa0a606b941bf5381beb0a206e4260bb32c092d070018a90a506b9130ab0094323041afb06be58b18b94e07a06e01c231260c1bf187c963a0418a106fb81a7a060e40072a46ee58e902c106b981a7606fb09840071d41b6d98421090437210a01075e01be106ead3b90858c2c106be07841a7e36287c964a0613258e8106ef2a58c4241333019508424112a06dbc69000618c1a7e06ac0187b07706ad81c6c06cd81d6f1bc12b854932b05ce02b46c44c1d915881ca106dec1b6b06090a842aaa58c824185c963a040061dc1cc1ab2075ac6641bc1cf1073bc1bb806da08f04b4fea96439046b403721c8106b801af273306be81be017d12306b12573506c43d46516300ed86507597a8ec100187206e06ab5cb0307b0642ab063dd19a5b290a81236381a66066b04cc1a019c04c187006c06aac1c63075981bed680190c80113428495cac3721ca01722734 0x1066c85074d819c1bec1b17b7088c81c667b906d906ad6952fc05418fa0f62a8065df2594c2412280054303041d7406bb41a33068bc5fc680014f841de40a1073a01bb2063dc3cc1b3207e12a336065981b3e7b1070b81bea0d3bd58cbf81cfc23706bd16fc1a06ac1aec06913f0b585ca62a0400cefc1de207f063d43c4cd0196406cc01be61ab22c7b31a54b900b7544055991b01b271b40019213818f30ef06cb81ce40739803aa59411c1c3b1b70658ce5018019610f806cec1b63070f41f06f41d61070c41c2906f941c86982e5086010c8e08cba9950e416d1a01be11ad7ac0018fd1e40eb581b224ed4aba94e32b065328ca8106bf14ec0063b003b2a4011839c1b26072f01ba6ec96329041b2d0639018e20f1123074e41bf3073f41c2106fb41b6106ce42e50ca0122ea94e63b06a5798ec14e543b43922e0f80e7503981bb84cce41ab01818b9070b0054ec0306cd41b2f06fa6a5b94ec10fe070b818bd0133ae072d41c2f1af06fed1803d5106ed44070b41b27062f83ac1bed4f206cec8add5258ec133506ab2a5f98ec1062d01c270018ef40eac1c2c1ac06fe10f43c8e06ec90ec1db7063842f7aa4c42410e606bedde81cb106dec1b27a96e43b04d06cc05cc49c38c02a50c41065940250c4c10658880dd06ff02801a3aa50c2410710a34b02f50018bb0b728e9403aa4d41) (cond (Nat.blt j 18) 0x41935072a81ba613b075d8aa179c5cc021d4d814b41f83e62795306e217e0217298e814b617000f072a0193706e901d30070f002618c4106c06eec1d31070c42e995201233065c81b2cfea65090402194c01140064e84d81b75280258c9810674230e312306ec8019508c10718c0078b47072f8018c404106cfc1c7f06dec191080193606eb402990d414ed53b3f617184da63a05ad01bf926b42c1ea00d8754041c340d853280418bc00809cb5af41dea06cf8006b0668474ec064c04b0dbc197f538078982cde3fa06eb41b6b071c44a040ba075fc1c6f353d8180029909415a106d8803fa8d4106206cf41b236b80ec072ac006dd01c6418192d12936c065f1b3f706806da02981ba006df9ac475bb5bf06bf91ec18f30a913e96ca32a046a9ac81ca90729c9b1886902c10ea00192a126369065e41e200ad06dc583f406506d94a071ac9ac48802d95041071800194c841143902c82841b7b06de5ab25b290e815b55b932806be11d402dd90c100a64030418eb1360f36ab072809947e00064b81c630a4a642109041b20ed9630904edd1c01c3f3a42b656e26200f3eb073c83077b860ab00ba946041d6f001df50a234fa418ff0a30a49542109041da5071dc1c69070a432a552013b222006d981b76070e99fd69c29c4e53840063f03e0ceca3e606cdc1deb077a42e9086011690a5 (cond (Nat.blt j 19) 0x47c928cba158d6a5ba47c50b800768c19b95be247dcad41be10739dbe01bf53650c1e7606d84dd819e9067bc032a58012e22be1c1bb80669cb98182d2b15ad073e9b9d0a90b00075f471f506f941e744303bc060b8cf06ec1cf906d851e07f1c86982c1fe96309050d519020768c1cb12bb36706690790bf1df80075f841f22b006ef01ce206f88ce419b06f1475060ac1cf63b96bf4fb2a4e965309040071e8ae0afc19a16e12ab001d69065e01c3317406ecc1a01ce106ef4d072e45c01dab3f90841783fc1774ea0019a1065dc5cc1bb2301cb816f071e81be606707380197106da81bbc0a5461075a81bee065d41ca03e6179ed964090419b1064a13901cbd1a72756f42b6001941cbe06ee17bc1bba0a343f065d41d66075a03fc0190c8812bb33c077941de30605745725e000ba646042ad5ecacc2e90ca0106cd4029d0dc1064cc5fa50e982c106ebc98c1cb5073ad7c0ff5c86582c152f0ba9728065d298ec1001d6b701cb506ebd7981bb1077bc1d3d071a41ba907a4360dc832804196b16706e981c260f2185f92071d01be22b2347201bba2c1b2e24192d54ca32a046d0463400c8531046c57ad485d82c1534071f46907f9ba09fc0075997072c01bac075431074e01c220659c58c1ba20ee17a077a952e4ca81341c6f06ef4ab48654a63b0401950dc106ecc406c9c029d80c1 0x15be537620a042e14c20106d8402d4c9016a572306cd8fb8fa8a3dadd6b4eb0150c4201a964319040067b9600ed963041ca2072d01dec07a901ea2438074e002dcc90177600b7526059f4f060bd13e500b763404fc53d003aa58c106cb81c3c4a93e63e206be0bfd3bcf9402d509015bc5a4a96421905e9c8962a41b041aab6f65b000ea43504e82a50c8241432a10b061f250e8106eed4f258b286c14e10219328ec137c4a5d64ea3b040141aee06aa0183710f9139e58a8c6c1019e59dcbc402dd890147a061a81af1001ea56061ab3e44e34e53e30ca9648047ac1be9077941ce70728dcc81868239654932b04f989a8fa4186906e98bb7236a5a8147622e0ed064c02dd90601068e17a45c83c00076b4d067e532212bf06fac1cf106fc41b6b067cc19e3066ec19686ec7226fe3ab06ffc1bf7073d5bc066ee52a1bb1e8528522653a90b04ac81d24060dc1be2621965e93b05fd89ed2903edc86012be4796efd65e93b047895d80076a019ee066f978ce1fc2ba06f981cec6fd06fe8da9bbc1bec6e732e06d981963072e81ca6071d8eb064a30c1d20060cc1bbe06ef17f48907d9d728ca812772eb3292e45b6225001da61128c1daa067b1b946079e41b64379072e0db87acc1fa06fa81c743aa0729019bc5e12b806f901cea6fb06fe0da019f2221721a90b048d61769ca8106dd81c38))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x100a94130658e906c1652a41b0614a506c10769c8fd8ca902c10fd001a660798c1d2d07ad81bfb601f9498df14d81e81d3d075c41cf5527641a0457c200700ca644041b2800a641304006ec160dc8538041ea17299281074f81bea008075ecc9d902811803298501070d4029840c1964a10b050c9842c1074e00063e019ba074d4f88e14f074dc0073d01bbc3e90087436041d01bb53e087ca94a041c2ea643209041bb7864ca1b041d320720b8643806593286c15ab52f001a30078a41a13c14d8d981ca36ec064073dc1ea00749c1e2d07506b06bd57e8d07bcc1be50b85438066150864128025d91c11e606706ed01bb0537642a041d29184070941b21d3286c152b081d683bd06a06ea96940066c929c88805819cc9d882813ba0759404200b53208041b6b6ba001a254f5641d3a074917841bb03f33af201d224819a706ff818e5001b01ceb07884efdba01e67132241d395be5e02363611ea074dc606da40258c8416b91f90b432080402d0c9011f6932a10b052f41bf93ef063800067074f92bcff01d3c3fb3ed4aa0064203045dcb4af06fde1cf286c1001901cb10738c1d27009643704d06d80fe0fdd51bc074b878549d0c68147e466fea310905eeda001ce56b400cba31041cbe073b81df4077d81e7a062e5cae8c6817a0301960064c81bef06bcc1abb00a31030658a842c17ba 0x1003fc1d7e077881eb407598fb578e58a8c2c10619018625735224a54770642ab7fc2ad422854930b041b30077527610a040150800167f642a30b065868c2c106d0779802590541001aaf0f70e307b89210356f3e53d6eddb52981bf4763081f6e4fb0bf001f71074f418c1a4006f903107f12901827001d3306ac03d0f076dc1f37075ccce4b2a856c57e06f8c392a7a58e81064ec0258c8c14b50f34b84a11eb659432a041b7e06c9850b76428040190808106ca9aec79baa50c641063808c93c800ed4a106ef190a4c6c1064e86edab1098c4281471001aa20ea0b607ad41d313b80dc8658056b5cfc2dd8c60147707cec1be512306e95cd802590d4107e07f63b53c3bc189d4aa00069f83982c42c81da9074b56a1ce82d81cf153e3b45a40a700b76270402dd89410b62108041b018290609d4e139d0f10590d88091d01e81be0731001a7a0b253a3b0073b55a82b81d7107be4327f130067e94c9842c1071d8073c07aec6981d3f079d40298c4c107c6333b4854ca3b049ad1cd1958ca842c1064d41c6e002f1ce01eb71a2075fc18204e04353aa27d26b278852931b0402a4c4c107762c62e2a43af460238268854973b041da40096327047a4025cc8c1427630a053fc1dab963a10b041c41c66001a6c075dd0b42914b0e894f02801d6307bac1ef706ccda818e019fa070cc1b31066) (cond (Nat.blt j 23) 0x7aa5906410e8326410a041b62ea94109041add4a506c1017a01f6d0789c357657000a974504a0a2065235001b2a07895798c8baa58424106ef83b5ca5188007df5d06c881deb076cc1e216fe0c1954e88e1d0e4cac1460001b2616a06c81bf01dff2fe06bf17881de907bfc1ce106effaa5c8641432760b0418fa43d5bd2f64ef2f5001e32078c01875a97e64b044955d00076901b2106bd45956f41c34066b54901afb500329d58100c875404bdc1881e7207f881de2078981ef8076a8ea00329cd0100ca736041ce406f91da4032a4d8100ca536040321cc81373068e0294029cc4c1068ed8ea96219053292d42896ea96319041f40321488143e064894e81e3100c963405943e5ae00ea975041c2d06c8d48d2fd6d0b077bcb943f714a012e500c5434071769d281677ea74219055881dff0f306188013300c8752041db107b9c1d79328536063b818e606cc41afd068b81f63078a41de9535547210a042e4c8201070942e150201dc9fe6b0498d1853883fc01d084c16b90648faa50864166c063f3990c824106d80af4012a5a20087631041b3006cb032a5d601063a9d4a4c6c152b00cb13a57a13980258c0c1fe9650904ce373fa628106cb0006ae84881de507d943b96a83b4c00ca634041ca406fa81ba4336064cc19fb063068067f41e3a007620204206ad95e018b40f05244e34e9 (cond (Nat.blt j 24) 0x419260d59868e50a986c173d001def1b0078bc1f65077dcfd4b94dc82896c02825ca986c1001ded1ae06da828255b2176060d81f633a4391f19c82b41e2d077d4fcc1c7d00ea9670419f556c072065a4b27e2b406f81cc5480b981e7a201fbe07ac81ea407eea6320904183e073f41bfb732a60b0402a584c1079fc1e7d06ac042bf36c00b5421041ed6a41e551cc428127506028193a62206e850ac01a706d8d4ec5e1ccc1f09b81979071f01bbc62142a0069819ee56506b3402a58cc127e06e894e45d9cefa9908641001de206cfcfa01f20077a95dccd403aa5141072e4186c6be0738c1e3957f06db41b6b425060d1ac81c7b072d41e79272001b3d1a10a007ac02820078801f36077a01e3c33506cdd7e41c01c7000983210419e853f1169019340669019a07ac074941c2507b06ad81ab4065065881c0193c07206dfc1b6b2b507ec41ea507df41e37534171071570fe63109041cdcaf723f9ac1065d81cd2c5af8197007406ecc9900076f05f41f2e657d41c6c067954f01f01e6007f801dfc07cc81e383e252a0ba9658041840261884107ad8643e0096325041803909cc018c80814f2079b8c9818ab7ed06e801c159c9a022bd16206ed1fdc2a93fc2bc0076dd7c01dbf3bd98543190480aa2e8001db5079c401d484415ed078901e383ba07e981e6c066281f6d0628d1a44d062e6 0x41a4ed498801f36b75a71e47a9081dfe0670a007007b8001f21e37a85a6066a81e39fea6219041cb8081fee07aa1eb5d949ad9cdfc58001ba86b41e217b659064117c5621a1164007b81b92f1ac83b41e7d0a09428655f21b6061077e4f06a073a41beb06698c5a21bf7a4142837072dc1cb50728c18647ee965ea3b04196b57e064c5d856b0782593a8ec153b071a5dc019ba062d94fffa9086410749078418b9075f1bf478ccf401ea067f019e85a9071b418261e7642a31b041f24064b41eb60fb62a310a05bf3fa90824100fea450419b4fe43109041bf862a431a040078881b7b1e30e2101cbe5e70634b1079881f78078a90a15e01be8060e418ff072b01c6600a932304bdcaf02d17882ca5ca8c6c1001dff06de07813077ac28375e41a8078fc1f750789d0941ee507adc182c061d828332c1efb281978061cbfa98824100a6321041ab4662660072941c3b063e81824062a06c9bc81fbb079d4537a3a00b05be0dc9758042b41cae972ca1b0551cc8281075b03fc01ba07ac55b8d9c6acda1c91dc01cfd2a0054320805ef43f4192d075aa50b286c1001df606dbc1f221b707af0282a0a0b96ec5fc1823ed96219041ead241de1060f8fec1f3300eca63041c2406df803fa9941069e01a7c00ba642056c01ca807a981fae7bb7e100e64350419b0063b9bb81c79061f01a7e2787b6))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x54e018e617a074b45ed7a41cb7062a800a1a81b6b0065323041de9074ac5c818e61e900aa01c780a2b01d7e306a46ec0079bc1fa723007f9c02e9d5813402e949810ba2108041ce20ad07ab0283507af0286407bc01fe2079d11c9ac42074d81d3406d95462d1a6077901cfe545b418751b71e4075e8006f902b13e9bc0ba41e3707aac28342a3071cc1f270a1c5f3ad073a41ff7164079cc70cd84fa01ac1b2c077073d420078018a1001e6922a07efcfa1ab82a93e01ea90a0c91bc3f0fac9e4467f5b1542631b065d50864106a801cb5628076e56f45b06ec1b8186e073e40079980150c8412c1fbb3e46aa07c8590b20a64f46ea07a951ac19641be061b835bb061f01da9072a50ec199d524c2c10fe001d212f033b6246a6073d41a01a81a45a01db5001e6207ea01efe582bc28683a40a34f16e707fb84ec4881ea20a0ac1fba4f507ac81ee607ee11a01fa0079a802e14881066c01a7e52ba91a054ae9868100b9522045945c0029c84c1076bc1c6d16500a9411041cb2066d41ca0071e81873067ede845c4b5b2075066841cfa079e88078a0d6a11858431e500543260418623aa2e80ee5fc062073b40078e81e62460074901d220075321057e85cc1ceb854ca2b0418611a31b1075980b5ea63a0418ab1bf1af0a1c81d6416f1a1001ced0a0941ce506a32b00953210439ba9950a41 0x107d9c28b13ed074a41f2f5e51ae1321c1cef079dc6b40070a01c2357a07d9828b03ec074a01f2e852ca1b0614a8c6c1852a41b041df9073ac1ce5062f9fb0d5e123e12e0d6ec1e731a9001bff241ffc34fd01f620a2b01e8fa01d240e753572b0a0c85fc1f2a07ab8fd8a1ad1b8206b81ac1cea0739018bd7eb5e01bb1bc5ba3f90c4b7b658c641079c46adc001bfd07cf0fcc5fc1d3e1a953a06085ee41df66e7ed9610905eb8018c40c1943ca1b048ac007a80307fd873ee0740e152f7250a0b05e41ef00a1e01f244a607ef81ea84b462e3fe2af3ef3f0106c802a58541064072f5f906d06d49ed4d4ae9fd80079f88fc1fec07fd053ec5f30720bf52d72307bb81f224a407ef01ea6076c01cae070f01c286ad06c8c2d98b18f01b77852961b04286f3fc3ed56212f063a1fb82d1a881f3307ca41afe065b158c7f59b10c6982c177985ca43a040079e81fe823b06fdc1f360a2801b8ef02ed4a5bfc1eba07ba81ff04a007ee01ea20c1dac072a81c386a906bfe58a986c14ad62706dc9784dbc2ac286b3f86af3fb067b04ac1978063901bec0b04bd07cb5ad01868074bc0079e01f3406c0e50b95276fd07ae0286107ba01fee07a811f8a240150c90118fd84097b41d35074c4f98a9cfe4006fbc8dc283f073901c3c062b4f076e81cba6ac932a30b04197433007663600014c80811e7) (cond (Nat.blt j 28) 0x10638c18e70608419f547972442d06fac1f7a00ab81a6c3bd72307de41bea001c692ad53a22a078f87c54ca842c107e8cfc999c1d2300a65110658e946c1962a51b041d8c420126c00ca3140418bbfe5320905db14a41ca506990ed5bec1f7106f880070f428fc0759028e607199bb41be30768855ec076d01f36ed965190548c18f223b070985965a10b061d7286c1078cc02a1077c81cf006d9c1b3d06da5ad4c9d44281064b0192e951a60b048dceb1bd210a546c10179c1b6f076d01cf47af5e0735077990901f36001dbf07ccc7cd0b2592946c1073e01cf25225be0754108041de3a965419041f32009e01ebf0a0b41f270a2bc3e1599cf1e62c42568306ef80150c801073d87bc0070b980a0adc4230a90f656473a07ce41ebd0c18c8a55e991bc1e75c6f41e81cf9073cc18ec7fa6272281ea075cc2a10901f2d0be00b5434041db8060ac02740a0941c2c0a0a50c96690858a01f6f0a2e429cfd41d310f45627380a0fc6b01f3707aed43830097633041fa807de01f6a4213aa4b406da41d6c1b76f5077d81cf03306f707891fdc1e7e06baca1e75771e81fb1785e65681b40a1c1f85ef50339665481f3e2320668402720a09cffc7b1899cd81f35215d8015080811027f51e55e41e6001def0728cde8196e527630a04007cc41ca9076c549d902810818e3077c0fa85d01f3a001c24 (cond (Nat.blt j 29) 0x16ba00754220446dd681fe07a100d9622042e194a012fe341da400c801fe507e850ea6521904556d654a10b05e80eeddcc1eaf7f607ca4d077941a6c0648002fd06da59819ac407f881f7e652a31b0699508641075f92a08f805a207fa550a8c6c1a954219041d7b0605b507495ec002f707fc086a264287e136077980254c801076fc1f215a4865ca3b048e3fa994e41076ed84b34a10fb854804ab01ea4952ca1b05fa9dd21f2596814b76a976f42d20186f07ef12ed1bc006cea1d728ac106fcc1da400bb81fe7635073fc03699081358bc1f6807db81fb810194842016775a70075324041db4579001ca22ea56307bd7b6594e41a965319041da7a9652190429286a60d5d41d6a965a31b04b8c1c22068b1cec02e55ec66d73a068d41a2b4212e22a5000150c8c10789801950c8100a65450402e000c8755042878078c01d2e074801cbc072a214e986c106bb14c419b8062c19a41d4c8201952a61b043077f50ca982c17f70a0001c762ba072dd8c1bb03076bdcd14f41ce706a821f25528172e07e9198402b80638018ea06898183472d4a266043607e8c02b7077981f6807da9590292c2c1b351ba94c824100ca53105dfddf5db6597286c1964c53b04aac1825067e51f5ca10c41bef07df80071b8ac8fe19b41e2b074a58ca942c100a651304807e9c31c1c75254cdddbf94c4241 0x1001d600e0001d3f4ee001d3e1b8001d3d160001d3c079c40074ec5800074f989403a117500e802a48420100df9e84037d087210804037b73a00de9df8037972400de1fb403776e500dd9ca80074b403b6a4410028be00eca9504007ec16d80074b1490007ea9af0007498ce8007ea8036e1841001cfb228001cfa00ca7520400a2fc4e8007ed8032e90410028bc00ba7460400a3c0029d91c10028ee56a0028ed7ae00cfc010840810050a0882064bc3074980060801cf207e8c28f10e54fa6ec4fc4fd4eb4ea4ed01789a881d6e65a432a04007de0ce428fa62c07ff9ff55f828b60a4f41fb8195fc1a5ab1abc73c1a828ec6e411a81b79eec1dbc060be55328ec10b9540805d99800cd81fb51019db841da5074ce54e986c107a5a8068bc1f0007dcccd0293857a0a3d589c02a54d410642028286be07fe15e028b00710075434042dd50e01075060b4267b076b8186d2a1079c99e1cb81cfa01fd028b706ff01e67075fc18642a50a0c4032f0a0a16d659694ec15b3009653305e074e01d60007532005add9bd6cc282106607fcd36a20799c2c0c8c032b0a39002ea1441572074d53a0021d4dc10a089a0a5a9ba1ad01ac1a99c16d802990c41074ed6bc1959f921539c3edd52010b75208056d01ea9652a30b041fec07fa897a507fc1c001cbc0660a2ac28e920283707fbc1f7d)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10a8bc1d01ef90a8858d01ef3062c828631280828a330b0719028e3069d01d2c3a566d075c05bc5b05b41f7f0018b1679076c1063307bc8dc5cbc1afd145c81f280c28e2074ac1d2d965a41b041970079a4007bf0287e677076b99e0f885bc1e68064bc1ce3073841f327a60a38a5a950e81076ec0076b02a6007aa02a2a06f07bd029fc1730054322041d0c82010074322056c01e2f00954350428ba0a7a419ab73812f002a3b0fe07a8c2a2506a07bbc29f707ba429b50a1e41c3a060cc20a7c428b91600029e40a1e001d90c810a8e43f01c3866e076941eb567466f12c7730073202042dcc820107af41cb007ae428f9068a81e3747d66a062a81febfea52190400628829650a2dcb6645c59c3bc29ff0660640f80828a90a0dc3d4287b060f02f42f8eec3a81e610028b66630ee0a7f818d9a41da00f014029905c100a6211041e70105874ca2b042b01900665075f03b002a591c10760a2c58f41deb00a9655043290420100a7413041dc28b40a70029750a1e5a9c1f03097e98edbec2881e310e532470007b081dc1877075a4293a07fe8296813c571068d5ee15ccdecd9828a856268c905d85d06dc1e30064dcca01cf3001876075a01ff9078841d7b22906690296713b570068d15c8de9585917500ec5ab803b06e600ebdbc003ae73800eb41d2500eb19648428100ea951884281 0x10fd94280419a70a39b65be96c101d07cd1e0e30a6c02aac6018ab6f85740dc8738041ee507c94c06da01b3c0788c300b7536041aed064cc1d2907cd81eae06a841af90659c1f68001c4ff42cc1d380c28e7068a8025951c13af0ff0ad064ac0073c01e7d074881eab0a39c30a3844063b2197292c1001f3b075c819325bc0fc101ead001cff07aa028bc0b86538046c819aa325410a05ca1906815b8002aa207dd01f700a2a91e418e5077a890a2f8fe4710fd02a9ca194681073d01e7d86ca54a04192377a001f6b065a01f6d07ce402dd0d8106bac19e7073d41e7a01ecc18c1eff069b0007db828a207daa596946c167f079dc4067901843001f6c0a2801f620758c19b367e00b7434050c9442c1780101f6907d8c287da96e54b07aa5946410a2c41d3e0030a2c97f429ba0a2a8a074fca9828b0067cc1f3a0e9a95e64b0418fa0020a70a299b941f20074bc186f7f7079b000a0f41dac062e990a9ac30a6ac28a50a1d45fc2a2d074b829fe069e81d3c0b707eb41e75079954c5842c133577a3ac0a9c81f6236d37f017062e01daa0a40a5c428690a1f58e870a6d428a50a1d41f2307c85cec18e207d941e63076f49ac1c74072f819e6073f9ebc1ab206ab818280a3a402d0c981269074d41f2552986c1842961b0418200b95438053f550a986c107cf01a7d066c4183e0110a9941ead) (cond (Nat.blt j 33) 0x5532a4e810659037150a010019320a4dc18331f907cfc1ead068f81cba3a30f8439060e54fc0081832064c41fa00a48800ab941e01f2d0aabc3d01f790aa8428b507dd43f829eb0a38dc1f80a707adc50a9c9f84a0ff06398ccd69c2aac183b81f23202a3d0c3dc47ff4250043202041f6a06c9418b207af81f400fd424070a81b30078c4193c0a3f41f790191f50a2c81f720a4008543504607407acc2a6e7bd0638968c3e829e70ab841f290aaac3c0cbc2aa800ba626043a41efe0d8cc70a4d02a26076941c028fa07dd8ea6a5f996c12fc060d8183a003e01be9068bc1a210f1064dc1e2ce6542190428e7001bd31ef07ab82a6907072a501f381c2983218bc3bc500b764404006dc41b7307d82a54c82414e90ac0a49c006b1eb07aa82a657b406c5a2401f340d0b83901d3d07b9018ff43b0748c1eb0074bc1eb8075bc2895ec287407a4fc0689419b70658c196762a145a81f701b6d86ea5b041a260a3c41ff16c1eb91ad063e0006a5a0072cc18247240691e907aa02a637b207807da82a7207d80f42e065841f6406dbc1aff0074324041e18a03a019e8101a221ba95086410a1a003aa5541001eb20648650a946c1074a01f390bd069d01bac001f3a2419fd06bd7fa950e4106afa54219044fc0294c8c11ab063f81ea507ae41efd07f9c18ee065f8193c068e89fd6841f65 (cond (Nat.blt j 34) 0x44ec00a3f918819750e277c07de01a57e01cf707b8930a6c02a3a16b0a8c870a1a10d00329450100a5103050cc29f4082936061b47c07841f380002195041542610b041a281401650a3e10f19c82f17c81cf307b901a33060903721c20112407d941c2c136065b9dd41f713018829a9401bf8133076b01f3306ca92a86f1d068983619520166d6790b7420804a9a14f286c106eed094c42815bd004d44d84d01b81cf7073841ef406ee44a01f7207ea003658d41748632a0761ba8ec106fc82065981c2406bb04b829c84610a0e400a9b0292a141ef2546320a043f4ef90fc60a0dc05c18680659c2a6a0a6d829280fa1c2b2013012e2aa4a707bc01c3143d07cf802a4854106ca0196022d07dcc28b707b8418fc202dd502013bb06fb43e9952442c1862ca1b0402a440c10a0c404419610a9918f829220a59818620aa96542190418ae204a828a9063d8193a76c0a2c41b7006ec81ebb069b363aa5a8107ee0b95dc819e9067d41f605bd3ae060b01eb807ca8307cf17845e16fd498c42810048c4881ce5758432a041cae43307d84282bd84ea3b0610b286c106fb802419390a8f18d91e19f4307ef02dd90e0107bd41a6207ec41ba806ea818251ff076981af83254293240019370a8f0193500b8656058842a3906290293b060dd9e8e90506d91ce81823068801f6f769064a2152a4ec1 0x4800a4311041f76185d81dfb108b19e9de1ca14c681066a8282985c943a041a230019ec067e85b81f61470067a029a795ca43a041a230a09800ada41cea4bb072e81fb506ee81bb632406bc01a204e4070e819e60a1fc7f4000a4215041de0072e05bc007da019fb952a41b041dbe07ff45b41b2c070d8006507b0a7885e42a66069bdd6e9928107d941efb07ac5db419ee0a6b50e0007906ee5cc1a9819e9003c4193e627074e9713a07dec2d41fb96200a3e5eac28f10620787020aaac29ad0a5a5a941bf207f8c187507dccaf818f606b801f2306ad12e0cb9eecfdc1a3207c841b01fa562a1e162806b0018428f0064f43c1ea97fc28f80b407ee1613907de9b6260749c1ef80668c1c610699c5ac1838101abf069ac1f223ff13f4af0a4c12b9b84cb4e5f64a5068c41f68b76ea3b041a92f8183d068f002dd490170598b003b5e9c1fa36237818380075426045a420a6c01d31063c5da419e3067ac29a6063cc1ebe0679c7996801f640658c6a819b90018360eb444d01f75070f0599e941fa1072621074801eeb5fa0a3cdc0a6e4aed865390447672b71e5099f8307db80066e819e413a07cb41bec0f06a806a880641bd9f15e01be9417b92001b81d2e6029b50a4f418741261f5135009653704790407cf9de01b2d065cc1ee806a84e00b742404f13d5eb728631a0404b5076d01bfa))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x100507ddc01028780031b60020a9d001b60aa8c4c42e028890a7a4abdfd01ba86eb065f93b92e5de46b420d9dcecd1e8ed01ef53b53ff3b6002844c087f3065f46d42aa22ae6ea7780add8fa81ba90b706e9c31331ae0a691b9c18ac064941f7a0029bb0b61cab41ba600b5322041ba3064906993ac6a92d84b9fc4197b07f062cc2ab86e13e10a798296a1b30c8542805ac0ed614e586c12e40649c2d4c42010c852080418ff2af3b63b90a2b8007a0b00a7dc4a46b82a7b25ddc2ae10a78c297f765766601fed075a069826bd707e41c2a070c8684f9028d7b57c01e32662072d18dc69c1af82f6064b80186b42a7a079202bc29f67760ab81d91d95707fb01d651a33e20acec2d45f41fb20a7896e81d671a51ff0aaf9fc02ab6128067fd50688faa54c6415e4ea9521904187107be01ee4854a63b07aa550e4176c37506fcd98c192807fb81973178062f81f260b3072fdb8c6881c270628429e4002a829f10740ddc429bd5b51a80a9d42abb73f760481fe7075886807e82ab50aae5fac025d4dc14610a7b08d57f81c2d070adad819f9067f44801ee00a0e018f4002a0484196e637074d90448d026b51e6070a81ae40a0c40120065b439029d8d81d353d0233070ac29ae0adb82b7006616907ea81fe80759c18ba0a4801c429ee0aae819f7071d419ef00a9545045f0282f070a08e0a 0x432190e0122200431030419aa0a4cc1b684ee0a8f4007406306706e07007cbc28be071c52ccc0acb82a3c06199c981a2d0688c1d3b06ce4880186e063c849c1e27069ad53218e8112800b0a2f12c4a0acb818652300ba542804207d9c7f440018c1b01a81c080a8e018ee752a91b04186d22b5c00a2e0bf41d2153b075e4322d0ad801fa60a0901db572a431a047d8006606b0c28b61029be1fc073fd589caa4c681381ff5075c000640a2d020a6f02b262f91fa1f31f2076ad4f54dd580d0018818018c2a3d06cf01a7c76f01a061064063801e27082a62071cca0a299ab81aa5077f41c351f053a0190630600641ab0a8841df407ab01e20101bf406ce829fb0a1d53fc19a106689906a42c1067cc32990e0101b0600a8e029e80075424041a7623d07aa82879654a91b07a59506410ca65380419ed0186c1c6a062b400a2a16801f76074c4307e9019eb00a64200418b201859c070e41aef06bdc1bf3062946cc18b6072ec19b7066ff593a4ec10a0ac0694060bc19e900c54f5819e6062dc7a42ae7067a80371d5010ed182a28063801aeb060c818e354ca63a041bec0f0427610a0418bf00a631505ccaa42c14b7066882a2e0a3a93d4034f061e81c2e062b13dc00ce077a4015007fb40146ec0201b200080708c0206cc01c1d39007076c80281ebd00907bb40201ef400707c8c0181f6a) (cond (Nat.blt j 38) 0x41920002842941fc2a828c298d0a3d13a4c0a8b81db923706af4207dc81a37064f028aa062941de9067dc1a256f00aa907fc00a00a40a50a30a6076e08d81abc072801e322601c18f31316200d8a01c6206d89595de01ca40a9e4187307ba8183b651a90b042aa232e0028c29c1fc2849b01e62079802aa11fd0688836ed061c41de40728bfa548641775069dc1b6f001e01f42849a81e3e0a9fc1cac07980193b0658c2aa30639994ea46c107ed01931063b02a74001f81c81d01ec1f02881d81f41fc28c1db2230232231076d15801cf2075882a21061b41c34070f18aa4c68162a951a0418ec063b41e3a078f0282b07ffc18e50a9ec19371f7076a01c68073d8193f067f088c2a7f0a1c619764ec15ae064f41a23001d41c81ec192b064e48b41e3a0a1fd4f01a2c070e0007607d0a95428041f75182b3f00c9750048dc20a3992ec9061bcf348a0007106d0770780a8b41eb80acf46fc18f30a8d41e2808186e742a7507b801e34070a14cc19b5066d96068a17001b01a41c46f82a340a9802b3c093cc1ebf2260a9d01d61071fc184006f06b0750701bd0a8cc1e260a8ac1eb60acec1e281f9101a28060066d01c7e06fa82a73531066cc007407106a0a9b01b6d2281c56e01bc063c120a8c81e370a9c82b72078a41ca3842a91b0428b506ad018eb06ad81c64068981d70066941aa8 (cond (Nat.blt j 39) 0x457fe06ca41aef0ca997b02986ac1a3e2a254a963a041ea80a60a3063a01aa4003c81803ac3a960dff01b270a9e003b258c1065fc1d4a841cb05b0008714069fc2bff0ab98321952010a9d41aa00690020e0075ec0699442c37006542004b0aad82069ec1a7d0660070e71920ed0e00e410b0b0d42ab5073901802ab7065ec18ba065e81a682650fdc648040103941ce40040e20a95328040082ae6002f438c3982f8907c902a7b079c01afa07ec43601cec072902ae15a307ca8db7a5944241002ec2f0f1c3841f220a9e41af83740b1841a72759069d01929080243802cd4076b41e6f27207c9400ca00ca640040081ff90030988800c2d41efe00427f0060a9dc0142aac0040aecc0182c402a590810040af06ec400c2a730020aaa000a70b10ad6046fd1f9064b42c370a9bc18ff06ec3a55086410a4901aa50ca54380400ad0a90a10ae0ac5428fc072bd3c540a8d81de1072a41ae523f2471818f61030698432194a01075e81b74078f08fde801ef2072b02aa1002942a019610a2c028b8067f41cb70aaa800a60aa0ab0a90af4828f94ee442a33076f88f01ca606b8840c18f3182aad7732a90065320041ca706afc2aa8068f489018a9068a4006e06ae028e37710028c29c1f8307d9cf0a3d93ace0a8c01dbb2390054217041abe07dcc1a38064f41ac1dea06ea01d660a9ec8e41871 0x10030883c19af0032a90030f206cb80083d41e290020a9f400ee083bda0f4066901e8a981cfd5b50abc81ca907ac400ea703cc18c3c43dc2643b8a9cbe82bc1a3f065fc1be6063d41baa2b5063c429c30070626c3a43b43c818182ae06a8c1b6f2ad063c01862))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
