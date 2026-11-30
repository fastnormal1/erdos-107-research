import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,true)],[(837,true)],[(3567,false),(1930,false)],[(3567,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004d42dd94201002cc2e590201004c41d94c201004c82d50c201004c02150c201004b81d50c201004a41d948201004a8150c4201004ac2cc84201004a420c842010049c1cc842010049414c8420100000023c14003b72d4100e00edca70403003b7294100a00edca30402003b7254100600edc930401003b721c100000017c100edc8504007800da9800403c032a5cc1003bc02ea1c41002c0032a5981002b8032a58c1002b0032a584101f00ba9630403c02e9d8410110a600c97650403d900b97650403402a5d941001a40321d8410019c02e1d841001942e402a1d9410018c2dc02a1d8c100184a00987650407c800987630405802a61481002bc02a1d54100000007c10098755040000006f0402e59581001fc02dd9501001f4025d94010028c02a1d1410028402a1d0c100b0087645040000003f0402a60c81001e802a1cd4101b00c9632040000000f04021d8d41001ac01d94c81001b002d50d01001a802d50c81001a002550c010019801d50d010019001d50c810018801d50c010018001950c0101b0076522040700150c98100000027c100c96120405001d94481015005431204058028c848101400932120404801cc8481010006321204038018c840100c005321204028014c84010000000bc1007650204000000af040150c0810000001fc1003210204000000cf0400002fc1 0x1cb542090400e5965420904012fa94320904012d9643209040175edca109040173edc9109040171edc610904016fedc410904016dedc21090401ab98621090400c4e40372e881004e08f03fb6ea0100313500dcb820401342380fedb880402360feda880402340fed9880401b60fea9880401b40eca9880401b20dca9880400c49c0372dc81004988a83fb6de01008a03fb61e0100312100dcb620401202240fedb680401e40fec9680401e20fdc9680401750f90dcb9680400c3dc0372d481003d87e83fb6d601007e03fb61601005e832a61601005e02ea61601007c83fb5d601006c8372596010030e900dcb420400e81ec0fedb480401ac0dc96480400c38c0372cc81003887983fb6ce01007903fb60e010059832a60e01004dc2e594e01006d42dd94e01003ec2e5d0e01004c42e590e01006c837150e01006c02e950e01006b82e550e01006b02e150e01006a82dd50e01006a021d50e010069868c1d950e01005b037258a01003fc2e594a01005f42dd94a010038c2e5d0a01003e42e590a01005dc2dd94601003d42e58c601005cc1d94c601005d02d50c601003bc2e588601005b41d948601005c42e8c8601005bc2e0c8601005b431cc8601005ac2dcc8601005a421cc86010059c2d8c8601005941d8c86010058c2d4c860100584214c8601004fc1d4c8601004f44e8150c8601) (cond (Nat.blt j 3) 0x1007effa995241007e7b6995241007dfb2995241007d7fa595241007cfb6595241007c7aa59524100a97b72a4e4100a8fb7298e4100a87b71d8e41009ffb72a4a41009f7b7298a4100af7aa5d8a4100be7b61d8a4100bdcdafaa1d8a41009d7b7290a41009cfb7250a4100d976a1d0a41009bfb7190a4100bb4ada61d90a41009afb7150a41004972e150a4100ac261d50a41006bfa5950a41006b6a5950a4100987b728ca41008ffb724ca4100af4a9a61d8ca4100a9261d4ca41004a72d94ca41009de6194ca41007ac8d7b710ca41007a7fa90ca410079fb690ca4100797b290ca410078ffa50ca4100787b650ca41006ff7250ca41006f7aa50ca41006ef6a50ca41006e72a50ca41006dc9aa61d0ca41006d7b190ca41006cfa990ca41006c72990ca41006bfe590ca41006b7a590ca41006aea590ca41006a48ce6190ca410069c9c61d90ca41007bfb72a4641007b7b7290641007afb7250641009a48ca61d90641004c72995064100797b72886410078fb724864100ad7aa1c8641008fc8a261d886410089a61d086410049659508641006e7b72a4241006dfb7298241007dfaa5d8241006cfb7290241006c7b7250241008bc7e261d90241003dfa5950241003d6a5950241006a7b72882410069fb724824101dcba92090402231ec98762090401a1edc42090401e89874209040077 0x6cf254a8100bc6cf214a8100bbecf194a8100aa6df290a8100baecf290a8100ad6d7250a8100b9ecf250a8100b96cf190a81010d52a61daa4ac10129e1d6a4ac1012961d2a4ac100fae192a4ac100bdd952a4ac1011fe1cea4ac100f9618ea4ac100cf650ea4ac100cedd0ea4ac100ce590ea4ac1011d61d298ac100ffd1ce1da90ac1011c61ea50a81011be1e990a81011b61e950a8100f821d658ac100efa1d258ac100ca5d0e58ac100fc4eea1da50ac100ee21d650ac100eda1ce50ac100eae18e50ac10098ed4b246c100f9d0ee1daa46c1010e61caa46c1010de1d6886c100df6196886c1010c65a8c8681010be168c868100e921d6486c100e8a1d2486c100a85952486c100dfa1ce486c101095d64c86810108d964c868100ebd08e1daa42c1010861d2a42c100d9e192a42c1009cd952a42c100fee1caa42c100d8618aa42c100e8cdb21da502c1009ad952482c100cfe18e482c100d9a1e48428100f9cc5d9428100f9485d9428100cd4bdfb729da4100cdffaa5da4100dccbcfb721da4100dc4f97faa1da4100dbcf8fb6a1da4100db4f846972ea1da4100bafb72a524100ba7b729924100b9fb721924100b97b71d924100c87b69d924100c8faa5d924100cffb61d924100cf4ec7aa1d924100aefb729524100ae7b725524100adfb721524100ea7aa1d5241007f4acfb7195241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x403e3b75c43b0403e1b7ca93a0403efb5ca93a0403edb5ca73a0403ebb5c873a0403e9b5ca63a0405a43b7b7c963a0405a287c963a0405a03e3b5c963a04057e85c963a04057c75c963a0403bdb5c863a04037db8c953a0403a9b7c953a040379b8c653a0403a5b7ca43a0403b3b5ca43a0403a1b7c943a0403afb5c943a0403adb5c843a04037bb7c643a0403a9b5c643a04057c369b8c543a04057a375b7c543a04052957d876a93b04057b875a63b040525579876a43b040577875a43b04057587a963a04057387a953a04057187a653a04056f87a943a04056d87a643a04056656b87a543a0404be875963b0404f34bc876943b0404ba875943b04046fdc9e42b040369b54dc2b040329b86d92b040379b3dca2a040377b3da92a040375b3da72a040373b3d872a040371b3da62a04036fb3d862a04036db3d762a04036bb3da52a040369b3d852a040367b3d652a0404b5876ca2b04032db54ca2b0403e7843ca2b0402e7ba6c92b0404ad876c92b0402e3ba5c92b0402f3b75c92b040321b54c92b0403bba43c92b0403b9643c92b0402b9ba9c42b0402f9b5ca92a04032bb3ca92a0403b143ca92a040327b3ca72a040429325b3c972a040323b3c872a040321b3ca62a0404a8a9c962a0404a685c962a0404a42fbb3c962a0402f9b3c862a0402f7b3c762a04037d43c762a0402f3 0x771ba52c1018bf717a52c1015df597a52c1015d6997a52c1018a773a9d28101386ea7712c1013c6ddb712c1013bedd7712c1013b6ddb692c1019fe1db692c1012eee17652c10139edf729281013d6d7729281013ced7725281013c6d76a5281012fedf721281013b6d7721281013aed769d281013a6d761d281012dedf71928101396d77192810138ed769928101386d7619281011fee1b292c1012aeddb292c1018fe1db292c10129edd7292c101496197292c1011c6e9b252c101286ddb252c1018d61db252c1011aee97252c1011b6e17252c1013e6997252c1011dedf2a528101296d72a5281013cd972a528101286d729d281011fed721d281011b6df299281011eed7299281018d90eee3259281018d119edf259281018ca1f259281018c11ced7259281018ba17259281010fedf219281011b6d7219281010eedf1d9281011a6d71d9281017b59861daa52c1018fe1d6a52c1012ce596a52c1012c568e196a52c1018e61d6992c1018de1ea59281016aa1d6592c1010aedf728e81010e6d7728e81010ded76a4e81010d6d769ce81010ced761ce8101086df698e81010bed7698e81010b6d7618e81010aed75d8e8100fe6df714e8100fdedf694e8100fd6df614e810108ed7690e8101086d7610e8100fbedf590e8100ff6d7590e81015fe1db28ec1015f61db24ec100edee1724ec1) (cond (Nat.blt j 7) 0x400aa0b87538043d59e42dd4c2011e8eda94090519d94e502c10aa66801efd3ddde99c7b6a552413ac532eda920907b6a486414ae20fc82f829832a596010b7510805a81946482c1019c8029951411e30bb66d00e914a92a003aa594140285c8803b21c8101eb46e4acd3fc0722dcaea9b040078720dceca8a0407776fedcea98a04073aea7f96b0407efb8fed6a0406f8dc7ea6b040776d87ea6b040774c87ea6b0406f2dcae96b0406f0dc8e96b0406eedc7e96b04072ada7e96b040728ca7e96b040768d87e96b040766c87e96b0407647b8a87e96b040779d8ec96a040777d7ec96a0406bedcea96a04073c7b0a87d96b0405a6b7dca6a04073887dca6a04076d5a2b7dc96a04076b73487dc96a04057eb7da96a04073087da96a04057ab7dc86a04009ac8076272b567b87c96b04076072977da87c96b040571b7ca96a04072587ca96a0406a3dcea85a0406a1dcea75a04067fdce965a040771a87dc5b040567b7dca5a040537b8dc95a040563b7da95a040561b7dc65a04053fb7da65a04052db8ca95a040539b7ca95a040537b7ca65a040722523bac965a040720525b8c965a0406fe531b7c965a0406fc87c965a04052db7c865a04072d52bb7c765a04073387a965a04063ddc9ec4b04063bdc9ea4b040639dc6ea4b0405a1d65ea4b040635dcae94b040633dc8e94b040631 0x14f136126f2eb07b76b01fa3aa590a4155cdc187eea9631904bc1da01e054f818012f72112d67b71a77172b23f23b16f060edbedd9c9841a139480677290b74208042dd0860127325f8d1753962b04fa02ea5d60177ba97e64b0799084241004988e1cb1db818346ec6740c1e1ba89b90810f3aa5d0a417b928b3cc34e0754006f844591bb88d9da19c8606106800642010425f547f06401a90032ea4410a11d0e4efc2ea5d2017725f606501bccc1616ed231725767060b5b959b4b6a907f854962b0402a58941ea9621907aa5882415d0d884281431620b054a7aa4842410680ca975805d4e486c101ba4025951411346be1366e22266fa73c7a85203123ea3500bb4dd9943aa5be003d5eec3c83cc3f72a2014a67a800ca96404037299415e44fe4f84b20a95e200a760304029d88c100a763304bc402e1d48100b87540402e9d5816b86b44216a592812311fd1fb0fea858042e1d0a01643f72160172e6ec437621a051f460b542080552a58a81e96210905cd10dc842813775ab0150aa42c10074203042d508601461421760b04dc9cb807a30bb00a7643055b8bb001d90c016ed0b8731804a3e2114dd90a8173a642a05bc09b805694f12ba59086412b0317420a054dd086810b531080400b07e86ee202e1d0e010fb1f51f7e965329053d09f01d5082016bbe964209060e990a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x15f25e613a1be0e40b7620805a9470e20e4117dcbdd8f4fc4ebc2dd8c601128316420a040341f590e486c10b743180407f5659210a04150842010642108059e10d17b9fe070b7006c418ad0638c2f9adc280a74a962a0401d909c14a7796e44ac6cc6c432a58601242dd886010b764380402588441c8da96a059818f02c5d72192817f906a469164006a06981dc18660b5062e818a400a7541055d5c9530fdc878042fc6aa1f29928100ca850040372a4416735ad5611295274a92bf0b70fb8758049063c5fe1ef02e14860185c643a0617298a8185a942a05886a42c10b8621806e3f71a815b51f33d40018214ea4ac1642a90b042e14c201537420a040175064060cd9ec289bcd4adf119dc37eb7e50742108053690d02fd512f005cdbc42801894a5d0096203059d018a400875410558ce7a9061f4cac9e4b603008764104ab14c97c983363a64ae7a601eb57dc18690076436041d9086010b7642805e8aa108424116d0084325054a0d818ea50a811bfe9421090401670746e528025908c1295f1a33a2d7a05a0aa15c00321940146b1ccfd5fc01641624c1822061b81c401d4c8c1753c92b0594f24ac10fdc758043f7196011401d908c1964210905100b7644049d04f83dd5982990e828c00064202042889d93e3aa508241061753942b040775009642504025909c10ca9628040250c941 0x11aa075421804556365a942a042e1c86012c85d502810ba062918a93f002311803aa580100e9645043a818a5062841d48420152eea652190464f70b5625008b88b1eb0025080c172f13a1e60a81c03ee1d010fb8728043ee1ce015ac873c92b043edc8201061f01943853c89f00b8fea6a06e3fa5a812a3fe942090407f512e36b2657f101ad002590cc11b8064c5a8c68baa54ca4133e17a7ee232007fc18e91fd76b12c77d064c44ac3c418cf00875450418fc13616e13224025d0cc17e96af67f1e200fea84044cc3fa1d20114192706185ffc18331d90e482c10647206fc0b90bb1b54ba061aa5d08424112013b854a92b0401f5063d459c01d90c812fe2b2179007d5a9c489dcc182d0c19387daec2d02d86c0cbc31d88201060e9af93a03e43ec0060ac2e14c60116007a0f85fc7f62f0002061180063e818a600a9645042fd9c50941825ea9632905fb8eb818261365b60e40b70b6416536421a044ec01ec1ea0f976a3cb1ee1e36bc6a65f65aa1725664e032806b0076200042e1c82014f619390019080c10bc2ef4ef642a91b042e190e0113406d6213e13bf1357f7317620a053904b400608c4b41e4183b7fd421a90b041f40290c9412373b30080076426053e401d908412fc5f66620a8ea9421904fd4ecc4b0612d1c01be062a0187c6660097647043a9cec025d08c14b46e66a8) (cond (Nat.blt j 11) 0x17220e60fb521805eac19212f9579864ca2b06a508424113d00aa03fb2a20106489c0608d80c03b2a4412713a616800a9419612a3061cda58f8c7ec182300b975604186e67463c1b163634c00c965004884595dcdcf5ab5a9d79528c23e90b36af66323a1e700a889fca815d97f06dc186a00b875604186d1ae6331b91f15a500ca742061729d2813a12c6e019ab0639418a3635437620a050c5d82c11bc1eb1b81b90a6fe9620904a888dc3f714e0153c761a040279061ac9dce00fea9504ed87b8ed069419701a36760097545048b829c79c2881edc9dbcc890bac46a156b57b00ca74004bd83f71d201148c14dc0372062e9d0e482c1fea9209054815d83f710e012f1009c05f58b89c89d07b8186e060c03ad7a07effaa4ca41fea94290508994e50ac106294026c26a1797b806e062a07881a81acf3aa0087543058a4d1e20b753180432b426c060a82fd94e506c17291c5009a05d5898a066064e19abaa590241ea96419044d8183c06090aa94d904281536420a042ffaa50424112b63557d0b7521805485902c1852941b0418b05260019352a126166100183023e23c1b470187a7aa16b007654104182b0b227f63f23f72d6675fb533109e45b17f47d18cdce5a846b06bc032a0c811af0fdc838055a57c474ef2018ab008e0182837c2a07a627c63c653a92b054d56e42e194e01 0x48d5ae80329cc8162521cea50a810fd1231ac37e00c9418f73230628c025950c16f412223172646406276a2af6fc06c17f2b5063079065a0a0713f22760ee0eda96420904fa47fea421904dc04738642a05cf190a810f73701a600bf41a68065cc3ac1de1f250a8100193b13b73ca42a053a8192c0002a595417f072e953a40b05b87c953a041964064aa54a902c173c952a0400689d294dedda402f42f206e065bc2a418e206d066a8827f6a8fea960907faa58a41fea963907faa592411e6754962b056ad2bd0dcffc193f0649c9948c5086582c11b700bb419a92eb06684186b06a062ddaf41b418b91fa545a089819ad85ca64a04ff9e81224cc02e1d4601261186b1bcdabc9f01921fea641907fa98ca41537641a0617298e810f6000325d4014a9258eccd5cbdced1c56063edbe5100b90b88a6ba064062c07f4fd9de0c066904fc18b21f100a965305aec9d03f71ce011a3148e002dd4d013818f16f573c652a0659690ac10019e875c643a0659690ec132c73200aec19772b96c18a71f43ed76f065b6172a52810fdc868041979134060dd60628daa418a71e600dc765043f7186010fdc638045e05dc19f4066ed46206fe460063b258e90ac16e937f875ca4b044a42e1d42010b87528048a04c6dff71a810689019eb066edd7290e8113600fb75406596882c1a96521906a594ca41)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1dc9fe4b058ca502c10c22b00b245000dc8f94c841b819b7001a666e6859421a0728f90ac1fe42109040066d0dd8dd03c003b29941066955e4f36806106200b754104188ab089019a6067a019ef7aaeda9429051951ad2c42a4021d4d811616990e81eca64290729ba52c122322800db819e20650e806281fe01820517320a050b42e144201dcfe96a05ade1690c681ca3e92b046cd20019a65019785419bc36a36c464068f8196600b7634043fb21e017b257c2347e8061d82f83faa5a012f0c8ea96a05458c82810dc875804fe0372196012e0758421a05aa3213a8ac1fea210904033b34182d7677616fb53d47947b56b669065cc9c0acc6f1ee45e7fa58ca4100b753604ebd8d4bc94ad1859841d90c6014e017443a921a04ba3fa484241d64e92b040336334065d01928007432304196500b74340401d0c84126b282b41a650f70087544041920065b87dcdf0c94cd057685240cd8372bfa6c173b72f7ad2e814db43ed8b400658958819a4eca54290440f91e800cb01a770fa065818e8389bb14e8bf5ca80064f54ac193f53f06687297a52c13a633a4a87fc3a053ca42a045a0032a3280a4066948dc2fd7068808f4dc8db160659860bb32c46c4687fa7342b13700b37282e12e52e33662ab0691a56260f227c0f40f31b30c1a73065f8193c0f616753887ca42a05e94df40328326 0x10a000a9405048e8fa0025900c13e30629002a581c12bf964a21b04182407643080650e982c13771255e00ab33a87c943a04c5d902813310019bb062009542304019508c10b6068c419b53f306af50a4192f3ba060ac182d7fd063a418ad3e91ee76f73921009fc4df9b8d08c03e63e4066d01abc14ed5380ff065f620932d28b0019b73e53e300b6541041a2a2ff0b64208047a9ffc8e0ed8f94ee9fe5fb41c4d80372a0e010643b17324bc202c419b042c3f876a734eda6429041d504201260e9906815ef00b873404c942e0c4201317540a0403b9066fc1ae726b0687fd00b8543042dd0420132f641920b043c479cc9a16a50e81431920b0400669cecc2b0b81395d6a592814fa4e6067e83729d6012eb3230fec85805ef028818a26a672c135736104dcdd4ef03721ce012f0065dcda8bb153218a8100bad9acbc419ff2f200eb1ba8b153a93b09982a5086013230dca63805598187c06791c98bd099c025908414f16672e3067ecbb80065f0700a96440402595041eca954905d943729960137737500a9650053dc1965066f44e403a63a8322065914f04e019bc0032a5920162e060c819f232f2663aa2e4065a1532a4a8100e8019be37e0770fa06ba41b81b019f4066c819b016c2b85a806d4e606b641913a8372a160142d7f95a3066d5937237636e289b5aad5c7b2a50241) (cond (Nat.blt j 15) 0x1001aa646672000ca923041af90043205041bbc07a00643020401d0c08106aa16802e1cc201063a4032a50c16780094302041a770b76308040258c8414324e74364e3062a418750649418b7eda93290418b277677a0096213042ea4c20100c4304041d8842016e2421c40b0438424795e71ed069cc04362e20ed853942b043ac1d4c820116c63c010d41a73433181abf065fc197d0669418bd1418710ce9c4088d48f018b3062ed44e15730ea16b7c0434069c90c990a482c1085420804e900190c841061f4bb0186d00dca82041978066801ae20b2062e0a9508cffd09c1866063d8037249410bd527009421305df95b09f0590e90196a4cb0770be28ae00066f419ff42b42d00cb54105ea018b40a506da019801950941064064ddab5a8599c18690065321041866061d8188ae801d500c1061ac01d508c1061a04f8df81860720065c002a481415419770a906ae4c0700054100042ec522d27b3f93f53fd063b02d1dd94dd042812af0b506fa64c21b050e484281064fc04220a4582dd0c201009643504b94fccfbc18e6062b89a93881a6eeda6329058c6482c185a631a0403fc065b01aae07e060e02dd906010764108044ccfa4fc4010840012280a7064d418c40629c88216990681517430a042b00060c82f42981856076310804d8e98f086c156a00fc4da4182f7fd062dd3c402a484c1 0x41aeb36a12e06abdddc806cac006ab12e1fc81a62069d880b41334ad4bc062a9606ac13f13e8706cc01b2e06ca8180284291fd9dd9dfa58a842c13633bc07d0095203054dd88281462065f42dd4820142c126875c92b0404b236f7ec00a9207042b4182d921a20b049c89c4cc9fb07a10a0b8d0f403aa408117000e92000431380064212045901ab560cf8006bb12b0df1b901ae47e639087882c11f96e766d87c921a041ae40b87108041d401d840010dc853804ae2586882c1762537621a0402588541001ae34a33737ff965a90b0418a61ab0076500050b87c5aedef41abf23706b9e54e882c166c66a06ac9ef8fa43c818300e6687060c9086882c100a2105049b07880290858187c952a041aa6952a41b0401a306bb09b40288400173f1ef952a10b041ae6001a6b47906add1dc1cc1b43c819e93a606a0b80fb06cad3731067841b7906d94ca0194c0cd9dec4f2bf46c470061a4193f6b30fd3f47418048c4844b945d882811ae4e26b0341ab4001b2907126b2d6cc18fd125ca9421905ab11b436a582010da96580436a58e012e1068cd42ba0096301072a484241653921b041cc02a4c1413bd5bd011b1c98bf41b201ee4ae06d905e91851941aaa060f8fa432620fc0764208056a4046a72418193241a99e92a7250a811ff483bc1a6d0f5539421a060e5086816736313b00ad2a4)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x136046c060c93cc1b3c5a98f24ac16790148002a5094163d0634f406e8998cfb508d5ad8fd29dfdc192106bbd1ccbac1b3d4ee567009420504bd0019081410699c1a2149ff4588bd81b2b08ee0f2ef16f4b8013f93c41b7f063f93ac1a6606bb01ba1279064d0bbc7fe9421904a9803fb25412b12761ec13b4eb4701a8063e17b02e994a01e96521907b19486411af52d013d81b687ea2e906b993ad5c14b0ee0b8529d5d1da994b246c1068b402504041652910b044d801d4808132b060897902e994e01066d594aa46c14e1066b004ef4d390192732e217640a04ea4af1ff87a369ba52c15635254be5e9001b6206c801afe06bf0cace9dc807c8556266c4fc1c00dc8728044f003721c817fb7e9069841b3f06bece919af697a52c11bed8eca5a0599e94f24ac1002ec196f0e1541bc1b6606d9018f15e50f70f834ecc02a508412ba375063e90e16c874b94e85ae063f0197a0f807a0fa0fba96421904ed5addae4ccd1c01af5501983e046fd23227c135315420a0418380b731080404e00bc06d8418ec5e00f20f320ad81d81b3f4380f01a11fb873ca2b050bd0a03e004325ac06af81aa03260b764080418f1063ed6a54590828127b43d4350cd060b05f51a4bbc8e89c773faa281001b3232a064a8bf85ed19c006be52e41a6306dac2d4ea5fcdbc41af1081bb106acc5d4c848ec1aa9 0x46ecdbc1ba4141be836907b4e3550841aae6a0642c91b054b98d52906d96948b60e950a81a52c91b041e42b1f8c0615c95d01b62167071a959c1a3a0a7061c86dc1ba0066a90e0ec50b4d914b42a05360007521204d8259484241063c96ba0e994a815281b001407198187e268257916994fd9a8006eb55b55bd31623c1bd88c03b6a54159776e06e91aa818e84a22bd4e421485d82c1c942109050c3b64842413eb5fd4203a74b300dc923047b14e41ba206885a642a05affb699024101594b4bd47b5fb6a306ef41bb7312bdd4ea4ac13f04b13f1537210a0548990a442c13ed7a8eda9109059ac18a74fa7a91b1538a72c91b041a78014fc50615f563f67d0604754b71d4dd9028114fa80081be9002063e0053d06ee81aa512e014f18e99e01bb23aa4a43e44a71be4f3067d9990dd4006de54e51b9b63967707d52e06ef8ad909d0f4add1bc9c545d902811ef3b94b000943210402a4c94173806db933ec42c4a5006420704183166b0062105042e19020120897fa590a414ed4eb1f363c060e8029908c11fa0659c400a9430050c6a42c1191fc052e72087ca43a051f51d8598052e5211b01616a48681067cc062a668087f019a8012e8becc9d5fd389bed8cc18311f26b31f31f51f4014a86b13e616988681a64c92b05e882e9902010149172f20684f90f9421640b04efb72484241) (cond (Nat.blt j 19) 0x1073848914a01bed83a962a060ea54a81621940b05486502c106f9594a502c1317520a047fc5ce0ea4868183a621a07b1084241069f81832a65c42b04394006fd16d1291f920ea50a811f806f84006fc81e16c9288192e19fb033e60da94280418bf6f15fd52837f3a0064cc1aaf5ef56a00192c1018ec1e2065c078c7073e41edd901be2062c08bc222253d374066d0dc41ba8372016be1f2a4a815f437c12d06580006fb56b41961070b91f5f941be546a4e32fe06dfd49418d0bc500a964104196c065b81b3685ca92a0432a48601073cc1d5cf9d801bbc06f907fc5d8ef44914dc006fa51e5b9dee53cc1bbd06f8ca99d84006c06bd0006d5a70e3062845f51d42a52adb95a9d8f403b6a4c10680649903723f643c47c6e646d4bb4fe42757b3244f5066f8327807553f6b0062b90c4f88206f813d91993d018a64ef01dec1f005a35a44ba061f93f13cced55e401d084810ba7218051e0fc98d15cc217006a9805a15a306722542b06eedbbcae52dc182707c72523306ad41a35060a5581985bcc8e4326c18520029cc841237236015fd68488cadd2d5d6a486810741ee2351c8d00063da4e92b048d9d690868185a421a043b29d601230a73c92b048b80577579759063ddabc6a81e58b59ddaed1951ec5b0b0719d78dadd3fc186f06d9d3ac02dd500106ed01c6e42056b068f82ac1876 0x4588fec1baf068ec99558898c1a634f7069b50e6592a42c15b106ed19a199802a501c106fcc0290c141069987f55e8b8e1d324ac10e40f406ba52b614e486c1001ca00b942080431fa068a802508041165230017f019b0381c6e063b818aa062b819bc0c192a06af0fa84001ce706fbc3857ec9d91844dc1d52e0d071b418ed062a4183f5781019af066ec0372a541062b0192806ae8fa1caa50681017e82f81c6a062d93f0183c063a818ee1e1071b01c7023906573b6a506410097413045064c9988fa4eb194a506c106edc1c630a75ea5e6529410a0419f024183e06cc298b106c1017d17c82e01c6a27647c2337c1c640629802a5c94152756947d4bc53b0ae0af1ef4e9066e49859d41837a72c41b041b2c001be3070bd7c57bc2d52fc18270709c02a5080142e06390196a269741b604fd22f272072881c7c072f1b2201af31490cfd5982911c216a58a814918c5a57896f8ff98ec037251412721b8853940b0616a58e8185a973a041c232701418e922e1a9532739420a05ce508681731940b041af027222c19073e0c0070942ac1cb34b57fd06ff41bf71b026f0bf409c45da6e42b05ce800708d7942a4891006cd41c774b37fb06fec18ff7fd62f07084de41be706e956f16d158051018e37ef7f106fd49985f019bffec421905ce298f10ac1002997801ba25b9376a7b12c15b4)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41ce352c17153c4c025948412f22af075a96ac02d509010fa842a90b044aca06300a91050614aa46c1062d818bc1c1ba2099858cc1be203b2508641ec9521906177252816780b8542804012a6640b52108041cb5622062a45bc5070cc02dd49817a20b7210804ec8489d4aa46c12b0019844955b99bd9d43b4bdc18af165178019801c3212463e069f0019509c1064dc9f81c635235a1533064ec8e149166326a166d67506db43b89fc408a8ca88183b061c41a7d189dc063c5aa964310905690186d0028e0e94868106c8418b9a54c92b041c22018e41c2b637280372a1017002d950c10758c02d94d81071a819360dc8638041c6d2b74bd06e941ce727226f2730b6421804347106400a942305dbd3a15ed8a96a4192967d7711320e0001cfc070903d98c01ba207390aad1d81ca6072901ca20a9210804192f061cd0a16b02a9847313277376d4e65796245a706bdc192767b76f134001c220f462e501d3c071a0aa4a26d413f09064a04c14c9dc9db0800dca9305406ba4522206bd4226926d4e446b1305a55a4073f4192567976d12e6751624b70bc064b41ca1426132001d28842a91b051993c55e002190841072801c7c5e3063a8192a4a85e527c015b53fc192700b7546059b19981a6e5e101d9418b572562b071e53f52f93b4006fe83b1898a84c00b9541047071b49908841a31 0x14f6076c175ea622512f4a881b6606d90acd9bc276c7b676e066d9ad9aac1abc62e62f6a3601b6007481dd0ad4ad19001d7b6af1756210779cef50c41c7d076bd2f01b6366e67606d953d41cf743f3c215aa99c98b41c37066d4e01ab81d7a4f4620072d16076f01ce807798ef10c01c7c076b92ec1b6267506d917a12312e035f24b916b0806af3315e606dfccb405b523e6396b21806ab1716ad5fd07785d761d281070e01de23b8076a92dc1cfc5ea5b1063c81b76067c018f816a675d7ea96a0418ed427fea9109047b83721d2016ad872c91b07b2a48241fec9109050800075bda8c5a5a953a4d0768d6f57d41dbb4b03b106cdca990959a99881c71181979066a5cfe1769d281073a81ca8070a9d0e442c15bd6645c34ac3256a963a071a553298a81526073c978018e8067980067ed6f178d7897901a23073c418e7019f81cbe164075f96e001d9088126f0b8740804025d00c12ad5ed4a80b87418049d90a81ce273673877a73006a997e59b5d0e486c106ca41ce973d27e27d74a631a040071ad9e44f4bc81f41da5072c41a81be95a62b8074ac1d79189cc1931528116d2a6d50a8146c0ba96580419af4bd66a66e0699d7c88b00071a04e8bbcabd50a482c12b1019d01941be407498bd81e0196c71552112a150864106d84021d51816bc019c41c63641969075062493f96f01ce1) (cond (Nat.blt j 23) 0x41a6001bc41b2d4e5072c5bd5f941b77eca9429049ec192646a5242b1537fec9429041a795376b663d0619c01b267946a4a123201c06dd55896c93d0bb40072f81c7c6ec1b018b85b06dd01a0d959a48a9d870a041a77081b275346be6ed201af52a50b436d6ba2b7076dd706ca4a90c8d506cb4ea801ae665355e42071c9bb1c88301ba46b5b9d990c57806bcd7d8ca0dac1de9076d49f026bc06ae4f3ff73366f074949f81aff4bd7bb27d001ce652e401a204bc006adb9ca6bc6e06636643835762ab10206bddaa01ab12ae52d06de5ba4bec1af12a15f40b03696b81fd076cd1215ec9f4dc4dac0072e06a06a5b986a9aedafc036a48c100dc92704766057366133d63f06ad1306db01801d6b071f81c6a1fa00d9832040366148100da85205b941aeb27b5ee6b2349e8b2740dcac2667276073f4006bd92d1ed09d001a36bd00a962405add8e95b58edacd0b0fd01e31114ae16484281067a9b850a04017f6bb077f01ae55e8da9e42b058d824ae067c89c098ccf8dbcd90d88017d26d1fc004210505fd0db4d98d8000719c1cf56b517b0c60689cab01b3f2a75722a32a506c8c1aed36506bd4bbd59e1d7252c106bd8fb18b0aecbfcac9580c802d4ad0b841bf2001cf31796b3101b3d0064323040190c94106dad2e81b6127f2b2073f41cfb7f706bccfa4da0af40075f1ac01cf0176 0x10075321041d2766a121122075acd0a606efc2cc481b89b801c2706d8d2ccea9ce5ad5aa1bf01a89ec1873fea9219055fc07331f9077cc1bc1881c396b11d8adfa5cb01e2b19aac0361d4810738027383f36bf4e306ed92c072785a906c800733073ccbb41bb90ad065a464ad57a5a8fec9209041b6e6fb062b01d6a5fb2bdca94209055955e59fc01f475ab1c9c1e26073f81cf07e4070d02ea58e010b906dc41b230c188473306ed4ae802590c4157c5caf800699d3853b01e7c007c1f9196a8723078881cfa06db81cec074a9f801c300b60660728802a589810a720029884c12c1d666a106df194e442c13e900a9101043075e15d8acd5a8c2c1c3c065ca18b286c1001a4ba98b51f81c64249e0021909417e9007a1ef116a06fb077e81cf206d99ee01c280ae781c7a07306eb0306d80019084c156c57857106ee58a9f9c6001d60073881d20077e01c0b3310d9e52e54d884281535479007901cee06d881b6e064e09941d38070c01ba206e991e3b6884241071af63aa5a810dca96804037288c13bf061d0197406283613a8ac1658421a04eecee99e618f28ac13b7001cb8073d81dee2a9069992bd9dc19300053102041c27a94310904ed00190c48106d854f0007398e071a975a325ea1baca841dea073c81cb453a674653920b041b25068ad9c99a8706cbccb460c8e0ec802484141))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x106f9819b0065f819ac073b81db0072a01bee5818f0081be44366f706af90e50ec1c3c07e067c018fc001e6d074dc1bb35ab52e078a41ce73385be063c658e882c1963a21b058e108681d76ea4b041c73436073fc19eb07975d843a04076f0789c1cfb07af080096325041a2a06a8819306e6076a168614e58ac16fa2e7001d6076c0708978c1baa3a8070b8019504c10719c1e2f5a70798d3b41d2d075941e23073dd5fc1e793aa0b5410805ab81da400b6424041bbd0d38d4ac1aa333552a5eb5bf06a96a58842416e0068915ecb89bd4022d077ec1cb9076e42d884201068919ae58a906c1072cdbcbb690424100a410307fa9042414247ee071e01cba7b61ba92c1066b402260be381e6e075e847ac06ec02078e01d22074c1ae41bb45818a006e901b3668fc19f5a901d5b73b62a492e90881cb8065066076c818819ac071d9c001d33225341da70a40b03ba76373806dacbedaf5af83b15a0cb8c95dad50a81077327001d3173d2c1e6b075dc1da537c0ae6b520ff9d8c1b692f90dcc802dd90c107181a983a5594cac0074bdcec63fc7616b30799c1d2d241e69075d41da33b613737a0c02ea50c106f88398e3d3c16c4b9c1b78129007fdcecbd42a81be3061dd6916c01bdae0bafb2a4864175da94a041da963e4b3073941c232019a5722001d2a7367381fc6ae079884079901d704a7 0x1397994b1a8819ea077a81aec00a96430402995041079901d2206e801e68074f04841eae532076808073f9cf4906f981ca84fe00a7403041971065b41de907784dec1aed5e04210d481c9d485d02c132a63006001eb41ae97f356e965a40b05486902c106cf61f294a8157801ea455bc56506eb5c841da106b955ad5a807a8401872116f14883ccb99df52edcd4307289fe0eeffa9082412ba4ad575076dd2841ae53f9001de67a6676065e8197c076e01de006b91bc0fe1bf83cc07a526b35de81e39073dd6e41dfb077dc1a633096fd217d4b8c01d9090133a36d6a936a060073c9cc41c6c07189e841a72061d3b69086414a47f3069d650a842c1072e01f819ee0c1d720ef875da4b04fcc1cf94a306101e801df2077d81df87e4068893dd5cd5ad3d9ce194a81067cd5e1fcdcc0006f881be6075b9f880144077d41e31073bc3b96c01bed72a43e6e72bb62c0042102061d328ac13a407184ec00077b01a3876f078b81cec061b8186406ec81c3806ad1636301de41d6d078c41d25070bd6b41e71078f41d3b5f04fb5b506edced44077c53c01d2909bc9894d941bb1061bcb800074e81df006fb01c3a53607a481c6400b76220407762c1c2c5ed06ed01c72078e96c81e6e4f8074e01d70075d81e2a073a16a94e14dd7e085ec06ac01aa24f006eb16b0186252f5a907391c8c18304372ae) (cond (Nat.blt j 27) 0x588c1d3e77d7ed341ef93b0739007630204525a943101f01f6a58c4241073c12cdcf959c197862a35dfc07ed07a941d7907559456f39d941ef962077a281ef67360c74ae07a841d3f13e73c528073422072cc07ec066b8d7645ff7794ad074e9c541ea4075e01d1356e07be0907bd5cd401d8c48115a87fa990a417a14ea079f81d3a13b5fb73a066b908dce10ee592882c106ffeca2090407bc0709418bb5fd06ffd7e18e508681470066a83721460101f90573c5f77714a506c7b9079e01d36066902062e018ae071981bfa067f14c81dfc01f8c1c795f7079dc1d3506b11ced7d9dc12903077d4196b7e0074c5990c7dee12b19e5a801bfb3fb252a01ca9d64ea2b054eddcd7f807b606bfcc8c1bf90729c18b53f94aa1c07e0239247076c1589c0687b5079d01d32071d97d018c85a166206bf01c81bf8062d04b52a59d9381ac9db5ef50c845795222ff320738621a041b352770729c19ff864c92b057e80067ddd6190e81943a21b054d01ca101ee81e6e074b1bbdff9d0054212056941de30629d3f41bef009f81dac7b8510cc181eb41baa079b01d2a5eceda9649054c466ec7fb4e57eb57b06bcc1cb7077d5d904a952109040254c941066841de706bcd09cce968d6901b670628ca072b40077d1ed1a901dbe2644f85a2ea421090418230669d2e01de542506bc40076981df27b2 0x4033b2b200ce9fc40339eda62190402eaed962190403357e900cd3b698824100b97b658824100cc0ca802e232100186a5e40018697760018684ea0018674a6001c220ba853804006189ee8006185ecc0061816c40060fdde40060f95d80060f02e9cc60100183b7a40018392b9001dbb73900183a22300bf403b698c100be85dc0060d1da8007bfd9e4007899cfc0078952b002f500da832040060b91cc0078847c40079b19b00079adbec0079a8bd00079a45e40060a869990e90c517906c890074a9cdd2b0e09bf9af9bbdb947adff4ca81d2c06ab17d0a9419680018290799c18272ed603a069402a48181381d284aa3119c7c5cd45dc1cb06bb078f80258c8c10b800a92040402a581816e91736ba7f87fc7f40749c1c6f32300a6304042079801e3e078f01f367aa066c92d0197a53a3362bd6bd2eb26f07d4b977c4a82674ae2fc23f00182107895dadb8dde56e81d4c42010075312041835061ac182f006310105d9c1d385b4339068ca50b186c10ba53180418f4001f76079cc214c42016a4001f6c282e85dc6081ceb06a95ff46ddac1afc0141f6b068e86079a81f3f00a521205af40328c94100ca525041963060941e2f5ae73f0059450b506bb85c9ba9aedfe01ce60dca2180418a300a4212040329094101fc01ea807a901ca6075f01d6207806c65757245da19c41efc)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41d3c07ea802dd890176872877807a85dddff92cc19f107ca41f232716590e442c106f36d06bd81afe00da752053fc1e3d061c0dc0187a06822c002fc5bc2901ae6141f6800b763204800ba6360402a4c9c107adc00a006b881ee20bb16b2bd07f201dfc0662f746b76706507de019092280a706e801f6a07a078061fc18a3061ec1dae0769018f85305cea81c322b32e853607706b06936072c2be85a972a04bb9c86502c142406f6b949cc8afcaf81ee252f2e40688019fa06f99406e73a621a0400b716707c06af81ebe06ea040622f376306df01d01f6a07a801e686fc00b8634041eb32e823800a952504ab4ba56433067d18e81ebe007d02d05901b7d06de48842841f24075d41d772fa0629c9f41fec07dedbe4e94db81e7307fc13e01a3707ad401f30b316306df08802075d0be49f053a4002c9c142072fc607a06e2b86b200407a91b07db81a5a077c87c42c45841b7a72f1fe07d06dd81c1cd8fd019be6f63a200a9427041ba3460061d018700094212054a01cc1ab6075e018ec524076882e81eb62bc06b0616af0b832106988ad02d13b9494ae8188c9c0077bc7b82b84f81b7772c06d7ec7027336b3066ec1e3f37f43e061c8aec1d77007b42b44f41b7677272b1fa079072e9ce48fdd8cdf81871066f01da066806c8003615f900d818c4033f060e0033e3ac00cf769f90ac1 0x41a41e710ba07ecc183701406806606206040906564191b85da64a041ea5074a4037298c107a995f450c6d47f1fc825bd47677a0bc060e01e2406de8182407790186c2fd012065072cc18a87f662c01138c401ea40e21ae7f10b74747f2a85e94b0418a6072bc2810fc07da0d407da9ffc1bb606ec01de47fd0799818a5fea6219056e018ac77506cfc2dd9f01837461201e2d01175360806028d4802a590810768d90e842c1643a20b06990c424107ea81fa6061e01862079f81e64061fc1df4078a16cc0372148146b06d9c1a21079e46951b42c418a61aa07d8c183106ce61cb286c1005641a2300707bf00281f2700b07ad802c1eb900c0a900b07aec02c600b84360402c1eec00a07cb40241ff200807fcc02c192200a0648c02419240096bf008067a801c19eb006067b80141e7100407a8000c1eb70020a7008d43a05e02d1654a0ae3b93a2067d41ab907bbc6062b018a8076ec1cef066ccedc40ddc82060063bc1a2f07a9c1ef1067dc18210760030ae501c8182c06ba01ee40a9003985d883b7067cc246b4d407cb4a9800e50c18ad062a45d473b6481c130a877a060841f28081bac0648019f46a707690182836137306b077b09c41bf601206081b77907c941af9441b83905d01f2b73d0818a822406eb42801c9cfcdc4dc1d8148cdc8dd01deb0038c5cc53b4067c10441ba8223) (cond (Nat.blt j 31) 0x100718182200714e064006113b00181d280070a93c1ac01cf0b10a15578001c29cd6f00060a53018a600606a00feca5040181cab006073880181c3b00a0ae07a079441f0d0645b20091c1958d40201901dfe007063078cc0181881d6c0060ff005120005181f838c0142981c818740040a55bc0030a406a8800828d60030a007c681fc1cc1a81d41ff007fb8184e07b9111f100a962304183b23768182d203a9d24183f4b10ef0629cce00081ef20031260020a0e4007a06f20610207e94183a06fc438c007a07906d07606f50190507fa81ebe1c3f003aa584100da961049061bc036589410e422f0e7060dc1825061fd53304a9001901e01841bc1a41dd00730cb069d96bc18663710b40f00ee074e81e206200fa070901eb6061a82f3fa588641064e418f0063981ef52af2ae01706207639007ad111c25ad201d3807088007506f341b5d581c81981c41a003a5910107f89307ad8300964260418687e47ff3d7a928de9c3a41865078c41ba7060c41df1061e4ca807dc06d681c1e07ad0182b1bc7ff061b039528818200608aa17992c1062d01cbd0ae46d008241bfc081fba060a8d01b401bd80661c1801b81a8184a241ead0ea9648041a6c5a53670aa0e60e4077d81de05f606181aa41c686ab4a17b5437610a0418ea064bc18e60096103041eea2a42782a37a8003072d40081fa1015 0x100308614bec00d065ffc0142f5b60be801441c2cca06078bb40141f3e006077064b8015f064dc01470720055c197a)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v1930]
      cases h 13 14 15 <;> cases h 7 8 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
