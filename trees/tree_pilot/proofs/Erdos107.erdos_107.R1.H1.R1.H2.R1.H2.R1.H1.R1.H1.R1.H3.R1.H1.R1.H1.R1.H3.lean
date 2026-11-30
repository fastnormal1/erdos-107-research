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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,true)],[(837,true)],[(3567,false),(1930,false)],[(3567,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x403b721c10049c03b72141002cc03b6e101001b003726101001a803726081001a003726001001a003ee600100400fa980040000003f0402ea61010029003b6dd010018c03725d010018403725c010018402ea5cc1002c403e61d41003b003b71941001e003b6d901003d003f25881003c803725901003c003725801003b8032a5981003b0032a58c1003a8032a58410028802ea58c10018c03e61941001843900326194101f07c00b98650407c03e5d94101d0be00c97650406c1d802e5d94101900a97650400b300d87630400b100d87610400af00c87650400ad00c87630400ab00c87610400a900b87650400a700b87610400a500a87650400a300a87630400a100a876104007f6c0261d941001f590098763040000008f0403b6d5010140098757040480261d54101300b96560407002dd950101a00b765204060029d950101600a765204050021d94010018403b7114100000007c10098747040000006f0402e5918100180021d91c101e00876370401801d94d810040076534040000002f0401d94c8101d00a54340406c02950c8101900754340405c01d50c8101500754300404c01950c0100000017c100edc250402c0325898100900c9624040000000f04021d88c10070054326040000009f04032585810000002bc1005431204018014c85010040053212040000007f0400c84081 0x4012a0dcb5380402250b9653804022e0d7653804022c0c7653804022a0b765380402280a765380401a40c974380401a40b974380401f70b9643804023e0ed543804023c0dc543804023a0da54380402380ca54380402360ba54380402340c954380402320b954380402300d8543804022e0b8543804022c0a8543804022a0b754380402280a7543804022608754380402241e607654380401ff0dc96280401e20b765280401e00a7652804017b0edb42804013c0b974280401af0b964280401750edb7180401b60b765180401b40a765180401a70b963180401b007653180401ec0a543180401ea08543180401e8075431804017d0b962180401a607652180401e90c932180401e70b832180401e50a832180401e30b732180401e10a732180401bf08732180401bd0b632180401bb0a632180401b907632180401b70a532180401b508532180401b307532180401b106532180401af1a805432180401250edb7080401660b7650804016407653080401a00a5430804017e085430804017c075430804013c076520804013a0765108040176054310804017b0a32108040179083210804017707321080401750632108040173053210804013b3c03fb71410021000e613800edcb50400e400edcb00402003fb6941004c803b72941002f803b6e90100000033c100fed9504012b00edc95040129) (cond (Nat.blt j 3) 0x1009b7fb64824100c83e6188241009a7fb508241001ef2e50824100bea61908241007dfe50c8241007d7250c824100dac8fffb704241008f7fb644241008b7fb24424100bba6194424100c9a61d04241005b65950424100ba2618c4241008c7fb4842410018f2e48424100bf261c8424100b826188424100b8c3b6ea201007ec3b2ea201007e8372ea201008e03b6a6201008d8372a620100ae43b6e9e01007c43b2e9e01007c0372e9e0100acc3b6e1e01007ac3b2e1e01007a8372e1e0100ab43b6e9a0100798372e9a0100b84aa43b6e5a0100afc788372e5a0100a943b6e1a01006f8372e1a0100a843b6e9601006e8372e9601009f43b6e1601006d43b2e1601006d0372e1601008c837261601007c032a61601007b82ea61601009c43b6dd601006a43b2dd601006a0372dd601008b03725d601009a43b6d960100688372d960100b8c3725960100a983b5d960100a90371d960100a883add960100a803a9d9601009f8369d9601009f02e9d9601008dc3b6e9201005c0372e1201007b837261201006b02ea61201008bc3b6dd201008b43b6d920100aa437259201008a43b6e8e01005843b2e8e0100580372e8e010088c3b6e0e01004ec3b2e0e01004e8372e0e01005e032a60e01007ec3b6dce01004d0372dce01007dc3b6d8e01004c0372d8e01009c437258e01007c43b6d4e01 (cond (Nat.blt j 4) 0x100ac7aa19524100abf2a19524100ab6ea19524100aad0a3e619524100aa509ba6195241011ecdbffb724e41011e4db7fb728a41011dcdaffb724a4100da7fb6a4a41011ccd9ffb718a4100d97fb658a4100d8ffb618a41011d10c3e61d8a41011accfffb710a4100cf7fb650a41010abe61d0a4100ce7fb590a4100fb3e6190a41011a109261d90a410108a61d50a41009a769950a410099fe5950a4100996a5950a410098cf8261950a4100ca7fb64ca4100fdbe61cca4100eebe618ca41010d8fca61d8ca4100fc261d4ca4100ed26194ca4100ac7b650ca4100abff250ca4100ab44b72e50ca4100aafea50ca4100aa72a50ca4100a9f6a10ca4100a972a10ca4100a8fe5d0ca4100a84ef261d0ca41009ffe590ca41009f4dfa6190ca4100fccb9ffb72864100fc4b97fb72464100fbcb8ffb72064100fb4b87fb71c64100facafffb71864100fa4af7fb71064100eaa61d50641007c4dba6195064100e9a61d4c64100f84ad7fb70864100acffb64864100e83e61c864100d93e618864100f80df261d8864100d8261948641002f72e50864100dda61d0864100cea61908641006ee5950864100eb4a87fb72824100eac9fffb72424100ec0db3e61d824100e9c9effb71024100cbbe619024100ea8d9a61d90241006b7e5950241006aea5950241006a4c9a6195024100dec9bffb708241 0x693258a810178613258a81016fd53258a81016f54f258a8100eed952e4ac1010d610ee4ac1010cd90ee4ac1015be1ee58a81015b616e58a81015ae0ee58a81015a5cee58a81016a21daa4ac100ead952a4ac10109610ea4ac10108dd0ea4ac10108590ea4ac100ffd0ea18a81014e21d258ac1014da1ce58ac100fe610e58ac1015d94ca1da50ac1014c21d650ac1013d219650ac1014b21ce50ac1013c218e50ac1009aee4b706c1015e61ecc8681013aa18a506c10148a1d6486c10139a196486c100d9d952486c10138a18e486c1013ea1e50c681013e21e508681015a5964c86810159d960c8681014da1db242c100ce5953242c100ecd0cb242c1008c6e4b042c1014ba1dae42c1014b21daa42c1012b2196502c1013921d6482c1012a2196482c1013821e548281012fa1e508281013e4fb7fb72a641013dcfaffb72a241013d4fa7fb721a4100f9ffb6a1a41013c4f97fb71da4100f8ffb69da41011e0f87fb65da41011dbfaa5da41013c0ef7fb61da41013b939fb721da41013b12a3fa61da410138cedffb72964101384ed7fb725641012fcecffb721641012f4ec7fb729241012ecebffb72524100eb7fb6a5241012dceaffb721241012d4ea7fb71924100e9ffb659241010f3ea5d9241012d91cbe61d9241012b4e87fb71524100dfffb695241011b3e61d524100acfea595241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1dce985a040636bac985a0406f7bac965a0406f5b8c965a0406f3a7c965a0406f187c965a0406a9a8b965a0406a7a7b965a0406a587b965a0406bd5b1edcfa4b0405afed6fa4b0406b95adedcf94b0405abedaf94b0405a9ed8f94b0405a7ed6f94b040674987f64b0404bbb65dc4b0404b9865dc4b0404b765dc94a0404b565da94a0404b365dc84a0403adb95ca4b0404af865ca4b0406a8876c94b0404abb65c94b0404a9a65c94b0404a7865c94b0404a565ca94a0406a3bac964a0406a1a8c964a04067fa7c964a04067d87c964a04067ba5c964a04067985c964a04067775c964a04067547565c964a04066e876b94b040471a65b94b04046f865b94b04046d65ba94a040625a7b964a040623a5b964a04062185b964a0405ff75b964a04063e876a94b040461865a94b0405f6875984b0405f4875964b04063bb7c963a04063987c963a040632876b93b0405ef85b963a040636a7b543a04062c876a93b04063287a543a04063075a543a0406265e2876943b0405e0875943b0405a4865943b0402ffb94dc2b040423654dc2b04047db43dc2b04047b943dc2b040479843dc2b040477643dc2b040475843d92b0402f1b95d42b0402efb9dc42a04046f943ca2b0405ec876c92b0402ebb94c92b0403ed654c92b040467943c92b040465843c92b040463643c92b040461943c42b0405e3 (cond (Nat.blt j 7) 0x1431c20b042a18c60186dc43a04000dc9400489250f086c143500fc07d99c8ab92887f11808c8c55082814790542108041d8c4201921c20b04ae007ef6e3edcfeab0406e1edafc9b0407eb6bfedcfa9b0407e96bdedcf98b0406bbedaf98b0406abecaf98b0406b7edfcb8a0406b5edfca8a0407286b3edfc98a040726ebfc98a040724dbfc98a040722eafc98a0406e06abedfa98a0406be7b5dcea98a0406fcbadc98a0407b16a5edcf97b0406a3edfca7a0406fcebfc97a04067fedfc87a04076c98eda7a0407a7dcea97a0406f4badc97a0406f2b8dc97a0407a1675edcf96b040673edaf96b040663ecaf96b04066fed8f96b04063fec8f96b04066bed7f96b04077cc87f96b04077a736987f96b040665edfcb6a040663edfca6a040779661edfc96a04063fedfa96a04063dedfc86a040773a7ec96a040765dcea96a04076ab87d96b040768a87d96b040628a8dcb6a040626a7dcb6a04062476287dcb6a04076087dca6a040763badc96a040761b8dc96a04073fa8dc96a04073db7dc96a04073ba7dc96a04073973487dc96a040737ba8c96b040735ba7c96b04073372eb87c96b04073172ca87c96b04072a87ca96a0406e7728a87b96b04072687ba96a0405f1ed8f95b0406be987f65b0405ededfca5a0405ebedfc85a0405e9edf965a0406f3dceda5a0406f1dcea95a0406ef 0x10a87438050dc8428100edc38e8f218a814f0010f4b94384a013b21cb246c10bf20047e7a462a17800dc94605d7a10e7b85dc4b051fa9f725281b8dc94a04e00b8750043721d6015be22017006a0a764280696dd92814a872e6e212a643921b044739436210a068edd8a814e3017fa590842413429508601854c92b0553724a811a066801bf57c4186c0087545051a11f1ce1bd029d0c601a5b743a04db7dc94a040210c941843921b05dea61084241fc92109043b5d0e010a7421805d3724a8101bc5a9c4f4186046534f416d50f5172d6e9565060f04d52a5b863a051d124284d3f0aa94569bb612811c1e12a53b49ee96e10e81b84dc2b05d6108681658421a0540631618f64ac1019fcc8cca520a7631805458c828143101b98183543a009432505ccc03b6618113012e00ed874043b61d6016785a642e875b94b05bf5ae54d4182c125a5b864a0519029d90e013f776dc94a049f89e3250842410a64218069bb652812614b900c42030418d459082812f30a7510804053700cb943050a8032550412f723122f3a16b16ab25fb529cf8c032500c100c942304cc4c2e52e34b72886eb865d42b05886502c16750a8621805487102c186dc52a0404210cfbc8ac5e599c3b618e014406a70a86538043b619601653942b048a08f9299180032480c100c92130594e486c10753108058c6482c1)) (cond (Nat.blt j 9) 0x163e07aa54b92b05f94e9d9f5a09185fc42d81ed80ae0a90aa018f01e0e999f19460060d99e8036e184172b47131ddc500ed98404182e46a1b84e4060940372e0014f7064dd1b49a49adccdce41b124f306a0b206b50361d0e0101ced8dc1cce859dd443b36f00a6543052062d51806732086b93d09909b17f00badc65a06a37196815f70eda878048a80062c07ed5fdc8519c03729c81a76c92b04182935ffc18fc0dca43805da802a150410af06000ca84404da7dc85a047fea1b24ac135ca9d5218ac16f30075423043b21d601874c92b041c982972c5f8062506136f66500cb861050a1ff803b660017f300a865605bfa152e4ac10a3518bd8ac03b21481b86c92b0478c03b615810ef56c6e8621c90b04e54dc62a045d0077b45086e42c13c2948f9c984a828c036e10410720ac4e57710040bab64c92b046cc04604ac07642180405f44018bf73076c4e0753b92b0418c1b18b4fdc48c183243d652a6df2192811c1cc2dd086011128fe5884241710dd8868100cd215258ac16b91f7014f1fdfe5084241421760b0403e5d14100974220405e73f77bb00db87304032e48c1062b5e85de52c52ce94ee4ac1a3b872a054537210a0429c8420100a5302043b28c2013c1d88420100a7624069dae52c1537642a0495037219601862c91b0619324ac1a7d862a042a190e011344b827223e73e (cond (Nat.blt j 10) 0x584ee2b400da97104032a5d0120037294812018fc0ba7528041c9f8003b6950153a962a05d795e1ea018018418c1903083c018707fc06807106907220ac8ab09003843b83888d406bc00ca75505eed5d437294e0100cb9130419ba061bc3f218ae46c153a862a04a942ea1d6012aa06a06906181ec048ee3729681a72c91b05ce20ee9ca8101ed9ae9e9001950941066c80194c84157a5720649cd7aa13228e12030f44324842010f22794b900da765049f8187c5b6061d4037298815e7a62c91b069d364ac1854a62b04f7801d90c015a927d5ad449dd25e70f11b90dc8648040064c5587e6150a417a61b607c0159c02e1950177e063edab1dd819a50b87528043cc01d50841007532105529d8a8126a4aa2705ee5a80619d9b01c52a74c92b069cf24ac1a76c91b0500ba7438042e9cc6013d5ec01d8c40126e0ba87480499d52a18a8163a0aa060a8c5d882816315f9862c90b0469837218e0101de19d01832060d14c818a500fec970529c299ad418614fb47f00da97604036a58c10ca9658051c0032a48c1854a92b04372a16012610a9a7d965a05db1d52e4ac16a15250bb06b67923d0b875380418d5c8019508c100964210402e509413b12c02e9958127400ba75405e8403b2e9016e61c02ea18410c1d01c01d5e0b874380407f50a407b0bfa3b862a041832b7dc86a0429c0 0x15e5063a4187d060fc183bb7d965a061ea596817e70dca87804032a1541060d4021508c10b3a84c92b0499c5f953720a8117f863c92b04712c17d0e00ba8638045fc6c50c5882c1ba8c92b06087242c122e53a821a0400792fd0ba8438050e18868113e063950e08428173ba82a06a0b246c1001a55dc18f001ca111640ec7f60c25e63603366f800182b7274058c3adfd40369d5013fe067e4369d0e0146f7630e000dba61041860068945842f1d904b90f1798196327c27e23400dc654043c03bc9cc3b69ce011696f07fe1353f4a7b643a04a869ee19681a73b92b04ee43fc686d5324ac10ec85380418b5964310905ca9c980372d4010a53108043f0af8197f538621a0599df8dd01be1ff02c04d1189ce048819b54305ba302f02cc183400cba61045065b81d002ea19810b47f02ee1780a3070064d49b89c81d05985b82a1d4e012250e207472b00ba756045b5dc83bc9e0580bd8499ef85dc3e59897f03e02d000b80629c56bb089ad6c4280ca5fbc06f2184b82d82dc18a611ae8ba8036a1d017734290bfa7dc65a05fb1fc03c03a56a9bf9be8b88ad02cd7e004272fdba3c92b056b1db09982ec06ed062b84a50ddcadcb419ee7bf6f56f3a54c92b04036e9dc100dcb720590658c39c032dd84100db76104ac2ddb24ac14ef00da767058d17b819c18ed00dca700403729dc1)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x14f20ba97580418775b93b3016a8466813b7bc0a37b262a38c062a99907e82cc3b69d601065b8689facadd54c6efea5d0a41061b007a76651387b92418a71a00a000ba75005f82dd324ac163f1f506a982b8369d4e01007532305f94ac46fc1935063842dd0c6011a21b60fd6a27b044ac83721d20137312b873c92b04700193d77f063fc6ed3a41a2b061d58f5f84ab5f066c04b56cc1e1e9c18002a5d5c106899d0658da5fe57e00cba23044b8528c1cb84192f062f418bb17663717d0074321047b07d5eaa1cf28ac112536d0b873180407793c6b1d5258ac1061c8187a48f76e01ddc187b12ffa9642904183e1b24e006888186c581a77fa9621907faa58a4100a962507ea5882412e42b60601c5ad8b1d5324ac11e11ea0dc7538046885ad4dd8868112e085310804d8214ee8ac177901db0183400cba91041a3a063dc186d2681e887ba95a07ea484241761853921b06e32a56810dc85380418603f201d9441a14af067c4183b6237a7273146067b59b4193378183707a76d62706999cc42b0197e0f754a962a0475ec063c018a406198186224a7f02cc06180d0bf389d960da8658044e8006199d885f92b019ee060e1881e909c3ea550a4100a97500419e86686ae064b99060c81d587680b0069842c58883e019270a20eda53804d95cac1829060ac19780f14a5754a92b05d4ea4ac1 0x16d01818e8063982d85ac51c2d41a3d5663701079daa01f82c4ab40371d48170ee403b5d50116e73a6f4062d83a07c47f84c47c007eb65ab4d0638c03619501068e4db038c18bc0ff063904d9ef802a150810b10b07b517b56330d9763b2968106885480d8039818b452e0e07ee7f0224532060981ab9063a89d61f7296810ad87ba65a040361d0810ed871805cb8386e9b24ac13a5874b92b04cf21e98868172f07421080448849018aa0018e30e83419fe7ab171314e4372996010b7062c03cc4944b81abf12f6a02ee2250aa1762273360b67e60a71711723b20a8281aad065a818bcb7dca5a0418690c3fc18a72601e20a872b6e5086d08945a02a88a08e82ac2b02b4ae82b801263aa0af0b01e0065d02c42c82cc02419fa0b4062b43c19f4cd4bb41e436a10e011b1ca8f96b050e1882813b8062888ed53698a81725a62c90b04066f07820d2e70018f4063c99b81dc59cc1682e63a81c0062dc2f1ffc2b1eece8c18a50e812306ad04919f55062cd02c6b19b512231ddfc3729d601067ac5904d04d42b8369cc6011296b30878c1963063bc4ec31653a50fc10dfcb8c4e9ccc0062d04801ab112167a1286b277c067a41b59b9fc9ae19c87843d44b418aa85a964a0458ce8c3e836a1d60137c2e01376ec01eb42d8f141972287a53dc1a390628d9adfbcaec1b41aae5ad06311d4e58ac1) (cond (Nat.blt j 14) 0x12ae10b30e4018e44fe590864120975a864a042b00a86c94b06e1b252c173a862a048843729ce01062f4b302e9d4e0101a364067c419f567b765738642a0590b246c175dc64a06d77192810ed7538068ed50a810b5410804bd0e8018b47ec3b4a75c94b06eb721e810ba7418069f6192810af001831067a419ed0e71e242753ba92a05ceea4a810639c18bdb5ca92a06df2a5a810b52108041aba064d018ecf965219041929324069c01a6a24dccceca2a40bc6f700182a067a0e33117c0678819e6069d598818fe33873226600ba92304032a48411ba422a9fca2a04ff5ffc03fb29c143faa486413b9377369061ac9f82943721ce016f076a5b40b5fa9421905d72a528100a954505db2a52814a0063fadf2a56810076426045062b0985bb032652660019217fd06bf86d5afd4d41ac1a3c37532d0fb1099018e9266417f42cc934fcc63f72767f56b71c19a9064f418fb205279062a4372532b0b5066d49e9cee18a8126401fec18ff069068e8cace5fb06bf14ccdcc37194e0128fc01e9be89cdad018f8b7dc65a0419fc2a60ca96480419381b06ba23f2610ae3f27f0b8ca96a042e190e012720f406389532a4a816fb542ca1b04037194812762a2062f5400ed654042a8e80000fa96306a594ca412fd060c40701a33336366068b43dc183a0e77f63be0638048dac1ee86815a1136a (cond (Nat.blt j 15) 0x5006ec438c37190e010a10dbd4fac032194017340018b9065e4197b068fc1ba10bd3e0069c5bddf841aa72f50b645277f6694c1f818b1062b4681da54a85c94b041dcebd4da9f721a8127913406ae819630a04c50693a9d724ac106a06507806290198906c1ac0ba8538046b14e08428101fd50852c91b05ced94a811a8b6dc85a046981abf383b594a013e15211ae7c6c5cea10a81061f01900062b419b1069941a696eb7b50b12e977b5cf5801d95041066b019aa00754220401d509010ad1bb0b270bb419362429cbc61cee4ac1873a92b05db9ce150a812ef061fc187b16eb85c94b05cee14a810085213045ec5e8036ea0413b51a21a5064061d51c400698c0372e1013b147376700b8732040061fc1a3b2bb653b92b0418be0a23a5068c8bb8bdc321d4e012e000dca8605a80eb0037219c100da863049dc1ab96e47b81e423bf96532904afc78018fb4a754196b523001878068d194f24ac176506e901a3176137f0065317041a641e87b007a37d068a81a2e6b436177e2b276233653e87dc65a05e9cbea1d6a52c16e4061b04ece901c4aed890581c90bb73d92b041a7671a75dc84a058842c91b05640f13e2b9006521104b07521080429d4c201a75b92b05d6a10a81060eaea3652c1001a267382b1067371067f81a226a8772063e002dd4c01b75c94b0418fe0b75308054d884281 0x12853b2248cb7f96b050525469b72c91b0419605614edcac10019b2066b93faeb71d681279068847c69771928100dae8edd0a8137d2407695a306b9c8dcdc41bf3401a2773d7ad12f432060cc1abf0b30e75b75b35e91e6538742a0419381d3f0df0da08066b09c54e16d019fc004810dc4b50c03e5ca5d9da06e63d36c06b846a9685cec1abd06b94183106da01b2706c959653a92b042c05ad4f09f472bf00b875404db41a210e31795b35af2bb1e20b87428053ebe614ca41007421304dd8d894ea1ca81066949a94bd6b419f5001a2406cdc1ab806af8182a4f44b8066a81974064c01af683ba62a07ee108641fb85329043b614e014c206dec50002a1d501228067e0d8a177192810e1001ab0738060893c93b818e200ba8320403f2a081493a20e990a812650bd0b387dc64a05d6a5928100874260458c21c84201fca7219040063c5cbc3a0ffc3d4fe0385bc4032a50c1541b6156e06aa05c41b2506a99fe0cb01be506ee03dc2e194e013e60086532042a590e010a9252fd28c197506b843b61ce014aa4ac56656883b652a042e994e01282148420107b875b92b047d138018b052e9b252c185a642a040069f45981b36069e41a7b7237ed062f418b927c00cb86706e3729a81875c92b054f14f81d194b246c183a652a068ed94a810dca8380419604b24ac0ba87380400e03e37e4))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x112d0678dc3868edb724a810b6210804fac6a0d901a2f06885b4f74e906a845982ea196011a116e3c0372a54116a2684eb1e90019a07069129c1ba506cf0186c071cc371d0e01742c91b041cab06cd9cf724a810d73108041b36068c18e550a8106dc4edc1b3106fd8d77b303cdcac3d4196f53f0d2f45e58f44a18fe172a528117d069e0f84ef483e2068985fc0065e41b3117d0f372900c942506177252815e53b30ef065ad4ed58c1b6d06ccd0d41e858214f24ac175dc92a05d7725281126069cadf721681067fc5e21b724a8146a00ed8640418b30e3014f019b206d985b42955992c9f88056353b066c4193b0b200ca91304c821cea46c1482881b614a54e3fca9549043b60ea54a81067dc03254941b7dc95a054c41a670b75208041a700f5652940b07f2a5024101f9c03248541144001b2a064bc52f5a92c91b05f90024840810dc910804006dd13dc03b6a1010eda838041b2406bcc1af50b6875a92b041c43b94a13f03a01f1de96e01f407797bd0649cbb41b02801bac5b906bcc6f01b744c186306bbc02a1cc8107e151b08e44875c94b041e01a390eb06fac9a81e53d42a194a015b252607a066e00064ddee4192306dc0f06bbcba5dd41a01f06e036a1ce0146807a06e9c183e66a37937e06ea5cf96b84e90f4dc81aea06bc8989a753c92b04d8cdec196f065ac3eedf719281 (cond (Nat.blt j 18) 0x46c86a4025951416b467806bb01aea1630dc85180588d7f41e45f402148441066f06b01a762e11ab2e05b801fe41bbd0a506e841ba54394d80d0b01ae1201c227e937b2ad238482462062bd3e4006ea5fe1706ef2e361d6810a343742a441abf19f9c1ba33792ab236070810380372e0811ea06de81cf31e37ea4f63819243302ed302e950a0100cb86304e96eb21d6810698c006788e4f007e1e64e906df89e00372a501067cd3ac21b81b1009b08d614e58ac12350b853080418267ec537640a05487ea59024127766801faca1dfe41dc6fd3881b7706fd1eec1b8db43b0b22a104806e0032a1d815327be4ea00ca8630418233233ff32017566301fa00361d50106abc60dfd41cc6ed2f81b7362f3fd081f42b54bc0070cd6a93b8da87228172001c41b6906db41b71073881bab067dd6854f724a810d53108045071a508d0b11c8361d4e013f93f523306e981c7a3fa06357613a373481941a30753a91b054953dc88019ff0f5ca7f96b056913a0057b06b06dac187b083917001ab206da8187a06f841a86c92d41b6606e895c87008654504187b063d41a6d069a46d15d5db724a8106ebc1a383ef1751b173b642a05776313d00c9415043a97e2db7252810fb06ee0006df15b13a8906eb41b64061d08e419ea06df81906b12bc1b3c06d80fbc2e194a010b900b865204025948c147e 0x11f913f0b85428047e84fee37196810a006ad09fcdf8df4006ccc1ec186d24182f301be70eb1cac05917bdaac1c6806fad98e1f699681063083d06e83b06e16a04f801c182d281be50e914ab85897b57ac1c7e23153406f841be3061c5694032990c100cb64305f1e7064b44d68ed90a8147516d06ab17f97e05b80083181bfb4a22266c00740619821390e43ba060a11ad173c062b85b40101bf90735350619438c8ad4b81bbf068e48061e40261944146d071ec908b469300071533181877081bf706eec1bbd2b17ab77922206ab58e57dd8d4ef01aff064001c14c81bbc06f81c301c3b2061418762b000fa965041abd7a9779fa65329047fc1ab0b7ca65a054c41aff061c4006c52e0bc2245271f71f0018cd7d41871019d87fc7ec7f1eb8014182d06952b0b92215240064213050fc01d909010629de954ac7e403721d811fb069800441942d41bb17f93ab0c5c8b0bf0c6210804187e00f06eb42ccda418c1be5064c41beb10606a9437fb527061c41867b7c865a041af400184183306eac2c4d9c1be3064bc1be9b83d92b041cb600b8630041aa566d00b8730041a7e281ba606eb87bcdf98984c42e99c06901af007282df619681b7dca6a055b99b05e07984c539c4c84cc1a725e45be134001af30ab3a17ef6c7cd3d81ba7168062d45a42d4ad93fc03721901060c95990d8032190c1)) (cond (Nat.blt j 20) 0x10ed87480419e3070d41abf0679c7dd806c84182d00942150403250441066ad3c1763f1f006dec1b79707c89f81d2d074a4025080c122c4bd66466200c9205041b2527e1f50086213052341a26862dc1b055bc49c19ab065943b594e01075410805b8ff2504241942ca1b0403728541068fb2a5086417356e10dca868055f32a1486410eda85804db6a0b706c136f363068ed6cc044197406b801c2400c91010650b042c1842910b05381cee10a8101fec1837067d402c196e06aa019b063206ff01bfe25fd819aa00942130403248441065f2e0f70ac1070dc1a375220ed8708046e948a1ee502817f507542080402508041067b4182f005cee361ce81070c4006fc83e098158c2a16071d4183c50e06cf85065a96d10132168072e58d18c0aac1a2417f3f06e262c83a542a04ab60e9d0a816e4284dce9a9cb186c106af4e9c006cf0a06ce9506fc03d102b916d0729523ea0eb060e01c710a423c53f06fb81bf40fe072d58c18b01a2018fb18a07144ec31fe00c6545045884f431641d6e459481f306aec58ce94a98e90040183662a17962e067f883d306fb83c8e2b716b5f63ab0a2061d1ab81bec06fc91f0580fb45c18a04d81abc01206fc43c4f3e7060d42843ed8a4fa614ea4ac113707584b9c8e14ec39c372a1201842a91b041caf62a067e9888406cd01bea28acc59c1be813d138 (cond (Nat.blt j 21) 0x1069ec1a792471693b0ca8621904513c066d819ec07300b6530041cf6d6ec94a06db590e8100f9458c1ab262a001d243419ed0779819f125d8c19e90dc6528046068914a40074f1ad5e9618aa46c15f852700da91107f2a44241862ca1b04037284c10dca948040073ec1ab8071c8186a07607f067881cb23928419f400db923057cce06db41de6071cc19a35e15fbfa963190403260581067841c6b071cc19a34e553006bb5cbdab59fc2dd9060100642110419f553306ccd7ed081aa48b97b7f2a48641001cfa078066ec1af5071bc580623b67f00c97160419be12136327b0d75308048f8ac01cb4653910b044c0e06988ddc1d2f6622f80ea7538057e49ec0075d81b6e277676072c4007207194183d493066f419f1066d41aef067dc89c1a01b3167167906af41c6956c56b065e49d9013afc9421905a066c81a78708e5d76a52815b747a671a85dc4b04806cd81ae029d6e19281068dc19f100c910305f0764208043070b41b69853910b053ac7c81a745ec001a819ad071841973536420a0448c8dd7a86069c80068066ac1c37070fd9aedd7712c106d888f0197023d121067897a14801b200019819a9667070f59b5580196d070e4a982065bd5e4480b5e723c069bc8d0e880065066a01c38070981b6266a2fda75b94b041a6d5e53751eb4c7b0006e8818c19a6070e99a94f4196a126 0x4006c903ac1a2e06da1562d0679819e836738250842016f106e841c2b078a01cbd30b068f4182519ba41cf906be57908e82a57f5bfc9f5795000dba91041b02f81cb0068f990e482c100eda95055b5ba13c5be8c06bab2ea48641001a603d89c19e20a42108043901a2747c11bcc3066e55dd1a81b356656e706dbe92dd8a810023189019bf0e2068941cb506ff41bfb681dab59b94c881ba9001d3d2d88c19be47906fd83841dff00c6211041a330688c1c210096213041901a2456133b0642108041b75072c4600875470419b2072901bf607699b801ba42fd7019fe06b90efe1d2a4ac106462f5ef0a1864dc2b041aa432106f643910b040074d42e5e067f835fb066d94ec032a1881075c819fb06cd419b3066c5afc1caf5b216256c62b6e90601641733b7362001d330b7067e9af81b3406fe01cea7019fc072981cae0ad06de81b766e46b61889c68cbbc9cd2e58b01d2b17206df9ae81da2076801bb200b8656041bef5ea06fac28419a10665657697d4dc3d81a3156f0b76208041b6e0096203058d48cdb8c4e989ccfbf2a482413b2001d2e06fc42c819f50a806dc5ac41b2f068dc1b690096541041b60073916067d81ca4072a0187c071072067f01812cd8b9898ba81840325514173956249926006fac1be90ac2612621a32ee27d06ddd4b9ced50a812ef0a3b5dc94a042841b7f))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x47b43ae19601068f4186d073a41e3c62263286dc93a041a7486dc94a056a5b643a041a606776aa6ae06bb03fad96010fea658041872b6ed94a056f8006eb199819240a75318043b5d4601068d018641f5073801af45f962001706d94290799ab41d303bf73106db47881ba527906ea41be3071b41d3f52e6a1257cc1b998c29d88601063c048819f600db943042067f589c1a695e16260728400b64218046ec1a35fc9420904183ca5b943a057e91a0c590828100f07c1be6a5074a0edc1b6506ef41ba11b996521090429d4860100a8652046dc1b7a0b865180419214b8070d49b41d315a272706edccfc0324c9411e6b6dc93a041cab4255ea072c4fed8ca97724a811e10ea52180437250e01a5dc94a0403a995015b55a756a5b41a32fd0b86428049c9a8721be52c1001b2f0f6068e41d2906db5bf41818e19067a4c1819eb17b5f00d87508041c284f707491d6484281db85429041a686d6981d9c881b644796f66740b76438041b335aa4f1072d40075b470f1076068d9b633067b95cc6501a3406db81cb8070b02e16a418ea0e90699056f0069337864a92b072a190a41864ca2b054066a58841af5661076001b260ed068c01b6a5c010840810b3063943901a3f081cb35a46f3077e13c18b819e7067a4da0f072fc1cfb06bec8f17fdc849fd2101bd5c81a616ed193d9bfd106bbc7 0x5af01b6001eb59fda818065ec1e89b81c230a7659421a05ab81a6e069e819cbc9af0372486016b73fc06b7a506f076d58981c7376b6fb344dcc2c19a1062ec18b96bc074d4706eaf2a50824110907f631940b043a2a53082c106ce806bc863dc2b05ae41b38001b25068e650b282c1863ca2b042bc1e02e18c6010018e706ab41a3506e84036112a5a36e0001bf506fa530b751080402dd4481779062b4014c4081651920b043fad460106ceb250c42416a75d99c1b2b069dc18b70b76318040190c481001e9dd84b81aaa6686376a266959dc08941be82bc52706fb01c263c2e14c601108d9b0ed752805d6190a810ff62706ef58bd6dd8d98cc806bcc1b73249b035766b3001d2607606e9050628998818b8069e19a81a2606dc88069f8ccd5d5ac828dd36a4a8175ba94a056d01bbab7da94a040072073f82dd4c60167a0f922a66562d921ca0b05aa41aec06bf81b6c0abca9210905d00a9425045aedb6a52811306a9001b1da18ec1a3667463a2ae301bbe07a941ea206ac99d4d948a48959818a2487042c16a4242d5086017266b606ca01af80a53a50f2643dc1b0402dd4c81b5ed64a043fad4e01001941bb71ef60a9dd842c87d03aa196016586ba074f41bf206de8fb1cf8e63363266c068b819202c333d308848818e19f54d9086815f406bc58d01f8006206ed18064e13bc1c6c) (cond (Nat.blt j 25) 0x42c8a00ba876041857b1d9dcfc807cb9c87e594c6416fd0092103052edabc1bb30a62ac00db91304abc70c1e25070e0fadd4ee46c100ab41e7f07895fa1aa024b13e33e93ff3ec35da91a0007185d841a71077d41b35259e1fd400ee07181a760069c1ce02a802ea18c17e3278070ec38c19e32770e057a079d01e220718c1c79077cc1d533c1aef06bccaa89d435d48601101c327e46a418fedfc8ff4371d460167447b2819b506bed9ed2cc9f58add32a4a81005c5d6d90e8106bf000e7731079d9f85ef41c737bf67f11faced958836a1d201070758643a041af567506bdd3c51d18950f59c5a85a915dda89cfc00e42747e0071c01ca872c4bbfca93290418b50639c2dd90a010e606767206bd188898c3729d201081cc4919b5bbc1da3003e8196e5b9002fc1c31731069841cf50779418eb66800b875205185f901c247e226e7b67265a285a943a0472a8065ddaf42dd886010077250772fd077858c81c2d071fc1eaf0759dba01ac35d4c60107581b8c5889dd20a906af01bb615586a943a072a18ca41fca942905bfc00a76e40bc0bd0f96fe002d41d652f75627b106fd41c276a46a371b84197f741f89c836a96a1853942b0418e00758007af6a16a268197d07c2702f507095afc56bb4200a9071dc46b1069c4306ad428802590c410669018be062f0fb5afc1d3820d0a36e00ed (cond (Nat.blt j 26) 0x10ba851804784206cf02d82dc006cac19630659ddc41da376f0018b45f453573d062f81abe064b00372914177f070cc28403cbbc1841b28102c83a41960065901da0081a2676e76c0af0a906ec81c32004d439839c1bb1070c400ad101bb01f5004cc1c6578c18182b071e41e6606c941ef900ca9420419262e21f306cfb2a108241501dbd42a06cbc1d7b00b653405d982d8c4201067fdbadda02b01bbd1c0075884b8ac81b6207bd01eee07bb01de2075c81d66073f81ca6132071f01a34068e01bf2067b01b2c064f01af600c9405042b1c841db506cbc2a4032480410fa6f17767a8064803801bba6f00f0768b6ed84a043b6a1a010658aa1370ac16ec52c070fddfc0074f01db81284c021950c107bb45801b372ab06cec1c39078f01c7d0608c1cab078b486ae062d4b9090dc8628046a41bf806c901dae19ff9af81ee612a06b6bd071d01aee6f9070f0ab83d01c7a7aa66c6e1a94210905bcc1ca376a842a050d69db252c106077dca8f94b040074d41db11212be1a406bfc1f3c581dad0dc9428040250c8412a306ccc1ee50728c1e32071941c730e861d6e10e8175b842a05bc019e72a56b86ef06fac1e3c6397f700b9325043b590e0164dc92a05ad82ac1b7606fd82b019a664da92a05d6ea128173476e4a006fda9d6e4ec1003d81c24079f41c68077f8a80ce03b03a419ec 0x41d2d1e6073cc1d65076dc1ea916d77b06d859e00076d06801e42ac477e06cf9dd01cb2073061e01d2832406ed0c063e802dd904155dc5fd41879079e01c7d527a75b64b040076c41e2d17d07c901caf070061d41d3942e07b80c841bb13f300c6541041af8074a07841db207a89da01a3c068e819a6077e81df0078881a3e638a7b863a041921071e41ae77f1071dd5e01b21065bc1aff0de8018f706ff5de1df5deddf82e188601005e403b6a1817e006ba0cf4d8c36a54a01521940b04017500db645041efb072981fc1b419c186c076d8b072e81a6877232d06cc818ee29fa81e6d072a81c7200ba651046068fc1c3707185cbdeb18f5f85ef41c212250669ddb1d6d0c6810ed9370ac101ab1d95b941d62073a81b6e065fbabf6de817a1077ec4d1d95cbc0076d29ed946810619c3b69c601001901ef2071f41d9e0618c1dad00b8712041a3e76806ca01cb0079f41f30079c1335cbd8e1086811320800839100e10bb06f901c64001d7b72d0789dd941b2506107cb48136942c20b0438c1bf41ed34f883538421a041daf001b62065c81df007081d6ea0e81518320a06a0f70ac1001d74681f26518420a047181b611e60bc001d7213e079901a5773c06bf07071c11060d81ca40672f7079c5807c901c72071f89722cb84209041beb767776069941a2d068a43b5d4201077f2146482c1))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x12cd4a83bf2ea5241572ea50241074071ac1ba7078f6ea710ac1b65c42b061ea48681061fa487102c12a065dc92a040077dc1df90769c1d35062fcac81d6f2285304287b27bd06f9c3b61ca01067c01b6a066d81e2c072e81cb600ba872076ea50a412dfd72ea55241069f41c617e487a952a041e7c952c40b061b725681001def1bb073ec1ced0e60b506eb42d02b818b307bb81d217dee4dd1ebc1b7931d801e2f701d7b074a402e18c815818300c19ae865a92b044d42941aa90a113212c070d41cb5001dec1b80739850e17b606dd9eb0dc42c83aea1a011c792ea7712c1101bb87f20ad23d241f6a1364ac1071941bff07b06a841e75006d1ea01f7a77906c17d06d006cc2f1e9c1f79066fd2b0206b06c006c8dac1f7807f07a06a89db9fac4bc1c600aa006c42e81ba37a50054212041e2436907dd8197865ba92a044ac1ec19bb069fd2a01a01dc1f00077882dc2a08d41bb807542a1819bc65b843a041baf1291c4eae3b65281ebafc9b043fae1601001e3f077ce14e482c10647b20a0070d80066f5ee41c35658431a05ec01e6606c001db91a507e0b024cf81f2c072dc1e0187d075850d81de7701e3700b8702041eb706cc01f81f6a079f41d32072e81cae072899c802ea1c410c196723552b061f41d75073f45a81ba1066c403aa1d0173e078b9fc859dc95db40076d41caf (cond (Nat.blt j 29) 0x10b852180487761794a57a0421c90b04dea993242c1066a329be52c1217640a04187e0b8721804182487dc42a040233064dccc41abf6f707f801be5072c5f8c673e72200b874405ae81ae0702e10c6010718c5c5dcc18b93b2765061e613718a810ed843804022e7be76e2c02dd91011b536ea64c92b0616990e81070f41a79062cd0a0022a434078d1bc42ea50e010ca9438041f7507d841b3800dca8405badec16a45ae16a5d28107ac06b8025d0cc177b6f47b5730537421a04022307bc5306ed54dc186106dc4032a5041463ba9c94b041c2752f1b4fa9420906a7f2928107d981db90098431043250c601068ac215086015e4527fea942904186f0dc843805dc457a377a0648019a23287365b5077c819b2067a3e990c641074dee3299281063e82e1086016e6069adce48b80074981a20079f0606ea17c81b647f1060d1f9819ee068881cfe00964330440ba965807ea58ca415ae078ec6c4790182000183006e901b747fe52c7ff16d52d1e376b001e25074841e27076d41d7d0758c18ed2365c18e507bd41cf57e043653e2e015f84606fd5fac7067f418e706cf41e7d073b41f3a063ec20739510d2b9fe920018f806199bbc1ee9001e23073fc7bd50638c1cf3063ac1ef343487b653a05ef61d6e92c17bd00cb94504032e904106cdc1ce707cd018f5538281d772300738c1cbf 0x402b0071897902d41a7e0a0b41d2e753a62b05d6990e810853208041cbf06bec1935064feeb7192814e7061a616e90e8108742180421d0c60174dc62a050e9886817bb002d81c385ba0ab85ba74a041a7306fcc1d2357773b85ba73a05681cd801d0c4815760a0666317420a05adfe5908241642c90b0419284f6009fc1f2f065bc1ffc0af06fb41cfd7e50677e6067bc0310c9410ba7428061f710e8107bf0a060b003e59141006432504192c0dce990a8106f56b07c8d5d5fbd5b0027806f981cf64e206185ba63a05485902c107c8021d486017eb75dc42a055b404af068a57c802720a20709169818b007efc1fbb2028216ea52815a007ac41a710854208041d58c41efa006420304ceded98b98dc025d08015f300a9725057cc007ce81efc26c06ff9fb01a3e06ed01e7057c062a81cea075d06bc1db6381fb907edc1fb500a96450402a595c1077c03b299601b8ca94a06df2a528107a9c03fb29410064321041cc406e9e1f2a528106cf81a6046f7335fb7ab06e081afc6206237a66fe07c98006a4c1ab77a55ff009881faf7eb062d818a206e817fc1f7d7a70ba9748041c6f7a10c87438041af4006881da9095e019655637e8263061fc1c71063d4023e468079a06841da46ec72506fc1ef8196206fb01eb4072f01b6e00ca90306a4f24ac16fe59c801b6006981f956f9485d82c1)) (cond (Nat.blt j 31) 0x418a10f00798c3e14eadf250e810fa5fc07dd188d1b7faa5924106edc388196b6240e387c942a04007e94bd44941c634418e10729c1d73072f418a5241aed06b941aa70096436043ac1e3e00ba945041aed078dc1f6f985f64b041bb2064c97fc1bec06aa818394fd001e2107e84bc418bd06bec1f774c4841c3f063b196e50e81079801afe301d6e40192e77d85b943a04287807de5cdc18f80709c1a2f077dc1a3906fc41ab187b943a04183507db81f2c072241bfe064a039debc7061fbd908424106aafaa7d92c1a97f64b05ab03aa5d601753942b0402e8064981c3607ca0183e43d6a907375c942a041cc02e60f6070d03250860107784282e52607373a942a0418745b6060e97816dc0077cc1fb407dcc1dbb0a1c019e30a1b81db70f3071c4032e4cc1071d17d81d6000cb903042fc1ab557e06acc1d819e306f8c1abf42c571077fc1f6707f941838061a802ea148100653270418ae0a1901bf706e067a419e5ba9c90b06ea724ac106fb419ada63c92b05e0e17f806aa980b10096427041b6985ba64a058a150d9bc1f3a461e990e81073ac1b27065853d00077a01fa92b8071a819ba42307ef018a7066a02b41df65ec0bd06a98182456076b732a90b058d8800875320421d4c6014e8093ac193d7f6544063ac500ad01c665e8074c80319094151f9c18e973a621a0421cc4201 (cond (Nat.blt j 32) 0x133a16a072a1a17a07989ed4b5e5072e8197a7f2075a81b320a3d01978249e401d90d8107efc1ec3064941b65b8c943a041fe407ec019612a50dc8dcbdf071a03fdfe438d2b4007f9ccdc1e67167076d46061cc3fc2e89d977b2072dc1977201b2f177078ec1e2f135061f43b41aa73c1faf09cb81c676fd63b2e4079fc007f982f41ca4073901ce85af356c8307f889c87d18941e7c4e5060a219724ec1001d32538642a05389888033249eb41cb2065c85881ca052a00dc874041ea7171078e4021d50c15bb00ba874041ead06c941e337e70789c1ce1076b4021d9041076d08b0031d90c107284b12b63e070f5c916997f07d12f02ea18a0106ce81d2a077f81fb816ddb252c1079d47a6a0f24ac107e881c2207fa87a41c2807792e3710e81069e40072e81da60a3a028e607db09b41e76077b0a9c32f6063b6db72128172106dcdca80326061b03b818e1069d9db710a810ba8428041e78223065f8007eccc8c28bd063bd97250e8106cb8dc41fae0ad26f0e96ed240077e44c41c6f0a2b81a2506885f441f2b078fc1a23341f610c2071ec1aa90658418aa001f6023f20007ebcbfc18eb06ca41fa506112f071b5b064f41c7f00a8755056ec1b2a064f94fc03ea514107ea7e90842410649614e90ac17bc6e647085c942a04294384007ea41fe72f9078dc19fb0639419370719c1cab 0x100fac6cc03eaa21c40b0403e822400f9c18fe00f99486a42c100f91086a42c100f889b403e1218540a0403bf0649803be1a900ef485d5028100eec59803ba421620b0403b807a9003b7065cc03b607a9003b577d00ed01ea400ecc18f400ec81ea400ec6a548424100ebe6148424100eb7d948424100eacdf803aafc421090403a80ad00e9c18ed00e98197a00e94a8403a4064fc03a30b700e881932001eaf3ae001eb076600287062f00286f4e900292e009865704007aac1976001fae1ff001fad00a654504007ead2f0007ea8eec007ea402195041001fa75f8001ea20b1001ea1062f400a0803cc007ffc193b001ffe0649c007ff5c88007ff03cc007fec49c0079e82a80369007210304036700521010403650042105040363004210304007fc4d845c41caf0617bc49fe41d710738419a1539453cc1b392018f1078e4413f1c1c717385ba5bd074a43f41cf307a9c3365060cdcf418ba0086430049f1d8cbc1ce87f0033f7dee9fdc1d6f072fc197f16f072b54dcf4f106cdc6063bc1e370096423044f04071b9cd507f317e079881cf0075c01bac0679ae371928153a167061f5bb1cddfbdd81af0200cf05b01cee076e81d70075b98a419e40618dad1d8019b6061c018f90b5001e6b33b072ec197b16b072a54ccb065e5c859a8ba09c41ea5070943d5c8c187b272001fea)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x10a2c41d79076ac1a6b0ce66d06ee418e7073b42078c4ef88b0bcc1dc1cfb01b9dce41821074e80239075dc2bc19f907cc41da9069a43e8d07fcc2b429ff0a2bc1ff90a1cc28b7076ec1ea76a20ba852805a901e853750a1f32e18ca410608c1862063e59b81f6d06ecccc018212e3742841b7732665dc42a041ae04e10090a7ec28ab0a8a81ffd07fd4286f235076ddce41d730a422a141da506994367e6a1008653004b8018207fe063d8cb41f6a001da30698c8cc1a6107fb41da507fcc286d0a7e429fb0a8a01db573719cf8197c07aec9062fc18f5068e42936068edbf01cf36e206f84ca92a050a01d324e30050a8981ff90096425041fc8c01a3e07fa81da207be01ff206c8029f6062a029f807bd01d6e076c81e7e0639d5fc021d4d016b306c841b290a1fc1b2507cf45881d2f06bbc5e81bab16866676d008b81d6c0a4067b81f26738074b98fdfd5aec007bd48b41d6b076bc1e7b0a3ec3f48f41878062d41f21075f41bf50ee5f5078b41a3d0ed5af0e407c0e0076f47ec38c1d2d7f46766790bd326b75d94b05fd8292f22600864230419e02b73e42036f2071a4cdc28a7068a00214c8c1183c45002936075b41aa1076f41e2b75d643a06a3190e81068902ea0c601318420a0401751740b8069f003f3064a403f2064dc03f1421ca0b0403ef7ef00fb8192200fb5487242c1 (cond (Nat.blt j 35) 0x1076f8ecc1fba4c1fb67a4068841a710c8621806ea365ac1076881fa407db0036e9d81067d81c39241978068ac4a7dc64a041af41ec079f90be1f190e810628831ea01d06dc89e81dfc07ba01cb81eb42d061e818a10a3a07a5fec2a1cc601009e01db6077e819e8341b6a3ab07ec8b0a8b9b06dc19f428746f300b8650041fb577b067e1fa81ee50b607a0086425046d0307df81c32068de96e1d2811ab064ec2cc1af306bb41a346a0009d01ee20770b3077d9de019f55c29740e5075d01db206d8ae97252c1066f81cf507de419660c2e90860106fd06dc1e7406ba80072cc2bc29b006ba41aa3a4dc62a043b690e0100197a0064212044cce8803c1b6400a875205ef818770a8849ac1da9077b41eb907106a0b50ec069ec1a7d06eac19e4066c9f8ea3710e8106f881d34a7dc43a069f710a810a2c81e828b60a8742805fa01bef0b60678419ad06c8c28bf181fef06ce696e1ce8107db81b3406cd82a190a010ba721806193242c107600506ce89881eb083b642a05492d93242c11fd0730a8721804023e075f02d01eac0e5069b01de007c9920a8cc2a260a89028bc0a0801ff8062d828b406cb81db00638dc85ca8a1018f55ad41b8802a1d40106cbc1d2f06fbc28ad06ccc1f6b065a41d3d06bf5bfc5a01bb917273a652a046b803c2a2307fe41d637ec23b069a41ff5076b42a21 0x1060b0af41dfb3ab063a41e3f068b4b13f1e9a7c942a042a1d4a0113175b942a041ff4143e418a1a8c943a04292383b942a04286006eaa9f250e810a4941d6707c9419fd0a4bc1c81fbf06e941ba70730740ea07cac1d41ae73a2001df412c0a69028f80076212056e8fa91c01e3d07217bba7d96b0419fa07ee8292c474001d829b3124076cc1bab06906088acc1e350688c1e310680dc2d1b82929a76c93b04007406ea5ad8ac41e337b52f20a85218041823077b84984c01efe1230a0881fbe07ea029a4073f01d22071881a6f272066f01b6e066e830b30ee1ee06ca062710a8421804007106e99acc28aa071b0ab81e30067f81821062e818600a853180616d90e81073a81eae06c92a37192816b60a843180419f6066f002a9078adeb5e068a81b029a90fa076a41ba17dfe1ab828a5067e42a3f1290779c1b7b7243bc4c1fe307efc1fe97019b348aa86b92b0451020688419ef0668c19f1066e019f3675073980076ac1ab7066c81e39a7c864a041a3400a941e27067d51801a029a50f6076941b7d6dfd01ef30a995f067c51129066dc1fad064a0293706dd4192b064bc193007c9c18fe06ad40078a8032188c10a7d16d8297506acc1e2d066b81e6b07c96df618e81b7d864a0428ed066c41e67078cc9232064ac19b30a4cc02a00a5b828e2078a018c1b78062b01e22067c01832)) (cond (Nat.blt j 37) 0x1241fee0a1806063adcd8a06e074e0d00c842504a0fd10293573206c841c7706c8c37298e0163a821a0402cbe01e360bb16e068901a3d07faaea3252c1079e560799c1b2706adc1feb77506ca429e56bf0dc8718041dba07a9a9db652c100eda7404283876dc84a041d2f76a843a0429680a7c858c1df23e006185d6a10e810a5b41f3f063842c90b041ab572a1707e86e947e060cc1aed2254b10ba6318040341e3e0b12ee078b05901aae07f89db01b2006bf9ad86b828341af07f99da41e7007cf02aa20aa802a6d0a49028f80a2c0283c069a080aa7bb07d906c9eb81ff4124078c92c86f0747c06acd29a9b72128107ae41ce9074a42965069f81aa0b84c92b04dd01aa106a941ab500a7512041eb506a943b694601076e01f74a5dc43a041c2900ba01e261dac01e3806be028367b507fb84f81aa807f81ea02ac1fbc76606be82a7c0eda6580428a900dc872041cac07cd05b43b04c059c1c26263a6dc43a042939081aa306ccc38d2d02961068b01eb30028287ad1b007ac11fc293c123069d40218c94100b881e20102068f01e2c070e81af2068ec02e1077fcf1ed0a406ee41f2f13012f081af1068e81dab071a43cc1ec007cc01c280f207a00afc1dfd347ac28829bf130076fc1bb7075060b81f2da76c90b043c01e0212d12c071981c26068dc1aee0028029bd12e076f41bb5073 (cond (Nat.blt j 38) 0x44e41983d81e711a906bcc28277b106d95beca1701f40a0adeb82a331a4078cc187606d00da76104e701c20070883b83bca988181e760e0142e990a010ba652804ba45987f8917a071c03a4a062a018f206053a842a0429ab00cb81e6c06d06acd307dd01841bfe2a200a7541042ec1e7d06cf41cf317a0dc8428043bc1bfa0e800c8641041e6f6f30dc87280459c39c1ff8241f781301af1a006ba81ffe7a806cf07ac28227a507aa1d92e9b24ec10a5f4b23b0e713f1f70ba5218045c81c680e1a5dc42a04187f063a49a94e990a810a6880606a81901e750e83250798c5ec1ae507fe5e8c1b3707ff41b3507a8c6901ea70a0b41ff70d69c297b061f5dbc18f1081ef14310a5f5f941ab60018c1e7406cd170e7324079885e81ae407fe1e881b365a6061f1db8307a8868e9dae4ec10a5e48d41f71204a5bac1820073ac30a5c41db37e816d0e10718c9e44e41ba54e77ec2a0001841ce81c5bd532207981ba81e7206cc9ffc5e01ae207fe82aea0aba0297815ce4307fd1690187f00a753405dac296f071fdf99ccdf8407c1e7006cc038cc801e3e06fb81bf006bdc1fee071faeb721a810038429fe16f077f8bf81e3c174072c81c7a07fe85218ea10a8100f6c1e6c0bf2fc078e85c81abc07fc1de81b2e06cb1b9070a7f05b41dfc079f8182007da829ea077801a2806b841eac201a61 0x41af406bcdd61886812ae1680028c1eb412736407a886e81b240a0e1f881b761428365e6062f01d2c404d46cc1efc72c06dd01861070f02a641b507990192b07b98186806c981a6d7ae065901aad47006abd3f01a3b09ea81bbc1a22b40c1b6a100126070ec2a631b40798c192a36307b94f0a207acc1b7307a846e41b230a0ddf841b751028355e5062ec1efb06c95eb41aac06ab81a3a46f4fb074ac6c81a6c0658dcac18600619c1fb12a12b416606da5ce1886810a7310804036007b88186407f074a0c1af06b841eb006dc048c1e7e070b83b82866141aab06aa430623250ba643804007d07ab81b6e28cf81ee0121070b0306aa41aa767107f98192d1e407ca01e7c1b406bf828327bc06dc01c360a8f86bc1e3e064941b72061881fac2e600dca6004190314297743306d8c606d944fc194007b06b841f3c33c079e9c901eac06db01ebe061801d24206ac1abd0ea0a1881829067843fc1c2a1b206bf028307ba06db81f60075e81f3e7f906ed018b40e100cec1ebd0fe064a81e790651c1e81eab1b106bec282f7b906db41b6b1bb0a8ec18330a8a41eb90a6841eff07ea46ce99764ec11c1dba00eda64041d7542f072ad93720a810ed6518044e596a08681001d01cfb0f8335079cc6ada1a21b8503073a596a10e810a0c1e01207207a8c1b63073e581a0206d81ab807de4ccc1fa1))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x107ff86d87fc02e1d5c10a6a549c02e14d01065a429f6854c90b04784da4400dca800499c1c7a0a1f81ce4a7b853a052a019aa0708c19bc01f069e5db4197087a942a05eb07bc7ccd801ce985dc42a04008888008296e01a06051522a087fc2921181cbf07c9c90a1f418a906ff41cb5353f5aa9b9c78c06da7d4642b7907dc88a56881b201f31bf3018a807c981b7e1be4600a0881c3077d0769818b30a5b9536a4a8106ebc3068801aa30719c297f0a1dc02a19501062f41c6807190e8c2866015062941f230a5ec28ab068d01c656345be0719c051b30f4151fa0a3f01cb8072e81fee07c881bae0a1c82878062901cae072c080a5c8297a22e1ed1b71ee074a81d2c27f22306ec0ddc193b841c90b05b84192e0659418a8079fc1966067981d2353a841a04059360d22206de819a2c643109047d828f8074b00371910107fa41efd065e4187f0dc5318041d508601077845fd9f94f710a811b60ed5318041c7b0070a7b001c2b2f0070ac8801c2b250070abf002829ed0090acd002429350090a5b0020296d0070a5b801829ab0050a7d801079c00c2b370020ace0036607ed01ee807a90798186a1bc1290a506bac1eb606c981d2e07d98283e0a0e9f901b78481efe1b506b9c70a1b8283806b857a018be0c1f6a076d01da407da01b270a3801bbe069a0197f060b43ac1be84ff (cond (Nat.blt j 41) 0x1102a2e22c63a852a069ee14a810ef0a2d81d640ea7ff001881cc2881d41c81d6507d841bf76fa063b81a73079e48cc1d6707b9c1dab6782310749c18310a18c7ec369c86012332351b1671074b0036d9041a7b642a0428b20e67fb0758196a10a81071b52c80741b81d81c81dc1f2022f2310a3c1307ec0186c1832a19601760065fc5f41ee30628419e20a2cc3ac2cc1a28101f2307b941bf1a5c842a06eb219681072f42e088c007206e07307eb01efc0a3b0187e066fc28ac3c282c1e406c95bc85f01f221f406aacab02dc8a06f41cfe06fc02e019a0001c1806d07807238282b1e30aaac1f2307bec8b0f0a6dcb0aa982aa207b8c58095350da8538041825181977407c0de040d86428056a420abd01ebb7ec0668819a14c8852e0894dc81c39073edef9401506fa01ef80a3a029b47610639018b86ff2b11f03710002a190c10c04819c1bfb06f9ce84ac42af607adc183f069a0006b06607e9070a0906f01be407bd029b006bf419716ea17407be87b0a90db48819c88881cf61f273d3debc1eb67b9063e41bee37001006406507e8c1be307bcc8913c89cdec49c99c48841be51f106bf1a8a1b2a5281069a01eb400e063060f41ef12220a9e8287f06995eb018f600ca861041eb6089c19fc1871069980064061301b0199e06507bbc2a780a1f5f882a7f07bdc287b069840194c941 0x41f42d42e82dc29fb0a4ac1cc606cb42a4ad01fe3064941a7c07e8c1c310a58c1ce9073941b680a6b4192c060cd8f818a25f95f75f807e852f428ed067a01bfd06ff8406fe41c3953b63487a943a050c6482c1001e42c82d81e82e42dc2d02a430a6064881fa00a5801fe00a4a01ce2060c0192906ca98ed7d12e81bfa06fec29b22b100c9421041fab5636285680a1ec1bfb06fdc00770a4989ac407df81ce05ea0c182e0899d1c0007df53b01d696b76a62350729c00aa07df0293c07fa01bf32656b65ac23406fc81c34001d02b42902a49a029231c2aef0a4ec1cbd5e7081fe706fc81b606362642632650679418818b85ab06606fb81ef906aac1c317f23b3064f000a4886072f0182a09e851b000a30a4845072ec1829264b8dc92a0402e108010a8849e02aeb3ec0758c1d7331a808f01ca500fc84504006e0a3f429210a1841f31070849e87e47f429ff4829ad07d94a0c86538041be90609036194e01060901ef5063ec19ac07bc4182f075b422373a82e823b074c4d9c1a81c6f7f4002ac28c1ac18829ea066ac190890eb0032150c107cec2a7d0a8ce1e994a812781f2066d6147242c187dc52a0418354a3072e828be0620a8e9ce194a81063a018202e6071a48d4d8400a50780790750a790286607d901d681fe06fe81834141a766fd079f018f1236075a81dae07ba99ec1833)) (cond (Nat.blt j 43) 0x40076cdef5bc02b740030bf2b30022f10040fd0ea0040f1061853b92b0400c19630022be01d0b90f20f50f80f30f40f60b0dc1fbf0a5fc1d291c1aba281d2106ea02b310a4c41d23061c90f829250a4851b41cff065e0606da43940319084107ff01ff807ad81fea074db6ea482414762ab25c07efc28b90a1cdd12362ea7086c1070dc1da8653a91b05b9000b40ed603a01fba081ab5073f0292c141ba3073f90e428fc073e81973468074902b2c6f7065d4186d4672e41cb18183146378984a8c28aa0b04730039039c3c81fb90748c1cff0ace803b61c010a2c81ff80a0909a82f9c0e8721804a812a41cf9077ac2b290a4a518c1972100503b01fb6074801ab1073e02b280a4a118c1c2c061a419716f35e6401b606ae6c9fc1c2b073e90d428f84640ac1c3ba9dc2b051b90f828a523c002f41fb40a7981d2c87ba92a042b6a963a42b053b028fc27987b921a04287b075ac8bc1e3f002a838c2f82c2807ed018742a507de82c250a2b00371490126606fd0031480c107098035084c100dc424041f2687a920a041e37ba9d42b041d6487b953a0419be270953a42b040142803802f01fc2e81fa706a881ce90abe41bfd5b7073c5b901962060e828f90a59c29b90b084286d2b86300ad0a28c1fe5943c20b041cfe32706fbaea190a410a3ad0cf2ea50a410c00b40b90bc07c0b00ae (cond (Nat.blt j 44) 0x1121064069076fc6068f01d7f066942bbe07fdc19b70a3fcbc42971072ccae402e5080107f802a38075c018350d87218042aaf077dc1d21ed90e8187b952a04ba82f4b841dbf0ab95cb12b801357c1d722f30add0bc81dba2f107e8061ab066f41d6c0758028ee07ef81dfc2a6066eddcc308988ded0f4ba81de0004b43edc783e81d770a59c1d6f062e48f0edc2aef3f706584790ba41dbf3f5238073e41a7e01c1390a4d801d505012b100752100428f407da0b881cf46bb001d6d2ee0adbcbb440087214045c52a4c881d66871c90b0428e7004a04b43c9c07cb8ba41f782e8075a8bac2b6c0a8801db207ba0907ed8182107ac82a2c07592cf724a81071c0d73a736071841d3d4780a4fc293b4a74a9074e6eb724a8100dba37041d92a21ee98e8187ba21a0403698d414ad47a07ec828e42a113a2790aad9bf597728a810100eb5131253c480d2019682e107588b8c2b64061cc1daa2e618ae81db03e6073a050e1063e81869063ccad819ab0a6ba1ed48681069b1f9c1ce90a2f49d43a2d7710a811bf0a8901b3a00ba5320429751680629c0243dcf2cb8a1ee50a812b5076ac1d3d2bd0af8a18ee4ac106bd81de887b642a0429f10718050a2dcbc09bcff49cd0989d82a7572c87ba42a042911ac036e9041076b41de1076a5bc81d2106cd88c81d3f078f42aab0a4bc7d49ca1ee94a81 0x400cd0819310100640694b8001942f176c724f068785065d02b6887a653a069ed94e8106f9c29eaa8dc42a041de544008184c9800c1981fe10020b81a4065f800c3cc1b5f90010d075b000c1d69003065077b00145a91940105a003e55141002078b00082a8cd4017a25329e6963950636cdb01ce31623e506ac419e7a8c942a041f790acde9ee50e810a6e81db60ba821804bdc293f07ecc1d3f067b800c398182e3699681002501e6000321d064840112063cc00c1fe1003401e3a00425a067a40119063ec0144e41c280040796aa0030780c8642804010cd401544740064028290060b644193100532b0053570040722b90040738000c1fef0020a3f80242bc4a41cc1d73b8dc95a041b2b6e4060dd4880101fe70060ac00db853040142a8032e14c10030a8076e000c297b0020a5f8013a1351600680ff130))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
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
