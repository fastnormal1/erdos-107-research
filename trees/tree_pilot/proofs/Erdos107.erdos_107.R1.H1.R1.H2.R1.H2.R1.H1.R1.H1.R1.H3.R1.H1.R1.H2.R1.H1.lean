import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,true)],[(839,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40000008f0403b6d901004e803725901004e0032a5981004d8032a58c1004d0032a584101000ba96104006200f986504006000e9865040784b00326194101c00a98610407003a5d94101a12600c97650406000001bc100b97650400bf00d87630400bd00c87650400bb00c87630400b900c87610400b700b87650400b500b87610400b300a87650400b100a87630400af00a87610400ad06600987650400ab0640098763040000005f0403b715c10000000fc100a9856040700261d5c10038c0325950100290029d950101600987470403c035d910100d00b764404007000b754404006e00a754404006c00a754004006a009754404006800875440400660720076546040100261cd4100000007c100987330403c02dd8d0100d00a76340402c021d8c0101b00c75300406402dd4d0101700a753004054021d4d010137401d94d81001c002dd0d01001b802dd0c01001b0029d0d01001a8029d0c81001a0021d0d0100198021d0c01001ac02550d41001a418801d50cc10019c18001d50c410019401950c4100000003c100876270401001d949810000000bc100765240406c0150c9410190054323040600325850100e00743120404c0150c4c100f00b32140403401cc850100b005321004024010c84010000002fc10074302040180150c1410000001fc1003210204000000af04000027c1 (cond (Nat.blt j 2) 0x4361d0e01009b8321d0e01009b02e1d0e01009a82a1d0e01007882dd90e01004cc3b6dca010059c3725ca01009a837258a01008ac2dd94a01008a429d94a010099032590a01005802e590a01006c831d90a01006c02dd90a01006b829d90a01008e837258601004d82e594601004d02e590601007dc1d950601003dc3b6cc601007a42dd4c601007c41d94c6010089035d0c601008882dd0c6010088029d0c601007f821d0c601005d81d90c601004802e5886010078c1d948601005c01d908601007e43ecc8601007dc2e8c8601007d42e0c8601007cc2a0c8601007c42dcc8601007bc29cc8601007b421cc8601007ac5d41d8c86010031b10021b20079c7881d0c8601002b43b6dc201001b8372dc201003882e594201006941d950201006e02dd0c201006d829d0c201006d021d0c201004b01d90c201005ec1d948201004a01d908201005dc1d944201004901d904201004dc1d8c42010059c1d4c4201006901d0c42010069c2cc842010069428c842010068c20c84201006841cc84201002e403fb7141002dc03fb70410018c03fb6d010018403fb6c81002100782c003b72d4101c00edcb00400ac00edca50406003b6e901002a003b725c10029803b725410029003b724c10028803b721c10028003b720c100c00edb860402803b6e10101800dc9840401803b6dd01001d803b718c1 0x40133985210904013298421090401e0f5421090401bee5421090401bcc5421090401baa5421090401b895421090401b665421090402640fedba80402620fedb880402600edba880402200ecba880401ff0dcba880402af0fea9880402ad0fda9880402ab0eda9880402a90eca9880402a70dca9880402300fedb7804022e0edba780401ef0dcba7804022a0edb8780401eb0dcb8780402260edba680401e70dcba6804033d0fec96804033b0fdc9680402371fe0edb9680402351bf0dcb9680401fa0edb8680401bb0dcb8680401f60fedb580401b70dcba580401f20edb6580401b30dcb6580403290dc96580401ec0fedb480401ea0edba480401e80edb8480401a90dcb8480401e40edb6480401a50dcb6480402fb0dc96480401be0edb54804017f0dcb5480402ac0ba75480401f10b965480402b40d765480402b20c765480402b00b765480402ae0a765480401ae0fedb380401ac0edba3804016d0dcba3804016b0dcb8380401a60edb7380401670dcb7380402bd0dc96380402620ba76380402720dc75380402700ba753804026e0d8753804026c0c8753804026a0b875380402680a875380401ab0b965380402a30ed74380402a10ec743804027f0dc743804027d0fb743804027b0da74380402790ca74380402770ba74380400c6e400c6f80087a402721770b97438040270)) (cond (Nat.blt j 4) 0x100bd92fb2d50ca4100bd12f3e950ca4100bc92eba950ca4100bc12e36950ca4100bb92db2950ca4100bb12d3e550ca4100ba92cba550ca4100ba12c36550ca4100b992bb2550ca4100b912b2a550ca4100b892a88be6150ca4100b812a3d950ca4100af929b9950ca4100af12931950ca4100ae928ad950ca4100ae12829950ca4100ad91fa5950ca4100ed3fb72864100ecbfb72464100ec3b72a464100ebbfb72064100eb3b729464100eabb725464100ea3b719464100e866190c641011b3e550c641011ab2550c641011a3d950c6410119a5950c64100df3fb70864100debb724864100de3b720864100dc7e618864100dbfa618864100fe4eca61d8864100dc3b714864100eba61d4864100d9e6194864100eaa61d0864100da3fb72824100d9bfb72424100d93b72a424100d8bfb71424100d83b729424100cfbb725424100cde6190c2410108b9950c241010825950c24100cdbfb70824100cd3b728824100ccbb724824100cc3b7148241003872e548241005e7e614824100daa61d4824100c8e6194824100893f950824100d9261cc824100888faa550c824100c83fb70424100bfbb724424100e8ccf261d8424100bd6618c42410059a610c424100efbd50c424100ef3950c424100eeb150c424100ee2950c424100eda550c424100ed1950c4241001f72e48424100b8e61884241 (cond (Nat.blt j 5) 0x550d842c1017c10c5482c1017b90d48428101493fb72a6410148bfb72a24101483fb729a41013fbfb721a41013f3b72a1a41013ebfb71da41013e3b729da41015f53dbb721da41015ef72a1da41015e54cbfa61da41013c3fb729641013bbfb725641013b3b72a5641013abfb721641013a3fb7196410139bb729964101393b72196410138bfb72124101383b729d241013fbfa61d241012f3b7219241012ebfb720e41012e3b72a0e41012dbfb728a41012d3fb724a41012cbb72a4a41012c3b7218a41014d53bba61d8a41012b3fb714a41012abb7294a41012a3b7254a410129bb7214a4101393e61d4a410128bb7194a41011efe6194a41011fbb7250a41011f3b7210a41012ebe61d0a41012e3a61d0a41011c7a6190a41011d3b724ca41011cbb720ca41011c3b71cca41012bbe61cca41012b3a61cca4100d9bfa58ca4100d93b658ca4100d8bea58ca4100d83b218ca4100cf90f7e618ca4100cf10efa618ca4100cf50fbb714ca4100cefb694ca4100ce47b72e54ca4100cdfb614ca4100cd7b594ca4100ccfb194ca4100cc72994ca4100cbfa594ca4100cb50a66194ca4100cb3fb10ca4100ca89e3e610ca4100ca3b190ca4100c9be590ca4100c93a590ca4100c8aa590ca4100c80fee6190ca4100bf939bf950ca4100bf1393b550ca4100be938bb150ca4100be13836d50ca41 0x1b3c962a040727a3c962a040538a63b92b040536863b92b040538643b92b0405366fe543b92b040530a63b52b0405f983b962a0406b7876a92b04052a863a92b04052c843a92b04052a643a92b0405286f0543a92b040522963a52b040520863a42b04052243a962a04052043a862a0404fc54a952a0404f863a952a0404fa43a852a0404f463a842a040636874962b0405ef864962b040632873962b0404f043e843962b0404ee6b6543962b04067362c876952b04062a874952b0405e3864952b040626873952b0404e05bf863952b0404e2430843952b0404e0643952b0404be6a6543932b0404bc438652a04036bb92dc1b0406a0543c91b04067e543c21b04067c543b91b0405f2874961b040678543961b0405ee873951b0405a7862951b0403f8842951b0405e8874921b0405e6873921b04057f863921b0403f0843921b040668543921b0405be879531a0405bc879521a040662543621b04032bb94c50b04063e543c20b040327b92c10b04063a543a90b040638543a20b040569864950b0405ac873950b0403b8843950b0405a8872950b0403b4842950b04062c543920b04053d864910b0405a0873910b0403ac843910b040624543910b0403a7852910b0403a6842910b040576879520a040574879210a0405be317650a0405bc217650a040569217640a0405f4543620b0405f2))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x187ca96a04073d7fda87b96b0407fb87ba96a040772edcfa5b040770edcf95b04076eedcf65b0407ac987f65b04076adc9ed5b040768dc9ea5b040766dcae95b040764dc8e95b040762dc7e95b040760dc6e95b04073edcae65b04073cdc8e65b04077a987e65b040738dce965a0407ffbac965a0407fdb8c965a0407fba8c965a0407f9b7c965a0407f7a7c965a0407f587c965a0406f1a7b965a0406ef87b965a040726edcf54b040764987f54b040722dc8e94b040720dc9e54b0406fedc8e54b0406fcdc7e54b04073a987e54b0406f8dc6e54b040335d7e854a040333a7d854a0407bbbac964a0407b9b8c964a0407b7b7c964a0407b5a7c964a0407b387c964a040327bac854a040325b7c854a040323a7c854a0406a9a7b964a0406a787b964a0402fda7b854a04062d65dcb3a0407a254c873a0407a1b7c963a04077e54a873a0406b4dc6e92b0406b2dc5e92b0405acc63e92b0405ae776543e92b0405ac774543e62b0406aadc9e52b0405a4c63e52b040437b95dc2b0405a3653dc2b04057e63dc52a0405a043dc52a04042fb9dc42a04042fb95ca2b040721876c92b040574863c92b040575a53c92b040573853c92b040572843c92b040570643c92b04056e736543c92b04056ba53c82b040566a63c52b040731a7c962a04072f85c962a04072d84c962a04072b74c962a040729 (cond (Nat.blt j 8) 0x48b401a6a7c954a044951fc07b87637bc0fdca88043b43fb696014760fdca78057cd6bc0372e8815e200dcb72043ee952010fba878044ac3852ac2a19520163e4320e26fb0fba72805aa403ee9d010fba718043ee9ce011f4178170a7c654a059fc02a1cc81009632104f96ea324ec172b32df255281a7c953a054d11b100f20f6a7c921a069cf24ac10fdc868043f7192017770b73208046e47855dfb6484241b7d863a0446fa864d92b0405bb4ef3a526d2692670a86438069f218e8177026336f6f60fdc838055a9086542c112983c942a0404f54ad531920b04a99d8c006093b73faac1001822edcfe9b04006083b73ea6c101ffbb73e62c101eebb7f2628101feb72ba62c101fe373b2a28101fe5fdb73aa628101fdf2baa628101ec2eb72628100183098fca7a0407eedcae97b0407ecdcea87a0407aebadc97a0407acb8dc97a0407e6edcf96b040062b7b7f25a8101f8b72ba5ac101f83723a5ac101efb71fa5ac1001863d87e96b04006186e1fa5ac101ee371fa1ac100183db87dc6b040060eea1f65ac101c8ea372da8101c84183787dcb6a040060d61f729a81001875badc96a040061cee3725a81001871a8dc96a040061bedf725a8100186da7dc96a040061ac182987dc96a040061a6ea325ac1001867ba7c96b040061941823b87c96b0400618c1821a87c96b0407ff 0x41d8a00dc7650403721941b7fdc6a043f71ce0155cbc3edcc20100ca73204cf42cdce944281dc951090407e3060d9b981d6cf190a812acf194a817ad7f70065423058b42814ec7af1b6552817f75bced9521907b65442412fa3340660fc873804913fc86fe5b041fc07bc060b5ee8019508417ed66a6bc06b27c0096213055849b43f7152015aa62407776713c7247a3006432504fe40329d9410a5101c81f44f9b57a52e43032c3ecf218a811370673fb0ac001826664620073060a83f728e010fdca68041c01b84e81b57062e80372554157552942b1694fd009652304bb8b992d9ac1f8ddec4d1689bf0798bc891320620a7c86d54b04ba6eb218e8100c863205de9df83f718e01a3c862a068f190a811b43205ec07621080406f41be2ea6380ba872804f36133d2e30ba7208042e9cc2017eca7c643a07b54842410ddc17941f46969f250a810299314ac1c64d52b04c2405e00781a087c942a0407ee4bc12462c5ea30488b0ba85480402ea1d810ba8738045a5b9539534818418f84b10fdc878044e81a6ebf71a810ba654805199ccc1c88a21cf24ac10ba643805eee99324ac15bb76001f917800372e0810f76ab5bd419cc0372cc81bafdc8a04806399df1cc9aedda03ceebf71e8166e4205385362f6062dc4e84d8032d4c410fdc5380402e94d81bafe98a044d1ceffa588641)) (cond (Nat.blt j 10) 0x17b95ab6eb12b1d5f5b8dae43ec7c5f8968c03a61541226172b7ca54a0432a15201061cc2dd086014d0941b87874a92b04006191af4036a554107436800a954204cf402550841eda9209052c7b6a50a413feb7ca94a04186a0018b06aa0fd7424a0065d1706e0018af57d6a90fc71bb43f7296010ab0f85701e40fea548041ac18803b695c100eda85052065b49bc8b4025908c14bc3169003255141066d95bc3c003a59541da8e95b0449403f72101da8e96b043f6152010f54fcd86e95b042a14c6010fd8648044ae19324ac100187f2630096425054cae9f552c16bb0ea0e5201ed7bd296ea3552c10096521043ac183c7f45fb0a200187a6760b81ae77f6740e7060d5faddd029d086011ab3337275f13afdae965a07a5884241008e82f91f8d90cf8d982ea10e010fa1a5019b2590842417212371a576d001872060859e1ab8187a06d6b066e0b01a677766c0bf6a00e07ed7af7ad7a91a429db0b259a19898f888b69f952c10084325043f69ca01082ec2dc1f17843dc02244321243c32a10e010fda878076a3952c10019347f7061a99e02e1e95a9818720656707a1eda964906df2a5a817418297a1007642405a9598c2945eddb1bdc298183c060d81b4addd57deda921904aa2dcf24ac12ed0fec548043f695201063c7b6948241b3ca52a0550ad1ab42556552787a954a04032a1c01 (cond (Nat.blt j 11) 0x1067c4186c7e70a75208042f9ac1abbfa5482412b12ad17c0fba538040064d4183373b77372f1a2069897fd7ed1946fc03a5d5410ef1b11f63bc784c04c45fb69fa56c11667f51a22652ad7e162d001932062fc192112d7601a07e217117e07c097e01d89f0f0f2480064c44b1cddf845c019203a1eda962905cf85f840ca9648043a0025950417ba00192d73b17b1281790770609418fc06489dadca45ac98418327bd16c62d52b4f10a92108043b5988384807421080421084201562b74c92b041a46fc18e20bdb3ca82a050e084281eda8219040062c8dd4015084c100642130590aa46c1eda521907b65886410fda648042ff2b659681eda621906cf298a814e61eae96521907a590864173a652a069f6592810fda738040063d818a56fa6f213422a7fb72416406716211bb9085942c16eb6e56e17a177bea96509042942b429c0063cdc84585d00eda5505be1cc1bb84c0899fdd63819b02b416cda96429041d198d3e42a81dd886542c1061a43f020023bf062b80063b9bf04f1800dca57041c01cc18ae66d6e912b2217f24b10ae64a952a04ed1b984e50c990e542c107e061805c1a9c7ee1aa54a810ca6438044e43fc3ddce188681b7c643a042dcc4201016cdbac02e1d041060ccc0b84218053ecea45e7b6a54a412428c1dfb6a10a41eda852905a074e952109050e1486810018bd 0x10bfb7c653a06df1952810bf063cd4b009652109043903eea1ba56c12710c86528040065fc18fa77b1bd2b306291eb47b51942a5482010a952180519c2c8395bf46a4192233fb7ca64a051b06a82d80064a0192a07877176b76732d12c0ca842806df210e81a8e954a0418fd0ba4620019777731b52ab061f1e9479418271b6ea965290402a595410a206abc18eeea95219050e850dd90282a5b952c1062a00063b42ebaa590a4133300193f1763e0240065bc18fc76b1ad2a3061d1ffc6b9aed9bd4cd2b44c0463506c7652b9852a91b04193d87ca54a04a1a42b900196c7681aa2a0061c5de86e95a94c02d44b42d18c82c8ad80065ad8e5dbdd9c6a49fc1833061c1de46e5fec6a99958f4bbcbacb846881a64068ac884afc18f00649018ba00c854205280584b88487a965a07aa5886414223b80b0064ddd8006350ae0fea8780432a1ce014230ef064d13becf214a81ea85219040060a818675324fa0c18fd7f011ae07e0ae0006585df4196913c73d17f275060a418667f11a07670f006c06ad41936064c0192e064b0ec450b040d182d42d845314f900a87430418fb7ee00ca87405ad47d4ad40064f9d91fb85f4192d3ae0096421042b0193206ac4192a064a0900a9540043e96c1ce05e89c018247361a91391a62720be0698c18f7060d83f690e014e500ba874049b36ba5528167b)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4187f065e019626ed6e55294b136517d00ca54204da87a400ca9658046a5ba8187c0019ef7eb22d323062ddff48f460a71a86e9061ec0067b9fa88b0c8818f37fc23c1ffaa596414a7061cc1f1f940065ec010c81c10669019ae06aa4eb46901ec0067a9fe08e17a01f1a0019e96b71307e52272fd062c5fdc8dc1879228066e10e7faa58a4108281b8818741a15e607a6000679dad419b6066f0712e7e32252fb0a67f5235061dc8986a428c32a1c2011fd4b0562fea921906cf2a4a8151b915b81dffa5486410a032f009f89e003faa5415b30019e0062f1ff019e81bb7bc1fe2f406395fb88b818701ff066f5f9028003f6e98100fdca4041f41d0186a061901a05dd6f0e3c0372a0c100dca85056d15e15c09c8032a1dc100fda8504193d22b0ff62a5bc5f23705f85a66a066c00c863006df218e81d86fe5b046e8193c5fb00c8732045f055f0b7c864a071f6192810fcb3c742a05e8c19a200192d7a2066846e05f40065c0196a437373598f49fc067e066c1ef87f8198183c1c3dded01836685a55d1ac1bf1eb07b8b901bc03b72841061dc183f1ee0614ed17106a06b1231e612400eca570599069440668c197d5386f006b986d218aa46c11a757927d738652a042c80066adee47e41837b7ca86a04183040c00965270470648baa194a410c865480569c9dc5ad89fa59482411305b4 (cond (Nat.blt j 14) 0x173c37ab7dc86a0590fec878043721ce0154572b3b528b9c2e19520106db41a25066ec19f15ac060b14a8385fa069ccb86ca2b057d4692a588424101cdc3d4372152011ae06da41a21066dc19ed53200a95230402a549412723a95281c86ea5b0437210e010b8571a96520906a5948641210e1482815eac85ea2b04500bfea52190403a949415e45e6177fea21090559402a484c1001a4186500ca956058f99813894890c019bd0038dc8c186336b064f0ff4f45b95cf58fcdff727f96c1066ad12356f46e8067ec19f70ea3e6c87e54b052fea520905e903fb20e014a59294ac1b8c943a0419f4066ca50a942c12b9001a2f061ac1a37060ac9b4d8c18f7064d0183d27d061b48a81c003fb684100feca4041c01b1100eca9104b99c0fdc848049880321d0413f03ae87ca94a061f2a56816b66f4065f61f25528172d36f00965130403fa95416e3067a9adc2e7fa9442413b43b8774964a51b0650e946c11e8067a61f250e81941a50b042e1cc60173c941a040067f5bac591fe48eccc42f0182b26b75540f1bf0b923435da57ed294b07447f205066f81976521a90b04206684fd0195988bb004e50e50793652bf73ca52a0478006f3865a92b07fa594a410712e70019f60609099065f406647e7f223432a063ec2a5952013756e75797ed06ad4d9c4f444af1ecfe9620904db0006b901ab1 0x11a333000c86540723a1968107300ec8650577e1ec65219057065c8cdc3719520133ba7d654a06df6a5a81dcfea6a043fb29e010feda78049efa994864106979f0673ad017a16604f403a58941069001abc069063a8ca87dc3edcc6011019673e56e306db7fec6a044ec865290407b2061f10e01a2706de0006adc18b32f53eb066f018b132406394c94193d3281613e70e700ca95304206894187863e061b89dc6809885c44fc006ad4c8ccbc4c818776e3068a8973d001ab4068e55f81ae23220a80f4241b7406dc90d0ef8199eb9af003b218c15c19f8b7d654a044bccb003b619c1ed6521905cab597a4ac16bd06ef001508441067e6df7192813374ed1a50688868d6f4701de81aac2fa068c55a83942f03b15d81941a65067ed77a6064e1e4080065213058d431e6061b41863633069175c8e954a0405b3738521a07fa484241c85e92b0400e52558c9efb21886412ea0e0ca7e96b061cea4ac121fb9e88dc032995201652a91b0402994941629621a90b040567068f83c859f21ba56c1003729ce010dca87805cea18a81ca8e96b0400a2c8e965a056acaec0069d1d8818b0061c0ac8ea0193c06288b881a4187832e0a4345063e8fe0fd1db07201b6d06cd323a99681067e01a2c5315f700a962307fa988241001a70061f8af818ac0650a0061f0ca81874062061b0ab9da83f018fc)) (cond (Nat.blt j 16) 0x10640c1bf3068f819e106bb81aa4062a4182f66b0dc86480419a40e074af9af8006ccc18211250e60e7064b6eb721e81068b019600bf067c01fc19c1ab75f02c1941b750617760eb00ec85304192d36f46537e43b0e377d06b07968d187b003aa15c17ee0c2ea18e013a0374060a4df92a4006cb9ff0193c4381200bb06acd7b07061064a8db118802e1cd8106ab8192737a37b43d3612120019f4068c4032a1c411e306b06097b2994a4187a654a04006ca0193637613d1381b2ea962090419ad6ab01fd0dd8ce81aab5f043072eb7dca6a042b528dffc30628c183b0095203058b88fc1c1ab01a7301fc4cdd285ff699724ac1a83c92b06a1b24ac118ce42ea0c601238bafe96a048e45e4c6148281001aa15ba1b52f212c060c8f1c1ec292a1724ac10852108041cca90182dffa5a81001af87e6496d9789cf02943a818f236506498d981b8025484c1486c01d0182d12700ca92304907507e0d098ca91d1fc07f12dcfe96a0400ba8628041f0ce0da0006bc96f01fc390192e063b8cc109819f7064801c2c06acc1a6b0688c59faa548241ec95209042881d61b2a56817b5231dcafe9b04cd8abcbd01d4e07606beca8659041d80069c418fa0819fd07007e001aeb7b9069e01a705a95b50a4063e4ce50070b97d4e087a19d47841aa406ea478cfd41821016a01af80770bc063e0180182e (cond (Nat.blt j 17) 0x4186742b0658dac53b4af066b7068b41a2b0689c3a2ddb24ac12f93a6472065d83e81a722e874c852a057065a5406be1cf188681c65e92b055e42e4006df0186a7819aa3ea16e701b2163a7e0dcfe98a041bb16657a3641aea064f4ad98071f819753e80618539d58c02e90d8106be449c1cc1b336ee064b0032a44c1072f81ca64230a40f862112c06e9c19753b74ad069841a293b83bf307b4196106da1c8c8d818bbed85219048aecf1d4a812be42d4d6c45068941a233e84a9073062ec1a71a62c91b04ef54cacf698a810fc0b6da6e95b049f0006184021950c1061b2eb2196812f1fa5968123b0b0bafec7a053c419f300183c3b406af59f9cf218a813673710fec738041b3b0feca380419610e5f96210904acb1d3a4ac1068ef71fe5ac142c067c81862cae965a06a3a596810dca54804ab0fec076443427d3aa014b4ef7723e56c106098006ddc1c6252b4addc8fe5b0418267f23ba4f27681e862e001b3f060b43c84c4196d3ad0f80f30dc87180403b215417f3241c3e070d81c2eb7dc54a052f11983b9eb818360761b900c6533041aa612df254e813b406080f9373fa56814a92f5102b41b2e5395790b306ab99a4006ce01c294623a6070e53e9d8048d8899b18a1fa81b2d272fe52109053bd4fedf718e81001823064bc4067cc1a2f0e90ee0e80e20658c1aba5f30a206a 0x5c07806ad28f1d8a814b3001be0062b819ee42e1b20a006d95aa8182406606fd9fa01f81b7967e50ed9352c4264b0063f81b2f545b42e44ac2ea55201066ecff53cc1ae43a032b06a9c19b942c069bcff81ab70ffa7e954a04a06590506eb5da09eecf1d8a810677334afcba9109041aae26f58c8c1c51c8e901e17d81a81a682360b80648329ba56c12e3001b650fa6784206a47fe071066880218c94106d13f451bd1f773fa9e810ca863807aa3e5ac1001bb50628c3d41aad0678d08c69c1d41b3a6737f96c93fb4a51620ae06fad9fdef41cc1b242838019b13f34e906ae8480dd81b6e0749c0150804106dd42dd082010dcf4197b06713974a862a04a4681ba4762f906d001bb106dc819ad3ef4e5069e419bf3ff063cc18f50b7520806df2196810091ec128738001bad06f8c19bb3fb17f06d06cc99dded41ac1afc084e99ac299fc530669cfe9b8c1a3b068cd2fc1aa73f40cc986dc9dc1b6e001b31676064a818e20a96b67342e7001bab6e147b225068d51f43ac1a3706cc19d4fe42d8c3b10c74f77b52ed0086523041b23001a7b0dc731805d6b2c7e954a0448403a54941001ba56bb068ac1a3106ca9fa4fccdb5cf214a81065b81afd1ac064b07edcb10e8afc281ab9ce9886810fdca6e92b04006e8419af3ef17306306edc1841b2666b7a97c1af0073981a757e51c1cae))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x46b87cc19fd43f53506c981a2f46f3ad43700ca84304f86a1f952c14773faa2817e223122e001ca700986230419384620a2001bfb1419f743952f547f41d3e5f10bd1a81ed06c8019f546806dc9cc43d01aa906a84952d374531063850c51c94aeea3152c10a86218041d2e08c1a07eb12c001af2070b90fce8c196a1e306eedd8018aa7624215aa14006fdc19f343552b447e41d3a0b9070b46907a419f1464068951941c621d39c89c672d0c86218041aa4074ad4a01af0107250f69f2192810659dff4781af5cf418a706ee0ff969dcfe9f210a81001bf3067bd0c549c9075881af814abc193f7f17b73b46737313f92a8067a4006fc81a2046017f00ea963048842cd3841c3c067b50bd494b1c1d6006bd81aa143014400ca863040372a1012ab064ec18ef7b33b072d2632a43e9067941bbe001ce3071c984654a4175001bed0af4bd0679d0e87101b6c0708c2069ed3fc5ac1ae70a34343f1063cdbc4006fb01c3d4ae183897982a02b92f01ce14720739c19e842a5200b87308041d3a067950e2eb21ce81067e10e018e41337700780a40ba310804197d06aa41fe8f1d86814ba001be7067d50d46e42a429c1b6c073a81bfd067850d01cb5060adac5a941b5fbffa5cca410a406dfc19aeb25528106c06d9190648ceed0ad81929d0b41cec06afc37290e010fba438041d72ba55281 (cond (Nat.blt j 20) 0x1064dc1ae95674ab1ea2e726d06bac8bc1b62063bc8a08dd0068cc34361393ff0802f1060e9b900070ec18ed20b069a41a3747956f06c8d45bf064d41ae756506d808b48988d5cb41877064841d683120ba87180444e406e9699724ec1062d51caebfb1a81001c37068cd1d55ac1b3c408a41a6506bfd6ec193106b8d58418e9222231281a2d063f58e59e61f248681874c92b046bcdf43f43e80070d04068c11c95a01b39348981a6206bf16e0192e06b814f87fc8b818fa068b928403f2e8414a300fdca304912e001c31068b51bd5941b362888c1a3f06be56d4192b06af54ec7f08ac40689c1bac063dc5074fa1f195281dc6fe5b041a2947c06af55841ca953f1528128818b106c8c1b7a1a34b966f3b04b4001c2e1c1a2a46c56206bd818f4c87e95b041a3b5b10649c1ab95370689d1e81abb53f47b1ba2b723d06f901b320708952484281065891984ddad0b815d84a034624a3bafec8a0528005601220feca88041bc0070a07e81a2446653c06bc01b2d068d91d81ab84670ea48e304061816f95f818ba0e900fe655057c7723f9ac136e420067d81bf5001c252cf067fd1c9f701ba40e71f70688518d4e41b2a06ad51902ac446b6bf67567706fd02ec56290d4d58ca7e54b041afe3ac536067f01ab2001c230e524d00fe965041ab246146867206fc7f98842416255b36e36c1d2c 0x418a3066ec025940c10c1c6f764a73c52b052bd3b81bc04a97f80a87218040081a41a6c001c75069c52cd6a41b3d06e5f9065bc1b23310dd1b81aa306c855fc1b7a06606fc0607688193b5e5087a434ae063cc1be04ff4b16b54b0001c2d3bc7e0060067c80071cc1a6f4b15a706de01b01b3b5f7065b41904064e578c1da0281aa106bfd5f41a6d4e01e709acc18fb4fd701bbe4e3063d568d3900071c81aa0069b92c16981b7706b06ce97d8196c0630c19385e21e6065075fc1bed241afe57c073b09901a6c4bf076941be706ef5e893f1ad0fcc4dd3dc4e96887b138b193a4ac1680071c01a6c4ae5a406dd41a58d81beb3f306ce17d0196a06bf87432469069f81afc57a518801a6a4bd5a206da8988032550012693fa42c061dc8eaea3252c17343f473e4a44be36406f9e1f190e81ec52109044d91ef19394ac14a6500071a8e069912dc1a664a857e06cc818d7b8196406be15f01b64069e01af65744b81f72f427a06dbdb6305a0162062067345987c4032995c1060160eca65190729b952c1064b41c2806f801c2c261428eca520904bcf2a544241463066de1d294ac1734066921e990e8147e06fb0996e9b14ac173a962a05ce990a810be371642951b04cd40070f81a6c4ac1eb068e91f15c81b265d788ba09b81b630608833ff068d11001c3d069ac1a3947b57106c9565e1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x6cf694a81145cc5d36ba196813ae224bafed7a069f61968106d940073801aba52d06bb81b7006db81b6c33a5f21bc068901bba16b6ac67c16c0eca7380488369ba16c13e6001cbd06306db53f12bc9c5a00fec87056b18a1a12c379676fe85209040072e81801cb306da93e419e02a57e07bc065b2cf210a8126d66b001da2072e01cb306b994981cad06da13dc1ca772806ad13d97b01bbd067f801d909814bd4ad067b51cc3fadce0107380edc1ce2b3d742a041ca86c1cae06df59ed8e53bc19af0eb06d841e243d7ad6c46b43fb6a20134ab91d403b25541066e57ec9f8ab81d41971065941c78367663fec510906cf250a8100ca5130650a946c12a7feca95906dfb29a810eca8380698b146c183a642a044db69b952c1001ca806a913996f01b7062c066881b3406ce139dbe11f819be072d0e06eb41ab6065d0196e7fc2a1135246cc4d1cc04cccf06917c800729c1aa14f406a8d3956ec1b6f62b066841b355b90bd077d81bac66d074841b374e66f7341cb300fec95053b11f019bc6e84fd4bc4fb5b6bafed8a053d95e40361cc810fed738075fb1528100fec55041933109ec19677f53fffec9109044862c91b040067c019a43b47a2523b3d862a0761b952c1001c7b070a01a774b95af06d8c1ba0069d53a01aa90745ff065d41b2906c9d6b5695f267490f47378189d51e419ed 0x54b8025885410a317b074b01eab4340bd06d956941d63069b42c93cd5f51c98a42801a01ac1f81a4dd41ec19c195dbcf06ba4025840c1062993f4b06f8adffb5a8124eaae1b256c14b20b86308042dc4062861b25528100643000418a502df6192810086426045f018a6009f83001a26062c9ab01ce5077b00073881bb127a652910b045e05dc0077cc1d29072d819f706cdd95c1b230721f80708cb890981cf806ee41b2556763d070b81a6f07556877907352f0af074d42915bc5b57eda079f55dc1cfe4ff068fd3951901c1b36706d755d81b7b00dcb4206d0b246c1852c91b042a2cf614a810a9d8e965a0403b619414a1067f55d0de18cfe5948641652c91b049c8b854d43b195201b8c654a048f0cbc03fb194100b8426048f8697f99486410b82108051d49f363995281b3da82a049e6cf610a81a82c91b07b2be5ac1842a91b043b2a12010019e11e02a50086541041b7e001dbb073c41c7e066fc1ce63ee073801ba106bb54bd8941bf6068ddd5307616d3dc1dc1cfd06c537684d578c03721c01079901afe53e4e6068992b10ad7b3c952a04cb53064c50f3fa5086410fed8780418ab073981ae753a00edc81056986a46a98e19e803fb21411e44e513b1393a84c7d8021884c1ed8621907fa18864106183b614824135dbc19ff0686a116f37a42e57decaf98b04689caa94b246c1) (cond (Nat.blt j 24) 0x1061101cfd06dc97941b7007099aa81c72070901b6406db81ac700a8644042a190a01494840075d41d24741b6572506dad78c1e76b7c943a057b80250c94106b957ec0075c81ba069b06cf8194a06d801b680f8075f83b41b6e5b06a6071dc547e063c81ca9738642a042e1c8601e96f54b058fcc8cda56801ae1001d6e073ec606df165d1ac1b6606fd0fb41bf806d903d01d7a0e906da96b1a881c7306ffbfa5942410f463f63dfec950904d98c801f418363e106be0280eed865090451ad0efa9b320a040075a41b635b606ddd1481b6106fdd9ec1c6306fbc1bf506cd43bc1d625b72fb3e36232293f3073b8de460c86428045d1b474105e6196a42c15fffeca909040075943ac1b73341d710e00648d6ccef0bb97ecbb00073c41d6406dc96c83a81d3d30d06cf01bf02f6224073a41b3006cd1bd9cf210a81075cc1e41b3d5b006fc59d41c3d06fac1bed06cc41b39460075bc2f81921e86f54b058e80371cc810bf18182bfec95290528aa54842415a71b5faa1a813b53e75f473a842a04b900074f01b6a5aa10506cd01be206fa0bb97d8f98db01b2c6ee06cd96a41bea66e070d81b320e2075a02dc18fa074d41e31099c85b44f45bd68c5941aae0e6061f818be005b469418ff86a954a04006ea598c1a3306f940073941e22074e01be85770749dea01b3457666c070f41a7e0a253e 0x106becaf95b04ed1d3294a81001dad13306eec1d41db912806ea57adb841cb267d065e4eddd2194a81004c41bb9073076dc4981b292202a833f075b19eced40076a81ba65e86be072bd206ee17e18913c8186406e917dc7982e908601073e01eaa12f071076d449019670b76632a22f456a081c371daec7f81ca34656205f163f330001da8069d81ba45e66bc072b4186212e06ed81c01db4123065981da106e897d41aa2062f81b7023f74c862a0693218a81071e373ea1e81a8f965a056e13adad18e818341e1001da306dfd785adc1ca82c1bb15f15fd4eb060f42c58f49f0ab8bb95901869073c81ea412906b076bc3f81b7d5f0070c41c293fd6b5071f57ac23ac075901cfc46d06db5085bbd99c8941c75001da206df17bc1c306b4071f01c2e12806ec01a81dae0fd065817c0fe42ea192011f0637ba8c95b041b6827c32774a852a041b69073e01b2727e0649d6e12e861fd001d7e069b06073e44901bac066076a83e4193c06de17ad7b0021951810ac068b418390086425041864070a81c28074ec1cf175ab97d81ac1c76079f4cb97918d89d4b9c18cfcc6bd8c87c49e0c8d6e16dee9b256c1ba6c92b052881abe06c881924064881b624b51f8001d7906e9c1841b755b76ad06206dbc1b7106ffd1141cfe081a0196d06bac19a11200618c18f932d296a80075e01ba6060))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x6cf5d4a8117706ffc2e41dfd16c066bc1dea06fad8f8e944d52b59a01a25072fda9c7c8de35fa596811f906ba9c881c7e001def072077075a81bfd0b7077e45d41de806fad8b5c8c1cf406fa58f18f4a07a941b61067ddcdcee81ae9176062d57b818b9071ed4dc1d682253f100b873405ec3a94842412b707cf0196bed96429055bd488eedfc82e0c42014fc6703fb6fb6217216e71b01380dca83804b9a0e988681625da6e52b06df699281001de606ad01b85b01bf40ae077c85841be26246fa073ac1be06336343e066007b9c1d7f074d54b818a0741e64141ae032f065a818fc4b95213f30096203041bad37c87a964a05ad9ad3fb2482413f3072d4ac8ddc1cbd2326f35f776131427d07e58fa00077881ab0641bbe6206f60739c1a81bf063063c52a061f018a8b8c954a053fc1d3007b88eec59c2a41ded13c06eed8b81c6f0719dbcc1cbb6295d5375381cb300dca7004c84c865c92b04fa58c0dd1bbd4eee1b24ac15f224fb8ca4257f001c6343c193e0196506dd7e59482410da843806a1324ac12c1d439594aa42c1339013c4cc49bcaf890730e333b74ca62a04037536d064f93bd3c40076d41bb15f36e9072e8ebdd06f8d88d8bd3f4c070ec900dc874041ca607ad41d23061e8a06eb98841c626e6072b97f04e81d2d27e54842410754832a55201573a86c95b043b2a1e01 (cond (Nat.blt j 27) 0x40078901c20662738073b01b66070c83b19c81cb47a41212751203c00788c1af1072cd9895077c818731a9070c43ac1e2f17e06ffd985cdc1ceb671074a02ad3e418e90e467d076f019ad06d941f3b629669078b57cd01374cb301921094210807fb250a41066fc1bfb66e00ca94304dad394988206be819a677a443f43ad9bc4fc3f06849941cfa4b31d59cd85ad96a4af04f44f00077fd1077b829d3d81bfb63d733074913d4021d09411a4070b03981e2a063902fcfe19b19e01db7066a05e50f01e285ee2c1cae63d061b81ce606d801f366246643695bf344c828440ca8648041b8e97fb2a46416ea47037c1a037d57a071001dfb06ba41c290e3078941bf763972f0748028cd4f1063859a46841e270bc675076d019a55eb06fd59a01ca972d073d69f65528133b0042102042dd04201064801b2e4ef7c43b1126098b01e9ca03669076e5a001df706fcd8d5cac1cfc07f4ed062f45f41c250bf0788c5c819a14350b8077981bf16640729c1e15c568c3fc19694f1121178003c4196c06ea00077d45ec1bf1633729073e81f474eb068ac4c01c230bd078845c019b36ab077fc18bb6630b666f076b8197f5e587d954a044a01cbc06cd81f2c5fa43207da01ef552f072918cc1de3061901e242b176012a2644b127dfe85219041969134174001df2072881bee630726072e81b34 0x4791990019484413b30709d8a93e84e5eb7b1be56c17a800ed855045a599d6f0818df29f619281a73d52b056dc2e9cc6016a9738651a05d9d9b400be071936a3b1ac15af6ba0b7061d55f4ea40078d0c06be81c620fc07d841f7f6be06cb81afc19a881b204e0464101ce006be01afe0bc1bab7da86a0436a1ce014a70a25b00a31240ed0a457a4370a5001e3133c072f42e41dac070b59bdd941d36070fdcb4ca47d95e85f8af8cb55e41ad9b40078c01c3e67e201afc4bc4601b60f8078f019a41b12b807cf41f7b6ba33b06be00365954106ca41af5070ad9b5d8c1d34070a59f01cbf0c4f46c46cd6b5a81cfc24ae4a43e366572b32717c1a8001e2e0b6070a99b1d881d33524115dc0074a41e2d070ed9ec506be52e50f4ad41b27072e41af35a606bc403e615411b20f4078e069c19ea072f19ac1e3c6fc7781626264e969280ad528db8859c5b40078ac1af9072ed9a81c2766973f073cc1b6d2b5779070959e01b25072e5cf41d250b3521a74c92b041acdad48568c1d2f070e0f8c4e04946b02b06b96a01fceacea9be0ec81c54001e2906bdc2c46bc1c370f1078d46901e330709599dcf41cf1074b99dc1cb96686c1df84ff061e418ef0ea6a30778819b306dad7e519c1f61598bc4f59bc700eca94050e0c841ddb88f844d853e8077a41f654a842c15a5feca109046aa18b286c1)) (cond (Nat.blt j 29) 0x6dfb19281001e6f06cf41c696bc073f5e841d69064c41b350f71f5071f44dc1e7b1ea073fdab81c6b665070dcfa59a47cc0219494173e16c6bf4223e077e3ab3bdb8d654a05a84eb81dbc5b55ab5e70b1001e6c06ce8192e07de43d07c81c7a134079e079c1c686aa7a0074d01c666b96ba073f1aac1cf27f07ec3b516107d941f2c076d41e395a7078956d1bd8196c0668819f6fe96109041ba9070cd088c88abd9951ed48fb1fe5ac173a074e8ce4ff82cc1d6467e2b977a001e69077d81d6506cdc184192b06cbc0255094107dd43c07b81c76130079d078c1a2607191a99df01d3007189ad5ad81cf86a7072e81fb306ea8dc9bc8bc81e0025885c1062a5ed460098651041da7073b1fa9f803a8a13b1776ac13117a0777be0631e73ff523720736070c0cfd9802d0842013702ed4b9063b41a5ad1bec690c841d3f1a1a7dc54a06d3694a813a45ec001e62681b28073c9a841c3e6a0776074a81ba42ec7b0071c04a81f6f07eb5bb01b2a06cb81c3c6af6b006cf144ee073c11c9dd120c5d8036a1c011720a267b6be6776b61bd001c6e601b2612807db41fab6ea06ce820d1001e3f6ad077f81df8061fd2f0ecdebc0078f9606c901c6c12607dac1fa96e806ce01b2641ab01b2a4ea46e381c386ab073b1dc01d38073b99f41c3a67c772074981ba02e87ac074c01f7606c883981db9 (cond (Nat.blt j 30) 0x1078901c75117ce9d364ac1874d92b04cac4acfa86f5fd588c6dc1d98a8007aa02801b6e072d9bd81b745344b806e881b7007a17007ed4600b7323041e2400fb734041d321720c1feb73007606dc04b81e2122c079fc1ca06f307289b90d9148c6d1fd989cfe818e60b8643805ca85c9ed53e9aec007a901b6a07ec45b1bc81df9077ccfcd4841afe7f4077bcfe1cb818e4001ea3072c45ac1ec197506afc1b6906dbc1fb012b229079f003f72541071f9b81ed81da76f069706df14b81de74b2281c2072c067b9506482c1079b01dec078e81e6806c8cfc13f90d81afb7f13f564c931a07f64c42410cddc9901afdb8dca6a040079f41aff205ec6c41c776ea6ee7ad074adbb5dbafed6a040369d9416b4a65d93b040079e41c51381b73077c81b3f1211ff0729c5841ea51f4071d5addeb41d7e6e7079d018bb6356c7901a23241e66066a4fcc7088980079e04801ca606dc818ba1fe16007a907cc1e731e3201e65066a0fc865e05b306cf9b981b645244a806d801a81a0e8c1d2206cf003e59541381d67079c0cc17c01b611a81ab2447670b942b0d86548056bf61ba4ac1001e74071b9b841b6e07489e981d6e06b074803f01def1fa072884f01ea01ef068c9b886893b91f13ac3cdca81b243703fb6b02f26af0fb001e736e14f033800c6523041870001b3b070cc1de60778018b13bd 0x107ebc5901e3772c07c0610626f7a64d92b040079a41eba07ffc1ce87281622001d0c841621078f81fb2060e41bb35361a107b8c18b106c841faa07ab81e3423f07b948d01cb372607f981ba506dfc19e9763b7da95a06df2a56810609d0c76a4842410a642a064f818f65fc73bb7d643a05ffdf97593a4ac13b07246f065bbc007acc1ba113b239073845ec1ebf22e072bdbc5f9c1d7b072b5c81c841cfb06dac2ac1975441ffa07a885074e41837060cc182d3fc1a807dcc02e95181079fd7e84a819b2067a01a01c7a4690ba9658055a6a6cc428112943307cb9e81e88dfc1da2076a83e8bfddf9f810e1b90182e001eaf349078b0a079f829c1b7306de41b7b07ef04dc8d41cbd17707aec8a9bf41ba953b641d3b074e52fc1985ec1d7f301ff4071c419bf7395eaca92109050a018f011c5f6084a1b071d8007ab41b7b135072a41ba72c7078a88074e45e41e7c233072ec5d41eb92280a52819bd4270cffc1857ac1ca76fa074edefc1da73ea3ee6eb7e1076ca1f5952811e007ee41ff1736063b9a2395f406dc9be81b785384bc06dd01f81f01d3606dc16063075f1894196e77c0ee4606fd5def18a186e00f0001eab072e45cc1eb5241e7a0a306e945078a06074dc5dc8066edcb01fb807fc1cd41ca56f8074e5ef41da5231074d41b6f541881d7b06dc44cc1e260729dba5efc1db0))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x618b242c1241e7a0086524045b9487242c1c86f95b04183e064ba13714a810ed4318043610c601edfc84a041938001d3b06f9d2c81935079b81ba93e600cb923041970075d01e6b07b96d9724ac11390086521046074b04e6e1724ac10b86538042e14c601531620b04007ee4187987b654a041bea00207b98007bb81e7d079e41cfc073a9cf1cb01822077cc9d01ee71b607be81b45d9c581e7363607f9c1fbf0639818b0061b80258c8c106f9c1b29078c95a8207ae81e62066f41b7b1ae4fd7673b406ecc1a8183d461064b41c6b77706d078e01eb406e06f0713e52b206dacfa40079ec1eec073e9ce9a079c49c86d01ef81740799d4634062b998c3b05e41ee107b941ce872a1c606fc81af4dc9fc5b048066cd0e548681fc5210904196e1b14ac1001e7607b9c282c073d5cd49b41ee0541e6c3a71f516f3d8bc1e621af7613ae771399a00079d41ee6079c41cf4734501e6b26c1ae07bc85b81e61398b818a863d0e6173062f80258c94107ae81cbf73232d16a767304801c3706fad7d990e546c12ec7f40d0c6542c1001e7107b881cf07301aa401e6b16a298a8182a06e818a12a81e67389a01ebb4ad06ba818ba07ecc1eb70a0ac1e3d07bb01cbe7207f607aac01cc40810b8710804ea58e5486813a907be418e5d64e52b04ea46f18f2486811f173e089eca89be4ee40281e63 (cond (Nat.blt j 33) 0x41e5fd81b2806d881f330a2e81eb707ae428b3241936064d01d7c075e0192606491a9018d7381bec06899fe13fc19019a2067d8187677a18ff42e188601232068e426371a206bc53b418e346b4651aa46946703ea594a41fa96209041e2e062f81c41c0007bc01c2f07407ac84064bc1d73063fd207ad01931075dc1921781be77f37c19f1061c5dd41b3d4fa065f428ae67f2428a406494329cc601075d01eb506681fc01caa07cb403ea58c1060a5463117c301aeb4e7211950fd18d1840076801eed070b01c41eb306ce819c19b6076e8197e072a01eab07fe81bee07abc1eb107cac28a10a2ac1be806fb01fa7ed7f96b0418277ef0ed7318069f7192814f442800da73204197660f06417c06a075c01d6e599e170084321046070b594b242c1a7b654a05ea13b01d690619ee32a5a8176a06b8918419ba0dca848050ed0d50e50dc0067070881ea707ff11c2e3719681070b69ee14e815635ea075901d6206af92eaeb719281062bc2e90c60176406780186000371486010bd00dc654040075b9e7c1ea106ca0196c7f600dc644043710c60106eb803b1900106ee41f727bb3f64819a3076a41c7307bd8287d079f01ea21772c1869064e4e00ed64607b5be56c100db651056074eae37192810b84318041962067e0b1c0581e7806eccfc01c6d06bfc1ef00a1dc2870079f802190841 0x1078d018e20ed654804a139061901fa007c9019e565dc93a0419ac074cacc7082c1931c20b041efd64b931a04036e4c41fed93290504818ed87a931a041db4cba9329040077c038c1f7d0a4901f2507c8c1a01e20072a91062d81de40e11edb725681078a41a27075d4036e48c1070f81fe206179ffc18b6078b01c3c063a86062f07fed920904a3018e787a921a041daecba9209040077a81dec0bd07bfc1881e28070e0b062c01dbe06398036ea441062dc1fbd0ed8718041c386c1a78079901efb07dd4032e55c1071c49281c6106106eac1e2700db951041bfc066c3fb654a4106adc1cff00eda9504d38f402a18c601062ac3b6a1e01062f1d8c1da4cba95290400b3601df0071e81ef5077f81a70070c01fb646d078f01f6d0a3d01ef107bcd4d4f070881db007bac183e220381c6a00c95230403254941c952109041ba107bdb2a194a41865ca2b041b750769d48dcf3f2a54a4138d865dc2b041cf300c9203054c7082c1631920b061b714e810b863180400a607ba01c232c1ee4a7b864a041da2060c07c81de2071b018767ab52706fd01ebd07ea10fc1f3f86dc95a04372552010dc9538046fc3b619201070e81c327f9edfca8a051ff29be56c1fca9209041af7067c437299201001f01dab07bd81ebc07af81b2b00cb953043121068d81a3887b954a041901d7d0649c007bd41c34)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x107bf84d41a4830282c07e06f902ec1d6c077981ea807aa81baa077902976076a81f7b2701241f7065886b018b40e6641ef02f1865c90b075fe5528106df90c5942c10fd7318045e9cf714a81b86d95b041fa5078c029250b6001881844b85075941bf7076fc1ea1181ba3076cc1dbd0a5bc7071a41db1068cc1da3062b41f745b92690fd064ef23e55281068a3b7f21a810ed631804079d076ec1e7d9653109041b7e076e0296a0a70c02194d0106b841d7d07907db801276c192207bd41eb0076b8197e06df01db4076d8a064b9ed41df6077c88063e82828078a03b61ce0187ba54a072e948241069ec192dba9dc4b072ea5424187a943a044b005048018fb07bb81daf0deb819230a08c4079ac907e07aa41dab076b45a41e86301bad341df9074eff2a5424138280d0120fe0a08437218e01079a06076b81e78076a01daa1418fc077e802ea1c010629c1dfd4bb063bc5961b295281a86c54b041ba756f00d07f983e41e649643109041da7076076a41e73063c41ea10768c1832077dc1feb0640eda7380418eca7b863a041841868063a58c6542c107fd8032540c10ed8638041d2e86dc54a040b8c953a060f254a8107cf40082920001f65077e83b41fa707cbc1f2d071a81c81ee9078e01e2a063a01832071a01cb407bfdb063801fee077b81b530eb063d92441a8c06b06c060ac1ff6 0x41bbe062292e46f0f32d07fa41e7640007a841fed0a617245206cac28a8063c41d81e2307b9c48cd0a6cc1a41da907ee05841c210f807884730407aa41e7100ba951069ee54e81541fe46376b25f1001fea0a316f07880e3c1b280a29418ee0730661095f13418ec0fe281bfe07ba81df4077f8196e065b01e6c7e848307d841e726361275f006fa169e1ea54e815e3001e7c0a116d06400dc957041dfd07b843f418e90fb0a6b41da32c1fb213b06fec3c81dfb0f3065d51ba9d95b04007e16a079e41fe524a141841bf90f0077ec1ee106fb41bb5318650a052bc3720c601101e01fbe079ac5001e7607f8859c1ec1df6781bf63231870095325043b01d7d077dc1ebd06fa5306ec554ac1af73c952a05707eec1e6687b953a040163077077c9a06fc8bfc1d7a077d018a1062d50480076162641d79077cc1eb506edc9d03e018f956b001e70074075161077c81eb406ed98062f1be1e9d93432194e01063f4187e077bc18bdfa95209049ec1bb806fb83941d7607ad01de40a6801fa527a12e065b06d83c046260e67ed5e0079896d1a849b2a325528107eca9ee10e817b6078f0193a001e6b07013c077ac9e01bb54c1d7300cb903051a802ea40c10043103041dea07ac01bbc07be1d07242c106f9c1eb30a4b82a1d060107eb4193e201e260e9064d9cc6a42c107bf56a8186b001e64) (cond (Nat.blt j 37) 0x1643b91b040178070b4017743a821a04017526b005d01c3b005cd90e486c1005c41c3a005c10e194681005b90e188681005b01868005ac1c3a008d81caf008d41cb0008d01cb1008cc1cb2008c81cb5008c41cbe008c01cbf008bffb6a5641008b41ce0008b01ce1008affb659641008a41ce4008a01ceb0089c1cee008981cef00897fb658a410088c1cf4008881deb008841dec008801def004cc1df6004c81df7004c41df8004c01df9004bc1dfa007e81dfb007e7fb688641007dffb648641007d41e2a007d01e2b007cc1e2e007cbfb654241007c01e37007bc1e6c007b4ad80121079c80120079cc00ff079e800fe079ec0076903b615201001da266d001da10cb8548040075fc36a15201001d7d0638c01e000feca70400a2b00372e9810028aa00dcba40400a2a018f5001ee70ff001ee800cba910400a29018e2001ee50fd001ee413b001f7d276001d6e00a8544040075b002a15001001d6a3ab002925009863304007aec68800a490025d89c100282300a54210400a0848b400a08001950941001ffe060fc007ff41865001ffa4b7001ffc70007ff1ff8007fec1864001ead00cb91704007aac032e44c10028b400c98160400a59001d8c481001ff0760002a5d001ea307fbc5d02a13501b2d3c1ac1c230fa078941eeb06fdc1e230a2a8192b063cd5f41e0cc03076bc031940c1 0x108731080428ba16827500652070418e206bb8018841411c2cceb01ab773c6b46330ba6508050ec00a5a028b406b842dc4c828b60a8bc2d428a56c28b806b9c2869a96f54b049c0183e0a3a429731a774c952a060ee54a8108742180429a2062ec0082977003d83dc283b0a0dc28330af1b70b1545fc6805b432450a4d9d843b85f1e9c5d589828b4169074ac1ae738f07ebc1fab1d106afc5d82ac28a773a952a0419f4733003d428350ad0a1f43cc2d9600c8740041b36005a45ec5f06cd10ad0f30a0cc2ac282f0a0dc3c850a4c9cf45e1e8d88828b01650749c1ae328b00c6501041faa0ba963804bba9c60b041ab80a41a40a281cb419ee003b86bc2a45dc5e01c711bc4740e51640ec763841c90b04021905811741631361222c29ad0ed0a0a42a6f071b45cc292a07ee459c7981fb516f06acc0218c401831950b04192df963109043885d85b45abea59424187a963a0432a58e0172507b00abc1a2800abbb6bf26c100ab01a2900aafb6bf22c100aa41a2800aa3b6be62c100a9889c02a50689802a4edfc87a0402a2068e402a1ed8f96b04027f230009fbb7f29a81009f01a35009efb7ea5a81009e41aa4009e3b5be96c1009d81aa3009d7b6be56c1009cfb63e56c1009c48e00270069fc026fed9f65b04026d06b90026bec8f54b04017e070bc017d070c0017c843b91b04017a)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x10650780a4b41922004d829b20a3f028fa0a3e028f606cbc1b290a9c41b2306bd41ff707fcc28ab0f712313512807d0a39cf14b103d43cc1b2d00fa965041d8287a0f107fb3e988424106543d0019829af0a3d428f906cb01ff407fc028f706c9828a80a3cc1b2012012507a06bc84cad97242c11d70a9a42afa6c297a07ff41af37780a8d2997242c15b0063e051ae062083b59b81a2947701887242c16a50a00a374dc62a0428bb0028ed06be84b02a64061add88bb828726a307f90285e0a2e90001c210a6f819f1075d41c6983b652a0474ea06c883a1bd41c726a652683ba52a041b63badc65a0539c1e800a3a828e806bd43d41bfd0a3b81b210a3b01afb0a1f402ea0c8106e0f90ea07fa029a312700c65020450a6e019eb075bc1c634e5fa96219060e994a8106bed1a43860ee98a8106b919b400a5d828e40a8f438c28b30a3881aef06928293a101ae30e40bf06be6a5be96c13be948424107eb50c910040a2fc1aec0fe1c29372e00a5cc3882a360ab9c29670a7fc2f9ca5d95342c3680730a2b1d3714a813c18e907ecd5fa9b2552810028e20a9841af507ef41aed0a2d428bc06ba42fc3a41a233b207ec4d0028e10a9801af407ef01aec0a2d028bb06ba02f82ae30a58c18e274a652a05d80b068841faf00c0a5b428bf0a8f81af207ee81aea0a2c828b906b981803982ae1 (cond (Nat.blt j 40) 0x41cff005d01ca81030a0f12f802e95101201bbf0a1d41f3f06ddc28f3006905a1a814cd2f13bc283c065c01ab52640068c59c49c4841f3307c9c1ab467f5325302634bb0b8642804196e00684d8c5959a430ff4af074b61b254a81277005b41ca1163badc54a069b714a814b50ba62180428280a0c9d52f52b002b86ac5ec5a41eff073f46ec39839c6a0413806ab035d1a4dc82a04cf0a0a6ccb689004a81cef24701bbc282006b0ea073a293718a814c0073d84e86d45d859029b10a2f13a7b954a0428670a1959c52b4206a981d2906d9418b41a713173b0029c5d058868476ab50032149417390dca63806087242c11a363a821a06ea324ac1004c91f85b85ec29ef0a69e14b242c147b32f64dc52a0693714a8115be0c07aec1a660ed64380592a14a8106e0bfca8f95b04012b135070fcca836a18e016f80af4a70eda438041cbb001e028aa0a2b028b20aca428fa066b029cc4201a7dc86a054064ed195edd190297b4703243ac0660b70a3c00463720badc86a041a39005f86b01ced87b952a05ef0283484c952a050f4193b0077b30f90a28818a80a98c28360a8fc28280ff00cba53046e41fe707fa41fef0064211052f037210a010e12280a4f01ce50ec863804282c0672310a00b86418041afd002925072e01cb60fa07e7b417507188ac0282c436064d01fee07f90287c 0x10630668d4810b4693ea544241007bc6cc28bb060ddfe8032a40c1069bd086a42c10ff006c08ac1d6c064901d3a0ca9628041a3f1a9a8b954a05af1b9c28ac6293254a81008a42b2a1e80aac88e01fa207df81f781a50a2801c260a3d828f416d00cb86104032dd84100db7610469869c2977101d67073cc1a280f7071d42c028b9b8d954a0612a58a81067840060e42d018b30f41a00ada8182a064e801f30758c4a45e3ea48424100a9625046fc6b41f6900ba842041a2a0a3d93855acda45e01d7217c0b173536a00c6525044bc1bfb7b91b6002b3e1aa224073d828fc072f86bc6f04e82aa20a2b0287a07088cac1c6e06ed81f7600db85104be8d944f2a37152810a8421804306ba81b77b65c91b04e885c029f114de8df001aa22f1a51ff1b7865b92b06e1b716c10a7b828eb3771613790ed84380401a1072d42afb06e8c1cff06e9428712aa0a5b4207cdc28691314eb5801761f10fa1b26ae56106ae93a88c0283e0a1a828600ba84280428f7267063c02065f419ff2710f30658c18260c5bc289fe5da42e001741ef0f82250a69cf0bf085c02d5fe1fdd8c58b829f90020a294ca41bab0a5c07a81b7116d001ba23390a2885b0fc401f80a9c45c4372a1a0100cba870467380dc8628047bc28320a3e01b7c0a1e81acf00a642104029948410a78c29e10a0d0283e208f83b698e01)) (cond (Nat.blt j 42) 0x11eb1fa08a801dba0a2e050b723e1aa7f253a1e8007bcc20b849b81c210a7c87a94c41a7700a8432041bfa7270f290842410a2dc1f41c75175001bf806ce47b15a5c90293c241bfe0a7bc18e2143721ca012341e60a9883a54fc2d07e0694032148c15340a8521804006fe829ae0a7ac78c98c7c07ac7945bc032a0cc107da41ef9071bc1c2700a84300428b007ec9bfc1a6a064f02b81ef20a3d02aa36fe0a1994ea93214a81005a0b2371be16552f20e883b457770ee076801a740c1b7a063d3aa7d96c10a5947dc016607ca09902b2d06c2f50e900a6420042b3b0a7886fc2b3d0a6bd6074ac296312f13f067a401071ba52b1611e023b1640a8cc6e499418f57829660a5881b76746f84f8de8025c84c10a6b42a7c2b012b08dd44a44b428a90029bf56b0bf0bc004b041b75282341b91bd2381611e7063a81ac18e906fd41fb3061b82a6c1802e1c081374082a79078c93e81ee8061cc58d92ef0779001b506fbc29ba52613f1bb18ab070768c1e01d7f2ee0a8c858828a50718c012a1ba2351e40a388e88183e0abe41821341a770a2e02bbf0a6ec29b70e20fc0a8fc4802b3606ee0183d12b3c373453d06bbded6997142c10a8b83d548c5cc00a4e8293c1b82331f40a1f039c99832a18a0121da83942afc16513e7ef2ea5d6882a74005210104237e1090600a2c801b52301391b11af (cond (Nat.blt j 43) 0x112106d8c6f81b37001c3d22607fac79428fd235075a48ac2b0a82e9f65ac133e0a4e94069915b425a706ac96981dfa5760028fb07fa478c8cc1d670e857d27700a8524043a8d00aa01ffd07fcc28fb7f00aee429731e70ae848c498c8941d650a7d4037151010dc421804031d09c1721c90b0422cab0484181aa41c35007ec1ff80a5b88f84c46982b280a3981fee1e20aacc28f607fd0a8c9ac922d062d5ed41af4064bc2b671b000f965404f07e1fb076944b02be542d0728419b50a4cc29311ad062941c79b8dc62a0429ea071e82e14860112f26d26b85dc62a041aa200ba823046949901f83846b09caea365ac10f4a4d862a042ac00a5981db8075817481c74009e9f882b731f70a79c1fef0a5948d41fe51b90a3b4a8c28bf3f75630818a9071e42bbd12a1670758c007fb82964222074d81fe41b80a3b01fea2792610aff50902928b8dc54a041a311035d08601069e82bae0770b556a0e8081db2074f818b0001feb0a5848c428e91ee0707a8071bc32610769c5e83b4007fa82bed071d02bf907f806d07b41daa1347a70a6fb23e5968117f007c8f0709029f5063a0b062888ec9b4ea0292422e1fc0a5f029740c29200ba0afcc29e40a9d43b41dac076e16f55f820eb2ac067e8196d2ee0658c01610a9d01db70eb1fe1ab214ec1866007c0d0708829f3063989062809ace982922 0x44902ae56f43e9071c29b7252810a4ec1c710adf4297dc942109069b7152813a887b942a04a9c1e7e39886502c111db400a7881e34078c0282e0a9cc1c22060d840a5e01c6a4e0078b02abf0a4c82936ca6f54b04df47c4e90e94a90e8cb069d21b724a813fe001c650709c2ba6071bc2a62070a41c7d3790add41b2236f1e1ee98e812710769801b22b90a6f41e2f3f600dca62044b6992d4ac1069c98ea486810a5d2ea7716c126027c00eda6406487142c113064dc92a040076fc282107fec8b828fd092cc5076f4fb80076c029b6071902a37070f01dac0ada8296a3773653e600dba5106eb72568106e947cc2932070f0ecc1c6e001ff707ff429e1070fc2a29063a0f88f8c29633e606fc41c375b306db168cfa078400a6e029ba2602721ba0652ba075d10d01ffe07fe81ff62290a4a01dac066f8ac87c12f02cc2aad0a6c86f449c79079c1dba282a201761a406ae867ff0b72ab14ff818ba076d8182aba6d95b04306db4f9a1ee992811be0a5902f5e434069b803e6076d52ac4983887c8296542a43f0029b4066e88c48b88b04d0186033d0638c29640e1001fbd864a92b0437190e010e064ca92a048a001dc0a3fc1fed1e726942b0a6c429af4b31be0a7dc5b41ab10aa903f88dcac41da30a6a42b33232066a028f30a6dc8a0307ee619314ac10ff1eb4233f20a4e04129))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x42b2b26c1a51a70029bb17e0afc81e2b0a79c1d41ceb0a7945894ac93f10aca829a10036a54a01079840372a5c117b00b0a8e41e81cb70aa842a3134e43c3d9b57e429a10a5c41a370ac9820a7bc4441d7d0a6ec1c692fd486001cb00750a6f81e320739802ea48c100297e0ac8c2a2e068d02bbe064f420a0e01875062e8a993ec1c8052307c4f21280a6bc980417e070002be50da864804d0a0d4206e17c23e23b12617e07902487282c130b888ec8a429af17a4f664da92a0400a8bc1c01cad0a9dc2be0062f4a85ce42863ca5210904b0dc95180437254a0142f0095211057ac02a548410a5c829620670660abdc29e00a0b01c6e3725681075b429ab070e41c7f2ed06edaa372568106ed83b6a1a01fc92109048dc8c193694a8116e0029f40aa94bd028603facb52109041e6107994806dac3070cc1c7954186706ec029a9071ed3c50c41e3d0abc029630a59c8f133af2233b63b786dc42a04ad46002b790a68c29710eda71804ebc1caca7b921a04ebcfc01c77071e42ba506fd8eca192d4ac10abac293e0a5888dcec81da22b1421c50b0400a7b01e3e078e82a7d0a4d0306ea41c720add0297e0a5b0eac1ca83ac3ed071d01c760ae881bf33af864b92b042ae80a4fcebcab8eb55069f8c775002932078e02a7b242b720a690297c0a5a8ea43b69ca01076fcf07294ea6e9c84241 (cond (Nat.blt j 46) 0x10b0a52f0bedac82aa2073e02aeb0a9a02c200a9c01be93a80ad942c7b0a2d819a547b46d201ef62bf4210aea462f70a7d91c45081cf00aff829fe42b4a40aa077d02bf00a7a0cb81d2407c911a50b01cf2071bc023c23d07bd42c69065f959402e1cc81060fc1ef21e64260a7eb2ea14a41062e51b09d50a11bd0a4c84ac802390a7c82c2907bc8ff42a6c06f94f065b81d200a7a11981d220a7f05e4197b140073cc2ae6864ca2b041df856047e073a829f8014d818429ef322008d41eee2b73f953e2d1a0bbc29ee46927042346a4242fc2ad008d02c02bf70abc02aee0a8fc1cef0615ccfd194287b06d07ab41eb10a984fe0a5100a7b46c019690b0901e3d0a7ec29f9142981bb71270d87218042073f029f617353c47c07aa02b3b0a6b829b230a9c9b90850881b4c841c800a5ba9c52b04bbc00a7a42c20402bf307aa4fd070a8ec1ead530082b385c1fc1ce3073e429f1006ac1e380a7d829e80affc2bf23f3141964073a829ae101ca4073e02bf03eeba9c54b043b61ca010718880029e50aff02bef3f000ca86704196000ca860059fc2ae20ab9829ed00b8722045a422643f720bdcfd81f81ae70754720029a33eaca9f54b041c3c87a942a0400afa01e7e3e90a8c01ea2073802ab33292f12b5521ca0b046dc20a7941cb752d079e4fa82b2c0a69403bf4e00a1b029a44ab26b 0x4787dc54a043b61c2013e30ae803e8d94adc19614ee07ab4eb41e7f0aa942c2f362434535874b92b043c14b81bac2e3074886a528ee9764ac187a520a0400610ade862a91342f81a20aa9c28e55ab2b3064f442ff2bf26a230001d341b30ac9418ff063e007c2b7810a9c4c8bd86802aa50a38d6a4ac4193b65ca92a04bf01ea637e2a92bc32c3a633e0096525041bfc3bb071b86c86a018743c2a635290648c2cf21fa077bcdbcdb42a2f0a8b47bcaa46c478c070ee82b770add42aa20aaa82c3b074a81d284ee0abf42af232d4c1aa84070a7881e760a9f0812d7724a813002d948c14ab4e452a0a2f82a2a0a8b81c41cb80a007367a1200a2a880190adc82c384eb32a40d0749c2afa3b70add170770a23382b12a846165da92a049f82074803b51dc3881bb90170adc02c364e932838b00921050420a6f02a7c06a882aa4074882aec3b40adc41c671a1061b51f82a3a112a4cac033900dc924051f40b85dc2b041de40a8881cb0073d8d901c2da85dc2b041e41b8032549c1070b12841acc98042663107800c9213049f4ca10bd1d802602616b50aa941cfb0abb82a6b0b08c2a7306fb0b901ef92e263c06eb9090bac197558300db875041cf21419a107bd91c47a818be42a072a829fc002baa073e42aec0affc29ff42c4a50ab077d42bf132f46a07c941cf342d071c0023d282b63)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x41d7c0acc02a7c1ccc9507fc831484201075210804196d482c253770a1c82c2b0a3d85d0bc419330b8430806197246c1338067e403248541075a419692eb52152e064361067ac04da0a9d8ff0dd4dd9ca81d680afcc19f71ab069ad39c29a607ef81fec00c9211042c2037b0a3c53a4192e4f44e72ef36efca9219042a6c00d3d758ee01d71070f8ef02a750b1cd1dca3f5372075b42b236d1b61ec8428107eea1e884281873ba2b0419bb00cb21104036e88c1cba921904dccdd21eea5681a95dc2b042a3f00e3ee0c1fe00052102042bf40afc82bfa3235650aac46f800857337342e6065c00102ab90030aaf80082abf0080a4a829260a4802be50aa80bd0cf8d8cae020afb42b350accc8fc1d643a73a50ab9899801829290a9fcadcd882c3932c0a3fc29253b40b3dd4fc1db3075cc2a652ba076acdf018fc0678dec41eed26c06cc01a6006b9ccb419b7076b4e842063f84e02af1066e01db1066d800c60ab802a3ea3b852a041dff7280afa01fb70040aff400c2bfe0020affc00828f912707f8cad02aef075b400aab81a0f982ba10ae8c1c2730d0b0c8cd8da0ac04eccc41e6a4e60a3b0bfcea0b996c86a4accae819642cc98a068c43f56cc19bd2bb203436082a3e0a8f089491ad066c04c44d86a01b6666f002aad304e828eb5b12af2fe1a80670ae809068c16c8ae8b94cd41e69 0x41def0cef654b246c1077801fa26a70090ae06a2c40adbdced94a8100cb65104ef41deb0aef1c941b2a069a43b81aaf076bc29790b3a4dcd38c2c000ab0670a9201dea0aeeddf0ee1c901b29729069a01cea06ab81de40a5e02b68372a3b742a04197800406222d4b246c10030acc00082b3100337e00337700246401a0a2702dec3be0096211041db80c1d720b2f92e01f74873b92b0419a607dfc1fe53ee01707f6193bb7700ad801db60aea5188ef0fd42abc0e1076b81f723d60aae01d663fa1f2a18864106bec21c4b4297140ee42ab3068bd3071a005d62214b042c1201ffb3eb3ea0aabe14b706c1fca910904fb8cc400794d23b5402ab207580fd1da82b3a43c3b63ef1dcee14a81ca852190614a842c1852ca1b043b2a1a013e300b07330d7640acd0a0aab01d3a73ba82a042aaf07685cee18a817b10b307d90483f2548641952ca1b0654b042c13a93bc0aa8ea0b706c1ca95209043f6e36a56812fa0018c1a8473b0acac2b01f3d0a7d42aa7075fc2b69079948fc3e4ea80101a81c780040afa800c2c310020b6a407c1985072fc29f60a1f829b2005210004be01ff70b0c82c2c0b0a028fd064e9bb4a865c21b04dfce981d2a4f40a9f13fd3ec2ca0db865290400626c30b1c02a6807692ea194a414e806b8c1d7136a37737c3b65947019700a9fd5d400605993e1075e0ee8a) (cond (Nat.blt j 50) 0x454790050b080014eb40110a0010c078cc00c3c81e340047e90050aed0014dcc1c3a0040aed800c2bb7003303c43c00083c8b07b0050ad00865200400e9203bc3b430e806c075a402e195412653c1a2506a80c3f6069f82bab0aea41e29076d42bf13fb074fc29bb4773b53a36b4534002941b02a30061e0e842003b0506b0a50608d1882bad7f00750020afe40081e270024600018c28419828019c3843a0e852b91b04fdd33fe3f4478281e260afdcc0a4c8737c184061c8bbd4b69cee4ac173a852a042b2076f01c7c2f83903882f418470788c2bf424292f10de4a3f4541d3e40fc510ac8dee8fb01a76a3b862a041a735290ae801dfe0af981d346a90a6c0ea80741e818438883f2153067e41822061b5fd5fe41c42ba301c642e41e41803844078802bf118e0abf873f14836a18a016b700dba8105ffc2ba07f206e01907a0bd07674a36f3eb10fb80372a001101a7a6b5078802ae8082beb0af9c1dfa0adf01f64321323324077f9db0f90c941de8065c4059764032e14413eb069e073e826a06af829a83a23a50bf4f2002ed20730ba182ced3f10c9210804ffcda81fac1bea5486410abdc2af506eb8ca95a04036a48c13bd068f81a6700d0b506e50307ea21ced4ac1182af1163001ad20b37a40b3d02b780afed307a73dc92a065bb5ce810adc81de80f34e8076c02cec001a4f0b0 0x100309b06d9c00ca12406da800d0cc00d29c00c9065940144077c8018b00ca85304014a301d760043b90030779c0090cc0503f0f1c2e84898201cc342b42906aac1b3b00a965704d9c29f607fa01b2406af80303e01fc60fa2d607d0acd41ab10689419b1069d01a21073aa1cea46c10a7b0f996f448ced94d80))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v839 : CC8.value h 839 = h 3 4 7 := CC8.value_turn h 3 4 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1692, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v839]
      cases h 3 4 7 <;> decide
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
