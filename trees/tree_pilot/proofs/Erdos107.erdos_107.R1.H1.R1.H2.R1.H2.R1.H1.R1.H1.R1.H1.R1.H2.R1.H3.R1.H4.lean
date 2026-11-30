import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,false)],[(291,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003a81d94c201003a01d948201004ec03b6e901001f003b2e901001e80372e801002a803fb6541002a0900edc94040084002944c003b6e5010028c03b6e44100000013c100edc8204012900edb8604012700edb8404006800cba8604006600cba8404044032e610100188032e9d0100f00ba97304078032e998101c00cba6404006c00ed96504006100cb9640407c02ea58c100f7402e6194100f6c02e5d941002a802e1d941002a002e1d8410029802a1d9410029002a1d8c10028802a1d841002801c40261d941001f81bc0261d8c100000017c100cba540404403b65541001a00261d5c1001980261d5410000002bc100b965204078029d948101c00976500401003b6514100000033c100ed943040600261d1c100194021d91410018c021d90c100f00765460403401d951010000000fc100a98360402c0261cdc1018008763704058021d8d410000000bc10076536040000001f040261c941001c00250c8c1001b801d0c8c1001b001d0c841001a80190c841001a00150c8c1001980150c84100000003c10087613040600250c5410160094313040500190c5410120064311040400150c4410060064215040100190844100000027c1005421104038018c854100c006321304028014c84c100828010c8541008004320504018010c80c100000037c10032103040000007f0400001bc1 0x10ecba88040145a0036ea4410031790021a2007d46d832ea62010059c3fb71e01009bc3fb6de010058c3b729e01009ac3b6e9e01006b03f2e9e01006a83b2e9e01004ec3b721e010098c3b6e1e010069032ea1e01008fc3fb6da01008f43b6e9a01004c43b721a01008e43b6e1a01005e832ea1a01004ac3fb71601008cc3fb6d6010049c3b729601008bc3b6e9601005c03f2e9601005b83b2e9601008a43b6e1601005a832ea1601003ec3b71d6010088c3b6dd6010059032e9d601007fc3b6d96010058032e996010059c32e59601006903b1d96010068832dd960100680329d9601007cc3fb6d201004d03f2e9201007bc3b6e1201007b43b6dd201004b832e9d201007a43b6d9201004a832e99201004c432e592010049832e95201005b02dd95201005a829d95201004803f2e8e01006ec3b6e0e01003f032ea0e01006dc3b6dce01003e032e9ce01006cc3b6d8e01003d032e98e01006bc3b6d4e01003c032e94e01004d82dd94e01004d029d94e010069c3b6d0e01003a032e90e01004b81d950e01006843fb6ca01005fc3b6e0a010038032ea0a01005ec3b6dca01002f032e9ca01002e832e98a01005d43b6d4a01002d832e94a01003f029d94a01002c832e90a01003e01d950a01002b832e8ca01003d01d94ca01002a832e98601003c01d9506010029832e88601003b029d94201) (cond (Nat.blt j 3) 0x13a0db5321904037eba5321904037cb85321904037a9853219040378b753219040376a7532190403749753219040372b653219040370965321904036e370fe4321904036c36eed4321904036a36cdb4321904036836af943219040366368e943219040364366d943219040362364c943219040360362b94321904033e360b84321904033c33e984321904033a33cb74321904033833aa7432190403363389743219040334336f643219040332334e643219040330332b64321904032e330a64321904032c32e964321904032a32c764321904032832af543219040326328e543219040324326d543219040322324a54321904032032295432190402fe3206543219040274fed9609040272fed9509040270fed94090400a7dba940904026ced964090402b22a3987640904023198654090402f0fe432090402ee9643209040262fed91090401bbfeb9109040067dcb9109040075dba910904023aed961090402a02719876109040236ed9510904026d98751090401fb9865109040230ed9410904026798741090401f5986410904026398731090401f198631090402ae2b0f4321090402ac2aee4321090402aa2ac94321090402a82aa64321090402a62a854321090402a70fedba80401e80fecba80401e61790edcba80401770fedc8804027f0fedb8804027d0edba880401be0fcba880401bc 0x4042afed9649040231dcb86490403f1426ed9764904046ced8764904046adb87649040468439f987649040466437e9876490403fcfed9549040233dba95490403f8ed975490401ffdcb65490403f4ed965490403bbe9865490403f0fed96390403eefed96290401f5fdcb9190401fffeda919040221fdba9190403e6fed96190401eddcb86190403ad3e2ed97619040428dc87619040426db876190403bcfed95190401e3dcb95190401f1dba95190403b6ed965190403b4fed94190401bbdcb94190401e9dba94190403aeed96419040375e9864190403f23e398764190403e1987541904036f98654190403a4fed93190401bbdba93190403a0ed963190403e63b798763190403b598753190403639865319040378fed92190401afdba921904017ddcb6219040372ed962190403b83a998762190403a7987521904033598652190403e3fed42190403e1dba42190403bf366ed942190403bded842190403bbdb842190403b937998742190403b7ed642190403b532598642190403b396542190403e0dba32190403befe932190403bc334ed932190403ba2abdc932190403b82acdb932190403b6dc732190403b4db732190403b236398732190403b0ed632190403aedb632190403acda632190403aaca632190403a8ba632190403a6f9632190403a4e9632190403a22e39863219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x101790cae5068101789ccaa46c1017818caa46c1016f94caa46c1016f16f90caa46c100daa0aa5868100da1caa5868100d994aa5868100d916d0caa58681016c8caa18681016850a9d8681016b8ca9d8681016b0ca994681016a8ca9d0681016a0ca99068101698ca950681014d61ca586c10168a0ca586c101681cca586c1015f96810ca586c1012f6192546c1014ae1ca546c1015e20ca546c1015d98ca546c1015d15d90ca546c1014c948e1da506c1014861d6506c1012be196506c1013f61ce506c1012ae18e506c1013e61ca506c10129e18a506c1015920ca506c101589cca506c1015818ca506c1014f94ca506c1014f14f90ca486c1014e8ca150681014e14c9d86c1014d94e10c9d86c1014d14d90c9d46c1013814c8c9d94681014c0c9d90681014b8c9d50681014b14b90c9946c1014a94c9906c1011dd4ae5828100ad8caa58281014990ca582c1013892ce1da502c10118618e502c1012be1ca502c1010f618a502c1010ee186502c1013e0c86502c10129e1d6442c1010d6196442c1010ce192442c1010c618a442c1013c10ca442c1011e8c9d94281013a8c85902c1013a90c9842c101398c85502c1013990c9442c1010950ebfb65da410128098772e1da41011fb6ea1da41011f11b50d3b661da41010cbfb659641008e7f72e52410098ffb6a524100997f6ea5241 0x1011ef2e3652c1011e72df652c1011df2db652c101ad21db652c1011cf2d7652c101286ea7552c1008ceeb661281011b72f65928101aaa1dae52c1018dea2e59281018d61ee59281018ce96e59281018c616e59281018bdd6e59281019fa1daa52c1011b21ea59281011a9d6a59281019a61d6592c1019d999e1da552c1018b3b67d0ec1018ab65f90ec1018a365b90ec1010bf2e364ec1010b72df58ec1010af2e750ec1010e6ea750ec10109f2e350ec1010972db50ec10108f2f650e81019821db24ec101791d72e8e81016c696e5ce81017a69ee58e810179e1ee58e810179616e58e810178dd6e58e810108a16a58e8101081d6a58e81018b97fe1da50ec1017f61d650ec1016ae19650ec1017e61e550e8100f9f2e364ac100f972db50ac1016c69ee58a81016be96e58a81019810ee18a8100fb21ea58a8100faa16a58a8100fa1d6a58a8100f9a0ea58a8100f91cea58a8100f894ea58a8100f818c90ea58a81018c10ea18a81018b90e9d8a81017a96ee1da50ac1016e61d650ac1016d18a10dd94a81017d710b646c1017ced0b646c1017c610b646c1017f98810cb646c100df72e7506c1004fecb660681017e20cae46c1017d9ccae46c1017d18cae46c1017c94cae46c1017c17c90cae46c1014f5d2e58681014ed4ee58681014e5cae58681014dd4ae58681014d5798cae58681) (cond (Nat.blt j 7) 0x13be694e0a015f98d50bd795d8d28cd392ac6855dccc56a4ee53ec3cd3a59bcdcc2a594e010be2e40a753280571a14c60a76328042a58ca01dba7649044e949d9068153d3002fe326410a04a52f752941b0405735744a1402a5d0e0162a4245ba738478ba5d43b040294c98156a32457c00964310402590cc15384ae2b40fd963804294842013a00a96548042b52fc29d50e011240a87528042a1d4e010b8bad975a05d4a586c14644f60a5320804bbc00097431049fc3f65ce0136a00daf21f592c127c0a874380405e20e24745382f256a0fa8438043ea1ce0100fa87406ea3652c13fa7200fa7328050fee9f50ec100bb72ff6628101ea72bb6e28101d9361fa5ac101e972bb6da8101e8f23b6da8101e86a3b6da8101dff1fb6da8101df69fb6da8101dedce21fb6da81013df2e365ac1013d72df65ac101ccb21f65ac101cc2e1f65ac101ad1cba1f2e9a8101aeea32e5a8101ae69f2e5a8101addca21f2e5a8101ad5c9aa1ee5ac1013972e3656c10138f2db656c1013872df596c1012ff2f65d681012f72f61d681012ef2f659681012e72f61968101b92eb5d9681019ea1f2e968101a86a2e59681019fe9ee59681019f61ee59681012f21ea59681012af72fe52c101a83b67d92c1019fbb67d52c1019f365bb52c1019eb65f992c1019e3657992c101abe61f952c1019d365b952c1 (cond (Nat.blt j 8) 0x5ba9590000ba873061ea50e817671770cb87280558a1e94ca811fd3273e387a953a0404752397b74f74ff496fd79d7dd89402a1c8816cbe82a18ca010cb721806e1b50ec1200194c8410a86528045076210804bdadf618a810cb86280472005b33736b95690075ea6f20c75328047b71f6196810cb86580761b90ec1cbfed8a0405ae6641c249f526016fc62d89d6b433fb063d96fe4b041e1388e885f8c81c016f96f56ad9d51bd89447a34e306d06e4615b73715e95ff6169d3f4c8c1c8fc41cc3fd4c41d05dc1d41d8207936756f56d2f907806c07712d012b9d4e50ac12f5103bcf8c05bb196a16d0db98f13899c875e66225fc2094e42ae284d96f94b055a543632ff0753ed4ab06f0fb0fcb538054b01bc5c81c52d8bc83b0f8005a563b4395ff18866f155fc1b138d6c578c962ea365ac14fc6ba64a4341342cc3405a30785af3696394376374bd66d00ba431057817f0ebad943a06e97652c157a4be2a600a5436040295098106522eb65928142a3f65a814f46b2442a190e0142b12bbad865a043fb61e01d86e94b0405aa00d9645054e033322ee0643bc783a93f1f1620614a62e214ec005a85a763f4395ef76d4ad5d8542a590e0114f88a0a97528043f65d6013682e6382a5cca016058d5a405ea7684a8492c06996b98eaeb658e81ba7d96b06eb65968166b1829d90e014a02b0 0x1101cc20fa6283a00750ee0a4778372334018ec186000a863205cc36e99524167112756d737243d13a7b619524172a73a652a05f0b73208040194dd29c183a63d16963566d0cb873804032e1d017949419f6e1952410673765fe47e0f01f81206785660af0a865380404e62aa570266060a15a18e05918c001d8c8010e8181883a84fdcf5c8500075326044081a81c19d18982ac1dc1c8db01d01e4056d263063062b47ec182556562d6356755f947900954170501f2063672542a41c81c0062b56b2610e40e67390b76328044e81811f0182f00654130509c182307c7ad0641373ef0610b86328054f81a81d57d1501fb589dffd4fc3a52f4025908c156623c060818b84e8025d91c15730b87438055f01dd8f19b02e42dd90a010764208042d44c9cc1bd002e9d58100a75310402e1d48127b40025904c15ea46a004210105cea50a814cf41a6620790a246cdb8641904c8c4581b53ed86419054c0286df618e810664fb3c646f7336fd20ee495bf014e08b92b81a0032e19010cb8638052988c032d94a014f77332cc9504281db6541905cb5bdc025508c13b200d9544056dc05f07e85280b20a44a626a5302267ea5f81240636283640764108042e1cca010cb7328056e6df658e813300763208047631341a178d684f501d48420100fe94504f327652941b042e194a014b2ffa62813f016c)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x44b8187506806a141ad5d441350ff07a0620fd875d93b06e1b652c106b13146112866b6f136f21e84a0018706be29bfad7650e815e75ab06573d5e300db9410402e50d8100ba93305ab86e82897d028d7f9a9b61fa52c112e06412b784886cdbada87a643a061d6a4ec1ba6d94b04189de10e0d9998804696b35f96a16f5061e57854dd6e4adcbec194186977b18186e00d98520402a5d4810fed85805c904c45e44cc4dd4e9d8a814ef47561c695bcf85f66913b01dd9ec018645bc2b2061d16d14c818760ef67c404d44bdc886060806a9189400ba855041d002a1d4815002a148812b12f55a30e66715af0b00b1e985219042cc02ad06e1a767f1ab2f10690aa67727300a953005ab82d4b2ae2f20cb753806df65968109ae83c4c0b8382e95f8391ec8ab802a90a967326f6bb0b187a932a061e98ca815ff4bd3fdba6d43b054ca502c10a67fd7ad0a807bb65d43b0405235ad6751a166d6a556f11a6c32e1d60107753e2a40a00a13b06384b80aa53a942a05ac4b0e81290f1071015b018625a20bd66a6be7ee0bc1780e7ba8d43b042e190e0100a8530055c432d4ca01b5d863a06d7658e8106b3a85640096323058bc58d4ac486d761ce810753208054cdd6a18e810a7320805b96e9f64ec10018355754f30b063d0f10ff5c18625ef4af394fcfdc97e10af0ba43512eb61d6817322b8 0x10e41245f175a842a05d6a10e811b20cb7528044fedf619681b75d94b056d95f04c81d504201062cf2ffb5a81ed841090532040753108054ea106810050a5310805686df594e811c06a14bd21b8c06f072a631a04582df594a81d65e93b07597a52c106181ff0014c404167b6bdb7d954a040062e418bb301d5bf48a43c598c3c96c4026191c163c66c6fa2261676f476800cb87604187b27f2c88c9f469a9ee10e812c3a418e6064815c0ca1df1bb18c29ae10e81a6b742a04b0a63108042988420123c6e057a060894a9cc681b5d762a042d4842010018b06fe77e62406a0630640656f21fe0e66380e766213d6ea7325ec5e055f908e05f85acd7e00693059c5c01803d47cbfed7a047e5f942dd90e015fc0096535054e53975dba52c11b442a1a4121fe941090406f8062a9bf01917998f1b91bb07e03818c8385de17f9d79f72c5ba3def859477ba063185845a84dda0ef13611691dd03e2ddb652c173a642a045dded05d40b7d943a043a17f85a400618dc942b1c0178002990d0100a86300402a58c0100ba631040299504100ba83504f99ef1bf93f18f21ea5528100187c59af87a82c98902cd5c9ad9bb9bf875bc53a742a05de6e9f652c1636060f1ce9ee178ad97652c17c18179c02994c010cb6538056ac183d016c906286b81e41236b0724063b80194c88100a54340402194d41) (cond (Nat.blt j 12) 0x4cecef4e94694193e08754380469cba1ed86ccd38cc84d85e64b0478432e14a0138367873012e52a0147a5319dc4b54a5cbe14a586c146cb7d852a046c00064c1df5df1da914819bb5f43be061b0f707ddaf13896c002a595012316ef0a9543804bb019b35e40097643046e9dbddfc01d9058172a5a4db7410905484588cb5eaeea3656c10a8543804c945060d5fa4ecc394cb4ddc5dc19307c48d9b6df614e810cb853807b61506411b201dc9cfc61c19b05e93b306184476757d13c1ec7234fb4b75a52276e5066a96edac46c9eccda4acc4848a18c4cac4b06c761f992c10fd1230b532080418373af01aa92aaeb65d28157501db5ce9dc840a9641806df6592811bc066a4183a5e43b01eb06381fd0a6a40018fd063edcfc9adcdddbddfc4cc191abda959fc2dc1b818df9c907528b16d16b0787314674ed6f73ff060e57adb060ec29480cb8438043ad7c050b506391f8058996a10a81652a91b048b45addea1d690ac10018f80c2c9de9da84b9a81e101a5aa9f881c05168185981cd1896060d8281cb1cc879c795ee0196e73a26607475a642a046b85a06dc29c6844ed7844f40063d018f60b077876812c67e7032dd0e010666a77bf06d00764340459001d8c88116106e43d44183107b699ac03a61141726065899d2df610e8172b1e01be7b1060e45f818af2b517d2391662245e3 0x4aa0a983888981dc5e5c063a1d4a20018bd060cd1f4f95f0b82108042e14ca017ee35d4a817c9f407e17e223c7217af076077068818e508c18b10742703316a10d5addc51fd2cc18ebbad973a0407e023a6ff220203941d14957cc9d5ccc193d3c19e96a126418bc47d75e64b04193406e074067dd8a019fd6367b410ba8187a060b0fe8ef82e0c820122e35d4e814f601ef01c08d94857bc9c5cbc19392c19e567d26000d65350432ec0b7543804dcc192f0697a706f067e18c4fec18a906c6f96651fa7ad7fb27b2792720b54f31f906b06a16601ee1ee48cdbe1e981b41b819f76303fa062a01ac99cca13f97b09b9cb01936219907e5fe9d5892fa26f37236a132193c8586d765ce81119dd2a4591d9d584214c820185a743a0418235692773610661381f501ed1ed5906922f4fa5e826a72848bd89acd984b93b8032dd50113c07a36d77d069067c98acf8c29c842017a0064c02a590a0163dba7d64b0419e95fa3a83f20628018c1c1bc08fcc807c5e99ed9fc018a41b216053a7604a447e4384364340bf00cb7240429d042010cb210805d9d0940261044115fe9580cd89b8ce04bc7b1d13fc5d872a0418ad0c52108054aa1068100ea2169cca810b853180421484201b8d975a048fc07a47a31fe6e3613a56dc92396f728bd59066f17b419e25fb76d1e4771061fc18637f73e10f3)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x419e542e472060f06d88b4da15602a614a506c1528641a05f836ea192412b1237001825060902e497b4749f5aa11b1223b67c66037a770063d97e8aa55b1e88019500c13717292647f9060a57ad83672821d50201087532804cb47537641a04186e43807c0a12aa409f039c214c42015f11c018c40c1261009631405c84efc07fd7fc282c55638372768063b97c8a85590da9c888f5fa9fc818221d2d93a818f833e2e52b32a2b75d43b0452285e3402a1cca01326063c818684b20745c1d8a909d838595eccbfd97a043fc8f35d790ec16fc01fddfe02b1027072563336d763063a57b49f14fc24b1063ccce49f4ff49d419ef4e7065a56a4cdc7e0b01fddfd82acf26f67a43e108b59b98c8db1d8818e85ec27b53e0872108041910ad0941829061a4cd45950bc2a14ca01066bc301fd02a0c7717b957b3b527b0029cb3606f87e8b85d43b048c9fd47d831c84201073c7d852a041c0ae48bc8cb61790ec16f201fb9f8c288633b6f3b87d43b05da88b5ee8182c00a8750045b8183f2b522b3b7a7b832a048b5bb8eb361f90ec127117c571063ad84a54b70607c07e97e807d065988a5ed9ef1ef8182807e6098c1a270688419f26747b272852e6606326aa5fc42a26d27e062e0f73c07b27733844193e0ee3ae2fa3e03f80784173a22c81a100a7322055c418f1777bad753a052d1480257a 0x1069881a685b37330a9320804cb82a0c820172b5b9064f69db652c16a657457e0b865380402e60c01630064a08a58d8071a5af72d0699c02a1cd0117f064c002a1cc81064ac26a156b57b461062c4bd02b14bc19750019af18fa0fca96e1ce81062bc6daeb61ce81532065c80066b165af7270698c4a56a5f9d7bc1a34068d81aad6e106a9001d9080106980bc818222c036e50c13e33ed0ed875804de802e1cc81fed8649047ac19201ef16e0658832dd8a013bb00ba741054add06815272f4065a696dd0a81bad863a0418a300183d2c96fc068e03f81aa26b6327620a0568d5f5eed78c3c57eded59c58ca502c1732940b056bd4e45850d4c9d84281370062916c07858802887cc193833400ba861054ae186814f62eb0658296e18a812b5061ec00d7900081973001833061d018282730e706b66e3a877e064918a0add5e846f2574007532204021d4d415f81eb2705f61bd3661b90018300e406837d73566b2a82707fd51efc706685784be578c8c09c9cccfc442b71431a40628cbe06fc29cc42012ba5347e800182e0e249ef41989b852f72707313ef0a9630804018c40412b36673a1777063f5884ac15cc197d36b60a91ce419e84311b90f82b7853941b05f900066ec182a0be0622a26ad4715c981a85994dfddd418fb5ff2ae571009865304dd9cb9cd9fd9ff89988f052351ab43e) (cond (Nat.blt j 16) 0x13a03a24a300986e94c824157b532910b04192c061d00068a82d02c828418de941ec19a506b8469c1af10b534c2489850c183b6e1732960b058c13d819ee064a8494008186966d471061d419293643355a5067a400b10689dc88d94d8c19280c4666061a855158019a4002c01a2607d0678d8a5b943a0696d90e816630619c036e44c1414f019a00018be77d0ad75a873a0402a1d5810e806b9c01d50d0100753200576f9327640a041ab417a00a5324043a94ca010ca53280403a9d50100ca75404a10cb8cd8dd5bbceaceec3632910b058c92b88e418fe3ae209b40062c8281dc41aad007643005bc06dccadbb0eb85c0183c060e14b2d93646c1065b616d90e81b74d91b0418f9327410a06e1f652c1061a49988c8e9c006ae019b206ad81874060c18d0cfc0259514143b063ec5066a44b5d964a04f8032d50e01001d41cdff1aa97d0d847b0ee88bc0060dd7854bd4add8681060d0e884ec5900072763069f581b60659d9281aba5e500a6430041a73069bd9b0197200875410492953c63ff483b61ce01065b3fb6152415e70d8532804021d4dc15c006b73c4520d6f99984150281a761af0658018b0069e04f9fd818c21bc0611a40a93bc001a8187c7f55eb6b173b4110da8738056f1993b6be62c10eda73804c19fe16e14c9902c1532760b04beccbd946502c1577327510a0400625b5 (cond (Nat.blt j 17) 0x4183506884fc10d5eccac433f91f787b954a048bc3d019f40049002dd0c416725a0437520a0419f1b75d91b0594a442c1062e400ff069d419312c2b8a0ec7f00e506c9402a50c01067fd3fc85bb7333a1065d41c0fac3650c201066f839019ee065881b2a1f006dd1ea0f911b91985062886e93a13802a12f8f9c19a00a7065e99a079419f443006cf96b94edd0a812e8733062e5edd4ee18a813ee6ae437620a040064acf811b0187e3e1001a6e0e506cf16dd3e432cc8201003d8192873d4712f806194e8800f50649c291d981bc3062811c0025900c10618ce8000f3069a5aa8289d901b5f902e819e466406049b6002594041061ec036e54c13c1ae6060901820067b0eed0804061d1ac032e55201062dd946442c1062b18f95f078019be1f9003b9efdb301ae37fd3b806d9ddec2d419bf581821067a4ff4798a327540a0598819f0007543004efe59504241f96541905cfd952442c106f0d865380418a1874d91b07b63e5ac1078001a3b0b2875b94b046f82cc19b30018f50e2072734759e8014c80c17b30a9066cca1cde0ea4196d43542b532610b0418663a9062900258404162b061f4ea95b55c52ac19af0ecb538041836fe96419049a87db2dfa5ac12680018ee009640504025941416353a1423067ac183f065064002e41a7e063ac18606aa6a2009760304dfd0ac1d0183d 0x483384f646e2b82b6001b2d16806af818396b9401d03dc1cc1c4b0627a7078363062d5ed5ee418bf2a04777c18eb069ac182906cf4ff04bc32a1ce0124ccd1e91903b29ce01ca7d96b0419ba068c04c84ac498036dd941060ccac6972dce81430061d818722b242d4f00a083b642a041d508201642910b04006c904fc1ab5060c1ac0706b0ee06a068009641705877d06e339062adeadebc18b527646d5418e1069844941a2f3f23f0066d42a1cc20172046a12c1262f5068b10a9ff14dd90a81426007530204b98b9c1dd94e442c16af0fd7af004e4196b0650e87aa060a81b640ff27d068b84801a2a065f81b6622c06ec1f9019fa459a18f9de9de1db8c4204aa4a2061062f87d93f03913e819bc0e3066d88841a3046c3254661341836ec142dd88201229467004dc1966067e018f0063d0036a44c15e75fd423068dc43b9066b4011ba1c016a5a068d5084ede96e18e81066a804e90cb4308042950c2015754ef6e30669c29d882013e1004b819734e90b72401d95001069b81a66067c82a1d520106df81b6b43b12e7b9060fcadc3061d59ed6a419e531eec18e50ef350e4b2f80a84308050f818700678803fd1fb188d03e419f9001a7f129067a82e140f67fa0ef06cbd50e97f467a3002e50c01314a41a29497940259444173c7687663aa065f81e4fd01ba0241afc060e8025951c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x5bed39419b14281806ac67642606b880315b538c19af06d950e10a50e41a77069841aa766736f063c419650a70874308050e9482810019b51a32538019ac06d88187406ec09d81bfa6f412542f7f00096415050d10d41f01a737e17e573a542a04186206a9019242eabad954a06db6552810c87438041a7f0cb6438052c84b41824a63b62b04006d805ec1af1061b01ba826e6ec161162069b04a9fb029c4f029829018de376063c9fa01d418e842f2b37ba42d4aa0ab06b9819f2072135063f81a7e1019340efa76d91b0589d8a58941a69069b41a650fd4ad0ed3664674a76e5332464325864d91b042d49c9bb9fb8006cf449c181f94186913f069a5fa418ef42c42a067bcdcc18e546b060cc28c2912066f41ba526b68d912ac1af7067d51d44a935019ed181b684e987d965a0419fe461061b04464061f9c0a85308057537420a0400e719484006ba41b38061904e41fc4d0489b7e054cfd2981a3e5fe7e4063a909c4e8d470392b1e88f067a0db818e046607e16006990b06e80998c067d89a75b94b042bd0f0187d75b643a050f93fa9721ce81a5cb63a0721f652c10618fabf722814760fea75804006cc05ac1ae1060f1af130770fa07607438195ea81ecd9818b87b87bc06388a8d1e818818ee069b8182c34cdd1f81a3613806dd8dd6196e52c113012b0ea873804384916a28187c 0x1069a2196a4ec100b865204036e19410daf5ae41af742bba4d91b05ea819ae001b6a068dc1a3500db9330419b206099ea09bcecb21764ec1875b93b040321d4010ec8758043fb1d60154008193400306fa00101bf4005067ec2a5d0a01004067e51dc00c1bfe00206ffc0067d079418b606fc8ae01ac1ba452206da019ee3b115e7c75aa7fa070887991dd3e04f41af206ad81a6a5ae00a732105a94193b0629dfddfd4a75a643a057a0d841a6406ae13e018b0062e87c7eda6a0492801e1067c819d3f819ea06e8018280ec72273400a9732051e81ab10019ee1bf062c01953f01b623ab067a01b7e6169197f44714f206ac1a81fc8800dba65041a7b4f3064c43b21ce0100c87320431d90e01ecfdb8a043fb1ce014e00018a906f94aac1c2f793d419e14802588441070c0206ac05006d9c4f3066fd07eb727dba521904d064b0192a401a74dba651904006ca46cc1836141ab400db9230584ef066ec183706dc4c7e7464068dc18a306cd4df81bbf2a5a53b92b041a74064c81ab42fe2194ea4ac10638c1a39525062ac9805815e41927006bd54ec066e01b6e25f911841aa0670065b81a34062f1c802a5fb818a006cc8dec1bbc2a243242e9364ac106494193106ac4bec606a9c5653a42b0418e0068d9488cac21d4c2012ea53a420a041b002f82f90628c1b350019b83c036a50c156d) (cond (Nat.blt j 21) 0x594a906c107a06acd1f55a90901ae107b0c86528055d0037219410fec87807197652c1ecfdb6a043b194a01009adbc01cb3072e4edc1aaa06de01bbaca7d94b04390187f072a41ba306e9c0369908152a641a05ca99068100dba67041b792a33b352787a642a047881aaa00dba85053813a4ee4346f2018f31d2cc5ecbf98b040ecbf96b0490feca780619764ec1caed65a0529594b646c1008f01c01a7b06b841b690b6061c41b79071e41cac7d8dba621904ee5626c3fa4819f4067e86f9c881b3c4be067066c82fce068d063b706a812dd3801a2a008641304388ecbed86a041b74fed841906eb610e81001c88d9aec1b73583a1cca0100873240568c9c53d4972a531a041b6e653d91b06eb590e8187ed65a07fb590641001ba422e06a0a80618c7ed2b41b6932a410a040294c881067ec5f92c55ed2a0c36d87b943a040060832910b05ef92a01b6400a63200402a0c88136f1a7069b0d815f8017e0645ef065f40068d19061225071901b3e20dc81fc1c6f24187c061f81b6207e06ec81ae406ab94e832d94201065e6997652c165a943a04a0c873280419c2953e46901ba40699819ba7b665a910a04efc183137d7ced0db87d93b04006dd18487f81e01c680096311041874061d801d90d8106ce47a5f06ae41aa306cec1af106a954c4196f65b943a040299044165a843a05f4f1520 0x53c36e3e52c106dd3b2fe52c1067950855f3b3f6de8176cb43a041b6f003d81c370f506b90a06bf0ab81ce3170578670064c81ce1067f01a81aba06ce01bfe66a07f65b843a05d6e10e81a5b843a043b2dd6010ecb658048dc0372dd416685a13d4ad90681065a500ecb5280526245000f30f20f40ec2b806fd41c27132063b550ba742804029d0d010da743804329d0e0100a742205969d0e8100dba750558d1c8bf003729dc106f9c1b39071c41be506fad4cd0b802ea190107952e068980299098106b06a9c19e90618d5894cc18a73e0681a673eb63dc76d94b04193873027ecaed87a043b1d8a01478cbed87a058cc1b2506aae96e10a81ecfd87a055b83b294a01d86f94b041935cad865a04006acc2e01be10fd3f006ca42063d59a4a06ba4b57c37b002f82dc2fca8cfbc1b2806f8001d90981067073a831d906014b21c1ce7073941a7a066f08063e8025040c14e83770be068e41a3f5783fe7257670708c1ae506ebd6d41ba13fda62d91b041fc036e90c1242c00321d481431edaf94b04b882ec38c2bc006aa83d13e81e81bb606c91dd8fe4006ab02bc2b89e90e401d4c901360073841cbf069c819b4060b818f2063c12bc03e6114100f9645041a30068d9bf1cf81b780a3dbaf94b0443f477106ec418019bb63e52c1ed6f94b04a0029c1cb206eb01bb0070801afc5a8)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x57891996cd8f721b652c10710ecb728069fb21a8106d72b641a07b23e52c15e006be29d7212c1a7c865a05088197c001c7c13a162069841aff06f06d841b6f2f32c1c3b0c26af066434435066c4dc4e438001c7b13907494bc9af81b6847a3ef4f206052f141841bb4062068981a3e4625bd06306406ec80071e84e0c901d242f16bd06d9d1e41b41b3f241bb5070e41c696b3068fc1afd0758c1c3d06db6996e52c106c9073ed57200db84304036e1141062c1960842810ac06ae6e0b646c10744c3b299601001c731391382fd13106606ce0ba81cff1ac5b4a76b94b05aac196d0618c197f075881973068dc1af506c958e4c06d941b73070e5bc5a95ce402e10c01429710a9d78029cc9014bb36506e840298c98106df09d0029d080142a4355be1819a32e900ba64305a881b9a9028c032d9501b6d843a052bc32d8ca011d6c41c2506b84b9c012e12a071a4bcc49c1cf32e06ac06cd91a1c06cb81cf51a25aa070a01a2e0097641041f1a841963069ac1bf106bac1afb62f0a87428041b68074c01c2a0640ca6438042990420142106af0197a241af00d9e11481b7226a42c5b52e0065f99e8198b888a81ec1c2063ab5d843a052a001212ed3b753c00db84106197652c1065e81df2bb61a815b00feca5806972e0a81001c3d0fb0739cad1a801b2a43c06ff01a221cec52d03b2e1e01 0x107246d06d12d06be81f81bbe06fb01de2072f0dc0a5b4a64b91b042cd9303b29c20174eca8d94b069ee4428122e6240a84108041b37479864b91b06e13646c1067c436e19601006d81bac073c06b86d4de81bb306ad438c1ba36b70aa061fc19af06946406412406bc418e1067f47a41b73076f81db7367076e41cb306f8c1e002a59581431065e0ec41bb4072d83e81b327fe529d6e4ac14fe5ae383b2a1e010eca728072a3656c1ca8d96b050c57e7217652c10c1bb64e80af5e20688a9ed94a81127524126001da6068f01aac074a8edc02e1d541865b93b0614ae46c15b5652b91b043b214a0106fcc6cc4009ecaf96b076dbe52c12032994a0106fbd94ad06c1005ec3bc1b6f6a30eca75804329d4601ecfdbaa05407ffdb41090432a1d60106e921d6d06c1005cc5e85eccfc1a7a0a806da19f01bc1864065d0e429243a41ab6681b38377075f81c785200ca7328051063cc7e99dc0329d8c166606bd81afa06ec92a9fc01c3c7be241ea972d0a81622ec7f96b043ee9f2d96811be5f12bd75cb43a057d03b1d4a0101bd2e365928106de401c1c29fb2da816eb6e106aae1ed90e810059ccc81b3516e1663418370659c1a6d0bb075e019a906cac1ec1b6d06dec1d71071ac1c6f072cc0372e1417266ba63e0efecaf98b05643e07132b0ecb438047a960ea7328041cdb94eb9aec1aa5) (cond (Nat.blt j 25) 0x445ad00fec84047f43fa1d6010089c898fac7fc1d600e6063c01a20078801ab6078c41a6206c984d01bf47280fb423070982e92d42d41b6267f0ad06379de1d104982e1c0c1ba8066816a819c7eca807f54c87d93b049f80074fc88c7f48901bec3e906c903904c81bf27260f9063b819fe0b84b30b306d819f42adc6803b2e101077f41ab3074943b2e1a010790ec86580403b2e081075883b619601074c41b81bff71dc403b2d9010ecb6380449c2bc3f479c1bbb3af078841cfb070ac3801875061c41ce15f700dcb4704197606de818660618056f200dc8670721b50ec11f1172758632a045cd7d01c80074ccef41e23068d2d9764ec10648c1a3f22b06ed40372a14106ff01bf4283faa1e010ea8728043aa1d601875b92b057b41ac3a994a0187c652a07abf71a81c65d43b0406b72665f9267066a75c42b0579c00749403b2e481728066f828418620078c7881f51e01ae91370778c1a790f706eddbac1be914406b9c18610ae06da7fb2e464106fc01962a7cb93a055ac81bc06806c07d0079c7806fceac79803fb2d4106b9439c3cc1be506ecdb9c2e818af066fc1e51d01d01b21a7b643a044c81dbe069d0f841ce6072a1972d0e81a7cb43a061f2d0e8106f9c406d84193b565a75b93b04329d4201060064c41d41900073e46dc6f8e8c1bbc06af83b01bac6e00b3062a019b8 (cond (Nat.blt j 26) 0x1078841be0641950b07fb544241229ba4d51b04043307199dc01db60c032e1c81070ec1961241a7120acc18f9074cc026d26b76e070e88c4ad02074d01bb406ec15e9f901a7466e06580026a26c4300718c8c080c8753805e981b6287a653a04ac5fd41ba55aa76b070dc1deb0096541055d17d01a2e076e99b55f01972069e01a7466a865a94b05ab15e4fbc1d25237063c41c6f00ba913042009901da042a266070ec01d4c8c10a97538041df406cc4df01be1066f41e3763d06ca56008753404192c068f0e7385d7a01e6b1a8064d81a66337079b41a7e06d981b6a229060c8c8cd91df01da606c901baa52206ce83b618e01074a41a7b87b653a057d019832194e015717291b77270ea8538043b194e01a7c653a046cc3b21c2011b4070e42b0373d87a910a041c28068c80069cd7b41c630a800ba865042d2e99506410ca6538040075b41d703fa23623406ff4db81bb3066bc82818ff068bcb064a41a3900dc953041e2e06b881b3806ce81b3c201c64070e81c3c73472e7fc2e1f2552810689d8b41b6f06dec3981cfb7a5865c94b043d4a06bb08e81c7e07081cd0406ca21f194e815e50ea6538046a1be8189c00fd01d6722e06fdc8c01e2906af41c357f76290873208041b3200dcb87041c3500874340418f606898037258c187c964a041b660bd77c87cb63a041ae36f9075a01ab9 0x100ba86305bf5eb8ab01cbc5606bf5eeb85d94b069ed94e811a66604ff068d1ca150681070ded53646c100adcae11f01df2066ac1abb3ac06edc1bbb06efc1d067661ac4b4073841ef5078d5fc41ccde002ea19c106eb8192c06ff81dc1d72075fa1ed50e8112e5e7178331db5f94b04391b81dfbabf6da810bf001caa2b3477078d9ed01dfa0728019c199d06ff07071c01bb6065f01b81aac06d729064f8193c076901d78075c1ca9bdc1baa06ce21e950e8187a542a0428d2c81a2a72a541a041c2d3aa2a0654d91b0499eeb594e81076b40102001ca31402ea5141075c18001ca046e07785406fcdeac1c7779e8d8d43d94981a6d076077c5d7a987c953a0498c19b206ad802a8071f91b1206fc5ea41c7571e858cc3d14901a6b7a7071e41e2b07a2393002a5910100ba941041bf706ad41a3b377cb9ed4b04025500c15f9009541305be50881a2400a9532049672075cdbf128c1d3f07687fb50424172a651a06e97506c142032a510a040071cd184706f99df81c6a45dd98a03a53e41a6000a943404ea81d39101beb5f132a940a06eb654e81075e4043d2b76bd6bc069c81d786f0064e8ca95028137237423006fd49a00071b41dae27743b2ddc1de01c64074f9c881bbe06ee81bb606891fbae9b552c17b700dc94304700a943205ade1f250e81074e01d720652b86ba064c819f6)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x59fd4f81a73061071dcfd01b058ee3594e81328410a0432e0ca01001ceb2f64ba2ee066fc1aef0b20647a40b307a981be31402190d81008654505cf402a18d016a6070b99c01bea062881db076a3bf073c800739d2d8bc9b073e419bb06bac1bf506fe42b8181e801cfb0af07a881bbf1c85c9076bc2068bc1be907295da41cf150ef99dc1b296e2012d4bc41ce60ad0ae07a841bbe7c1cfa06fe061c8076b81bf4681cf85819ba06ba81cae07cb81db06a47e41eb06d901b2a10186600b65410402d950c13c1cf21a84002ee0738cb9da841c6507cac1b61077ec0150800106c981bf01e70a90aa079f41bba6c1cf606fd002195041a85b94b0402a14c810769c54c1cf13d5b41837078cc02e14c81070c81ebc3ef189071a97e81a62842910b041d7f6e163b842a04006fa41bed1a800a6543041cf2729001cb92bd072ecb901dab67706bf41f2106cdc1be71be0769419393ea07e065b41da1341ceb06f8c8c42802841e7406ec42b802a195815642159899435f47b07a817a268a7cb53a040072d8b85294ae41be4281ce81819aa06ae81da07b46b806f801c7e07d07e079c41bae5f4060c89b50e08c558c1db0081ce026f7250778019a2001cb52e007c07d079c01bada7b853a044c999148dabc5e81c72001cb32be4a21c1ce50669c1ab706f841c7b301ce707a07b079b81bab 0x1064d81afa42b072981b624260b46ac068c81a7406ae21ee54e814fe077d55e81d3d831940b041828b8d953a05cae0c68172a0788adf654e8100cc41e6b4f50c1d3007f52d181c7a064c01af44252c9a7b953a053841a3906cec007490cbcca53cc1f54ac4071e0192e06bc81d380eb0ec07afc1bfc2b05af5b006600a8534041deb081e2d2ec068c41b39067841cddc81b275b1067bde95ffc1b67070952d4032d4f107b529081c76064b01af01c2d1dc01a3606ce00074881cff07998cb13c0c98607a528074d41df3076d5edc1c73071ac1ab9061b5ffcda52f5c8c2e4b9aa2e50e8162f077c01d32077e802e1c8810e9ee50e81074a0db9db01b2c078a019f82e7001cfe4ec3283207b306ad41def071bc1ce9076cc7cdab46fd5b01aab7f5067d41cb136e116d9fe47072d41a632cdc0182d001cfc4eb07984bfcc94c98c9c1d41d300e30e407adc1bf40739019fa067c01b2a06c80fec1c01d2e2c1dee076c81db0071b9feaa2e55281b8d954a0432dd0a0100a8432056c57c41de87f4060981df23680b86548041d21a7b954a0418c3a9d0e0100a742405a91fb158c1aa2365072b01a3a72b651a04d981823001cf22f52fd4e10660749019e606bd81c20072e81ac1d260b90ba07ab41bea20185cf5fb8bb01cfc5ab5a06ff62e06200db85506e365968106fc81ba0781869ed50a81) (cond (Nat.blt j 30) 0x41de2103060941d3806be19fc1cf00cb7318059d8186d01bd41d2c181e6e119d4501d072cd39019270b875280406c18e9235065c5ac418a16f4001dbc061a19d98c5fd00074ec1dbb0769459d4d139939402dd4881dc86109059cc1cad0c8643805fc01d2400dc14d1254da81eb707bb5d981f2b072fc1b7b00d9644041c6a832940b050fc1a69069ac192fa8b832a05ca402a0c80106ba41a73079ad9a5f8418790769c1d6b6eaa5b832a069ee18e816ea7f4532078fd652b831a04052c07ea456270a54108043071a81b7243606581fa01d8c42017220698c028cf4d954a41fa60043101049c418b1075fc1d710758d8dd8da9d6e12c1063998e14adef81c7e06e909a41daa0c183673a667b73d91b041abb072fc063d6fb06dd9f880101e3d0040798000c1f3f00207d80052033c07de42a94e16441ca5064ec1aff381d3b31b847cd1a06141dfd077ec01950dc1060a0182e66c73266e63f062b01e2a08182c060f9389addda81bae06dd01f00074bc1e7433a074c0cc8cd13f837b41140a85364eb2f407586e3650e8125af8e0f50f607ba41c265e75bc06307e06998bd50cc1cb60621a2001d2d079c8ce02994d12093a4bc81d3f281d3721af51903d1f983d41ee8070941a75070bde4245bb0639c1b6f060a41c737286b4073ac0079c53eccc4cdc2949074d876bc463222533301ca0 0x10c7631805ef8010c40c1259ca9f2e1a817f62a72bc067801da0073981ce21bd06cf1fbcbc0af4cccda01d60077f81df0c7ed86a04af53e83f698ae46c13b823e75ca62a041c337ba0033bf00763260403bb0a23a6066d81ce027c00ed81f96801f23120681dc29d8c6012894c1f76074a81cbe072d81b829c1b22066e0197c00a86520402ea0cc107898652a831a041b81df3060b9cb01e2175a832a05ec41d7006c988698c281065a41ebdbad932a040076079578072dc19b10f80a86318041d2206be82dd8c6010629418b307cbc5076c57060b419ad060fdddd49d8c681077e0183b075a885d8c28106bfc19637b8b7d932a04007057207a941cb1066adee41bb9073f418257f87aa009652504183707599886502c106bec193f0a86218061b64ca8100ea41b81ac1a95b4e84187c7a007edcad818f6077901da800b843204abd9e8ab539c9cc8bc8fc52ae0608c8ccd063e419a52a200b6436041d640729a9fb61a815ea2f672b631a058f81e7400e90187777b077ad06a8060b81d6100e88dec19559c1a0e8c1f200b87428041d3307badde132af063bc1dbd07684aa59d1384556a667069f41be72e71c1cff0748dff61cf646c1753b91b041be30779c18ab7dbf9ddd4edd0681063b8037e0600610632ab075f41efb774074cc1d35576007631605ce5ad29ee19681060a1fddd6e18e81)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x56dcf80880282e0668d0c15c4236b06dfdb95eadffc7dd49c18fb36e2aa3fd0639c18f1181cbf1c007cfd0903997a50941a43a03a8cc81df206498be58841e245b60a0d5f801c3a42f201da21dea9ff9ea09843f55854071a019761ff1f6007541307721cc64136b77b2a7db8741904fe418e3063b403b29d01072ea9f2d8e81001f390e43ff3f932c077b019205fb5b006de0eecee44a41e260e700fd81f380bf28ff838438d789ee5ab14d85c1952e46c1265079a1590abc8e41e247752b4266758643a04021504c1061d802150d01a7ed65a040214c8813ae122b8d643a040081f750050800b519ebc1c2d4e30609c20658400b60b40b83eb5cfcd6dc3142823070b1eb9388c801df2078061b801d4c4c1061f81e2d060941f6f2f90628d4c5707b2f80b2078e418e57e96f60b106dac1d6f016d4fac1de707db81bea06f801ba606df81aba06a901ab60098631059ec186007bbc34bf060cd8a41e2b077bc2992f01e405b30b13e9283073c81bfa067b01af206bb0182200b8634041fd89c03e50b220be81e280c193a2f4061f820100a54403e30ad0ac3c2c16b96bcbe01dea077f19e5ee5ff8abcb901cb00768819e8070c0b941ce80619c31d8ca0107f8c1ce91e46ac6af00b9431047071c8ce4db88a7297a4ec11c0329d4013be00282528ef82a080ab5aa07c8029c1df707ffc284c 0x106a8dee81b6b061ac6060f9aa0a0a9652804ad81832653941b041e6107ecdc9018a27b6631940b041e6a87a631a04006b623064c018610a0d41e66181dae077e01bae821940b0419f1b8d932a0432e08601017fc19c192c7b307fb41e62081c66060dd8a8585ac4043207dd10e41983ed0e97f83fc3f4192b6e85eb367078e41e27064eccb8ba01d75588079847b4183c7b242977376b7c18b53a67bd4ad71be41db718b849d84c819ab00db643076d904241077d41d370609cea5ca190681060c59ecefd89e9ee14a8117b23034eb0c003e81843d90d5091d991362078d0b829f2e1681066945e49c05ec1b612ff13e6780fc077c404334327d0ac3e01d41f6d5f706491b84d801e20064d0c9cb841d6e62f5e4066c15f8fb4b9418ab077c01d3222d06690183f381db056b06aa81ef600db64104e8c377c2b6063cc54ab063fd5e6d8b646c1280703c50bd0c17d01f6a0f50f256806a9ccf41dfd064c58b1784fa81b3b071dd18c283a071ac8a81ded32457b078f4bc92ae1d6d0ec123d062a818290c8e0a9cab0183a063d018f800feca4048e400f207d9c3c15941e6e2a433a077e96fa1f2d96817fb2b73a23b43b1c8ed65a0418ec0c854380432a14a0113f0018b52ac0629c18e9062c8c92972d8a81001f6042548ff90981a83acccc1df30649d88818f76b42fa2b407584ae01977) (cond (Nat.blt j 34) 0x1181bef0ea7208043066987bcac143222b4065a8bccbd819a007a881c34a7c652a04ad4ad8016506a076981aa03f7065a818ae065b0378197a07f98a90283e075f81cfc07ab01e7087a942a052a41c35065ec1ea73f82a73fa2b43fb003b21ca012ac065e419a14a7079b400aa079d459198c4065c9ceda0660a0e81d7a56e072a81dee061ec02a594810a0c819b707bac1ee9064ac5199cc2821065fc7219fc1a71079ad8e87f818f47f236f07dbed8f506c17660029c585980196f7385c18c2837073c41d7756b0729c1deb07fb41a3f069fc02e988c1201877066d1fac1928087520804021d490166e07da0197a00532020549904281678069a83cc1e646331f75c18ee43407db81f7652a310a06e8f506c1001fc4d41fae079a84d98e1b00db947041d7007f92996d0ec10a0b41d6d07f9c1a2f068d41c3b06595cb8d071f41d7507784740600a65220418ee419c81f68101a6c66c063f81f60065c9cae4c6810ec078f41cab42e9764ec1734001e6463213012f133070dc987b652a059b94071e0b300194c9c1063a41fbd0a09c1d67068bc02e98cc1065881f360fd223070b81dba06399cb4b82b631a05ccc2a08420107ceaa2d8ca81ba7d95b041e34018a91801c81e3c128064dcd071c41b691700a0841d61072fc1d69076d41e6d0cb87180418677bd434061bae3658e8106d8c1a3f (cond (Nat.blt j 35) 0x1071941964064f84d01fb907fbc61c8101a21067ed94e502c107921a530a04007aec1eb812907ae81fff6a91aa0ac0a2801de00a0078d0a070d01e7e069e12de1ee4ca811765b5071841960064e81fb500a972205c86502c10c872180419ba060d4036a4cc107ca5d6a4ca8107dd02924064f01fc21d486016b352a631a0418a107ed01962001ff61a11206a017e077066cc1efd0a306a0a1dc1d31241db70739c1d354418b672d28606ab41be30f31419bd07bfc1ea985a632a0616a50a81060b81c6b071b41f27066ce99750ec14af4214bc4e44b0005e81fef0fa07fc83f05f59f01fc2873076ccd729073066bc1ef90738c0214c90106aa01bbe85b632a041a79062bc1932074be16e50a81063074a8036d08c1062ba1d6d0ac1064f418bf06ed0037251c100dc423041db406ab9feccd4af81972331066b94c41a6e071801eea85b932a042aa97218a81329410a048bad8b506c106be01ef8065e819742e04a30668800b716d67007f983b81ea10a09c3c12b01cc4f89901c6f5a00670668c1eed00b9850055e81cb6077e8197e062899e86007652004192c064a43e818a67ef00b9752041ef207bc018a106ec01a419250649c1e76066a819be6a50a85208041ba3527310a04066a07f802c85a01b41da906a8c28610768540768c1df52c807dfc18b1061d4fe91c1ff0196d065cc196f 0x400831019b2004501ab300414d0cb1e866f0050688c01505ed005441b270052d7b40141eeb00407bf000c1f37003241ae0003202064f40117a00141ff700707bb4196700607bb1e8401c1b7600606e9c0141bbc0056b6071fc011ad41ca60036b407384009acc1ce801ac81ee40a0a04c82d41e3d1a05bf0a9067941f2f4c293307a9c1c6b070f41aa1065ad3802b9f1c1ebb067bc4065ec02a1d50113d0a852180400a095abc6b42982c81e3a401c3a07a901a7e4bd20407ae019ec0a87218041e01de70bc0688c85d4c2810c012c0a089ab01ebd1aa0a30af078dcd070dc1ea1069ed2e8517a5b9))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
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
