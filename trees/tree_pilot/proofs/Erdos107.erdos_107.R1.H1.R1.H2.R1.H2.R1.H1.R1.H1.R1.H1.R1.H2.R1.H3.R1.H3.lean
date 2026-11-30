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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,false)],[(291,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001f002e1d941001e802e1d8c1001e002e1d841001d802a1d8c1001d002a1d841001c81e40261d941001c01dc0261d8c10019c032e950101200ed95504007100987570400fd00b96560400fb00b965204007200b765204007000a765404006e00a765204006c009765004000000cf0403b65141001800261d1c101e00987450400ea00b96420404c021d91c101100876430407401d9518101b00765440406401d9508100000017c100cba340400bb00b96360400b900b9632040000000f04021d8dc100d00765360402c01d94c8100000007c100987270400ad00b96260400ab00b9622040000002f0401d94981002c80350c941002c00290c941002b80290c8c1002b00250c941002a80250c841002a00210c9410029801d0c941002900190c941002880150c941002800150c8c1001f80150c841001c002e58481001ac0250c541001a40250c4c10019c0190c541001940190c4410018c0150c441001ac03508541001a4025085410019c025084c100194025084410018c0210854100184021084c101f0074213040740190854101b0064213040640190844101700542130405401508441016007321204050018c8481012006321004040014c848100e2c010c84010000002bc100b96020402c010c81c10040042105040000009f04010840c100000037c10032102040000007f0400001bc1 0x10079029d94a01006b432e90a01007801d950a01009c83b6d86010069c32e986010069432e94601006e031d94601006d829d94601006d01d950601005f432e8c601006c01d94c601005e432e88601006b01d948601008ec32cc8601008e43a8c8601008dc2e4c8601008d42a4c8601008cc2e0c8601008c42a0c8601008bc2dcc8601008b429cc8601008ac21cc8601008a4298c86010089c1d8c860100894314c86010088c2d4c860100884294c8601007fc214c8601007f41d4c8601007ec194c8601007bc32e58201007e83b6d42010059029d94201005881d950201004ac32e8c201004f81d94c201004f01d948201004e81d944201007a42cc842010079c28c842010079424c842010078c20c84201007841cc84201006fc18c84201006f414c8420101d00fedc40401bc00fedb40401ba00edba40400ef00fcba40400ed00dcba00400b800fed950400b64403b725010021000b31af00edb940400b100edb910402803b72101006a403b6e101002f8032ea10100180032e610100000013c100edc740401a000edb740400b500cba740400b300cba720405c02ea5cc1005e003b6d881002b4032e9901001e003b659410059403ae58010058c036e580100584032e5901004fc02ea58c101700f98650405403a6194101313900b98650404c4dc02e5d941002800321d941001f80321d8c1) (cond (Nat.blt j 3) 0x400c8e00089940000003f04b9432ea620100eb03fb6de01008a43b729e0100ea03b6e9e0100af43f2e9e0100aec3b2e9e01008843b721e0100e803b6e1e0100ad432ea1e0100df03fb6da0100de83b6e9a0100de03b6e1a0100ab432ea1a01007cc3fb7160100dc83fb6d601007bc3b72960100db83b6e960100a8c3f2e960100a843b2e96010079c3b72160100d983b6e1601009ec32ea1601007843b71d60100d803b6dd601009d432e9d60100cf03b6d9601009c432e9960100cac32e5960100a883b1d960100a8036dd9601009f832dd9601009f0329d9601009e82e9d960100cb03fb6d20100ca83b6e9201008fc3f2e920100c983b6e120100c903b6dd201008e432e9d20100c803b6d9201008d432e9920100bbc32e5920100be83b6d5201008bc32e9520100ba42e5952010098031d95201008f82dd95201008f029d9520100bb83fb6ce01005ac3b728e0100ba83b6e8e01007fc3f2e8e01007f43b2e8e010058c3b720e0100b883b6e0e01007dc32ea0e01004f43b71ce0100af03b6dce01007c432e9ce01004dc3b718e0100ad83b6d8e01007ac32e98e0100ac83b6d4e010079c32e94e01007e831d94e01007e02dd94e01007d829d94e01006fc32e90e01007c81d950e01006ec32e9ca0100a883b6d8a01006dc32e98a01006d432e94a01007a031d94a01007982dd94a01 (cond (Nat.blt j 4) 0x1013876d908641012ffe5908641012f765908641012eceba61908641012e7b5508641012df6d508641012d6e9508641012cfe5508641012c661508641012be5d508641012b799508641012ae59508641003c7f72e4241003effb6a4241003f7f6ea424100eb7fb65824100dd8eafb65d824100f8fb61d824100f876e1d824100e97fb6542410038772e54241003bf6ea5424100dffb659424100df7fb650241003a76ea5024100de7b659024100ec4ee261d9024100cfa6195024100386ea50c241002ff6ea4824100dbfb658824100db7b654824100cd26194824100eaa61d0824100d9ffb6442410028f72e44241002c76ea4424100d87b658424100de4e8261d8424100cf7b654424100cefb650424100c8a6190424100cdfb648424100a8f6e48424100dd261c8424100bea6188424101097f90842410108fb5084241010877108424100fff6d08424100ff6e908424100fefe508424100fe7a508424100fdee108424100fd66108424100fce5d08424100fc7d908424100fbf9908424100fb69908424100fae5908424100fa7d508424100f9f9508424100f975508424100f8e5508424100f8595084241009903fb72a0100f8c3fb6ea0100be03fb2ea0100bd88f83b72ea01008f03fb7220100eec3fb6e20100ee43b6ea20100bb83f2ea20100722600eba9104014894036ea441 0x48f7f72e56410099ffb6a5641009a7f6ea5641008df72e1d641013dffb659641008cff72e5241008f7fb6a5241008fff6ea5241013bffb659241012e13b7b65d924101497b61d92410148f6e1d92410139ffb6552410088f72e55241008c76ea55241007ff72d95241012ffb6595241012f7fb654e41012effb658a41012e7fb654a41012dffb64ca41007cf72e4ca41008876ea4ca41013cbe61cca41012bfb658ca410139d3ba61d8ca41013b261d4ca41011ca6194ca41007d7f6ea464101297fb658641012f7b61d8641012ef6e1d8641011fffb654641006ef72e54641011efb6594641011e7fb650641006d772e506410078f6ea50641011cfb6590641012ad2ca61d90641010e261950641011b7fb64c641011afb658c6410128d2aa61d8c641012a261d4c641010ba6194c641014bffb50c641014b5187b650c641014ac6b6ea50c641014a51fa61d0c6410149f6d90c64101497e590c6410148fa590c64101484ffa6190c641013fe5950c641010c7fb64864100df3fae48641005af72e48641005e76ea486410059f72d886410109fb6588641010fd19a61d886410108fb65486410118a61d4864100fa261948641013cffb508641013c76e908641013bffa508641013b4fdfb6508641013acd8f6e508641013a4586ea5086410139f6e108641013950c261d086410138ff9908641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x40674875962b040672873962b04072a743962b04066e873952b0405f4863952b04066366a876942b040668875942b0405ee865942b040664873942b0405ea863942b0406fa543762b0406656f8437652a040339cb6d91b0406efa42d91b0406ed842d91b0406eb742d91b0406e9642d91b0406e7842b91b0406e5742b91b0406e3642b91b0406e1542b91b0406b8a4b961a0406bd742a91b0403326bb42a961a0406bc75a321a0406ba65a321a040620874961b0406a9743961b0405fc872961b0406af842961b0405f8874951b04057e864951b04067f643951b0405f2872951b040578862951b0406a3642951b0405e55ec876941b0405ea872941b040570862941b04067b642921b04067c5e4879321a04067a659321a040678658321a040669543761b040671542761b0405e166f427651a04066d427641a04066b421b90b04066253b960a040667421a90b0402bc21a960a040536865960b0405ac874960b04063f421960b04063d421950b04057f5a6876940b04052c865940b0405a2873940b040528862940b04057e875910b04057c873910b040522862910b04062d421860b04062b421760b04057b217650a040627421650b040625421620b0404f852dfed9769040565fed8769040563267dcb8769040561dca876904053ffba876904053ddba876904053b562521ed98769040 (cond (Nat.blt j 7) 0x4076bed9fa4b0404a7dcbf94b040767ed9f64b040765ed9f54b040763d96ed4b040761d97e64b04073fd96e64b04073dd96e54b040060dd28ea7b6d281011df2e3652c1011d72df652c1011cf2db652c101db61db652c1011bf2d7652c1011b72e7552c1011eeea7552c1008aeeb66128101d8e1dae52c101afa96e6128101fd2a2e5928101fca9ee5928101fc21ee5928101fba96e5928101fb216e5928101fa9d6e5928101cce1daa52c10119996a612810118a1ea5928101181d6a5928101cca1d6592c1010b72e750ec101c82172e8e8101bf9d72e8e8101ee29ee58e8101eda96e58e8101ed1d6e58e8101bf61daa4ec1010ba1ea58e81010b216a58e81010a9d6a58e8101bd5bf21da50ec101bea1d650ec101adf65b90ac100fcf2cf64ac101eb990f64ac101eb150f64ac100ff6ea750ac100faf2db50ac100fa72cf50ac101af20f2e8a8101ae9cf2e8a8101afe1dae4ac101dfa90ee4ac101df210ee4ac101de9d0ee4ac101de150ee4ac101daa9ee58a8101da21ee58a8101d9a96e58a8101d928ee58a8101d8a0ee58a8101d81cee58a8101cf94ee58a8101da1d0ea4ac101d9990ea4ac101d9150ea4ac101d89d0e98ac100ec9d6a58a8100ec20ea58a8100eb9cea58a8100eb14ea58a8100ea9ce10ea58a8101cd90ea18a8101cd10e9d8a8101cc90e994a8101cc10e990a81 0x43cc019480410a752080407751eeba3d42b050ec18ed063fc1d88420100d6412048dc036591c1468016a96a59a818365ee4568ccec19305730a754280480a96408042a590a0116a006420105584b4eb753962b043f65d6014ad0f73230a974280406ba060b9798957b3334bd00d96450429d90201521640b050f0d9829d4860122bbad975a042a1d4e01753942b040062a5da9c9802950d01ba5d43b044b418750e94ff010d0fa994e50ac1171726036e9d8e41ba7d96b05be4de00563dcbf98b040323cbfd98a040063f72bb6e2810018fbcaedb7a0407e8d97fe6b0407fbed9fd6b040537dcbf96b040060c761fa5ac100182fb87e96b040063bf2bb6da810018edc8edb6a040063aea3b6da810018e9c7edb6a0400639e9fb6da810018e50608e1fb6da81014972e365ac10148f2df65ac101ff721f65ac101feee1f65ac101fc9fe61f2e9a810018aca7cb96a040062a9fd61f2e5a810018a87f3a87b96b0404f5dcbf95b0407b5ed9f65b0407b3d96ed5b0407b1d97e65b0407afd96e65b040062a6a3b6d6810018a7a7edb5a0404e7cb8d95b0404e5cb7d95b0404e3cb6d95b0402a3bad985a0404bfcbd975a0404bdcbd875a0404bbcbd965a0404b9cbd865a0407e1bad765a0407aa87cba5a04006192a2e59681001862a7b965a040061821ee5968101ede9edd9681012ea1ea59681)) (cond (Nat.blt j 9) 0x12fc0ca7548040329d5010ca410805505d82c10ca541804062b062a42a588201009764705590ab801908001537640a04329d0e010ca753806e9f552c1165ba7ed5b07b55082413f773e00e80329d0a011b153b171217640a05698329c8601ba7d42b0405e97f46261c50a81e70c3f29ce01017e57e979db88506c6240de37907863e0a15f33ab5e571d06506343b0745b337dd97f64b054b81f41804e81d57881f81c46f00061d97e17ddb801a98f01fd7c4ea588818a46b80775e10097643041c41bc1896c86e81f01cc1ed4805a8dd81d4062063a6be5e35fa62a3829018a26fc6b64f506e2df99ef02876d94ca414b20fcb65806e97652c1172b75d94b0429508201a3b642a043f2dd601426210a042f51f68edd8a81016e57d81e9bc97842fc3f2e1e015e4ba8d96b058baeb659681671bad964a045c5ee96dd5f569c18ef0a76428042a190a0111dc81be96e10e810638b2e3b52c156b016c01b8fb92815d2eb619681163d86e94b043fb61e01016f96fd6b16e0dc17a588da9d6a9fec19910659d6dca7649076e9d824106933c1a86dcf48260bad873a0453fded6410905557633e12e4f07c2a5952010fb5a34a1d7592c155e016e03064945193cc4bdd57b2396f43ad0a96528043e196805b600d9625051893e94c819260649018f80a96418054dd90a8112a615d8981bbcea02a594201 (cond (Nat.blt j 10) 0x54cc4802ad9cdda12fd6ec036595410619cf80019504014275fb061b8186858e9cbd5a774435608dce8590a74108044d01af65bf96c1d87e54b07f9504241019fd9f83b019f052c2f477f0f90a466c0e6103c41a253fe63a6682c3f47c83ddfc448c032dcd010fa32eb5d4e8130067c0e377c2316690e9067b54a4bcde908941961060e1fb80290c0811c1a210ab06194ed0bb029d50e0176a543610b048a17b02a108201373019dc3c41f1991ad418670609418213f663226cb5d873a05b8909ca22940b7806756740bc0e2067994883bc1e99899a8182177518fd18c18f83cc7a03b43e48b88e03c432dd4e010f9cbfed7a050935d7992c1762b8d753a04b89fac06700bd067853f5dc0ab42dc1d58f5cc8183a0a7210804294842012bf73e3ff1ad282a1d0a012200cb8738043f5416cf61ca81bad875a04d8c8b56f4389509842c1019a1da1fd038b61f992c152e0fe0eb0e30ec22ad87e65b042f958c06656646321760b2066d93c8af1db5c9d6c150a87438056dcba614a586c1bad974a06cf614a81142a150a01e65420904de05882a5d5201018f47c98a85b82a81887d2152586c10cb852804295042010ebcbfed8a043c3617992c1fe64109040623060a96060982a02a9fc83fae8e014e22ac2aa73d73500a5302053b4a1e51e900ca7440540ca420804db509d8428146a5a4172 0x418e30fc6ec6321790a8521804c2c69c2f95d85e42b059e806f36f476600a97520419777e9064943e1b81ba1bdc4fd680bc18e01a6416017326a2645b056637e2ec167061e5ad99e99c19e13e0018c80c1060b8bddcea4868140ba139832dcc6011a1062804fedcf50ac1853942b044f821cc82010cb853804afee1750ac16fd0a85208048a406e90ee6b66be6ed344b4f3061752b4061a418c5a56d89808f88e9698de855762e662e13d0076212059b5aad9bc700fe6450418231786d2f01f04d88a2e1f50ac1136104dd1dd77320732bb134061d006b21712b00619491297c595688dd88526298f88d96c988002e9d8c10e9722185062d01872061b8398ae41bdcc11d42a1c86012fe0781740abd96fe4b0761f90ac1666004b8c00be1ab36e9d9241dba7619044845a574fe0764108044f18d4fe48cf6e9d8a410a60e06a66b04b01e01bc0608dfdd6b1c67e00fe655059062901b329ff9ac116a32a3e40fca8380432e1ca01464b87d54b041a806b532a7b52f22ee0a96218042e5a85aa5ae048c3f87d4019500410a7540804a1340fb63913500ba8710518add750ac1527640a050e9dfdc83a520a072dff9ac16c32e0c201fe6210905bd75e62b0400ae67676b061cc186d6cbe8ed1de5f43a12eed87549047ac1c1d01a9c9c818270f4238067e14d0b80ca8ba91087a0901a983cc19f7)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x7ae98ca413c02990c0100a6420056ed6e5beedf6192810649c40659048eea3a5ac1ed8621904ec8072d2c8adc9432e192010ecdb86219061cea4ac173a862a05d985ac073319c81cdc02a5908117fb7d964a045a9f8c1aa2060e57836e9886413ab1be06589ef832dd0e0137c01cb84cdc8d0066245ec1a7f069a56ed5e55dcc062b8ec420f60e363b5610a801cb42205e81a685763d8e14f829c072c381907179069f56ec4063f0c060b090be063c0e9c18342bd7ec066e1be5fbaeb61d2810e20e15f02ee4240a74208046899f43880729105d81a7a5b62c1841a645741c18a93ac5725b87e9066d44b9bd9bf9d94018840c16f167d1a00a22eb6350cb8758043bd8c860be062bc18271c021e062f98ec182c060f819b212b6f36fb7626615671a61a75e3579067953b53c4ec4bfc29d8820100a762404029d8d016680628ce982e03ad3b05a31761ce81062f818aa53a762a0418210ee1a50b8536410a045f0e859e41e068c68806ff7f530dc818eb098d13d1288183b1796e227601bf5bf9c89fd0b371061f1dc0c066881ac1a79567064c0db462ed062b872018a02f1730064e818eaed62109045908f1b982f835ea100359080101bec4805d4ac9ad900e40e301be5be87067069d558dfc0db4187c2ed72c2391646fe061e1db08065f8192c3690cb752804ba018a9853962b06df614e81 (cond (Nat.blt j 13) 0x106bf01b28060842f41a3306784182d7b37e34605c1f19b2e9b652c1731008621306ddb652c10679818a806088197cdba8219043c032d90601653a82b05d7818f106bfa6150424106406101e981b207f90b5068ac1835061f419b907577c07a27a1ac7747ab7bb5ea501aec5e66303ee541e59b1366018c2d99019b016f1be07472a06f065dc1b5d4e90ac16757211333981b5b7d865a0402e9904139a075410804187f697a1f062fdc6c00701a77a67b606be4196e0cb7218041b29760b7d642a0511e60cb6428072ffb5a8101df1dc81c09c04c9da89636060ac1aca06b89898f90b6625bc5e07ef0ab068841873066bde85ec5cea50a81065873a42b050898e19ab6e1906416f57ac73a642a04b00cb864041b20dba64190419677ed1e528490b1a630d062cce3d8a115d273a852a04077476a0682680608dd8818c025904c106ae57f4eec2e1d0e016385b25b606bb1f9428419f7061a419a57777a7062b402a5088162f4c19ac061b818247e83bb0cb6438058eb6d9042410764208041af7064fc193b1bd653a92b043ec32d94e0117cb65d94b0401d509810629c1d484201985420906db615281103f432e152014cfbb6e1486417785f7146005a9cc8196e12d4f6ed852190402a1cc8163a852a04fa6ea3656c15f2001868061e819727ee3a7481ab9064d03fae9e01060d4d16472c763 0x432dd0a0106cfc18a4061e0182a060e81eedf650a8106a2ce9001d90d0106d9c32e18e010cb865805d6a10e810669ddf92a819b100d9525058aedf6552810b37e60b4064ec0069e8606db41a30061f018f40ec009864705fa818214ae06d81ae9a981c83a401d90901060b89c2ea3652c17b073a842a0407f8061ac49c1a7d068ac1877063bc19ed7ee0ec2ec0feb87805f95fadff0182c07206d941806b4946b4a90a047f738642a0506b4c86d94b059fc1ac1a5b00cb866043844e829c186b0cb861804b06098021884417760690678c1ac29c2a019ad064ec0150804106b7390ac0b2eb85209041f007bd7e50e32e36032e1c6015205f00e91a467e06906cf001d908010b87428041b66067fdfc4182106d9019b906d770006210506df658a815832e18a01009620304025884c1621950b05886502c17297636f96ff00d93250471fc7f7875a93b061e99068187a943a061ea55281065c403650d417a74c18fc067e81836075073074001831067c42c9ed1f8c2a19060128cb86d54b06e1b652c10e4065b1e859e4b063e099f6e1952410a865380404c1b32060ac19eb0ac1be7a67bd06788a986847c02e190601281b2f06691873bb7d862a040218c94175a862a047d761b952c175a863a042edd91dd81963b7d965a0418ee23ded86549042e194e0101eb818a577c066e15801b42887989)) (cond (Nat.blt j 15) 0x4ea019f7065b54e9d0a8100183813e08be418a77286be4f64f8464222169065ac19eb16b4fc067cc5a8006b984e01b84f49bc1837061b81a7c0658018bc063a01c81bbb401a733372325fb2a10b300a87520449c1b01be0068d419e70e97fe0c47f006d985067bc27264f64fc171242e02d8bcc182c0b0066942e4006b90186c069e818e6064f81835381a715f912606b068d09b48c04d81b1ff41bbf0e8b7d842a0403b611417ed06d8eddb50ec1067ac1b6c0678c1b41bb61383320ae062dc187906106b06ea1fd9d6a10a8106400e984504a8c5ac19f3cbfe98a06df618e810bdfe92109053a59ac03a54941b7d653a0763a552810609019790f2d65e94b043c02fc0060f018c1bac069b4183012e32e060a0183f061bc18bf1f01351a506d555b18f1e06ec81a27066e42edf9adf658e8138186c07707887a621a0419e914036e5041502ac02e509815a4069c418ad00ba92305da43a41d83a9ff43ac1972001822566636426066ecdf0186906b9dbc8afdef21ea50a81439ba6d42b05db0eea1ea48681069b1fddebc3998e550a81b65d92b0588419a087a952a05486502c10018221203201e24019f955fe89902a1886010c1abe6e967f7b3425b86d42b0419b1252f8006a983e0e7ff0fd2fd1bf3419f67bf0cb842805106de9fd89801b002e1904106cbc1a3a06dfc2a032e1d2016ec (cond (Nat.blt j 16) 0x1066e4197152a1b51b3b7d654a05f85d8c31d50a014cbbc1b6106784ff832d4c6010cb5308041b294f64ac153a621a0594e442c1061eedfb69681c7eda5a04182706a9a18b646c1b73d92b071cf64ac11a40feb738043fb1ce012ec00ba8610418e6eb8f96b045fc3ae1ce010ec873804e93b3f6e2810018ac3c1bf273200da92304193c4f51a017e062e819a473a542a055070901a79068bc4b4186c060f21e950e8112d00ba8700418bded6f94b0418ba2e1caed65a04b903fb29e010edecbf98b04294006cc819662fe7a500306a8c03725cc100362a002069f80062941876061b85d0dd05bd832f06cb41961105ec3063fc20f62bb061801a716aa22e0f02b07a02f90018751733730c032e1d01179061b1632d0669418a373c32952c0ee1a700186b17154cb019a4301a6e09ced4a4ca45f8ad8197e00b069841a6d2a2265061a85c1432b06cac18f3064f419a306ca4186806284193f0f0b3d942a048065f0ad0aaba594ca4177a00a54240432950a0106b84cd8bc48b32b61d6815ca9dcadccc682cf5d4a81225d75e94b04017553a642a05c8c1be3001af106bbc9e08ec186016628c841b21063a419ab06bfc5841dc9ac1877062c41828060c8182a06de8ab5ec18f0bd4bd890e83eeba7d94b0439418f0a6b843a04869902811fe067d019be677bad942a041820d76e94b06d75d8e81 0x419e607a06bb87079064fd18c6072ec18672c29c2a19520106ccc1b2d2391620b07be072c81ac32a1d20106b482ac1a2a062ce8f2dca81b72d91b0400e326b074064e90f8188196b07299f981c68760067841d41ae907606bcddb86fc1dc1e01e41f01f41f80194c9c100db76506d9764ec136f069f0ee002595141750b1c063f818ee96521090401d484811bd1be0b4a7ed65a043a9c8601a7b642a052e61f2d9681a7cb65a04196600dca720450b00eca878072a365ac137017a1600a60ec863804006cd019f900ba53104192900db94305a0a90fec878043f294e01c8ed65a0432150a01a85b94b045067eb2bf6e28100b85310432a14e01005b56538642a048f00380329cc81381c4006c9418f50a4064b01ab472f22c33337ca7b865a04fc018c18fa3fe00dba760419e807d5c5fbb63e5ac1065fd76dd00db923041aec06b986de9cf64ac1068069a3b542a0432dcc2014a00075302041841869b52d91b068f2d4a81066f980eca73807b3f6ea81064c7ed85a0614f64ac122b161cee4ac1738542a041924b85d94b0400ca873804a98e90f9000638418ed0702ff06b070cddcc1bf56ed065baddb64ec1069d6dd764ec1069f9be45aa18f64ac1f965329076dfe5ac1785fadf699681edaf96b041b2f064fd94f64ac100db75506d4f64ac100dcb77041abf138ba6d92b04dcb29f65ac1))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x42a084201068064d58001be8167071cd1d419be4e20b706eb41aada3b942a041d29061a439c1a725fb3a3062ac1abaa75b92b049f01bb1a73b92b041bac7e100db933069d6e4ec1523a75b94b052b81bb1183d838453e20e90ca7308069ed952810ee738062f83ac192c0ff0ec067bc3b5d73b852a042e550e8001bbb06ef84f41bad0f60f20be653b92b041a685f137906ac0037248c106e841ba506e9e9f2e1681ca7d65b0428a14ee4ac1069f11cc3b614e015c8873c92b0438819e40679ae0f64ac10e332a0e200853020418b30f9c8d654a041920a3c842a06e0b646c1073e8013006dd81b7c00b8732042a1cc2010ea8738061ed952810b1062ac3c5ced50a81063e14ba14b646c166b0b1a3c852a042bd2c92c03fa9ce01369eafdc8a07217592c1001a7b066b48b47e00471db8f96b05cf2e0a81a3cb82a041a730feca38071d7652c1ecfdb7a043b1d4e0100036e9d411ee3b2069c419ed22375a864a041869003e41bab4684f64a606fb4ad81aaf4be0b75208042dd486010b87528043c4029d4881f9652090418bd5e1d7652c10075427041aa406ce28edd0a81068ec1a37cbed87a04ebc1c000ef071d1db019ed2770a10a237e06bd4e20321d520108753080421d486010087524050f02c0e0872108041a36062dc1b3483cb72a046003a01cab7eb071b5d949c01ec1af80a1773 (cond (Nat.blt j 19) 0x1a86b94b04ab1ced90a81076430805b2cab01ba1172a65d94b04be45c94b43a9d4e010a30c01d50901063dcbe4052a0ba0ea65280432994a015201670a617d4ee06c8fabf71a81a3c652a07197652c100193a064d01b651d4914883a9d0a01a7b954a069ee15281064bd58f6e3e56c1a7cb86a044c401b5564b6d954a04bb4192b63b63e56c1db6f95b04197f5c5e95c7ed86a041af512c16f001c311b006ff1adc182b53f13113c0698018330b60689d4ac1abc6653ed063d41b2406fd81bfe2ad8f64ac12200ecb63805ce194a81b86d95b05cee18a812f5a7b864a04021909811a3424320842910b052f419750a934b00036e194106ad802e19081001c251a412506ac18e4f841af8072c01d84d01dc1e0036e1d415b60074302041c294b57290ed8738044a4183687d954a0729f656c14f652e06b8e8f2d8a811018fd06ca150e442c1065a8196cb62d91b05b8c1aac0018ea074a0019508010065430047a82a190e014bd005dd3c81aa362c3b406baded01bbd06f8c82ab00b653207e5948641062a81af326623c008653205384ca440661245a70690e0063cc1ab80754208041a590a442c1575064fc3e43e0017106b941bbd73b652a053ac1a7c6253ad062d41bb60fc068803b2e1e010fdecbf96b043ec18eda8b654a04f3e82e400a742205284015080c100a8426041ad94a442c1 0x41bfe3fb541a90b07e550424106db36ebe56c1001b26072887201aba00dba65056981bad06ecd5e01c7d071fc1bab074ecd17176263a942a044880321cc811ff061c82b47ec8800077c402588441738521001cad22c074d03c54dc6b41def064bc0074a41aff074d45ac4c41aa25a606e947075d4025d8dc1073881ce8575483f03fa1ce01568103f003fae101739210a04192c00898e06be81d3016606e8002dd8dc10f70a3072b02944ac1a7c5a00f956a1b5538075c402e18c81071c818ab0076530041ba956c061071a41c6f06ccc02dd91c1074a81ce20b92108042f9ad91064903e90f83a9d0e014f407d246a12ec1d6106ef01baa1be5773326b76a306d929f2d528162463b942a04193b0ca2a90f857b060cc197587b954a0401fc7a1862b91b0418b0067a81f150a442c1001c6506bb41d2313972a1c1936001a6906df95843c41c3e071901cb800dcb83041aaf06a9c68c3ac6994f05fcaf86d55ba196e52c106ce818b3060d5e8c3c28f218a81dc86549040072fc1a73071d07cc58c1c3f06d9dcee50a81076d418f517306de29dae4ac14e5a76b94b042a594e0106dc43d41a6656a06beda910b01934071941aeb00ba767041c3ca63b92b043b698e0106af01c3c753b92b042a002e5d481073b802e5d001073f9ab01862070bc5d4186c6f0069e402e549410618d9064dc18e7)) (cond (Nat.blt j 21) 0x5506b881e2e07aac010c41c12ff6fb6bd0698c0078a1daa10e817c1ca6001afc27f06f5f406cb4036e99c1401b72076981c2c077d81b3806cc0036a19416b82ef00da943041a35066f418bf062f4bbc1dae3377a700eda84041c6b066c831d886017a95e100b8652043b6196010f300dc8670719750ac10c99d80ec875805857f001b68075f07943fb1d6015b600c875205a57c001bed00ba86504bd96066b419637a36e9071d80075ac1cf026f06d8c1d77401b7f076a0bcc1c2d078896e81cbf072f41cbb072e41901cad06fc41956d81b7d06bddf070bc1beb06e841881972065e07c1cd83a1d0e01066cdd066ad33ba1fa06c801afedba832904bcc39cc066f0a2396fa181dae00a6541053e81bec00a8530054e884281853910b045068d80268007642604de54ec38002988441068cee8b646c1001d60264073941cb0070881df75c19671e5247c01af406ce01cb465a06ee81aec76b062fc196d3b006bd8e90dbee1764ac14c1bbf072c5206680ba58ea10a810669418e5dbaf98b041aed075a4026195c1ecfdb6a048e43b194e0137865cb84a0419b606fe402c197d06cc01cac45206b90c06db81bfa077bcf06595c956c41bb806ec81bbe5a306ed81d66605f01da837a12e388b002a18c816760b922757e22c0c864380432194e01066f818e6061ca1aa55281865a94b06192a46c1 (cond (Nat.blt j 22) 0x17f676406bd81a223a6641cf10a76218041c402d8c84171ff18c98c1dc8cf002e18c010e522e072e0032e0d41162865b42b06996d0ac1075b01c81b81bc1c090ec865804ad01c321b50ac17f45ed33800a7324045bc32994e01626a7c653a058843aa14e0106d948ab2a3656c1001bb10779403b2e1015fffecb9490428d8c9794bcc32a1d6010eca758057b00076d81db42b806cd41be8077c4906494036a54c106906bd8cec1aec06eac1de11f7071941e2f0097627046f02981bb8070c98ad606606da055fd0c764280576f00c87218041a6d721940b040074cc1dae2b20a2071881be2077accd81901ae706e981dbc1f21b806ed01c2e481881b64401cb800a6321041c2b00965410418fd00db953058ee54a8106da188c1b3c241fc1e01e71067ac1abd5819b1066dc4a6e8f64ac1863a92b041d332160f11421fd697bdbd41d01cbc0a1001da72ab074b01b3b070e41e2307b06eec1de432f741ae006dfc1db51eb1b106eb41c272db06cf49072c40258c8410649c5a17fc9ec1b1606d875b93b041f81cb9001a2ddbaf94b04186a071840076881b232a607606ed81dbf32a601abb06de81db01e61ac06ea01c2219606ce04072b0906d80a5fb06cd01dae07080b068fc19e7063a418e7076e0be5ee4c066f41c760a30ed86380619750ac10ff3913c9d419900675ae001ea206ecc1dbc 0x10798c2f01b6907ad59b43c4eb81b3f072901cc1bb2641d30381da006e85a943b6a1e01279a86d94b044ac1b37ec8f94b058f210a81071f85ac20e90ee0e8131401bbe001e23076981e21070d41e3e3a90b7071fc1bad501d2b27512806cd003e6114107b9c1b2306ce4857c06ced9b45ac1eab06fe098c3e41d34074c078e97210e8106f8f29f652c106aecaf98b04aa832a196012a196e4ac106edc006dbcbf81d7f077e81c2e078dce882c01b33071e019c1ba6070901b2b079f53301cf6065ec6f0d074918ee10a8106ecc1d7306fc40372d8c1205dc036e114100cb860043dc1b2500ec86404182ca63b42b041a3506c9c4b5bcf6e3e52c11622a006df5f00dca67046d44ec1d260b90eb00bd41d7663e0a70ec8728041af523a0a02e4071b81c24078b41941961066741b7c06fe81b21079cc900a9436041ceb065c06c69dae4ec1073e01941ba006da59b41ba806f981db206ea81ba206a0748839c32620f5a65b94b043f01eb444e3b806bc18c8527d23c136408f5206ddc0075c4bc01b6766b06e982881db000db947041e2106a981a2c06be81a26362063881822072fc3a9cc20123b29ff40372194134ed01e18b8e23806dcc8e40077a81d6d06db41b692ec06de9506d8d99c1ba206ff01e25741939781f81c7a07991706f801df40719802ea50c1070068b019e06e4077f41aa2))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10719c1b6e07b801be9076dc1c71079e81ba0073bc1eb9070d41d81bc1d39066f87fc86a80738c2b44d81d712200eda758043171a76d94b041a7e06bd8186a3fa0e6001e3a076fccf81c326a5073804cc1d6a071b81e773e20f006dcc1cf2201b7d0aa074881e6827e070f99cc42ae73929da41f2106db41bee069846e41a039898418f30feca58048a6972e0e8100cec3b41ce907acc1af2069e0fd8186607200ce81c6a079cc3b01b7907b941ce807ac81c2e070d07074801cf20738029d90e0112e075a4206bc01a763f4061901c00078d01db9338070b01c68079c4ef03a81b6d65b842a04a9dccb1db652c165b942a05d801c2307be01be5241a381b02210bd063a80078c01db53340e607d070e81b6107acc1a41881d2c066c47c81daa06eadabcc06ef01bea071901e6d0a5066842981b7307afcee01b69070a01cae063074e980a728a943899dc3ec92a472f344dc1901ef70eda658041a3606cca98f64ac100a8636041d2d104f218ee4ac13f775c863a044901d3f001c2206f985e47e8c9dd72e0e8166e074f41b4488032c0be06b8c1a690b937f060ec1cfc001dac32b072941c3b079901f0197807d07406ecc2f41c3106ce01eaa060641d23066a07a5a074c41f81cb906306e89a98e081e3d06b881a6806988df84b8183e7b4073ec1904a0183a0651a606f001e26076ac1c3a 0x16b2073a8186343d06aac9842067fdccd2d07c046f11f95b91f80018aaa3b952a056dc1a396ef0649e8ee18a81001e7e079f0e801e21073e81cb06eb07ae57e10904c81bb506efc1bb707cac3a1d0a010c1ee0074ecff01be606f801da576e0a32ef1a2065b01b2e0f1b8d954a046881c2e001dfe072b41eb612f06ef01f28078f41c7107a9dbb1d3820650637a82ed001bf9077f4df01dfa078f1c6ed07191bd44b83941ca206ea41efb06fcdbdc1c24072b01eb506eec1f27071c01cf66e528484bb02a86b41d743f9067e419fb0768803724cc117e06ea86170076ac1da923a875c93b0617190e8161727306beb71be52c1763064dc1cf063cb42a04006f9c1df7128073c1afc42e6072981eaf06ed41f210bf06ff869cfcc1d7c17906e941ed6079901f46841c2c0a66ef06fb5bc50f4f6bb403aa1ca01269406e86e01af6760064d21f2d0a81001e71077c4dcd30798c2f01bea6ee00ca870040329d9c1078c41c65079edb80032e1c016e16e9078f81bf8072801ea90e1066f4037254c1121073f41ee70ba079ddae8037251c107a801b2506aac1b7706a941a3f0bc7b30e87218061f254a8187b942a04ef819aa074ee19710ac1a65c42b04513e4300ea653805ab43faa1e0123b1aa87c653a043c40068e1ef81d6b0065322041d7466e2230ea8758043fa9d60123c001de23610f30aa) (cond (Nat.blt j 26) 0x16b906bc01f3b09bcd9f0b849b81b34001c643e4078a85076b01fb96ab07c9c1d2a071b19d68ed94a812a526d53a3a2272652d91b041baf001c6100b654405a9c02e59441075ec1bfe070984461bad954a041d32071987e69ed94e81076f40078f41c3c070f4ef002ea54c1073e5a8819f872a32b06da81a323019a821a950a0419bb076a12e8fb10d81c62074ba9ee54e811e8076e40070d4ee01d7413d0d6a002ea1cc1070fc1e605a15ec42407de81ae05230788c1bfe06691006d98007ac81c365ced81d7e07ead3071981ef71f2073d19f419f3725075c85dc1b2f071a0036ea041141e21077edaa4f079dc1e604e54ef5ea4f0062f08a41a3022a46c09b8d3d41d2b4e0001c3407ac0ed1500db655041d7b07ea01d3d22023706e80ce41d6f67a17406cb019f0073bc1c3b1ffa73b52b040078c8ec41c30067b8c841bf8281b60068b0025940c1065f418b9066c6a3650a81b8d942a042a5c86014ad07c810a6086542c10748032e0860100a8212046e5bdc1d78076aa9ee18e813bb070c4025cdc7d52e000709c1ea320e9c1c390a96438050a81d6266d16706bfc19e3075b81f7b07b9c1df2077b19e82073f01c2e4e442c63d062b50b48bc1a2106bd5cd53992a12e12c52fc7fc9f41b73001c2507a84e946075b41f7adb65219041c3407b947801d6066b16506bf419e1073801d2e (cond (Nat.blt j 27) 0x4b079c81e70079b018e74bf06ca4fe4e9c18ef3b2062e41d380c8730804fd4a943b610e01101afb060dcbe4a8c19a5643910b041ab806fc1ec8a90aa0a981b7a0759c9c8f84fd0ff0ec9df9f071eae9b656c1001ca1071f8289084fc4598fd01f64334077a41ff606cd1ba01a3e280321d101064dc18e70c84308051c0aac1d2d437520a0432d952012b072b2b5071d01bea778064e8eb0bb0bf80070eccfc182f064cc5001e7c071ecfec1f3e32e0778c1fb806ba01f6a078841ff006cb81f75074e5b881a3876a076dcdac356d112064081c6207406ea81b019e8067f02c45a00071e81c77079ec1ecfe9b841a3707cf4cb41de207fbc1b2d07dd01fb706b9c1f69078801d387690076430055ac321d0e013c185dac1d66079fc1a3307ba81981d34076881db407ce4da01e64079881e3e6ec062e60ee50a814b006be8fa8de0187a06388e8c1d2f1e93e727700dba5104b06cfdfd54a07071f81c6d2b37713a537e76d3b41fb074e8021908012e4278c8ed54a06d8b546c1278fed5109041bbf429510a047e01aa606a001c4fc1d8dbf8f98bb01d6c0bf0d2c01b6723fedaf95b04f8033bb00fb81a2706894eff1fb69a813b9001c6c3ec0674fc83b642a05de8197206a8003ea071a81b2f006543604191ac01a264fd281ea300ba6430402e994c100a6432061e995281075b41c77141e31 0x4026194c1073cc1fee076dc1d3300b8752041829073d03060f5384eed49c1e72758643a04007f9cf2402ea10c1078fc1e6f414ea10a81073981dbe6f6001f74071c81fe406e881ca6071f01c7a37f061c01d6f7f4073b402e9d8410cb54280467aab5d964a052d41db85aa53b842a041d29079a5d6e10e81001cb7437075d5bf81a747a6741fe2481ce7241f6e06df0a4b2071b01c7607efae3659281061d569802e10c8100b8436041ce6076a002ea0cc173b842a0402a10c01078c41db9a7b843a05ba41cb8001caf42f6f6069b01df70a0914f52a4196677c06d904001cab072b90b81e7a072f81d6c6f5069addf41dea07efc1df60a08c6cc1b7306c944481ee806806a07380b8821db941b63368001cad42d079cdbd01a6a077d428220799c1d73072d41acbbc1b626a85a42e20b8654804fa92ecb8dde41d702e42e532c06fe4bf00072a01eac0ac42b06dc12981b22079c41e77072ec1fe407ff01b2a37b1b06b70a8101d71072ccb981fee06cb82064c88e49fc1aa63f45712a03af0ab06890fcc1bf8010a81fe307fec1b292fc0b87308058f81d7d2a877656f5790a91cfc41bf6010a01fb3736075f9ce994a8152c07fa81b30063c01d39181abc06a8819ae064b81866565001ca60728c1ea74260a707efc1ff707ec5bb41a63077b81ffb07da4ce41de206985de41ead075d01d30))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x4b801865b8d965a055f0186ea3b852a041db87280a7530804b8c02e1d081ca7e96b0519c1fbe06fb81ded4301c35bf6b05e077a0658214a442c1076f81c7542e001f734a706fd81f370ed753804af41faa07bb01ef275d964a041bf075b864a04e85fc4dd18e41c7123c0128c4914d9082817332fb062841c6f325327001d214a1081c2806b981abe069b01a66062e9da01e6f073a92cdde41d29061880073c41f6c1214a02b707e901daa00dcb8705fc9fc01a56d01ce807e942e550a01009754704026151c1072cc1cb10c874280428224f37c1901f247e8541eab74919e526077bc1dfb06a079ec1b01f2f0749c1d237294a30c98dce9e990c0036190c10a0f41ca907d801b7d471474433473472003e91e56b8d070e01b2421a540a056b01e66252aaeb610a813c1ca6003dd1d81ffd075d13b81eff60f6a375b842a05dae10e81079e88cc1df00a1f1f842e190a01071b96a1c8857a1566077fc1cff36f72a641a041e70572b7d843a053b41ca03a32569558b2fb61a8110046f072e1d9c1ff6076d41cf7a3b842a05f3ec0798a197652c1070b003a9cd01217540a069fb61a8156a4e64a4071e7b63e52c10114e8074e01d3a53d776736074a81e74724001f63075941ff207fb85c8d965a04ee8353553b673734079c8207bbc186121c893981d28074e1dd00073d53916fd4a85001f60 (cond (Nat.blt j 30) 0x10a0c81e7b32906cd01866079f4283807cc41eb30e16295a6061a0032e1dc187cb84a041e6156e063d05074f0d881ff707293fb54824116506b86d8f54ac106bd21f2d8e815f207bd15b8c841e66005c93c41c6057662307cedf960f250a8183cb62a0428b0374072f0025040c12f56b333b069b41ba3001d6d4ed070f01e712ff06ca8183c079cd88402e99581063ad5941b01f3807cc8fa1df5fe81e32001d6b07f9c5b13adf955bc287600a7532041e6a00a7534041ee90a7531805e76407be01dbadb653190402594cc17f147b06dc401950c4106cf01c24070881fab6ec19dd01e393eb7fa00ba73704bfc1d3b0638c183f0ecb65805fa21d6e52c1075c8ed15b169d58418bd4bc0b13e3073dc1f28536210a05f001d6007ef01d314e006ff5ee9590282f0a1ac3a01afd0db753805bb002dd4c8147a060b418bb3e6078f0f801fb407ec82dd90a013e10b86438042e1d4e015e9062f01bee0708296dd0a816ed073bc1ce91098c18730720cb521806d7610a81012dd0df61be52c13e7ecfd87a041d24004d52d0a73006bc4182746906cfd1e41ca13a414182100db86105ba0ecd0ce1cf64ac1077db2bb61e8146f4ac7603ae00294d070bdea004ae07cc01f7b074bd2bcb981fb307bd4ffc1df536a0a1c81bb243007bfcb941882878065b81b28076e41822074dcafde8ffa588641 0x1060cc1aec07eac1a7007e941fa90a1c41c7626d9750ac107df8dc01b7b07b919f01eb4061b01ea41be3f9062addcd3b418b14e607ab018b54fc00b983204196207a84035508c107be20e550a8106eb81baa3be1bab62d41b054a504281fed410904007ee01db753736906dd01ebd070a819b033507cf49a42869071b8306fc81c7466b07fc49805c5f07adc207e8c1f7d341e7d076b85d418b240183c66e069900076d81fb75362680a1a01c6d00db423041c28066b81f3b66907fbc8f9d07ad45bc19bc0a0ec1eb936706dc818a407aecccc1924071c81cec075d82e01ba24c1a662c1dac062c2a2d94e81060e42a1cc60107cbc1a60101f2383b652a04f8d6941ea007a9818a5b7d952a05d998c4187e06cc98881b22001db053036206db41c6d0739c02594941068f895ea620317520a04187b0a8310805d8a0ed88681061fc1e7a014ac1c68068f0283d071881be6073881839ba5d42b041eb607a80029cc8411237fc652941b0594a502c107bc5ce94868131a520a0421cc42010148c6902835070e81bf6065f01f29b63d42b04286a07be01c3f072e4025cc80107c8c1f210a1d21e994e81164821940b041db10769eea350ac17b51755e507bb01a2dbad952a041eed570005f4563163000b653404f07ed402e98cc1079e802994c01001d7807de41f764f817900dc9430519c1c66)) (cond (Nat.blt j 32) 0x41cbf06ad41d39067be96e18e81a5b873a058c6502c1063b018f207352e07bb549c1d14f41a26078fe972d8e81015f41ffe2af0a2bc1cb4069072e81aa8074d294ed0ac11c294c420107994c5d88281063b41b6f6f40b862180418e6001ff957807881cd418e707af818f3070ccc6a52caa828aa072bc1901cb506a8c1fe807f901fbe061b018a306aa69ced0ac106c9019361f706391499eb13fc18ea064e94d41e61061f01ebb853b42b05d4ed0ac14b10a85308041e64537210a05bd2dcb506c16c05711f2077c828a3071884b65d43b0428761b60718c19e907dd92bc2a5486011ee061c41fb5001dee1ef56e077ac1fef0718419e707dd028a007294193d072ac1d2507e801ef407bc8e801bab00d96440418bc5d007cf4b076b97801f29009532504af41bb92b62be63a952a041ee71ea2e54e8107d9a0ee54a8107adc18bc0c1df11b107da41a7a73b952a05df41ebc062d5863966806ce41b69001de756737906e91ff81ac862e07cd41b3821a650a040077dc1dbc87a953a041872141f6607ae84f800778c79158c2875071e8d18dd41ba007b941c36066f01f69072801a6e07ebc1fad060dc1a741418be07fb01eb3076e9de20e994a81068ce0ea50a81062d17e81ba406e88196807190607bf76e99524107af018b522f33253017453152c001dbf0a0a47814fc1bfa071f01a6a (cond (Nat.blt j 33) 0x428f8072dc6ba8d43b042063c0187d07d95d94dec18f377807adc28e9773017904061ec1d21072dc1a3d07fa81af706bbc1d7b06ecc283407fd1ac81eb6063c8bec869d828167e07ec6eb658a8101784193c072d01a3a07f9c1c7c06da81cfe06bb01d7807c9c1ea331cfdcf8be029d8420107f801af108283007fb19ec1a2d3000a1801e3e5bf071e81b6c00a9726041d75072601b81c4bc028f0073d42a81cfb06ba418e9063065d480a091fc02a484201061c41a7c23d06da0025885c1064ac1929a3b872a04025840c1569065f41da70eca5380418becad965a041901efc07aa13d13d4062a6720ff069f0407cd405b6075b41a9007bf01981e78072a41a2f07ef01a53d5f629119c40258c9410a706888196c07f843f41a7ab5d962a041f32016cc8d01e3b064b828e5073a81ca6068b01fb90b2073c01ae6075a8c06b901fb322b067f81920632940b04907f881fe0a75b63b041a2ca85b63b042a1d46012f6729517320a0419210a85108041e770638216d886812f4068ce9f2d8e81016a8282b078c81e6c74af028bc073841d81ce7062d4f065ac029d4d81016a01d3f70025900c107bb57417e81e2f079a41922681ce406ac81d4407ecc18b2065a01966062a81ab4062b14dd886810a85318049008956901c3f06cb41c801d8c40100a873405b8028b4072e41c75067ec1fa80a1 0x50f01963fd65329041db0064b419250828750a1cc1afc06be81f7f07de58e0f06690300706fb41bf307fd98e8007a9d89589c1cb606dd81fe1061981b7e0719018ee071b01dae06190192c06df01a6a06094e541960b04f2690669401028a312f0030a2955d00081ea03a8001e7f07a8988188970a4d01db9073d41cbd067bc19eb074e41a7b60282807ef02d5584c0a2f81c7b0719c1c3ffed65290402a59101063e89ec18e70a94108041e3800f643304286e0a1a828680a19003e90dc106bc81af006bb81abc00fba32041f7c07dc81f6c07d881c2b06482e9f596c1063dc1920068f9fa829d50601009540307d950424123b065dc0079e09e17dc2929074b81cea069c01ffd0f60a4fc1fed00ba933041d3306c841ce7076b510a1fc1eb007aa01e6d0a3c01a7b064901ee82828660a09828240a089acdd6a50e81069b018fe76f070e01c3600963270418c1fb60659dabcdec475a921a05d698868106d8c1cf5660063941f6e0659c1a3b2e137e2265e33a000321d4601087510804196051a320a041eb6063841a35001e6a5ed201e6407a9c28e7063ec1ebf079fc1ca80a16fa0a000da9470428fe0748c036908c1074a01da2653a42b0418f56e507b8018a2066c53f821d4c60163707da4321d4e017695ac06af419390b16a307cd0283237f069cee8b506c1017981e650790748c1af1)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x15f77a57ed0076302041de1066fc0190c1c11b6019c0296e06d06207ed940a2d94ac1b2f009620704025080c107b9419e90616401d900010a87408041db157c0830a8bc1d6f0a28189cd18006a069a0025901c10a1f81a21069b5200b7541042d5082010a28029a70779dde828a223206fbc1c0be41cff46c001ee60640667be07af819e207bbc032e55416284ae537420a041b42a5d4e01065a432d502010a59c1db6853940b053c0215082017f61a05ef07bc402e17c1ee807e9819ad068ecd076bc18f1772068fc29a1a76b84b05dd01fe500cb654046f588000a4eda7100a2cc1eb4066e0cd41ee53c1c28070f029e0341871a8d943a069ee50e8107ee41c240a0dc283b26546a06db01fa907ebc19ae061c019a8068d8a065801b680840a0ac193e06da96e4007ae81934201c3d067c40259414100293407ae170708c29bb06ac4283e0098603041c342402590141064e00194c94107fb41feb063fc19a4079d02e19020113d1bf001eb3064b47e81c361f906fe81e7c22800f458c14ee50a8107ebc500753250419361819e3178018bc292d07abce62d076d81ca8071d01c6c0097603041af3063d41fac141f7407ad81ea506bb419ef066a4287406fe41c2d079ded7650a8106184192506fd81a70064c82a1d4a01064a1485d02c1066f85cc007aa98a98a090728c1aff07ea81c67 (cond (Nat.blt j 36) 0x43b690e01076e8193f06af01f6d06b801f22068981e78079e81be600a5426044066a018be5ba064ac29bf06af5fe81f3a07ff81f7a066fc9d49ac1ae30eca438041ebe066872b659281062ec1bf107fb01fbe62f62e0019f60a9c81bec07ecd791dd8d5e34c1c3e07fac32950e010ef0029230a46a500dc9630579828be07f909b9ccc19f587c964a041fef062dc18e05bb0a9b81bba06ce14ec1faf079c1780007c89a8829200a1065bc2a7306d85cec1da556807ed81da906ac419fd064c9fe418ab0779c18bf06ee47067d41fac07db01b3506f941ab9301e7100961010440a6c578d4e41dfc07f849aca902a1d5201875c92b04007bf81965068f418a60a8543804007bf19f01fb0065a42a6d06cedcd41da306cc41fa8076ac1930067adbd89b819e95be2fc76b201bb1070d47b76d91b044079a01c76001dc1efa07907bc419f507c881f3c07f801b028ae7828e006ce54d4025881412c2a3c301da018196606ab81aaa06aa02a6a7f0076a01dbe064b5fd418b6067a10dd882810a84308042950c20106ca41bab07e8032dd5201067a079c99d6dc00a5c99d01c41cc28a807ee980a2e94bc2a37075ec1d7706ccc61c28e2073ec28e00a9d419c1eeb067bc1efc0667c8241db95a4069c41f721428aa07fc802d94001070d1b068d01a321e9120073f12a54f01f6307cf58f1da019e6 0x429e20e307cd4381b912064f01f3b068fc2d81842a270a2b028a00a09028222ae0650aae41a33068f41a35375c875219041d6c2650a5a0282f0a8f42a320a0c41fed3c292f0a4b419b71f45fb83c962a042aa50096215041de806dd19b56d158430aab01e26063f802a1d1012e806dd41a8af81fec07ab57f406bb6bf0be36083c972a041ffe2a8068dc28680a99c18f253d5b3142a1c82010d3854f81e6e075d029bf19ca5442812f12eb06aecba87b806bb33c074a14fc1a6a07aa07b558006ba33b081d2753e069a41ea7154fc00b86b933a068c92f54e81e6a075c029bb643950b04025944412ec0a3e41ab62e687cb62a04b9000b1068b81eec07bf018e94b907998c981ca2072da1f250a81061c8007ccccd1a07ca81a2e0a5066801ae20aa9050a8d028f9182ab9db621090428ae0a8a025f4381ff006884007cc4197e0aa8828d80c28f707ad01f2807ce41978069a01a72069c01efa277063c819a927806ba01af40a0bc1f7b53b862a041a23067f4182a001f2f065f02aa0076f81f2606af81f3706b801f7106b901fe3066a41a2a07ed41ff506db81963768067f81db606d8002a10d810a2a8d0aac8019080c1241974069b82341ca806395032d066941ae4067e81af007ddc182706880007cb1ab01f2b07cd01a6d0698c292207ec81fe0065e42a7d07fc81b6b765076cc1b3d)) (cond (Nat.blt j 38) 0x1753910b0402a1d5011b20048429a53a51237240a1a81841ea30a5a9a9c1b270a5c01fac5bf0ab9c1e276a55e10f607dec1a7f074bdac1acdab01b2f3cfb1b8828686ab0a7e01a73660069dc1fee5ed0a6ad6917e01bb3067e029f6060e41c96a569c1b23070f402e190c1066d16b01e6e07193aa3e5ac10ed6438057e88872d91b058f41901ff041cad842815355aafed6109041a230a1f21d7586c1b52d61b0401d4840100192c0c183100a7524059fc1aa2003d5be029790a0f8293e5b30aaec1dfb67907dbc1a7307e816d21d6e4ac13c19fc1a41a5003cc29773776f60f507db41a710a588283c0a4f16c42ab9077e59dda897a41f7e0644c1e750a7a83a01a6906e941a6507485a941fb8a53b92b044f4a077b15d0297c07efd6f96fda942aa0077b81b762f3077c001950dc107b844626b75d92b045a8cb75a0418ff1a017f003b9bc429723720f00a78c8fc28370a4dd6b02ab4077d19c81f68069b01f790e307f856ad49c19e9067da1d6d92c1003b81e34068f829350a4e5885a958b0182562ba5cb72a05898021d50415ee0648028395e86be5e42406ec0a5b41ff606dfc1fb60a4e81d730a4c81920064a4d0aadddfc01d508012f306e801d41e365a72e907fde972dd28100a8756041eb667f6f0064a8036e44c1625063ee172dd281852b91b058883b214a015e66b6002962 (cond (Nat.blt j 39) 0x113407ac432b05fc2b82af538210a0402b16be004f1cfc29e00a6957e82b2207989b81b8829ad077984c54f41de8575078b818b90a0bc1aac3bf2028bd182b2e07ab81e6e727a5d864a069f619281067c5d94029d098106aaf2b619681065b4287f678677004e4ba01a280a9d4182f079fc283853b742a041b36004d5ce029b91370a5f97cc2afb078edae55b828280a6981dbf53606cedbcdbe89e01e67720067b06060b41ea70689800a6e04d0ee1cdc4d8287d0a5f57c82afa078e829a1401fe76230ad881ff96b80631bd07407ad9ae81b3a0a68c1e38061b01fbf129008543004c0a2d1be0b07c8ca06a8c1b313b62e90abf41c73333074fffb618a41b5d874a06d7619281079e01ea2663067901b3006ccad93646c10a0c01866062cc1e21008410305abffb604241266753d81b0419fd00db756041823004b01fbd0658818e26ba6bb00eb44a5cb04ac1a41e2d0a1c81eab0a5c9abc1b2f5e70abbc1e2f0a5d8507ef17e002e14c016ed0054302042978060fc2a3a07807e841aa50fc32811bbc1a2f0a2b8183e074841a7906ca432dd4201066e88b96e09b83a41a766b7062f803a91250a6a5ca049c286e0a5b978c2aeb078adaa429720a5d01941ea7060f42a3807607dfc1aa30fa069edad029af0a1d81ff25fb5a85f1141ef5081a2d6ad6366ed5b6060f16dc1b2733e001db0 0x10eda538045dc1f78a5b864a041ab800a542205ad83a4294022532b00890ddc02233a200888e8c02213aa00880eec01ff3bc007f8ef001fd3e8007ecfd801fb6f8007e9c8001f9722007e1d9c01f777101fdfb6be62c101fd5eb407f4ed7f96b0407f2edaf94b0407f03a801fbdf98046fdb6f94b0401eb06f9c01ea061c401e906f9c01e806fa001e7062ec01e6062b001e54b10079018ba0078c1be5007881a71007841a710078118818f6006fd7f401bc5f0006ec1be9006e99f401b92fb006e41bf6006e21d6a52c1006d968801b4a5b943a040436627006cdf9801b21a7006bd9b401af65a942a0401ad062d001ac57f01eb41df201eb01df901eac1e2601ea81e2701ea41e3e01ea01e6f01e9c1eaa0109c1eef01e941f2801e901f2b01e8c1f7001e88ec400a0804f800a0816c8007ffc1a69001ffe069e0007fb8bfc03fd00dba640403fb00dba610403f92e6002a6100b985204007fd402a59581002a6f534002a6e330001ff000a97420403f000db6450403ee00db6430400a99dfbc01684780029ea6ea00595da029e91670a5079a520085434041801ff70adc828290a2b429ad6220aca81e6a6e80731ed0a6cc29b507b981fbe06b881fef139069b0021d4c010087547041eaa67506d8819720c1eb40086545057c436e107200589fb41828268078c89e5b8403e31610a6a029ae))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x5de01e000e70aab0e98fe41f7506306be829aa0a22af06decab800a3d43a439c019508413a806bf81bb3069c4190287907e9c18000828ba06ef82981c2606cc41b68006c03e028b906ef428ea2340adc85fc2881fe15c28a10a1dd40aec41b670a9a133a606ec41a6f3002e1d5c106ed029829af06ce5a80a7a006db1e902c240a1c1e942ec2860067fc2b5fe9caa1ed90a810780f40f20737a86b37a90720a1ac47e906dcdec5ee1ecea16e4ac10c852180400a38dea01836ca8d65b04182decbf94b0419e60ec853806172d0a8100c94196c0a8d01c11b802291a53028760a2fc2b670ed0a1b0920dec1ba606bc41a64541b02ba60a8f45d01dc28e7069b020a88d1ec3d42a37008a0690b0a1d428be0ad983b0286b20737a06e941af00698d406b069ac28e60ba06e9c2be11730b0fa5950424107ed01d428ac06ec01b6007b802bf80a19018b40af53f06f79fb818bf0b85418041a750a8d0036e1541a7b643a05fb41a839aa32d968106377c6400adbc1c81d029b6366002bba0ae801eb822006cd41afd07aea5d4842410a0f41ac1c4f06f8c3b61d60106237578fd4dd829ab005a41fab0a5c82a7207b0afbc2983904943d839598828fc09e981afa0ad9c1a01f710a4a9cf018c01fd07ad019a506de02aa10a9dc28b30a5c42a7107a0afb829438dba03b69ce010b0d428ec1362b0 (cond (Nat.blt j 42) 0x4bf41b2f070c82d594e486c1060ac1ff5061f83c02b3c0a3753d92b057a728f64ac1caed75a0429bd774061b40149902d41be506d8029e000dba85042c60074c829e107e80192a83a762a041f7906df9d4ea4ac10a58402600a6d029300a3d828e506fa46f0d0a5981c2d142c3d0a2b41dfd07df42aba0aad01f7506c885e81bbd081e7906f841c317fa0a4e07bc1b732637fd0f87370768da90ad85dcbec7c8293e2b707f9c29b21a37aa07ecdeac8a83b1bf4023f0a6cc40b0f01f7c1bb0a2b02ab306c841bbc0a4bcc0a5941dfc07dd05e41fbc0a3d41c2e0709028fd3e10c3b4f8c1ae9069e82b71064f01ba22b52b60a6c5fd0206889db58944b5cf43ac00aac828f4070b429b20a106ee41a0fa53b019e806d901a730799c2c3f0748c3a9fc829a20029b1082c3a07de86e428aa0aac41aff282963077e81f7207ee828e206f98292d23d07bd0185a847b019e507f80293b076801e2406ee07d87c4ec11a43a4023c241c210ec0f91b81200a3c829b00afd48081ef306ce01ad0a428270a70ac07f06edc293a78296a1310a7a1ee4182c14287f06db0ec82e0ecc287907b0070a3e428e0201c280eb181aaa0a3c41c2a23b070803e06dc3fc1be40a6bc1b6e3a03bf06b961f659681102ba50a09428818e707d0c287d06da81a90c01b6b3b0064dc29e60ecb538041d74069d0ec02876 0x10040a6f41882afb0a8944842c7207ee01d7607ae819bd07fd019e506798293b0ace01c2a067b41f32062a4036ea0c10b80e4064d44a04f82be306289cf0186e0ec7270a9c02a2e12c00a5211041870669061d01d3a061e4041f27e0c384206ee82b3e06ae42a802cf789f42bb70a8c429eb3e20a3d02a2b06e8c1b63073b8f8428ea00a749f0606ee0036e9cc10aedc2bb50ae8c2ba10a8bc29e900da8740402a1958107cc828f000dba8704192506df81ae7073a42bc28e50090afd02aab6029a7082b3f0a884297b06fe83e02a02c680e507eb819b9066e000acd829a6201ab10a20a2dc29300ace172760bd0c2c2f0a9062c42aa60a8921e990e810e10a4d54c9306ce8299cb02882f41922002549d028e107a941b3b46d102a2a0a4c81d7f07195f91f942a3e0b1d4015427306e98ae8f9c021d4d010ade01bf50add02aa206eb81bef0a7d82941aad0a2fc1ea3072e76e9942410875428051e02c710a39df8429b801026f07c9851019f70e006fc01b6b3428ba07a8829370a6bf6e9882410add9d4e98ac106ea4296d0020afac1f2507c8cd26c0ac8c1be706fd41b3146f062c840a5b0297006ea02cc18a60a7e81b3206ac5ef02dc28b906da000afa81f2407c88c0abcc9ac2ca40ab8c2abf202e1d5201067c82bbb0ac841bf306cbc18b000a86520429690a5b41ba50b00628c29f7)) (cond (Nat.blt j 44) 0x106fe029f87c2b360a9804f02cad07fcc1db11765264e473a952a0421d0c2017a013e76c43a520a054a82a6f002b60ca6d95b076e9946410af982b261630100671630af9c20a0f019fd0a0f81d980acbcad41bf10a8e44d42ca607fb01b7b4370a7ec2973076b81ca61c00755c2b2e2b406fc02a381340b2941feb13c0a7c05c82bf70b1bc2a7e062d84884802aa43051819f8770071fc19f9589061fc36b4075be1ce98ac167d0a5cc4fc3ddce8196800d0732b206fb950acb02a361320b28c1fe90a9f048070e50a0bc1a2a169062d03f82a600640b0bc2ae6dba632904f9c90075422042bfd67806ec82c6b0875438041c7a061f5dac4dc18a00a8bf1f6596817fe061c5dac4e818a4068a41b730a6a0296e853a92b041a271af062ac1c2e0c00add029b0067b819ed005836ebe5ac10e4062a4187f06290006a302b230a8b418ab0f50a8dc2c640a6a42b216caa41cf80c29690fe2f07eb070b01c281ae66e0f00bc0a88c1d626731354b57664f253a420a042a3e07fbc0642b6706b883d01a0a0ac842a2b1270b1e01fbe0a69c2c240aaeca9c1b6c0bb7bc0a6ac2c019e80019c90ac80a981be20a8a84982c7707ef580ad981ae10a6982c230aae82b3d07084efc1b6b0b70f400b86560402ea14c10847b90f10ad0b80679429a80151310aed4190a8c28300a0a81b6900a85420429e8 (cond (Nat.blt j 45) 0x42cb616a16800db843042cf70a5842a30066c458c6b18f05b81ee74a27fe6265f70a8817d85b418350a8b002ce16e0a3bae9764ec1169060d829f6065845b02afe0a8b85f52e818610a4fc58401c5bc020c070d8020b1e70090b4d002470075434040202ae50080abe00202b330070acd00182b350050add00102cb20030b2cc0082cfe00bc82cc2901d440b0b82c2c0afe02aa60a9802a221ac238437476060981c02aa006fe02a550a0106edc1cba13d13e174062d018e4064981b2c12c17d06cc84991e9d4b646c101c6c287c120081c7200bb9b68287b0ff071b42a680710ada02bc1c2a0a9c85b82cbf1760ad982b76121062e470a9ba0f298a810d7605cc1eb607a885c7d964a040102a6b06e0ad942b0bac1c270a9bc5ac2cbc1731326170a1e050a8c460fc071a82a650b3b02a270ad8d3cd01770a3a94e01e66c7d654a060f1d0a81001ac2b620a92e8070902a6c1680b2e45c04bd550287500a6540042a2dba5d92b042b6e062c83dd68c2a2207ff41dbb0aa8018be076842ba10ed743804252f285c41e326af209060a800670acd82b3e0a52e4070802a681640b2d45b01d7100cb730042ba340f0a1c03d168802e1cdc1062b5cf298a81075f03d05a82a7b0ace54a76e994a412c952307aa6e8b546c10f1008742404029c84c106088007d0ad90af018a82480a1a43b55e42a74 0x1004082b6b00464036e90410030ab07dc400d71bc00222800219c5bf00229ce000c23c197a0045c1cfb0047dccc011b6f20044c80a11a600507a1eb0041e900407a1eb00507d077a80142a320040a8e400c2c270043596f100469872c0055c1e1bd00147d0014d51be40148a80241d029a60080b4e40201c829aa009441a760080b3f80207bc020a07b900241a06c40201a06fc01c1981dab0060b1ec0181a429a900706836400770b007072f80182a3e0050a9e40102ae20031ea0020aff8059806055d7d92c80aee42a250a7ac29ba075e06b41d701a71a5072f86dc29a20b3e82cf80b39829786240b3b9abc6f02d284760a5c82ceaa76d93b0696d90e811bb1bf17406ff42b671791f31ad1760cb651804036e104175cb63a04f845bc29fe063f1a9818e76ec7ae865d91b044f81cb01a2071c1a9006443351751b9071a82a2e0806115dd6990e81075ec2ce50a5e405841e80c29fb3321b6082d280a5e0286806fc81e340ab8405431e70829fa1710a8e86ec1bf2078dc7b87bc296d0acc081af00a5114c1d6c0759029760a5b02ce206fc42cbe17a06fcc4e05b0038c2934900a8d82a380abf02c300b1987901ee9061e0025d51410098545046ac29730a5ac296906fb81bef0b2f42cbb1711770a7905b840a7d85fa96dd0e8106fbc2ce8))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
