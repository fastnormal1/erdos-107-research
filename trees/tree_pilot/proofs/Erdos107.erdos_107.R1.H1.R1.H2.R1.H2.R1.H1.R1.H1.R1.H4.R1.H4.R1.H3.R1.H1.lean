import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,true)],[(2475,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4016409432180401620843218040160074321804013e064321804013c0543218040782ea1c201002d82ea4c201003a41d94820100600edba50402003b2e94100000027c100edb9504006500dcb910400a906300cba9404034032ea00100d00fb9840402c036e610100900db98004020032a608100600ca980040101ec02ea61010000000fc107800ba98204040032e5dc10019c02e61c4100700cba610402403725941001c4036e5941001bc600cb9650400ce0024c006b000008f04032e58c100700da96504014032a594100324008e00189f00ba962040340326184100b7802e6184100900a9861040240325d8410076002e5d84100500a97610407c4009876504074000007c100987630403002ea548100d00b965504074029d940100600ba9460401002ea51010000003bc100ba942040000006f0402e5914100a00876450403c01d9518100d00765440402c01d9508100000003c100876350401801d94d810040076534040000002f0401d94c810100094214040380250840100c0074210040280190848100800642100401801508501004005421204000000cf040150840101b009321004064018c8481017006321004054014c8481013005321004044010c850100e006310104030010c40c100a00431010401c0188414100500621010400c010840410000002fc100000df0400c84081 (cond (Nat.blt j 2) 0x43f6e6201006803faa6201005f83f6a6201005f03b2a6201005e8372a6201005e07bc3eea620100213c005d47b036ea6201005cc7a82ea61601007a02ea5d601005bc7982ea61201007902ea5d201005a02ea1d201007802ea552010059c6f82ea60e01006f02ea5ce01005802ea1ce01006e02ea54e01004f02ea14e01006d02ea50e010079c1d950e01004e46c02ea60a01006b82ea5ca01006b02ea54a01004cc6a82ea60601006a02ea5c601004b02ea1c601006902ea54601004a02ea14601006802ea50601004902ea10601006c41d950601005e82ea4c601003f82ea0c601006ac1d94c601005d02ea486010069c1d948601006d837108601006d032908601006c82e908601006c02e508601006b82e108601006b02dd08601006a825d08601006a021d086010069839908601006902990860100688259086010068021908601005f81d908601005f02d508601005e829508601005e025508601005d821508601005d01d508601005c819508601006b02e8c8601006a8364c8601006a02e4c8601006982a4c8601006902e0c86010068831cc8601006802dcc8601005f825cc8601005f021cc8601005e8298c8601005e0258c8601005d8218c8601005d01d8c8601005c82d4c8601005c0254c8601005b8214c8601005b01d4c8601005a8194c8601005a02d0c860100598290c8601 0x7b7298241004fc9fbb6e9824100a83b2e9824100afffb25824100af43e3b725824100c949dbb6e5824100c8caebb2e5824100b83f2a5824100afbb2a5824100bb3b25d824100ba8acb2e5d824100ba32a5d8241003a3b729424100bd4ab32e59424100393b72902410048c98bb6e9024100383b728c241003fc8fbb6e8c241002f3b7288241003ec8ebb6e88241002e3b718824100b949f32e58824100a8b2a588241009e32e548241002c3b7108241009d32e508241003be614c824100ae49c32e584241009bb2e50424100a9661d0424100cc7b24c424100cbfaa4c424100cb72a4c424100caf29cc424100ca725cc424100c9ea5cc424100c949de61cc424100c8ff98c424100c87b18c424100bffe98c424100bf7a98c424100bef298c424100be48eaa58c424100bdf294c424100bd6a54c424100bcfd94c424100bc7994c424100bbf194c424100bb6994c424100baff90c424100ba7e90c424100b9fa90c424100b97290c424100b8f250c424100b86a50c424100afc1e6610c424100af65d0c424100aef990c424100ae6990c424100ade950c424100ad6550c424100acd950c424100ac3fb08424100ab8000017c1edc21090402abca921090402a9fe621090402a7ec621090402a5ea621090402a3ca621090402a1ec5210904027fca5210904027df65210904027ba6521090401a1)) (cond (Nat.blt j 4) 0x1ecb96390403fceca96390403ef22cedc86390403fc3aaedb8639040426ec976390404243eccb97639040422ca9763904043ccb87639040220edca5390403e4ecb95390403e2cb975390401faedc65390404273becb965390401f6edca439040235374edba4390403b8cb974390403ff3b6cb964390403bcca964390404263eb98764390403b0cb954390401e8edca629040227366edba6290403a9fec96290403a71e2edc96290403effeb96290403ed33eedb96290403eb3a2ecb96290403a8fca96290403a6eca96290403b4ec976290403b237acb976290403b0ca976290403eacb876290401aeedca5290401ed32cedba5290401aaedc65290403b736ecb965290401a6edca4290401e5324edba4290401a2edc9429040320edb9429040364ecb94290401bceda9429040360cb97429040178edc64290403a533ccb96429040362ca964290403ac3719876429040336cb9542904016eedca3290401ad2ecedba32904016aedc93290402e8edb932904032cecb93290401a4eda9329040328cb97329040160edc63290402beedb632904017ceda6329040369320cb963290402fecb95329040136edc4329040174eda43290402f8cb9432904032f987432904017198543290402f112cedc96190403392aaedb9619040326ec97619040126edca4190402eacb95419040122fedca09040120 (cond (Nat.blt j 5) 0x405e5531940b0405e33a5831920b0405e1731920b0405bf431920b0405bd319540a04052d879620a0405b9319620a0405b7319520a0405b5319420a0405b3531760b0405b1431760b0405af431720b0405615ad317650a04053f5aa217650a0405a9317620a0405a7317520a0405a5317420a0405a3431650b0405a1531620b04057f431620b04057d316420a04057b431520b040579315420a0404f946afedb9690404f74aefecb9690404f54ac2e6edcb9690404b2feca9690404b02e2edca9690404ac2e0edca8690404ab2beedca7690404a92fd43cedba7690404b8fec97690404b62b8edc97690404b4436edb97690404b2fea97690404b02f2eda97690404aefca97690404aceca97690404e62acedc87690404e442aedb87690404e22e8eda87690404e04a5ed987690404be4a3ec987690402a2edca6590402e1420edba65904046327eedc96590404ab3fcedb96590404a9460ecb9659040466fca9659040464eca9659040274edca6490402b33f2edba649040435270edc964904047d3eeedb964904047b432ecb9649040438eca964904043a3e8edb864904046442ccb97649040462ca9764904047ccb87649040260edca549040424ecb9549040422cb97549040469420cb96549040238edca6390402773b6edba6390403f9234edc96390404613b2edb963904043f3f6 0x1019e1ceea4a81006bd9e65ae9ca81006b652e9ca81006ad0ee9ca810198e1d258ac10129615258ac1018fe1ce58ac10128614e58ac10128e10e58ac1019d18e61da50ac1011ee14e50ac1019dd0dd94a810198d7eae5b086c101a919710868101a8a5690868101a8196908681019fa4e908681019f18e908681019e94e90868101ad2568c868101aca528c868101ac1d28c868101ab9928c868101ab1528c8681017ee1d6586c1017e61d2586c1018c97de1da486c1017d61e590681010de165cc681017c61e58c681010de1258c681017b61e54c681010ce1254c681017a61e50c681010ae1650c681017961e5886810109e16588681010a612588681018c96fe1e508681018c108616508681018b9d6508681018b1ce508681018a94e508681019916d61e4c868101989d64c868101980fe6124c8681018f9d24c8681018f1524c8681018e951cc8681017f14d908681018d9518c8681016d55b2e5b282c1018c64c6982c1018bdcc6982c1018b54c6982c1018ad0c6982c1018a2486982c10189e4c6942c1018958c6942c10188d0c6942c1018854c6902c1017fe4c6882c1017f58c6882c1017ed4c6882c1017e50c6882c100ec610a582c10159e1c6582c100eb6106582c1017c4ece0c6582c1017bdcc6582c1017b54c6582c1017ad0c6582c1017a0ee6086582c101799486582c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100b9616e9d28101ee21da952c101dee1d6592c101ed1de61da552c101dde1e595281015db72bb0ec1016d5bd36ebb0ec1015cb72b98ec101bc36e798ec101cd32e798ec1016b36a798ec101de5cc2e5b28ec101cbae5728ec101cb2e5328ec101caae5f18ec101d8661f18ec101c9ae5718ec101c92e5318ec101dadc8ae5b10ec101c82e5710ec101bfae7298e8101bf2e7294e8101beae7290e8101be2e7190e8101daa1dae8ec101cea1eea4e8101ce216ea4e8101cd9d6ea4e8101cd212ea4e8101cc9d2ea4e81009a616e9ce810099e12e9ce810099552e9ce8101cb65ae90e8101cda1da94ec101cd21da90ec1014ee1525cec101bd61d658ec101bce1d258ec1014d615258ec101ca9bbe1da54ec101bb61d254ec101c99bae1da50ec1014c6125d4e8101b9e1e594e81014b612594e810149e165d0e8101b861e590e810148e16590e810149612590e8101aee1e550e81013ed8eb6ebb0ac1013e369bb0ac1012db72b98ac1018d36e798ac1012cb72b90ac101afd9dae5b28ac1019d2e5728ac1019cae5328ac1019c2e4f28ac1019bae5718ac1019b2e5318ac1019aae4f18ac101ac59a2e5b14ac1019baa5b14ac101992e4f14ac101aad98ae5b10ac101982e5710ac1018fae4f10ac101a958f2e5b0cac10198aa5b0cac1018e2e570cac1018dae530cac101aa21dae8ac1 (cond (Nat.blt j 8) 0x10018e6d87fe6b040061bfb27e9ac101b9aebf71a810018b5b9fdc6a040062fa1ff71a8101b8c1822dbaec6b040062bc1820db9ec6b040061b32a7b1ac100186e7fcdb8ec6b040061c9feb6dfb1ac1001876d97ec6b040061d2e5fb1ac1001872a97ec6b040062b361fb1ac1001835670dc9ea6b040061f5fbb6e7a9ac100187b060cb2e7a9ac1001868c97ea6b0400628b61fa9ac10018a00619661f69ac1001862060aae5f29ac100187cb87ca6b0406a17e0dbaec5b04063edcae65b04067d7bcdbae65b04063adc9e65b0407b8db9e65b0407fccb9e65b040674da9e65b0407b2db8e65b040630dc7e65b0407aedb7e65b0407acdbeca5a0407aadbec95a040060ddfbae5b296c101fb2e5f196c101faae729d68101fa2e729968100182c87ba95a0405fedcaec4b04077cdb8ec4b04077adb7ec4b040060ca1dbb12c101ddb6e7a92c1017d372b992c1018cddcb6eb992c1017c3727992c101dbb6e7992c101ecb2e7992c1018ab6a7992c1017a3723992c101d9b6e3992c101d936df992c101d8b6fb2528101d836faa528101e92e5f292c101fade8ae5b292c101ea2a5b292c101dfae57292c101df2e5f192c101ece61f192c101de2e57192c101ddae729d28101dd2e729928101dcae729528101f921dae92c101ed21eea528101eca56ea528101ec216ea528101eb9d6ea5281 0x17e47b01cff88320061b895fc1f43aafe6320904a30047806a7714e252c5a06680fdcb88043f72de017734aa7e07ac7a03fa652e03f726201063dcc479b8ca97a042e1cc6012f92710619edf2a4e815f43a43a20b87518042e1c420100b8712048fdc64c82810fdb71804187500b753407994c8241123011a9c7634e2060816e13f818665f076747e7787ae57263a0fdca48043f72a201216b96c819347a63f00ba431804577741295d0e58ac10fda848041877a84c63b0404bb7f95b14f756b148d4187d061dcfee90f18ac167000025d08413667f07aca87c64b04043e47276c77441cdd2d9fd13c8183a0fec948043fb25e010fec98804507b5e15a9974c63b065f190e8116b087431805bc1ba04d1dd8043725cc13ac1833063917851ac1f418a40c6ec86a90fb871804ca804351dcb9895dacee5de54f4182d0f8731804025cc841973c62b041d16c19803ee4c6013eb010c003f72d017284e3060ac6ce1ee98e815b406c01ccc1872edbfcab040731dbfecaa0400628fb7ea628100186cdbeca8a040061ab6fb2628100187d6e8dcea98a040061ec1866dbea98a040061e72faa6281001862dbeca7a040061836faa5e8101bff6ebf9ac10018a1ec9fe6b040061ff727f9ac10018e7db9fe6b040062936a7f9ac1001877dc8fe6b040062936e3f9ac1001874dc7fe6b0400629b6dff9ac1)) (cond (Nat.blt j 10) 0x59c94c9bd0025d80c153356d5b762b0ad0720fdcb48041ad7ea97419041a6a5f992c1ea9742907aa5d0e41068a818ae064cae1f192c126b0630b87218048602e5cc601b5c973a053a018fcea9420904e9c40b975380564b80b85318040604079062e80008732404be1eb01e8fc855baa5d5241e654329041d50c601002e5d46013545cc82810b851080400b97418042e5d0e01b5c974a06e325d2814aa062902e10c60136b3712e7063ced325ce81ea973290450b9754806e325d6813fd0b8541804000a975506a5f996c1ea9753905d8018e60746505cc82813b70b841080407e7009874104ab002a5d141063b58012e02a9ec54894c15b1781aa018818c18227ee7e67e206543c06633e2bc2b6062b018aa0676fc2cfa0ef90d98d17f21f24c681b7c931a06df250e810db71080423362a60618018e8493012cc295eb159d6ec3f72d6015ed721d28100c874204186c19d5258ac11c9fc8062dc594973128b012b818a006288281e9d3e14995896d9f060062498a8b060f93007432105d324c681063903f71d201754963b042e1d520127900c75340418b013ec7da95a05ca7aa54ca41749531a0401f2326276060c018b8b7da94a04697aa50ca4173a0c9431805d650c6815e441c650828126f1e9501863137e6542090405315a53b3402e1d06012fe26e060a018b017ee6432090404ae0aa (cond (Nat.blt j 11) 0x4196400976430419f45bd0a21b90dcb87805587ba64a05aac1cca1ca972df992c187b943a0402e50d010dcb73804197f00b9730041e80fe6420904183c57297a643a042a40076431805cfe64329049e80069895fd6c45f45fc7d57d41935fea6429058c0197a0756a2009762305dac1ec19e45ad0721a95e5064b436e1d2010dc8748041ac372e12010dcb858043fb2e2013819f80ca643804abe1f298e8185ba64a0612e98e81065b019a623fa98824153d5670793dce594a816ffa994a410ae0ca6538061f2996814958421d4c601001a3056d73b06b066d15f41a50ee98a810a35d4b961d4015ad9a56bc19c02e5d08100b9744041fc28216e5d2810dcb748054a42e50c601085431804b665e994e81064e00194c9c1cb7e63b040398c9410e9060a8294019484c10854108051e41f0b975a63b042dd4860106594cfe6532904053b06184b973a04196c3ea943a62b0550dd8ac1cbea94a041d0372d0e01975a62b054850edd4a81fe65209072df996c101bfd2cd58c4c436e0c6011a65e2064b07066c9ad94f8bb8c973a06e1f18ec162c0649a5ce98ac1014b03f82dc2d818256fc6345e05a41a4064a018e20b500fdca4054c54bc19a00b7066b54e59e42c88060984affa98ca410fdb838043f6e12010fdb87806e3298e817c2cca624974a62b0418b50019e75240f67fd57c062e819a6 0x1069a0abc1931068cc192b7ef063f0c753962b048a87e65b0773faa2810a4c87e65b061f2a56810fec8480613254e81175017e42e1d4e010ab1a557e07f84b953a0405f66a8068a8fa0e064801a2e16d3ea064903ac88819fe067f019f83e616e0875418058c468836e1520107d3ae060e0436ccb5e63b0552e4c6814c0067b41861179749631a0461c00ad00e652507f9950a410b23418b60658c5d5d2588681415320a0421d04201001aac5f700ca976040372a50163d065f5b6790678de84025d84c17b40e4068b57d82ec7c98b9ba950638522419fe067e819f83ba0e93e60fc0c3b048aa5f98ec116d1290a74ff1221271280aa067b405e4007631004182f060cc2a952e5ce8100e6535041a0372d5201122cb8e65b043983a019e157f4670e9001aa15be00ea9750418519c50be065ac3d04c55fd1b7a9d0ca410f80f60e2b8ca74a0418c1d01dc2903e03f7aa5d4a410a85a60003f9914155900764320570ee060fc2e6a5f90ec15a40bc001a78068dd8ac196b7237a30b3067f17942a878578d7f5ae43fb2d2010fecb5805c0e80b40b50b64019630679d6842dd41613b70018be068d18a01968720664066b9e814d029c6f88a02a555e41b20a3503e4e903e819e6146d02b6e3190e810a10fecb7805ab9100b8736041dca943ec0069c418ba5ae6603a006789ac90c0193a0f50f6624)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10669019a006a231701dd10eb0ff141a3a068d81a323e03aa1295fc67000b9532043c8372d4e01cb5e64b0406724f61e4201a2223b233749652a057e5ee402e50c8113b0c19b0cbe654a0599c4f400a218192e2fc0b954380421d50e0133206919db003b90087546041fba9950a4132f0662f776987b954a0655298ac1001834065f17a8197076a3019c01d4c581065cc88001d0c5814ee07e5e62ba6ac6ba1f11e91f21f43b24684623ae0e5ea65329044a01a273394e718bdee32996811330db843805cfee3250e81b8ca94a0449c000b8544042e150e01176063f0063b065a5cfc7d81829065c56fc19652b16b16ed06a880150c841069881a60067f10a9d6590e81ea64329042e4cc0cb894ba06790ce836dcc6011c2fc02e1d401b87c94b04372dd6010db8758045fedf2a52812321b100dcc2f440f9731018c02e1d0e011f81bc5b70b785b943a04062d065064dc193b6bf068a44888e4a8d9d5cc41a74069941a61068fc1a394211a43ff3419ef7caecae4c124143068d41a33068bd83fd22d1a565a1ba74f9e16e98e810b53a269fd81b55b9b001a722b92a100ea65304193472e7f84b22c64806290658d30b9531806d3254e810ae0629c1d3aa7d96c1228016ac4bcae42a8bae1ee99681953a62b05c8c07260f722e6b4067f9a064c01a363f466a749653a041a393f50678d32ad (cond (Nat.blt j 14) 0x1009754104af41f03cc19e01e07ef375b8c654a0419a62af2a106be2e1318ec10ef064dfb18c8241ca95329043d03e43e800640dc97480419efa97c65b0725f996c106cc8a94000a965105c9dc8419b6066f8acdcb40069b01b03c06846a819fc0bc6b42a501d06794bca9742907b25d0a4106cb09fc0069a01824341ab407f06b801aec4a8103908a819e20db9758046ea5d298ec132e066c46b40281abd4a507c06ba41ab906aec0150c98106990b5386f00e15839003b18cc127ab85c63b043725d60127613a223c95e63b0418a20dc754804361d52010dc954804300183876206ab04d5dc0000fec64054b8c00954250402550d41549621a056fd8cd8b41972065c021d48601139974c62b071d798ac10a5269d8fec7a041aa9c93e62b043f61520185dc93a04017406c841ae6061b5e8dcc5bd5b9dab4bd4aac1a7b068d418257ed281b2e00dca9104032a5cc10678419b3066ac19a7621194847bc26b94c2a81a2d23e7e7066ed8949981f42bccbc19b7066bcd8d88c2a44c16d41f9ffc1aa3437008a87d11e91b299718ec106a8d48c580cb419e1066d419ad0095421041d9f911b019b806ab988950e58ac11a9001a3c068e07bcf8aa57192c106abc19b15212325fd12a7c3e0dcc19b55ff2601b13b5377065019d81af86ec068b1f905aca88bb1af9de8186406af42b819ba 0x1063bc1b77063eccb0506185e9c02a588c15002a594c15eb4af1242703eb2a1ee952810001d50cc10b743180402dd5101325070d06f001d50c41070f01b3b0639c1b6f063cc1bbb086b018657a73b55e54a91240fe26a1b11003903590e94ac14a7061c4fdc073800b8756046b0fac5e4fbc6f036e1c6010db8738048bc69928d49d8ec19a332b06da436dd0e010fe2c1a351233bc00a942306df295281061c90f2df290e81b75ca4b054d05260543a62b069950ca41060b2df2996810019e6674b7ca64a0418f10120648018c1838069a11b81a3c6b20b223a001bec73306a069b41bb807e06c94e481b741b20feca880418fa060c9e8bb298ca41060225069d41a61068e4fb5ab46e83bc4a01b2d4e1eca9329072a798ec12f363763d06bf42e9d46010875108043e1d460112e754a63b05464c828106ce0aa10c9d82c12a50087434061ff99281001c5ce04a436e146010fdb858053b9888bc01b32063c01828eca942904ad01a374372e26a101df01ab2061a0e06d3c64eccb8542906e17192c106cbbb1908241ec6432905bb82f069c024032e1d410673b2241ab41c1a38068b01a241419eb00db97404b9c18e77ff67d26306c0fd0db7548041aadd718ac1066e80062f9fd99d09806843e83bd5258c68106bcc193f700b87c65b042881aad06006b9dc9c3fb19601ca95429072a7996c1)) (cond (Nat.blt j 16) 0x13fd06a89adc1b236b906c9c18210669ea1f18ec1a97c63b06a1718ec106eb0361cc6013a006af41bb92621b42740ba7538046a7c643a069d7192c17a4069a07066fa1ff996811003995141481aee7a600182506d8cfcc18b5065f418fb0b918bfc487dc65a07b1950a413c1aeb7a3004944fdd4a582c17a1001b6c7a24f223b001c6a062bdaa41af76ab06bededc19631e20076210042e5c86017fd06cecfac19751e3729067dc1abb362ea97209041bb60dda0aeca9aa5f192c17710af001c65065c9c981ab83e8064f86f478019f47fa1f6062a8899ec801d0c48122163100c643506a17192c123b2682bc0e0ca9752907b194824176900ac8ae4b81ad88f80070f8183906dec192756f06cf419733f7062ac1939009764504ff0ac036e5d2017e31c4c65f2996812a12b573826106ea842a5f298e816b1ea63209048e0ae807753f727b23c1b31fc067ac4d217298e8127e00fd4fbc01d950011cabfb25d4a41ec97539041b7812e57056e06e881b68620ec9732904627573b01de01a6f0ba7438050071941b27062f4b068b41a2b765069fc50ca65480424ba065b1ee1ed9cf07d41bbb5703f06003ed2a206bec4f4fbc7d1edcf943efa9948241001bfc06ef0cbc1a6a0eb23edcafe6b04192e7ac0ab00a9603052d5bbc1af70dc943805d2994a81c9e654a048c8006fd89071901b63 (cond (Nat.blt j 17) 0x1061901872062b81bf25f85fe5c49c1c32070b97b97b01bbc06ea992fc07f33c60afc1c220018ad06fd50fc3136065fc1a6b060a41ccbfc19216f906d95bec1b69067a5dec1b730618ea3190e8107a3ba7c1bba06ea1d070a97e155c180be81f4ce962bd0708000608418270712fd063fdbdc1b636f906d9dbec1b6b46f06184ed019018818c1c2906ff41bef3a506506c941b21707e0a990e5886810652b706cd01a81e0ee019c1bb81a913ba9e654a040072dc3b419e477606db8186c06ea818a806fc0bc8182400c63250403190941a83c62b041be116a4f18ac106ef1c8002e5cd0106cec025cc8c1641be6001c2f2763e30e60feca78043fb2920116d06d8c34fd2ef3b12e5068b6e3724e8101fcc1b7906be69d318ac14c02e9d10107b00b873405ea018223a02bf3a55a406fe00061e41be142b7f5060bc18ed06ac1ba5b941b3906cc5f2eb2ca06ff41bf906fdd6e56dd794e881ba706dd41a37065ac4880194c4c10cc2e6069125ca9753904706fac07ec428061d818ea06bc01aec1f7759621a04ccc7e0361d06010bd0d6c329d4ca411eb1f5001be6271ec65329052001c7f060d08c08f108818e40e937e06db0e94cc0ddc406ba807e57eb2e1150841aa60609418330638c4068b40190c4c15e05be281be006ec88ca97329049a01ae327a1ba3407e27e82be0ba73180418bf 0x11bb62b5a7071b5b8c72b93735c1d6b06ff41bf900543100568922eb06e988e41c3e1443e82263b9b8dc94a0650f18ac100186d06cfd7b55cc19857673bb133136001a2458186c06da9ee01b6206de01c2c3e242213912f5ee0018ab06fa45062481a2354186b06da5edc1b3d06d85eec1b71a94c62b072a7992c106ba58d6a7190e811f83be06ea04a1fb8ecc1bf406fc15e8a2e306da9ed80073c819ff44186706d95ecc1b3906cf41b730629ca8d1d41879064dc1afa733101c273bd07d3fd2be061ac4d04a8bc036e1060106e997a17b1fa01c34071801a3c22f3e908728ab82880061941b7106ef4fd8fb9813506dac038186406ce8193447206bdc9841b70063801c28062918c0506ef098c1b4ec4fb57904d049c1b7e419320a0506588281167068e21f718e8100a061801b32064c11b81af30680628018bc5fa070f04d4606fb01be8572eca954904494361d460106dd21f719281519620a041a3200186d571469062dd7d41c3713000c654504192a6ac6a46a6007542304790207433006ae4cc4008183806ca81b2e061a818b40f80e90018b306fed194182f061a4192700feca40530f706be4b06ba5a6fe07806da8c908069c019a413b1856a40662ad06c06ca0afc2070c845f00118c03b190c1061d01849f41c0790006ca41865062bc1c33070bd7bc7ec1bbd61a01180182a))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10db954804007484025950015bf06e8c6d419af52f062dc1bf132606d901b6043ba52a05dc13d9ad81b610018792c1cbe06da119419270629c1a65063ac18bf1c5fc32f423d13a6615bd63f5b97750728c36dd4e0117616506eb0df5fd8df80074c0906d9918c1cfc063a41c23eca642904b8019240d8f8b896a81ca0474705d0ba4bb4ad4182a2ec06bd01be4ca9e43b040061d0606d8d1801a60062881ba07ee00ba970045e48cc1cf8064841c6516306ddc1bad065dd2c41cb806fe50a85c41bbb06e9dfc50c90901c7b08594591df5dfdc2a02f67d1c4fc40061a18818a01c603220db741806dcf18ac127b06cc40068d4196d063e418af0718419c187d06ea41b7b06dcc1b6f7e95cd06fd50987d540c1ba37ed42e420265071f41c776390709c2070f4fcd0cc18a113d16027762347333e00198187c06db818f8065b01b72301a34581ba806fd1095306e89fb10b4ffc1c7c3bb062b89901bb61f400c652505ba41c37117ec4ec1d1de49e993f9071ac1c67633eca9539049b81b74541960b040063d01968062061e01b6e201a30481ba406fc1084f06df9fa10a4fec1c78634070881b6a3b7062a89807881ca406280037261812e500eca95041c3a3b63e32e300b874205dcc4e01bb5069fedf724e810fdb748051bf6ffb228126c23e001cfc2db061c41b63062c4ab418a3063b41961 (cond (Nat.blt j 20) 0x1066954cd3a538c1ab90739c03fb194107400ca875044c818690f1122071841bb2072dc3dc0075901e018e83d4078b41b26077c85885074d419645304e006ad81c7efec6429052941867061b57dc1c3fa8c943a05383fb250a410018e22d0073d8cdc1d01d71646b8ac06b5fa026e61018b606ac94a0186a701c200b1001d747e7481a335edca94209046b81b6e062d81a227b46a801b8d8a418b3062bc1ca306bbc1abf2a67bf76762d06eb837214e0106df8032e15c16e7068cc036e55010db543806d5318ac154ba62a041ba44fd001d6b6aa069b802a58d410698c196b073b41cb70749819af076e8a9468819a56217e77a7625ca9320905fd1058c82810754108040074c419418b50739c4ccee43ca9432905eb81bfe17d074852b03dc0075905d41ce5063062d402a59141076801d7e46a06988037291810dc431807fb10ca4157900db870042073ed5d819b43e67360018ab071849068dcc81d062b40372e1812781750db8708059e57cc1cb13b967d2b6cb85329045066c018a44ee732061811fec6209043610c601d8eca4a051900070e80190c8410964318041d3100db9440436d0c6013c01950dc1c65432904572877e0dc8438041b6c00cb84704cc6d0f18ac14bf06d980301aac06698197c061b11b83614c6017710fed8780763b19681d8ec95a041a24fec63290655318ec1 0x100d9740043fb5d2011c19fd0d9754804186c547621a075cfb0ac106ffc0365cd8193ba62a041cf8001937074d45f1ca40329d54197ba65a072994ca4107299ca81ba606caa5ee94e81063bc365cc60101f0b9068bc19bb065fd5b41d23072f42cc18c6665782069b43d8f8828418e1063ec1c7f0f8001930076d42e019ba074895b02c803298cc17402ea1c010e1d298ec1074dc197b072e5f701cab5fb3a43a00f4063841c7b001de506bc90801932072c980c18e4062a90e41c600097423043c000778c192a582c819b4073f15982b01af03fe064c18064f13a4e0639818a4fec6509041c35131009743504a8aa5f18ac123e073a4ed4192942600b9752044b4edc18bc00ba756042e94c60100a9537041c2b0c1d310e443b972a057f01e406eb0a43245b385b973a0436d4c601073ed4ee5ca810018fd241ca30a50669c1cef53907f3018ef0648c193d067ecb064bc18f513d3f913f070841bfd2a34ae2f3074ac1d256e746a072d4c956846078c01b63669072fc491aadac41ceb16100db842069cf18ac10fed8480763b29e810063af0b9521806a5718ac106ff96c8998be00076b81c7b07d0658c1ca15311c197f0739c1dc19f336f06a9cc9818fb06ed819459818a5062d459c1c633f14ac0bc137068c418bf06fe4e98c82a5318ec1321070f0384007b063ac406fe4db81d38)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1576071b419a50ba65480729948241001e23078e57ba52e98a81071e038419e5077ebf2a50a4157c0635f60609802e6118127506ba5b8c1d6106bdc02a50941071b41874a94c52b06a530cac107e136076f01db8076d81db4431a94c53b041bfb3e107c608acbb402a5d04150184915ce01da268ee3fb14ca4162794ba52a0612e94e8128006be1bc0d00a632104e00a7521041d7c3b20075325041e7c001d02c84b01e29073c329950e413763a52b34f0069d41b250db9518041d7872e06bc9ba802a4c8412018a9278275001c02b84a01e250095413041ca712300ca955041bf0073c0372a075d0c3aa06b06c88dc4025d4c41426001aec6e400a532107fb0c82413a60025904201081ae8060d018323e43a501c8d0075b4e901af937e0019760fe077ec4901a7e068b01a6006bc18075b0365d060100d9744041af6ca63209052b5cf43650420142a218070a97241a325ee700065c4184d07f0668c1db80fed988043e01df50db94180436e50e0100db942072a50424106092a53086c10b006aec1c23075e41d75075cdbdc03b1494100ec62505dae1d2e8ec1074f97916b1689ed8dd41aea7324200c3d882802990941441c2c0689cd3005a05836e4c601073077a878c36e5ce01061c0dac025cc4c1301bb176752c84da63a046981a56b00065841bdd8debc1de60ef97ba64a04032a5d41 0x1067ac5ec0068a84e0bb81b6273c076e81b700795f407c07b07d068f06c81c660ba504f05e83887c41ce2067d0031484c15b9075fffb194a41a9c654a06a7194e81067b89074a92d025d0c60106cbc1abd0e733c437620a0419e4077e825d4c6011a5a75c63b05de84be9d318ec10ba75480418e8078992fcbf02150c20173b006984b43b9c90cf82078b01e2477c1a0077b8193206a901ec00ed72333d0679c1ea200ca643044a81ba6473415cc9956ed9f11a0acc1af22e443a620a042550c201075430804de5ce41d3d2ed519430a0401252bb06cbdca41da706cf41a29078f81997842a01a44b8032a514117e079ed8e98c019018c1ba000a432104806d95b10025d04c1190841f334600964308057001cf60d97438041f81be3066a43650c601000250c5810fc0097433043070074c5aa4025504411c06250f96fd075ec1b31079c14ca543290729504241073fc4875ba3b04eec8df29950a41003d019f8078b41dd8a988096f8075d81b2c0b6079acfa0bd81a660a30a41ce90a090c969400f36f7075d41b2b3a3067dc1c6987ba43a048a18b83fb6160100db8520616e90e81076f4ee019ab06fa4022f4692ee0095311041d23003b1bc02b81e63072f8bf8bec1fc19a2ca64329042b10ce5ee90e8107180000a6521051077b98dbfb148241003981e3d06ba01ca10ba5438049b81d2d) (cond (Nat.blt j 24) 0x439c1baf079a41ab724b07cec1de300a95450402a551c1009541204029d50c10e013c0c1d7b46d00a65350458c1ce41241204a200accbb85901a37001efd069d01a6a07da01e6a079881ab007be40329954100ca6530402a595c117f1f9069a41ea50779f2a54824107df01f7a074e4efb299506417b1077fc51a11f116700ec655041cc5801a2a074d52e8184aba9cf14ac1068cd99d8b10b5d2e98e811d3f00077845e41a7d07ac83061853c1ebc1e73075dc1df1439652a041a763a76340790fb6ae001a3f6ab177069ec1eb007bb81c3f06ab41a27068958cd0a43e9cee94a816ac6e40d97218041d2e62bb73c52b0699314ac1a93c52b053d12c177fa068a988c01711eb07ba18b21ee94e81060da98f14ac16bd06dd42a41e75001ee913016e069c81ea71e807b941ac5dc2bc2c42c8c918a81b780f1772077c01ba65c68002a58dc1079c41dad00a94370402a50d410096302040250c481078fc3b81f7607de01c6d0f03dd0e586c12d9f99f19d02a01f41cff0a0181c602700db751805d6e98e812a75a00c1ceaa9ca54a04280016407aec1d6c3e10704290058c6f41eba0679419ff0d9643804fcb65bb0ac12a2073acb076a4019480c1068801d6806c0ba65380509019f94ba006e01eb51621a05419e0067e802a588410ba6438041b24006d41d31009741605b06cd8025cc40166f 0x16f5527007a01aec07c849881f3f07de81a50341bee0b37818ae6a41a716b07ae01eb66fe0c1b3217c2ee079a85fc1c2033fca754390418b5101ee70fd00607ab81c3a1e606ba81eff07cf4b71a885a4e06fb018ac1a5076e040054323041ded00a65450550fa001db5076e478c1af12d9f8307aac0298c8c1070901f391621c1be8062a06843061881cf007f8c1e28074881ee207af84c44f9380006acc1f381a9970cac1607808061801cee07f841e2606bb99ec1d201a523a06da81874060f81db6076c81b7a07089f900290c8c11310798401d90d8107af819bc06fd84b42e9d0601134137001f331bc06ba84677073f01fe1701e240065216041fe40065315041cfe07e941a81ea2001f7f07a84253f60007ccc1e7806b981f2f646e01abc07bc48c828c8f8f383075bd9d01d6713b065b9bb8bec190d06b661078c13d8206c88ba01e3a1791c1a6e001f3207cb81bbd381d6e00a9627041d65065b0be572300a11b606ae81eef319c84e5bb01888f0b06963f078b9fb03881e7666c0094320041ae34f30eba65c42b041f7a079f01c28076c81da6066a03a1cc601101df7069d729908241fec4209041e33767008a81f27345be99710ec1073bc1e7f1eb0d96318050fb65bb12c1001f2707c8cd2260771ac06ac01ee5fca65290599c4b9b841f71079cc029949410f606fb0029948c1))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x5b946b0373f1a71e073506ecc1ef1071f41f29063953f86f41fa0062cd3981d39075a46a47a951d8c6813385b2634001af906bbc1ceb1c1f21063ac1aaf22706cac1bb107bbc1c7b07c9c18e34fc07c8c7a50e46ec1c232a106bc49ec3e018710f900ba754043e41ee406a1f5109a07f818b4062c14bc1ef4b53c62b0694f18ac11f87a6002836417620a046e96b0006bcc78d0cc8841b2507ce81aff6bd1a446d07d946d41ce506ff49ec85b2743d06e0cadcdc3c4d06aac1979cb74329043ac02e9d1816a10c9841ab106ae4cc69f194e8101a929d718ac10f9439752a041e21001dea1bc42c0098751047e41afd07cc81af76b517c06d8c1e7b1ad072f41f702836e14e010087536041eb73271c3009743005c89cb06dc3dc1c2a1a906ab0194006b9c1de937106cfc1e771a926f1f97ed624079ada9802a5d0012f500a74230402a509c12340b506ab81e322ab001a7b115d5ffc006ce81e72070a01aee6ac1a4072d01bec1f006bd09a81aba07d9c18be00854340449470c7c07cd4e1f9deac18b9069e729d0ca416707fc3bc0ff066a03f81aa0073988c01960675231232001f6406cdc1e6f0709418bb123147b41af107c981aeb6a9170072c41be96f97237251a01ae85d973a043b4025d0c81069f43ec1c67069d41ce3d8eb94a04193c22d001b7307ac47a498cbe4bf58948f41e61 (cond (Nat.blt j 27) 0x4cc01ab92ad5e6364063bc006cf08b162ea462078f01e760a326a2e407f844b14bc92a120192c6f3068f01f3207b88490af96a0422e1449475e5001b3b2c8ad52e9461078ec1e750a226907f81dd43b194e0152d1c9fc192a07cc01cbc19bc41a3a07b80489698021d5101754942b0435e12848698f10ac1001a6806c982cc00f62fa001b3407ef4890e2e243a3f726207ee402a591c10799c186712607ae5bc81afd74ba62a041d38077dcccc007ee81fb12c1e3d0783e723f2b918282507bfc1f2733a5b6072cc4a8b95dac5f04854908326076ad6e819bb00c96470420f1079901864076d9bbc006cbc1d8623d5221ff24af50d41e2f079a41b6107dd8adc1fb46e6068bdd4e50ac107ad03d90881f2a57a063803dc5cbf2a4ca41075ec19296f70ae071d46f860af0ab001b2c181e2c0731fc23a1ff2b407ec418ba87a653a050901d6724183f7652704fe0ba6518055d86f419b416e134064901a2a071c83a1d46013fd07ae5459082817ec0a6001b87dc6ca97549050f58f41ee04340ce9078cc97a654a04d8c1f2f07bcc9f81925001fad0d0ec1acee8ab07c1cf9efec6539043f018f9066a41f2b008c01b3407da41b2e6ec1b3073d1007ca818f406ae0a76a76600d9754043654c601141efc27e0075323050cf63aa568133c22584d973a040281f26ca97439048a41b2d07d881b27 0x5daae3b25e812f3572628074847141ded1684a66ec631062de176e52815fc0feb858046ec1ca9071e41b3d3e1d8eb97a04006dec2824381d270a19c1f2b2ef073f41d41e7f11cb051fb073ac388aa50c01c7156e1e60768c6bcb809acca52841e7b759631a04890588c062d15f0006de4282206dbc1cc1e7d31d0e4cac172900a9625047dc1ce70be42c071b478819bf075fc6acaf01d230074323041e762a426906dc01ffb0087436061cee8ac1ca87329072e1cca4173b075d0372a12015ef076fe10e882c1062a07e85c9505882c11ec001a01e6e0b527c06e801fb52f607fcc907cf119c18a22b368193e069b81f64073c077a851585cdd6e81f2e462008753407f298ca411fa1b000d963405188025d4cc1734065901eaea95c43b047e83acacc006da01ff12382760c1f36461061f0ab47ec5cc2bcff818ac062079b08ecbc09dcd06ec8507bca1e990e812795be060c4691bf05acadc006d981fef588d8180bd11b01e722742392ee36f30b074901c3c06ec0fda1ce98ac100a9643041eee06af89d9490ea019b4090079e0187806b89c8c007fb0fe0fccbac9c9d079f49c41b3d6fa00a9424041ee813c1418a287dca5a041efb56b7e13f8429542a60b0695318ac166506bccabc1ead06ca4c98006cf88b982ec464078f81a3e126079e1bd41ee42e643218025d50c14bd07a841e6d)) (cond (Nat.blt j 29) 0x40081ffa001bb00a0e428352be2a30f74660aa07ba81eb407ac1007ef81fbc07ee81fb4072801c7807d801f2c0c1f03b5d9c1f362a4065e018f4070d81d325fc06b929930cac122c002837381fbc0a807ab81eb20f52bc0a0cc18e20c5c01c34077f01dea1f90a2f41f22081db6067d88ac1ae2060074c16ed6d4006eb428360a707ac43d118cd07edd68c2832081dfb3e02bb070cd6818d828e01f8063849f4ced2cc1ead3e35b85a41755ba0639d6bc1ae15b923b001bac0a0d4ae818e007bd02981eb00f3462301fb65a207ed01fba27c33a4b207ab01eb8079ec1bbe27f334281f7c065d9be41f64241db2205075a9f99ea90f0cb8bf16d01b26060b15b0cececc1ab606ae0dd56e4890de14ca982c107ea41fa5875a63b06a5718ec15ab07ac41ab7001ba80a0c42881ea8201fb619bd41fb02783364ae07ad03bcad81bba33057b77162b4f107dd8ab5cee98a815670779c1b21075c41d69771d8ec97a04ab4006e94507ebc9d41fcccd2ac1ea90a0a81c7b079a84e96c0cd4006e90282d27407e3324aa07a90407ec802a58cc16f04aa2b1062dc1eeb07a9c3a90e41fad57906dac2438071e55d85b18b000a38cdbd6b56bc006e84282a06ddc9c41eccbd29c1ea107a943a10dcabcca42826506d41e2dc974329055d81d2c7312e5074a8286c435076a01ca2071e01f30071d81b68 (cond (Nat.blt j 30) 0x14e906491f901a2007fb800a2a01b81ca3061dd49479c6bc1da10679c28290c8751805e90398fbd3c95063061e028f09754109055071fc2929068b55b8025d4841b75ca2b041a29449e81e6f009651205a8fa99442410ec061a41ff5678480067071f1800a632505e077dc293a078a4018c81c1075e019be0a0801a76075d8186c14283b201af606ad81f41a265ba079801e622a9381870061981e7e943ca2b043b61d6016733650609b63b25281001841801c76679066e81ffc071801860fea6309041e3d00feca5041aba4235683a84d56785af6795ae01e06f941c73062a4f075c419b707fe4283437333c56d1120dc8758041aea067f8025909c12a0064b41e756f301b071c018644f21b44b6062989ac36e54e01075b419b307fd506733bc4bf0087512061f6e5281067e41aed6720bc07f942630070e418395a75a801606ef363b2de810ed851806176e4e81067ddea52f01fb3a643209058ca902c1066f7fb29024106388040f0a3c81fb707ed41fb30096320043298860106ad4fd428b8066bc1c71071bc1c69064c43721c601072880250c8c147e074ac1db987ca64a04192007fa81fe8527069d01cac26e07db190a8c2c11598c18751d2bc8e8029880c1519420a07fb288241067a000a18059d9528cac1069b01f6c235072a0063d061bd2a48d0ea000c1bb200407aa000c1ea9 0x419a425cd57e9cac1eee06b901bea76a4f800c9625041a6f92ca90a0402a480410aa002bc28a5072a81ca800a64350418b7063e5057f5650752f2069bc1b3b06cfc1b635202276322286e8002b428e7069a81ce2062d95f8b084b019c1c0297f474002b01c33073841ce36a9b8ca64a05a9c00a3902a82b01ce11fd0a2801f71065fc1cff063bc025949c10a4cc283a078b80254c9410a0bc1b7d0689c1dbb06306c8c28634e24fa49a9400a38429c7a01a64072f018b014bd55e07e8287d1068c7801e01dba1a5068801da60a1894848069a01b344f9062c83067f8c0a0d9add0062a01b97b002594c010028bf0a5072e818ae5761a11e600a6543046f41a61075076dc19fd0a0fd3f85069941b350a4cc36e5ca010fc52859d52506c10054102040068f419f90a0ec1ab10a3e8b90e9c1a41eb9009643004e85cd8e9d7bc1970b43ca2b04187f7363b2d2810028b60708c1f01daf067cc282b0a1c8de81cb106294ba86f419f50a0dc5e81d7b5c7bc193b068f41b290701853b106300954230654e90ac107f941d61875ca4b040065f46201ea5001d81dc28f8065b01fb8062f01d6e00a642107fb294a41feca509041d3b4e306d9cde8b841b6b066b400730729819f807fc90b41a362e006ad01bb8074ea995082410649c1fb9001c41f740095312041ce5653a42b04af01964074d81a32))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x5eb80073cdcd00073f0bf40073c5ef0016b0ca94380401650ca7438040073d96800073ac372dc601001cf35e6001cf2264001cf10ba740804013d120001ce443b001ce300dcb7604013a0a100297327a00297257f004dc037291c1004d41bc00a490032e90c1004d0032a5101002930331001fe27fd0029681ad001fe000986410400a590029d91c1002973724001fbb00985410400a5809e400a4fcfd800a4f84cc007ef802614c41001fbc00984310400ff00dca250400ff00ca9260400fd00ca9240400f700ca7240400a4c488400a4c04c400a4bd4ec00a4b4029d89c100292b00a76230400a4e9bec007ef80261044100292752e0029367710029253e307ec002590c81001c700e90a48c28bf3e70a2dc02a50cc1069a4cb14a8286f30cd41a210688c03729141076b8653c0a5f0299082010a09c0190808106dc81cbe0a5981cec0ca6208042e0019508c15b42ee071912a81de207f983808901d41b200a1b8bcc19e8003881db700dc64604029908c100dca670403699081002f41bfe070880298814194ca62a041aa200dca65041e6f002e428f30bb074f93fc1e264fa071c03064e1ddc206b89cf01f6a6316610a198007fac1c2d065858a40942a60b05ae81fe5064d40753a62b0588c28616bc2a5064bc00a3b41c3a0b30a3902d42c8ec44843881a2c0a1b828ba0a96b00776af (cond (Nat.blt j 33) 0x41f468cc0a4e428fb0a9e41d79136000190800100a620105929082810a107906ed41b2d074e51840067f1aa82e1b9188829e90b707c982ae907ec9fdc1ca047a072902aa80a4d028e66651e70a4a8371d4601302a7106ad41ae1c75410904ff01f7c07ae81c02aae0770a3e0443e0096312041d31070cc7a01f45882e194a902c1070b01d323ff06eb80067dc5b1afc1b2306c941ce70a3c421eb1a8002d45fc1c2a0a5e0ff41af20029e20b00a685fd04884941b6d00764300429c48c2ae1742a60b044d5fbbf99042410a4801c760a9f8292a0a498292463b1bd0a9a81df0077a81de4067077d0019504c16b90ba621805fdc2aa45ae12c0aa0a3b87901d287fe43442ea60a041afb0621600079d7fc01e466000795cec01e4771006fdeac01e2063d001bf5ff006f819ed006fee32a5681006e41a24006e2e329d681006e01a27006dc1a30006e1bfc01b787ca94a0401b1069c001b077f006c41aa8006c01aab006c418e5006c2d72a4e81006ba172a4e81006b2132a4e810069a1329ce81006981b3d006941b60006901d6f0068c1d7c006881daf006841db6006801ded005fc1df6005f81e23005f41e3c005f01e63005ec1e7a005e81ee1005e41ee4005e01ee5005dc1efc005d81eff005d41f22005d01f25005d018e0005cc18a5001cf876d001cf777f001cf66e3001cf577c001cf4 0x10a3f402995001062e01a6a0be076d002a551810678654a982c16a774b952a04014296a07ca01bbc0a6c01aac065c8316207b06da81d72076891f81966078881de8068c018be00ea6430418350619828e13b077f076bd8c028f7064a5da8007f981daa00642030460029e2060d4d06ff81bea12f0ba141fea00c420304029080410f5c2da40a04006fd01be612b0a1d0ec8293007ae04d42b01a326fa13f16206ea829b04340af0a7fc1eb007cf0407c801aba07698019508410ad0728c9801da967a0a4adc0ca651805eacac5ab0013c13f07ad51a84c81bf106f8c4a028713af0a4b4ff82a81ae700a54330428ec0a8068b9bd82c829fb0a5881bb07741b06786250aa06cf91c81d20103b5952882c100a9535041d601ea07c80012e0a507aa41fb9060e9e981d7b060f000a6d8182913713a06e897070c89078801db806880293e527062fc182520182b060c82901f820a2c81824062900077fc1bad0a38c29ad06eac28bf0a4f4182407ddc1d290087316054941df076e5ff063e215298ac1121e99528100e654405ba00067e9ed9cd5d959b41a36001df952006e9429370f207dc44bc19f9076c42f4287c59a0a38428b70a2ac1d25769064bd7e9cd018f30029ae060844bc4c81b7a0a68029ef43d0bd381f680a237d06889ba870c2aeb136074e01d3a5e04240dc8708051947d41f81b31)) (cond (Nat.blt j 35) 0x100a64310428b10a6a41881f6b0a8942921761064813f01fe71221a5075fdb9c1db90b00a4d46e0192e067dc6faa5d082410a698007fbd3076dc4a0006106ba019ae0a2a02a637b40a5e8a0fa201de407fd028ae0a6981f640a88874b10a2981d7c3b50b81a107f983f83f403b2e1010f506cd50e83b21ce010a6d25d5082410da9968428e857f439521a041c2800d9028af06285e9000a8f5b06b8819a80828a80a6801f3e0a7f02d4282606c981cf6073d01cf80f00ea6f40a4e9ae44981f86cc297e240681ae10ba4308042b3506ed029720a5f81f3c07d802bc183617c06fc0484292430029080c10f1292a028290a08c2af50db92180480a8e44d002e5c9017336b5066a9ec42979101b21642a50b043ac1aa606cd821f01b31b500297907cdc2a829ab0a69c1b3106bd4187a227073d400a90e80bd0bc00ca647041898e01a6f6a62b00a6a429a5875a64b041af8061dc8901cf2001a6506bac3942971073005c42974068e8694c0e4061b0038297307cc41be50a6e45c41f35060ac5c01ab5065ecc0a7bca0c1df1068e41ab90612c296914186f061ac19e16ad1028eb063a818b51a200b973204016e47c17007e9c188ef002c297006ac81978241f2e7a66370718819301c1be40a7901f32060a05b429ec078a01dee068d81ab679dd018f521dc42966fea942904186b0a5b5c881867 (cond (Nat.blt j 36) 0x403a99141064f029206fb062bc29b1077e41921062cc00a8c81c429b606be039c1f78066f81bb606f601df82c30a4b8207fd01e34069f06c94a41de60bd12f064ec28ff6f4062c87981920013a5db41de106a94300906f06bd819bc581df20a0881df63028bc0a6d01b428b60e506ed01f720a8c030a9c53a04fdf881de0081b3a1e91f14bf062a04b028b462d3e306d9028eb0a7903d8197451add6c828f95b04c1c3a0048c5846b8282f076a41c614be00706d06bd019ba501df00a08029b206b0a2d01f700e307fc01a7806be01da8103f030a6c07881b6e6f00a3819cc4ac1aae75b943a05ecd9e1ee419710728dec9f884a02f00083e84801e2e06b06bc819b807fb86b01de0064d41da60a4f01af6069d85481dee07ff828b80a6c01a41f6e0728018fa7f00b50a891ffd9dc19707637b106ab0293e06362a077d81901a240656eb066001e2d06a06bc419b707fb46ac1dbf064d01da506bd41a75441ded07ff428b70a6bc1a02a7d081c7f7ef06a8449dfc018a90a88c29bf762065bdfd1ec1ac800a9f01a41af0066d81fec07690293a06bd029a44060a2d829ae0670a6b029a81e3061c9bc819fc132a94e62b0419ad0a3901cfb00e1019c1aee066d028b40bd1831c1fea06bc86a01d760768829a2076f029a40a4e0193106be86f9d0a582c10fb0a6a478000650bb06bb019b210c 0x42ba6074ec282b1e9079ac1ea50a7c46b018bb0c843180419740608c18bb06ce01b3a06dc8a9dc9418f52a93fb0688c19f50a5a03cc2935063a818eb060dc1e2c063b40759620a0429ee0a41aa072f0025d51c10a7edac019f206e85ffc2e1d4201078a9ffc18ac067fc007cf46fc1aad07995213006cfc698293f0659c1972079a50062d460ae805074dc36144201065a03063f5ff418b5063c01b2c85da94a0418bf063b818fb07ccc007ce830adf41d36079894dc1d34065906f145d8828106595bec1e6d624065b8293b07b942a2d06aa42a690a9942a63101c2507cc4d9c18be0659c1928064d0292c001e60065b41f381ba06aa01ee4282a680a9901c240708829e00c4b028fd062f94805b0321506017b113677577f6b5001ee20a9981c220a7c01ffe1bc078f81937077b8196b07cd86e1d5298ac1144e402e150010ec13a060e4196b064d81a2c541760b053ec1cb3065c028f40a8b41d3fa93e62b043d8007af42a3d06fec29b90a4cc19250a8948f42a6106ff42a3b078e41be7062d818f007fc418fd6ae932a60b0419b00a7d01b7e00412206cc45e020629c1e3706590293107cbc6c41ff71b5069fc29bd072c438018f0062a019610a48818e306bfc18b50638818ef0eb06da44c40078d94ac4c4293007fd86d01a7e07cb8312106cc029bc1770ada41d6e0a2c81de80bf128)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x41938065901b760628c19760db4308041afd078ec192443b952a0428360b50190097545041e7c0668c01d50c81546f42979066b029f9181eff0a99c1f731f506b8c1d6f00762120419af19b987109f83f41936064b4283207ac02a7297a652a041867064a820a9ec19bd064f4196f078d419370b006bdd5f4007ac81c68061c8192d06bd80163063d468dfa45b9e9dbb4007be82a6207db87c01abe079d82bb1075a890a9f82a7a0a9e01c3a141f6616210197c37d066ac32104201063c803215101064ec681f985ade91ba80084fc1f6307bdc60a9ec1c370a8941ead0a9d41c630a9dc1c353c19ba0aeb82a3f06aec1f6b061e01875061e819e8060e9be018602ff061bc007ab050a9d01c62078d01ef60a8f819200a9e81c360a8902a76070d0e066e41f6a077e82a7c0063203042bac2753f00deb01876061cc187806bbc183a08b881862061b41877001aee07bd02a74070c82a7207da028300a9a03e01ce8060f0007bcc2a3b27307aa420a9c41c3f07d9c2baa0758cb1e9079bc296d065d4192206680dd82a67060f419a406490186906bb406c4e41b681af06ad82062f81e6e07d987a01e28065902ba9074f81ce8065e04062fc1b3e06cd9ca418f90649829b006df0b9c29ee0a5b019b2064c800a3a41e316402990c8100707d8d813606d941ab307cec30a7f41822060f04dc1ce5 (cond (Nat.blt j 39) 0x106ea49dc1bf306e849c0b9819641a516e065c400a506c80187f43a652a041b3506cc4c07ebc1a620621a206ec47e091c03aa5541107884ed3e8183a00ea54506a57992c10a4c01925064900061fbfaa54a410a5dd6d8007cd42a7d06be45f01bab0a8dc297c06a841aa7064901978064bc467476e06dc42077a4193c069a8196916506efc6a800a1a0688de499c2a30001af7061d81b2d11a06b0a1bc8b41eaf07e9c1f05e81ba90a8d47c019e73a51380a5e81922064b7fa90ca41975a64b04196506db42a61064e018370a4f418310170680a1b08a81af407ab01fa407917706e982a321ed0a6a819340664419b3066c819bd1ee078f92064dc90c2aae063135074b195819680659105d4828106e8419695fc06ca419303828630e20070663c1eaa066c001d5048107cb42a7507b8c1c7908193e062e418af0688400a1a01df80a69819b907aa019ae07cb02a7406af81af006c9803b194c17b6066e46cc1a77065b99a8193a0649018a1417530a04283e953a60b0400600a68819b50a1901df6077f81aec07af880aec429610a3a819370a9f01872142aa6071d0d064e468019b9130066d81d6e069d036e0860106592e3298a81b8ca53a045cc1db700297e701ae810293d064f029390aee41ea0064a028601fe0669c1e32064ac19b10a7f81f7806d16b06de82a261e1067904a41d20 0x41ba2070c8300a643704aa802af2b5002b30062849b00210c5010b09f2e1042410a3f47a15f01bfd0a5c400a2b81fe607dc81e600c1cb00abc81d683c0210c58100a0b08c1842a01b3407dc01fe406a9418f3069dc18ed077c818f10abd0292c0a4c829a5072c01a331a60609c1cee1c2ae40ab881cac0c87548041ef50dc8548046a1d9c02a4c9410b01bb06afc1e237ea74b921a06dd728ec11e401b07c8040aff41a7f062d81f6a063b418e70a49818f606d901b2e0a4b01821a65e63b041fbd063a8297e0a2956e01e39069c02ae7077ac28418b607674b953a041b47847805b81939069881ab4074e82ac2aa817f01807f07d9c2aaf06cac1efd07eec28a3078cc3102aeb0ab9c2ae50729c1ca5062cc2a75068e018e507bbc1b61062a9a9818bd078e42074ec18b4062bc19660028a2078c830ab917741960b041f650ab941ca3068d81eed6a4071bc1f42ae9068a02aad06ca42ab90728418bd0639c18e173c0709c193e0a9f428790aa01506ca01efa07ee02b41a6b14900ea6570430a4ec29392f997e92c10a9b01bfc061d5fcc00aa1a806edc7f8192d069d8192e06fedc800441fb40699c1d360670780a1f02a469c1bb61fd0a6f819ed060d0c08192c07310192d06ea800a4dc1e3300ea945046ec0381fb1069901d3306c842986901bb31fa064a419e3069c819b9061c8192a)) (cond (Nat.blt j 41) 0x419280648c192e3b3001b780618028a2071c86fc7d569c436a078a05a5fd050180ad903c87c09801bfd060fc50a2ac1ce7073b42b2d26b26a0a2841c7100a9531041fa41ed1bd1f31ee00a9323041bb10788c1e2507185ef8d9c1868070c459818f033d7f10758d458c82815a30140ee1ec23c06fe4183b0ad808b81bfb0aa9c9882b2546b66f1f00a1f44276074d41d271ed26c1f70a6d41e6b4f3065c42a710a0bc1c3f0c18a832e26336006ffcf643a20b055e41e663a16eb7ee332523071c000ec074947d41e692741eb1ea06fe42aa566d0a1ed20acf81cbf070e419ff0a29df8818fc167062b87e000ac8910acf43ac7a41bf8075e018ae2c6102070e019fe061d99f01bb27e12be30ad40402b3c22a0ea1e806fdc8e818a432a008654004cecb280382b3a075d418ab203a07988d81bf3060d48a01bf51f11bf00ca6240429b333b077a9ca81ea43375b0360071e0ae9ef46067e81bf8070d15cdfa1b9c0302b380abf41d73062a460e61e423406fc4183306fcc1fbb0a9bc7ac7946fc8a48add06dcc27aa0709c37bb066c47bc5067e56981a6a0ff06fdc1c337e757233b6e6074a428f7007c5ecc6b01de4066c000e4432a60b0491e123106fb8183006fc1e9c1c247b84b3066b82550c601067d41e27069981bf3070bd6adf8d5b81d217e60070accc3841e2c078d01e3e1e61e71ea (cond (Nat.blt j 42) 0x17b562d237061dc2bad12a228070dc2af10abbc1aa4854ba3b041c72071b829a65c29345be0768a5068c2c15e7001b5ae0da81a7c076b81936061f41e68062901e620688429f306ea07f83b61520107594dbe136e4e810acb98e41929229066ec1e6807ab8006a06ea41837265061c5ebc2b764c19ac06eac2ab7061f019b0073ec1a7e0a3e41bb70aba41879064cc187a6b5061f40382ba60690add52066ac1baa2320ace019b30acd82b3a06ea018362640aad9eb989818705ed0adb448c8841c300abb1ad9eedad0a0b18c02588481064e9ce5886810dc921804193a0dc73180421c186b066ac1f6e06ec81867001d77075d56f4025d48c100c932104031cc8c1061e5bd02af60b0f4293846000181791e94296d079ac79c8801c7b06eed6ac18fd066c029a301f0f91f707099ab1aa82a7206df978de902b7c202c391af064c4025885012a1064c80258c40157d5e00ab887e41c7a071e16d89c4e8d0f0dac2af222072d074d80702b6814197e06df48942b2b072dc2b79066982b2d06dec18637a10f61f40708c29290a08c1d69074f41d2f066889d07fc29bd079bd3ec2a790a0dc18f907bac19ac3ba0c2a6f6a96a7071dc28a71e21f85aa1dd24c8281064b88c96a800addda0ad983065f01b7b2230aca419a4074b47f41e6d0a08419a00759c2927072d42b2f06de4186177f081a6e 0x10ae8c2b7f0adf42b7b067e01d29701c31065a092f00a1d41de7076ec1daf0768419f42e62710a8bc1ee156d0abac28a94fb065ac9a194e882c1182066857f81ea00a3901e00941a20b050654c2814f94f80ca541805bd17a41ce40acb899400710a862157c073941c7f065f0991506882c13b80aae800adcc1bc2af30a606f95fad98c2bb2067a01be70af8cb0aae425ff57a0738c1de10a2ad6ec1db9065e898819ec5e60acac00a513f23d071b0a6f26f00af882bb106e0679d3064fc1be626e0add01d20067bc1be47ea3eb181d380ad88dd8ecc9a03098a01d7e079e1ce01979001ead36b2640a79c1bff075840074d82b600ad92994c8241632a50b041d3e26106ff000a0941cbb0a3ac19e622623c2620b1f12d01ac2abd0063202041e72652a30b057b01972076bd0654828100194a0087545042afc0aee01ec2ba7066f419350ada02b6e0adc01bba7e006ef1ae8eb7a9950e41fa654290595298ac10a6ec28af23406ebd5e01cb5066f82b3d5f106dc41dbd3be6bd3a623b161f6e56813740ed87480654f28ac16bd01d12e22c070fc1caf4e406ab43065a000aec01cc2b7f7019b506ed08f02b62066f42b640ada01bb2061e9ee04b48ac1c3a60b10a26c0c1aa21c193c06fd144a5a654109049f978400ad99627f9950e411c1c02b7c6419b206ec48e42b3f073ac2b610aaf41baf))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x43907060a41d230aee41d6f101a630afc019ae0aecca8d525cc681954a63b041ee323c0758caac00e1149dc2b782be0a4902bae074998e82bb0101826074802b7427a3232a032b0afb4aec1efe7750dc84180429ab26d26f07afdcca982c1662772076f800a7178089f41ee306d909d02b752bb0a4849c4af49dcc80bc42f82bea068802b2b2760728c1a77065ed6e41b36063948d41d230aecc2bad2a7637075bc1af2074e50902b3d07af429a9066b59848dc1dbd074ac1eb1066c9dc4fec1b230ae8c2b7f265075ac1cf90669dca41eb3002982b2a0bd17706ff0182266167a413d09e43636073e81db40097431049fc1b6207bcc00a40bb06fe8182063f062a0e175273072882b2e6f60a490a0afe02be72b5067f82b280a6d98d4dcc3076b81b3306d84186507da02a3222e0a5e0a8c192875ba64a046a42ab7727060b01f6f7250a9b829ab1a800c0b90aef42881bf87fe63d062985cc9c41ca00acb1bd029222029b463400dc946042af700c4321042be3067e41bf827e062f8bcc9e8bd42ac807bb8f94d741920b041b3c3fc072d4ab01e230a1f41a2f743a52b0428b0067ee5d50ca4126e065c422b2209002bf006094196d42c065f000afbc2cb80669821d0c201065fc1b292f2076909d002a480c107b8c1eff52c064dc9eadf298e81002b82bba077067c01bef27706fb5fcc2beb (cond (Nat.blt j 45) 0x4ae09ac1c740affc19700af881c32060e02b70073f019770ada8293e72e0a4f093b42ae14c90406dac23a00ef0628cad83b0300b0afd8adc9a81c7306de022b50779c7001f2207ca19d01d60009073e42b6718ec4aadcac29390afd0ad49a01c2f674060d42aa606f941df10778cca0acc2a7107c856bd9cc2b2d074fc28eb5fe07c9caa83a41d3d062801f250ac8c1cfb0aca5f06406a0670739d9a40202bf32b4267071c01c2e060d01d3a56167207d8820a6f01df007788c9cac82a702225ae0abb02b2c0a3a96941cfa066b01fa406dd401c2bf22b3266071bd5803f994e01074e19c01cf60ad9037280a4d82b6a070b018320afe41b6507d90fecac01de208dc4bd83a0dd8cf07b01b2d1e3073e0ab41c680050afc0ac49901c2b060c42b3906dc9aa41de36663a41ba07de42aa00a6a419390047260afbcac098c1c2a060c02aa106f801bb00afdccb4ef19b01a3d06d8cdbcae018750ace2d3298a8100b74230401a20e80afd02c4c2a72a127b2e507bb4cb4ca81b6e2c182d103fc1e2f743a62b0428e0065909ac1c6426c6617244e22ae725073a81e240ad981a60629065ac1a6d064b0a84acdcc8da9d4a982c15ab07ba41d3366907cf41f3f0a6c41de1003948060a8927b0adf0b8829282782e427e0aed01da20a1b81c62075f82730261074a0da02ba600827a0adecb842927 0x5e4360ada47ec2c2c2ed2a0073f42075ccec448daac8d81f7f0018124240afd829780095431042c2a2eb27e073ec70ad9d7e4b881d3f073b4cd0ca59b01c65064b42c3233707ce5647407adc1a6306bcc18ae0f4875ba4b057d418e001d0afcc50ad957dcb801d3d073acf76f0b2a4025950816690b0bc19a00b09cba09ec1c62064a82ab906fa02be80af981db0066a03066b81c642ea066d41a6c083fcb981f360f14717bb062f90897cc297401b0c1ce90b098b9c9e81c61064a42be70669c2be50085436042ab706f982c2d0afc02b625f42bd074e81dae066b01c622e8069a82a7807481a94186606fd81c01ba75fc06de42972077d19e8b901dc064b0b295998fb8ff42bef0b090b949e01c3f0649c1bf30aad81bf50b0b0c94c88b84af4aec9fc032991010a5b002a500c100a641304dd018a8079c01e72075901f680b3a82b7007b881ee0079981ee40aed839d886010a0cc18bf062916ac98403f9d941065dc1c7e062b03f9d4601069801a6a00e875005ec418b43fa4b375ca63a052e003b614810aee8ff14f0fe818b50788803c2be50afe8aec9b82aac06eec2c220b1e41c7710297507384283b95ba64a041cf20a4a002a550c10b39cbd8ad4abc9ccaa42b310a5848f0dac187f074f42b6b07adc2bb5061f0ef028350acb41a3a079bc1fab075854e59dc1dfd07db40302bf7)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x4ca81aab076f01e340aeb9bf81e386ba4a70c389eb0cfc39c2be2954a32b0430a5dc2c25660001e070b18cc90adc2c6b06a841ca0328076e82af5070901aa9071f818a40aeb1bf01e366b80bc0bd6e2078e01f327f2068cc00770b188c8cad81c7d065941e31067f0cf0607a942c310a3c42c330a3dc1974fa9543905ea9cfc39c2a780e40e800d874205c9435d4c601071c81bf06e6175fb2d681001c82c3d2fe2b1071e01960061f82c280640b2f90d9e91ced700965320551819b35aa0a9ec1c6f72114bec1e2b3e80e4b53ca2b041baf067d41a620e87438041aa606ff61fb25681001b5f77f08cc96882c23542b756272f0075b42c382f92ac071cdae018790aba81c293456ad0a30aa001b02c22501cfa0ae981a4dcc2b746262ef075b02c372f82ab071c8193a6b7061e02ae9070a02c3f0c1a750a2071d0be822f60a446130285ab5ab01b6707e902a41aac074c8006b0aba01bf70b0f82069d019ec0b0d8bdcaa81c71061dc2b7f6ef3dd77d0b08419390709c1e25078a41baa067c019776ac06ee1e8819a40aa841d33002c20482b726242ed075a82c3d066b8508bd0eecee400b0f019ad104b4021d04c10aff900adc1888bac1d68073d886a96a842e3e70096412043001982c312f22a50b0e4ee0ec403b5641a20b041f3e0074102041ebb0d871080400610afdc9073bc2b7b 0x429a632b62e06ad5b801da8076b02bac4bd6e80a5a99f57f83941e2c329075c02f4db438c39000a75853aa3310bf07eec2ba500a843104c941d34078c8e942aee07af0e8c2c713322e50b1e41ef609ad0ca41da6076a9b991b0180188fc41841fa07fd07c8000a550e882c703312e4072ac19730ac881c310b1e02bf707ce51dc2b75063d02c610b0f61d294ec107599bac1dfa3220a68829b4065f41ce6472075d81e7847c133068940482c76078f41eb10b0ec3077e4df40258c9c13f607ce8595fe400a1401e3b07abc2c3d0b1b0cb4b801ca7065bc18ad0abf81c2d0b1d02bb506aa9c941ca9078fccc4cbdb841ab20778c7073a418ba06889195ecc432400a6327045076802c2a06dec1a250095323041a2f065d81ab6078fc197d07ea43f02af007d8c1ca1324734015e44c01ee407d801d64068b82be4754932b04007c0b19cca0aec207391eb82af9070a02c6f06a9419fd07290ca8b078d81eaa0b0e01ca2065a8297a2ff0f5075f01b77068b0197307ce01c3a078f019a0466001ec2c663272ba0728418a7078d42baf6ff078e5aed2a0a0b1b81aa40728ccac1dbd0abe01c2706ab0ca41ea90b0dc19693601038c2a7d7ad6a8081ebf06ac829792fe068803d01d7b0b0941b76068ac197207cdc1c39078ec197f465001e82c653262b90b1b41aa3072881ca00629890abdc1c26) (cond (Nat.blt j 49) 0x159a78c9c1e66079902c34081a2a0afa01920066c81a72627068c02ae8063f41aa306aa01aa901074928c981e6306bdc506fa0406fa41b2301e74d07fe02ca8081efa06fbcde81baa33401d302ca707fdc1bee06cac1db10143476892c571259b0c28aa06d9c1a6b074c8c8c1e600aff82063dc1be5066b81a7a06dc01c290b2801afb3260ab9018f9069bdc881aa400564830718c881e3f0aff41e611b4066f419b3063cc00ca00ba6360400c2cea0050e5071ec010390c8c018db801419e800406ce80102b3f0074829eb0090be77b0090bd00fea65040282bf50093af0090b0e4028fa802c2dc1c6900a072800241cb10080a1a001c28a10060a2b801428e90040a4f000c2a230020b2d800ad0b2802c783392ec072cc18b92ccdc5a1288706ad8507d9c1a680c1dad06698be826ed4ba0609c1ea16e2002b060ad8020a6f02c30077e8ca81dac32f0b1fc1ab506695b3a9111f82c680b1dcce0bac1cb433c077b81cb2062e02be07300aca41c38075a81ea607be02ba64a413b068b400ab0da0aca01c370b1d8cdcba82c7e141ab4072cccec1abc24598cd5280ea01cb1062dc2c2b0096326056952dccb5ba81dae002a47333602c743352e80b1f0306ac81cb1339077ac1fa16f30ac981c3506ae81fa300874320458d1f4e9c2af03ad3a93ab3a5072b81976062d01c646b612e079d029ac 0x10020c1e81eb50032c1bb80030756c1a760030710a1b000c19094fa003281ab30020614e6002073077c80082c6b00207307ca80094069a800dd341a63003101a750023ab003100081b4e070ec00680642c1bb606cdc286106ce8006b06954c066070e420b1d819a107a881af40699c006318c06820b065502069e81a320a2e419a41050b2942ca3069943801a6606ca4006214b064781853069e41a310a2e019a319509d82c106c9c2c3d0019c194206fb01a7b063cc06160620ae8c19bf06ed4286706dfc01466818c1817b41a3006987a9908241063c01e7d0b5f02c7d068d401018c1f200041800c2bb40020b2ac044b54c35c))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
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
