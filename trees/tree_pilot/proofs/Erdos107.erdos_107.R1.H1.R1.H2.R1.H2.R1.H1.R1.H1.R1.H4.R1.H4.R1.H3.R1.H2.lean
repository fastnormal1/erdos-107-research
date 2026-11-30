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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10038802e61c410038002a61c4100000017c100edc63040000009f0403b6d94100900ecb650402803b2594100800dc9650400fe00db9650400fc0e000cb96504008a003e42f4032e58c1003dc49c02ea59c100700db8650401402ea188101100c98610403c3bc02e6184100d00a9861040343ac02e5d84100b00a97650402402a5d841003a002a1d8c10039802a1d841003901d40261d941003881cc0261d8c100284032e5541003ac02ea55c101400a985204006b00987570400690098755040067009875304007500cb94704007300cb9450400bd00ba9450400bb00ba9430401002a611810000000fc100a9842040600261d1c10160098745040500261d0c1001f802e591c1001f002e59141001f4021d914101900765460405c01d951010150076542040180261cdc10040098735040000001f040261ccc1001ac02e58dc1001a402e58d410019c02e58cc1001a0021d8d410040076536040000002f0401d94d0100000023c100cb9250406c02e5894101900b962304068021d88c1018008761304020025084010060074210040100190848100000033c100642100406c024c840101900732100405c018c84010150053212040000006f0402e580c100000003c1008760304028018c4041008004310304014018840c1003006210104000000bf044003210204000000ef04000037c1 (cond (Nat.blt j 2) 0x1009cfb1884241009c45a72d884241009bfb1484241009b72d484241009af99484241006dc3b6a6201006d42a615201007e429d94e01006c42a610e01007d41d950e01007cc1d950601007c41d94c601007bc1d9486010088436d08601007fc36908601007f42e908601007ec2e508601007e42a508601007dc2e108601007d42a108601007cc2dd08601007c429d08601007bc25d08601007b421d08601007ac25908601007a4219086010079c1d908601007942d5086010078c295086010078425508601006fc21508601006f41d508601007dc368c8601007d42e8c8601007cc2a4c8601007c42e0c8601007bc2a0c8601007b42dcc8601007ac29cc8601007a421cc86010079c2d8c860100794258c86010078c218c8601007841d8c8601006fc2d4c8601006f4294c8601006ec254c8601006e4214c8601006dc1d4c8601006d4194c8601006cc2d0c8601006c4290c8601006bc250c8601006b4210c8601006ac1d0c8601006a4190c86010069c150c8601004d41d948201001b403fb6d41001ac03b6e9c1001a403b6e9410019c03b6e541004b803b2e541004b00372e441005d803aea441005d0036ea541005c8498032ea441002ec03ea6101002e4036a6101002dc036a6001003f8032e5dc1003f0032e5d41003e8032e5cc10059002ea5dc10058802ea5d410058002ea5cc1 0x72e59064100de4caa61d90641009b3b7188641009abfb718241009affb6d8241009e09a7b6e98241009d3fb25824100da8997b6e5824100da0cb3f2e5824100d98cabb2e5824100dd32ea58241009d08f7b6e1824100a88c932e5d824100d876a1d824100cfeea1d8241008d7b6e14241008c3b7194241008c7b6d9424100cd0be32e59424100d8aea59424100cc0bd32e59024100cb8bcb2e58c24100893fb70824100897fb6c824100883b718824100887b6d8824100c90ba32e588241007ebb714824100b932e5482410088f2d948241007d3b7108241007d7b6d0824100af32e50824100c9aea508241007e72d90824100adb2e4c8241007d72d8c824100bb8acb2e584241007c72d90424100be078bb70c424100bd8ab32e4c424100bd32dcc424100bcae9cc424100bc325cc424100bb89d261cc424100bb3f98c424100babf18c424100ba3b18c424100b986f72d8c424100b93b14c424100b8b2d4c424100b83d94c424100afb994c424100af3194c424100aebf10c424100ae3710c424100adb2d0c424100ad3690c424100acae90c424100ac2dd0c424100abbd90c424100ab3990c424100aab590c424100aa3190c424100a9b150c424100a92d50c424100a89950c4241009fffb084241009f45afb6c84241009ec8cb2e484241009e7f9884241009dfb5884241009d7f1884241)) (cond (Nat.blt j 4) 0x4046eecb94390404b8cba943904046acb97439040438e9874390404a2466cb964390404a34349876439040462cb954390404309875439040372fedc629040373fedb62904037efec9629040474feb962904047236dedb9629040470434fcb962904046e432ecb962904047ccba962904037c365edb86290403aa42ccb97629040469cb87629040467ba8762904033afedc52904033bedb7529040422cb9752904046cba97529040332edc6529040333edb652904033becb652904033ecba65290404323f6cb96529040460ba96529040329fedb429040324edc9429040325edb94290403ecfcb94290403eaecb9429040434cba94290403e6cb97429040430ba974290402f6edc64290402f7edb64290402fffcb64290402fdecb64290403f63bacb96429040424ba964290403f53a698764290403b4cb954290402f3cb654290402e4fedc3290402e5fedb3290402e0edc93290402e1edb93290403a8ecb93290403f2cba93290402bbedb73290403a2cb973290403ecba973290402b2edc63290402b3edb63290402bbfcb63290402b9ecb63290402bccba63290403b0374cb963290403b13629876329040370cb953290403baba953290402adcb6532904027eedc4329040368cb943290403b2ba9432904033498743290402a3cb6432904037c277edb96190402ac275edb861904037833c (cond (Nat.blt j 5) 0x54c5882c1017810c5882c1016f90c5842c1016f0c5908281016e90c5482c1016e0c5508281016a128ffb6e5a41016995abfb2e5a41016915a11f3b72e5a4101187fb2a5a41016c11efb6ea5a41016bbf2ea5a41016b3b2ea5a41012b11d7fb6e1a41011cfb6ea1a41012b11c7fb6dda41011b3b729da41011b7b6e9da41012cbfb25da41012c119bb725da41012b919fb6e5da41012b14bbf2e5da41012a94b3b2e5da41012a3b6a5da41012995d32ea5da4101597fb21da410158d0e3b721da41015850e7b6e1da41014ffb2e1da41014f7b6a1da41014ef6ea1da41014e72ea1da41014dd3a3fa61da41014d539bb661da41014cd393b261da41014c53893cb2e61da410109fb6ea164101097fb6d9641014a108fb6e59641014993abb2e59641014d32ea59641010d0ff7b6e19641014c0fefb6ea524100fe7b6ea124101090fd3b7259241013e8fd7b6e59241013e12f3b2e592410149b2ea59241010d92e32e5d9241013d72e1d9241013ceea1d9241013b92cb2e595241013f2ea59524100f97b6ea0e4100f8fb6e9ce4101398f87b6e58e41013912a3f2e58e410138929bb2e58e41013c32ea58e4100fc0ee7b6e18e4100ff92832e5d8e4100ff13aaea5d8e41012ef2e1d8e41012e6ea1d8e41013932ea54e41011db2e5d4e4101382ea5d4e41012b91cb2e594e4100e9fb6e50e41 0x406faa94b62b0406f8a96b52b0406f6a94b52b0406f4a96b42b0406f2a96b32b040674875962b040672874962b040670873962b04066e873952b04066c874932b040677437652a040678b95c31b040676b94c31b0406b0674b96c21b0406bea96b21b0406a187a421a04067f85a421a04067d53a421a0406b754a321a040638875961b040636874961b040634874921b040632879641a040630879631a04062e879531a04062c879431a04062a879621a040628879521a040667626879421a040665859421a040663759421a040661839421a04063f739421a04063d539421a0406775fa879321a040675759321a040673849321a040671749321a04066f549321a040631538421a04062f537421a040669547321a04062b536421a040665546321a0406325f6b96c20b040535b65c20b04063c631c20b04063a31b420a04063831a850a04063631a750a04063431a720a04063231a520a04063031a420a0405b4875960b0405b2872960b04062a831960b040628731960b040626531960b040624431960b040621721960b040620319620a0405fe319420a0405fc431860b0405fa318750a0405f8318620a0405f6318520a0405f4318420a0405f2531760b0405f0431760b0405a1417650a04057f5ec317650a0405ea317620a0405e8317520a0405e6317420a0405e4431650b0405e2))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1009f61f72d68101ff9f8ae5b2d6c100182cba9c65b0407beb97c65b0407ac987c65b0400609aa5ed96c101bbf6eb992c101bb76e7992c101ed32e7992c101ba76e3992c101b9f6df992c101dfa61f992c101b8f6fb2128101b876fa6128100986a372d28101f89e9ae5b2d2c101fc2ea7192c101e8ae5f192c101dc261f192c101dfae57192c101fa2ea7152c1019d6a71d528101de2e7195281019c6a719528101f82a5ed92c101efaa56d92c1009fe96e6128101eeaa6e5d28101ee2a6dd528101cea1d6592c101ce21e595281019f76e398ec101e8e1db70ec101ebaea718ec101d82e5f18ec101cba61f18ec101cf2e5718ec1019eed9718ec101ce2e5318ec101e8aea710ec101cd2e5710ec101ccae7190e8101dbe1dae4ec101deaa5ed8ec101de2a56d8ec101ddaa52d8ec101dd2a5ad0ec101dcaa6dd0e8101dc2a6d90e8101d861da90ec101bc21d658ec101bba1d258ec101cedbb21da50ec101baa1d650ec101ba21e5d4e8101b9a1e594e8101b921e590e8101b8a1e550e8101cb2e5bb0ac101cb61db70ac101bb2e5f18ac101796a5f18ac101ae261f18ac101b9ae5718ac101b92e5318ac101b8ae4f18ac101bf1b82e5b14ac101afae5314ac1016dea5314ac101aeae4f14ac101bd1ae2e5b10ac101adae4f10ac101ad2e530cac101acae4f0cac1017c6d8f0cac1 (cond (Nat.blt j 8) 0x100dc4f9d351ea4f8c6143f72620100fdc940490fd98480403e336d20f0fdba8804ee83f6e9e010fdba3804d42873a47c5a47ee3a0534ba7c63b05ccc8c6eb25ce8140bc80060b0ef4d9c3f72ea013b42093f06f44247365a0009760304607352f4eb984c63b044b2ea3192c10a87438042a10c6013230018233603b600fdcb4043f6e62013fc72e4700098623041c4dd55dc3ee5ca010fb973804bacb942a1c86010a87318046e458d9dd48c99c2a188601a8fdc6a043ea1c6010018e87b3dbaec9b0407b1dbae98b0407afdbec98a0403a5daeb98a0407abdbec97a04032ba8dcb7a0407b6dbafe6b0407b2dc9fe6b040062a36e7f9ac101ee36e3f9ac10018a7a87fe6b04077dedbfc6b04006283ae7f1ac100187edb9fc6b040062b2ea7f1ac100187dd87fc6b040061ee1ffb1a81001876b9fdc6a040061d1dbf6e7b5ac101df1db76ebb1ac100187076bdb9ec6b040061faea7b1ac101df9d9f6e3b1ac101e81d976dfb1ac101eab65fb1ac101ea2e5fb1ac101e9aa5fb1ac1001865d87ec6b0400618ea1fb1ac101e8365fadac101dfaa5f71ac100183da87dc6b04077aa97db6b040060e6a1f6dac10018347f8b9ca86a04072ddb6ec5b040060c2e5bb16c101c9b72b996c101c9f6eb996c101c976e7996c101fb32e7996c101c876e3996c101bff6df996c101eda61f996c1 0x106037db7ca53a04a1643003ed463581f42e51841f91c5db42bc2c03f53fcfc41a5c9c1a91a42a595201060891d92a98981b0b0ba8738042ea1d2010ba8758043f6a1e01063f0ac08c818b72301e63707b07f27e67a40ba8318041a81d5800a853404dd02950c601da8e65b079950ca4100f890e01c8b061cc18a33f40ae4360733f83e67f80a40a546c4a04f40fdcb88050ae1ea592810fda84805dae12a58a8184a963a05d2a58a8173e7e40ba743806e325d281743962b040061ecee10b81a02910b01a50f1ce01e81ec3a13a8ef146f2550d165f20098603051d41c83f72d601311c10b9088291df0b062e003261001723b5c984a06eb2612816c3f7212013687660ba431804fd552a58a8143a962a05ec6d3260e81b4c873a04e2755972f96196f71f512f7ab6a16dc00eb10881871710c9cc0fe01e1081d3e206e06f5e60684be0673ec0fdcb480610a582c1142a5cc601b4c973a04dd1ea89ba10e58ac10660673690018693a63fc59181db01d0ec8fc8ff90b01c8fe9742a7260680690b64b83aa0a9621805aff25358ac14200a965380518402618cc15bc0fdcb780418b332be983209041a09a02dcc8201b7c943a04cb1ee98432904150c820107432080552a18e8147a0a874180505cc82810a5410804b8c021d50010a8754804026151011bc0f6772668853962b042a14c601)) (cond (Nat.blt j 10) 0x40008754505d0875318051d005fb0db9758043725d601dbfec9a07b25d0a4100183043b1950a41b87c65b040471065ec18230064321040258c9415fd7fb064b8192a0a96208043a802a58d010680a96438042c419fa060b9fb1c89c0874318042e1d0e010f87438042a5d0e010ae4364ae17447a6b87a607d87a965a04bb4bae5d318ac177608754380487c19fb2e9da4185a961a041983fb2e2010db851805feee325d681754962b04043e4ac459f1298fb1d0a582c10dcb82804372e0e0100b943006a2e50e8100b983004372d0e017fd3bf00b8321043ea0c60113576dcb4e62b072cf98ac13ab0dcb318040063d90c42b5dc428c025d88c1063bcbf81e168819473f2251f802ea1cc10fecba8051a91daa2e5d2810dcb848043b210ed8ac10018ef0e666e6640db97480404280dcba880402a59101063842a50c6010750fa431806eb25d28100ba7440403e9d101433a7fec6a0436ea160173d85a964a0650f18ac10854318043fb252016550dd8ac1c97e65b042a5d520100fdd1b418bc0b906d0ba6315294b54a10b30a73fb060062a018b84292c84271d887a963a05e89f89b73a962a05b00ca74406d329ce813b50ca431805fd019003f14671403f72901642802f11902851d1dc02c82cc481488fd01b1ca81b51b0547a4ae62a07018720ae08e88e07b9ee1fe9fb9eb01cd4ea58a81 (cond (Nat.blt j 11) 0x40372dd812210da731804371cc60116b00da974076a7f9ac1dafec7a04183ec73e62b040067a54903d476f4762009754105d52d8ec10e40dcb758041d8a3cb541960b04b0019e44ff1290f0007632005bbaa12d8ec173b1b90a974180402e5d0810dc974804372dd2011f3ecb73290612dcc6810a84108045009754505505d82c10690a854180400fb007541205054c8281fe65329041c32df996c184b753a0404ec061e12581f13c133ba1340e34ae00a97420480fa97480436e9d2010e5a9fec6a0402ea1c416e70d48d3bd4bc3842f02ec02e610011a61600019aa2c02a5d1010b50b70a35321790dba8480439402a6100185a974a044ec3982e10c6010e71270e9142e01ac6f3b25d4a41ec97329043984dbf99482414a701a889998884d1f4a600192f4fb4f70ae0030730b97438053e53d42b004b80619001d0c84137f0087430041b53f036e10e0106d1e106b065639637009742504e009732104c6fb5210a66f15314fb67363146107740372e160107585b943a057fc019484c1062b2a1ed96c10875218045102a5d4e01a8b975a051b04ec0310002cc199d4a582c14a1012a018340097423053b52ac2844f036ea0e010a86e65264ae62666800a9830050cc1a5d2594a8106342c85a943a0436e0c601061fae3250e815f925d4e58ac11447f0b8c654a051dfb194824101eb4a 0x123e23cbac985a046d81d819b307901891fc01b3300db98405f9d5b4187f1210a87538054c0cb94a36ffa62810dba31807a5fd96c1bae973a0400ed5c1aa4221066c419b5673cb87439057b8197a00a8744045e003fb2d011360065327057c5dd43faea2011e62b85a62371a4854a63b04235d9c066c065d04c8192c0e6065b05061a9da9c0689047421504201753ac2986a018c1859c7b25d4e41176129019a41971065a6e1f18ec1766068801866604b8388894284491d060782b4706b0170b30dba75805d298c68100a975205d5298ec151b642a32e1d4e41065015e42a81979065ec197d0668c2edb1680fecb78044cd789ed1b919c08a42c8036ea10184a653a042c612a5ce810db8748053e9d2036e1060106384a731a0418accba732906dcf18ac100dba740436dcc601001a2e0097323044e41ac3e90c2e1318ec1b84c93b04183072200653130441421d04201749631a044ec1a83b829800eb0ec0ed0a501d5258ec1101d4c8201070008753504d03b194ca410bd0eb0e3001a2053b42312c78284197577956372b6356a90dcba4804372e96011330aba4b653a0692e1ce81a4b973a06952d8ec1655f52fc1e1cca582c1063a84a428c1be152d8ec155013c0875418044743ea106010da8418041848c08981882c418c190052f5370dcba78041d2125886815c186d6f15a9ced8ac1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x11fb3a6ecb532904181f063ee92d4c6812af00da7440436904201019e42d01dc6e8186506ea179418c590819ba419f573d06dc02c47d59fdb85cd4ceda9419419af677068f46b87d8706a101a270edba4c63b051d13abb18c82412aa2ab56d2ad4693ad067fc398016a438652a0489939caacb9d38cead7a468805fe730068b08e89e0fd83983f6e960126b1a8671019c97f1c1b30ad060f81ba15be13d0aa1ee06513473606da41c19e1cb8183600dba440436e90e010e12036d0c6011a466d0c60075432041a263000658e12594e814681b36caf83fb2d20162b57f26e019a850a50680fdba48045f999cbc4284795c12b6b906795c94183513949bfe6320905cca182c15019bb017c02dc3fae920100ecba3041ac02671f423523f482d50c6015f4622b5c974a043fb2d601007cc3ec192f062f7994c82412e20a752180401d4c4012e9f7256812adec95329052b21254c68126c0ee018e17881cc1c06d0b0fa6a8066d002e1d10100ba84305467e0b8741804494af45a98cc74a7066a49a2e9f98ec10e9062921258c6810dc9848041a607a62740a30a4bae984a0696e1d28126452626642233c066e03b00069f98bd6e41a8adc19c6ac02a1d0810f07e206c9cc7f2068b86a4a8152a1ce8100763100558036e95201061ee96e5ce8100e65350419abba7e65b04cc050b8531804021d4dc1 (cond (Nat.blt j 14) 0x10fa87580436a1d601149dee9f192c1066b5d363a8fec6a0402a1910101a801a6a062fbb2e1ce411ee0fb2d0ca4106dcd0f8433e62c019f418bb0699c5cb7e64b050c05f29ee50e8175b431a058a00065ff990c824185b431a0545cc82810a851080406740dba87805906dd4bb54e419fb0dcb878046e01b7e068b89ec1a240054321041b3e7ff2ff854962b0505384e4068e8a2436e1c6011bb0db8538055f0032e1541066aee1318ac1b54c62b0419ef32913e23ea7b543a05ba32e3996c14692a701af99a3b190ca410688c2edb8d19c7d4413a325ba8c65b04c982a150e01065d40a7b843a0473f93e1065a4a841d50c6010019e932900a87320436e1ce0162562b0dba7380418aea7b854a050f4eef9950824101ac49943b01ec7c82bc3a4187d7756bd061d5db48b41f01be006ea02917f45cc5f0181e64800a7431041a3e06890ad1c261543862b054841f8a9cb9419a332133322c4fd623852960b045f0ed8ee90ee14a81cbe984a0432d0c60101aa88f98d0395be81a260a86b06f276600b8742044ec1d43f52953ec19fd067ec61b957f00a87540458215258ec10dc9858041ab432a7fa2e80f8223077cb7e63b04ae5e2b801a918b819f86f4068802b03fb262010760a16eb73f060d4d94ae0ae402dd5001065d94b13c11d0372d5201068a4029d4d010ef2b8ba7c65b0692e14e81 0x1daec74a0406bc00a431204acd0e9d4a8101badca402a4c481bac653a046b80736006432507fb190a410064323041d41939070dc1bc8c54a4021d4d01064d801d50c41525070cc18330a837200a8733061e950e813297330619c196f7313e74f3ba5c64b04ea06d61ea50e810dba518046d5ae90ca582c100a95120551a1f6e8e81581a956d468c8281519620a06e8f18ac118050361d420106bd8eca4a05d65882813bfb188241a43c62b0406dc95c8c1b79435433235fb19281b87c64b061f71928175dc64a04a0fed75807b7f2e2810018fe00c6433041a2169b703610c60119d690c6815a1f6e9281d8eba4a043b61d60101800875120421d4420187db94a0761fb12c15818ed0ed851804fb8ba1c76176a4e810da95180418ac519320a0406e8232069d14f018ee7cca5bb05d836e1d601008754604021d51012e700dba8204af81a72275069b01aae00ba74504dec186e9f10ec1cba7549054cba432907fb18ca41067a7f190ca41c64320907fb10ca413f085a431a0460d8751804369d460187db64a0769fb12c13b91c0220069812a81843614420185db94a06176d9281062cced4abdd650c6810feda88076a7b12c10da975804006dc41b736ae522062d01a36009764304029d91010098643045a87b64b04baca91ac0800fecb60418c4a2e9fb1ac1001a2d068bc2a1d4601075)) (cond (Nat.blt j 16) 0x143b003b6152014c18bd4a176d8e813d0fea36d968101eb90a01a2e843952b041cf606b8c025484c106c8818fe1b777c06388dfc18ba062f818e03a6432e10ca41b85c63b06e17086c123b00db842050dc3614c6010085410047916c836e55201a8db95a06553086c10eda8480763b25681edfcbaa043fb6120101fd1df81c61378ba84329041c78379065f4994a0084323041c7e2b70db9848055cccc48b0dc019b5062b5ecd2bc1b313b7669062e5f8d0fc1bef12b3a216336e3a40db85480562fb329321438752a04bc430797337692f8b8c653a040b83c62b06e1718ac12f473101fa9dd07a018ae7f67ba4ac06eb019ae062981ce11767e63ee071d81b202be63c20522213a1cd9803fb194123b1ba3af37a13b1743ff06af43b26120163600fec9505cedf844e8ad54bd3bc5e44ec0774bad984a04f84efc07e41e2066a1ed018a03e8071c01afa2b86360b8731805bdc18a7072e9cd5e941be1071b4a8d2947ec4cca95eec1b610f18ac1ba7c62b0431e26e945bc50ea1ca8102eb21ce814217aa77e5241ad1705e843b872a04076a1ed7f406bd130e406bb98b0bf18d3fb194a413ad060a41b350a73fd06cbd5ac19a57a52712aa06c84fc4029d500133c0f47b21b07602e50a10b42eb30191d0f18ac1ba5c62b0471b932eb1d4e81701a3306bfc0290c8c1ec7f65b0403690d01 (cond (Nat.blt j 17) 0x106ef4f801a23641bce07006f951ac1c46fc1d01a334bb07b6770689c1cc1c80065801aae7f67b8065a836e5ce0100182c072990990065b15d81bb87f40630ab3760adba87329042b5156d00182a072d418a0072c82b610e582c14a3064fcff01937064ec36e61601064f01aa8681d73710882b01d23424068a01d3006ed8ee41d2e2fb2f00b516a065666150ca4100a8545041d50c20146100543020588a9d6d92c1a5db94a043694c20113b44a603b6a16010da8518045f0282165cc68100a874506a1ed8ec107e6243b20d8731804fcf63b25e81c9743290400728155c3fb696010eda758041922064817564a7db63a05706efc19f94bd87dc63a072e1cca410ed8748043e807b977b064b48f80071ec1c787f007306446a074e41b2606506d9819621fb06498f8cfa81d01ceb3ec067c01cf806df8e844c97f8d00c96230403b1894106c801a6e7be063f01920064881d39c984329041e802150c810737c46e13718e8100da8420418f4180071c460f11436a152012b9a85b63b048941857cc19c18e55318ec1001c6d00cb633041cbf3e00679036e50601073ac1b71374066df6bb262810feda78069f6e52810a743180419e31d7adba7db95a0429d4c6016250cd98a9754329051a00063dc43e200975400401f72e41418f5974b63b0505d8828100974120403ada8db97a05d254c681 0x418e421f803c53a01aee0e2076dc1ba40e306f9019e0279060f819a4461065f019a0067066882891a03c81d6946a069b81d7606ff0ffc1a623610fb103b4cfc7ad600da872043b8ac59ad9b43fb61e0106ce08ac8f1807d0a568298398006bac183b065f4197f076d81d66467069ac1d7306fe4ff01a3f072c42a90065dc1ae3287a96dc2b04ed02b02a58c601069b41b352fa081e05c419a7077060c54c400db894c01830001867062f43a93841ae70bb076c01b7d0bc06ef419b9272060dc197d43a065d41979060065ec1db207b4610eb0758918c1a67075bc1bf53f8068ecce83d1e701cbf694bd2fcd0a6301973290fc63b10c2a41a6b2f84ef07532516f06ccc1da1f6d8e810018bb781d60461069941d6d06fccfd81a39075ac02a1d0010a566406f1002a1d4810610b56ab222493c81c6123316b0ea140062e1b075a81bf03f3068d81d6806fb81bea6620a300b6545041b02cc02a1d401793bdaa07fcf070f88c05a039f2e14ca41001a2400b974504e9c1be7001f0e07d068881be43a600183b074d90dc1a3b0758c1be93ec068bd0d41c82e836a1020132b1b70da8748042ea1258c28127c841960b058d58dc2e41dbf06c8c1d5042011f5c654329041aeb854961b0763b1968106c0ad06d001bee1f14be1e2222068b82882921f6d96814e00ed871804285ce01afc00ee01d37))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1074ec1c63068f48ac1aef1b942400b98520492734b96b2a85b64b043aa1d60122f22d22c233a8ecb4a044fff990ca4166287b943a046948e88ec8e616588681b43c62b041beb0019286ac066f854ea87b954a058940064d01968066f07903f6e1e016f16a75a50729c9a0eed50e58ac1622a7b954a0404491418f4081ae0066e0183052056e076a1db81c323f00018fb4042c3ec18f313212b4ff06c9431bf00b8745041c303ee067882c8186c56c0018f91294fd06c8ce066ec3dc1dec06ee43e01bf9067d548418734b807c089181db5101aa3076ac1c31434069dc4c1bada841ca126227306f12a23e065532005076d0306a881daa070c10cc1a76342066e819b44e607388f800063dc4076cc02610c4106a884b4036e60014f93be1303bd009062f8cb833bc00ba844041cbd062853b419af4ef0018f2129076c88f87062f13d018ea00cba85043c419b90fdb84804036e110106184a841af94f30ff06acc18b15ad43b972a04182853fb87c62b045dc1af3422073ec18eb2bc0018764700fa075c51c81a760f94f006bd819a80b410025d0dc10690e0066c42fc183d3a0849731a040061cc3d93b419a94660668419a50669c1af346d0f7075b91bc1a73075ec1c2142400dcba404372a1201511a44075066c41982f909c18391b30a20f0079a87c63b046f43c41d83fb6160107600186e (cond (Nat.blt j 20) 0x10097435053b13c934e9063f124fa5214384ff4fd001d7d066841ca5069fc192f068a41c96dd7093ac9b94fd2b40076ec18f606680d6f4068a139d3f40150c48147c075ec1ca3069f42550c6016ea5304f951f6282ae064b01d68063c01b2e4ee6b81e74f01ea2018f8063f0e893d87a48b90d07ad4f12a84d87e09c92cc36e9ca0137a1be063d4df29d7192c1072f83e11cf63b29e8100a7321047f4214c82010a123085dba3a047e87a48807b87a00076c01db2067fd2f844f44f2341a16b4197726326d076b81d734a053f52e4f006dad4f528d3bdd0ed8ac100ba7460418fd0018ea281922074f95897f81966067f01956a81ca62a94f327a0631c1cb617e739652a05e47f3fe5311a53ff4bd4e310347c53b1e9539973c62b0539805fb067e418eb1a23ff2bf0002a1d4c147f2bd063a4ff40063901d6a066881cb406ac17e019607360e9008743604ea12f61ea5528166a00193d065ac19f371684cf56a5b8454f90ba8718049b9af9fc818e427f068e94c994fe00b9540054bd8dc02e95181001da0062f539c193972f067bde941967217c49dd857d3396a500a8746048c88f0ff418e857a3af1936725ac00dba8104c2641695b52682aca8dc94a05ae3b250ca412a8234859431a0498c9900075e818b7064b52577065842590c6015ea2705743a9067a1df8fdccc802e1d04177b 0x4ba5388036e5d0106aa81bb847017d5b64f2064a0032e9d410db7548052f72dd4ca41001e3c06d801b34006431005dfc3ac1d2706c9c0066a01932353075c89bcb814b0e982b41a6a067801938066c95e81f53a0706ce1cc8b4bb28bc5f79cc1ca12e49b12cc1d2e0c1cfe189ac031951413b82eb2336672a93b000193052a065c0b069a15e175a8066f81ec1b364e6441d7026d7f83e913606bc898c9e41b3052c009431205bcc36a4c6012e8271398c09f800668c192d3864b65270699419bb075b4aec85754e3066b5cb452ec72b652d12b81d293a126707806ccda7230d743180419342690a7073e0994ecc22e61f72304eb003fb1960122c002883d41a1ac40064a148819680c1a605703d68019a84be728066d89075a0ad828c02ea5c0106bb41cf3260077e1c95ac4b983cc00649948019661c1d66528263072c12fc36a5d2014fd46546f7f3069854a81aeb069dd4b15f54b91a819f7069adabc01d4c481063b83c01bfa06eabf19482415380db6538076a7b1ac1623271001de5064801ed7811841b3a06ca01a32064e018fc6344f1075d0a187062a818e806088936037c43543d4f4065988813f13e8036ea00152326f115c55bc3690c6014fcdaec94a041931001de1063f019780775bc06c906007431005ff4ddc01d0c4817e862e068b10bc6d81b34062901932075b9d2a5ce81)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x15a506ea41a1b3202bc3ce06af43d8eb94a05213d0ab2292e900c060bc1ab7081af96fb073f41ce900b06af01c261216660730a75a15a206e981941b43c41bac60bf4c8de90d9402150cc100a8544041d3253506de1fb01da200a9654056e18857845bc1973ba8e65b04cf42a54c60100feba4055cc1b780fea878041aad1fba8ec95a072550ca41001a43dd8f01f55dd5e01b7c6c18c39c1ba238bccbe5de8ced6d43b6a1e010da871804d3a200a9642057d57ac3c81f07d403699101daeb94a0440eb7f9daecb4a0418a6067d1bc82a594a01072ec0072c81cb000c6213076bfb1a81676072936bfad281b43ec2b040078c81c1c56a56b06dbc036e510137600db942043a18b4c2e32ed078b81e285148cfa4183b06ab41abf5a2296d57a56fd59402e5d00100d9740041b819a500da7460440fda85806a16dd2c156d56f1345716f2036bf2d281da7fc6b042e41ca1002fd890f813e8183206ad93f9788b066c81aa426f00d8744050073c53d01b370fb070bc1914f94fc1b63a8db94a041dfd07ab41be2069e01a76064c8192a5354e95ba069c1d6a58e81124539285a45a025685665642ae1620f31e2001cfc2c369d52012ef2f6bb25e812ae069abb7f2de8175db63a043b5d520100193a6c1d7a5342e853c5491c1ce857b53d4eb073993c01cf453f06cb81abc060a1689d2a58e81 0x52c92c40069a46381b2706ca41a81b2b071cc2e83d07b1f16e75b941809d01f7b690ca4174036a51017c1bf113a063f47cc1e01b3106a9419b91c1bf713f368daeb64a041daa5f5075f1698e817dd4e818be00a743305fac184190fac19bf5610605760bb001a64241b2206506c981c6e0b50ef1e7685a582f92191c1bee5ea0d94318044d818f900da945047b81cc1d3406cb01aa026d066d01d90c601641bf1d9eb64a044e0d841da45ef075d9680de97c54d018b8009743305f95b79f8c19b953b078d55c02d40079cc19e8068f858cbcc036a11c10feb98805d06bf92e4186e071987e01f315270ad7839c1eee07bb1f075d15dc1bba3c1d2e3361e706c0eda408043b69060100da96306a5b6cac117906bb81b2406bb04c01b22339fed9629041c3b070e5cb6a5b716c15e5066a15da906c82c16375e6ba74329051ec684029d00815b500db97205d2594281391e403b65d01064b819aa064c02814b1585d7718e81001a2e066e04cc0210c4810da831804d06bb92a41aea06bb01c3607d0b700db982059d7b6a58a412350fed988045945a0c80b9859c1d6d5b8074fd5a41af33635ba4fd06284197ba8b754a04406eb819a2524539ba75329041f41cf6bb2de81001b21749653a06a2d94e810a9feb6529041b746f20d973180401254eb07100ba847042a8ad19a41d83d16901baf) (cond (Nat.blt j 24) 0x1201c3112b5e62461c006ac82cc18f8063f01cbc12313d0a8079e0037261811b66fb0690768c1e81d6f064c41941db106eb41900372a0010f9070e81966062981e2e070b9907cf81c3e060e8585707ac9c8802a1c48149ac418ab301c6706ba449d789d658c68100751020430eda71804013606b94f06f9c2b01ef2a76db4b069db712c1072f41c31536420a05c654c281516420a0418640096510056001aa4064e83aa1c601061e41e210063203044b48945d43cc69dbb01dbe06206ee81c3211fc81bf23e60c2a07e02a6a3b1968100fa58bc18281783a53b63b50019350a87108056c436e5c601376719430a04e8550d882c10608cf90006ae1dbaa1f192c1076d41ba9001ead068881a781231fb17d6e240b0e1070885ad65fe072881e418be075a81841d36301d78006520305c06ce53d08cc3a01b41f2b5b747d076cd706406d85daddbdbdc1c2700a9746050dd8828106e941b2906daf2dd0ca417ac06cd9eb74a0425d48201feb752905fdd8898804a05a5f94e9c36e54601519430a04007a8c1bc18b4075817074b002d484c1075b41b691ae5418b9071dc8a41f620be0f81726b73671f807d06c8c1b2106ec57071bc1b3706aadd8ea5b6cec1066f8c66e06ff0590db41db05fb076896b0e997f55801bbc5ee6c1a5d06fc819e60bca8b654a0559d5f1d4e4065ad505882c1 0x418fe378001aed0ee13e1780e307acdd2701f2737073dc1baf06eb418ff66a7018ef076a5a077b5606edc1b2b0ad071f4fb98b41e4507af5e1362e47e176d071dded41be107a6731e0325a87c65b06a76dd2811e65e806ee4187167c67a1a21e3b95e64b050801ec1f0007bec4e9206c9c2a41c793ea629063ec1ba90ea06ead9998063ac1da5581de906f941ba307a941eb11ee0bd0be3e30e00c39839c5bc032d94c17b232e001a7106b9c7b1cc44e1006ec41b250a7071dc5c89a81ba70e806ea59901b7f581eaf441cf1068e41b3f079941c653e8627077f56ec1ba107a8cf842f841bf6766780e0078ad084df04bd5914e41ead069849071b578d7e0025d4c4113c0dc9738041eb9009c03faa1601859631a049bdec2a3b25e81070cc1d35974c63b0459800054323059bee950ca41071861f6a56811c036a55015ec2ac97da54a042d0036a5d811250018ea06de02e41b7a6351c18ba075d05076e01bb406dc81e7407a83faa58a4106dbc1ce11621bc7214bd0e3071945a1ca418b3068c43071841f691203b10e83be0ae065ac183f077f5080fc42f41c3b0be0da95480438c390006ad418e706dd42d81b776321018b7075c4031484c1076d01bb01b96fe4ba07188595c9818b007ad9ad8183e07d881932063f81cbe13f4b2065a818aa44fc039465c1e32071b01aee06bc36bb2e281))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x45d13a466e86e622f42e0da850804b8616588281feda96904ef89c08cb63b2d281004adb96dd718ac106be4182306f950ac0201904c48d57ec6844c86edde94d8581bcc5850dc6ebb6a59241eda96590403f6a5410678c19e5062d418b7fd94329041df6077d11d5bd0036e5181a43b62b048b52f06dccc08a0183013f001b29744a85e86d03fc1eef0792ac22e77307a172072cc7f019bf599a4bd46e82c0197977b0a707b77e0ac065ec1ef738d07cb46cd7b2a3b1928107d181bb4072e0fd990f14ac10a8543742b04029d5101a7dc65a049e818ae070883bc1ebe074c00066e42982846b85fd15c4901f640e30864318047dc1fba06cf2a1bb12c10096427041b606330a406781c6508281424fec42090418f6064e81ea6188001afd1a84fb066cd0e436663ab06ce51842f401a7072985e0a06cc81ae207198183a1f10a0110bc007eec19b107e1a61772418f1079e4f0fc3e7062b58b81fcfd1c65882813ff3a4063c8192a07a89c64c82810c1cf506ced0c9942c107ec02e000628418f36543209054c9902c143e073cc187d001f6306bd05fc7e5cf84f41c7e1700db93180418e92761e66791d9b859001d90dc10087433041969007643005b881e2c4f65af072819c5f91dc10c9d82c107bcc1bff06f8c1f0c9c186b147a8039951417f8061d19fd9f4694798186242407f3b0372 (cond (Nat.blt j 27) 0x107ef01b6d2727b71611f82f01be0a16e84c1f3d078fc588c17e06f941bab07bac4b41cfd46e6ad73f62c06795bbc1f6334f4393b33340a60628448c5ac41fa127064d4980be46c0cc5bf01ef36fef6543290459418e41e23b8097531804ee41ae53b33f5001b6a07ee41f7c1bb26f13e401f3a13f245ec1ba812a073e91adaa819e207e6291f573c6ec28c3b00a316866606f881ee843607d801ea063e6e563516c2ed0db98180690ee4ac17c283800cb621041e313f1264819620a041ab806b80bc836a042016761a8a8b731a06dd718ec16f2072c46e1bd00201d899d8b46cc59019f8067e81cee078b03f191ef00707cc46c81f3700b9747043b41cea6a0067d91845c4006cfc1fae0608c5078c41cdae86c07a84d4990fd1ea58a88d41e6f0db7438055906998c819b673006cd8182a1e46e0072c01b2236913627a06092176dd28113d6ec6ee0d97548041874070b81d6c06ac0007ea81bdad84f06b0798981e953301b790fb073ad0f01e7167b62f066cdcb5af41f31072ac3a0207cfc794182d2e673d17e6ea6ec6ee070ac186f06abcac41d6b0f1006acb06de03e81cea43b67a1e506e72c6bc07cc039d7e523722350db836a7992c106f43306bc4006ce01fa71e306c1a9241b760f8073a10e59e1ca9ae819b05f737e061b01f2e06b8106b31392bb23d3ed7a2073890e5d4a81 0x1001b6a7641c1cf807bc81ef606ea81e685f87ff59db13e02835066c01f3e7ab06fa81b72065a8607aa01a784fc092b10dd1a81970680073dc1ef572846d6ed079cc1cefec642090401d508c1859643a0419ba07fa81b3206d801f6207cc9ef81eba62a074b18940073cde981b6d6040c1a3d7244f74690028b907bc9f801bf2016073c4031909417a3064993801da206f889c17a41af0065890d9d6a50e81fec6549041f2c063a09c49fd2542960b041efb07bd4193d4326e60dba538041a3a00282206cf419c1e3f06df5bd9cb801d9080106889a9906a95b867121aa90a41cfe310f2dd318ac138372dce0122400a742105cee9ca81001ffa07fc01b3700da84405fe8f07fdc180d07af01ee8067f1b9d6c99ad1e108cc73006dd818fa064f01eb628036e908126bcba760904406bd90d01b5bb5bbc1828fec9429041d6b06b85bdeeb250e81101ef2001ae306c8cfeaeb190e815a702e9318ac142906ac169400758c1b3106cfc029d80c177106bb9dc8007f901b2b3b95a700b7645041ebc00b76470436a18a010a2c81b34ba84109041d6f06dd40372e9810087416041ae75eda5b743a06a2dd0e810dca838045b43b6a0e010087310041aba06b99083fb194241a84c62b042a6a319528106aec1e2dfe6420905ae1509d82c107ad41eb1269da5e64b0436a14e010da5318041a60001f7f)) (cond (Nat.blt j 29) 0x10a0c12ec197c0e8743805cf8372b001f24066901bac2b2001ee32a376f87ec65a0400a4ec293d0a4a01ef10799c1e6921da83062cc1de507bb42933068d41b3f0db9438040293e036d90e0106aa01f3a07ae01b7c4e3074c01dfe85dc64a05cd9ca81f6700b652505db836d9520137b07aedd9c0743961b041b6b7a000282206ae81aa006ada93718a810a4cc1ee707b8c1e3d06986936d8a8187a961a046d418a72a54f5008a9722bdaec64a041ab507ab43e819f70160828f707cd01ab0070d88a4006e8428290ab06c553674074bcd093e03074b51b9dd000a18c1ba00a0a02a81ad4499cc1d2e307061901e41bac07b06a07cb1ad41b7e46d00cb64306a2d90e81a7b643a047a01f43729ce0106cd91f018a9d318ac11ec57700282206de8290194e319b41901da006db01b684f107c99abc1b7847a07c00cb62305f128a74b62b041fe46781a46ea57476c07aa1cd07a5bc9d52d8ac1378067ec1f31a85b94b04006000da846057c07e871fb4f100da87404c9c1e370679c1aa506a842862065c59a81b61079dc1eb107cbc1de3edaf64b0419f6523065c8c9d3e00361510107a841aff528076bd49f63b2d68100182d06ef4c079e436a1ce01073f019e200283006db576018310660a0b81ddd9d107be4a073ec407e8c1b717e97227ae079cde9b6bf99281063f01ea407ba369398ac1 (cond (Nat.blt j 30) 0x41ca906d8dd6590e81068a10b837266819fe7af0da9538041bb3001fe2562c654209041b4007091df81fb0441bb806fc0bdc9e81de6077b1ff81b5c07f815801f3277607dd01dba0029ad07dafb690424123200a94130429720da9218041f2afeda42907b6bf12c100a942104029908c107bd0a97b6bf1ac1281baf2ee068b41a3f47c076940101dc7073064b828740a1f029a42fa065895a803b6a1013fa3ea501f7936a7719281181f22001d04064ac28710a1e429036a58a017f17ab060dc1f7607c80ad01d363b192815653f64000788050a5ac1870001c697303ec07e841a670ae07efc1fef701ea3fc6420906a76d9281063cc006fc01da0071f81fa27ea07290006fbc28ff07296ea1d5241067b1ea1fa01c7c001bed064d41f6d72a76707de428f907ea54a41f7f0095423041970501d7a00a954405f98407cf419ebcb54109041c6aa87b54b05f8c0075f8fa9db65a0418e90028ab070f0192e3bf7b713d5818620096212050e588681437621a04cd836e486010ec943805277a4f600b94210428b3079b01a6a074d81ebc0748a1f6d0e8185db43a047fc1faa07ee8707de830943ae07bb9de80075cc1f2d066f41bb507da41e6373a001f78062f81c3694b652a04807badddff1950a4187dc65a040066d82069f81ba4072060c01bb2075f9cfdd85ce4007d8dcb41d397600018ea 0x10a4d0282f6242f019bbd884be4498be802ea154106b981ba007df01c6007ec81ee2a54b62b041a7107e84d8436950e01daec65a040071b8282a1e5066885e0807be81efc0bf0096432041c3b07af42c420619defc9e4182907df40065f81fe6176cba4209046672062f40071a9cf418640f35e107fd80065f428e3061801861070ac1ca306088365d0e01072a019b0066901fb02b64e9006f85c418af101de70818b9062a0707fcd5062b08001ea606fd002a50c812c5365001c64062b028205f40094321040258c9c11b916c729735060f01f620eda43804f0da743804c887101e6607da81c2e5b707ac0361d0e010a30aaa7b654a040009643005fc436a50e0133b0028e207fda52a58a8106bdc37ab00cb655041f01f7c076b01fae001c377f307d941c2f62dba75209041f7a7a90028f8072ac1c35063e44b828f60a1f44fc29bf0b40a2d428af065a4c42e0b206207f8df701f7d26500da946053da7ec6b042c58bc1f3d00a7413041aa60ed0a6941ffe0a0b902a0065b80365d1010d9721805df86076c01aea07af81abcd94ec2b041829060881f6f07d860e5886811f127907e902c41da0076d8207fa81c8291e801f3e7ea01a077076ba87429041df406fe0a880072841c2b424603982827069fc1ff707ee436e60e0106d89e909d41fb61c1eba0ad067f818240da9738055ec1e69))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x1744c469425af072841c691322fa0029361361740652ff06f001cad0a1a42e8283b060f86dc18a7073b418b60a5e8406dcc685f897bd5e81ab317d0a8ed6b41f631a06b443a961a0402a50c0107bac1c39001caa062901cea0b70a0e06d02836063ac1cae072c81eea074a8193f070e01aaa060e01a323e90bf16c068078a81c76079b15f81994f9ac45885f55dd6a85e80073fc1ca90750a08c28f11b30a48c19bd066ed288036e91810a080180f0a0a0282606ee81bbc0608802a5080100b942004aec297b32d4a80a0c802a5890107e8480a1857840255084100b952404296c14187d0738c1a6f0699f2e950a410da972804036a5c8107eb01faa5720760a1b1fb800b77f107eb41e3507fbc0071f82ac282c07f98282a5819b2069f04e04061e17d6a1ed0ec1a85b43b041e2607cb028680a1e13f41c0ba819b8002972072ec1a3f457b41fa5071d41d01822001c7a1a40a3892066b019ae066607c591c1a785f70c1874061f01dfa5616a58e813818ba0a1d438c00a4ec1cee1ef141a765f55971a20a3810066c019ac4fe063c9f906471064064f05c429392f012a00ba875041f775c1942701aeb1326c3a028630a1cc1f25077cc1ad3e019b32e50018be5c6801e7c07e811d0d068f16f81fb67ff759621a0400a4dc1cea1eb17e0a2f0c066a13e818ee0da8438051b019a57c193716c (cond (Nat.blt j 33) 0x4021cc4814ec33116916807df81e6c5b307e201eac060ec2fc50a2882069a818380a0a84a8283c078e00073941dfd7b806e8418a10af072f65a9d4a81007520304006b81f801869072f14e590681079d436e54e010019373350689c19fb0a09ccb55800072f830a5f44077c028fe0a7981e6c0ef07af8287006ca829ec0a7a81d720a2c81d740f0062e01eb2064f32e9d9241070add90186437d00798207cf01cae16f36306cc01bee0a7901e6a07af01f6806ca01cb20a2c01be407ac00072ec7942a654c64a3063d05b8d898e05a429bd07dfc1bf906fb41be90a6a819357b207a2320a8c81ffb07fe41a41b2306cbc1ab9ec64109041b3e0a2e01ca807f802876065a01f2a1e206ae81fea2630d9a019780697ad06a67166006b670071a36bf2d68107bd40072f01a30064a42e950e01002979072d8e0a20a0c0197a1af0a5dc78038c28640619c60a7981ab40828627eb1aa1d7e168c18b006af06982a645b607db06a5af4b301ef6071900072d4388286300a8743041b7a063d41cb800dba86057b42062b41968062d41cf3072ec1ef30a5f85ac1c615f55a006ae468c95b36ba17100293a074818a44d01e3e57f0629400a5d0907d0a0ac19751aa0a5c86ec286d1420a0f57b53002973072c0293807c1ba073f9ddc1fb007007be01c720bd0a0f88065d01b767e50087432041cad57c 0x41b7b176067b41ba9070fc0075e8870296a22e0a8b01f7807cc01eb2076b81dac06b989ec4c41f240a9ec28b63702ea0a0801c36066802a32076d03721c6012eb2fcfda964904f06d881db8062ad3d8bf09e83f69c6013dce58868107ea19ec19e8873c42b041b6d06dc428e90a3f4a869f6e4e8127c06ec00075cc29e0541e2f06eb4293d4f663a302a2507aac1efd0a2bc28ad06da42a2b076c41dad00865410428f0076c818a507bc0026194c1259d81b690a3e4607e9c1fa3853942b06a1b712c1a85dc4b042a194e01066981c650050a7f81ef6381e280a4d98cc1ea40a2a01daa07698187f06d8828ea07ba8467106d90bc02a24006542304293b1ff073ac1cef06ff52b428695392bd2eea96dc4b048f0b8cafc1fee2e453706ca00070a4af01f7f073a40075a0a07890293262f4eb1fc07dc81ce40a8ec28280a4e02a7c0a2801b660629c6b428be06eb8cc7f6a58a410a094bec28672f1073a428612fe141aef0c1cb9066e54f81a3b07adc1e770097312041b26274001e2f078adaf9d901878065f9d4e486c100283d0a2a418a90a75438041ea2060f819b46ad072d03f69ce010789d4b92fc1e7f739541a040074fc1ce90a5c47cc2a730a4c4f07da41dff077f41dfb072ed388e30287706cf4187e1a400642030428b4078801ba41f00638818bb07cc01e280076200041caf)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x1859743a0429b86b5580372a0813740a48c1a6d07b074a42a01ff3074f41bfb23d07f8c1d2b06d9c1b210a29c25d50e0127c0a4c0292e42f06d801a250b7072c8007206207906d0c1be90076432041a3c068cc1d60070e8006b06c07f8c29eb501dce067b418bf0ab0a6cdac0a07027d0a1f41d670759428291ea068c8192c070e52fc1b7306ce428fb074fc28a3063f01a3b070ec1be906cf57c1cbdc90292f06dc5ab54c5bb802ea1dc16766f3072a0cd95f56ce9f71928106fd41fed00197a069a80075bc1969001d6e061840075b5bf00075b01834001d6b062e800778158c0075a41869001d68060bc00759c193c001dbc5ec001d6573b001d64064a800758c8f80075880372e181001db67b4001db54e10029e800ca862040074f00372d501001db04a70029e11220029fb780076b402e610810029f86ab0029f96a80029bb5700029bf00ba6330400a7d4025d8cc10029f1067c800a6e0032580c10029ee065d400a7bc19e6001d7f081f790a685489df460a2dc18ba07bf4d0612330620aadc1fbf1a0067a018e206fbc28b106ca4306dc41c736636f84e76a4066e0790283306bbd8b418b2070fc1fb517a56a072dd4d01f672ed005232073d81cee06df019f0001d7d5202c477c06c9428e36b80a5fc187b0a2d4181f2310a0dc48db8c1ab15a4a8dc65a053e81eba07e8802550c81 0x41a290ab8c1d392c1df7665071e41c250709c297b0a2ec28b90a2dc18b206de6a1f592c106d88ce41b6a06da01b6606a80292e73606cb8293206300dba70042e1506010084321057b6a17592c1da8e64b07b6a0ca410ba84380402a0c481069d9ffc182f27756927606e99cd40081d730a4ccac4d07f841f41d3d074d429029350a8b41f2f06aec2ac2fd2a418f36fe069bc1bfb0a2b41b394f9065bdb7390a5b4c072d428e500ac0c07eb87f41dbe063b81fe0074d01da20788828c29340aa0790be071b01920065a8192306994193d181f200a9941df006bc01dec077a89e96c01f2c07bc12a0db4433114297e0c1d7807580e981925075fae3190e8106585b063ec18f520028ab81fac1fb076f018ec063f81efe07ef81d320a8071a81a630a98c9e01da00bc077b96b8036e9481a5b943a04297a064e41de84a4065a829680c87438041de5368077f418fe06bac1eeb32c077074dc18ed06ad418b662f069dc19650a7d42a2707ff41fff2672ba19e5e14ed8ac10c18f6064f018f7075e20edd4a8106bfc18e3001fb8075076d82e5d4e01063c81d3d068b00731627074e818fb001e029290b32a50a6ed96b814707f841ae5069c4de01d3d07c84292708bfc1bb1075b41ff707084984293d06ef402a40b2181fe0074f179c1dc2928064ac1ae407d901ba20097430047a9007bfc1b3f) (cond (Nat.blt j 37) 0x10a7ac021d0dc10a7881cba40e0a8068b019b0077e8193406aac2af3062981afc06bc8182152e07683f194ca410649c18a15fb53006df5cdf61f996c187dba5a04029d0d4174a953a05fc19cee9718ec100a7323041d7b0dba41806136e8e8174a531a0402a504816e6062a1065882816ea00a078841e650a9bc29b5078081e37064ec2881f35062d148402482c29b407be81cac0075320041afb077fc1e630a0841e2d06abc1dad075c612e5ce81062c42815b41fc1975062acba1fc01971078e800c2c400c297600807b9401c1ee60080a78c01c29e40060a79401429e60040a79c00c29e80020a7a402e40f20be0b70a5a01801ff407f881e36077c81aee06ba88c419220aae950a5981bba0a3a8a1c1a312732c293e192f01a7806f15af81c0406a881d640609e16e5ce810a6c5c064e8182e06edc297527b77e0b95438041b320022e1741ff1075942d01c2b5290a2f41b6900218b81c078c910a5881bb60a3981ff00b37786f0070b01bb42780a5c804029610b20a58db06ba4526e06df41fef2bf07ef48b01ded063f42ab5068b029370ed06b97b5908241142e01dfa06da81aa40a2e8ae41c28065a419598819ea069f01db87a5761074f89bc1bb23665c2a1d4201ec975090402bb5c1e2d30293d06ec428e10a4dc1feb0a70759c1de90a8941d3f06b941dad0ae0b50e90acec1d7d 0x10e8079e818ec0689418e419060c82817316bc001d81cc2b6f0a8902ab607ff039418fc079d85ac19af07d8848c1b6406af80214c8c10f60a5e4395521cc681079d9ae41ab806885cb9dc1061882810639c18bf001bc1b81b41f240ac941e640aa802b6b0a8802ab207fe01b60078a01ea807cf828665c29f8068d41ab76b306ae018fb181e7a0e5063dd5901db6063e418e507de01fea063d44062e1db9ae82066b4193e066cc1ba6076e05001b8192f0a89c193c6656a2064d9990394193584b931a041b7406c801dbc0a29818bf001b01a829f50a18c1e61079dc38818f4063d81db30ada029fd0aabc1ff5064b41b3d07a941f3b07ff41aa55e1068f829670a3ccec81ba3a4b953a041db4066bc19a90a890193966267f064cd984388193206bf818bd001a81ab30ab982a7b068c02b661c18b70620b973180419640e05ad0076312041e2906bc41e3706bf428eb06a8c2e9d5201061c9d6a58281068ac1dbbb8c973a0419a1001902cc1aad0ab802a75068a82b600a7d41ff53029ed539076ac9064fc1a650818ad0019018c1ff40699021d50201063b8361d52017606ba06e9a12a54e81077fc1da906690197e0a7d4e061a5ae802a55001073ea9d318ec1549620a054a9be99f1bd4e001dfd078ac1a250ba731804065b61a07bbc2af0078bc2a6b06cac1df3079cc1f290a0c42b36)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x419227b80c00b20bb0b807f0aed02a690abec28611640a2bc5b01ba9079c41ead07e9c28690a00a9841ebb06a0ae9419366018ff64ff81e355c2b2612757706aac2b367e54818f56fc401dff07d066cc18fc06ae419290648427b7002d82d42e828ae077f8c063ac196116b5c1e3407db02b6d07e981873754c63b042982a45062fca302a6f0d854180418f485dc63a05068c82810a70a3b1dac00a0bac975a04ddc0325ccc1daec75a07fb1cca4100029cc481063801b7d07dec18b532c54a731a040294c8c1063a5d881f9d9c00a9079f82aba07de018f60ae066902a62079a81bbe069e02e94c601002a82af50ac941f760a1f82ba30a8e028380a8c02ea1520100ba852041a64060c8a079981b2e079d01a8c069b81eb6077b152e9ce81060c83f41e77b5c973a04007c0a00a50a1e44d801d50d41077f82b6e0065427042b7c0a8c42831063f81e750aac41f6f13006dc41ea300dba850419b10bf2580779829260649d52e5ce8154a973a042883cc1b43d818a66e100db85404029504810690db531805521886810a8b82974b53c62b04007706da01e6c07d982b730a8a028287c2a2006bf01ea21427760a3f818e05ec0029ff079ac2aa706aac18ec07fc41e7916e066c81afb07a84286d064801f651260adc82a270aae41fff06d9c21896ba001e01d439c18fe079e01abc065801920 (cond (Nat.blt j 40) 0x107be41fe1069f8292b4a007efc287f1019af1790a5dc28757ed1ed0a1c41aa3068d01969065b0196808197a4b8066f12dc5cc28a70a5ec29ff001cf2067f01c2e0aaa028a60a5e829fe003b03bc1ef70ada0590287d16b168206a84b53b0419ac1760a5d028780a1d8293c0a1c82c26069edfa87a8286e06a801a31749621a041968065902075ac19f9070ac38428a30a5dc29fb001975549621a0419b6721068982b6c068b02975001ae6065d418e8065e0296a0a79369ff9ac1065e0197a003903944f51a41bec6ef0abf0286c07af82868072caa1318ec1069d18b86c9afdcbc19ac425062c02e1064c82810a3f01d26003903883802bbe0a9cc2a82a6b07b942b250a2e41fb107bec1eb70a1ac2af30a92c3241af706d9d6dc196c064e02b3e07fac283d0a72019a306107bb41aa806ca8196e138726065a0206fa42869075068801a26078ac297307806fe400e30ba00e6435041abf368065b803f6e9010086412041b77fe64109042960061de92d8c681002e82f82a6407ea81b600acdc2802bb70a9b02afe0a19059c1f700adc41bac079d01eb007bd028b257a072069e9fa018f80c00ba07abc28b107307884293d0b206dcd7f800bc0b30b90ae99a0aed42a6a0abf0286216506480286a064dc2b270acdc1aac12807ab82aea06ea81fa80a10a9881aee07e066d018fd06ae8192a 0x1302b30201f2e070b83b6952010a2b4293f0a4bc1c6d3c1ea33f7181d69a4db93a06976e4e810feda48042ab807bb81b6ea8db75a041b6e004844801cee6fc067885e41e20067a5f2c2aba0aae1be01cea067b1ce81e24004802b2b07be41ab007bc41ef706785bd9cf1bd019ae6f773e066c42ab973f0a7f694ed8ac106ff829fa3be071988079f018fa3e5953c62b076bb2568101c99ab5ce1bc01e630a5ec28f70a3d41aac73a0a3c5cedb8000fb0fe0afdc2aac0a2b038c2aa417a06e81af81f263034419bc38f1a60a69028a60a5b028a200ec633042c351f90a1f41aaf069801975065e019744800fc0fa0f80f907c901ff60a3f82c320a2a85b418a617124507ed0287c06cb998c79c19a706784b43a070801c240a2802932073981d34074f1bd1c857079e8292407192125d4e81532760b042ab00aab81ce0730549721a04287f6ed0678400adc45b42aee6ff4f757b7316e906bd019a300dc9760419680669419a90a7c419a6066a09fffb69da413829ee7320a7a01965066b363b2de81066a81ead003c85a428a20a4b81fe407f88306a858ec18f207ef028746fb06a99cb5b95cbdcc01bf06b50a5e1194007bec1fed1680a2845bc50a4b41fe307f841aa00c263a063c428730a5cdbe9cedcb1b901bef72e72f003c03b8197d066dc1bf66f96f60a1d81faa6f7072f1ba800ee0f1)) (cond (Nat.blt j 42) 0x501b3623068fc1f6106d9419b10a0e41fa10a58428e7066e8192c067b81eab06be57a81aaa0a38dc9c19e25ec3c50b1fc0258c481066f92917cc19bd07698306a841aa7304902072a018700679588000a3edbbc2829367070844ac0164066fc2afc0abd01d66079005801b610a4f46e01f7d064a0b0a2fc1f230a0d429e95830abec1aa425bb44840254c481072917bc19e11285fc06ff8186c0058429e7066f06c818eb0758c1a7c067a82af7068b019b8075144183f6152010709363f2de810a7850b400a6d01d7e5eb0a8d97e000619cbfdd9e176e4e81767075f01bf80a8c800abcc1a7c0a3b61f6e5681004d829e9079fc1c7b0f7004d44e04cc1f380b0c42ae60a3981d06a418e27791ad0fd1a100ba85705a07adc3b429b10a58429bd063f019bd242b696b900a9736042ab2101965069917b429e6071e81a7f6e4079e8025cc4c11e30a4b4292b0a6ad2cce4029217f73370ed87380401330a6e469018bd074d41b79062f019ec066b819fb1a5069d829ab0a4c4282907ab41eb5547621a041b7b0a5b01b7a0ab90328ca5db73a041d71070942a29001f2606ef12b81c287610a6d0012f12c1a407abc2939063d002d94d410a2f05fc18b80a4c01a3a14036a1cc100d875404361d4e016fe07a95bfdcfc012a1271250a0901eac0a5901f320a4b019b0067a01eaa0a2e05ec18b417f (cond (Nat.blt j 43) 0x184a531a0763f2d6810a9130d8fba5a042a7f071ac01a607ea02ab66c2936076b0d0fd87480403f6e1010d87418040361d0815fc78182d0b0b435d4c601076b429770a1bc1f39071c41c39078941beb0fed748041a20069b9ed87d81cb622620d06f9436104201068bc80a9cc8835fb2d6810dc5318041f37c53e62b0763fb1681005e960769818250aaa8f0a4a81da0072e880a5c02868071a81dfe067e87c0506ef819b20c1a6106efc196f1c1cb087b953a0401fe068a212d4c6810a9c43fc01761741730aa98b067dcde828fc0a4b9c8828fe075c02926075f0282873706cf47901f36072e81f3a064c59b4182a16087a953a041af0164162532960b0459859419ed0e1167060ac1830005cc2aa320292b7fe6ff0a3ec29f30b2ac1d7f072f42a5c86010a4881d780a0902c641e9696b8196c5ac103c653209045077d428f30a195de46fdbd5cc805ac072d81cb47781be6f4731005bc5b82a7f0a0856ad6a479819690a49dbec2ba81440a3dc28ff075d41a36067a019a7068bc61bd072cc19f009de4006c898981da6318a8187a005b45ac5b01fff5a700653230429246f80a3d01d660ae97b594ca410a3ec1d7106ec01baf72ca87d65b046e01cae067ad94f18ac10719c70ed841804187462484da93a0436a506010a39028c016716407d9c2c600abb44b02af50a3d428c2b611bc 0x106dec576b070ac19ec07b9c3f446c3f69d201566dafec8a041f7f013cca8c29b00789800a98c80b3802b730a5cc186e06ea81af123106af429bf0ad007848e41f82a621c2cbf0adc82972066a41d240a9b8306ea6a1ed4ec107ff48bc01e01bf2370669c28ee0abc81ffa0a7b01f07101e640ad982a60142cbd0adc0297007799d901c24067e019e507d801aa707af819e00a9a03501c6e560073c2e1f14ec10a9a407a627d073b01e280aaf001bc1bd2340790a8f401d4c4c10b2e42b6c0a5b01de20a7e01e2007da002594c010668a1ed94e812b70a3a01cfc0ae982aec0a7e82aba0aae01e60078c81ce8073a82b6072e06e858f82a6273e7a2071a0e006ec1d42cab0aba41b829690c1dbd0075323041e3c0a4e828a606bf41a3507081da81b7f2260a2b001b70ab9c1b02967076f41cc01d50dc1061841de259ed82c6100b875505c7a062f4544c1aa14085c60a7c41e3906ffc1bfa7eb0a894197d94c824106bfc197b63d96c1060c9532090530a6b35fb2568106cb029a5006a9ed95e428a80096540041b637e77b90a58c01ae2250aaf818c293e076d019ae066a02a360a589eb440a2803732066cdf9c3b69d20106fe14b5cac076d06dcc7e828a0006ac88819a50a4fc036e55011300aae9f0a4e819aa0a8c82ba6076c01bf4068e81bf57e00aa99f8dcb9dac1b711f806a901f6c))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x5d06582c107c901c62007ec7e828752a80b70a3a41e7f0ae84029d8d010b0f02ba60a68910aed01dfe078801cea0aed81ffc06dcc1c6e06dd42aa0066d81a3006bd1eec1c3e071881c3f07c881ae107180639cf401f91f61fb06bb42c3b0a1cc2ba50a684a901dff0b50a39c1e7d073a500aed42b7706da44070f4029d04817b91e726606ed81c69066cc1fbc068d019b406dcc1a35007dc2c390a1c42ba30a5fc2cc28e5079ec2b7d077f41ce707ec418f5068e01c6b57726577b7b8007d41ef60a1c02b7406d982c380ae88297e0b20a3901e7a0adf01ce6342bb207fe0307ee81c6a06dc4297c0a9f019b2068b02c36070ec1abd07bd212d8c681067d9ce0282506cf000b0d8286e0ae80297c2c2bae077e02c028e2079e01fe80aeb09881ba37b57ea064c81c3c26607bf216e5d28106af401f40b0d0286c0adf8297a07388369d0601319bc0369d50107be03695060154a963a041fae06b884bc2069d82b6c23f076c02974066a818ec0b0b81c3306cd41a2c07ff8197a065ec01ef0adcc28670ade41cbd0a59e952e4ec123d07182e9f24ec10669c18e90a58c1c3006cc81a2907fec1977065e000a64820a780282207cc81df80720a9e81d20007a41feb2640a50a9a51382ce60ade42979077bc3721d201077d018730af90c079b02b6e065ec70a6802a7a0a9e01d2e06ccf21f996c1 (cond (Nat.blt j 46) 0x10b0c4abc1ab2ba754390551d8c68106de03729d601069c028ecca7410904365d0601008bca0b4902aa72b9068d1ea03cba7439049f028b80aef829ba064b01bbd008bc89cd0b0a41902c3927c069c01b720c406aa9d6a592810a2b000af9c28bd0af941e2f06e8428ab008a41842be02790a2d82be60a2f01ab5202070a81bfb0a6e81f360089c9e028e1242c3506db82c370b0941802d650acec28fd07fb428a90a894036a59415270aed3b698ca411e4181ba2008908988a01a2b77f182c22742d620ace02bbc0af803882cf80b3fcac42bb0078801dfc07b875b63b041dfd19aa42c31274069a01fe906da82a21069ac7901ab087db93a042a7c0948db80784306dfc06b25a00a6841f25008902f81a63082bfe642bbe0aaa019be0699001ff221223220602d3d0accc2bbb0aef42f42c630a7dc28ef0a1ec1ff507ee41cf10a2d42bad0789c1e250b0c42cb60a6a4ab040c577aa74b63b05a909bc1a6307f901a65069986f41b7b069841a36066f001ff2210a1e420b1842bab0a69d60aee41e23078942ec28ed07a8c1cef07edc2bb70a084192b7e56bd2397e07f506a9c1c630719c1f27071941ae9071901aa9066ec9c41a60007f81e240ba0a0801fbe17f06f941bf1007f47fc2c3f0a1dc2ba90a69540aedc1e210788c2e428eb07a8429f306bc4714326e26b281aa57be071841c65 0x10700abac406bb02c6f00dba7204186e0b1f81bb70b0a02bfe6f606bbdb0a9b81afd7e9074c01b3f06cbff18c8241062a41e3901d2a4c68107dbc29ed009b910adc81b82942c2806f0abd832fb0afe81e74079c829f60aaf81ee2069cc1d78075d8197a06d8029e206ba25d370ec106b99906ce81af8009b89989b1f2baa74b93b04e06b0a9f429fb0a3a42bfb06fe828ef0a3d41bb014292f6019a2275060c81f67759641a069d370ec1061982ab70aafce07bddd6504281001f82c230a3e41a6c0788c1f730670afdc28eb5fd28ae82bff0aefd5098c2c1142ab407d821524cac15fa5e95f506cbd5e57b2a17b0ec106187fb0c824107acc023c26407db9fa429d506010afc428e55f7546320a04507c897d5791c65502815e60a484183e008f88e01d42bfa0a3c06079921d2e4ec1069d01df90a7b428bb07da42bed5bd0d02ab0a39da80197607cdc1eff077dc2aab7e4416320a04023b23507984aa802ea1c010a2e81c37008cd90b0d41c02bf50a3ac1a3e5030b19c2c652a8069f01b2b06df8f082be50a2e4e070a81ae407d94023823a06f068f4e0ab802d72602bea0a7a02aa86bc06ac81ab50a4b01ab116f008dc9482abf068f1706e0afc428392b528a96ea1d4e410a3802be60a79829e00aa981873660074b8252d06b8428e606c8c1b2806abc1ab0008dc8d4aa02be50a79419e1)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x4290bdc2a34068c02a3608bc8f0bb0b0f05802d7606c841be90a1f0293e0a8981e68070cc2c2a07eb019a20ab06db81ae2061e82a2c0abd01ce906d942d01dac42e0aea002a32a50a32f60ba0b0e42c3b0b0f44fc287f0a4bcb0b0cc2a3307a9c1a2f181ae4061b4306c801fab06fa019b10a95418041b6c06b807b4293c0a590f985e41b63062ec1ce7068f8773e066b802a1244f44061ac2c270a80b0c41ae20a89c2e02c3b0a8c41ea507a9c2842c7d301b7514287d073a41849801c666ff0769f2ea1ce4107d0a4b81b7a070d1c95c9c206be41b6d068f0542a066b0027f07a941f7f06be42aed13f009f82d42c38182c2e0a8b81ea207a901f82c7a241b72cba75390428792f71391cbf0b8d4e1fa42cfa101bf6073c41bf8065ec1d730dd72423c07189bec292b427070c419a9081b6a06bd81f7d06bdc4f400abb0c7f3074e8027a27d27b0c2c2b07b0b1dc606dbc52fa0b3e01bf406fd84dcbd54d802a1cc41073b8197806ba82a2a7e6071e8b80bb41a260b10b0d01e7e0a1d81af707e881bbf066a01ab81e50a4d1cd85c41b3b066981cbf0aba8a7f1074e000790b1d4406db42921cba763904032ea1c10b3d01da3009c01d82c720ad0b0c8292824b95d06ae41b020a89828f606b0719c1b2107e88027527721b2e40b28c1b670751310ac701ad80b196a3ae9e8100eda8604193e 0x400d806ba801130a9cc01cba81ef000a0a3dc0302c7600c0b7c00302e2700c0a3f402c293e00a0a6c40242aa60080aadc01c2cb4008076cc01c28a40060a4fc01429b20040aae400ccdc0082d240042b82b206c9419ae068981ebe079c81fb207de82daf0a9a02b2607d0b1a0183f0b6dc1fe40a5a81e740020b39c0082ce800abcadc2d41813323442c650b18429390a4f41ea90a4fc29330a4c41bfa0acb42deb182b231c29791419ee067b18d41b01e8a073ec1f750c1e75a54dc3b04187f061e8197800ad4ab5e3c2c630a4e59c01ea7102b210b30a4dc1bf844c84293d142977067a81a81e02a5042010aca82de8754921b041cf70b0f4292f0a4e419ea63107c8c2b270a8941f3f061dc186c002c0c0b180293407190e2fe0a4e9b0afd01f3807ec01cf401a064a0334bf4b0b0fc29390af0e60b1a41b7c0aef41bc1b7b06eeda7539042f802a7242c3d07a842b250b78c2b4293107184b2fb0a4dc2c3b603902c690a4fccc829d04201073c81f6c749651a041fab07edc2a1d0201060b82af80fc0a8654806a1b70ec1516320a0418bf0abf5d254428107cc802a50cbcc294bf02f02c3f0b78458428a73230a8d41eab07aa41bb4081ced06cc0186632f0acb42a2d0a8bc2af50a8c41aa5076bc1b72070d01b6c06bf819a306bfc1c390b2b4293357c5a6075f42ba96af0638802a62a4) (cond (Nat.blt j 50) 0x4e997bc1aa8066dc286706d9007419ccb4206e07c0700721c1e4443a0a4d81b35070901ab206306b942cb63a507ed019a00a2c828765ee079e01ae4076f028680a4801b63076940081b45075e400c2ce800406d0a1b400c1a41f300020b6d80081d99001981d019019cc981a418c1cccac1801ac1d5606e98aa002e5d5010a2902e54c601145c01fab065dc1bad0a1b428ab37c2aa081aa906cbc19e3309d88a57b028f722a001c8ca0185e0642a50a28829ea00b8754041b310c1d6f0a396eb661681073c89f0006c06006f3250610630b2d45072c41b6d0a38c1dab073a8293300b87340460b288dea0ea58a81b5c983a041cf60a19004cc856741981b6506c90207e8c2ca512e180541a8c81e073c42cb00b2c952e1ce81065b696e1ce8106c88dd0286206c909e41da40a3b8292cbadc98a0403872fc5c1b60eda73290769f98ec10a080406fb002e9d5010a2dc2e95060112901738a30184296d069dc19f3064fc1d6906b80d981d3a06be01d3b0173162cbc5206024d51d0b39818ba1f1069d8cba93660e8157b064f41af606de41f77102e1d520107fe81d38074dc1abd832960b041eaf0b1c401d24dc2ed30934f14e642ce21ed57806dd81efe06ca81f740b1d81a72067b81eb6075f01b3aa8b874a041c7d063ac1f82d7a07bcc1fab07dbc2ca906b8c1d39078a69ee14e81003378 0x40083409070ac00d3079e800cea000c90779000c809f00306f074ac0102967004072341cac003071075bc00c1dbc0020a3cc007e06907407b141ab4065f03079b0207080006807a06d32e07d073082b3706acc1b7b07cfc19a106edc28b3))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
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
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert c10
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
