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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,false)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400b4076530804013a0b421080401380a421080401360942108040134084210804013207421080401300542108040000005f0403fb704101c00edba50400c03b7244100185800edb950407d600edb930400a200ecb950406c036ea501001f8032ea44100e00edb8504007a00cb98704007d00ca98204007b00ca98004007900ba98404007c00c987504028000027c100edb650401c036e990100800cba61040240372594101000000ff04036e594100d06400cb96504008800a06100cb9630402002ea588100500ba8620402003261841006000006f0402e6184100600a876104011e0098765040000000f05b0098763040640261d5c10170098755040540261d4c10000000bc100a76500402c02a6108100e0098747040000008f04032e4dc100400a9836040000003f0402a608810040098727040000001f040261c9410018402d0c90101f00a4324040740210c90101b0074324040640150c90101700543200405c02d0c501001a002d0840100198021084810019001d084810018801d08401001800150848101e0054210040060006321504078018c84c101c00532130406960043213040614004321104050024c80c1012006320504040018c80c100e005320504030014c804100b006310304024018c4041007005310104000000cf04010840810000002fc100000ef0400c841c1 0x1006ac68fb6d8c24100593b71882410069c5ffb6d88241009bbfb0c8241009b3b2cc8241009abfa8c8241009a3aa4c82410099b25cc824100993f98c8241009885c3b58c824100983b18c8241008f85e32d8c8241008f3a98c8241008ebf94c8241008e3b14c8241008dbd94c8241008d3994c824100493b71842410059c4ffb6d84241008bfb24c4241008b7f98c4241008ac4e3b58c4241008a7b18c42410089fb14c424100897994c424100893f8c842410088bb0c8424100883a8c84241007fbd8c84241007f398c84241007ebd4c84241007e394c84241007d994c84241005d03faa6201005c83f6a6201005c03b2a6201005b8372a6201005b03aa61601005a82ea61601005a02ea61201005982a615201005903aa60e01005882ea60e01005802ea60a01004f82a614a01004f02a60ca01004b81d94ca01005fc21d0ca01005f42150ca01005ec1d50ca01004981d94c601005e436d0c601005dc2e50c601005d429d0c601005cc21d0c601005c42590c601005bc2150c601005b41d50c601005ac1950c601003d01d948601005e836d08601005e02e908601005d82e508601005d02a508601005c82e108601005c02a108601005b82dd08601005b029d08601005a821d08601005a025908601005982d508601005902950860100588255086010058021508601004f81d508601) (cond (Nat.blt j 3) 0x1009bfb72a1a4100aabb6ea1a41009afb729da4100a9bb6e9da4100b87fb25da4100afc997b725da4100af4aa4a83b6e5da4100aeffaa5da4100ae7b6a5da4100adfb2a5da4100adbfb21da4100ad08e7b721da4100ac89d3b6e1da4100ac3b2e1da4100abbb6a1da4100ab3b2a1da4100aab2ea1da4100aa0b8bfa61da4100a98b808c7b661da4100a90afbb261da4100a88af0acb2e61da410098bb6ea164100983b6e9d64100887b7299641008f3b6e99641003275009865304026f261238edb96590400c1d001c6840186f00149b8026190c100326e009764304026623822fedb96490401f0edc97390401eeedca639040229edba6390401498802618cc1003262009763304023a22c223edb963904022a221edb953904026decb95390401fdedb8539040273e9875390402211f9edb65390401f7edba729040148c0026188c100323000976230402281fa1f1edb96290401efedba5290401b0edc65290401f41ebedb94290401e9edb842904023fc9874290401a8edc64290401eb1e3edb64290401a4edca6190401bfedba6190400c7e8025d84c1007c87906efb6e58641005f3b7194641008bfa61c8641005e3b7188641006ec6cfb6d88641005d3b7298241006bfb6e982410051e800986030400c7a0025d80c1007806c86a7b6e58241006bc69fb6d94241006b8697b6e4c241 0x50c21d2586c1007f2152586c1007e9d52586c1007e10aa1ca586c1007da14a586c1007d1d4a586c1007c91fe0ca586c1005cdca594681005c51ecca59468100690ffa1e58c68100689d258c681006820a58c681005f9ca58c681005f14a58c681006b0fd21e588681006a9d25886810119cfc21e508681011a4ca1d46810118d5210868100ee5194c9d946810118d4c98c6c1010fe4ca982c1010f54ca982c1010f1cc6982c1010ecc86982c1006f9cea58281006f20aa58281006e90aa58281006e10c4caa58281010bcca9d4281006d0ed21d6582c1006ca152582c1006c1d52582c1006b8eba1ce582c1006b214e582c1006a9d4e582c1006a1d0e582c100699d4a582c100690ff60ca582c100688fedcca582c100680fe54ca582c1005fa106582c1005f1d06582c1005e8fd20c6582c1005e0fc9cc6582c1005d8fc14c6582c1005d2086582c1005c9c86582c1005c1486582c1005b8fa4c86582c1002f4f94ca594281004e0f8cca58428100590f894c6182c100589486182c100580efcc86182c1002c486194281003888618c281004f0edd4c9d82c1004e8ed94c5d82c1004e1485d82c1004d8eccc85d82c100c94ec0c5d9428100c8c85d94281002d885d8c28100eacc85942c100bb4afcadbfb6e5a4100bacc8bfb2e5a4100ba4c809d7b72e5a41009cfb72a5a4100abbb6ea5a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4026da8b974a04026ba5b974a04026985b974a0402b887a964a0402b685a964a0402b453a875964b0402a9538879654a0404a1dcae63b0404bcdbae63b04047ddc9e63b0404e14b8db9e63b040524cb9e63b040477dc8e63b0404b2db8e63b040473dc7e63b0404aedb7e63b040475d97e63b040522987e63b0404a8db5e63b0404a6db4e63b0402704a3d64e63b04026ec64e63b04026ca64e63b0404a747edb9e53b0404f4987c63b040237a5b983a040235a4b983a0401f7a9b973a0401f5a4b973a0401f384b973a0404e384a983a04026c87a963a04026a85a963a04026875a963a0402664e0875963b040264854963b040262754963b04022b4ba879653a040229849653a040227749653a040229c64e32b040227a64e32b040438dbe632a0401b7a8b972a0401b5a4b972a0401b384b972a0401b154b972a04023e84a962a04023c74a962a04023a54a962a04023474a862a04023254a862a04023447c875962b04023247a874962b040230854962b04022e754962b0401e5474879652a0401e3849652a0401e1749652a0401f446e879632a0401f2859632a0401f0759632a0401ee849632a0401ec749632a0401ea549632a0404a4849432a0401e2548632a0401e2547632a0404b7a32c61b0404b5932c61b0404b3932a61b0404b1832a61b0404af532a61b04022075a961a0401fe 0x1bac974a06eb25d6811f31f91b32770a875480508d0ec6a2e9f196c1ba4c62b0429d4ca015a44ea00ce8ee03f72ea0137f0fec978043fb26201101a5092ea3192c1567984c62b047dd0c99f0036606a0fb9728043ee5ce0146f0a873280459d2b11d098c7b42a1c8601017a76ffb2681016fb6ebb26c1016f36eba62c1016eb6fb2a281016e36fb26281018a55e773aa62810189d6d36faa6281016cb6fb29e81016c36fb25e81016bb6faa5e8100beea372de81016e3727f9ac1016fd6c76e7f9ac1016cf723f9ac1016eb6e3f9ac1016e56af6e7f1ac1016dee7f71a81016f21ff71a81016cd6955f36e7b1ac1016c568d5eb6e7a9ac1016dae1f29ac1015db6dfa56c1014df72b996c1015cb6eb996c1014cf727996c1015dd5bb6e7996c1016eb2e7996c1014b7723996c1015a36e3996c1014a771f996c1015936df996c1016ea61f996c1015836fb25681014fb6fa61681014f36fa9d681014eb6fa5d681014e36fa1d68100a969f72d68100a8e1f72d68100baeeb661681016a261f196c1015f2e729968100ab6a2e5d68100bce1ea59681014a36eb992c1014bd49b6e7992c1015cb2e7992c10148b6e3992c1014836df992c1013fb6d7992c1013f36fa61281009a6a372d28100ac697661281015ba61f192c100afea1ed92c100af6a56d92c100aeea16d92c100aae96e61281) (cond (Nat.blt j 7) 0x431d4c601754932b048d42e1d5201011998e17f0e955c8f1e117bb7c932a043f6dca01011d462a23ea5a32a85f5b8c974a04aa5c897f082403e44734620626a76ae3f063a515dcfe933b63aa3a00ba7328042ea0ca011d5ac2a58ca0127d3e5582ea5ca012a43785f70f87218042e1c86010f2b87c64b052a8043956f63200e6435076a798ec1da7e63b076a398ec11620ba9328043f69d2010fda878056f8ee5d2a4ca811a032408742080403b20e85656283e8403f72e2017c1998817f97f17e0985b83b6a50a410ba874804fc43f6a120100a9840048c49bcec53c02ea5d201a84c63b06e1318ec10fdca88043f6e12013aa3e6b4ca92a042e1d0201eda921905d248428100e8d0b8fec1ad13f33e93ab0790a86318042a18ca01393e8c5f25f05e8348b48c48ac3ee9d20144ef1047b182e950201547210a04021d500106053c22b0ed0752108053ec9f84146017890f83ec2ec294842014f927c0a8531806d3214a81c85d63b0403684ff06617e00dd4fb4f9d0c18841a4f8503a537d0a86538041a9c3ba0fdcb48057916e829c842011fe46db4c872a04eb6ebf722810fba548042bd14ee2230a7531805142500db4edd500fdcb4043f6e92010fdba58043f6e9e010fdba8804eb8500fdc94043f7262010fd984804ec4c00f897ecdd10c6e97192c1ba7c64b055fd5dd4ec7c82a1d0601 0x142725aa9a9a1ee55281cb7e64b04372dd60100b9750065d6992c100a975505ac255298ac1011ad1f5d2e4ca81974a62b04372dd20185c974a072df996c16a706154b932a065d698ec10dcb548042e5d5201cbea75a05d5298ac1012f45dd880fbc36e0c6015effea642905ad403b2a44100dca9405bc94a11ac1dae3299281b8ca93a05eb15e14a8cad5a88c490667740db82180404374b516f0ec7029c3ac2d5be81d1d43d6e10f26ee4675240727aa57e56806f768b74c62b043f6dd2010c4e44ce5d298ec10ad070005ad2c50cc2c43a186f6070650e5af43b828d18dba94801b81acb8c295e995915d15e9bf50f5a0e15dec9a91a819ead5318ac1b84c62b05cf2d325ca810b54108042a02e104201b4ca63a06d329ce816b046a52d374749f09c10c10b97a579caf8506300b875404ca42e150201782b7aa5c8641010a19bcd0b62b62720ad32a0b12169e1254c6810b753180725758ec1b7ca95a06d3254a81ea95219040d87e65b045a03f61d20100fdc8404047b3fd42f47a07b0b20fdcb7805afd900fdca405085a942d81ad0adac93a164caac1b43f72d6010a83ec3b65a30b9732805fa97e63b047c0eaad324ca81b5c932a05d324ca81b8c932a057ec3f6d4a010fdc748043f6e0a011a542f1a162c0b87318057fc9807e08d15fc03994d411a53f3849532a044e82ea5d6013a1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x41a81ac056b77957b4fd23552f00b9842043988914b1dd0036ea1417be7e552700dcba2040372e18107a0be6b26aa0bd0bb0dcb85804372e1e010fecb88041c4ec8ee0ed03721ca0176207a06300ea637059ad8b4b6bfa98c241ecba63907a9bd4ec185ba64a059edcc5aecef3fa994e410ae87ba65a042e994a01975a32b041d94858c2c1008895a0e999ec2b83aa5ca010ea9748043aa5d60147f3ab3a70d87218043a1c86016fc2b787ba64a061faa52810065427055ad86ed27000e642507f98842410065213041a4abc8f5c8bb2d50a41fe654290402e55181222015e92ed3b4a0e33a5e98ca8153000b9722042e5c86010650dcb72805fd9998f941c5be0e8c1d81d02dd4ca01217530a041c3f994c241015d15c93954c07ad2cc01d8c8010ba0096320043dc03a98cc1cbe632a04aac8f42e98ca010dcb21805ae3b2e9824194a632a061f2a52816e136e0610ff063973a60b072df98ec121b730a0407221be6371dfdd79418212a2fea61090446f27b484b932a0612ea4e8137501bf94813fc6e92883a08c1ab49f98cdfd7fa9882415e806500eba91051c90f11e989c2fa16e4ca81fea650907a9fd8ec10dc8528048cbea97a05431275b932a05ac49b0039951411bf20025509c143208752180499e1eea56816b92c04f24a747546707d4312710bb97a653a0588c2986e82e54ca01 0x152d459d1521cc681b4c731a06e3194e81b87c65b0436e15201008540204ddc69ee325d681b85c62b053b5b2b5085210806d3254e814755250875318056b75c63b076ffb1e810db75280405325280db8328045d72e398ec10fecb480405685e67ff63513227057806e07006c0868c18bb6a76793601380628ded44c54905d405b55675e400ba842041ac4c09b95d81829060c15c81b4032ea1c106e06f0700feca880402ea148100ba87005a6a11a833e33a2f07390d877973d09ebc18710bf3e667d5660e0016f95cd585a8069cbbdce2a5398ec133c0629c4a94c93f1b9c2845a05f85a729f98ec10f616b0f80fec7480481a885ba94a045c46cbaa7d8ec177d1723f63b03c96eb0f70a7c75e63b069d798ec10dc75480773fa9e81015a56c54dd4a44fd3cdee4e0a96528042a594e013bb2bd32300e652505b8c3729d201087532805dcf2eb996c1dcafe9b04de03b0ee3a5fd8ec10ba7548043b02e950601cbe975a050a8018bdfb2ea5a41014a55dd7a96e169c02e614813c1e05a0f90fa8f994b1dd42b45c803aa4d41144ec5f05a0f9cfad2fdcf8188be61eea5281065081f1cc4ad019819c1a02c0bd8a91da41a41a81ac9b0023d00ea63105310185a94df005235e223b53507212b2aa5f94ec112b6af67900fe63505bb019da890379a97e32b0510697613ec0bfea9753906a5f996c1) (cond (Nat.blt j 11) 0x10fe062ec18e26241690694283f2697a96f96d08808d88dc2bae3298e810ae0af4c5d019321e0b8c632a04193dec6210904f7ac32a5f18ec10feca78042c01bc3f6e1e010fdb858042c08d6e17192c10609dfac1831108909948992a919038c0319494177e16a1f196c10bd00c8d7fd99d6fc7d56a5e5f12e10b937569df02f03725d601a75c63b048842f807a10ac1ee329d2810dca8780482322355ec7ff3b400eedba2e328ca81530003ad6ac891685d7f423e7c185fb32a398ec10ddecee1b96d328ca8152d032a798ec14e12a4ca8150067e2f55f14170e50628818a9060c0182e060b01d88420146e063b48c1c2352f8748dcac1a62a622eca621904d0dc9838043726160142d56b56146dc65e63b045f4194192e1718ec100853260419c776fb8ca97a05785ae05bee329ce810dc9748053f725f98ec10b973180402e806384a917f8372612014231e33403b18cc15e800dca95072a7996c10dca848050c612a5ce8184a953a056bcec54fc6fc03725d816d0f92b81c81c1c75e0189d6a4afc2bc5cc18605b92b16760620dcb84804884036e11010db8408047876ffb2a817ac77a063e018f66e86e46b606480df5bd9a06491fd9fd036d042014341f60db87480579d78caf4032e1d41b87c63b06e1f18ac10fecb5805700ca6130421c8420116c16eb4c973a06d32a0e8146f4a316d 0x59f4891ac4032a55410eb2edeca5429054ec18ae46917287ba54a041e19538cac1e65430907b2a50e41badc65a05fcc8650c281dc6fe3b042ea48601a9c632a0403a53a3065f13b54bd3c52fded1ec19c612e98e811ea84ba92a04192073e53d0dc93280479c19684667a17a97f3dcafe6b0419e8062e818b806082152ccac14f86a0eca921904215042010874108049e4ae8025c84c1754921b04b8039c3e1d0201147b61ff99681a95c63b05efdd254c6810021d50201008752605524842810098521042ea55201eca95290406e60600c18a40659822774f963b7f400db1de5dd4ab4d80abc06e436b6677803b18dc113a6267bd7b723c2744f06380ba87280436e1ca017f77ef7ed36c0b15e84f44f01fb0618402e14901359d418bb2fb253f460bb4d08c1868b74c32b053d002e5d1812a4060ebb2a5ce417e5b8ca94a05ad068c063e1eb5fe2344818634f0268c97e53b07b25d4e417b70f901a9d8ecd8c196a061b0186acb8754904fc991b24ec6f54e8065940372994123b1707beeca972904063700feca405ee4385ed43065941867061972a1d52413ed1ad4e74e3065808dc5b06018d0ce17d08a93b87ca8753905400ec65507b1950a413f1060d938c9d06a97c32b05dec59dfc45abb194c241018b86ec021d5101060c92fc9c2a5f14ec10fca97ec5b05d903a0033062a32e070)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4192356233001de9bac18fc065ac2061d0cad69c78874b15af068a019223bc4a901d9dba9ca87cc18fb06895a98196a3304f84e4476589b002ea4cc1063d002a4c8810dba328072eb98ec10dcba88052aea2e4ca8100974270436a086010fa8218059e51e4ecb2d398ec1a87d64b04f9419f6063d818ba067e168d4ce5d398ec123206194186d2f0a8fe97a04e278e95f63b06a2dd5281cbe952a055b99d018fb0a85218051ec06ea7356b82a21bf1be1300a2064f85d04c478478878ce8837260a0112717417206b06491aa59ccafc1b80325cc4138bf12c048d2e118a1ee4ca812371210dc9728043a418ab66cc94e63b047ba1f725281063a418ad26952626b06184b9003b2dd41749532a049af1d398ec1c95e63b047e4371d06010dc9528045c98e99985d0361486015a985dc94a0419403e17386bb063d99ecac46d81832060b8ba5ab44089a0af42f95d418ea47356d067987c8720182a07c24186001ae818f567a2b0568232067ad798021d5181062f95ac3cc1f41f8183417600ef9cd5ae0182f2e66aa1b3060ad9e0ab8197b5344f0476231063a65528cac134183c2c18bc5690f1c97e65b041e81831061bc51ed97ca32a0725f8cac1dcafe3b04182200ee001d484811ebe65210907a994c2411ea0ca652805400ecd1b48aba9950a413e03fe1be4807283af469061e818bc2b9 0x42a04b018e8063897ed886e130cac1068e0edc6e036ea120142f06591e8dea50b86b5bd5db4cb8073c7221f2086d4ed5df07cd199b062cd9a007a96f72602b85fd5370639007b976c73a7a86f60a3066e88065ac02a191010688cd5d31802a5d4817280dba758043777ecba769048fc1c88bd2f01f97d0ae018bf53201d9c1f8196624f0b9752805c90bcd2069bcbf5c98cf1bc019b400ba973048f9a3607418b6150f447c21a052b1680018bb0675fe85a974a041972011993d8fec195580013f3e8b85c32b052d01d807ab7aa463066acfdcffd43e67733f800a874407b190824100c643505fd401d08081061b02a1c82015e4010f5ce41936064e1be4cbc1c0574c232174ec97549043f03f418af065a43ec18b31b0063c44a04a9efc9caa2d9528126e3be0a44350629b197f8ec101c8c1a3e2ec064d1afc1b019a322d1320db8718043c50b18f18e18b898c1879cb8e62b0725398ac14fa1eea3252c15c36ea1e0187a932a040432068dcb94192b6b8065065f120fecb78048983fb2ea0100fecb404c98cd6e325ca8100ec93504186c6af061eae1f0cac13e773c0dba85804eb83faea2013fe24595492ea798ec10fe33785a931a041a39064a418ed0db8518048c96accf95944886f836e9d201061fc1931ba7e65b04c94ed6e31d52811b41a01a10db7548040422061d47b16c0186d) (cond (Nat.blt j 15) 0x49ea12e54e817654742624b7a75b63b049d908c369d5201dafec7a040067e99bc18f2067f18f48ac1abc067f92dd2d403f6e10146500fdba404eb6a12d8ec114ff46fea3725e8163d46c63787dc95a050b48001ab65f9060e93b4ee818f601ee1722a0cd954b10a42a1502010019f106acd7d80325d541ec97529043fd09c18f1ec9521904ed21ee54a81060cc0060f9ec52d5a067b98bc7f419ea0619819ec06ab819e60e87bf237105a8bb98ed985d3a7223069e402e61001063e5ac0188fdd7e8dbd1c02a08420106089fa5ab439c0060ed2c97067ad8b07e9ef08d028c3941a2f1bf061ec02e988c1067881aa6067901aa8067a01aaa067b07b0fcae9318ec11fa3f30dba408051adf96d3260e816fe0087326047ec31be066f17a41af41e7ec6510905e999f8d9c07a77e106a90fb07c036e106011f41f306a9c19f40621feba9c65b0485c1fe12a5ca811e71e8854a62b07b25c86417227241fb1fc84a731a048807f1ba6e9f18ec122000dba740428407b23152a1ce810a875380436e9520100a540205cdaeb2616816bf3ef1f21af011f02bc19e673872c7221fc341a7500b843104a27006c1fd1c6d95c4ef2ea718ec1065acef46947e6d318ca814351d4ec1aaa7af7a91a916f1b34335fb5b51e3175063c836e1d601ba8c65b054c42a14ca010668c6a17c87ac04751841f706626a (cond (Nat.blt j 16) 0x51e4b80036ea1016a60609819bd065a41b67069e3b6a10a41063a93fc183f3eb06e801a72069c0fd1acdac58473242e1d4e014373f67ee6fe0b85318050cc1837060cc19b6101976a84e63b0721798ec1243014a06d03721520185ca63a0407f9601837069a1aa4f3b200dcb820403b2e1417fb06c999a53d4f85a959851f0c18ec9da87e65b04d8590658de8373faa2810ba953807aa7d96c1014a9fc8eadad0193906c8599002994d416a940eec196031090cf13ff6a7f9ac1b7ca65a04eec69edf6a568106697b2a54e41014899e91c58d8b060a81a3b67c00b87420419a6068f19f418b406da8ef80215048106be5ab0192d984c63b052cd8eda841a3f069b4ecc03f6e941065ec03f6a1013b33e93e8064dbf99486413f93314eeeda953906df7256811acec954190407e212b069881f41a2f0642ed082983f9998ae4006281f84182f07c068b81af006323a2e66336a306c98eac4a8bb01a674ab661068c889018e02ea35b395064e0fcd176b84b532a072d798ec177306490b9c1a2e66f0dc874805500a8740046627a87b95b0721f996c146e0da8748076bfb22815354240018777b8060981cc1a2766823600ba877041a24648c0af19e418fc06b98e2e25f773f84b732a041afb3a00ff068f12818d81a271f9062d4afe152d8ac13e12e54a8120192b32d00dcb7404d91d52d8ac1 0x41a000a51c18a443c5b06b027907532302a1718ec10692b801aa57ac1910e4182f780067fcac94d818ae0018f04a17230619419fe0018bd061f81aad069bd7c002e1d1014a5739067a01b7e6fb4a2015d01b3807d741ab406c841b2853c42806db5e6e27206a00618819a17e44b42fb4cb80590bd83061141a98f2d320ca8106a91fe419e427e322015d15c9bf8197f0668c186007b061e909819e5065ec1aad06aac1aa356a06db41b67b74c63b050bd09c7cc19f2061cd1bdbbd1c9ba5a941c13801a96a4ab8e981a1f94057006da41b346fc065f52c0bdc19f567c7e06ac722079538061e18e8bed1b0d06db5bb0180a06aa41aa16ea74b832a041b6407c1018712ac46d0662216ed7e3954e63b051bda881f8e8f6ffb2281573423015b818686f8065f50a81b656a8468534061d019ed061815d0193742bb4ca53a05df5deca8d1a10faa5798ec10ca9758061f2a56816e64690159c1c01b2b06d81a8d18d5edbcc19744a72ee52f7ed067809c8c27132b5419e8066d83fb2120162484ca32a040069fc1a697eab5ca94a049b89b40060b01acb6b0060c019e706c981b3b67e6ee52a061a953f658a7fe7e8066d419b3066ec2e1cca0126c43d3b21398ec1c87e63b04bbb2e3996c150372106010b85328043721d6017b1257d4b075410805c80053b5390608c188c341b3206bf5b941966))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10747aa3620f053a0090e806a065c8d00ba843041af77380ec1b9063982f81af106ed5cd94b51c96d96c14f91d292e1ca8112ea4b873a0692dd4a817a51ac6bb0e253406c8cbd44969ee54a810fe0019fa4b506ba1bcc1c20079fe6510905f880063e5cbc38018bf1402ea1cc106cb01851a818018a85765740a86528054a97bc18eb5240babadc98a0569805b3061f42f1e57b07c0607419e0499f501d2bd78579d0ac1e01a86062841a600608c26e73cfa176832f150187f47a43606506bb018390689139cd880068dcf741edc192b97981dd5e818ba4b324306bb5cb9cc164b0a85e63b0418af480578062e0186c060d81a210704e4a87e63b04cf90001b37061e02dd96cd2c1dd80065322052a57841c96dc2e94ca0166c062d11801b3700ca96205f9daed5a4f0638470ba875805ae12941a81826061981ae506aedbf152e8ca8172506df90c4ae418a3a5c973a04bdc37295201329362cbe985a0418b8001b6263f6bb069800063a01b418ac060e81bc2061c8ce97d819fd4e006af5bf80062ac183906e7f7381b7c56b068a81e9afc19fc47f066e81abc07b6fd112fc1e005a25a40ab341acc066bc19b33c1ae206dec18aa436067d419ab06af41abb00fea65055cdbec3faa12010a04bc062b12f49009843505aec285fbc03194d412ae6fa0ba85480450cac0bd82062066d81833072 0x1062e9052b4be53a3656f46fc72a5ea5be3611d6ac3f6dd6016a56f706c991b5e8c3f6c860129db01b2f069e4b7a60fdb54804c999959a5ba5e8cf8e1724ca81dcfe98a043d4006480196b063b81c84b4192c06380391bd979018aa06de9ba089889c8a1bb94d0186a4f6062d11291fd4942e36ffa62810e50e96eb54e06c81df476f100ba73105198869cc28143f4520dcba58047c696e1d28143b06c981a7054b832a05df0ee9298ef400639d7f418f9062e53bc49819250bd3386fd5b1334061e4a0b875280418b600b8752051d836dcc60100db75404743c0db521804187a364b5c972a04000b7425059c41bfc0c0063c018be0620fd063f01bb172807078b062c018a4061e82d1cb81a6d429298a18b02e4183c42a4275210db7218041be3779061cc1a666b76bd1fa00a82120436e88601142942fc385ae6eb20ca81b7c832a04372e9e014710c2801aed015bd28e9ee1528107e06bac05eb0f4063cc20629c2adc95bfc1d91fd39c1a3e7717774f84214222b95bd637325017a947620f3063c81afd5391c25e2315a819f739dc00064f818b306be81afc5c3c818f1443b94c9da402e1c901302e0842011d59df87b2ea1a415a2368063f2d3260a810018ae383b41bc197748706bf5cf83c86fc1ba173c5337b006bd41af75f85fea4b852a069ee14a810dcba48055854eb2eba62c1) (cond (Nat.blt j 20) 0x5695bac1b36009843705ce0ebd2bc02150d81009853104e9216e98e817a1fec953904ecc1a2d064f8372552014b77ff060ad2d8bc01ba6ec9f63b041abf019b41937312065943725ce01063a0e9c3d44fc19746340f76a057156756d7a62465691311230f30bc77c62edbfea8a07fb2a5a4112385ca93a043b21d2013f77e206ae41ba100c062ec1a7e0dc953807b27d96c1009ec8f65b044c41a7a128007066a998bfb190a4100566000fec650400c192600206de80066cc5941964069127007653004c094dca00196e1cb401b751630658819c49418f04fa0ff5ba0ee1280d7d803726181065bc4a4da5ed400648858419600a60a306500a8752047ac407753820d06dc9ed4b071d01bb8064c41a325e3ba7c62b046e16bd52a1ca817ff005281b67070ac4f5bf9ce292e0ca810608c00c806db44ec193a7c3f418e80a006ea01b7e0bd070ad39819245f263c7a80659261398ec17230a63ec0ba52c0ab064ac18ad0aa00407e06e993901a39622097b81f41966018bc306a881b62070981b687a94e3068e18844e189c1c78068f0193707d7065305af5b007407345cbdfe42950420133e57b7f41740019a2063dc4d81935694b81ec2e15ddee42ddf8c1bf306cd01b326bf396b81a17a4de41963b5c984a0400649c197262b134064cc18e70eb061c41e58a8b875a04f063908f13f018b0 0x152d06ff418fab7ca32a065728ca810b9521804197d096a13e5bec3c40066f89e6dd728ec156843f6af0019bc3f4434b8ca75a050e9d52986c156556701afdaf59ede84fe13e01cba009542505a061b135316f8101bf3072d4252452333b063a81aa90019a506684ff8036e10813ec70f4006b907e6bb066d419a3073dbfb188241073a5df0fcc1974064f81b29ea6210904193b5a953d0e052b53fb5ca62a0549c306cd4eb56d01834975c62b04acda840079feca60907b2bd8ec10639ad728ca81014a4bd0e52501ac5abc1979065d4fa93a928cfdc036e1c813a23e0060a03fb61e010d85328041be5d8ec95a04192b954c63b054f4cf0eb8cd41b2b0019bd06e0713b9060945e43d84b5adc1ca606684ea0efc18271018d484192769b060e5406f8818230819b1756a86a54fdef5b855b8006d0729419a03be0c188ee018240f53fd1540085324040006543505f8dd841b3c01a99a90196a067069065b81c31070e0197a065f0e8c18224613bf4bf072841922063e1558b8e55298ec1060cd484e06ef01bba3fc7fd061c4025484c13ea5befec92190613724a810fed848044065b53d063fad8ecb7a04df8fe8884b752a0543e03b101eb9bb90d400659418019694e34f03be0d8754804fd6e32a5681a75c93b04fd8eca7a0406c18fc06b9cbdc9019dd9d419bc064fda0e23a57f10f90fe)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41c6566d4640689843ffca9753904febfb14c24156253f001ab40689c1a6f72d0a965480419f87e6070ac18b86695635fc00eca90041baa06ea01ba40c1bbe5a006df81a695230ba6318040069c9ca43b01a230eb0076540056bc18b05220ca65480465365ac53837001c99c903941a7d0e9068806b403a994c169cc4506cb01b6400e6534058b018ae062e018b2063e0192e067c01c391ad5ab3b42eb57a57b0708c18b06614383e5f29968106e881ba0feca639041aeb5315a76d4cd4d80069982f8391bfc19fb1a862f43a77506fd15141c77071c7fb260a4122098c632a05e8daec1cf6074e81bfe070d019a5d318ac1066e18ed7b8fcc06fb0698819f706a9019e5067846918addc41bbc0a8065d50d9ca52073e01c3b0736bf6b95a8401d3a066c4196f075882e5d4e01301c33070c509c1cf5061d01cf3061f0019485c14612330065103050edf46c07a18361d4e01d8ec97a041b77974c63b06a5f196c1633002e1bd403b728416fa00feca5054dee3294e81062c00067ac19ab06da17865f194e810690ec97480406ee6ec068cc19b63fc061a0191ac11845d57f1d881bad079065995e5aa84e41c79072801be1009842705ebd099499be403b194c10739d588196871b06face0b95418041ecdee57298e8100a9535045f8dc81b68066ede941ab206a8a54e982c1063d159d5a47429 0x15bc3b4a65e32b055915e81aba95a632a055dc325486016a4771063cd5cc1c660608400085425046fc1d6e5b7001abb121068b048dd901a3e52c06dac7b01c7906eb418a4081a3c66753566c068c17ad98018f8071b5fd94f418f006ad41d69573575001a3d76306ae84891075b01c7c071b81c6c7fb5b50c1b6a52b66b063ac1bac068bc18a306f998fc18e90b8521805fd14ec18ee06acc1d67571573001a3b06a99cfc490f075a81c6c7f95b3074f93e01c7a067ed8c41c6a1e866f47a7ff7b5070d01d419bf1d0d83068de5d718ec16fc63c001aa473d0688d1e19b5ecc1bfe341d68071e01c68074f01c6a7f74f65b17fd1e6070c81cc19bd16a5318ec10608019e2072d10ecdcc18e6066f839dc81be8b953a8dc8036e14815600fed858041940068d5cec1a23066fdff56a96d15d019f562b066d41ca506ee9fdc400ca972058d998c18e2066e838dc904fc59adf298e8107306c88196b001a32738069f43ec1a207f46667ac070ad5c419f26285bd6294356fe068b875e906c850e8196a52985ba32a065328ca810e852180617b25281001a757337310f2068b41d2e394fc8067fc356c46c62d071802b01d7867046717a064ed88d0a16a25f298e8106ec41a6e001a7a069cdcbc3c01ab80f4068acc53d7eb070c06067f4a5b800ec657046dcf941b3706dbc1b2d567062e818bc620) (cond (Nat.blt j 24) 0x1069e9000ca936041bfe0738403fb25411c1bef53a7ac5b9075ec021508c16230ee625071f99c97f9881a803536121f2996810ea018882e9ef41a351a4001a7677c7a8078068d99b17c41bf35f20097532056b97ddec42d069d6bc006afdde81af1137069881a74068d19a819fe7a607611aa1fb81c6d5b3601a72072e1a899f56d56e01a6656b56c06d954994f5ab01ca3071e5aa4192e064a019260da954805881ad96a17f97b96a80194c8c15ac5ee0b1004d81aee134068fc4e9ddd5069bc1cb506df81bb667f1ff67a0698c1cac56906fe818fd5018ff481ca006494e07688c071d819236b4069d4500dca96041bf30a40c19a057008552d5fb06b9d5b15c95d001381340a35a106d001afb069b84c41a3c13306bac4dddd12069b01b7b67c069819dd5981bf7063e91063f0f071f419222c1d7f241c7306481ac4032a5cc106fc02847ec1ca85aa66306ec81c265e806f981ab156b06a001ae9069b04c44bc1a3a772401a6a06de59d559002e1d4c10628d9e41a3d06fd018f73818f9301c7a063fc8075f06071c018fd00b9742057c41baf065b10807e01ca506c00e653605de5e955a81be40c9532806df254a8106ce02985e5684012b0609978ff99506417770049c1a3206b85da81a6412906dc59c81a3606fb418f01c18f2141c73063e0fe94c87c81c7f06ecc8069899b54f01c37 0x1075dc18a063f63d072f461c1dac068f17dc1db9064e0406aa9bc04b4032a4cc100ca931056b81c394bf0ea66d5697a2001b2017e06a8c1a3f065061f41e4187b062070a951daf18f18e81cba3fd073edc06badde48f418750065437041c3100b93240402e5c801076981a361aa324ca810609c18e500ba872052dc9e56a018727e84b9667001afa06abc5e01af7069f41a6f6a5073073d5656f06b95dcc1d600759c1aa96bb068e5f061d418776e31be072c0192d6ef3880768c1a35068cc2e9c86011e00ba8218069f24ca8177a0e053f5fe6e437e6e7069f9af559819e806ae01c290db8208044d1a982e9d46017ee5a10075211046d8a6a2072e18d58cc017106bc01a7606c073b8f06af9db019266e8074e41d6006a881a686b4068c98061b8187074a972a05ad81a795610678418b9070902e1cc201218730a044b81ab10ba7528058ec1a620097525059f9fa55e86c0467c072c98bd8b407745a81b4068a0016a06bb1e9c1aa1069bce076d83bc1a61677068ad16b57f9071e01941867062841ce7201ab7765074c81d39069eccf59e01c3476d068958e19f15e06072c81cb062285ba74a04183857f00b975204029d09c162406dbd7f5c86982c1071f9a906bdff407a2069f01a6a165301a3c672673766061901a2606006188ce01c2f06881da18cd9dd5d0ed95d938d79c1f97dc1bf9))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1076ac1aed06bc5a914fd5b1756e069d44c4197517d5b401fe01ae05c1d2d077bc2898c41a3206b910094e51d58f81bb3066c8006df9fd41abf1ba3d6074b09fc1e30078e8b066b42d41d3707806c9ded41a3106b8c1ca2069bc2ea0c60100ca835041dec071e8192f520181d2c065b41d2e6ad00b8740059d4406be9ee9ed01bf71221a906bc2df2a4e810ba973805bb81a6c065b87ddbc41828064918941a640709cb9cba007f106de1fbc6d01ab507b401d200779018e54fcfec6219041d256a800db840045bc2b41d2f1c1e26fec9209041d27068a01aba071c41968071e41a662760789c1e31fec6109041de40749019657f7062b58981b81afd7ab075e01d7f06b841ae56785335604bf2d58ae1724ac1537069a00254c9c10659d58819a5952a61b056945b807e706ac46b1fa48078c01d220688c1ab5071b0196346c071d01a61073f89c41e22078b01d200658429dfcc3f81cc18a9062ad8881ae1440324c90162d202e48420152800ca923041c6300ca976043cd8a7faa486417aa66f52a537b8c953a044881a3f01f881aaa7ee0a006c0628818a45fb06998a069070c5c38b6e3076c198d8ec1a6066163c631073841d7b101dbd064f0500a932004f881c2e00ba923056884bde996c99c5ad40077a01cea631061dc07be06a98685fa81a6207c068061f81941c2d60a6bf637638 0x10bb068d419ad072a9bf41d6213b6a267806dac1aef66800182a06bd07bc182c0ea0b6063b018ea66506c905841838060d81ac1e73075941d630758419a40788cad01e65079bd52a24146b26e66ad56d181af83c1cb7072c41caf07007106a901966066981ca906817a13a0b52108059bc19f5101b317f1060f41b270b8520805c981a7622d064f026a02ff070fcc80006a94af9bb1bb8056e6b357b16706606a9001ea06bbc2c418e5066074f103d5a01d6027d0e50759c2a01b377e5074f8197f761060c41db2076e41afb06bfc1877064cc706cb4257a57c0668d78819e71aa068ac1a795a5065001aee6ac0788402e150c1548732a0402150d4100db854041a7206ab040c006ba47902fc1d610a206cc5efc1801d38065e5cec192d061c41d3a0ab062fca2776a706be4a9cba8afca8c1ab7069c4197bb5c973a04183c0db53180407fc06b98785d074d42a018bc1dd2e8ca8167e074c81df4074d82ec1827060a54d81d3d07e06cb5eec1ae9072a01ca2072801a75064dc1977209fc47e3060bc36732f2a8c953a041c317bc2f212a006f9f841b21069dc4ccb94a81eec4a46c01af76e06f76be065dc192d6fa006f41ae206af99074cc1ae6071f41974072941a720a4074a41ded063b818b8074bc384ba32a04b17953a077c01d30065c42dc1823062e41d3907a06ca5edc1da4) (cond (Nat.blt j 28) 0x40075a802a151014a00f2079e4006e948b98c1ae419f5064c41c760018bc063e019a4074940788b1a06006e8c8a81b35078d91b4192f071d019f1524141a21079d81d760af067d4ff8ffc363a067dc1d66098f98b818ff067cc19f9075a9fd11c51f418f701922b7c1c73068801da5469423063e91800608a9e06ccc8b81869071c819ff075c01da4067bc1d625ac067d508818f743f26aba8c63b041b7830182306ca8006f81a22806d8d6701b3122c0619d1a4192b071c019ed520401be206aec02594c0150d00ba953041ca6065ac1c3c009730305bb54d1fc419ee07595ae019f206988c43f2ab1cdee12a54a815a63f106dcca8e92e54a81075d43070ec6a87b63b054d82e5bd0006bd1981bcee3194a81001b284488c183e4c1d75074e418ee4643e5fec6309041aff63d00a721206eb194a8126b001b72241b243c19b2065b96b81f9fa95f419ea6296b3067981d3b074d419e8063a802a5d08143f4347e7007e47f418382c1b2206dc10e818fc071841936064f802a54d0100b953404025d4c41062fc1863074f803f995416620719c1ce95ed06edffb194e415a73ab5764396223f9066fc1d2e00506cb8fa80101d7d00506be80372e981003075e00081daa001b7306dc07b41b281f1060b83b01b260b873c6670d9f9ca01cf9123074ec69c1afa079cc1e6d76b072cc9d7f9948241 0x123dd7eca5a0499035d4c601260067b40070c41ba206df81bb40a90ad27d062e1ab1aac02a58c01077b81db206cf52e92ec1ac1a41952f4e3cd07b901ee206dc41b3b591b87f10e45b81db87ee4b266f2431e9f18ca8114b98186407b241b76002a89e818b5079ec6f53b05ad08698c281074a0b8c1d680790a10029c9dc18b2079ceeb18ca814cb848699428114306be84061801d29001bab062bc2909d01b6b7a106cac1b35072f01d2006dcd142cfec650905abac653a04183b07498183d06bdc5c08694c28164af08fd2001b7506dc49a818ab0a027067f077881da667e06cc5f75900dba82043fb6a2014af4e918193d16685dba4a05d6a4ca8143b060c01da6075aa1769d281068d01af2072cc1cf73f71b221a430a0522b52382c0062909a41dc1ba007adc1d7310ff0506ffc1daf081a3a06b72d6f8068b800760628c9a01b7f07806ca41dae54a932a050901d6b07ad41d71fec652904fe42a54ca0106fec1b3c77206bf01ebd072b41cf11e9ba5c63b06e9718ac10da532804029484812acbac932a06eb1cca8122dec7f63b076bb25681daec75a047b9d5318ac16ef6ff075ddeb51c4fcc18240da7318041825daec97a044dc023406be419230638c18ff201d7e074f128c7b81bf64396a106286a2e55281068886dc1c7b06bd8025d49c1064d41af34a76e2060b1b96a1ed96c1)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x41e3f07c841e3b73e06eb01af806af81d31077b87c93b06dd724ec167667d06ca021d4420106dfc1db46a136a16100c983504192e952c61b042ee92e54e810bc47033e4ac47d001c352be2e2063f41be72e006f8d981bc1bb1b801981ef606aa41a390689c1f3a07ce01d2c074a81d267f906dbc1cfa07d8819e1064ad0c81d3a133764437067ac1ba306dec1b71078e01e30428069e419f150cc148cd061e81a31244676a85b62b04546238f1c2435678062a418ec001be57764f9141868001c3206f90af41be06ed6bd078d41a76078b41ae65a966806ba1d4ad86c1065a5dd036a15201b72c61b049a4db72a0490018f5070b4ad8ae01bbb07bb9b901aa1073f81a317f10648d0bc1b73061c81a29074889e4369d4a010a87528059bf6bb2de81063881a802b406edc1e2a069ac1e24a75b62b050ac183f66b3ff421daecb8a043fb692010feda7806936d4a81064cad4b186c1002f818ea07088aac1bb42af0ba0bf62d6b9069d81cf3066b9cc41b7007ccdaf5ab41e25069995bc1e2307b8c1a267e6063e10901b3e06da01f2507cbc4801aa407c9c1ce743a233067d01b3c00cba85051dc1a3784a732a061294ca8127eba7c93b06e9724ec14e04790dba5180519a9d318ac176ea54c61b045ba2c61b055288428100a5211055b4182e068dc00b306e91d36e8a8184dba2a043fb5d201 0x4517707e981fa40076100041bea84a630a041b350a871080574ec37e071b80073981ce82fe0709c1e7606adda959a81d26079c01f34079e01f3a07e983cc18532dddc1af707599b14df4cf81a65a54b62b041bb806eb80325cd4132e6aca4b732a05abc1a286b1538069c8012d073881bff0739019392fe12e1280ef741e7206acda84706bcd706f842b1dcc1d66079c19985b1fcd9f45b4aeda91a9c1d224a907cc81e6c079d018e84ab4af1139d2c99e25cb186c106ed098c361cc601001c20073841cbf064d8bec1bfc12b079a598c5a418e5141a52a03b1a079bc1ab067e101af0501bbe0a97700758cc1e8728463070e9a841e7107ccc1c664e04b54b73225c03260dc106fb52dc1a370629c700c8535048001cbc2f812806ff41bf9064cc1e6c06ab59ec91e50e95d9805999f9a85c951801c37079981e6a079b98f82c8c4e14b500dba4204dc802e9d441064071842d002a1d581062f52c418a106b981be8074f418a20b26620da53180436e14a01daec85a0614b186c1001cb412006fd4bc0192b0e13c1e6406a959cd9d18e04f99d99e55078f81e6207999d52dcac1158d52e0336a070e818b767e07d0f806fa01a640a873180402e9a4b932a041a6f067ac1b23075a00072bc1cb12eb06498b9c3e41bf00fb0bc281e3f06a819b99bd8cc4e6dd718ac1061d2dd7186c1078dc1efb) (cond (Nat.blt j 32) 0x17e800cc81c3d071bcce0197308c3741290772418a1079d01b21068941e7a06ca5ff01b276e85794c1c236f3070bd9a1af5a941826064b41c25201d680e606ef4491b99cb01dec001c3c331161065c8ccc1c38337128481bf80762018a0079cc18a900a9746041e68078d8a372070b41d7e075e81de26bb068d4361cca01a5b932a0436a12350626e423606ff45b836948601079d419f206880a909e81bee27906084c841865001c37065b4cc81d7a1230710dad8d070c4381b841bfd6ed6e007799c99ba41dbe195cc1bf34f8066f44881bb723056b218530a0419387ff2ff0618c0070d4196b32c115c4df8b06fedbac1bf112106f6b34f4158914d01ae506894f9c1aa507cf41af106d841e6a078d9b801de406fac1d78075d0ecdff99f41a2f065e418624f6572a7b954a041a2c5732e1a8dc95a04032d065a04f4806fe1ba01bee0fe06c11ac13c402e1cd016200688cf8c1aa106bb54d7fb1952416bb076fc1d735334f06784f1001c6132a06594507084183706f843ec1a42071d5d6af075c84a41aeb0709c1920001cbd070a8c8c4e41c600fa101bea068061c81e65061ed4fd59d5a02b836ea0a015390ba07cc216a4ca810ba06f8957f563d079b42fc3841bfc0ae4e44f96370b4001cba073a8c981961074c84d81c2b0f70650ab079e81e78079d19b81abb1746a97fb6ac6a66af (cond (Nat.blt j 33) 0x15b20057002a1d081004066d0de479c0101faa00406cb00141d3a6be00407b8c00c1ee800207ba40066b5936e696372072a46881c77071a41c3346d06b9c1e26241fbc076e81db6077f8fd41aad069c419e1065c56d0d80206b850a5f88c06795f80eec1f7d062c01c2d060c0ef0182e3bd07ab04ccf88f800073ccdb419ac6521a1371601c76201dfd071a11b01db906ab0197033f076d41a70062f01c323b13b2376071981827560062be9ee4ca813b607aa01b25141c2d062e05c21f24ca813ba36313000fec8504eaba1fd8ec13aa067b01eaf3b1060b8187d060c000669d436c0728d334a071c45f0dc54eceb01c610718c18790c1df8467076d01aa7065ac8a9d8cce81c7f06fb41c2d5af221067a4ec0187c060bc1af307ab81a393a8bac972a0548ced8e98040b36a066951071bc5e81c6146506fac1b2b06cc418b200a8722041f6a0719836e9ca01167081ab7062901b3907aa81a353a40f35203b33a3001cba381c3e46206af01dfb0c02e615817f94662297b707cf01be900c34d841c3c46006ae81cff066d0021d4c417b67b5002079cc01c1cb500b98460401c43e600716f00dba86040145b51840102074a800d0840081c7d001c3e333071c0ce4197412a07850d37557a2818a2079d4306be81b22068981e7b06ca9ff41afe084e03841c36077a4192f078a41cf7162125135 0x10020c1be200306224efc009e06bd00081cb942f0187c1cb40740611e33116cecc18920752c914ee4197d0659c2f41bb81213ba570065eaeb21d68117016f073941cf1064f82ff6bb262810e0985c63b043801e7c003067a8ebc88000c1d81ab30040a0b4018ea01df0005067981df30040a0800108064d8015606d84011506de001019c02a1d50100206b0638000c1af2002071d40062341ca606837d066f060691b153d06ff0506e99080ff034242f3068a0196a066801bfa065b17801c30130bac953a04dd419e700b072901d7906637f066e840c1ba43fe3fa07fa401d8c401062d01af31a72640659c196901e072d0c08de4194afc1f7353906cc0192706e91c98193106ce0fdd2f419ec0021ac))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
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
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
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
