import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,true)],[(2236,false),(3021,false)],[(2236,false)],[(2237,false)],[(2749,false),(837,false)],[(2749,false)],[(292,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4007900cb87704007a00e98750400b100ba9660400af00ba9630400ad00ba9610406403a6194101700c98610405429c02e6194101300a98610404c03a5d9410110a100b97650403c02a5d841003f40321d941003ec02e1d841003e402a1d941003dc02a1d8c1003d402a1d841003cda00987650400f1600261d8c101300cb857040500261d541012009875304006900b965404006c00b765404006a0097650040068008765004000000bf04036e11410000002bc100cb847040000001f040261d141002e0021d9141002d8021d90c101900765460405c01d9510101500765420403802e58d01002b0021d8dc100f00765360403401d94d0100b00765320401002e589810000001bc100b96240401001d949810000000bc1007652404007500e432504007300c432504007100b432504006f00a432504006d009432504006b008432504006900743250400670074323040065006432504006300643210400610054325040061005431504006700942130400650094211040063008421304006100842110407c01d0844101d00642150406c019084c101900642110405c015084c101500542110406001cc8481016006321004050014c8481012005321004040b00432120403890043210040000000f04021d80c1004004210504000000ef04010840c10040032102040000008f0400001fc1 (cond (Nat.blt j 2) 0x42dd95201007d029d95201004dc2ea60e01005ac2e5d4e01007a42e594e01007b02dd94e01007a829d94e010058c2e5d0e01007842e590e01007901d950e01006f42e594a01007802dd94a01006f829d94a01004dc2e5d0a01006d42e590a01006e01d950a01006c42e594601004bc2e5d0601006b42e590601006c01d950601006a42e588601006b01d948601008bc36cc8601008b42e8c8601008ac2e4c8601008a42a4c86010089c2e0c8601008942dcc86010088c29cc860100884398c8601007fc2d8c8601007f4218c8601007ec1d8c8601007e42d4c8601007dc294c8601007d4214c8601007cc1d4c86010059c2e594201005a82dd942010058c2e590201005981d94c201005901d948201005881d944201007942cc842010078c28c842010078424c84201006fc20c84201006f41cc84201006ec18c84201006e414c8420100000017c100fedc10402403b7284100900feba10403003f6e94100a00fdba1040206ac03b6e9410061a900edba3040100372e9c100000037c100dcba20401403b7244100b00feb95040505f803b6e54101400cba9404048032ea441002c05e003b6e1410022800ad17500edb830400ae00cba860400ac00cba840400aa00cba810407803ae610101c0a300db98404068290032e610100800ea98004018032a610100400ca980040000003f0402ea6101 0x403acfe542190403aafc542190403a8ec542190403a6ea542190403a4f9542190403a2e9542190403a0c95421904037e985421904037cf65421904037ae654219040378c65421904037696542190401e4edca9090401f3376edba9090402af1e0edcb8090401beedca8090401bcedca6090401baedc96090402a436cedb8609040271ea9760904033f1f1ed8760904033dec8760904033bea87609040339ca8760904033727ee9876090401aaedca4090401a8edc94090401a6edc640904023de98640904032d27498764090401a0edca10904017eedc91090401a6eda91090401b1ed9610904026a987210904022f9862109040324fe42109040322fc42109040320ec421090402fedc421090402fceb421090402facb421090402f8ea421090402f6ca421090402f4f9421090402f2e9421090402f0c9421090402eea8421090402ec98421090402ea97421090402e8f6421090402e6e6421090402e4c6421090402e296421090402e0f5421090402bee5421090402bcc5421090402ba95421090402b8654210904017b0fda9880401790fca9880401770eca9880401750dca9880401730fba9880401710ca985804016f0ba98580402280dc76580402260fb76580402240db76580402220cb76580402200ba76580401630ba98480401770b975480401f50b965480401f80d765480401f6)) (cond (Nat.blt j 4) 0x100ff1393b6e0ca410138bb6dcca4100da7b61cca4100ff3e61cca4100feba61cca4100fe3261cca4100cbbb698ca4100eefe618ca4100ee7a618ca41012a4fc261d8ca4100fba61d4ca4100ece6194ca4100be3b72a464100c9d2abb6ea464100bd3b729864100bcbb725864100bc3b721864100ea7aa5d8641011dcefba61d8641011fbb6d9464100e87a619064100ee261d4c64100df66194c641011abb2d0c641011a3fa50c6410119bb250c64101193aa50c6410118ba610c64101183a9d0c641010fba5d0c641010f325d0c641010e8e9261d0c641010e3e590c641010dba590c641010d3d950c641010cb9950c641010c25950c64100a9bb724864100abbb6a4864100ab3b6a0864100aabb69c864100dc3a61c8641009f3b7188641010bbb6d8864100a8bb698864100ab7b658864100cb7a618864100caf2618864100fecd8a61d8864100a97b654864100cfa61d4864100c8e6194864100fe0ff3b6d0864100fdbb2d0864100fd3b290864100fcbfa50864100fc3b250864100fbb7250864100fb3aa50864100fabaa10864100fa3a610864100f9ba5d0864100f9325d0864100f88c9261d0864100f83f990864100efbf190864100ef3b190864100eeba990864100ee3e590864100edba590864100ed32590864100ecaa590864100ec0ae66190864100eb8ea61d908641 (cond (Nat.blt j 5) 0x1010fbb72dd641010f3b729d641011ad7bbb6e9d641010e3b72996410119d7abb6e99641010d3b7259641010f3b6a59641010c3b7219641013e978bb6e19641010dbb6a19641010abb72a5241010e56f3b6ea5241013d509bb72e124101093b72a1241010cd6dbb6ea124101083b7299241010bd6cbb6e9924100ff3b725924101093b6a5924100fe3b7219241013896abb6e192410138fb2e1924100ff3b6a1924101693b6dd9241012a7aa5d9241015dd0a7b61d9241015d7b21d9241015cfaa1d9241015c72a1d9241015bd2dba61d9241015b52d3261d924100f83b7255241010a15cbb6e5524100f9bb6a5524100eebb7215241012915b3b6e15241015abb6dd52410129ba61d524100ecbb719524100eebb699524100fafb619524101197e61952410118fa6195241011872619524100e9bb72a4e4100ed54e3b6ea4e4100ecd4dbb6ea0e4100ec54d3b6e9ce4100ea3b6a58e410149faa1d8e41014951b3a61d8e41011aba61d4e4100ddbb72a4a4100e954a3b6ea4a4100dcbb72dca4100dc3b729ca4100dfd48bb6e9ca4100db3b7258a4100dabb7218a41013f3b6dd8a41013c4e8fb61d8a41013bd0dba61d8a41013b50d3261d8a4100dc53d3b6e94a4100cfbb7254a41013c3b6dd4a4100d93b69d4a41010aba61d4a4100cdbb728ca4100d953a3b6e8ca4100ccbb724ca41 0x1018fa1ce50ac10188e18e50ac101bb990e50ac101bb150e50ac1018da1e550a8101ba150e18ac101b9950dd8ac1019b9b910dd94a8101bb10ba5068101995ba90ae5868101b8e1daa46c101b9a10aa46c101b91d0aa46c101b8990aa46c101b8150aa46c1018821ce586c1017fa1ca586c101aea10a586c101ae1d0a586c101ad950a586c101ad190a486c101ac950a486c101ad57ca1e4c868101acdd64c868101ab1509d86c1018a9a890dd94681018a1aa109d9468101a99509886c101a91086e02c1019f61daa42c101a81086a42c1019f9086a02c1019f1086982c1019e9086582c1019e1086542c1015fe196502c1015f618a442c1016d21e484281019c1085d82c1017b90dd94281017b085d94281019a9085942c1012e3b72ea641012dbb72ea241012d3b72a5a41016852cbb72e1a41012c3b72a1a41012fd98bb6ea1a41012b3b72dda41012abb729da41012e58f3b6e9da410158529bb725da41014fffaa5da41014f52b3b6a5da41014efb2a5da41018a51fbb721da410189d5a18c3b6e1da4101895293b6a1da410188fb2a1da410188772a1da41017fd2976ea1da41017f72ea1da41017ed58bfa61da41017e5581297b661da41017dd4fbb261da41017d54f37261da41011a3b72a5641011dd7ebb6ea5641014cd193b72e16410118bb72a1641011c57d3b6ea1641))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x101a8b72f992c101a8372b992c101abc1832dbae64b04067cdc9e64b0406a4da9e64b040678dc8e64b040762060ab6e3992c1019fb6a3992c101abf61f992c101d8a61f992c101c9e61b992c1019b372b952c1019edffb6eb952c1019a3727952c1019c36a7952c101cc1fe36e3952c1019b36a3952c101cca61f952c1019d765b952c101bd661b952c101fbb6fa6128101fb36fa5928101fab6fa5528101fa36f99528101bfae372528101bf2e36a5281007872b661281018f6eb65928101bdae365528101ece1db292c101be261f192c101bda61f152c101aee61b152c101bbee32a528101bb6e325928101c9dd6e5928101e961daa52c101baa1d6592c101b89eab6e390ec101b8f2e390ec101e9b6df90ec101afee3250e8101de61daa4ec101dde1da90ec101af21d658ec101dcdaea1da50ec101ae21d650ec101ada61f90ac101da250f90ac1017f763a90a8101d92d0f24ac101d8a50f18ac101ab261f10ac101b8dcee58a8101b854ee58a8101ce90ee18a8101ce10edd8a8101cd90ee10a8101ce61daa4ac101cc990ea4ac101cc150ea4ac101cb90ea1ca8101cb10ea18a81019da1d658ac1019d21ce58ac101c9a10e58ac101c91d0e58ac101c8950e58ac1019b21ce54ac1018c618e54ac101bf1d0e54ac101be990e54ac101bf59921da50ac10198a1d650ac10189e19650ac1 (cond (Nat.blt j 8) 0x40064e418a0987ea6b0407acdcbe96b0407aadcae96b0407b9064f36eba5ac101e9b723a5ac1001870064e36e3a5ac101eb36a3a5ac101e8371fa5ac1001932db7e96b0407a6da7e96b04006495edf61fa5ac1001923c87e96b04006486a1fa5ac1001928dbeca6a0400649b6fb21a81001924dbea86a040060eae3729a81001838b8dc96a040060dae36a5a810018f3a87c96b040060d6e32a5a810018ef87ca96a04077fd87ec5b040063d36dba96c100182a063cb6e3a56c101d9b6a3a56c10018eedb7e95b040775d87e95b040060a261fa56c101cd372f996c101ccb72b996c101d8418e4dbae65b04072edc9e65b040736da9e65b04072adc8e65b0407f4062f36e3996c101fd72e3996c10018b8db7e65b04072cda7e65b0407f2987e65b040062cb6faa16810018b0dbe985a040062bb6fa9d6810018acdbe975a040062ab6fa996810018a8dbe965a0407beb8da95a0402a3721bad985a0402a1a7d985a0406fdbad975a0407b6b8dc65a0406f9bad965a0407b8987c65b0407b3b8ca95a0407b1b8ca65a0407afb8c965a040728db9fe4b0407a8db8fe4b0407a9cb8fe4b0406e2da9ec4b0407a8987ec4b0406b4dc8ea4b0406b2dcae94b0406e1061936eba52c101abb723a52c101de01860db8e94b0406b4da8e94b0406e5d87e94b040778987e94b040060e36dba52c1 0x47faeb25928176552f467061dc187353a962a05cea58a817af0fba53804a168bac975a050f5ab7a5d4ca410a75428042e1d4e0127c00192b4af063cddd53bdffd58418ef0a764280530a9642804fa4026191412344740fba738043ee9d60163673a842a069d724ec1a7c965a041863060b7a594ca4173c0a8653805f852fc03ec00fb874043ee1ce010fb874805dbea1f24ec1b76c93b043eea1e017fc3b406856253a1f20fb863804183972b46b0a86428040061bf6ffb2a810018a8dcbfe9b040061af6ebfa6c10018a2dbfec9a0400619c19eadbaec9b0400648019e8edbf98b040063fb6ffb22810018ffcbfdc8a040063eb6ffaa2810018fbcbfda8a040063db6ff2a2810018f4dbfe98a0403b9063d72ff66281001879dcfa98a040061dc18eedbfa98a040063bc1820dcbea8b040063b5ffb72fa62c101ff372ba62c100182b066bb6eba62c10018e4066b36fb2a2810018e2066ab6fb262810018690638019a8dbea98a0400608eeb726281001865062ff2f6a6281001863baca98a0407ecdcbe97b040065fb6fb29e8100197cdbec87a040065eb6faa1e8101fd76ebf9ac10018aedb8fe6b040061ef65ff9ac1001879a97fe6b0407ed065c36ebb1ac10018a6065bb6e3b1ac100196cdb7ec6b040061c6a5fb1ac100193f7f1d87ec6b040064f6a1fb1ac100193b0628a61fb1ac1)) (cond (Nat.blt j 10) 0x13a8626069a5b817881819e88269cf24ac1061dc18f77f5012899622067fc18b8242ea1d2016eb0ba742804192e0b300e965504500ba86404d68ec0e89ae96f2997252c1a7c954a041870726011ed9a5bc419c02ea1d81ca863290548d3a49008643005ce190a810ba84380418ea2b006a81f907061a91562011d529c19715ad57752d062ad7c56068c801d9080107f0619964684f42b01a80fda8780483050ba863805e4e200da8650579418e5069edeffa590424106190b53c015c418a55eb5a743d7070a34f3561bac863a041862061c9ef160762108059d4056e062897a018aa062995c297218e810ba8758050e170a86438053b4007343c537642a041e81881e4007a0ba6538050cd3beebf71a8141ce19068152d0ba7318069f194e8101181cc037a63fc26c0b87428040068bc4a9ab83f71920163d665069a818b5062c418af062ae94f18ac15b0a73c62b06a0f18ac15a2a3c862a043f69ce010fda838042e8c42014380ba8738052bd1c508eebf722814324a0a3c872a068f21c6810a86548058bc19fe008741404197c674229f26168175a842a046a01d4842016bfe985219042a150a01a3c852a053b000a72108054d802e9d5010ba7538042e94c201537210a0404237a1063ed3ec1a4182b4330fdc98804fe15b1700fba84051ecfbc28c18fd063d4b067c99dd8a4bdc3ee90e01 (cond (Nat.blt j 11) 0x431ab4f766367f0bf1dcccde50843f290e010150fdca58043f729a010fdca78041e40065c4197d0f100a8732055f86983c4f76852253a842a0502dc842bc3ecf563006a9488196e065d01976065e0197a061e803b2a5c15311204f700c974405fd1cf8025d00c142f0b8740804c57253a942a058ea50a8183a942a05cea50a810fca538043f298e010fca838043f29ce014fa0690e20fdca38045dc3898853cc3bacf21ca816f20019e20ba9408042f9593b2a1d2410fdca88040065d93f53bc18654e90fecb780403b2e8810feca38043fb296010feca68043fb29e010feca8804399b00fdc94043f7252010fdc97804392ebf7268100fd984057f42ea5d201482ea5ce017296a90a33394325d4ca410e92762c1934074636973c62b042e1cc2010f50fd873805af401d4c08100743020468c7d6e3f71a81ec6530907b150c2410b8653804187f5ab012d92c02ea5ca017f1c9721090460b87218049dcdd5efc04ac0ba9758041929063bdfb65d710ec10ba9428041a3e2737bb01a13008788939c0650649818ec067e9fb8d9050698ca81fa004ad12f4a300dc965058d96f14b0fb818f0061f83f6d0a017a12ed3fd0ba842806a325d2813a70b8743806a1f192c1541ccabce85fb418fb01298d060c819341ba19475bc189870688c2869f259281062ec2dc41a517f17906e502ea196013b6 0x17a706ca02e48420177c2a14ea4ac156b0720737a92194ea4ac11b50fda65804cf61f6596817a40b85308046a1d4e98ac117b0fda75805de4057c067a2cf2a4a815af5ed57d00fda840418f0067b890be6b012e27c1b116406aa019f06f8067b001d94c01064dc6883ee1d6a4ac116ce965219052d60e994a810ef5ba068b3ca62a05ffdde41969b8fda6a06196a52c10bd0174a276a06cdc05711c18ef679081a3248a171067946a16015d05b86ac032a1dc1601e99a57a54f47c43f721e0100a87400402a1cc0166e3786e00668819e0065e1ba018b2106a57c001f306b57b16a2440631eb5375e3060a40372a14166c6224f80668056e63b8366062a818b01751a753c5ee075b7c863a045e41975015a018e0209079069e818205ba53a4f40fca728043f290a01721a90b04cbc2cc187f87a942a0401eb563062ec18d5cc58818b9066ec19b9066dc19b5066bc18acf250a8106c9dce980fca868043f2a1e0107100fca820403f2a101068069c218ea4ac142b873a92b0403f6a1810fc8738054b03b85c43f618e0107d0fca748043f29d601239753a92b044fc9e8456a4fe87a965a041a2b0ba95480459c3c1ef95e01928258881f80533068adae55a60ea58a81dc96219051e43ce1ea5928187a954a061f2596817a47b816183a642a0419215a95fbb8fca6a041d801b3065fcb53b12a52f)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x127c5e86365fa734141a74069c01a681b0770129060903e5feacf218a8153a862a0478d9987c9cf0dd0ea07a87b818ac1ef1f0b3c852a05aec05f86fa068b9dd1ac018e85b41ba43442406598193e067b08d5ba99f2d7218e81b7c865a041a2e0b75428046bdaf47f805f4065a818565f607b1be1002e1cd01137067f418bb6a35af1b53fd3e7064e4192d067942dd90a010f86744199005f10659c2801bea13f0818b36715a30678c2b819373f3001bf35f05f20fda84804192d06e98021d0c41065901f419fa00b7434041be613b06fdc010c41c1b7c963a06df2592816e8064d01ba787a642a05996df298e811001d90d0147b469da94309040067c41bbe067ec02dd8d0173cb7ca96a06dff69a81061e98d03edc860156d0e6b7ca42a0418fa3aa001aa000ca87204f0ca87480432a1d60116a06f06ca018fc1333f63e43ae064a81922063d819b0066b81b714ec63c470472067a019f2067e802dd4d01b7ca83a053b2df259681a8d863a0594e50ac100dc86706df194e8167f016d01a7513b065816981a2806882cf2a0a81b3ca72a04b0ca87080432a1ce0113e56a4aa7aa7a600c9625041b780b821080402e1090142b1432a19601b7ca86a0596084281067b006332a31337ff016a019fa6f4067d019fc0688018fe5aa3c3f6a1601171581b220eb00b863005af0aa03f6d8e01139 (cond (Nat.blt j 14) 0x1230069d969802a59141062ec006ee81af2064c9ff9e8218aa42c10690b76208054d8842815650b75308042edfd802fd06e85e9cdac18216f90087621042e1842010b864280402dd89010639c2dc842014f45e0227ea9610904025840c15c36a59601065b402f406ae01ae916c67c26b66a1795a4728b3c952a041ae306806cb01abf071e1d00ea9670403b259c127cea6532907b194ca410fdc6580537786ea0862108041865b73c62b043f6dce010b731080467a2b7ca65a042a48d5fa5faddc654a986c15aeb7ca95a048ad89e1ea58a8100b958f41aa906ad402e1d5810680c1b342c19be2a14e58ac17e56bb0bd5ab4bf238264018e81bab06bec1aae06ac81e018f27be1898c7c47d21caa42c1872a91b0418ae0072100041c241280b871080489c01214b90a6062ac6fc02bc06a801b327dab3c962a0467671e7ea962190618aa46c10ba965805ed8032d3250fdb758059018b41a7906eb819eb1770c86538048d4025951416b132300dc8650418a0758642a05bcc7f6cf194a810b2001b3b2af009865305ea02d3aa595241067959dc18c007907a7a6067900069bc1a7b06a8189c82a35ef63d62173b1301b706084182b24a66f1fb1f300a875205d6a18a8106cecdf47d418b31f61f725b8c006a9caa03fb2ce011320fecb58044c84c03f98b87f42b803f72801298872bf72281 0x51842b41804069dc1f032a55201066903942e150e015f500df1bd2cf294a81063fc1ce806dc07cdc8cbc818776bb63f0e352a961a0432950e01061ed8b58ac2fc2e1d52010ba85480418f51e2852a91b046843db2365968100dd1bb01b640e90e606eb49cc1a786be06ce8183206da47b1bf0bac1b3c060d81b3e06d8019003f721010fdc838043f72160117c00c983004032a0c0100c985204032a148100ca870060e550a8111a7e94c5c82a4842015cbe489818b80718c8b08a4f90badeb0a83c652a04ad45ac036806cb1df01d8fe0d0648025ea0af27401afc1b75073b01b31060ac2e0c42016b406caacf25ca8106cd41c620ab0a313a0619c0214c481062c8238b944f8600d8e1f2a5681875c92b07aa5486412ac00cfdd4e586c12b3226ea9721904000a954506172a528146a1406b106c8c1b2506ca487b772367916012f57f5331a017d1f50fd85380499002e1d5012b83b1062d42e150a0126885d964a04192300cd01b2006c93aa594e412be3e33ad00dca91047b84e4033106bd6cf150a8106c802942881b251a86b82a707c741be806ba82d0c0f22bb659210a0418e737d061f42b5594e0fdb438044b2db2a528175ca94a0418b8061f002d909810fdc75807176a52810b6210804df03f714e01062ad4f1d8a8100c941ae967b1aa06cf8906dec28c1ac40ca9658041ac1c6f)) (cond (Nat.blt j 16) 0x1019ed9941aa5061ed01b32f517706ad57bc006cd01b600759f2d4842417801948441e652109043f6d4a010085325052dd3b6df214e81401b7063e001b3f06cdc1d3a06ad41ab15a957306606766506dbc0071f04e01aac182441d3f5c191e001ca1b75c93b046d81b7e0faa195241001c7e1301693711357e2060a0ba06a81b6a019a44d41a77527a86e94b06d7290e8113806dcc032768073906ce40259494112e06a89ea8183e6265ba1671add710ac112a435965e94b07a5884241069bc01d884811f12a201ccc19eb6bf7a50b752180401d4848127f1ee069ac03a551414fa4721710fdb72804007189cb8026195c1071bdd85dfc1d2a9852109065d484241342e1d4a011c6070e21d6a52c11232734212abe96540904b217540a061ea54a81274001af36f70065325041846dc40ba852804bbdcf44803f436194e012c5b41b2e7ec16e01bbce8c4a80720066e1ab01cb3734073d41a72069ba5948424156552f63de95210906df290e8127606ca47bd4e57fcdfcba403a46fc06de47f1cb0bec1b7406dc01b680fa0f9181c7306be01af006ac81aae341cf3764064b03a81ca42b00eb0096213044e418f1061fdcbd6e6dcf24ac10ea0750b81205623f800e96570468c19a36372721eb13c16a1ac738652a05d90037f06dbc3d01bb806d8c1b741f77272f6301cec066b419a967d46b465 (cond (Nat.blt j 17) 0x41aff1431b9a96e54b041bb006ca80075c19bc1bf16ed1f94f106dec2e190e01224060f81bf21e400182b7ed0ba2760a95428041bac00c8722042a8031d080107e010f5ed5ecc1dbf06d9c1b296402e1cc81b5c873a045c41beb0fdb538054e912c183206bf123631fa56e00ea947046f41ae50818236330a936b3ba01ec10e01b7a06cc04d614e50ac1ea96409042e14c601521640b041ee1d690ac13b4753942b054dd9068114183701ea10c01afc06de80259098106bb4039951414fe1b262a3af1c40ca9758041a6ba97e64b05d801b7401e8c1a3b76b72d27473f36501e890a94a81b3406bd819e273406af01a6400e9645047a41b7b1ad075d01e41b4ea9d4e58ac152400e9745041b7706dbc1d6c73be972109041a647282ea068e00425143faa120106ae81d330dab09841d61ea9210904077a075cc1ba62e83d5895f95a01aae06b801ab4074b41b6c23762a7fa7ee06ec06c05aca01de41a6500ea87507aa1cca41061dea1f90ec1732075bc1d3106e881bac00e743204cdcb8c03a9d1c1a87e64b06a1fa52c106a981ab806ab01b6422f7f27e61a8163963a42b0403f877007290bdc1afc76206fb49c1e80dbc3faa1e012ef33b0ba871804c942ac1cba6ea072a08841aae062e01d252e57e600ea845041aa107480b06b84c1682ea10306de6df210e8157006ac81b3e41fb1b1b4 0x1070f5ae4006f901ba6070f87c03a13a004b91b6b7ca93a07faa58a41070edca404b61cf060e92b88101b09b1592d72a4e8106ddc1bb51bc0719538c8abfaa192410018374ab06b8c4b1edc1bff076fbfa5952410e95204e01e806ec8b89190a8218e90ac1070fc04b02418344a807294ca0183842723faa5964106213d0fdc82804ae4032a088153d06af418391267b1821a90b041b41bf80fd8218043d9afc3afabf7128106cc004a900fea95045072d8697faa58241fea964905ec01bf037006d8baa7d92c101ff018f2061b9f901e9aa99f8ba0187c06d981c3222b00b8752050907b8ed53e41c33fe9632904f01285fe41c762f9060a4fe02a9ffd312f1301311353c606ac4186b7e17a32e57b516b0f00fd875804ee9485d82c15eb0b85218041b3085a942a04047c074c81ba606da02e550a0117816000ea945041a32066c81b266a6070a3aa58ca41101be306cdd7dd7c402e10d8183c942a041bf9005cc1df8061baa59042412355a9b5c963a05d070900473149f825232479d006efc1b39001c6706a89ff83addd9306ef83fa90a010bc00eca47042c01af4011bc1c642e77f73e64c2011b86068981b206685b00c1a7e7fa0e77723c1bba00ca422042b42e00081b2e16a1f3222011ac1bb50ca964805e904011a4406ecdb7de8c32a58a01ea96509040073d1199ef0025d91c16f1))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4f949dc18a806ba81aec4f6351a36a7f9ac16b1fe64209040074a96341cfb073e41cf7073c41a21067ac3f2e8e012fb2dcca4100b7630043f2d8e010d35171a400fdca104cb80061f418f35294fb061b418bb52d061855b41877066d41935070cd4edd8a81070a8fb0aac3f2d4e0106afd2881af15e30b842080528dbfb995082412a50018780c60e54f6067b00061dc9075a43f2dce010fcb748043f2dd6010fdcb7804c9838002e1d081078062a8183c4fe4f0067999f99a01dac075b9ab81976072801bb806eb01be0072c0196e071908841c660e40fcba780418f3063d419632f3060d499ba594c241261001cf6061bc03b2e9c1201cf90fdcb38043f72d2010fdcb58041aa106894f8431c02ea1cc10630720003f728814cbe0006c8d39418377ef063fc3f2d0a0127566006eb0014200207494590bec03e30f4076bc1da93b906e8cadc02e10801013a72faa1e81072fc18403faa141126061acefd0ad2f41dab0fdcb28041b7ecbe842a04ed003fa1141ea8f94b041b6306dcc1de876bcb7e43b041c660018394e1075b43fb2d20123b0fecb6804da88e48e01cba00fdca40403f72981072c8cd4186543413a06d9c1de63ab0fc3bc06f841827756061852d59dc1b75077b0e4210e83ec1727b12e8065fffaa4ca411c8bcec4406298327b0e95fc62200fea45041b6d06cecce41de0 (cond (Nat.blt j 20) 0x1066888062992b01e366f6726070a81aac070c01c38072f09e53d41cbe06f88196e062f819bc18afd0e1e881bf2d96fe4b044076a032e9d60106589d6a10e81074953e8f959edf0018e611590197e062c01bb6062892a1bc81c2c27506ef885d9028143377d06fb5aec1bff0679c1cfb069855c418ab062a51d10dc196fda9fe4b054d000638d58419e5073e41a3f065ec1db7076fd5bc18bd53f062b418fb075b14e41d3b074dc1a375d0062a418a74724af071950890cc18af0639403a61541e985329041b274e80ca8538054c12893a5bf01a244b4ea85219042e148201241cb026d065801a722af076410807a59482410b865280419ad072dfa5504241fe54109061aa55281da9fe5b04052c534283061e81d2a068a81db256206cb110ba96480418ff0019ec46806af01d22067f01d28068a01d2c065b01da8076c01d73075c6a32e8e81063bc18a13682ba0cba73804a063d018a6067b98f97f81c74071a92f4bfe65329041b6306c9d2995b52e42a148201660730e9752090432dd4a010018ad52b074841a21074941965068f41da9523061f419b7063ac1c6d0718c2dd842012bb23d4bf06c881aaa1c1d6b062d1e814ea1ca810cba4380432e94e016a76f9067957d41af506eac2948420106ce9590ad18e1cb1d4a586c117e0018a6524075e94c818a0063f0186c061a91c81c34 0x12ec4a7eca8649055bd6b81d7aca9fe4b05d6e50e813780640019390739c03a61141073c81964077a01c280686530c18f4071c93e92a9d902071f81c60074a8b9de07566a001ee451efc1d610019365be073901af8072e01e25078b01962068e01e2a066076b81daa076a01d81aaa06a8802e14c010ba85380468548002e10c010dcb53805b0dcb43804a0688c606f8c553a069d419f952533d079c583c1cfb0ba6528041d8cb3b299524166563ddcafe9b0403b553407d47d5eb00192c064e01dbc3419e406af01df56a2a87e65b072ff9968153323b4e4062a81b7627da85e64b040064a01934076e09078901d24073f01cbe072eb2f99528107bf8e3b118186506e9d281d8c0064981932076d87073801a28074f01aa2066f81bfe06e881aba066b9d98906a00b8634041d2f983e42b044070b01d7c075e12f81a7852d171069a1a80d4f82ff994864100fe655041a01a819f4073f80078d41a23074dc1a7d064b41db100fecb00419a80b863180419b706fdc2dd9020172c73e0098643041cab06d841df900fe64505afaa5bf92c1cb7fe6b04bac2ea58e010dcb73804372dd601e96310905cee10a8175b863a041d4c42010759fa594c641071810f01ce606790056f531063f401420003f72d0100fdcb6055ac8063e41da152f002d020018eb06900fdcb0055814d818b4568077981bba)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1db7fe6b041a676fb07afc1d353ab070c40065f81df206bc87ac4a41a36075c0eb4ef0291ae4fcb3a040065f12fc1e6b073f82f01a42ec1d2a06f801a7e076c81af852b079c99a81a3406cb01e65079c01e781c1d6e3ab654d8cad6953841b307bc06880380b0cdb4ee96bd3981a6e075e038c3903972a7f96c1018898073d819f687ca65a07a994c241074daa5bf96c13730bf075cc0065d81e6556206fb01be80e2218d32a7f9ac1dc8fe6b052cc372a5e010dc8738041bb8dcafe6b054ce1f29928100196f5f706fac02e191010f506ee87f01994c139c51818f2062b074adea86519041ac700b8654041cfc2bf063b00065ad7cc19775ad078e81ecd076fc1abf537073b41de30ab601cf906ebc1e6106bec1e34078fd894606edddc47e418cefc3c94b5390021509813bde9742090418a700852120529c19aa5f996c16bb073dcae818e70019665ee065c819fe069f93cd4814a15bde89b882d81941d2452206f981d3a60d899d19f19017b41965076f58cc19fd074dc2e990a014fe1a9eca9649055b003950cc1072f81aa6068a81d2a066f94d82dd50e01068ccc87a99486410a600196b5a1073e420c1c67001eeb6df901d6800193d070b418f94ff779072ac1d31068bc19f57690728cdb01d2f065a55fc1ceb181c774af07bc81a3f075cc1ab9078b13b01e395b70626fb0635f732e 0x1066e0192e06492d729d2812ae4b13372f606484bc436d50e0185a964a05d8c2c0ea4066a067881fb30f3620798d99918b01eba44ec41d704818be070b95b5fa32a3992c13c6066f419a9eca9609072a7992c14fe0dca87805d414c14dc1fa3065c11eca9219041e3106c4a2019903b57e986302cc070a01eb4074f81fabea96419041fac3aa07edbaa58c64106f981f7963c1c1cfefe62109047dc0398c941075d81d6a00e6535041d2b0d894272b32a0af56e0a4061a4df41df50019b6264072895e01972018f41ead1b71b90659d49c063c066d01eac0758818b07ba0b84308041f380e45f13d89c03aa58c100fe965041d336335fb0e1078a41e25077f50b8ddc18ab061d41f95f42e865ba060d418a95a5217fc19a9fea9219046c86a93bd0d9d0e582c1075e41d613b15280adc87e64b072df996c170ee45070f40066b18d01d2e3720087533048b0bf4af13ec18e70668cadd7e428c0066a88e028148c2a018e8018c41ea107f060b773faa2813b4ea9f65b07faa58641063f11cc062d066957fc1e260b507a841e79079b81b3506af41aa7066c41dbb5e706c841e7b079d01d330749d4d01be906d067077f41df9077c54e43941af906eb41c87c95c44c019a95f76c02e189013f72437218e013a900dca84041d4506ff81bf852df2192810ed63f3704e04f106f9c88836dd0a015a9) (cond (Nat.blt j 24) 0x4f0b8735641f77077b69fa59681a75e94b041ceb46101af029403fa99410648c03a99081001a316b916266f0ad6b35b807aa555e806ec58b1a942822161070069581cad5d80747235b106fec1c7b72933707a94606edc1bb517d4220729432e36e70a2076e5ceea4a8146e13900282000ea86507aa188641381c7f0c4d8546b0ae1c1f6d0778cf060403b40068b04f59a82a1ab96cc1ea44178c1bac6276a007ff44f01ac1911072a124c1bdbf96b01bf6071d9c914071981e7807a8019763fc063d1573b862a043ec3e84d2d7299281b7ca64a0402dd08810a90b743080402d50981dbfec7a05c8daed507d941dbb070d45427b3c752a071fa59681c75e94b041cb842e01bfc1db707d84e3c1c7553aa3e5ac10e0dbfea7a069d7992c101a9419fd071e44b98ec1e59c41fee12d715fe9621905bd098d999c819f82ea19201ca8e96b0402590841070e4bfc1e65079b41e715a007695bfd99c1a92f89982a04881e1bbcf063854ee18a813fe0e80e70dcb30804fe6d7218a8100b4302072fa59281cbe965a072dfa5ac10b52108041c65643910b041f300769ba9fe5ac11a5950c241cbea75a042b5d4aa46c12e42e3019cc1bf73bbfea9109041b6e066890a0dcc0067a41e3b078f41e6107ee81bf566b570075d42ea58a014b700964250418ad063841b6d0b65b3067ad2e0372a0e015a853f 0x12bd076ed8ec2832381db96e3063ed7ac01d90d814a70a0f41db2076c01a2c07ab9dd8bf818683d0fea9509054ec3e03d55a43d81de9061841e6b5255e116df2a528152e0a5074b8036dcd01477068841e77b3ca42a0401a41a35a617d1a007ac54ee10a814f1161340341e631a26af0ed6e506b94277715afc0069c018f20a1e0bc3fa590241fe94209046a94ad6f0007e841fa3069b41f7b06b849078fcac41daf62f06a8d4fc1dbf079853ec1b7506d9418fb07a8d4c418ef47c0749c19f90098647041dac0a0a5ad85f45f1d91d81da8acd6d84a6192a42c11a75b9354a01da50768c1837c86e94b07a9be52c10e7060dedf210a8157b17217507a98b653a42b044db2fa99681001a650a43c1daf1b1073fc2536067bd89c1a2101ab85d5a88381b99ae028350a3381dae076a81a262403b2a041173061846bc1cfd067bc02e908810dcb428057842ea1ca015f76f60a3070a81d640639036dc8601060ec54a0079f55c94ee90a8106b12d0ae1b2faa16810a50789c1def07b181db17b13b00029d6f17cc1fa8070981f76063801d7c0075436056c81e79a8e964a042a9ffe9650904284ffc1e23077ac03994941125076b1eb01d8eac0068dc1d85a19d42cdae41cb37428285be6ab16707abc1eab06f7dc33d071c5e72f27e6d6dd7b81e81ca106eddca58c870728c46a528b072a4d160))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x15c70a198b07bfc1ee507af428e0078ec1e37a8e954a06a1b952c1ca8e54b07fa5486410ca86380419e8001ae37310a1c0196907bb6a0f90ac1669079b9d6ea0e81065dc7ac197b28e994dc1e694f00e3a76e94b040008654105cb028e60a3a0283b07bf01ef41baa14ca41a85e94b050841bffa504241653941b0419ec62466937c01c9d8c0edc698eb8cac1eb9077cf2a3a52c1062a0df596e10a8152c070e59cc36d94e01a65e94b076ffa9a81001fe707fb52baa3a5968162f17f377065071b8c90196807bc0007fac28b9331281901c6d077f4196707a941eef2a8323079ec1e6f17e326653e42b06a1790ac10608cae8073607fa1ca03f4c850d0ac46d0bcc3f81c6e6fc076d81dfc06592a5b90ac107a841eeb07aad1cd2a43d45e81e77076a85e62b04c8418202b701ccc1aab067079f5c9432fe2ae1b16f9076cc1b3fa87e42b047997e00641941e7b1ba6e71256fd47a0fa5bd52c127f077d01e7c01cbd71af0e04786e506aac1fb50a2bdbc46e06dddfdeb5bd4f2b6fea9409041ce60719baa7d52c1ea9fe4b07fa908241621940b0419ac064d81dee076a82dd886010b86218041eb6639542a0721b90ac1276fea9549043ec2ea54a010fb521940b041aed079ed2e619690ac11a45e41a74e407ae0007eb41faf069e5c85dfdb9d50a0d9dc4b80907dbc4d9adc1a7d07e9c1e6b (cond (Nat.blt j 27) 0x429829c2c41e770b00698c2bc006cf81b7c2735b8079f01efe002ec288cc01e750ca9638041efc06debb2d952412fe33300b8656041ef033137b00292d07bdd2d14e190a817fc060d8183a1f13a40b607d00dca97041b750b6079bc1ba332f07bdcbe81eed062fcde0cb800a0d81ef40b7079899e4ba03078e81e2a068d1ac4bdd2c5fe82d01c8016407cfc1ef34fe0dedfaa3f92c12f5078a1aa828ad07cb019aa001f3d0a49c1ea70e10db7538054f01db600dca95041aa906df54f9594192d0639c1e6b0b007bc559d3dcbd199dfd400a3fc2926531066c828b1fe94309041e33064063acb844f9d6e10e817b0063908901ea20bc53853b076c81aa600282d22a73717577b06f3ac069d5ac02d41eeb0ae078e59c028b00a2d9db48a5d9c03aa10c1381e20287f4af47062e1ec81a3806118cfc28bf07c88ef4800e9325048117875e93b048836ffa1e8156b079f4007dec28282257321707760b007b982a41e340a2ac891da01a9aaca077f018b400b8434041efd76100fe945041a320a2e7fa484241a83e92b0486676428ad00e6422047d1ea4cd8ed0c0a3dfa5bf92c171e98e8803ae91c1077f42b428270a1a81f2b3c1f234ea07ba41ee1067c588028e4078fcfc32fa5528101ce41ebd081f5b001ffe7380a1dc197007bd090ba831804282307aec1f81e296600a3c428a67e17bd330 0x49e49f08076c81ab62d0073d81947858eea4a810028a206db9fd89fdeb07a9f89b07f89fc1ce81a7e076a1c9428a8069c04a9be0f0a4ac1fe4073b001d90c016e6076dc1fe507cfc4889f402a191410ca8428055a01ef567e27427576ba84a05ced90a8175ba84a041d908201cb6e94b0401d50981842910b0590dcb65805cdcd07f07cdc18a1077c58ee14a814742a44750fea868045e00341fb407ee0296d0fc07cc89c5df86f1ed1f881b647e072c6f76ea069881a700a1e81ce006f988941d7a26e00ba86605af02a0efc1cf71fc0ba8418041efeca6e94b042928060ec03729901eca821905e0dc653805d6ea0a8172d075ca8e95b051a81de607cb196ea1281c65e94b042876ffb1a810028680f007c983a4995dc86c1ea1ed9df89901e740a3adaac2a83d5bac1e380a77190a2c41f6a4c20f20028672647711af7b57a70ef0a96ea6c98c1f250e8079cc28ea6aa0f4078dc29980a2c01f6949bfd3666101c32faa1a81069907079b18ee10a810648400a191ee0985db86b1ec83b01f220e5079c1a9de90299b9c28c98028e70f1078d18541f6e1733002a1904106ed5becf6620a2b01f650a1a420a3d01d6f079a41e6706b8ced418ff0e70b95f30bd27867907a856f41f2301ed81bb40a38ce801a601fb22a00b8632047e4372d8e011fb104e95d99d81a3a07cb0307f8832a50e01)) (cond (Nat.blt j 29) 0x4032a54c1b7dc96a07727f96c10018343f1ca6e54b057a6df729a8127d00d1221ae3a0e96fe5b04bb01fa407dc0bc153f6ce8106796cf658a81001ba52b67e32217f91610a5881c81ffd07fec1d2365bf910dfcc1c39a87e54b0418aa73e1f47ad27a2f42a307d881e2437b07de000a2dc1ba3060ac4fc296007007fe41d215dbf0f00a8745041ffa07dd04dce94310026108c13c1de100182807d816bc1a22077801bf45ea57100182706dfc4ec1f713a22c180293c06c07fd41cfd4dbe01feb07fc41ff307fdcac1ef47edfcdfa4abc906aa41aaf7333ec2a85bd1c55a11aeecb764907fa5906413a47372e12a57a60e306ecd9a59bcdd0025504c107de0008187f1a066a5691b606fec1fc02296a71f963706fb0006de4aa8aa41981fed06aa4f98a881fe513507dadef403b250c13f86371a757a001b777ff0c4cc293406407fb41cf52dbc01fe307fac1f692a87b51f37eb7e12a70a4f01db11e80659f21fa52c13f663b2a222527f06590694357801ff41881fe107fa41feb13107d9ca99ecc7c5fa5fddefca95d8466ff06a941b2f076d41daf06594fd44b08150e9f8c182b1e607bf58e47cc19630ca86cf210a8127d5761a30028a77fb07d944a01ab9073e46a9daea52813cc01fe442a27af1ed7e5781fe57f373d06a841dab065842ea1c20106ca9107f981fe812c2a056d6a3 (cond (Nat.blt j 30) 0x402a590c15e75b106bc81abc06bc16d8c85fb018bcec6521906a1f196c1061e8ad01f72071c96d89f9888a97aa1d524126e00187c06fd1eb988c2868070141d760609d8f818ec063c81e3400b8652056c43f6d960143f0aab6da94a05a80006fc018787f90a4a829ad0a1981d6e0a4769078e8c7a45ff0aa06f0a18828640a3f81b0c84b23f063a018f6063b9ce83faa0e012685ad00fdb7405af50ec3f5d4e014f306bbc1afd67c6b23c1e2d068e5d76a5281061c19e8be02a08c01fe0842a10b05efc372a5a01079e01ee65330dc85480614b286c1065c9cee14a81001be6061b829a30a0f01d6407a73f078c001d909817795f40a0c4283907edc28f30612f62f557c00e965305d9803a995c16cd5bf0818f962172d2ec6714300788c1af3001be20a0d9e2f32b5143f6dc20157f00b8702050b41b7a6a5ca873290488c186300186606ef96e828300a0c828ec00db76506df6a5a814c1dbe66b0a4fdfcd8e41db46657b06661418f0ca8654907b2595241724060836bfb26810a2bd999dd41ca500183c1f32aa66300183f06edc29740a0b41d3506b7300a0ac1fa94cba0b9c1fb307eae1e9952810a6b41e60078f01bfc6a82734ff06ae108d5d0afc187a00ec657041e39068b6a1f152c1060e81838241e34109c88f81f30060b372bf96c126287ca54a04006f9cae57bfb258ca41 0x12ffeca8549043fded8c981dbb538210a04287e00296d070dc18bf0738c1cef062d44073b41ab9073ac18bb079dc1b674a45f53600b306297fb2a524143967400296b062f41ced062dc1eb300976430428a80a2b01ff407ef01db67b10c1cea0b5062e10dc03fb2941540062e81cea062d01cec062e029a37fe063a01b624f7079c81e6e079b0032a5101a86c94b04c8c9cc00a58c1c2f0739c18b17b607eec1f2907edc1ffb0a5bc790d801f6f4a47a64fe19f9818e506ced38c1f6907dac1f6707d8d3d05c29db252c13f40ba86280773fa9e8176407cc81fb01751ac26f76ca42a0419f5001c2a062c8296a07fd81f2447f4f9072e0cec1ce006ab01cbe062b81e6a077a81c7e06cd01b3606af9de86a82e1d4601060c99981ba74a00a0d4286506ce45081a7d2b82a242c1a42621a80018b007e901c7c339181efa0fec8580402a500c1072e0694ad48fc9fd0a40071e4b8fb2a5024123d1a30018ab07dfe172a4e81dcafe4b06a4f90ac107ca000629c1bff07fc429bc00ba871041e8cbc28740a1c81d7c0b20ba743804300a7641041caa072c81a7e072c018a0078f01c7027506cb1db0aad1a51cc1a705ba060941e34072a01fbc07d1b62ba2a407de01c78001bfb0628c29b80a1c41d790af77407994286f07fb41dccb0cad762a7b57af06090807f941fb96e700654210403aa5941))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x106df950d842c13372f576a62f7bc32c00ea955072a7996c106fbc1f2107fdc183d0eadcaf65b040071e41921410c02a6a6680a5c41ffb63f3660a09c1ea50a6e58f829a50a69c18a25aa4fa06ed5fa419fd5a50789c1c75071c4fb81ff562b06fac30dc85380418f02f1064d8ca803818ff00ea975061729d281201e393250a0e41ee14f2001c742ca0a995d812cd695d6a592811cd981c7f2782ab001c722418fa6370a6881ee807b98025908c107bac1977067e41eb107994cc55f55a4187a0c3721d6012e92e12a273b067c800669c19732b306906cfdcea172992810dca75804193f0020a3dc008dec00a390dec00a5fc1c69063c429b807acc1d21063adfc1fa81ee75828bd0a384c0c707fc418fb083a91b01ad7001c68063c029b90a6dc1eb20748018ea7ef7e92c0329d1410a2ec507fbc18f90a2fc2827077a5f90cb029a7060cdff818fd2aa06ddc1de752c07a9d7c81ea15f1dcfe98a04ce48e837218a0186ca94a040063ac1cfb0638418e50fa073bcdb76ca4b04032a114100dcb7604182c3692a307f901b7007a803bddb2a528107794cc81ba5079e4dac1a2f001c3e063981cf606381f941fea062f01cf80639029ad0a6c4021d50410a6b828b10a2d490f41c182906db41e7d079e43b0db76c94b04f07788d941ba273ba82a04d9c1a2b079d403fb254132d77227d (cond (Nat.blt j 33) 0x41f340608429b60a181a90db419c27fd060b81bbc53f060dc18240639cdbc1b6262536e37e0c1eae3380019650675e906fe41eaf0a1b4ddc0065901cc1cbc0a9f41841f620a9fc2ab362507ca0ccccd4dac442c1c1a26c97e65b044a83f25d201060cc1be0001961072e429b30a1dc18754fb073f41c7736a060c8006f065801cb80a9ec2aaf0a6c8ca003fb244107c8ccb8cc0d9820a1d418734f9073ec1c75368060c00064f81cb60a9ddb07cf018e94260a1a1ea41a2606880dc1afc961090436a5d201123070a0187600193b0a4ac28a54b60a10b5001a01a40372dc81068a59c5084d8400a6d819c1cb0066064e01a116bf0aa841ebc66035cb4c07e32106e801ca80a4a10d4dfc2cc29f000ba756059d0286f0a6fc28fb36f5bb0ba5438061d6992c1062d9de018450a0b54a5ccc1f3b52452e2b707bb59f002d4c081b5ca94a058c3e594c24110af01a2c0019310a6bc181f06129ae02a7a07ad58e467260772fa06de5ea41c01cb50a4850b8de02869feca969041e2c2e006fd0ab4197a27f0db5428041a29068bcae7e594ca410029ab064b41ca57028fd75ad02a7607ac50a84853d01b6f62063500b972605c8402e1c9816f60a6bc02dd908100b8646042dd90e010a0d829e00a3d0f67606b918dc1ef234297866f0a0b81b7a06df0bb880a6f01b243606ace65430907d950c241 0x41c6b1c02995141068d019a434e06a98372996010792f60ecb53804c9c29760a1a15f000669419bf0a3941f791c7e18a42aee0679c2a2b0a1fc60a1dc19a1068c72a18864107dd003b2594146706685baa617192c134286207da0ee8296eea9fc6b042a392ef0659c19bd6b7002b819a0066e828e007dd196e192811f26230a1e41fa51b500ecb650402195141060fd4f003b299c100eca65043ed0fc283d071ac40a5ac23643370e17310609800a853ba92a05dc01be13e0069dcba01ac00a880283a07da01a24065d329fb1ac1060001976073b819b4060f8182d32732806fb32a7b1ac106dc41866065c418f60619d5b828350a5940065d02abd6bb0a7902aad06fb1ee43a9ec65a0419af07dfc28a1001972073a829e20aaedae41bea7b707bd81c265fbca96429041f3911afc8eca96590403195001071ac196b134062a400aaa42abd0a2c028780f007ae03c41b0196a00196d073941f01f3b0a2ac1f37060a029bf0a18460a99828a300654370401950c01061fc18ec0a1fd2f7aa59464100a96550428b5074941c650718c18a30609cdc8a37007c064e41afd36b07d8400738019680770a0f01f3207cd91dc29b80a189a98eb418f36790a1c8f6a50c193808e817b14063a55841830072e0197e33907cb0ee00072fc1d81bfb07ac41eaf5f0337001cbe07506599a8c29ee0a0e81cb0)) (cond (Nat.blt j 35) 0x1006b129401abdc9fe6b040069e83e801a8dcfea6a0401a4baca96a0401a4261001a74ea9fc5b040069c91900069c6a5bb16c1001a6f0fd005ec19ec005eaeb259681005e878c0179dc9fe4b040177dc8fe4b040175dc6fe4b04006993aa7f12c1001a62336001a61a96ec4b040068fea5ba92c1001a3da95e64b040068ed7e00068eaa7990e81001a38a93e62b040068d8c880068d46b80068d2a7990a81001a3207688013e076cc0068c16880068bd6a80068b8ca80068b5e840068b3aa594a41001a2a5b2001a290e0001a283e6001a2707cfc006898fbc006895db0006891b9400688c1fbb001a22324001a215bb001a202f30019ff5ea0019feea96309040067f3aa5882410019faea95209040067e0e9c0067dd7d401244780048c8ac01220dcb648040075a99ec00ff472003f88f400fd436001d66065bc00759418be001d6463b001d630649400758818b0001d610629000f700fdcb7040067994fc00679403b2a481003c43f00074e8032e1c01001d38062fc0074dd3b80074d84e40066f44f40066f0e8c00e800cba57040074c5bd80074c1a880074bd4d400a98988800a985ca000a7cc032e50c10019b200ea9430400a8f0af400a8ed0ac00a8f15a8007495ccc0074915c400ac99ce000b80678819e40a3a82a300abcc1f7e3078002e99581301d050a6dc1ea70659dbc41c6d (cond (Nat.blt j 36) 0x13ee0a9ec48429fb0a8b42a3907acc4e41e33079ec3a82ea50e01075985844901a30066a8913e009643704312607866a0a3941b612b0060841ae72bffeca9590400a2f42ba53028710afa419f50b0f81eaf26322f06b948caa1b152c11650748019a90b8620807fb188241a86ec5b041b2106aadfec07eb6a3075916a05c42d45cdfe81b2606aa800e1063a42a2f07aa41def0a5dc29ad13b2a5424106af88af2a1942417e8077ec007a9819255a10a3c82e1902014800b0b42a360a8c81d64063902f0007a8c4a59cc297f7e40f90ade42c3407fac2bb20a9ac60a8a4025950c106389bd82c02e81b6c0759830af0bd0ca952804ee402205c44b0ec865490400f40a688297e0a5f15e41f8da82d41b68074d040771fe543fb21e014adc86e54b0400ab8c197f1ea077852ac2d12001ea00798818ba5750a880297e0029ff0758c18b9eca95490489cebcec000ca8648047f028a40a4b8c9c36d8860106ccc03bc865a90b05ed01de7001db00acc81dae072c81ca6077802a3a0e2063a02b70063d418f60a590296e0a5d9ecc18330a7e0ee81b22062c95815a8196e0e33e667906384293e0a4f030a9894c42ddfdc18652a0ecaf94b04006fc8ec418a10bc06ea049036d4860106faed7290a81006d86dc01b4323006d13c001b3475006c86d801b1069c801ae06a9c01af1ed006bb73fa5e81 0x10ac842b2506e951e01c354b64a32271676fc165b5c964a0418f43af06ea81b624ae22d4ad0a1e0017f068a01a77076944bc187c0a0c4187b00a965204182f0a0801b30248281ba23f94ed4a006d801b7c1623ad061a80069fdce150a8107b901a740058c28f10a92e3068ec2afb0b1f001d508c113d46c0af8029347b81c293c0a4e82938070f01bfa06cb1ec83105ccfd403b258c1061d81b3b0a0acea1ee018ed2bf13d001976065c01da4128001a6f075f52a3b25886410a6a8c965a0539000b1d42a320b86548041b770688419290a4a5ea01971069ac01240b18c1e6c0af885c81eec069064b028ae0a2c02bf30a9c82a660a8d02c260ab981dbc13a0640abc81a32686f91060b5b9402e190810c1b6106dec28ed0a3cc19ff073cc196e06c8c1a69075fcee7b25482410a04d2fc00660a2b41db907ba531cbdc3f6d9201060e05ddced94a8146f0a0ac1bb5b6da95a051b218a946c10ab841926729fea51090400600a29c1db313100a8653041ee20798832c1af8feca9190440618c4ad1a400a3f8193f065901ab8068fbfb254a41075cc04b4feca659041d3f4670190a2801dac00a86550458428e95b63270a3dc28f5542910b072550824106ea419eda86c95b041b6806bb836dd0e014adeca9109041d3a77b2a21200609adf2952812e3ecaf95b0400aae500a1dc1da3063cc2bba)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10b3a7b25486410a4845e03d41a730a4f4cbc1aa70a19c2b6b0ba8618053e0021884410a5b56b8eac87fc066f837255201a6c954a041d610a6a614aa42c10c69818ebb7c954a041b6d56e364001ab8077b81a6c0b0e17e0ac8c98ea41c2a0a7a90a2a0b246c10ef52e003b0b4f00a598e901a7906a842c240a5e1ff02cbf0acf81ab60a0f01b320a1801b7037b07a901a6a0a2d02b600a5d0297207f070a01c2ab7da86a0428423237fc62b17a3a900680036dcc8106296df2152810fed73804d87fb248641ec8f95b0618f24ac1d7ec86a0400acd02b380aebc1eae06d883a01b260aef01eec0a0d01ef00e4066f41b6a0dca7380420a08c1c25241ab306bc819690aa841af3077f41eb307ec45ecb8c2ab3073ec29690a4fc1a640f3003981b6007ba83882b3607ab01ff6069c828e60639437294e010b3a8294c42010aeac1b2207bb01b6607ac8286c0aec02bb80be177173069dba5d4c641078ec29310f60ba5428069725d281a5c964a04287e0e51740a4901ce4002a690a9d41f7f070cd89c29690e406afc1ae9006a82b2a0acb85fc1aa2069b41a330a0b0282a0a0981db00a0d81b3c13a541ab10629c183b06ba0283c06298c292ec9f42f02e819ee00dc87604372a16010dc7538055e01a3d0a4a5d7259281a8c964a0418bd0754208041a27063e0021080c1167eca8209049d000af (cond (Nat.blt j 39) 0x46d9b56000b542404a94f801ee90a2941bb50a5ac7e01b2a06c8c82879edd7252c143106f815c84c01aae0a5e0daad71d8a810ac8419230b00c1c2b070a54d0ab81ed5c01bff75ca64a041dfc002b7f0ae8c1b3e0a6841a7506ad41fb1002b7e542884b01ac1aaa0a5d0d981abe1f30ae881ae10a2a81b250b4dd8e01af60a2801bb0078e829661b0065c0287800ba73204bbc7bc1dc706bf401d5090175ba94a0418a43e0a75c94b0428ac079b18c81cf60a580bb44a81a3e5692ee3ec5f3008621304bb9cea18a810ada94ad8cc012506406a8c296d33f06adced01ebd0addc20adac2935066b41aa006fed3e418f34f70a2a5ed53d069800add8d07a07f98cf0021484c10622e70abd41aed077ec48c1aa10a5accf41ab51a50a1dc1ba7078c4293d1a706ae02c3b3b207aec2b7700542020614a442c1185069f029310a7b65c94b04fa061b70a6e210aa42c13ed073b41d670a4dc29fb1214c372a1a01001e2b07e0609019a506fcd3c418eb2200b406dfc006b981e2a1a00aec01c3065ba94a053a93bc2845f0292b006520305ea81a75ea862090400ada9706b881df00f8069d8296033206aa85e8e9c1eb0077e01e260b3ac29ac17b0aab02aaa07707d9029283b80acf830790aeb01934060846b829a04e7a86e95b045e1e9c0541aab0b0b829a2060982b6806b801df60a1a81b7a 0x47fc1a35073f98f86885fc1bee2a306ed8a901926001a33064e07f828ed07b9c1eab0020aee81e60067d47a818fa0059c2bb90a606b941b310a6bc292f078fce841af91e90c8e42c002a59501063a42f800aedc2901b2f078f45941ae30a6b4dfc1af71e70a2d41bab0a2e41be9079cc297f1e90aeec1afa0a38cfd01efd06e0acdc2ec1939687ed24019f1066ec186c643070ec1aad1c1be75a6070d420abad19819a10648d69c19e20028c1b2e06d0acd819380aed81e721e83c19f0602bba3f307bf01af90a38828b806fa0297e0a2d01baa0ba6419ba44186bf9652190455a4070cc1be50b19429710b4888a81b3c1630aeb41bf7070fd4d15882ca12e2065c029b332f621009643304ef1522153d0ae94fcb3a045a45a003fa50c152a002cfe22606ce2a17252c100ca863055898a0306fb6df6a1681557e801f143c073063dcc0753b50d75428041d7b23e5ac1853c92b075fb21681002ba807506c8028aa06ee81e640a5c1f0aca02baa0a2c8b6b51ed5c7b028a60a2a04d82bac06add4e81ab1064c429b00a2d81bb40658d1fc1af006ae0eac1c3c063cbb2be62c13af0091ea742b260ae981cc1afe0a2a01bb807988296e0aea81ae90a2c828a613406c98b150d4206ad54e01aaf064bc29ae0a2d01bb2065841aee3a906ad800aea41c81ae80a2c4800b7530047a82ba406bf01e60)) (cond (Nat.blt j 41) 0x15e5068c01a2027e065848e40702cae0afe08cc197300db7540419bd06fb4be578d6d41e6f5a857623901a0b2b02cae1a00afd96201a6a065bc192326f2390a49028a606f9018f106ce01ee8069a42d6f065b840fd072c81c220c1c760749b29fa5ac12f7331071bd6995d08dc00b5b429f25a15ba1a00e90135c99850699c9b4bb4388196c06f841fab17d0afcc8d81b3526c063b89942cab06df81e615b52355b9069b19a08dc1961079e43726160107dc2d725d2810e12f30eca538042f01d2032507da803c5e42bef20523206cc42d68487ec1e3d0c02dd4c41002c6d0c8c02bed17706cbc2d661f97f606b947b1123f0abdc193b6620a6842d362740a7949849885265063a09f01bfba85c64b041bf836207dc0fc0ac0193200f077df2a1d52410a7b01bf62e00098c2837077c4df4192f1eb06efc00afa02b2e23c064a42c680b2b8877e0ace8c0b5f489c1a54dd50a81065ec2cf706d8d9f42caf06c8ca26c227066dc192f1854f40c1d2537a06fd41bf307d2e83eb064b41ce7b7dc95a059b05ec0242be50649ff194c641070c01c3617b064a81bba002ca90dde42b291c2be31e616206fbcdd81925070bc1c35064a41bb900622e0ab98192c2b81761b60a6d800abec2b33142be107bbcdc029fd0a7ec29f90a5d41cbd1099830b1848d88d47b42aeb854962b04187407a901e68 (cond (Nat.blt j 42) 0x42db41e14d027d067b81ec2ced0b0cc407197fb259641073c81c623ac081ab007bd01f381612610b1d019fc5af276009885f01ebf067ecae89d407c2a720ae910141cb4065ac6f819eb072e81e01ce2181b70349e82d79076430804ab8a942c2f0a79403261541078d16c05a7f150c241065dc7b81c27006e8c0076424041b6b0b0bc1b7127206799a0730b3942c2b06fa81b393f21c1b210659868860aeac2a6172007fb48f17c01eb95bc00e962504accdf403b2488100c962107fb188641071fc1c770709c197101ea428a6379070e00506cc2c29141b6b26c06d06f90fb0fb801d9088126e07ff81c7207398ff030ae91e9ffb195241376075941c3501106a2780b0882a6412f0a8c85b4fec1c32010069102da2081ca5068dc2a2307bac1a7e26900f0c2a620ad882da10a8a01a02cba0b0804b9fcc4c029be26107ba89a01a7d07ad0cf08c44bc19eab6ca95a0498c4cc00a898d0660b2e82bfe0b0882d6b0adf819a02b60a8882a200a7f81f22072f81ca2070b81af438bec1ca80c2b265ee069bc1a292a72ac065a3b2be5ac142500b0adf0197e0a7f81902d690a8801cbc070b02cb830be41ca60a8901ca07ef2b406bc81cae07c802d790b2d82bfc071e8975b864a043e0019080c1142c3c067908f95dd5f08a618a842c11aa0aa8437219601862ca1b040782bf60afe80372a4c1 0x107eb19901fb883ca42a0617290a8126b2b80fec83804e899b019bf3aa0b0de1d6a4ec100e0afac2ba90ad94cc0994183500d082aba0b7ec18202b30b7cc2cee0ade018eb062c830b0a8b882b6a2720b4d02bec0af801824062bc186b062c052a0075a9bb060afa02bbc065a470acf02b3a26266257b1fb20dfc96373a90aad82b7200c0b7c82ced0addc18ea062c402194d810b0a0021949810aeb4afc5d5ce5aa15d1bbc2b67061a01966ea62109042bfc064c09f00298c9410af8c2bb700a6435042b360acd18ec8f18f07d55d4de5486582c13a200a9603058bc2aae0ada800cbac00c2df40020b7d400b1882c3e0a606d08adcad89989a899cca898c8882bbe07db82d740b0c82a6e2a806df89e41e6243726e07bb01c70071b81eae3233383b8326466066a000a50b3dc7ac2c61742da606e8d3067e0a901b7d481ce1072f41cef0739c2e990e014eb24a0aef082a0066981a26070d86069c41bbc101c6cfeca64904ec85d419a7069d594aa46c172c0079c2c3d641b7f2a00a13c1b79381ceb067d01ce31419a3070cc3069b81bb91870aee41cbd0680b3cc1cf942bc96521905ca8000a96240499418e80021e354b06dd41f42c352be07a941aa64230639c1c652643af007894067bc9072f8a06dd01f02c340b0e10f0f88197e2bd07a901aa50639898c0201cb70620a9d45842ba7))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x42bed068842baf062d9ca01daf733066b800710b4f02828181bf15fb0b4c82bbc32606780aa0b90ad0a90a8828bc4632e02bc0aea018ec0adb82b6607bc02c2e07dc82c782b60a3e018ac0b0902bf8727062bc19f30b952180426f70aed428b5077cc18645ab0ad85cfc9dc980180f8800aec81cbca95c42b06a1710ac1077801861001b03072e428eb0ac8c1ff12f306ebc2b7d0b09cafc9f5dc42b612f4a87c42b04006a0b4ac26746f107f942c2506e942b79675001a5c2ae326742bf02fe0aeb91066e0accaf0ab09f10ecae0ad10802b660a2b81ee60b1a0ac4e24be4342c3c28e406176e0b0c0bc4a961f290a810ace49bc00670b6a42c360aeb02bfa0b5a018630dc965804032590c10c2b362a2a65e42b0418210779c19ed0b194187e009a89bd97290a81481dbd060d800610b6f47f0eee1d690ec100a8755042c660678614e90ac107784ec018323b21790ac12640acb80709fcabc8b08a9cac28b90acb5d855f0b9006c28b687ca62a05cfcb8805d66190adf8c27e2f6342b760b58018300b3e82ba42ee0b1982bfc0afd0019080410064301042df3ea64109042dbe0ad942b632ac2aa399a89ad9ac2d783c1db73ed2240b0941972060a833b23a83f9067942c3d875a63b04ebdabc2ae82bc07ee80502cf50aeac2b3d0b6d01e2352b0b09c1df90adfc2d250aaf48a4029d80c1 (cond (Nat.blt j 45) 0x407c2daf076bc1d395f00b0b42a274c2ce355d76a0e811e45c07c1882e9d701bfa0096541041ea82f70fe642804bc003990d0100e96430403a590412ea07a982cae075d81d7200dca86055b41a2c73a0dc842804cd40321904100e86410403a990c100ec6430568403fb190134032591411792919c1daa46a070941bf3076881d2c0adf029f000db652057802bfd072f43fb596010a7d9dae10a8100ed643042cb00d7621805d7590e81d7ea86a043fb5d6010094c2901d6172a364075941cf16b0531feca909049a400a23620ae9d3d01bbd072c40102e210043270040b8940101f82ba700407d0aea00101f02baf00333d00233e001dc1e480b2982c347ae0620aea02824072a070739060b6b82a2c06ccc2ba206fe41bb90b5f01ee66280b28046a51b2ec9620907b2594241068982bf272d0aed018bb67e076d019b30050760b0c42ba5078f5eac2af907fac30a8a44073841b3006fd81ee36250b1f5888be42d790a0842c390b8c8187e263078ed89098020aecc18ba076cc19b267d064f41dbd064d08fc0101d42c300a081ea82af83380ae903073819908e82bf01e0626074d800c1d02c2f0ae8c2072fdea42af72fb06ef41ff907f9c00730acb01e6807fe0be800700720b4f42d330a0a42bbd1c1bbb06fc82a25082c7f0b0b41ebf6c2ba10adfc1ffd6212e86a72e30b1e418ed 0x41b620776710b4854fc19a406ad800b9dc1be807db82cec001f43e028029c2bfd0770a9fc1feb5f007dd42be90b3dc2e6e07d9f2a790ec10b3a81bb406f98293e0a4d12f12ad2f5fa01ab10ba6218058fd4ec28750639b29b90ac1535076d81ab1070a1d6ea4e8106c9c2cfb001e02883cc28e8074f890afe02e7107dc02cf2102cfa07dc8eb81c730a5c81df006bac30a4c1f9018e3963c42b041de1076e42be506ab8c801d29001e43c59ac1c2c2360748000750a3941d3b09e98192b0b7cc2c3b374071c0292d071cc1f3b001d03bc1f828e4074e82e6d07db02cee07fa81c672a00c1db076d0699dff81c22ca8640904192c06c8418e206aa018e30a4ac00750ed67e668e96fc4b05c942c7f0b1cc2bbf06094192a0a0078a418e0001cc1b03ac3a01c028e0074d9f0c1c6b0b7b820afb96e81f6807da82cea0b3c81fe6064981c637a14a52340698d9f01dac001c81b41c01ac1a81bc3a81b2a1f252c1071a42dec00c9845041d37070a11c42be700ca84304de42c3c0b290f07a801e7c07a8819a100e9647057e16f41ded0769c1da30b2e41a22068f85d128019ad4a3070b019a40aed4297f865c94b042cae073d996e90a8107eec2e720af97b2484241a83c92b04700ec84507b23e52c10aed54941be006f869db10ac1a65c42b052d989c1c63079fc1da50a8a41a7a0b395d6d90e81)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x167936b0b0c000baf01e3b2a7072f9fd01fbd065e42d65003944f4d077a0e0b0c81dfe141a2400865220659790ac1965c42b042c2b078ccd8800e80e1139077e81ca40b990907790a0b0b82eb10b3d82841e340a78960b4d8032a15410eca85c43b04fb82d3c065ded4f10ac13ba1429e34e700ba85604192900ba536041a200b485a881d635644e4078b41c320a6e68f254a81002e84c82cef077cc19f400c9641041dbc00ec645042c250087543049067c873b707ee83941d7e27053f4bf0b4981e283370b0832a390ac1963e42b041c2ea7c963a0400b30ac0b00ad12b07f063a8c942a053901caa0ba8218041aa1758643a041de90b4bc19637be1b6271218540a0419e90049829c2ce30b0ac2c2907b941d7106d7401250b38829e20a7814d01d74075c01c7d06c082b2a0b0a1c002ea207ffc1fa10b48c00b38028f8075b81a850b4b018e30779040a7801d720d4c81c7b082ea107ff81fa00b48800a3dc1d6d0ac9c2b256400a61210b2f830b4a818e1077881a790b865080428a93a8075b47b8ad0af8afc00a70a10a40ff0a20b2f028f4075a819819cd0b6d41d6c72b1ed767723075b8afc1b42e310afe82e7920ef4032a50c100b9436059dc1b7407da02cec076f81dba06c801af5eca9329041c2f7a20b3ec1de3102eaa0abfdca5a5f507ad56a41ba900c9325057b8f9a997a4ec1 0x10fe9428041e003b251c10b5dc2c6f181c2f07fe42da106eb44060d41e710dca638041cac0719d8ea54a8132c53e6e7003f21e994e81073ed0ec29bd0b5a41c33005d03f43e84905d41c82d7243042f3fb3f906cc41e3c0a7a81cef527641a041cf7065a02d79065a616a58e810760670b190288ded6bc00f40fa1724bc532003d83e45c43c43d01bc1b41b080b8a429b40a5d8ec82928076f029ae076801d30075b81d770a86528042e350a7c429690a7f42c31075901de3066b818750a4b429b906590fe02e9c860107fc02c6037785c942a069f250a814ea06cd418700b9c02d74061d81d69070e92fcdc89e8ddc2e948601a5c842a0401430800f1282e6c0b2d01ce9075e01e660a58829b21b9003a43b45a01cae07bdc2c3da86c42b0429e80b8b1f941abf061d9ac42c28067f019a5061b019f9064ecfbc50fd0b9a81ce7003ac5981cac0630bb902d230768c3fa6160119f8c1abd061d01c780780668c19390c1b780b5b01fe4060ec1ce506c8429e4079881b3d301e2c0b0ea597b12c1003a03c858c1abb0760bb841afd1829a086a942a0419376ac7f8c96210904197c0b5a01fe00738429e006bb418663e9003bc3a05802cfd072996402ebe0a6bc1deb0b9e910b0d440b3cc2ce706be81d6f0fb259024106190197d3e70f5072fc1fbe0b598197a06b89fd43cc1933079f01eba) (cond (Nat.blt j 49) 0x41ff30b2bc1ead06c982e6262d06bf10ec507a8c193d565082af90b6d59f90a81bb5066d15a4013c1ad142d6a3fc65ca94a042caf3a7074c58f1b84e94013a06be41eaa37c0bca42a0282a0748c2db206ef81cbe0801aa33f33e004b84e06a42d663029e40a698dd82c2a0a9a02a780a5f81df42c1d290bab020bc9c2982828074842db00708019e466e060fc29f8728065f81827062e019e7065f4013012b1a80a5f41df3074a01df10a3f42dee0bcd82bab0b2a5a841f61067c41f3b079a41e650798c40bbc01cbb074b42da706ffdaf59858f290a8142914da14f8e803fb18e0163663a004a849449c4b469419ee079981afd07cf99f02d780a5e81df00749428fa0bc8596e10e81421b6ca42a06db290e810b5f40194c9c1081ce736262a0abb14e19ec2da86aa3fd06f813ad4f001281251a012012f123067a41e3d060981e6106be02975077adca82c6d074801ce00a3d41a2e6ff067ec19be72136c3680b69c012712e12417f0a3d02de50b9d9be41fea06fd81e60078f01e3a079b81af7072c818ae36506095bf819bd0629109c1c250ae882ca007cc9c804e14d8db44fc017e1261230fe0b4ec1f0e0b8d01deb7aa26c2b47a2077b435e33420bcb0ba82ca13f907cdc19e7078fc1e3b079941cb1060901b3a62b66e4690b6941be6004944b05f7b2bfa6c12d784390cf02efa 0x400c206e65ca400c60748801060609c01c65e8f250a81006584073bc019e5af0053cfac0147f42d2000506507fe40141901ffa0051a206273c0041a106988010f07bc400c6981ef200207adc009a074a00179787d0315d0a8ac1b6c36037e3b2074bc1e61ca9e54b04030b1f27d1184745dc1d6a0a2fc1abe2e96f4b6c954a041ee6064005fdb71d24a07bbc1ae433b43e0670a2f41d6800247100717145a9c01c5c01d2d0070b6e40202dbe0091724f25b952c10080b79c0201e320081002e90d810071646bb0061660a1e00181e3100816306f900245841fe500807ee801c1fbf00713e07ff80204f801950d810060bbe001c6e42cee0061b80b3bc0146dc2cf00041b60b3c400c6d42cf20020bdc801621b32d18019bd1030a29832a50a01211b50b81bb96fb0616fa569424004d85804c86c44c4907ac020baa0807390eb0183706ca41aff0b8c02f3f4200b2d02cb242c07fd94dc1ffc068a47dc19b737f42d7326a10b6e12a81bf943407c813c13d001331351311b013013f20eac183607abc1b280b9918bce850f42e2f73a074c02c7d182f3e3ff0b2cc2cb142b53607dbc2073d81ce31f6068f8df8dfdcc4df02db74a906fe10cc1eff4ef4f3004c84d04bc4f84dc6bcff870b5b02e2e2a042c06bd036d90a01))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236, v3021]
      cases h 8 11 12 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749, v837]
      cases h 10 11 13 <;> cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
