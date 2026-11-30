import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,true)],[(294,true)],[(667,true)],[(838,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4007000edb7704006e00edb7504006f00cba7604006d00cba7204006b00cba6404006900cba6204006a00db96704006800db9650402403a6194100700a98610400b400a87650400b200a87610400b00a700987650400ae0a500987630405c032e9481002840261d5c1001fc0261d541002f4031d9501002ec029d9501002e4029d9481002dc029d9401002d4025d9401002cc021d94010000001fc100edb45040000005f04032e908100000023c100db945040068009874704006f008764504006d00876430400a200765460400a0007654404007e007654204007c007653604007700b643004007500a64340400730096430040071008643204006f008643004006d007643404006b007643204006900764300400670065436040065006543304006300654310407802ea48c100000007c100987270406402e589c101700b96250405402e5880100000003c100876230404002e5494101400765260404801d9490100a00b94270402002e5094100600b94200401002e4c9c10000002fc100b932504000000cf040190c9810000000bc1007651204058029884810140096212040480218848101000862100403801d8850100c00762120402801d8840100800652130401801948441004006421604000000af04019084c1008007321404018014c85010040053212040000009f0400c84081 0x402350c764380402330b764380402310a76438040232076543804022a0fcb9280401a20cba7280401a00cba42804022a076542804017c0cba7180402260c765180402240a76518040222076541804022007653180401fb07643180401f60cb92180402310cb621804022f0da621804022d0ca621804022b0d962180402290b962180402270a962180402250d862180402230c862180402210a862180401ff0d762180401fd0c762180401fb0a762180401e207652180402200ca32180401fe0c832180401fc0a832180401fa0c732180401f80a732180401f608732180401f40a632180401f207632180401f00c532180401ee0b532180401ec0a532180401ea08532180401e807532180401e606532180401e41a106432180401a20c765080401a00a7650804017e0765308040179076430804017a07651080401af0b621080401ad0a621080401ab08621080401a907621080401b0053210804006300fedc40400bd00fedb50400bb00fedb10400c03fb2c410021000b66803b72d01002d003b72c4101600edca40400b000edba50400b100fcba40400af00fcba20401ce00edc940401c03fae541002b003f6e541002a829003b6e541002a028803b6e4c100298036ea44100000013c100edc8404007b00edb8704007900edb8504007a00cba8604007800cba82040000003f04032a6101) (cond (Nat.blt j 3) 0x1008fbb654824100aa261948241008ebb650824100caa61d0824100a8a6190824100c9a61cc824100787e50c8241006ffa50c8241006f6610c824100c9cbfa61d8424100ab7b6d0424100bea61cc42410089bb6484241007fb72484241008a43fb72a010089c3fb72201008943b72a20100a883f2ea2010031fe0022e8008a89f832ea6201007f43fb71e01007ec3b729e01009e03f2e9e01007dc3b721e01009d032ea1e01007cc3fb71a01007c43b729a01009b83f2e9a01009b032ea1a01007ac3fb71601007a43b729601009983f2e9601007943b7216010098832ea1601007843b71d601008f832e9d601006f43b719601008e832e9960100b903b5d960100b883f1d960100b8036dd960100af832dd960100af0369d960100ae8329d960100ae02e9d9601006ac3fb71201006a43b729201008983f2e92010089032e9520100ab829d95201008803f2e8e01007f832ea0e01005f43b71ce01007e832e9ce01007e032e98e01007d832e94e01006802a614e01009f831d94e01009f02dd94e01009e829d94e01005b43b710e01007a832e90e01009c43b590e01009bc3f190e01009b436d90e01009ac32d90e01009a436990e010099c32990e010099436590e010098c2e590e01009842a590e01008fc36190e01008f432190e01008ec2e190e01008e42a190e01008dc35d90e01 (cond (Nat.blt j 4) 0x100cfb72e55241005d7b6a5524100db3b65d5241010f3e61d5241010eba61d524100fa7b6d9524100d93b659524100faf6e59524100eb3e619524100eaba619524100f94efffb6e4e41010b3e61d4e41010aba61d4e4100ee7fb6d8a4100edfb6e98a4100ccbfb658a4100ecfb6e18a41010a7b61d8a410109cffbe61d8a4101094ff3a61d8a4100ca3fb654a4100ea7b6d94a4100e9ffb6d0a4100e97b6e90a4100c83fb650a4100e87b6e10a4100dffb6dd0a4100bebb65d0a4100fabe61d0a4100de7b6d90a4100b8b72d90a4100bcbb6590a41003e6ea590a4100cebe6190a4100ce3a6190a4100f94ef261d90a4100eea61d50a4100cca61950a4100b93b65cca4100ed3a61cca4100d8fb6d8ca4100afbb658ca4100ca3e618ca4100c9ba618ca4100ecceaa61d8ca4100ea261d4ca4100c826194ca4100987fad0ca41008fcccfb6d0ca41008f7fa50ca41008ecab3b650ca41008e4ccf6e50ca41008dcdea61d0ca41008d7a550ca4100cb4c9ffb6e464100df4dd261d9064100bb26194c641009fbfb648641009f3b650864100db261d0864100c84beffb6e4241001fcbe7b6ea424100bf4bdfb6e58241009cbfb65424100be4bcfb6e5424100bc7b6d94241009b3b659424100bccbb7b6e50241008db72e5024100ba7b6d9024100993fb6482410098bb658824100ab3e6188241 0x402a885a921a0402a675a921a0402a483a921a0402a273a921a0402a063a921a0405bf87a621a0405bd85a621a0405bb75a621a0405b983a621a0405b773a621a04053e875921b0404b6865921b04053a873921b0404b2863921b0405ad536879621a0405ab749621a0405a9839621a0405a7739621a0405a5439621a0405a3829621a04052a879421a04057f758621a04057d738621a04057b538621a0405a2658321a040577547621a040575537621a0403b9432b90b04053443b920a040472862940b0404f6871940b04046e865920b040532317650a040567536210a04022547ffedba990404a347dfedb96904022147bedba969040479fedb869040477edba869040475edba7690400c7e402ea5cc1010f11dd1c7b6e5da410139ffae1da41013951b7b6e1da410138fb6a1da410138772a1da41012fd2d8f93b661da41012f52d11af6e61da41011a518ffb6e56410079d187b6ea5641010fffb6e1641010f7b6ea1641010effb6d9641010fd0e7b6e59641010f50dffb6e5241006ed0d7b6ea5241010cffb6e1241010c7fb6d9241010bfb6e99241010cd0b7b6e5924100ddb72e59241006b7b6a592410109fb6e1924101097b6dd9241011efb61d9241011e7721d9241011df6a1d9241011d6ea1d9241011cd1abe61d9241011c51a3a61d924100dd3fb65524100fecfd7b6e55241))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101b95d6190e81018df6d3a4ac1018d76e390ac1018cf6df90ac1016bb65f90ac1019fa61f90ac1018b76db90ac1016a365b90ac1015d32db64ac1015cb2e350ac1015c32db50ac1014bd0f2d0a8101aaaa1ee4ac101aa2a1ae4ac101a9a9dae4ac101a919ce1dae4ac101a8aa16e4ac101a829d6e4ac1019fa996e4ac1019f2196e4ac1019eaa12e4ac1019e29d2e4ac1019da1d2e4ac1019d2992e4ac1019ca192e4ac1019c2952e4ac1019ba152e4ac1019b1d52e4ac1019a9952e4ac1019a2a0ee4ac10199a9cee4ac1019921cee4ac10198a98ee4ac10198218ee4ac1018fa94ee4ac1018f214ee4ac1018e9d4ee4ac1018e194ee4ac1018d92e690ee4ac1018d12de10ee4ac1018c92d550ee4ac1012cd0ee10a8100ca97f61daa4ac100ca21d2a4ac100c9a192a4ac100c91d52a4ac100c89952a4ac100c8218ea4ac100bfa14ea4ac100bf1d4ea4ac100be994ea4ac100be11fd50ea4ac1017821d258ac1014e219254ac1014da18e54ac10178d6ea1da50ac1016e21d650ac1014c219650ac1014ba19250ac1016ca1ce50ac1014aa18e50ac1016ba1e590a81016b21e550a8101792a2e486810178a9ee486810178216e48681016fa8ee48681016f10ee48681017dea2d88681017d69ed88681017ce8ed88681017c60ed88681017bdced88681017da9ecc868100aaa1ea48681 0x101dbfb6fe62c100c9f2ff6628101daf6ebb62c101da76eba62c101db76e7f9ac101d97b6fe5ac101da5d8f6e7b5ac101d876e3a5ac101cff6dfa5ac101b86a3b71a8101afe9fb71a8101ec721f69ac101a8b2df65ac101eb721f65ac101eaea1f65ac101ea61f6e9a8101e9ea1f25ac101cc1e961f2e9a8101e8ea1ee5ac101cbf6e7f96c101c9fb6fe56c101c976eba56c101c8f6e3a56c1019fb65f996c100ae71f661681019a32f65968101c876e7f92c101be7b6fe52c101d9a61fd52c101bedbd76e7b52c101d8a61fad2c101bc76eba52c101bbf6e3a52c101bb76dba52c1019a365ba52c101ba76d7a52c101b9f6df992c101badb976e7952c101cca61f952c1018fb65b952c101aff6fa55281018a32e3652c10189b2df652c1018932db652c101cbe1db652c1018832e7552c1009b72b66128101ca61dae52c101c9e1daa52c101c95bf21da612c101bea1d6592c101c85be21da552c101bda1e595281010a76a790ec1008f72b660e81008ef17660e8101caf2b590e8101ca723590e8101c9f1f590e8101c9717590e8101c8e9f190e8101c8697190e810088ea2e5ce8101bf6a2d90e8101bee9ed90e8101be696d90e8101bde16d90e8101bd61e990e8101bce16990e8101bc5d6990e8101aedaca1da50ec101ac21d650ec101badaba1e590e8101ba616590e8101b9dd6590e81) (cond (Nat.blt j 8) 0x50f50ec21d506010a9653806a1ed96c107d0782e2016856addc95ed5f4f0fca73804b98bc29ee08681a7b653a055d0186d1f64340f200fcb84043f2a1e010fc8638072a36dac1c86d92b05af405a21fa734062c59d9da55c96a0025d904116da76b94b041aa9db6d2c13e9421061d54a4329c86010fca718043f29d6014bea7b952a04adcb841ca9d6d0ec1521940b05594795bd5aef19764ac100fcb640594e50ac10fc65380405a65647bd6b46645fe27e1ee47c061a83fae1e0176d437152e54ad6a5b943a056cad875a043294c20101abc7a43f2e1e0163e4762787357b90fca658054f56fc8d43f290e0112e5e4568c76d94b0729b652c11225ac7f600a6424042990860100fcb7405adc186c6f5984210907a508424100dcb71051f83f288601a3b842a05da40328c901d76e94b072b5d8e81012913d85c94d9082810a753080405347220fca928054c14e95b18b86cb729d8e417329f6dac1dca76490418666e97ef6a900d9647051a02a1c86010a87438051a03f2d8e01341d90820107642180499d3a772a5924137a0e4664a5b963a07950842414be6a6628537642a04eec2a1d4e010a96508069ee5968123600652010429d4820101be148003b65941ed642090509508d7944ec4a402a589410a8731804ad489c2a0c4201317420a040a76b93b0729f65ac1670432013df6ebfa6c1 (cond (Nat.blt j 9) 0x16307f900fdba6051603f69c60136a064d4a99f817e8036589417f4623373063c85dc2a32a365ac16f40feda78043f6a1e0100eda8504ddc192312b77b0fda73804b81dc99e8bc03f690e0100eda45043f69ca010ba1e76210e00617a9ee10a8100d9423042fc6ef61ba52c10fcb868071f618e812be010857e17fc9ddec57d59ddf997bd89418fe00764250418b40a974380440a11200e64fd52f4f96bd6bb0eb2210fa063883f2a0e013ac3644286c2a1d06011f11ed0f5017e8cd8d8179899b19364ac10a36ab00fe9de17e09c1ea819277bf5e85fe064bc01d908010074325042a5d0a01074062a4390395d9ce0094321050a5906815ab009421305086542c100d9645056f15c83cc0364c9410ca7438041c41ce9d764ec1a7b954a069ed90a81767954210904699b90f074c65d94b04abc1d407af5f22a40fca6380579c8fdde56f58fd6dc18bf2fb0fdb428041839ed421090729b50ac1063a428b2b590a812840680ac4f50b123332b3270fca318043f2a06011b33ed0a701d8002d0c9415bf7a65af06673b3194ed0ac1653d42b043f2d9601ca7d65b048adf321016c16e98c9e868ee50a81a7b942a06a2e50a8107700ca724043f2a0a011a73e107b016b4ed818eb5b422c0638c2a5c8601061d5d95de81e96a5a9d68d4f45ce086502c1d54210905aac019504c1182cc1e7729d5241 0x72e7f92c1cb6fe4b044ea9f2e5a810cb96380432e596017f1632940b04cb8313907532080559c4d01b44c81e800670710cb653806a32e5a815361250700019e00fa4b14f700db8650432e1ce010cb875805ce190a812e153152f7f1060843f829d5060112f17b005cc6060d419ba1c2a48d45d9df54dc19377f55bba7b865a0696e18e810a7542805fe14a85d05d404a100764240419ad16a3b4066d401d904810a36a1060bc5b419330a1063e419317ef6fb6b74402a1cc8100a97520402a1d4811a600dba85051dd2c468c18bc062b96c56a403a6114122a5325222be7b27e213416b7f40c7542807f9084241538077770853942b0432e18e01ed86549042a14c20117a37a594c241d96fe4b071f659681013a830fdba78052b45e48cd9c40062ac18a97ec136061d5ac92f0a4b477e0098627048dd3ac18eb00ba76504b891a83ac19797fc0fdba8804193f064f57c47a43b13842ac2e03bc3c5eacba4ddd20a540384adc32e196014b6103b438c4fc3bf72a192417e30a86538043c4006291f943f6e1e010a60097643052ac18e74032a1ce010ca8758061ced0ac187b965a061d6d0ec100a732405ee43a02d832994e014e8cafdb6a040102f8329c4201427105187003f6dc6011cfc42ec32a1c60100b8712072bf6e28100db8750407fb632102fd46c50c48a9ed086810b2064940620)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x428005270b81f50a8062dc19bb129066847801a34d942109047804d04d5a9889c3e44dc69c4e44e84844ecab0aa9ff8826196e52c13e90be01491bc82d5bf83c429019d81f60b9066d818740a5068c47b90e15a818346419fe170067907c818b4066e0498197e1bd0b764280418b736b22423f1342c690329d4e010cb7218044d43f07d8d8481681bb12f00e964504a98a91a803f6d960120a0fdb868044c4f88a30ee84ccd7f6865e94b06996e52c1d65e94b042d02f8e345d00062b83fb29e01067b59fca9d0ac6885982f87a90f45bd0bccfccdd5dc03f6d9010fdb6380403f6e08117a0fd65380402e58c0100feb86045e4f0fe8638041832370865e42b0759790ac10b30a9cafed6a072a3a5ac1167013b4186b4eb441f8197f060f41b819fa1b74215337fd00963210419e61ba061f019a00ee065986940210c941068a40150c8c10619018600075434069d6e4ec11b8a5b843a0429d486011e51671690c19ba14fe0fc01bc19029258f90ac10b01f7004ac5f89a01fc2be1d6e52c10a10018b3066d803ae50c13eb00fe945041fb2bfa6281012f8183c4bc0fdba58041c9e067a869cfc548c19f27c3844a4197d061b46ac19710bf064dc196f060b41909b48f4c8663990a811761adeb4210904191eccfc43ec03f9914156c5385b2e3f9ac13c1d21ee50a8187b642a061ee54a8163c 0x1069cc1a6b2a01b04231b225abd9e41a27060cce8c3f6d0e0100cb866040329cd010ca7318041d09e4328c42014b8a3b421a07fa4842413b40019b207913b00b9652047e4026195c1a75b94b04b426061926150c2412e9ee152812e2009ed5b59d41837001aa773e121063d81a247600669d5e918818322dfb04896b96895a0182e66e2ae0c87438061ea552811c1979060899a01c323f6da810fc8758061d6a52c1075421804ff0183ae954309051a4addeec05ac6243724ea0c873180405643c3f15b0ab83f6e0e01068a002d909414ac3660ca831804056273a7300f30e3230069bc18f21ae068891065e55b0600ba94304324600a8625041a670018bd7bb0f16b9421a90b0418342e01f85051018aa001a316e36a31aa0ca82180447b80ee57a87a943a05cea50a8106298056753700ba871043b94f8a82a2d90a810fdb8180419f90659d5f1b8002e60481477819640a0432a0420101c8038c2cc18e2068fc8803fdcb07f11995e02c839c1d4198f0bb0c1a266b82e000b9641041f48881f81fc28418294671b21ba5af1b51b7061c4ebd0f42900530062b83847f82c418e00b90730640e5068f47e9191cc819e4132066a87a419851ea13e29ac06a4032a1d010ca8438046bea2e552811611622b306094f0f148fc43c00062a80250c94100e9422041ce9ee50e8106a061cf2ffa6281438) (cond (Nat.blt j 13) 0x429cc42010c53108055db1761ce8102e9ba52c12aa069d54e990a81064e0193c722c5d763a04006af0ea81820267060c07063981afb061c01a33274067818e01a64730069a81aa23ae7d80a74308045749d1237ffe94309049f4182a27bb76e94b049df2bfade81001a6106adce94182bcadb87a058b8186a0699083a8064e1bf85e4de0358b506fffa5082410018be06bcc1868349bc3294c601356c54d90868127701eac6a95068981a24067d818fb062ec18ab06194183106095fe402ea190106289a893910d01aef068e1b88e881a78006542304b9499c5d9c8c3fc19b362767d48b29dcc29d0860114193047e6f60bc1710b3fe94219046d8cff2b619681a5b642a0440002950d014732419670ca5218049b49ba96e10a813370329f652c10a64208049c8295082010a742080498f297652c123f23ccafdb7a0696dd0e8167f001a7e6ee76026b23726c23823901e805d9ddc4e81a3d06806b81a7ab2746491c6066e1a9da8c186706194ef4eaca901a6c2a506ab92ad3bd3cc18af0b74218043f6dce01cb9fe6b04ccbf99082412a32a2314d4dd407a63f850342c060f04d8a945dc7f45845a15819f8a3a80147a54c4d4fe419330fdba68050a8183a0fdba38041ab876f132061ac1a33063c41927068d5dc5dec19b60619c18b3060fda95ced0af72190a414ae4a4069959fb1f6e1a81 (cond (Nat.blt j 14) 0x106bb1606cf81a90b8186c5f1f6a16816e337306a06ab8bf5ef5ffc18396bb00c8752041ae8dc75329041aed066dcca1e8c2a83d31f619681075310804036e9c810752380a86318048e7b618ca410019631fa187b4298c4201197a88fc006b84294031d4d016d906388bc8036509417f30609cc55082815b20c73108040060c41aba00a75430590609c1833066cc19af066add77d7f92edc75d94b042b019343560ca510805dbcf00182d06ad01ab80086541041b2954fe41837a85b94b041aee6ae060b8186000a865007ae995241c7dba6a041a76066c4192d062d59690c28152e65a943a04a06a0678419a164ba5159961086814f64b075a843a0400608c1a732cc3f01b1060b81aae06b99a99fe8183800a65120402994c8115498e066f0197c76e76c7ea2e43082bf51d88af11516320a045ad3c431d442010fb758421a052a400c753080431d4c6015f60672be01fe81a6a00a7643041af606a8002a509413e50608ea1ae52c106a881aba67a7ee7fa060b003150d0100c7532053e9d6a50e8175a863a0419ae76073e2b62b02b11831d8c6012adc5db84a058e10868113b4e147b0ec001aec3ba2a4067c19a19c9c7e6060901a63060c018342770628018605f6ffa62814002e9d5c1061d83fae96010feb7580419f725c73600e9425053064210805542207b0a7631804c59082810e8 0x46ac39c38d8ec3903940062a418be72c0b2476062d0ef01b3406db04068902d3176e9281577068ac1ba5061fc988cc018e90b50787f31b607c069f03fae9a01001b310f506e8c18a9062402f88067bc97e71c3007653004193607032d064a8006e84180e142ec1b2f0f31819ed1df9431d486010075321042e91b418b70ee0a65a77e50638c2d0890ca95841a76069972ffb62810ba0ea1336fa0bb0bc0bd6320be001a7806cac3bc01508481067a00194c8417bf0b54218041a3a0fec758041b21061cc18b100ed943071dba52c142d0649c2a43982815fd59418bb00db75004c843fb5d601063a4d803c42e43a02d018390b20018774c1b7406bf828119018a20a106c88399be81afc061b8187a068d1fd9fd10f0cd16066f0197c064901bb357e7bc207068b02948420167133500a5424041e8ccc3c95e83fb29a0132f32c062d46fd4e9d0a812fb0e4ca7e94b0418e3001ab706ad418717ee06db81af807a43e061f01ec32a19601ca8d94b0402590881009864704025d91c132f32e00e9745049c5daa10a8153a842a042ec18ba063c82c03f294e01cafe97a0401f033d067fcca40061941868201af4066f81ab306d881b81af006bb1ba10c90c0c882d018704818247e206f37807d7818381735281418f6063d089cbb5af17d018ea00db87005ce9946810fed87804b001861061901ae8))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41aab3e93280639714f64ac1070e018f432532a069d31d764ec106e0709829d90a01063982882a9280fe4de428c9ffe50842413b006ea41a670c76428041b2d066f01920c7da86a04b2eb75a842a04bc4192c14bbc8a16c36e3e52c11750018e906cb41ae107c07d06f983c818e0063b018fe06dd01b7206dc1db12d81bac063d03ccff01901aa4069b01a640f40625b8c5da43a05f06e4ad3a50ba0a7068b419ed2eec5d863a04e2a10ef3b836fa76d94b041af60649cb8c1933da6e94b0717698e810c1ec384e996d43d03dc60f367763a421a045d49001aba068062e418f7074da8e94b041cb176a0e816a957d0018200f246c76b842a05dae10e8137f062a02f82fd8e1d690868116eda4e92b04006bf81ab2069841a77062c41b6506df55068e44bd10601370feca580418ee068d11f83d81b3e060ab175d0e81069cc1bb54a306b06c06ca81b28064a418fd0ea12006706ab1194029d0d010a74318041a29061ec67f70a63208041b68a6b843a04dc87ce10e486c136e3751651c48f5d3a4ac1001af506aa418a806eb91f019220f9064801b3c06dd0c068b802d50d011d18d6068ac1a2f06fdc18c19018e50f100a763204ddc03b69d41cafed7a043fb696012ed00dba5004da43fcdac0141a25069941ba74750628418bf0e1081afa063f418fb0bc0f2069f81aad7f50f313c7234e3 0x49cc8cd106ac8db818e0070d01c75064c0193a06588036a1c010da8738044fd6c88c83d0ae14e190a8107190dc803b6194106a9032a14e010da8218041a322601272243a928321506014bf5fdc8db65a04006bac19818019250e10e94bf43823f23826a201aa94292362b807190ee01beb36823546b06b9d094d9418b7424063b419310feda6804ca8b00dba7004b475a86d94b04d9cda0bc4da52e8ab81a2c2bcc7db65a041a7ba65d94b057db1f594e812f4237263001b6b06ab81ae47d9063f82e83892e10c48e0197c2b106b80ffb7108424100c432504cec18f822f3fb063901be0069f82e4193a00c5431054071ac1aa706a8c1aa12650754b7241e4c843fb6a201079a75d94b051ac5d883aea7db86a05799b0c8f6a1b64ac12e76e30019ee0ca863804c932bfb6281001b6006a8c193150a981ab53f3332063bcc0718c18ff330335069fcd07a3818f30af0b74ad4260b03be40344b701c2548329d46010018fa06a84192f48a901ab33f1330063b4a0718418fd32e333069f4b07806adcc063c42b42d52ad0908ac1c30063cd184321c8601223301bb4069c8d06fd84888d41afe1432190a01758642a04af86d49e61e990a812694929531b35b90ef061e441e2067d40064a97d8f00a8643043f8be90063fc2cd15b72b243f1bf061df6ebe52c11bf067c8006cd81a790649ca27c) (cond (Nat.blt j 18) 0x107a4222b8a7d965a041af842701df5a941caa3a53a706fdc026190417e24e446606ab01aba06cb0f88fecf8c5f41abe3fd06ad15c15b11f51821ae50a815e32f7270324001af806dac1b692702ba0f73e0cad943a041abb001bb3065981972071b048848c29c1c2c070a82849d828cbe51984a81ae8072941b283a54313a62792ff520063e12b11e4ea4fe41a41aea46a2773c1a3e06688291288336c0643733ab3ac4fc3ad4fe06f069c29f6d968127363b330005982b4db028cdcc6069b8eae1ae552813a81f7067c4c9d3e5cea10a8117e66006af07f71f6d0e8137252767900e952504006b8c1ca63e02761431d506010e500c7536047f01ca006adc19eb73a652a0402c4a028003b69941268062a09c87b9c4f006ad0d9dce990a810679c0065841962064e83d01e43f13c92a1b06af10f062eb06be90e0de018ea1c5a81964105069f81a2a5be86a954a04196b37e1ff06984bc6196a52c1123001afb076070064d43c43e53bd1a09bc9a09e9c4529cf800064f4193e064d83c01d43e13b9291706ae10e0321d4e012e6071c81901bf91f706bd50ccdcc18e500ba953041b81bc1b41c38164064f831fa1f7066379077068f0bb31f6996812682f8133225062f41a08981a39001b7d06b803b01c43d098f6a3a5ac106ada7e96b043acb841af042e3f927606bd0192e4e8461268 (cond (Nat.blt j 19) 0x1501a403b651c13fb18fa4fac1c3b06bfc74e2218a41b2b073981af306b9d2c0198910a06ae41b2342f42757f001a5ba01afe06dc01ced641bad066b8039908813683265374eb426069ed180db9380006cf1ef836190a01070ec0350c94106dfc2c5a34e0656e4073a50a01afa066a97f8800ca974052f128b29f50ec162262006c901aec7204a96ee739642a0528d6e72b65ce817e227606be88fe8ed90a81318640a041960001b783a917218779af41ce24363e9101c7806f99fedbec193f5e906c869cf50ac123a239317640a048e8006dd4e985bcfe419386ba06d881a6e28706bc81830438436001b2f7b106e88197f681b740feda3804036e8c815803ae51c10a330e885ac3e8036e94816b53b53b70709ca8d6f41afd6bf06bac1b3d072e927f30096541041abc060a90064c863355f44ad42d43043206bb1ae04a7d865a0697618e811f32a91ec76e001b270668dac41ae506db05e589dad41ae7065dc1ab95f14aa27f5b906be4af81ca307e1d3c4df41c7f28df083673667635bb6b90a606c8c1af330543236c001b601ec0003fad1414fe1ea001b236b127b5b506bd41b68379162a7b963a0418b606ce0ab01ab42b9071f81e4036ea0814eb071e4afc42b6a86b42b04d80fedcf16d0ad01fc1afc2b3169f594e8142a001afe06d8cdd04f49d96c01af06b206ae01e8ce761b90ac1 0x1072c818a2061d8187a061b89d81b602201a936506dc002a4c9416ad1c1b2906aac1a6700a871205ce9086811692e7361e994e81875a93b061ea5968106e912cc006e9c1bbd067e53dc187b0fec878057c818a6061061b82c5f80e0602fe63806de1ce9cc01b66067dbae9d924131af42929ee54e81061377539421a0478c1b273bd3ee061ec1a390feba8805dd01beffe96329044071c12b1d650868106df0321d46016330323a596814f40c85108043ed45cc8281002953a81c7e26217506cf1ca1c901b3a4c97b40094212053067ac1a27272369ce8114320c420122c76d23c069c4ec8186feda86490436a1c601001fdbf81d2127c0076310050068841b333138fb69d9241c5da73a041b6530183906c8c183d7ab2cfec19e10678d006685ef41b2b3ab3bc061a41a276ed180194c4810c853180402594d41c8d965a0404bc071c08d059c1b2e231537421a050fcbb194a502c1668317520a04006da01ccb817e81b3a6fc6f206ca019b806eb44d8ef82fde1a7212e0219086010964218042e50860177f071a52bc183b060b4196d22d3b016037f06c9c1aff1a56f37b1639421a04dfc18d2d88a49b09ac03294c011f8317620a04006ec819b106c06e994541a833b71a06eb06dcc1cf03fd10246442a5714b406aed318006ec41b607e206b6ea073bd0b81ba53b617f0d8901b72066c13))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x558818b90b076d3fd06e94183d06a9c3fa6160106ea96ebfa5882411315006ec5650728418b6063e9e929ed94a8116e07680e8021d48601c87d65b040070f43d5dd01d794ed0a300eb945043941bfb067c5a3f4da7e42b057e14ec1b6207384010840c1068bc1ba7068dc1a39069d41cb6063dd5063d418e734ff93b53bc1ba977507e965e42b05b98406ec81d81bcbb9de01bba4f1753942b0508036994e0136543941b8908c1f16b81b81abe7e6001be30ee33b67506ed5db41ba324fe9bfc1a35063c568c18f3072c81f1ddc1a3f6fb301bad00c8754041911463a75b41b05d46502c1300369d5010647bd069d4036a14015a80fed8580436a1d6010e00fe06dd8006eec1a2d063a55ec1d0398ccd9b41bad76506de41a37069a41ab9069d440c8750805c0f875a940a05ee5cdc1879141bad22b16f6f5001bb80e37620759c1a2a063995e04e41c46062f01b7606fa8cc01a3476466c06ed138c587a952a061ea50a814be061d81b781ad2286b60f63769b90ac12f17b9001bb4060d82fdcf81d630689818e257413567a00965430418b34a1073d41be54a206c32b66506e95d9c1b710688c1a2f068dc3dcee14fc7add948941b7d6efc7da63a050cc4903a4f80d94fb41b744274ba2f9a8b952a04006ec01a290690bb32866206e89ce81b6e00a9420041a21068ad3fc1a82a5086017e8 0x157f5a05a60f900e432505be5bf5bfda9769f90ec1076ec1be8061b01c2006ef1695fa83f96831765ce81c8d973a0418be062f01c2606fe0de569a0e590a810a975380402a60c01759642a041b284f87f266e54da81a041baf064e6a2d94a81521076fc184006a901c2b06a943904d8e8daf41bfd7bf7b5070f41dba07d00a4325044941a7a06a994b4d36c0e64f306ca0dcc1bf806fd1b80dcb1f690e816a34aa063c41aad4a400ed641041bba4f2a8b943a041befc7da83a060ee50a8147dc7db83a04242f6ee128076b41bbe36b4790003f6e1413ebd86fe4b076e3f9ac10b86428040071c418a01297a8070c16068983e81bd0a551c1afc06ae002a5cc810818e56b30e706fac006ff01a760b51273746ae06fb81a6e069e01aaa00ba963041bad0b965180402a594816e3076b81ab75b942b7351f07a507b1377f977706506fb46bc006fe01c6b3c48de881da74fb0b1403d01c2a068801a508d15f84b40bf3706aa06fa9eb01bb8069a81a74070b90bdcd0373006f981be26aec87d43b041991e018bf07206356e0f637864fa8ed5aac1e9fd41aad69785b703ec4e41bb1001c69061e01cb534485e801da54f90af383c81c28067f819d084f62656906dc01bb2069981a6806a90298bf80369cc8106fa4035d8dc10fed638046374c8da75a04e566066b818380ca9758050bc18ed2a60a3) (cond (Nat.blt j 23) 0x41a7e06ef0bd1eb0006b068a41db706bcde9dfcc19f706dfc7bced418a54f763deda6209040064841e3b069077f81a392cc06b941e3056d0097321041dfa063c01a26076d14881d7a07092610c424106fb41aed06bbc1b2b06cdddd44f0800974210419f47a2077c94bc5917fd7957f419fc06a881aac06a801daa06ef1d2594a81062ac18af7ff501e2e069521742960b042bc1c6e0649983ef06381cd32365d681cad975a044a8cf1fd29765ce8106cb4995dac19216400600758c1b347a006ec019fe06f981b3076e077d41a30007631204018c40c106ae81e25078b41b2233d0874218057cc45784275ef6ef0719cfd02062e4018cd9c067e81be206cb018f206b90506ca1ec9fbb236e9681123001ce16819f806f801ae05f3ca7d64b057a97ac0063c1806aa81bb6074ec1b2c77806ea019f606ef81b28063b81da44f2075a81abe06b800329d5815723314217ad5e9163c87d64b048e87b5d802c52b06b81ceeca8d64b07a590824127b06eaa10a582c1dca960904006fec18e1076c1fae9d2d8ac10c8741807236e9e810018e55021d4c601752960b04aa10c5482c12060018e166a2d952817620da8318041d79318420a0421d50e012f0062854e1c86812c689d5258ac12a80854208040070dc18b906a9c1aa906acc1ae51627e1077981bf7525075e43c0d0ff0738803729c415b9 (cond (Nat.blt j 24) 0x5f341db306e801ba47f0101c766a6669009642105084fb41e3b77143fa7b843a054901aaa6fc5394fd070b1fc00065941b3c0ad079f01a6b070cca06df5eec63ac00a7544041926503dc01d508c106f076b81b7f7eb682a5cc601071981b32075c41a60068f01c2006ff9dd9d998f41abe072b98f8fa01a6ea87b64b041c01b7532607d76d77917106700196006cdc2a01a66070b8506de1ed97077d15881c6406cb81b30068d9f915c469998589c1a3e068e81bfe77463b077dca9659058ec021cc481063062065a0ff01e6f7600f106dc81ea169d0e8106485dd45b418c00a4069881c604c01d0c441077bc1e7206cad356c08fb419d9e41cc1a39078801bf7001b310a24bf075c4182c06ff01e7a069801c3e06ca81b6650182e2402a589c138d06fdc02a509c10064203041a352fc6753341373ec060cccec18a9c8fed6a041ca8e94310905cbd0db593a4ac1c8fe96a04ef0006c812dc193c074b92ac193807a079a418203018f4005421004391eb402ea1d4100dba8004890182306bfc1c3900a64250418ac1e373c12e06b0612f3628001d41a3306fdc1c3106bec1b2700a642104906f91ed0bf01aa6067e90c6a42c106edc0072068c01bf4076f81e6106be01b24280329d4c14ae074c14e9fdc32dd0e011651946260087544069d50824127f0b97a206e8818a8731a90b0772988241 0x4021d5041079dcdc01c3d074dcd4ab077981b3d06ce42e01c6936c4b63a02691c006de03a87072c1c079d8036a58c1394077901b6f06dc41b7b0a96548054c04986c85dc1e3a06ef01ba20c754380432150e0106098dac1aa67ac37b985310904d8898c1b375700718c0065f01d6b06dcc3901aa2078c065ad3d5f81eb306da81b6c675069e81c3a070e1ec1d919dc1af8066d90cc1ea1064a82d032a486010a7767078d46ca9d65b044b82a550e01433542960b059d80065dc1d66102fc1a7d078ad5e41c65071ec1eae06d946f59e16ed79d9c01a7542e070d7b5950a41601c667620b50a2ed65209041e401c2f01a7a071881e2806d881dbf00a8753058f84674069c41c3173b00a96530429d50e0173d078ac0065c01ba80c2e01a76078915c81dea071d01c81c3a06da91bde89ea8021d4d416dfe41b373f13f56f328006d942d81a7407a941b3e06da076e23276ac069b01c2c070a9e919a41aea066a01ce63280ab1840ced4b07ddc7542904cc80065b01e2056e071c01c41c02a01e7d4a700196b06d8830b306cec43246a9069a41c27066941c294c1a71077fd5b41ea206ce7729d4a41643f41d81e7b06e001b6006d8c26bd0b106ce4c89a9c1a6777f07384c8c1c27065842911069bc1dfd07a815e91a1fb58075001968076dc2c01a6e077f15a81de2071b01a81c3606cd81b38))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x53d1af00063841c3312906b9c1ce50054315041e7a072a81d6606eb81bba87a654a051cb655042414761dcb01c763ae061980066f41bb512506b8c1e715bf078dc1ce107bd01bab06eb42fc1881c776fb46f716474101b77642950b0659508241072841b3b072ad6b89e0e4ae46e4af06ef4012207bc5347106b801e6e3d90645eb072901cbe06ea01bb41c18ac0619018be06f910f11a81db43aa581862071c86215cc1ae4072a8d0f906db81b6cc7d954a0729b656c10c7420805d2994a81001d2f072dcec81af137000d4d906e881c7a5a70c1e7096531090551c0066c83e81ab8079996d01e2c072d82d12941ee92d1a57073801b01ea606e89bc11901c7c06eb0206ed018a26b046c1a77bc062a0183a07288e885465067900060cc3d11bc4a6a2d94e81431950b04186106cbc1c7f4a3954310904006ded2071cd6801c710f506acc1e611801d50d8107498b06df1ba81ba6072b801d4c481062a4186f191941be72796bd060cc1aa5c7db85a05ed1ec81bac008531205ead19c006dfc70f0341cb6062079f0ea01aae078f01b786e643a55b071c81ba206ac0643e4354e606ea90e0dd4de0036e9d01364060bcced5eded4cf41d2110db01ca93a406b8fa594ca4136133eed86429049941c6b001b7b443b01b7e06aa81c6e5c9072c9e3a443a06e990d0dd0182c7b2078e01b746e2436 0x54ec035908c10f5d64e52b04806fc52c0036509c1dbfe95a071f650e8106db81b13e00365494176d439521a07f9484241001938064f93b8032a05014a600a310204020c400100ca836060f28428101406fa01ce0162068d01cb606be17b41d2a0b407bb81cbc781bf4141bfc5b85b7673061b99060d019b6076a018a23b63e0072c819b87f252c2e00e73e7161e965429042932bfa5a812e84a1653921b04013e06bf01eaa06f981cb206bd1cd12a01ce007cb49bc1be406fc018e473e063981da6071b801d085011c42438801d040810c87108041961065b41bbd47c19bd41cab3e3061ec006fa44e81cae06bc1cc8b9c1be2730074882b0fc81f292a70fed658042f0036994814a50639929929c006f99cdc1c67062f41d7f06efc4dc1cab06bb5cb41cff0a93ef4c1f2606ef41bfb7e97e54221f7066cc196f0658caac1bb94a5ca6d92b052941ca6063901876070a80062ec1d7d13507ba81b25441d8c420106bc81cb626506f982e7b5904241081873071a4eec19636ed47401fd20e99068100c8734047c0006ef81bbf12f06bb41e7b06edc1a210728c1ae572547906ed41cad5ba073dc284f9c1ca92c1efe06fcc1b7f0b1004210604b0076421077218824106d90a842101cb4291ed1e8a811e419a80af3f76be7be00712b06ef41be55a063c00ba86504197e061a8ea01c7a7ba) (cond (Nat.blt j 28) 0x1520854962b043cc2a150e01ca8d65b040074ac30719c18b9402a46b41c3307486a2e5968106d898dd888ca8187e068890800381d25081a3b075d43901f2806e001c39069881ef0070c01a6c535064c0d074902986a81b68074b01f792bb070c81c3c432063a8186c2090065427041b01f2607c901bbd76d00a96200419f24fd00b652504416b0ff072dc1c73066fc186b2670853108046ac1a221ad06b89ec13d7f9950a41001a3c0a01a4070d81b62074990b018e40619821cc420107d8019b1072dc19ed07bbd8f419e9074fc19ef064a41f686a7070a41a65070ac1c6713e06cc45d05801f2f1a71a82a42634e21419a1072ccab5ab818ad2ac17b0698c0068e81f86881b6007bb98f01f71070a8365952010b965480418240799c1efd07bed3a859019e6067a85cc1b2e17113c1a506c889805e60e9d0681072bc0073f01ee407a17e06cf01d2007ba81f6d2af070901c26070c01a70073c81b347746294e8529741d2e074981936072a0806491dd9df8192607807798cac1cae331f69528100eda55044424062f018b2073b0183e075d01b7b548424123bca6d52b0419b2001a6373377f4e4fe95429040063e41cc5dc1b35074cc1f662a806ffc1c29070c57b1aa032a1ca014be062881b418b0067a81dbc062d8021d08410c8421804fc81ce40c7421807236d52810608b1f6e8e81 (cond (Nat.blt j 29) 0x41c7006df01d60064813e01e700f207dcc1bae0ba0ab0688019fe67543c001e25435210a041f6407e9401bb071b41b79074f4b065941c7d523463063ec1d29090c199cca01cef074acbb01b77063f53d51f42dc1c61070f53f029858019f5061ad0e4007ab41a721ba06de01d60071801f2667407bb0a2f706dc1dcc4571153f9a8cbac1b76071b01d3c063f13d11f0021908c106d8c197507cf41df707ea17ba9d6e12c16a352706de81841d607e04fe4ff001a6f1b7071a41b75074e47065841c794ff43f063dc1d27063e53c41e690eb2e806dcd1e41d3d070f41f2367107ba4bd01b6d77007db01ba70b30a4071ec187d101ca76f24a20639568418693a0077fc4f019f94f8001a6e1b6071a01b74074e06065801c784fe43e063d818f84f0079a03a8b9c1b7247807c899c01ee82f306db01f6b06e982c828c1d3c071e80365948107d0c2061ed2801ca50619cdf818e313a067dc1dfd4f6001fa8068c01968063881ca4001a6b1b306dc41eff66d07b9432f0649652a041f7b071901b685fa3bf06da9af01d34064f01c744fa43a063c81d22074e01c3876b0ae42d466569430068f018e60739819ec067801f41c34002b46c41b6f07bf41fa0070dc1c75074bd41c1c6b734062f4183507cc81f23141f2e07cb01aaf779067d54998c8186b766067e4183b47c068b41a2773c073ac1831 0x175cb43a049001b41e81dd207ac01f1086e42c107dc018b6073d13cc1e2a06da9fd96062d002a194816a80da865804ddbb6be62c13f90eda658041868b86f94b040372d0c186db42a069b6d0a81edfb87a0419390ed8658041df4074981d72ed8f94b05db6d0a8100dc841041e23a76c84b0538c1ce0ca6db4b040072e41ac1eab079fc1a02822079d01e72079c01e6c201fb006e9819ea066c0193a06df01c347e606ec81ce40db8758041d73205064d41bfb47d3d3c04070c41ab34696787a400b8647041f27a75c92b049072ed1b51a00072d41ea7067079ec1901e6e318fd3b41ba27e200dcb830419ab072fc1e6b07eb402194841064d82a484201070b4037248c1067881baa078f81d62074fa9db24ac176cb84a041cb4842b91b05195180df5db2a0a81538210a06a0ae46c101c0c1e610798c19a1072d41927075e41b777b707fa8193d7436e1960106ef0007ccc1da1078ddd004079e4037258c100407ba50e4011606dac00c1ee766000d0759c0301dba00b072848b402c1ca036500b071fd59c02c1c7e00ba933040281c7c00ba913040241c7a00ba903040241a74008069d401c1aae00606ae40141b3000406f9c00c1bf2002078bc0071c87801faf06df81dfe075890065a8192207abd3e81e720f429dac318150842010c1b7f0759c3e41ba1432006f8e065a01ead141cf25f9)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41ee52c007be43801f250e5341a2458dd81c2c00dc9430418fd06ecc183f07f00cb872041d3a075a01d36a5c843a069db252c107ae81e3606c994ac1ce4c84d92b0400b00ba0bd0bf06eb8183a0a5241afc07ac07067f903700709818fa074e01fb407ee148948c18f8076575075f819ac075b94a92fc19b85432a1460152f5284c1ebd078c43b5d4601518320a056d40371d48106799d72a0e81002e41eed070d8a141ba8060d01d01fb225972e1281075a400a80b20b707bac1ea407aa01eaa062a018c1c34203590860148d9c1bfd0c642180418f0074b81ba4060c018ee65db43a05972d0e815c70ed6518041d63074fc1d374fcc6db84a05ef159c19aa067c01e64075c13f0197e0758000a107a0ae07a942ac1981ee40b0063ac1d2906dfc182b063a41fa97e059d9d56230db86380464300628076ddb2d0a81060076a41d63071841e7ba5cb43a041d32563075b0197a4b2edfba7a06ea3e52c1001e7f5f7068cc1931079c4007a0a7079f82902a41ebd7c1fa2397f01b78060901e3c5a2074d81901e3ea7cb86a041cfbcadb86a049623075f01e3800d764304c73d062fdd07d8018e1073fc1f7b4e94ea061dfb5be52c145db6d0e81201e6b079d58ea14a81070da614842410ed6538041e3865db42a04007d079d01e9507f07acc1e2215cd81d326b9a6b942a041c313ff079bc186f 0x402e1094144c666567401eed072bc1e757365386781a8077c41afd481d3d4c007cec3ec1f2f0f60b10c18c1a3a064d01bea061d82d99075c81ff006c3ac071884602c81c7807fc81da0075b9ba75c94b041e6f077e56d06072ac19a307b9c1d2f1d665ca01a2d569215ac1af56c1d3b003a83d03e41f2d0f70af061068e0193206fa018740b45c1d7007fb81a8ea81c60c86d94b041ff1072f5ef88fc1eaf064cc1d715700af071d418e90a42419ef7280a86518056c46075f01d6aa7c865a0429d4c601072981ee2a5c863a041a130689c1b315630a75108055901aee501d34003c838c3b43c01c6f06307f9c192d075ad5a81feb072ddee08e41ea9067a5c896b13c5a068c4e8c1c3906f84186d064ad6a13c81db12ddaa10e817e7181eb8076801a2456d526524579003841f240f00eb0ee0a60610638436d086015c02e109c1821b90b041a2c06ef018680a8064a01d66064982901fe6071a96a82cdf201c7e072801fea079981dec0660758019dc9d9a41de21419e6842b90b058d94a05e01aed63a821a041d2cca8d92b0400ba0e40e968de81c30064901d6207ef81fe252c52d0a84218054e1086814e7424002dc3983903841bb5061842b0e068957377070b41921074fc1fbb07efd4a54a818ff07adc1eb3401b23095f08076941e797bc5bf075d41d735314e6066fc9354c019f1) (cond (Nat.blt j 33) 0x1064e03c29f6d0a810eda758040060704bc4fc5904f418418bc068c428e8060f01822072adfb01a3f00ba745041922077b85061bc19e4067981f2607cc85f41a70062b198018b808016216012ff9642090590ae42c1063941e69013704f43d44fc1df2069c01ee2079b81a3e0628c18a4062a290ae42c10e44bf07cb4192f1c60ec241de7063bc3a0a4b4edaf94b061f690a81004dc4b01f3013112d444ccf604e43c44984edbac19e05b706ab96d81ea607ca9aa01cf6721a90b041866241db33a71c1de75a1068e41a6b061fe17298e810bf4ba07788192aba6f94b0418ed4ae87db42a07b7eea2810ed875804021591d7298e81063c01a64004ac4b418f15aa72e0678c0243f051311c18a9072f01aa00a8069900218c8c1062ac1db1071dd8a41a3b076f40329d48107657a52f0050f9063840201ef4009079ac0201e6c007079b40181e6e00507a8c0101f240030a0bc0082830003d41f381240ff07ff41ff9072841bf3064f4193f567061fc036e1d01075f159c1dbc00b7643041bbb00dcb63041c8182f3b2071a091c182d4039c5695ad952107c801e740ca65180432d94601079e01897e01a7465b943a041dab07bbc1d33065063068a400ee0fd0fb0f80b306fb01878064d835b3076f1fcc1dac301bc38c1c7a06e060aceb81c64060a41941a3c064e01d7607fd96e819f6 (cond (Nat.blt j 34) 0x10a2fc81c2934078fc6063e0fe81e7f3673b606acc5531640b0579e992e42c106975a642a0401a807d0a517513e3c7941b7506e841de9232381eb7201aa71c18ed694a401a007f1721a407b17b07c07eec5e06944f469d0653a91b041e39006532704292d653b91b0428b7063f06c1be8e853a91b0419620a4d8e268224064a3b5fe5ac10778c2883b5d4e011dab8d27a077e13993841e720c85218040321cc8100854210419ff6ac1244ff065bc19e176d0a810680ed853804007316617607817913117b063cdbc4021d4d013353a41b767e079b41b7322407aa41a79062fc4813edd76d0a81065a8016717807eb01ef13c1f690a432c06acc52002a1d5c13e506ba3e594ca413fd063ec1d92da1f2d9681077b0016f13f07bb4187453b942a0419600cb531804016706a17113e127077a885a42be079d01cb8101c2a063d802e99041067a403e591414f0061f42a0e56f3296a4001984e45a418e600ca870041de4077981ee6101f3e06aa01d205a0cadb65a052b1894fcd5c80214c8c156b069d95a9a8178cc95298a004d41f3f06216516812016a6f706389a401df94be068dc28ee0618818280c9bc19fb071dd6ec1de35e20f04eb0da863804193a0f2105001804cc58c1f3d1660fe1321686f560e077dc18e0068d428ec061801826072bc282a15df4e895a02843b93a403e61141 0x1065a0183716707df13a800e41b707f8479c6f4196406cc42970063902739062a9ca41ebf07ebdca801eb0e71e31bb1bc0e81a10a1e41d01d327cf6f8157066a01e626f4c8dba6a05bd01f770c8653804021908414f8064b41f37061d001b61b71e70e0062c01ef6069a01faa141eba5d3d0f0749829752242a76f54f10c7065b3e594824114df01f2d0078c2f81aee652b90b041f2b37a002fc2ec6b86c86f478c1a6407e981ef007bc818ac064ec1b280a59c18bb061ac186d06af81af0072d8a8ca11bc41aecf9654290436d94e010659801be1761ad1e0166561072066c7b6be5ac107a0eda7380400b90b51a81bd1b71b80749019351e9733061953c0190197a287e8907bb06141eb00619c1ab006ae0f9c46e10a59401950941087542804017007ca49cc186633d005bc1ba606ec81dfa263002c068c2d06e05b86a01ee7064c0186000a6545049dc28b2076b01cf6328060f1d2a54a81339006bc2c85ac6c01ab4063843063e9fbc186173107c9000ac1ae0ad1af1e04e7065c43063829ae552817ed27d72f07be800ae17d0aa0ab1ac1a21b21be641f75064a9ca0183a07b8443bc0a4e8327c060f01ea573a952a052ec1cf0271006ac1ef736b1e76b44bd07a8c00a70a21a50a81bb11d4aa42c118d901b4da57a81ab5002802945e02846846985f06ac1925586e5c8c32dd4e01))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x1066992c01c2806ff0aec1e72004a028251fb22a2291e6230066a1ef41941ea90e407a9c70b318187a77a3ddec99002ea1541062ec1b3227b0c1f760ca5438041b3706d0e3066cc012722d06dbbe550c24127a067bc01281e11f522522b0ff082b94075c81801ea407ee81f680641e7065c029d6b018b70e577652e0669841a507c801f3a077004887d449c8a07807d08a83f88953075c419a27c2f81ea10b30a6f41f79301fb9063065bc6c16ac39019fb066946dc800dca81058a46c98bd8ea10a810eda638043b694e011b4a5db42a041fa817f7780a8652805b9029ac6e8001ff80fb071e87f88844806e488cc141fb27019685a4067d06a58079f01f7207d8199999c1d6a0ac22f3e90a2ec29b67b062276d0ca8528041db500a8646045dc6801b7b7ee9a8107edc68068400f707fd07a87f07e87f46d47b07fc1f6e0054325047065d930b2079d41e770a7061a2a1ae46c106ba0acc297d070c9de5ce54e9984215086012f61a257dc8da65a042b419ec76a36d0a810eda8780401e91f31e3341e710a10a6ac18b753a942a041eeea5b942a04607d9420a5d01fa57320618000e91f01f506df93c859c2866065c3fb618a41077ec1cfb6b40d865080432948201064fc00ed0e51e21a71eb1f11bc1ec63a942a041ee517307dcd2845064c81e69009542307d50842417390678432a10a01 0x4c9068c0323124007e81ab1007e69fb61a8100ba81969007d8ba41a76007cdfd802e406adc01f327400be81abd00b86a325968100bc6a1ae56c100b9158c02f406b9402f32a400bcbb5fe52c100badcd002ea7f300ba418a300ba0186900b9c183f00b94197500b921ee5528100b897ac02b87f400b84183500b821ee50e81006ec1bb0006d81bf3006d41bf400ae992e54a8100ae4187e00ae12b801b0070ac01af239006dc1a23006c81c70006c50e14868100ad214ae42c100ac86b50c6e42c100ac09a079802af267521b90b0402ad265235006a01ced0069918c02ac073f402aa0749802aa074d402a9074e002a8074fc02a6feb85490402a5076d802a40778c02a30779802a2077a402a0feb8429040173078980172078a4027c078c8027c079940175070005d1dfc0279079f00171f94310904022c07adc022b07ae0022af9521090402285f30089c8ec19a10089828c0225063ec02660dba7580402372ab004f83800166066b002644fa0059419ad00588bcc00a1e8884013800cb8700400a1dc0372d941004dc0371d94100287300dcb530400a3bdd8000a1c07a000a1ec5e002270ec004d57c40224009842104022436700282a063b000a0a5e8400a0a00210c841007ec4b87f08a44b479c206584197607ac81b7a07da81eaa07c803c019e606873a06cc01b7807d801ab27622e1) (cond (Nat.blt j 38) 0x10eda43804019117d00512b0060b10060b1007072b801c1d401829e40060a7b801829f10060a8880182a3600707ecc0181fbc00507f940101fec0030a0ac008297d004d43d03f488d5070f450e70a41dd06832a0ff2be07fc41ee50a1cc18720718dd72e128175ca84a04283707fd41ca126765a843a042c028ba77d0fb075889dc3b09e0013112e441c6b070e43c03e42a6700a86300418a90a0d01841c3e0a1f0286e07ae01c602b960012f0ee0f7242d8286707f0a2943cc4883942a6d3c1c371270bd0e107e5cae0286d1aa1418a80ca8548041c2e0a60ad0ea064ba8f95b05936d4a81642860004ac48c2e42a6907a0bd4cad028691a60a0bc28a10ef0fe0e10db8548043a43c840b10a1881e82db2a3656c107e0a300b8525042ac2983c41d3826d0e226e00287d072b41fff00ba6510436d952010ca6548042bc20b607330ab401230c1c2b0e20eb0a8e4187c5028e10a1bc02e188c107aa8a8ca007082a3f001fba1200bf0e80ff07e981aec070b81bb20a3f86071a8297b07ea01bb00ed8738041faf073062081a044e21f41eb0e1002a3e4e8060ed987db65a045ac600e0c18a10e10fc0bb0e43620aacc2a3c0fb07e881ae807e907a83d01c3274195d9c1ffe1a4003ec2e838c3e81fa106b9c1c2907e8c3cc28a316e16406400884cd4032806a8c032706ab00326ed8f96b0401f9 (cond (Nat.blt j 39) 0x4d00da8430402a1d18100da74104717d1641ab33717e0739828fe073907941c380718002d908c11621a96c4dc4b05b05c01a610a1d40372194106dc195324ac10a0e43aa1d601063be1d7252c1001dc1c84c46ac2583e86906b03b05b800670660651300a5fc916d1ff0eb0ec0ed0ea721804a9c30bd0b010da81df0001881841e01d81b41d0cb83c45dcd0a5e4b0ada05d41aa212e1a820297d1ff1c5ac68c3a42e4685cf6d0a8132f0ed73180429a712106c908e89884077b5ce194a8186cb42a042b602e3065a800669850ea6a4066a40743e41d3d68006d1271a1329f2e0e811790f80e116301a125066883d85885e83802b89f42980617069783aa10e0100a84340436e10e013210ab802b3d26e072c0ba028ec00b8423044b81b3b12c1731002a151410b556b072d87b2a36d96810a601106361c2429782fd072b09a8598ef070f8a7cb43a04296b102a14c601073829f2e16812b4070e41978072941cb706bf41afb00d64be41ca80a3901c72266076f1f8c36e14e01072ac02d72f70729828e2071c01af9144076e83ae14e0101d2f706fe03d81a2012b00851a70bd01ca30a2fc1c6d16d1211680acc01ca7062c0aa4407a0a53108040214c40106fd41d33067f4494040029d4d0106ba018270b1076c436e1ce010020aa8c04c3f82ec1d02844d8008b06aec01c2afd007505c801d3 0x400c20a5a000c80032c5880082d44fc00901b90021bf0070b2342f4b0aecc1d260a588313c074886ac18e312ca7cb54a0479800b5182ec2a02d8b073b84b46fc29c287a078d831eba7c843a044e07d800a78818aa0690801ca20923c1740ed23b0fa0020a5371002c420ab1c5d43dc192407db41bf1062f06bc01428802150cc1003074f00106bc00c29600020a59c00ac07c0aa0a80aca0217016c0f0066a0293207bf829e407dc019eb13e4fe06d841ef4001f02a02882a42802b82ac29cda1b441cef401cf14981af1ae2b5073dc5d46f0f2c8064907ecbf450c6ec5d048c02d90841482974071c86cc1c41bc1b6a17e32106da04c41ca63ac002b02941f82802999073b4e3d05861f91ac1731ba06488bec31253491ad0ac94806a1b40f30a2843a9d4e01377006acac45a05b0ea436e1460106189461082812fe002842801e42981ed424a2d11a84260addc1ce8272073e02a1486010f606322d0e8001c81fc1dc2841f81e4600a873605118720e1a5073ac7b0aac1ce5782afd0abac5c04e45b803ae1141061d1ce1086810ea8738041b760677c195e5a7073c8007c06e07207407b0a0079))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v667 : CC8.value h 667 = h 2 9 11 := CC8.value_turn h 2 9 11
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v667]
      cases h 2 9 11 <;> cases h 3 4 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 2 9 11 <;> cases h 3 4 6 <;> decide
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
