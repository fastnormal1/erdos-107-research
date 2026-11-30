import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,false)],[(1930,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x405402e6184101700d9765040540325d94101300b97650404402a5d841003880361d8c1003800321d941002f802e1d8c1002f002e1d841002e802a1d841002e028c0261d9410020a00020b0002d01fc0261d8c1001d4032e9501001cc032e948100300ca9500404000000fc100a9856040400329d50101f00d8752040740321d48101b00b87540406402e1d48101700b87500405418c02a1d5010023804818002a1d48101000987500403402e1950100b00b86520402402e194010029c02dd940100294029d94010028c025d940100284000027c100876500403402a1d10100194021d91410018c021d90c1001e001d9508100000017c100cba3204000000bf0402a1cc81001c001d94c8100000007c1009872704007e00d962504007c00d962304007a00d962104007800c962504007600b962504007400b962304007200b9621040070009762704010021d894100000003c1008762304006900964240400670096421040065009632104006a00a432104006800743250400660074323040064007432104006200643230400600064321040780150c8410000000bc1007651204048025884c101500942120404c01908481011006421004014034c840100300532140402cd004321304010025881410000002bc1009620304018010c80c100000023c10042102040000007f0400001bc1 (cond (Nat.blt j 2) 0x1009d43b6e9201007903f2e9201007883b2e9201009bc3b6e1201009b43b6dd201009ac3b6d9201009a43b6d5201006e032e952010021b3006a86e02a1d5201009883b6e8e01006c43f2e8e01006bc3b2e8e01008f03b6d4e01006ac32e94e010021ae005f46ac2a1d4e010069832e90e01003a82a5d0e01006942a1d0e01004c82a550e01004fc2a150e01008ac3b6e4a01003123009752104016d17b0a875280401760ecba180400879c01681760a875180401740a874180401300a8541804016d0cba3180400b10a9731804016c0a873180401280a853180401f10ca42180401ef0ba42180401ed0b842180401eb0b742180401e90a742180401e70b642180401e50a642180401e308642180401e107642180401bf0a542180401b30a732180401b10a632180401af07632180401ad0a532180400fe12c0a875080400e80a854080400e60a853080401260a872080401240a871080400e00a851080401a90a421080401a707421080401a506421080401a305421080401770a3210804017505321080401a000edba40400ef00dcba004017c00edb9404017a00edb8404007c00ea98404007a00ca98404007800ba9840400e600ca8700400e900c98750400e700b98750400e500b98710400e30be00a98710407c03e6194101d00e98650406c0366194101900d98610405c02e61941 0x40324b9872190400a1dcb621904037ffd9621904037ded9621904037bdc96219040379db96219040276d98621904032b2f698762190400bddba7609040071dcb94090403252f0987640904006ddcb920904006bdcb8209040069dcb6209040367fd96209040365ed96209040363dc96209040361db9620904023ef98620904023cd9862090402f12bc98762090402ba9874209040236986420904033c96432090404f72e44241011dcb21090402b0987210904032df96210904032bd962109040329b962109040226986210904032d0fedba804027c0fecba804027a0b30edcba80403270fedb980403250fedb880400ad0edc9880403210edb9880402ff0edb9780402fd0fedb680402fb0edb9680402f90fedb580400a10edca580402f50edba580402640fcba580402620ecba580400790edc9580400770edc8580402eb0edb8580402e90edb7580401fc0fea7580401fa0eda7580401f80fca7580401f60eca7580401f42300cba7580402230fe87580402210ed87580401ff0ec87580401fd0db87580401fb0cb87580401f92270fa8758040084e801f62240ea8758040084e401f32210ca8758040084e001f01fe0ba87580402a80edb6580401ba0eca6580401b81f50cba6580401e70ed86580401e50ec86580401e30cb86580402610cb765804023f0ea7658040000004f043b729201)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012d7f6e58a41012cc6cf72e58a41012c48bf6ea58a41006bf72e18a41008a7b2a18a41006af72dd8a41007cf6e9d8a4100eabf65d8a4100ea3b65d8a4100e9b6e5d8a41010dfb61d8a41010d7721d8a41010cf6e1d8a41010c4ff3e61d8a41010bcfeba61d8a41010b4fe3661d8a41010acfdb261d8a41010a4fd2e61d8a41009c45c772e54a41005bf72e50a41007af6ea50a41005af72e10a41005a772dd0a4100fa3e61d0a4100f9ba61d0a4100f93661d0a4100f8ae61d0a41004ff72d90a4100cf3e6190a4100ceb66190a4100ce2e6190a4100fb4ee261d90a41007eb6dd50a41007df65950a41004c772e4ca41004bf72dcca41005df6e9cca4100eb3e61cca4100eab661cca4100ea2e61cca410049772d8ca4100c8b6618ca4100edce8a61d8ca41007c36594ca4101093fb50ca410108bf650ca4101083b650ca4100ffb6e50ca4100ff36610ca4100feae610ca4100fe36dd0ca4100fd84e6e9d0ca4100fd0dba61d0ca4100fcbf590ca4100fc3b590ca4100fbbed90ca4100fb36d90ca4100fabe590ca4100fa3a590ca4100f9b6590ca4100f92e590ca4100f88aea6190ca4100f82e950ca4100efae150ca4100ef26150ca4100ee85e2dd50ca4100ee05da5d50ca4100ed85ce5950ca4100d8f6e1d8641002af72e1464100cfccaa61d906410029f72e4864100c9b661c8641 0x100fb1d658c68100fa9d650c6810179958a1e508681017921650868101788f91d650868101780f8596508681016f9ce508681016f18e508681016c0ef1d64c868100de150dd86c100e8d4dd9068100dd151d8c68100dfd4dd88681016c0df54dd0868100db550d886c1016b0de14d90868100fd9d6e482810128a18a502c1014dd48a1da482c1011fa192482c1011f218e482c1011ea186482c100e81d46482c1011da18a442c100f99d650c28100f91d64c428100cd950dc82c100dd945d8c28100dd145d0c28100cc151d8828100ced4dd8828100db945d8828100db145d0828100da945cc828100ccd4dd0428100c9151cc428100c8550d882c100cb14c5882c100cfd4590828100bed5188428100c994d884281008cff72dda410139ffb61da4101397f721da410138ff6e1da41013848af72e1da41012fd2abfa61da41012f52a3f661da41012ed29bb661da41012e52937261da41012dd28b6e61da41007ff72e19241007f772dd9241009976e9d924100ff3b65d924100feb6e5d9241012afb61d9241012a76e1d92410129d1cbe61d9241012951c3a61d92410128d1bb661d9241012851b3261d9241011fd1aae61d92410079f72e152410079772dd8e41008b76e9d8e41011dd18b661d8e41006fff72e4a4100efffb65ca41012effb658a41012e7fb258a41012dffae58a41) (cond (Nat.blt j 6) 0x101196e9f592c1019ea61f592c101ab61db2d2c1010fe9dae52c101aa61dae52c1010ee9dae12c1019c261ed92c1010de9ee59281012c1d6e59281010ce9ee19281011b2e9b64ec10199a61f58ec100f8f2db50ec1010ae9dae4ec10198261ed0ec10109e9ee58e81012b5d6e58e810108e9ee18e81010869ee50e8100ffe9ee10e81010e29add0e8100fee9ed90e8101285d6d90e810198d8ba1da50ec1018b21e590e81011edd6590e8101a9f25bb4ac101a96e5bb4ac101a8cfeea5bb4ac101a8765ba4ac1019ff25b6cac100df72df64ac101082e9b64ac1018be1db64ac100ddf2d364ac1019f2d0f64ac1019e9d0f64ac1019e190f64ac100dbf2e750ac100db72e350ac1019acfa6a5ae4ac100ece9dae4ac1017f61dae4ac1010a9d52e4ac1010d5d4ee4ac1010c994ee4ac10199a90ee4ac10199210ee4ac101989d0ee4ac10198190ee4ac1018f950ee4ac100dfe9dad8ac1018e9d0ed8ac100dee9dad0ac1018d90e9d8a810178d6ba1da50ac1016b21ce50ac1014a218e50ac1016f56a21da4cac1018b0fa950dd8ac1018a2eb50868100dae9cae46c10109a5d6c86c100d9e9cec86c101089d6d8c68101081d6e4868100ff596e48681017ea16d08681017e0fe9d6d086810169d5ca1da486c1015c21d2486c1013b2192486c1015b21ce486c1013a218e486c100ee5d4e486c1 0x14a300ce99acd9801d90c010a964380481745fcd964209059b0f84fec9e58d0294c4201317420a0403aa1fc5fcd98542906617592c16a14364f4a5b643a049c59b18c36614ca41015dbb2bf66c1015d32bfb668101ffd5cb2bb6e681015c7b2be62c1015b3abf72281015b72bfae281015a3abf6e281015a72bf6e2810159f2bfa62810158babf6628101fbd58f2bb6e281015872bb66281014ff2bae62810138772fe5ac101dd761fe5ac1014cea3fb5a81014c6a3fb1a81014bea3f2da81014b6a3fa5a81014c72a3b5ac1013f6e9fb5ac101ad2e5fb5ac101d9721fb5ac101d8ee1fb5ac101d85cb261fb5ac1014972a3a5ac101cf761fa5ac101eb727b6da8101eaf23b6da8101ea53eaa3b6da8101e9e9fb6da81013daa3b2da81013d2a3b65a81013caa3b25a81013c2a3ae5a8101cae1fae5a8101ca721f6dac101c9dbca61f6dac1011bf2e365ac1013b2ea365ac1011af2df65ac1012cee9f65ac101bf721f65ac101beee1f65ac101be5b9261f2dac1012f6a32e5a8101bd61f2e5a8101d972bb6d681010ef2f65d68101a9d0e72f61d68101a972b61d68101a8eeb61d681010cf2f65968101bfb2b5d9681012a2a1bb52c101cd529aa3b6d28101cce9fb6d281010a72e3652c10109f2df652c1011bee9f652c10108f2db652c10129ae9b652c101ad61db652c100ff72df592c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x57d909b6e1d0a4106b6790035a43ae3ac5f4cbfed8a04057a3ee5a037e5b407016a3ec06a14207b5db8ce98e9032e24304c05215390608018634bf6c1c86c5c6ba0eeb65d6813f8781999c804eb071072062781901e8ad40141995d96c05995f0de81b18c198d5f84d84caeb659681bad964a05eb93a8af8667442a12e347212e1afc1b81bc3c8928bfd9210905bf1e2d48c00625783760683e45725ac16263f57a343f6592010fd9658044c04b1398ae9ea99c10983f2dd6011292029d90e01a5b764a052c5ae019c1a03ad90e486c10fed8580615364ac15dbcd5a3b762a053e4043616e2e64741c78296e50e81141a8700ee8706700d964507b6590a414706ad2e21bc37036e6b53829d8c60114aac6ed9420904194c5908281013a1481f9c182a4a6ed96329058177a5b963a059fc66380a743080429d0c601ed97429046431620b0441dd278013853e5f8073b90fd9748043f65d6014ab452436210a05d0e486c1ed92109040233437620a04c014dccd473a356b5fe1853bf36923167a6313fb102a190e0147685b964a0481671c9299c0ca4fc58acb5296b830d4af003fb662013656763bb22d0fed968054c8cc03f2e620137d3bf5655f852b37f0730773f14002e614010fcb85804c8c846f465a5b964a044d02950c2010a54318058890dd886814ff6ae437210a068ee1ca81 0x1a7cb96a056e36e590a410064203041b83cc29d0820153152da7cb64a072ffb5a81001d57b97d988981ae1aa1a66660742d6e029d886012e30639818e06e556907a4c2814c5cb94dd6f5ed05aeeb6192817c18201bcbad874a07b618824121af5ac148952a18a8153a862a05dbc2d4c82016ed75d0e81d74e92b04006b5ec386918f01a97a8fa019d7906817e104702bc4685d1e9fe06d06c03fb5d6016a91c34b17687283611e76d3bc03650941648c02bd72fc006b55c5ca87074062b5394848182d75d9281b5d964a051074d76e92b053d920a20a9016f4191794717d635063179251846b5a8c6a4ad4ef72ff662815f01018a84aa4e000a7644041b9529d8e810a12c1fcc4f201bf86f5397f650824123007807601e5b75bf5eb060f95dd77e018187373c720335073d96e94b0428cfb0fa0f81b393898b829d88201308b482ad2ef00a7634041cbfa508241201cc0499e1a95eec8d94e95c93656c90996e9798187e06f0740b354a963a053b432d50e011ba6f1061e12a0c628589b5d874a0539d1bc1cc1d32ffa6281079075fe921090429cc42012e22e653a741a06d761ce810cb5318040061c3b61cca41ed87429050a9aeda8840a2140061b50b76e1cca4121ae5a80c5d8828107f054310804056100ed96505680fd1698e916a05c056e9742852f08ba5d64b046a4fc5b80032e6101) (cond (Nat.blt j 10) 0x478882f6e4842410fd00d92130418fd00b94250419a1ee592815d6c8d13d446f08c05bc5d14c87d1306d1b6a5c643a07193b4ac101bac1cd74bd067061d1a941a4216a13a2c1dc6e48b41a9001bc5ba81991b019d6a16b9688a812d86a9ad01a41e7b2ff5ac101ba01c1ba5ebd66f5197e157e16be4e23662226600e2101d41dae1f592c14c6f520648d3f418d1a425ab684f9ac5abc69c5e52cc06e66e706e51af17d937bf4e036422063e0e0008742406e1f652c13ba7ab6f1db8642904192d565063fd2d5f1620764318044c7f6590a4106dfe96429046e88893d09943d21b07650c4241544fc1d8c42011635211e3ecbfd9b072e7b4ac1698ee48681a5cb63a0400f087b943a044e1da82cc06b76b67bfb590a411a51ad4af3f17b25e5007620005eb47b818f04ea4a640036ea14116b67bca7ed6b04c144c4485e1be17e4a593b4ac10feb858047b85d21b0406b56ae58a4302d5b15c9d125062f51f83b2e6201a7cb94a072dbb4ac1537fed2109042a50c601643d21b0406ae6a700fe984059d018e24bc47800dba9504036e9941060b58f83fae96010feca580403fae541ecfe98a061fae4a8187eb94a046b19c018af52a2bfb2d8a410a94308043ee1f2d9281db643090406275ff5fd5f73fb46b07e283b03ac48f2ffb66814a442e6600790cb985804bd5cf99b5bd43ec3f1df17bc9 0x53fed9329045e85c2e97652c1ba5d93b045bc00ee4be4b800dba5504f8c77bfa5b874a046c0182d1bd067946f83065b487c1901a418ab6aaa3b862a05aec186a01f805ded5364ac1cbed85a044bc00e7061b15fe1d364ac17949bfb648241277cad960a040258804112501ef838818e30619c01d508417f806088adc3653fffb650a4113f3fe013b5ff9957f01cddcd9c882f818bf00dba75042c428c186276272b062c94ed3949cdff0197131e63297652c1060e4281ab32dfb5ac10e5429a5cb74a0505e4066cd9d36e1882417ab0094207042ec69c2a1886011316615f31af1f706e066cc30a532080418859818c1c0294072e7b107b060e801d4c841dca5329044986b1ef86b4072872b7710b20785303a87a8268064c4183700dca8504a7f21a11a27e8dc85429044a83fb216017a11731a1fed6209059f87e8182d1a1a3c872a076e1c864101c902adda88f53ad2adfa93f41c4183009be49105bdf89df44940769cbed98a055a4300a7541045b1efdde958000a7062a3297592c1a5b864a041a72e3b5ac101bf1bec28d3d50d5fc88d41922077069060a1ca0a0609018200762108055fb6e14ca41dca5429058897f3fb588641db862190432e596010ecb858042a188201607841c806f26f307a0607b96ff41ba1889f7eb07f22c063dd3b0dc0192e06e66a3e80ec38280c3de)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x154c862a0479c3b150e01ecfd85a0406eb7275818b622a7a122bdc87219040063d17b41827227725062d08a08a5aac07f3304082b47e0186b060997b007ab2c5d54cc18720d7ccb9449d4b43fd5edd955f42bc2c4888032e194166e5ee22701e9dea55edd8c4954ac3f55e491732e3569061e14c418701dca418b60a14098ddeddb69fb2da815ec136e950a411fe062b19adbfc8b4de51f41872228dc8732904688183901fb02987c418647ffdc874290404216a7fd96329043891e078c8847e488c7ec79c07a277f7a173b2ef0fd5230f5721062b81e43bdba5abd6b4fdd69d6955ecead6d419397730ecb75804757857c1a70991b21676285ec3761b847c1bc2211be01f959c40299504100a5434047d47d818605e91ae1e61e21a91fe43901df5df04903e13f83a8d25590877209688077b3087650f71836bd6b7ecfd98a05db02fcaf8012177977a0e70f54fb28656115dbd4a458d2c41dc1fc029501010eca5080400fe7767773f47f40e40f24f80d4f8276c5264f20bb1201fa061ec183f6ee12807c1216b8005d81d42e93c407750e22b22ae76aecbf98b07fb2e1a41062d55e84f0490f99ad9ba1fa292e18a81061c00770063d03e1ce83b13c8187d0feca08043fb28e010ed065a018f72e02ba645bd5066d0025d08415a100973210476b467a578566fed762904dd41ac68803b65d41 0x107830ac56eccb4c69d8281631920b0418a0bad963a0401774c1d082ad5b7329063b850a6210804018840813f50a7610804347e005ccf07010aa56ccc941a3c6f9fed9219050fae9364ac1060fc0065ac5c0c06d2c192f5f4067c5198186611bd1d803c818ed2e02b626c17ecae985a0432950e01015ec18ac62d5a7062d19957c518c906a1771d3f438c329502010ea104cc3a4eb8df8329cc6010ca7438046f88f06fc0169577062a168c18b05ed43ffed6329044b0df8da81873060e86f08e86f400658859c036609410679dc902e42c0ab007bd13953f5af7771315ad4865c8d018e20819245737236a1735062902bc8e8b8d88407ba7bc776156063844e14f84c16b08cd171cf018e90b40dbe1a81cd018c9d85b92c9eb9e8159150628d8808f0988eb88f418a75c186f0076432048f418356007b8061810e9dd0307300d9427053062f99739063982c4bd4bcdeac5ac1801a2a1e501ee5e91ed9ff9ffcd610d818367723267387f20609418e50b00a41266c2e418a1230231061ec18776260d89190e5530302060c9507b7aa7dbd0bc878cbc07a47ac51e4062dc07b57a37fd7b87fe06091743522f2300b8061d84941835062836e150a410e352e299061e41a206380a26245cb7703247367f00638c2b88d08c01a2720bc8784bb9ea3e590c641a4b762a05b278ec8f96b0418b272f1bf) (cond (Nat.blt j 14) 0x41927062a0c0b53a0201971065b429c842014a7a54b92b04182800cb754042808d171255713abfed9109047b72d91b06932dca8101b647a52943b690e0106995ed9ef05a4d862a043bc188dcc182f060d4637d0eca43804be801e551dad2ec18bb06988193c063d1ecdee76d8842410c182c3a67c8ac036e1841344fc19240078818a17bc7684b8062e01a3f066c56b03f4bf9c062d12a91a8035d51417403b5d5010ed5438045064809b0900db542040372d5c10f4c54d92b05ed029029402818717614b1062c41aaa72d2650f036bdb7f96b04dc0486172dd2811b07efecfdb8a04db0182202152e4ac10dfb8d88db018240042a427d063d9fb552e18a8136a36006088015fc4015f80010183f003061c40081932001a82006b42a9e2e300fed93057b0cf96281a7b069e41a7577a7a068018841416fd22f00864250418bb062e48cc7990d2eb5d92811b4caed64a0418bfed7f96b07b63e5ac10f9caed74a05fb61d358ac142c061d801a37c28142b95e33313351ad0ed7634774710b30e43b737d063a018be67d66722c6e32064254237ebfed8629046b418b3061c01a3a43a621a06e8f64ac11f50629cc6988281005f9a07b3cad11c82b8ec818e36780d6f8cc11b02fcde018b96622272320ba352a041f343a761a048a0186b220005f1807934ac96f0cb9ba06e47f81838005ed3d57 0x58b0b1419266ec1292ae061f818a200ec984046ac182b12c132fec920906dd324ac17e51c0230060a819717b6526064981ec18681c6841ab532006be42fc1ab11b24f019f91be018201b40669c1882366100063b818290a0065c149419250619c61a03202ff0e237f1a806598cac3ede943857fc1a86d29321ca811eb37a1a001ff419ac7e10619421a51ea061ec4e05fc688de46840060981f418640c18241b10f65fc008ac182507b00dcb87041af30b97b0067a4f80ef81878061d068818220ecb748044a0ee4ab43b819a0001a23062c41aa50e330cf83b6486010ed9648043b65960100ed984041aef77006294186c239063e92990829fb6528122d4ef06588ab0193a864d92b05d81ce84f4182a33e063d124e24e4068062e819630ea543805d2aea4ed92a07abf616810fea4380401fd06c06690d3089d3ad2c44f81a2d060dc406290fc419320ca9c4c9b85cadefd5c696dd0e814642f506584ac9bd8ac0006b062e4a22506aa019a22c77e74af068ac1835b76d92b0418a147847c3bc7ba4b60f5064ec02950d81064d01abd6bd2a20d5ad2f47062cd6e6d4f64ac126600193823e2e812f2b4062f8bc14edc8681001941aea0644b10032102041971065bc290c420119add594b8c9f0ad000620611f2065e4036e48c14ad069b81ae07777634e723300a7624049e48b018e67304b2)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x12ea643920b04cfcae8da8dec1969062e94ee186816ff42d063bc0064f83bc186017b066ec1b6277a1790ecb548043b2d4e016ee54b763a0696dd8e8153b761a04db0dd0ce00064e09e8187458a90183a722061f1bc85d419b573e3231517ee5a4127006210005bf41a701e3068e9ae43e018e10ed975805bb0400db8720418e506e1ef6f3061bc18e117601f807172001aa9064cc9d5fa55fdaf45c019b07392fe7b1449fc1b3776f32900a8546041a676f26e4064a018ac18186c23233c263065a96f258f486c10a843180612e58e8101ee8d80d84cc4cb47e0da56900064b45a819aa7332f82c9e5bdc187100db96705e91ea81af76e66f2060b819c2144168062905b5ba818b801ad7fb2e4a4147c16501bcc186d6e32370cb975804999ed2172d9281064fc07f600b9203048cffb2c8241001923265069ec58019a07292ee06699e06b981b2e7eb1e70f453b2a7076531064ec3e0cd41b3e00ca65404f06bb5fc9fd8ff0186400cb98605fec18b119caddfc18331e70ec96580617259281066e01cdfec18770618cd95ee41f143e93adfdb6209046cbb3f6e6810002e48541632bb65a813f277a643910b041d818633f7fdb9109047881a660629019b10a3a4c762a043fb1d601c7ed96a040063d48d8183006cbdef14b0192c06bfc3946bc196d065dc036e48814eb0a000dcb9704186c 0x1fdb920905292972e5281064c4af84c000d22f054a762a041bae0698818b726d063b402e4133402f43dc1a610cc98bb81bbd06ecc1bb1062d018b2062e0880183606a8c4ecfe8c8098019fb470064ca1d2e4ac1066d44a568c006af418bc1313802e60941a5b984a041b6f7645ae57426a06bc0192e1f506c8418fa39cb1fb8193b73c23c064a818203697a4634082f48e01928062e12f06fcbfdf814b8dc0dd0ee4dd802bf12e7a3633067e0186b0b81fb16e22036e0094203057a12c2ddb652c14b5064945a819f006593fb610a410064100052be106482c10bf0b74318040210c5413b1b6d843a04db432d8c6010019731242b50ae1b0067d819f006de41b777797af33e2f83690712bf061d5cd4706ce95ac50e1569063bc192309bd5bcc7c45909335111d56fca90a586ec0062b81c0af86568064880372e14172f063f5cdc18730ac22b062ac6c9c9c6b5c00484ac819f306dda94ee4ac13a236e3aa3a16f16ef1ed160331471414ee486812f72e8065dc0065b4abc1acae5cdc18b1727061bc6a819ea06dc5ea4d8cbc9dccce02a1a00b97520419418e86f6060f018225b813b598b9506bcd1d82a803b6494127c3818821a92c0061b17f8466c1342fab5d963a0552e58e810659000f92f40b75b9b73d21b0692dd8e81a4b873a05bd9c92932dce813b90feca480400618c1979373374) (cond (Nat.blt j 18) 0x4cc81b5ee819347aa6207b67b8063c81be106f06bfcae9b06bdd877a51df9dc83a419a0468666068fd7060d81996819a81a7900a763204dd0f976e58ca4100a963604e0fec98804c94306591ea823eb3e43b77f200de10998f4188032c7b4064b9e9032e5c601063ae17258e8185cb93a055f4be2e4f486c1b63d21b04025cc4410a9310806172d8e81068bcf84ee9f821ed90e81005c41b9d7aa06491dea96e5d28118182500974330419f206ebc1ae576c065b9df9da0bb0036e5941765717b402e5084106e9ffb2d0a412f91660659cbed48418333a6001b302fc5c1bab06b85da0196a77a7a07a4063f8036e58c173b43176176306700a854205485cb94a04bc0192f1627750658c01672f8064060e83c4f9c4234081a373a106ee8f3a37f236d3ac1a000598bdd277f063e57948e0036e50c10625c1b624fe060901b26065901b37064c01971600063bc59105e377777977b77d06e91206100ed986050a8193c181b2406588db4189d809b018a2770270063b07b5766e670064f9d9296dd82810a76408043807c47d1ed93bbfb250a416657f1a5c943a054f8fa4e90e98029ddc18f15bd76d15ecd3dd98dfcddeff6e50a41db94209054ed2a4cc0e8419373a31363383e62e45fda5c873a04013a5cee86773063b48060b41a2a37406eb402590d41009643304dd1f8dfb4cf8df45c41877 0x41bab4d9a01a682dee8183c7fe06481eb849c02ea58415ab577071a9bcc1ab806ac01ae6102fdd85e941ba106ec09a83b2d9601520060b09982066e89bd1b11941ab1062b10fc01be26343e062ad1b56e51a01ab23e3262069e8006990bcd243685b963a0419f0066dc4060a4186385b643a0616d8c6813f61f33e00164e823b066991c93fb72190a41062950c000658946a606b06fc44d5d81d88498cd019b606c3640c19aa36b281aa70819220019614c4d1cfc49419b50819a936a2070c19b1006e51e85734006e1cffb3ee6281158e9ea8da003ee5941ecfdbaa046ad6d0187606690ed0da41a79018dc1a3706bc93f418cd956cc187736833f0f9069e01a33065dc1bff4332343b6069b0ed40064e8a304b5ce1ce9f817c98a9899ec1ee119819a21c3e461418aa6e206ad433630fe32c7a6062066b8191efa9db2d2c11a8069f819a93637bb5b1065d418750f500829eb97c18b18c9e9818287ea77a0f30f257856423706a941a7d06dc15f818ae00ecb840419a77b9465065e48b9fe418335a963d3e81e53b2002bc3cc8d43c401deed184197da76cb2b057b018ae00b921304c97fb2c8641003066d802e9d84100690cd44b82841c81c018bb7bd7bb7b9064ddeb55101ab01e17f91e23be37163f3f600a97410478c18a8fdb921904cc11a43c41837066841b587b132a4ef17c065f40)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4ae419fc06de5fa018e03bd063d81af9a5b843a04dd92dc187900b8644041f018742a7002859bc1812da14ee4ac12b5067b8db95b15981a242af2bc002841fd99c1ca872572366d061a43cc186d0688cad0aec19312ae5650088c18f44a3a5c864a0418eb279008841b6df9854290418e906bc928001ff07c067c83b295201066ed1fb29f65ac1063a801fc0796eb06f981b9a8db841aba701c3263d3376af296cc19e7486067dc266f650e018e547e06da114b33001fb1ff19ac1d36906bac1c751c80b00689c963c4a33630cb643804d8ccfdb6429041a47cc9560a5cb43a0419f706bc8abd2007dc1d032e486016ab60d916b41ae6071c032d8860100b6421042a696e4868106cd7fb29da410eca51804500b96400598cce4ce14d50ee48681066da172d0e81019d0df2972d9281069bd1b91bc01eb065d81abb071959c81a72060e04067983091ad6a91911b41ab3066d11b85cc1a6e2710019418b7062cd4ac6274007a4197406ae41aa74712383d1e17901a6c066c91cc1abd17126d52e26f06a951c91d001e8063060d41aa60d1c0e477066c41ae2f985329051dc9dccc14a14b89c419e627e0018419b10c18b3062bd49fb2fe5ac126f00791f070f99ac1a6b46406ad89c51991c51b919c9d10c81a67064a5a85496df6592810cb7418040067c5e065b1c1e16a6069fc1c3b6b06b8 0x59ec00e20846a86ec06bb01c7b4c2841a2e064b92f800e14fb071e830666b76a76eb06bac3b2d9201078441b35068b08fc00bf0bd2c1be4071e13e41a353f6481b320729cdf5a94ac41ae51818af00cb76504032e180100cb87005312e4b706da5d815a95b81afdb64d92b04eb01a11cc0067a0ab01ae067e141d44f1cf81a3c12c002e419e706cb19fdb8c1ae367d071c8213b069c8dc902384b506da81929066f52d1ced5ac1d018a9002e01bbd06cad9f9b881ae267c071c5ee024b4064a028c3062a000b723a23c06ca99f5b859ec1c70070a8dc01f1eec18a70819274ba5f94bb4bc2bf06c88b80adc1abd4bd1e000aa01c41abc73a2bf002ccfa48e13bc806ca19e41c6e068cc76a36a11390eca5380444b7569721d2814c1af4491067fc40782e00628d5dc18274bc0ed98580400b106a902bc8d88d0367d101b240729d9ddaec1abb675071a8cf81b264b54b606bf08c019fd082a4af9ed55d4ac4b9019792bb002c08cc1c694ea06898f9c306c8c1ca66746763a12ea068c95e819782ba008c8206c881c680729c1b244b2150063ed406df93a400ac0ae0719dfb17a1f813a002e509c10688dba4f90aebfb2e5241001bba22e06ca12f41c640ff0728c1b201204ae18ddc187b0c187d864b92b041bfb0698c1bcb900061e42e190e010c8643804aa94cc1a29495c489000a62294ba) (cond (Nat.blt j 22) 0x13c1a2f6e9073ac18fb3ee1c18f707a0086423041c73071c41abb06ac41c683ae063981a01a703772e5372073fe10e486c1074b9e8c1f54b92a50c6482c10cb731806df650e81003ed0c41afd0a700b764705bc01b22201d93dcb5aa570069f818b6d90824100db643045b0fc9df9f915d01ba342510029d4c4152606dc149e1cee4ac106cdc027a42b16906e9018ef3e2072fced52ecedcee0fe8ed0f9616e486813bf06988006806da110639c70969cf4f0001c231819c1b674018e616800fb980041cac10b06d4ee28032e19c15a05e0069d01f4f8c03f6e0813bd5bb001bff0f0067f89cd0901afc1f17fc30311fd81bbf6b66fa06be85901ca9073064f109864f36323e146b06cedfe018b87c1af6061913a09c019e0003bc19fd27242306bec7c1fecb00fc9820403fb25c17f306ef01801b606b36f706bdc1ca600cb9640418bc0c1bc19381b2fa616814ee62d3bc46606cd9fcc18b3681af1060fd38c9ac19bb009b4606ee5d06cf41ca30b9643804aed04fb667f964209041aee069981b3f068062c018ec4f506c9d3d8006bd439c9a89b0394fec1bb66ad6f106bc41ca000b9525041a419324e74e962862a37f4ea4eb06cc4bcdfa8b996a95060e800e30e53f9601c7e447144356a56b47c4a2f26b972176f62906bac193113753306cc14841a35a7ed96a069fb2d281333 0x100feca4041bb5068ea590c424106abcee88881f1ccd98401d0c48106df419c182a06f9c1a616d0c6813206f700afc1cf507444c064d0192c32e56e06d88206af85b86b81b7b7e006df55a44955a81aa856862600af84e51bd02c192b6b906ec9aec1aa956d064cd0981d230670699c8568157fc73b00dd7adcf64ac16cea805f90b2064c4c5d902810dfa0046b2ba3070649c18c1a636fb062ad580f8c013446a06499ad81aa4064b8ca17eb2fb65a815f510e942b83068b558c013446813224406491ad01aa2064b0c981b3a06006981be9ee1ed81920074c4f8018a82f75f8b74d92b0432dd0e01004c41b31465073a8199d068f5bdc1d3206e901ba206df9ee4187366bcb6ed4b041b713ee067b8196267c11806eb54f41ba7853942b042b9ccc1f81a7b06db818a3061ad2dc1ab17bb5ef0b86218040070f44b4ac199cfac1b3906595abc1ba87330a10c1ce6113e857a37a518183d06db01aaf1c18697f9069e41bb60f7001c3c12c2af06ce002e5c941073908074b01b7e06df1ecd99419633e907f6ad074a81ba60b9731067a46a5b973a053de96e18e8177f632940b04183806d9c1aaa873b42b0418637f3069cc1bb048012606c99980f901d250b4067901b676ec381ba353306df4295ca81a7206d9418624ae06aa1ec950c86218040124070c44890e0a9c2b819c1cbd70026191c1))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x15a54b52ed068d01ab4274068a9090a957f8017b3203c706e96572dd28106b902841b6806d995fcfdc1abc0d5d41a6a069a09c56d03b2592012714a6005e05ebf6dd8a41064af729d8a415ba06bb007a1061a41a6b00418be4bec19b807590187a068e908802e1c8813be008720304192c374060c95e40181ca200b9821040101ca100b9721040081d2c005b9288bc4bcc1d2773477807a069e93101af00818e2066f8fe95c5ac15c95cc1bb936e005acbc05b52843072c41abb06bb41aef49d8c1b39067841e41a7973377706ddc1c6063162d3f92b56b33fd4e806ee01be25715723342eb072a43d01b2c09c565573060941a752772bd2b65742b82b700bbc5b1281cc9dd9106780206bb98b0ff15c1ac81bb7078069e01c3f3f8072c01aba12d687fcef0016916b47f401dc1a7773177506dd41d24293d0662f635070a01ab75b306b9cba959c3c0c06ff01be052a06aecf98024841410a773e3ba00fed95041b6f3b84e706ed1fb59b55d8014c408172206fc43d1e8b2d3a4ac100ba8598ba5cb1dc054ef2c1b70736073fc1cf7066d95a558832e5920142456906ac41b6b0679d4f55ad0dd84281075bc1a682630096101055a81a3f771005881d6b2e51dca1db01cfb2a30819b20699959508559c1b68568004fc5851d4606d72776b06dac1cfa62562b06ca41aad5a97332e053d0e6 0x13ad068acd067e41b296ff064dc1a37105623067ec02a5d18128206bc01aa85b25b32284eb067c804ed06b067dc1b27068d41be3067ec02e1d08100db875057fc1b2d074dcea41a27074d41da7064ac19bf06fd855bd06aec1a65071a1a8ee6150a4106ba803261481124069a59ce972592815b84d7001949d96e14f019ef53ba5c984a041a7867e006c418c1bbb06c9c19f3074c4e8c1da1073a01af11d2f01af9ca7db6b041ae6062f019fa066e0306fbc42a614a956d94e14e401ad332061067c41d2f3a1067fc1d7f0b406decd1dee41bb906edd6cd45b23f842a06bdc18bb141ae55e7066de616d92c14b906fb43b2616012a3fdb621904a856c94d14d4079ed41d79075ec1a79069854c50f96c57cd19d4d12d84cd4cc6901be8db973290401a9712f419eb0749c70a8430804ad0032dd0810749c1bfa075f419b5379063ec1a7b069841963064fc1abd4335f117c064cc1b2906ce03fb1d2014b1064e00329d841c76ed2b04ffc1b6c06bc16a098c19fc26f070941bbd06480187c060909a129c99804b71a11a30a806dbcabc19e50748cdd419f3063dce06c94d06eb41bab2ff201aeb1cda96a002950c81072f85068f0193e064d29db24ac157606adc1aeddc9210904192c85b974a055d404b241117e067801cfe370067b81d315775a4076ac1a6a42527306a881a60111e41c29) (cond (Nat.blt j 26) 0x1068b41b6b064c418bd2e0777dca7649069db252c11e906cfc1c7c061941c6e06ccf72508241060b07df2d3b4ac1859631a053cd6e818ac5fd1fda5cb93a0405221ee201962073b4032e5c01072d022bf5240a96bb06dbc1b63068f58d58dd7a01929067841c60014801fc036e5881073a85064fc1a7306ab41df8062cc1c74081c3e0c1af71731e4007a8192c724139066a8183a001f13f41a71077991f12ed3b01aab077d8a06fbc193d081b6b475066f4ed419b547a070d1cbc007b36b076c019a8067801a7007794186a06aa81df5241bee4a74bd068e16b92cd2d804fb1e507707907a06bd41b7a36a201bed064ec4a818f9064c4506ab41a75070e81c62062bc18ad47a061a419b7071c01c6a06b9478c4072c81b6900cb974049a019621aa3f01ac06d902070bc19b24723f906bc8006de13e478cda06a44a018f7070e019b56f7066ad2f41c3043f72706bc41a353f85ee001be40744f81e207706fa849c18f6070dc19b4724064b81c3f00cb7250418bf00754310418e600b874305bcd2e50ec1aed4e12ae064f46a001be072363076c01a220c196412306781fa81aa6069b96e17990a55a402e1ccc156706ff801be071068801d3e3b0068b90067f07201b2c62672206cd0193a101ab2069e0197a06706bd01afe065a8aa432e5ce0127c0097431048a819f4001ca8067f41d3b 0x156d321b96d43b04187f5ff063c598898819c0568075070e819a80677c1a2c6da06ea8c06a9a5936cac156b00b964306e59082414fc06d9c1a210689c19ff6fd62c072f818b506d95aff72590a4100db645046e81d2c6e532553a6a30d4c93c13be9f190e8163b072958f01a36071b40062c48b43d21b04183c77c2e9071ae5cf486c1639a5c973a058dc053d0bb065f5c40f06dfc1a81c2f081aef06bddbd41b3f06cf419f706bd41c740c053c065f1b3ce06df93074841a41c2e063c01cb1201b3e067d9da01cb5071cc18ac067e01b2ca7c964a05bcc1dbe06cec2a1edc352a00db21304307207a175065f1ac0fc94c52b01a706a67aa076bc1c6522e5ae008941b397b57b17ad630079069be616c86c100db86505acff6c8424166206dc805350b30639c1ca4063a41caa065d5420706ddc1881c2500b974504197c064b8b9c1ab6db9742906e5f592c1068d94d13f92c41c69859431a0616590e81521069993fd4dd3f80633665064a41ae906ac4f9d99d9e400ad52e065b8d1419760738c1b322e50ecb978054bcb801ae706abd4c479818e14ac061eddfc1ca20698cae035246656637a3985d21b053ec00a952b2651af068bd3e418634fa5e8062cd8908909007d94a81972073bc1dbc072941c690719c187e00b964504193b064e41937064941b2b52b4f506ca58fc1b7706b8c192d)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x418a3731065841bf3073c81a2306ba41bbd009c0fc81c625a43f312330fa76d21b04937e76b074a8ecc036e49412a8b92d21b052f41a19c04a5ec41e6a079e8cd41bbb22e13c22f665199c42062ccbd9f8defc187f72d429064f41bef073b819ff06b941bb900b063b01ca50a54108041ae3417630a041bb6063f019fc0b86318041beb729001c3a103ed5f0fac73770748ca899aceb12e01e757ac06ed88a44dd980025951417630d96438043c048d1d818fa2f8004263729003074dc0081d3e015d83d419b60a3071a0f06cd81afc067f819fa06de1ab08dcca419ee06db95b53b81be40948419be32d7e832106ab0ac01a7a063f18dd3f81b018aa003d09855d4e067e419b5067f41b7723606db53b41be3067cc1bad6ab12206ec4906edc186306bec1ab11d5e01ae906885dec1d90c2010d58c193a439210a041ce210057223e06ab8b0618019b2067d9aa01bb4115d419fe778529624067e81b7423306da93a81be0067c01baa964d21b054ac18bb85b943a041c7d008ed5bc1f01c61081b312019af067cda9419f706dc48c03f01bab0d59819e71aa066dd5ccc981cea072b818e3064c54f86073901a6d1c1b189418f766826806d015b88e87066b819f26a4067d81b7022f0fb06eaa9dbb4ac156406ebc19e5060ec01d908410076426041ce4062eddc69dbb52c1539067d89f81a68 0x4b856079e01ab04c025d91c13dd0e482c10729818e033356b17e301d771615ab06fc1cc0700b985204556f2ad1018fd853921b05906482c107480196b001cbd6a9265570069b0007aa0196f17c072f0180006ea19581ced078f402190841564076fc1be506f9ce901a2b068a41bfb739068f47c9fcc18bb064a418f72a117a16217c17b017278546d5b881be8139004a96ac9dd406ecceec1b394e75ae6e106fb400768c4a554d6a8fe5206ec8a079cc18f8104801ce9079b01aa41c5d01e3e07a8cca610e482c1560081dbb06f841be34a273f06fdd4853a9dec7c5a885d97f45e05dc04cfdc49c9d01ea1064f01cfd06ec08079c418f6072d41c7e079a81aa2078f01db6066f15c88f5af01a6406fa87ed6ac1bb4067901a3423b56933d1751355646a106f915a1c90a8803f6484989cc1baf1c1e70073981e6906a844501ae76322be08187d063d59dd7f01cb452373306fd5cf41bbf6bb06fa47e16a819e306cd41ea042f064ec1cfc23d23a069f4cf08ac4d01abd06f8dc8c03f544e12527206a8032bd06eb8663106b9899c206ba14897edcc81bf4068901bbe6ba06fa07dc4cd6a53b41be206cd1c890b81abc22a069f018a623c06f801cfb06ac01934001c641243d695006eb49981b6508af05079b8406c3b5075c13f8cc19d58fcbe0cb9d941ab306efd3841ca81818b72fa42d7e7) (cond (Nat.blt j 30) 0x117b391598141d29730070f97fc1a3806dc01c3406a1c25b8065a01850a41d21065e97ac1b62066a16e81d712af0102e717a11cbc1c3d5fe06dbc192d0a863080402a18d010c030d2e41770a2257e1372c070e97ec1b6c07b841c30066067064b01d673a1066f8db179c006fc4b8d7dd2205d828893114dcac1c395fa068cc1b6b070bc0372e0c10748caa91f98e4842810a831080578c0214c4013675b13ef2a606cfc00cd00d92170400c5bd08001019400c1bf6002076c0007720bc93075cc1bee7663e706ab81b2a6b300506b940101ea000407ae80101e7c00307aa400cc0020749002b00718c1bc58d7901e3206aa019f67ea06f9819e82ea1402ea184177d7af76f061bc1a6f181c31063f419a5067ac1d36074e01bfb719420a0616e5c68100ab01a04e81ad7810bc19f206f89f981ae4060b81d2706a9019347ea1019e8077c01c2e4b9061b98e5db32e3b52c1069affb508241062c031a26746b7001a0aa419ef06efdf8c1ae1060ac1d242e306a841931073a81bf56f127106ffd7801a69062bc19210a86318040066073e81e7d06ad580cb841af900db961041bbc734069f1a840076c84e0a950a01cf8079ec1ab35868c1be16533cce11401e683446edeca7629041a26068d81de067f0709818e6069a019222200ca5318040076bc1db31355b62a206ef81cf5079a8c349dcb4f7 0x100309245bf000c472a005489f801114a75b400440554b863a04014d0658c018c0659801900cb5408040141b81d9042010040655eb0051019f200407cac00c1f2143900307bd00101958a97e40146a01b7d0070b37b40061a1172e3b4ac1004659f80102b10e000c2ad3f000c1c70002078c40082aded802eb4c5f980aa5903975ff69c501c37733071858881b41b7306aac1ee8201d2c0b011dfd4bcdcd0d00364c4815ed00931030419e10ab075a82a81b636e56726a8001bf640ba01ef15fc5d2)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 2 6 9 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
