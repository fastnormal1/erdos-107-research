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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,true)],[(1400,true)],[(617,false)],[(1930,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013a093210804013808321080401360532108040000004f0403fb7101004e003fb6d01004d803fb6c81004d003b6e90101e00fcba0040700372e801004b803b6e50101800cba9604012a00edb8404050032ea1010028c036a600100284032a6101001fc032a6081001f4032a6001001ec02ea600100800cba7404018032e9c8101900ca873040000005f04032e998101100ba8650404402e9d94100f00ba761040440325d94100f00a9765040380321d8c100c00b87630402802e1d8410081002a1d94100600000bf0402a1d8c100207500000003c1000001f040261d8c101600a985204007100c875404006f00c875204007406d00876500403802a61081001a4021d51810019c021d510100194021d5081001a801d95181001a001d950810000000fc100a983204070021d4d8101a008753404060021d4c8101d00765360406c01d94c81001d403658941001cc036588c1001c403258941001bc02e58941001b402e588c1001ac02a58941001a402a588410019c025d89c100000027c1008752404006200965210401001d949010000000bc100765220406c0259084101b0074321040640190c8c10170064321040540150c8410110096213040300150848100a00542100401c014c850100500532120400c014c840100000023c118010c84c10000002bc10096203040000007f0400001bc1 (cond (Nat.blt j 2) 0x48d43b61d601008cc3f21d601008c43b21d601008bc32e1d601005fc32e99601006fc32e19601004d83b729201009b43b6e9201009ac3b6e5201004c03b721201005cc32ea1201007883aa612010078032a61201009843b6dd201005ac32e9d201005a432e99201008ec3b6d52010059432e95201006d02a615201007bc3a1d5201007b4321d5201007ac2e1d5201008bc3b6e4e01003d03b720e01004dc32ea0e01006983aa60e010069032a60e01004c432e9ce01004bc32e98e01004b432e94e01005f02a614e01006dc3a1d4e01006d4321d4e010049432e90e01005d02a610e01006bc21d50e010058421950e01006c81d950e01003ec32e9ca010069c3a1d4a01003dc32e9c601003d432e94601005902a614601005fc3a1d4601005f4321d4601004f82a610601005e421d50601003a432e8c601004e02a60c601005cc21d4c601005c421d486010048c21948601005d01d948601006ac2a508601006a431d086010069c21d0860100694299086010068c21908601006841d908601005fc29508601005f421508601005ec1d508601005e021cc8601005d81d8c8601005d0214c8601004cc321d4201004c421d50201004bc21d4c201004b421d48201004c81d948201004a421d44201004b81d94420100594250842010058c21084201005841d084201004fc19084201004f415084201 0x100ec36dd0ca4100ebb65d0ca4100eb2e5d0ca4100eabb590ca4100ea36d90ca4100e9b6990ca4100e92e990ca4100e8be590ca4100e836590ca4100dfae590ca4100df2e950ca4100deb9950ca4100ae76e9d864100af0ae2ea1d864100aeee61cc641002deea50c641002d76ea48641001e772d8864100dabfa58864100da3f658864100d9bb658864100d937258864100d8b6e58864100d8029eea58864100a98a9e61d886410028f6ea502410019f72e48241001ff6ea482410018f72d8824100cd3f658824100ccbb658824100cc37258824100cbb6e58824100cb01ceea588241009c89ce61d88241001beea50824100ca2590c8241001af6ea4424100fdcb2109040067ba921090402fed9621090402fcb9621090401e40fedca80402fb0fedba80402250fecba80402231be0edcba80401bc0fedc980402f30fedb980402f10fedb880401b60edca880402ed0edba880401f70fcba880401f50ecba880401ae0edc9880402e50edb9880402600fea98804023e0eda98804023c0eca98804023a1e90cba9880401a20fedc780402b90fedb780402b70edba7804017c0edc9780402b30edb9780402b10edba680401760edca580402ad0edba580402ab0edb9580401700edc8580402a70edb8580401b10cba8580402200ea98580401fe0ca98580401ab0cba7580402370fe8758040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012f5d6908681012ed4e908681012e1d68c8681012ddd6508681012d596508681012cdce508681012c58e508681012b9d64c8681012b54dd08681012ad4d908681012b1886542c100fb7fb29da4100fc06d772e1da4100fb8fabb2a1da4100fb0fa372a1da4100fa8f9b6ea1da4100fa0fa77261da4100f98f9fee61da4100f90f976e61da4100ef76e9d924100f836e1d924100ef8eeaea1d9241006ef6ea5524100ed76e9d8e4100ee36e1d8e4100ed8ecaea1d8e41006cf6ea54e41006c7f6ea4a4100ebb72a5ca4100eb06b76ea5ca41005c7f72d8a410118bfb658a4101183fb258a41010fbf6e58a41010f05a772e58a41010ebfaa58a41010e3f6a58a41010db72a58a41010d05ef6ea58a4100dd76e9d8a4100de3721d8a4100ddb6e1d8a4100dd0dc2ea1d8a4100dc8dcee61d8a41005bf6ea54a41004cf72dd4a41005aeea5d4a41004bf72d94a410059eea594a41004af72e50a410058f6ea50a410049f72dd0a41004feea5d0a4100ceaea1d0a410048772d90a41004e6ea590a4100cc6ea190a4100cd8cde61d90a41004cf6ea4ca41003df72dcca41004beea5cca4100caaea1cca41003c772d8ca4100c8eea18ca4100ca0ca661d8ca41003af72d4ca4100efbfb50ca4100ef36e90ca4100eeb6e50ca4100ee03f6ea50ca4100edb6a10ca4100ed2ea10ca4100ecae610ca41 0x1014eb21f65ac1014e2e1f65ac1014d6a5f2dac1014d14c2a1f2dac1014c94ce61f2dac1014c14b2a1f25ac1013d54ba1f2e9a81014b21f2e5a81014aa1f2a5a81014a1492a1ee5ac1017872bb6d681014921dbb52c100b9f2df592c10139e1f2e928101396172e9281013f21dae92c1013daa1ee52c1013e21dae52c100bd6a5ed92c1013c2a1ed92c100bc6a56d92c100bbea6e5528100bb6a6dd528100baea6d95281013a939a1daa52c1013a13921da952c10138a1ea59281013913961da552c1012a6172e8e810129e132e8e81012eaa1ed8ec1012f12e21daa4ec1012e92da1da90ec1012d21ea58e81012ca1e994e81012c21ea50e81012ba1e990e81012c12c61da50ec1012be1e590e8100aaeea7b4ac10158b25bb4ac101582a5bb4ac10129a1dbb4ac1014f365b94ac1014eaa5b6cac1014ea90f64ac10098f2db54ac1014d2e5b54ac1014caa5b2cac1010fe0f2e8a81014ba5b294a81014b09cea5ad4ac1011c91ba1daa4ac1011b21d2a4ac10119e192a4ac1011a21cea4ac10149210ea4ac101489d0ea4ac10148190ea4ac1013f950ea4ac1013f210e98ac1013e9d0e98ac1013e150e98ac1010f10f61da50ac1010e90ee1da4cac1013c990e4cac1010fd3c10e194a81013b950dd8ac1012b93b10dd94a81013a258b546c1010aaa1f486c1010a2a1ec86c10109a1ea48681) (cond (Nat.blt j 6) 0x403f53eb2615be47126b53f2b53fb46127d2af3f30fed978072ffb66810fd3b337f3d085a964a04588215082013d60a96548045501a124ecdb974290765d50a410cb97580403ec3e22385b54682ac5a53ea23e4c9d1e0874318047b4d84cb42a5d5201b97e65b0432e5d20100ef4a84f94f9c8cd6c118c9954ef6e58ca4116453823c530db96429044d4e94019080c1087420804dbca8c9aceff725cca41dc97429042a5cc6010a9743804c5d88281437621a05600ef0ec88a16950e09f0ee8da01d88420117557422d0feb988076e594a414f5b96ed5b07b54842410001950dc12400fc7538043f1d5201537621a046cc214c42010854318050c5882c10371d4ca41dc754290538d29d4c5882c1543621b04210c420100eefaebf66c100ee6ebfb6681019cf2bb6e681014e2a7b71e81019bf2bb6de81019b727b6de81019aea7b6de81019a56aaa3b6de81016a2a3b2de810169aa32e5e81016a6632e5e810168729fb5ac10168f25fb5ac101686a5fb5ac10168321fb5ac1015f95eaa1fb5ac1018df2bb6da81018d723b6da81018cf1fb6da81018c55da1fb6da81015d21fb2da81015ca1fb29a81015c21fb65a81015a69fb25a81015b21fb25a810159729f6dac10159ea5f6dac10159b21f6dac101591582a1f6dac10158ae1f69ac100c972df65ac1014e729f65ac1014dee9f65ac1 0x100fca84052f0e46443a2b062d4e016207000ed9630403fa59415fb0feba8805880c84ff4fa52b4becafd6d41a41a8add6ac19c1a01c11dd3acded6bd6dc7cc29d8501881c82d42b803f29d8100fba720403ae9d410a963180518c2d82bc2d3f98c424123e574b75e63b06a35d5281ed7532905ccbfed7a04042d2f14372a36204b31350631e92f73bf07d4e137138a6172e94a32b55ab7c1816b4ab5685d0663f343d2bf102c02a42b88e55bc1b9d6e58e81e97532905818042a2ee4342a05fd4b01321e62f43bc07a4be36e2c70652aa57e686915e128018d688fc10e8af01e01d821d0c2012ea365d681543620b05652dcbfe97a07a5d50a4103f6594a41d96fe5b055abf948424101080b910a89d97cd2984a0a815d1017a56e2ea3b20704302b2462181b81b3b65d0a4120e0cb7438059b74d52b044d96ed5b055901c003fb2bf4252715ee4a11232a35793468d5dd1c4e57b27b56f2c5d543e12e542b2ad43d07e0776c1a089c8a419bb6594a41ed97329044cbfd97a041e4553a1803f726d46d2bb4215ea47d0ff27f575349295dc9dd5ac740ef4b850e44ac199b0a9653805100cb9760440780710762215370cb7548076dd4ca4100fc89a11a0ad8ff17951e03e89c959bb6590a41295a42a590e0127856eed963290616a58e813b43a02b843006b0700694f4068db754290432dd4e01))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x149586ebfb5e810760128cd9d2b4be59d94a46ad36782c8fcdb50d43cd4dccad8842d4c0a40a00be4f93235f70b30bc5fb1a13803b699410b33f20b54684b25720ff1240b10fd5a86a10750fc547621a06e9f592c1064085410806e35d4e81417620a0432e0c60183a741a04047a33e4a42f066d5201a2299bc3fb6620123536342b0e952d3215f70ab84a963a041e41d428d3b82ad7e032e10e012f75eb0a71f10b043d0feda88043e43c82d83dca89d2a58e815b7b8d754a043f69d20106500eda7504047b4712e76644f72f15e52f95ef17933b4e75253353b550642322d0a30a14370720e10a40a20aa06e0ac5f10e7143d03b43c89f56cc189d6a58e810620ca7548072bfb5e81011b4cc51dcb8d9813cc5d50088a4cdcffc2f5484ec41b81a82a0b07c011d91b0b898fd3d93c8bb17836e190a4117332f0f1cafed9a04280032a59010ca9648053a8f8832190e010ca64380723ee9a81dba642904046d4632b96364e92e35b72eb5e116b32d4ed6794734b953332762346500cb876072dfa5ac1501dd53effe964290403fb64411fb0714250af0ad0700781b9701c82f175b707a0ba642e559440c043e2b44f23a24686314e42be5b22e65bc16632846e4b452e43c2b2322153801d0fc07e81c01b90902b81c41bc1dd6d9f6c1e440bb0e006d0b9564442e3b5d50a41a8d753a0404392af 0x13bad975329045a007740874108059cdf91ddd9e5fa17b48dd9fdfa81b04cc75692db56d0b772e5d4ca411b016556022e1b44343b43b85ba53c530eafdc7a06125cc6811a10a8410806a31d528100f8f6e98ca41656e8bd82a9d298c6814bd631920b0406757e01295b500db9750402e5d0815e122b46f5bf1e346b346addad9b5ef0018c80c1003210004018841415fc6bd56453a524474308b83b69520100da75404298b3b01393ae1a0346a9d258c6812d3fc1876d8c4241a84b63b0403729dc1ecfdb7a045903b1d52010199dec83ec5fd55b31b773f6617b042528b3d05af5adfdb53290465304faba753290570ea7548043faa1201eafdb7a04058036e9d415d6f005ab1af63f7aa7376397a83fd0076530076d94ca410764318050d16a87d10e17f9cc0199505882c10087412040299500123300b65400432d952015f757f0a943180662d952814f13fb35d4ed8ac10e800b7533045acfcc3aa106010ecb54806a32d5281a8b654a07fb2d8a410feca88053844ff6e94ca410ca731804029d4c41017ac01d504415786e26287730bb00b7514046b76594ca410b9654804d9c032e5d010cb94180402e5c4c1009741004066b4b04a636a2fc67953a4fc52c32e3263701ae6245fa599ece4382620b80b646c0f63c2e42fc88100a76260a30b1104a4488398d1272b24803f6e9815e7) (cond (Nat.blt j 10) 0x4254c42012270049e5cec86c1a4c973a047e9c90186f7fa66e6600a0b9853290489088e92dd4e8147aa4cb73a0477b71e8625d6c86c1eafdc9a05cc42f4019440c1266236fed610906dcf586c1003f10fcce42e7fb484241232b73d21b0407ec1be3ac006520305c950dd882816622667ee0bb4ee6642ae4f26663ec6a21e906e7f76be0611fd6bc202f82fd8f98f36d4c42417d1b432dcc60158506a0693f6984b53b0662d94e8163046e2202a40eca8480400f13ec67c0065435042e18d4e8df8db8c183463b23f7bf0e100db651051abf6d94a4106198cb64a06a32d92815a557d1d6e52fc54211f91b20bfdc9752907b3f6e6810ec97480405a90ca974804547c1c622800a8cf84de46f45d9d2594e8142ca8b974a05694183b3f6ea810c97318043fb2620122200380dcc9ddd88032ea00157657257a428dba6529045f9d2994e811b45fe27607d266dba752906df594e8113e0ca753804decbfd9b047e02b000b87b80087312059f001d4c58162576f17098b753a0696dd468100ba75104029d458100a7310059d052d5a15932dfb5ac1bad653a07fb594a41015a17982a10c2012693ed1a31e12594e81005f1df59f5fb85bde841b81aca13c2a143d0a941080652dcc6815bd14ea4996a2dd52813e83028c32e61201db97329049002917cdcf48a4efda8dfb94ed4df2fb65e81 0x4c37136f0ed975805df8021cc50173567926156d0087510069725d281517620a042a54420195b731a054aa972dd2815652ad2ab0fea858049941d898c062f2a1673985b64b055a8bc8af19aa17299281018898c834b822f017856dccac8b8c849f43b2a160101aedae4af495bf3290ccac187e5bd5b5fdb6209049e8c80bf85818982916e8b980063905b018e7060fc8c4ffdae4c8daed184182576b062d9fb82b9a9588d7fd89f6e9882415ba3f03ee3246ac2735ae2f400321020418745b35e9fed6209042c4019484c10b913b7311fa2a70ad753b92b042b80629166060f5cfc18ae523060e48acfe5accbf5ad5ffdd9418b076f06f77306e589b8290c42012df9d9f97f17e1880fa0f812bb6e98864100ba923045c48e08b4bf32e7b4ac1068963d21b04bb0ba8b999e1bd9a88d9ae8f486c100a731105528c428174a310a04c6a40cb740804183c52b0fb004eda98aa9ce818a56a8060c10d8be1498036e584147b475201a432a1520100ca84206ea14ca41237099d02c89910e004775235f14755710742350fec84804dc8ed97a04a5251fc001826726061dd3a821cc42012ef473061890b59953f4182972b061e93bc1d8c42013e4730061ed0a8b889b19892b11a8032d8941561523a4b653a04890025d50010065317056a032e55201193e579f6e5d4a41db9532906125d4e81)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x138ea0e91bf130639818227b872475a960a0565bd11cf4688c42ebb65a811a3c8eba4a058f41cd1cc06ba1f700dba93057bd1d58effb6a4a41528009620107b3f6e2810c76208043fb1d601c7eda6a0401ef51a89ba8289280bc14e0ab57b8de1bc077ac2dbe002590d415eb064d1c9c1bc036e98c1175edaf96b05d698c6811756303d1990c019b23b69281007a41f11e819dec0e67c6e42ea5322a75e83727641bf6ea4766606a03a037400dba6505afd6fcebe172d92815aacbed96a05d690c68100a431207fb64ca417f47a6ba5d93b05de5468c828151a430a06e8f64ac1643920b07fb648241019946f01bd1b5b70af5d693ad38d2dcde5efded468018ec4fd5bd580372e5c14bc62a00db96304036e59414f84b60ecb98804b2aa4f35af6ceacea42a54c6017aa27c063ec3855b8321cc601212bcd9cbc5a9c6a04ca972e52810f50f42d5e8bd82a144201519430a07fb58ca410cb951806e5758ec1006bd2c032e6160178032a14810ca8518043aa165cc6810fec85804498bbc1dc9b7fb590a41975d64b0404ae7a053416b3645a8690e0aa19884060bdac172b46e46a6574543210c60157d00c864404bc0063f6716797f6060c52ac5a15fcd8569418b477d4b37a75d0d40150c48176a0a54318042550c6012a205431080512723504793316715395294b9975b63b04e9aa16d92c1 0x5da96a91a10e81ad6b9d8088c47bc7a23f600a9630058dc19297ab767101b02fc1b87a01bc31d8c6010185ad6ef4e75ed465060fd69dcf56952bda8479037f97e17a9072272754a93b047942f0023a5819775ab6ed17d4e55eb463060f478938d6ed0d4183327c5a573b77b7b57ef5a34ad67f6795a77717311c029d444107506f5fc4203fe060d8ce8bf819a3209a85f418627a41e347836143e11e808b6e97486c122e13e0618d4d884281008d969dba59d47f43e5518842810f613b008d105a172b76b5a56e74bd5b542f1f806d62b065c45dd2fd7950f418371bc57f73577557d4a76796a713d06195fbc01484001472139257d8fe8fe018303342f8065f5d5298ec12631767f311fa5de55298c6811bb33951a310a050d43c405a06e257a7aa4a2674223225060e9fd994e482c1006531306eb6596810ec008ac757c6be4b45ac4261ef57676c7a657447e6706e200a743104bbc18fd42987cb64a04029d504162706b063069fed942905efae97652c1008942e12d828c197b7ec7f2065801a8187d6b873056e57a2c7a40190c4815b35273ff3ed27777f7256655eb5a55e71fa00a9750050e13981801826060d1f81ef9f998ca502c13b93e31aa5e300a631406e9750ec17b700a651005f516420a06e8f50ac1fed42090400606f60ae4ac2fc6ae5642b9061cdc99cd01f019615fa) (cond (Nat.blt j 14) 0x76d48424100fd65507b2ff56c1ec7fd6b05d32d4a810ec74380402b83f7caed97a048a803b59541974d52b0418e44c00752b45fd75a964a076e950a41754a92b05d5298ac1060bdafc02a54c01643921b04bb9dca6ed2b0418b81b3539210a04076e06c2ab5a60648dee819667625f430e7cbf8f067062b85ed0dd8c68137406a2819a1065f418357f77f50628c187d431520b07d50c424143f4610095203048bdc061a90443ffb67d52c11f73fb32e964d52b05d2e54a81fed5209072e7b56c10019647640622a155d17106100dba95057a4bcc18a336a067ec8b801d8c4810064311042a5906010097647055ddccc18ec575065d4025d504100654130568c19ea0a952180418625c884e060f2eb590e81bad943a04a061991c92a0025080c1070061bc18770e8731804380fa8adc3b50bbf6590a411bc2673b3269dba732905dd1d6990e81060e4c531920b0765950a4100965360403c9b80190c4c12418701f500a631204182f06c13c5b500a9646057b0ab4025508410618d5b5fedf95dac029d484107f061e8182442a62a101820ba5d42b041a41b48f8c5508281060b802660680a606906a06b0060076434051e50fd9c401018f27703fa76406081fa01854b949819695f45e465a943a051ad0c6482c113101c8c981c5b35b14eb4e94b36fb062e1bcd7c5785a955cc036ea441 0x127e74ca419000f6396c9d900065bd3acdd85b41975066907ed2f52ed2fd3b41875060d418a75a100dba2305200a752304212b14187d4a7003c819666b2065b99e8c0a02cf062c0036884c1062ed4e88428107d07f064e9cf82f8288032e0ef0658dabc02a5d0016280619802a15041061cc49419fd6ee9764ac1062d90d484281fed921904e99d0e486c101fa8193c6a806599ae019646227be00a9540044062c41d81cc7903fb29e01fecb9290400e45a47dcc804ab062dc44b9064fc196300754250401d94841068e0192d062cc18ab3f5146f475a758186700bfd2d81936065817e81874068f81a3c5ae83a652a041a36062c4fcc8ba6d95b0421c84201064bc54a54714a7062c403b65541061b8029c84411559ee8b546c101eecbe01e5ccd2c52bf6e994641064a86d17c9eb819675f006885cb16b0823ffed5109050ecba729bb56c12213298a8101ed8bcc2d36e9486415ed060ac1a3e72156d07372d064a419332019fcd96521907fb5886412eb435d654319043b210e01caed65a0613294a8100bad1811d8380183e652910b054dffb644241ba2d91b0407aa2e70a86225e27e2066ba6150c641066dc18b9064f9fd419a177d064d96fd7f58bc19c1a32543921b04fb0ee8ee03b6552013a43b50ca743804036594412cad7fb2dda4136936a0818ae3b836447a22903f5484241)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4192d4a946200d9653040365954106b914ec1a370639c036e95416b6481ac18fa0052105076548424111cea54a81004f0a2c192230037a675060c419ea6730f80bbca9ed5b04db00378139064a59cc18b106d069a4196b00a7421041abb062e05c018e452e063893062f818f216c4ec241960965210905ce994a8107907bfed950907fb548641664ba4d52b06e9b54ac1063e10e988681001a3113036f062c05a018ba4e4062d859018bc5266a600a974205a6690629c18c1a3f008743404fa818f824186e063a01aac009752105b2affed9529076e9482410600e20621ae00ed925048e02949bd2bad954a044c5946482c1063b90e94428100196006abc18ac339093b920638018ea33b001827125364064fd8fc187d65fec19b463d0e516f069b99fc03b6a5411c4f018a40eda74805da5ab4be150dd86c14364660c854380432950e0177a070774068a00329d5814f72a647d33100182033d0699c193806a9d8e019b5061b019f87f4066b58d82f818aa7c42fd6a843277806e7724f62ae2a53ef3303f047c2a42a2a7b965a041969d9652090407fd06ac818a74f1709f418a5063958d418af064d41aa406284cb802a14c41068dc7c08a14d81932069edae81872381a2a7f0066a58c82e818ee063a818b4061e9ce9946813043b53c0194844106606776c0ef069bc196471dc832e59601 (cond (Nat.blt j 17) 0x11f647f4bc4ba4e90679019ba0c87438076e4842414b64e5dba7429052cd38d1d51f91f4036dd541065b83f400629468dcad2893a4196d6bd068e818f1069f41879062f41a326bb16328ed418eb1221418e36ed6e53a272d0679419bb095ed2b52b11e09c91e939019bf4e247b4e147c00689af01a39063c01a7c061e048418bc72a722329fd96329045b51e11d9d6e592814e14794bf4be005fdc9d1b9ae41a36063a4187512c2c5e819e10c2a7fb2e52413255aa16a066d80061fdc944f529d299aacfc819a300187e17c585187065a8a2c1a616b6061c81a2b6b413cdb96549050f430b600eca8404c8418e2572005e5300ba625076e884241543a21b04196416626b062d9bf81960123d964319045c019b7362754a21b041b23065f36e99524100a6524041aecba6d42b04192b2480ca6518043066917884fb6590824127d065d45a003ad3efca6ed4b0419a576d1b15a7965d43b044f96e8c590828127900ea59b8772a2af5a40fd06688fa4fac03a86bf00a9732059b81c1ca055a22ad066803ecfa4f9c0061a459ce9818e76bd641c819216a1060f418bf067d99fdbbc49c1ec1885fc1a77064c418f3694f4f060952b51985065ccba41b11f50a4329952010fd53e2ed27437806e73a621a06597486c10f72a90058c18e317b063bd4e4193367d062ec1dc1a73065d4c78b0608486eb 0x440c18a64fa5264f8165527fd97429054a0db8af8fe559401e642572006481db944e3060b0b068881b6f3e54b8283943981aee0d9766356b81b2f770062f01a756fe069993e84d8183a56a36d3f81159058c518700795091bfc18ff76d4d388182b281a2106db8f912dc90e40e506bb42150c2015dd90b5ac73e06cb418ba069cdbf0bc06062884d0183806990dacfd83fb20e0156116083ca72a050dc84281dba72190403fe1bf6f9063e5d9cd4bc060944067ec1b683be4b10c2f802150d0145cf854b35a6738768062d01a6d6f64f04fc13b4fd1674ff3f006198d9403794ae00fec6f1bd81a7306498f73c2a1ee59281067b41b3e1a8063d5d8d2e019f7a7b964a05689cd01b217643b9062c01a696f2730065f82a5d4e0100a7530041aae065d81e45982cc18764ea4e800a7432044d0197d1019a14fd130bad654a07f648424113d33c3e70154b54ad371006ccfc8606a85bd419eb43473d57b6fd6ed062a418ed06989badf00d9643045f819001d90c011988c9a0ce019f13e317e52f3e512e341a290678cc5d08281061b81ae24efdba7549053b4cd401ae069f1bc019e642f5766e8063a060b80cb964805695906ad4197185a643a043214c60106bc36594c6410018ab1a96eb06785bcc19eb7335713a86e30638c1a381f300dca9705bf9cc05a01af54b2060d92c4182247d4a55e6)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x106ca8194399ed01a32067c1888300a762305af42c01893e83739067d470019ee62006da41a6a068c018e87a00630679038c391ec8c54a963a0419f7067cc2dd1b4d0f406ee07c01a31141a61068f5cdd98d3e032994e01062a1fa259750ac1732940b05cb02e402254647819657ad1b20b1067a57ec1a2b06d9018e306db019bf4a60b74a4101b78742a8be8da93d2593486c156973a641a04cc40461068a01b610658819bc1b11fb3300be73a921a046d0036484c1365007fd0f819e35f506d881a6106cf818bd602e4193f066e5e9d6d96320905af819ec067a02b06ad1886b402a595810a906eb07901a250dc94bf3658c42417bc36132a6360b8068d06bd1f51ec0066fd7c41a2106cf8ca87b47d18d42b41a33007e90e41aad7704c197a0ec125064e9cd019347a246f2469c298036591411f4068ec941d4ea4ac1068f061ad327d9431090616a50e81061db2a7b52c10094200048e001f343230193377b468769065cc3943f801d50d8117f07e1ed068d258f50ac11bf72b06aa0193f0639dbe4bc1ec4cd98ac03b509412ee068a0292192e4ac147006ae11b579432d90e01064d81934b64ed2b0723ae9a81c8feb6a054cc0429061bb2a7b4ac117e32e2e8007a109dc881a7f064c818be064881a7772073e7703e75b0060b9dc81b316dda164bd39394f067e81a2406dc4d4ba3039cb 0x13a2069f09b4688ae09b000607e90ac067cc5945f81a2d12c066cdfed3a0025d4c410a17e21ff541ec8841c250708c1ab606ab81a7a2391d9a18f0ba819a86b4678061d1af01ab4089813cc1aaa6ac063c818322b077a264009c52c1b0aa066c5eac196796431090488b6d90c641005310204024841412e606af4b9ddb4bc0bb8026c4ab59e981b23066d98e01b21066c019a47e20a5066b17067b04f85dc1b7606ac81a68066d0399d6a4828176d7676ff009210104182a069e819226a400c7644041aa16ff2190ea46c10629019ea87da64a076ebe5ac12ba2b32b5c7ed96a071fb692812e7ba4d92b05b9c1a290128616d90e814bfc8ed96a057a8b8ed9364ac100196047d23e077065f9f99ed019be13016906d1eb4b32c877806bd419a862a065d89064d0aa0cec18e2062b0aa45e8cf07cd09dd4e486c11ef3a276557c22b7fd7fb85b943a059da50f486c10c7643806e9b652c1067d58be98f486c106d88aa0a9c07ad070065dc02a5d48106ae05881a7c067e9d64842817818a3001b43b8197406be5ef01b7d00da96004036989c10c1aae06ab01aa61617f24b316c065f85bf69950a41067f40064c81a43a9da81ae7065e8192606afdda018ee111882ccedc02ea50c163b062dc5a41a670ad1fb009654704022d06b81e8c19819ad0ff138065b5ed424a27141ba0ad0b9069bc8a00) (cond (Nat.blt j 21) 0x1141866004063f40141ba4006066c401819a4005066e401019be003067840081b390018350e6067b459c300a9644048e47981a761e900aace0e4067ac96a3069bc2063a48f418f90b406006bbc04e90608038c19ea07535a881aa67ac061a9b901ae2067c019f2069b8032e59012770bc52a1549d8cc2f81ac30b275a921a041b2a0f40a95f03ed0be0bc0019a94e6067bdff438019e707206a8dea418676e106afc1a6b2755280d4942f01a6306bb4bc4192b063d4bc9bfc8f01cf23b69a813eb06f0019a74e47fb0be067941c01aa17a706195afc1abd069a49cd4981a6106c067b41aeb06ebdefc1b3c067ccbbd3fdcec1929063cdfdcbc08e81c4bc8bd0bd71fae9a8106d6fc3e90019a506ebca8c40086542042ec19e2060a898ae590c64112727c57006b8c4940066881bac0dfd82e41a201721ab2600086546041baf06ad43e56a59dc027e0b7138066f8182606b301be1069881ae0674668465066d082731b81bb069a08ac306991a9002990c0106ae48bc8b018eb012ec6281aa20b5136069068f98c01ab006ff4ad4ad81a3a53a641a05de419bb0608c9c06d46e01a6522806b9419592fe172641920b04efd4e904281ba4d21b0404b6141a3b66d06ee81ab943e064068e58ac1a7d06ed9fb42c01a31130066dd3e1f06abde94ac003b651416b600a653004025508c177a068c81c21 0x1321062b019d0841a3a67a963b21b065d2c86c166d0673fd3fb6234ec43a66b00b5213041b6746566906cdc3b65ce0117247c62b53a06ca94b8007d074078329071065a5d9d8ecb06ced2983b2a0e013f706d9002150d812019b57af668666665a8b753a0434fc1a35fe06bc19b1896df59528163b2a506cbc006f32406c7ac066c81cad06591d898d8606cd8aac3b1d4e0163c622c7d654a058e2e5b6d6c106cb4a84006b320068072a4196073e63228021d0c8106cc41a2b47569adc03b25d010ec97580419a92a4b97542904031d51016345fadc965290725b6d6c106c949ec006fe4180be018dc741938071a5cd81b2a2d024762c62a173066c98a03a1d0e015b3663427974cb2b05a936d90c24115b9419ff269f2d928152648d0ea7438041c3e4696a901a5c196c065898f9b91b883b29d601067a419e15236ab065a461d19c006fc4bc1b615064c01c6172e06c883aa5920100a9725049ec1ab8069e1eb99f0036d894107f118841967064f7f6d886416386be6bc067913f819644620ec964804048e54ba8f00b92130419a91640668ff6c842415fa62e067d18d0fe3abf6e6815f74ee974b52b05ae1ad83fa95201069a419bd4f700ea7510499b7248424143906badd7b24a810074018ad00607184018e062e4018183e005070a80101c2b00406bcc0101afc0086b50077fe006060940))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x42e8dc81ce3073f5ae19c500a56a46a2701cf5060a82b442f417206df9282e5948241328002cc2e01a7c21fe1a98bc01b7a019bc2a9aecbc43b29ce0106de81b76064a3729d4a4173d068f40071b42cc2d02c42bcdb02ec2dc19ac072f5ea9d981d41cf767e0766fa62807807f67c0098740041865541b7d073b8182307d4c19630638c032e584147a067c01a246ab478155ec18e63f20ecb97804290c4a37c192b0ec9738041b746e0676064892a15c90cdabaa16d8ec106cc5a98b6a51af002c42ad6942b8d982a5fb1e919e01c1bd11b018e006867606de1d801a2ccb6ed2b052a8035484c106dc018fe00b965305989aa41b2d299803061e5abcfd8fdd98cfe50a19951be5d7486c100d842902b19cd9c50c803fb29010feca5805ae50a802e5d0c1975b64b05acc18ff1a54a367ba5cb73a04294c4201002941f41b76519e59e0689f2dad15b00070e82915e02b02982841f0ce43b69d601065e01ca97767320610738d9a8189b990f818b25f4064681ad9a02a48420106da41cba7ef070b4032dd94172872697cb64a05b957f01a2d068954a873559da8419e363567663708606bfd6ad9eda94af51015cc1edc918c4eb432a14e013e9008753005ad90f8f825d758ec1001ec1b6c298c59bcae59b92d8056e07407732f07a07e065bddb598510ca84380586bc434062a01898f81b60 0x10ca8318060e5d068100eb83fc9ba64319042cb6e5d524106fa11e000f90f63ab0fa5ea0689daf5afc1a3b6ec060b4183b072f41be906dd41b351ba66727e074d1bc5ce42dd2e56c96ec1b2f00db653056b0cb01bb606ec8196653c21ca818240c97538053b8196100db2130432a5ce014e1001aa80e90f10ea0fa3a60f50ee5e5301ab27227206a80cb9738041a3342b42c0648c19ff069d5b9818ff1376b96b77b52200a72780784b3241835064ac1aa500ca9740548548c506f881b6e074b4bfdba8c816d0e5a632606ec1ae832594e01739651a05ff2d97486c14e6003ace803c03bd6fc39dec1ac8288706752600ca75405184032a14014347224aa42c06e001a7f069943803a03b0394df43b56f03c01aa9068adaf90904bdeb419f76af2704ab06ebd6e19901fdac508c18f76f7069b418fb4226a467f00cb97205400ba973047066ec1c71775101b65a75b64b0418d5bc1c96b01846c99dc19d2fc3b6a160150186f0038c2f0de02ec3816dc1aa4067c9ab07cdaa8ff818f206081bc8bcdaf8bd12b19dc036e55c12366ad201be55a9334108f802a54901001c760e03750b80bd5b4066d41c6b073982a1dbdecc1ba707e07481f6a76a507f6317230a147b063bca32206cfcbc1aed2a59d15f08d01af9101aa16ef19ff5aad69c1be32fd332db9520904bc48edd2a54a81002f41c73) (cond (Nat.blt j 25) 0x1066b403ea135629139060c13e1bf1bf83aa5ce016f9231065ac18650ac72752e066ac2bdca02b828d4bd2d1cfc013013b13312f3e813712d0743446fa6fc063068a01cbc0fa06099be01bfa0f26a42bb0ab6e87760f4066a8606ec8dd42b02c48c1c98306481ee01af80678019604f8069b81aa2729063813d82b9c9c28d4882897e69725ce8173f6f54b2527004b84c4f99cc9be01a2606090ae41bf8072e9bd9be81ca506ad82e17e12d41abe5bb07089bd039c012a075c01a35dca921905ed01ab4004b8f8c1cb76f76f57296f36e25ea0fe6e3141b6772f36506fbc197d5357b57b306aed7d43a94e43e4013112d3e2125621073d01bf40759419b806eb01a72068f81872065a0186c7236f66f472806ac81a7c4f00e47b20b84fc06ea81bee009743004197b0cb943805fe17aa5ed952810ea9438041ab86ee760b9d654a055bc012d12a1301241273bc12c068074bd0071e41b3806af1ed81a6c068e0186c060f9bf5bc1bb81a7820753bfeca629054e018ed87ca64a0419380f30e406cb929990ec86c1943b21b042b9d982c832a50e0106f8dbd94a5bd5fbd4f5bf5e06e8401243b65f50fc125121071c41b320627b0068c9ba81a72843921b042a1b9c1a656f606ad41af306db502d7e480ca975805dc0599f88325d0e01859743a05cc9c90281bc51a51d1bc2dd7592c15f70ac5f9 0x41b3400ca9540418315b000ba95104ed16c41c3e070ebb2594a41062ad5d82a887af7b53a47b15b726f653d21b042a29d6c86c100ca8320558c1c7ea8b973a06a2d94e81db65109042a8017217116d17066917942a175733101ac196a393856f0036d9041441b4576f07a06fcd266d005c81af016f17016d17716b66716e1737326fd062e1cc402590c010680659d2bcb4ac0658c1daa067f54d5cec9dc19ad062c41af706b85fdde843f558419ef6380e37275f2070bc025d4c01a8b643a056915a81cd4e8c49e96e53486c1076839751a052e99aedd7486c1296e4b060e1998017016442116c66016616806ba42b41f0199d735733681ab10669c18ab06076206cc41af106aed995fc41a40372d941067e018300e4dc64319041865070c54b54e56a97c64b048064f97a432e60e014af4a506c0b973c56273b643d21b04025d4c8106b0cb9538043d6e57592c11a0e550681004f84f059c5881f8197d06b9df9c196f067bdcac18a106ac41af11c1bad06ccc1af3983b21b0538e616d8ec10a83108041c307337320ea753806a31d4e815b473600fc44e05818c04dc4f01aeb06c941ba1065dc1ae17e1067a418374ff060841c2363506c841aa1723725061b5dcdcfdd954d92a31d7592c153606015cb81d316e9a9c753a041baf7f10a93108052ee4edd0681633635014902ca56dd0e810b0)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x15f4072841c7d063bd6e83b8452c06c06d062a41f01c54dcfc254f486c1067374c8ed95a04ac401bc1b81e61ba1e21e1074c419f05ef5f177c0722e217c06081fc1fd9fc8fbcac03aa9d2c86c10645a663106506ddb6410905ce590681006cc6d0788781ab41daf06df819a613c074b5ff06881b81b7a06da03070981b6e061a15068e165d95255eb063f17b6e94842417ed0639c1c750e55b20689439839d69c07b822a3b29681006b06d46d06c86e46c06bdaa51a81ded069815e01a8ae81a301747f857000db62305df402190c01070c1206dd01b6239ed0400eca8205fb418374fe00ed625041a2e063b0ad56adcec48c1c72068819c1eb01c3012a0702ae006b46ac1b3f0c1d3709ce861c1a2d06cf41837006a86cc19ea06cd01834068b0b06006fe880679801a906dbdfc41b6d09fec3f0557d73806bf418ed006a86a01b6c7ae06db803b2a58111cd802e590c1dc96429048060cd6d59c400679018e8067801b2e06be03faa0e01577a8c973a0401a01a11af67a16f6c1cf806fcc1b3b060d662d90e81060e018ea06890036d90c1fdb642904ee834ef5b5071816dc18b27b857d0b00b1067c15c82c801a217c1a106bfc5f85f45fc6ac6a59d869c6981c3d076e81a2d5655ca9c19fd1617e553d066c45addad2f019b5760761065cd172c0c96438043b650e0106394036e51c1341cef 0x1062e36e508241076fc01d508c12fd4a562a072c81aa01c3e401f506dcc7cc7d87c07b9ba87c5efc2acbec1e2e488530067ac1b39068a419337b50679d4cdef1e805068c41b7b061ec18256bc7ab66662a0f9009731204182a0cb931805582e7590e81007c47c87d87b5b987ed29c7dc1e2a069f5ee18c01c9ec8bdc1a6d1b1060d41d6206e9c3e189028d8981bc192153e5ec5ff060945901a6b072cc3d17bdd6590e8143d072b18b01c7047fba754290401f31ee1e51ef6e31ea4a41f80a42f4069a86b818320789c1a7a06fe01bb006dfae50c4241201d60070ec187d0ed06a06ccc193306cdc1ac036d914106b7b3539db43109057e41a650c3b81ca7975b43b04047f7e44785ec00db655076d950a413ff071ac1ca94345e5007881b76060a9fa026250728018c1a64065061b8186c06dd01b6c6ae068897c9dc418347801e01e66ba060a537ac5d5c81821007a47906fc794789ae41e8ba81a601a4060a12077f41a707ae5a809ee0606ca81b28571061d018205801eb6b81bf0609c1e44fdee296d90e8106052f7fe09406ed818720c1a62006f46fc6e819b77a1529859643a0401e01ba1bf1bc1bd1b91e91e76b41bb1b81e4475077e01a6b5a30752e5068ec5fc182357b067bc6a5ea41db6071ecc06e9419ad074d058c8067cddf9dfcbc01b81bc1801b750610bf0648d7c81889) (cond (Nat.blt j 29) 0x1081df0008bc8b48a88d08ac394cd4206e941b6106cfc1b35074f418bf062dc18b52f806aac183106ef47bdbdc1b3d061cc187d0ae63b008cc8948bdc8c8a88e0391fe1a073d81df6063d1ca1906ab01e73062d81cec541bf0183070881be4062fa1f2a528106dcc1aad06dddfd0193906e4bc4ae0748c1d27073a418716a40ab0ac13057a66006add9899841863008c538888c8a08a81cf4063b018018f206aa818b206ec81df2060bb72a50a415b0064c6e59082410653314ab007fc8b88a88a489c8942fdfcd5073c41df1723079b81ce7401bb9067f418ef06a9c18af06ebc55ee3c182b0699441b85b0079077e435ed064ae1f190e81064c06c88061c01c2018a34c1f7007f48a088c1bb7067ef72bee6c1060a1fc03a190e0106c941dc1c7d06ff403a1cd017f8e8fdc6a043a0c42017f70e332ddca64290403b29901e8fca6a043b190e01cafdb9a071936cac11eb007f07dc2c5f9470738c1de36f5079801cb9081bab06ef41bef062ac1a7b0649dc5bf7f0066f41c73064060fc1dc01ff1f81f62246ef0738818e0069e018a006e8018a2077814dc1a2e7ba681e1e941ec192657f567068d98b58bc192a060c17d6d93486c1096f5fb818419bb1291270699c01ef2221f61fd1f46ed0738018be535076565069d818a0068b0187e076f9ee15f58ad8b4182e064901cee06df9e8c1a34 0x100308b06cf000c9d019350032c2b8011f37d004703214c20100426b520060c80149a97537620a040109941b770032645a300226306ea4034c26226549423a409913e81bf4061981c381d79c1d7606ee81838370985b43b0427771418a362807807900b2898d3e1426026639306fc81864070d85075d01bb8060a8dc831d886015e406cdc1b2d064d418b70628c1a7becfda8a0559401c8f4d2603c82352dcd08eca061841c3306fbee6150a41075c01bb4060c8da8481785dc81fc187e06af82f6d8f486c176fc8ea96a058dddc48b2993b4ac1c8fea6a0400c93ef0041cdd40108e53b4fb00201c32007070cc0181c76005072b40101daf003077bc0)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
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
