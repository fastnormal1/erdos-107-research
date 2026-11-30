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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,true)],[(567,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100c00b87610402802a1d94100800a87630401802a1d8410040720098765040000000f041bc0261d8c100000017c100cba5204006a0098757040068009875504012000e76540400fe00a765404000000bf0403b6518101f009874704000000af0402e59101003d001d95181003c801d95101003c001d9508101400987370400ec007653604007e00c743404007c00b743404007a00a74340400780097434040076008743404007400764360400720075436040000001f040261c9c1002e401d94981002dc01d94881001ac021d0901001a401d909810019c01d509810019401d508c1002a002dcc80100298029cc90100290021cc90100288021cc8810028001d8c981001f801d4c981001f001d4c8c1001e801d4c841002900350c941002880350c8c1002800310c941001f802d0c941001f00250c941001e80250c8c1001e00250c841001d80210c941001d01a001d0c8c1001c819801d0c841001c00190c941001b80190c8c1001b00190c841001a80150c941001a00150c8c1001980150c84101a00d4315040600250c541016009431304070035084c101a00d421104060025084c101600942110405001908541012006421304040015084c100e005421104000000cf0401cc84810092c010c85c10000000bc1007650204018010c814100000027c10042103040000007f0400001bc1 0x10039c3b718e010059c32e98e01005c03b658e01005cc3ee58e01005c432e58e01009b03b6d4e01004f432e94e010098029d94e01004e432e90e01005883b650e01008e81d950e01004cc32e9ca01004f03b658a01004fc3ee58a01004f432e58a01004ac32e94a01008b829d94a01008d03b6d0a010049432e90a01004b83b650a01006f032dd0a01006e8329d0a01006e03a1d0a01006d8321d0a01006d02a1d0a01007f01d950a01008883b6cca01007cc3e9cca01007c43a9cca01007bc329cca01007b42e9cca010030f800312200212b007a02e02e5cca01007983e1cca01007903a1cca0100788321cca01007802a1cca010078c1d94ca010039c3b658601003a832e58601006f41d950601006ec1d948601006d031cc8601006c82dcc8601006c029cc8601006b821cc8601006b029cc8201006a821cc8201006b41d944201006981cc8420100000013c100fedc40401ae00fedb404007f00fcba404007d00ecba404007b00ecba204007900dcba00400a200fed940400a000eda9504007300cba9604007100cba8404006f00cba8204007800ed98604007600ed98404054032e61010019c032e9c8101500ba97304006300cba6604006c00ed96404006f00db96004006d00cb96404006b00ba9630404c0366194101100d98610403c19402e6194100f00d97650403418402e5d941) (cond (Nat.blt j 3) 0x13abd9421090403a9b9421090403a71b398421090403a5d6421090403a396421090403a1f54210904037fd54210904037db54210904037b954210904037965421090401a49832109040377f432109040375d4321090403739432109040371643210904036f543210904036e0fedba804023f0fecba80400c1bc0372e5c1008ec6e43b72ea01006dc3b72a20100d903b6ea201008d43f2ea201008cc3b2ea201008f03fb662010021bb00506000dba910400c7a00087c40000003f048a432ea6201006943b729e0100cc83b6e9e010088c3f2e9e01008843b2e9e01005f43b721e0100ca83b6e1e01007ec32ea1e01005dc3b729a0100c903b6e9a01007d43b2e9a01007f83fb65a01008843fae5a01007fcbf03b6e5a01007f43f2e5a01007ec3b2e5a0100bd83b6e1a010079c32ea1a0100bc83b6e96010078c3b2e960100bb83b6e1601006fc32ea1601007a03b6616010069c32e6160100b983b6dd601006dc32e9d601007803b65d60100b803b6d9601006c432e99601006e83b659601006f432e5960100ac03b1d960100ab832dd960100ab03a9d960100aa8329d960100aa02e9d9601006843b2e9201006a83fb65201005f432e99201006983b659201006a43ee592010069c3ae592010069432e59201005f83b655201009d82dd95201009d029d95201005b43b2e8e01003a43b720e01 0x401aedba9319040420d9873190403ad98653190404b3fed43190404b11e1db943190404af1a4ba943190404add9643190404ab3a3986431904017edba921904016bdcb72190403eed987219040165dc96219040379d9862190403e8987521904037598652190404a3fed42190404a1fd9421904047f1a7db9421904047d16aba9421904047bdb842190404792a5d984219040477d964219040475d9542190404739854219040179db9321904013cba9321904027ad98321904033b986321904046bfe43219040469fd43219040467ed43219040465db43219040463da43219040461f94321904043fd94321904043dc94321904043bb943219040439a9432190404372619843219040435f643219040433d643219040431964321904042ff54321904042dd54321904042bb543219040429954321904042765432190400bffdcb9090400eefdba909040127fdb95090400b9dcb95090400e8dba9509040121fdb94090400b3dcb94090400e2dba94090402e3d9864090400f9db954090402bf98654090403effd432090403edd5432090400f1fdb91090400a3dcb91090400b2dba910904007ddc951090400e9db95109040079dc941090400e5db941090400e3db921090400a6ba921090403b7fd421090403b5ed421090403b3dc421090403b1db421090403afda421090403adf942109040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014e21d650ac10139619650ac10138e18e50ac1014ca1e550a81017c50cb586c1017bd0cb546c100ae2a4ae46c1017ad0cae46c1013b5d6e586810179d0caa46c100abd4aa586810178d0ca586c1012be192546c1013fa1ca546c1012ae18a546c100f9a0ca546c1016e50ca546c1013da1ce506c1013d21ca506c10128618a506c100ef20ca506c1016bd0ca486c1013b21e4c8681016ad0c9946c10169d086e42c101695086a42c10168d086542c10168d0ca442c1015fd086442c1012fa1e508281012f21e504281015e5085942c1015e50c9842c1015dd0c9442c1011988bf72e1da41011936ea1da41011892c3f661da41008a7f72e5241008e3f6ea52410089772e192410088f72dd9241010dff65d9241010db721d9241010d128b661d92410099ff6e55241007e772e55241008a36ea55241011eb661d5241007cf72d95241007bf725952410108f66195241007b772e1ce41011c3f661ce41010836e1d8e4100ff91b3661d8e410079772e14e41011a3661d4e4100fe119b661d8a41006ff72e4ca41006ef7258ca4100fbf6618ca4100fb66194ca41006dff72e46410079bf6ea4641007fff6e54641006c772e54641007836ea54641006af72594641007dff6e50641006a772e50641006e36ea506410068f7259064100ee90a261d906410109a61d5064100ece61950641 0x1018d6a2e59681018ce9ee5968100fde1ea59681010c76e7f52c100fd2ea7f52c100f8772fe52c1014c765fd92c1010a76e7d52c100fb2ea7b52c1018fa61fb52c1017f32fb65281017eb2bb65281017e323b65281017daa3b65281017d31fb65281017cadfb65281017c29fb65281017ba1fb65281017b31bb65281017aa9bb65281017a21bb6528101799dbb6528101791d7b6528100df72e3652c100def2df652c100de72db652c1016ba1db652c100dd72d7652c1017e261f592c100dc72e7552c100e82ea7552c100db72e3552c1017c261f552c1016821dae52c1016c6a2e59281016be9ee59281016b61ee59281016ae96e59281016a616e592810169dd6e59281015ca1daa52c100da61ea5928100d9dd6a59281016ea1d6592c100dff6e7d0ec1016da61f58ec100cbf2e750ec100cfaea750ec100caf2e350ec100ca72df50ec1016b261f50ec100c972db50ec1014ea1dae4ec1015ae9ee58e81015a61ee58e810159e96e58e810159616e58e810158dd6e58e81014ba1daa4ec100c961ea58e8100c8dd6a58e81015da1d658ec1014995d21da50ec1015ca1d650ec1013fe19650ec1015ba1e550e81015b261f50ac1015aa61f4cac100bd2a4ed0ac1014ae96e58a81014a5d6e58a81016ca96dd0a81017d696dcca81017ce169cca81013ae18e54ac1013b14ea1da50ac1) (cond (Nat.blt j 7) 0x43298c6010a86318041d72a3b5ac13804b16714994e12bb4ff57d367583857cc38d8c06c5de919ee9fb52c10feba8804aa57d45ad1ed7e402e9d941dba654904b943ed5bc036590413d5819d86cafe98a072bfb5a810ca87580432994e012ec2060083d2dcac53d55cccf4c0b753b4a70fca758043f2a1e01dba7539042c81d4c42010a86538076594c641018f52892812c15893d12f92b09e9884681da4263b631460436771107012bd1fd2ac9e579c4cd8805fd2f53ccaa58f1285584eb4e94ee403b59141cb9ed4b0429d90e01a7fed6a069ee50e815e801b932ffb668101a8fb3ee628101a872bee628101f832bb6e28101af32fb6628101aeb2bb6628101ae2ebb66281019df2bae6281019e72bee5e8101bca63b29e8101ac32fb65e8101abb2bb65e8101ac7b3ee5a8101abf2bee5a8101ab6a3ee5a8101aad9e21fee5a81019d9b9261fb1ac1019d2e1fa5ac1017cea3b71a81011971fb69a81019f32fb65a81019eb2bb65a81019e323b65a81019daa3b65a81019d31fb65a81019ca9fb65a81019c198a1fb65a81019cf2bae5a81019c723ae5a81019bf1fae5a810108f2e365ac1018e321f65ac1018dae1f65ac1018d2a1f25ac1018d58ca1f2e9a810198ea32e5a81019869f2e5a81018fd8b21f2e5a810108d8aa1f2a5a81018ed8a2a1ee5ac1019d261f596c10189e1f2e9681 (cond (Nat.blt j 8) 0x127040d883c832a54e010ec652804b6b3965d43b05972d0e81432ecbfd4b0400a0ba6d54b058dd1ac056157c0f06a513c00fdb930403eea54107ba65b43b05aab654c82410cb953804552fecfdbaa044e83fb21e011448c03fae4c102e9f552c107446062c00856f00feba606e57b52c10fea878048e803aa19c147b2f1a6ed54a07fb54424101ae1ad56e95994a13e0c881e42817916b04a8eb81b4fb19dd8f81f47e06d04a18e818924f03fe43807b6243c1ac1a41b01a8bc87a8fed6a076ea192410650fa875805d6190a81070281ac80ca652804052207307a1246381ae310c97f8ca8ce19c47c93a8a3b43f85b44200cb94380596ae2fb53f5bd3a70761216d694f8c32a18a010a86528041ef2a3b52c1d965219041a1d6a10a81075210804006b07257e4fa0fc6691ea10fc18c06990a97d883304e2076210804eaceedb844143ee18a015aa3f65365b437e6a81c4d08254b8a2cc3404f706806f0f96661e77b062d1a35355b337d3b96bf0cb8428055e8c996a1a99a84f4a64b247c3327b7630b8fed4a043ee18e01965ed4b0490feba78044ba1ea50e8100ba870054983fae1e01ba8e96b06e1bb52c10a864380404eb7018c3b58e86ede919d91c55f51ec32e50a01b9fed4a05694e70be41d8c86013246752e252636e743a03fb29e015f95b74b7677288dba63290482b01b658c4241 0x403590c014a900ed6350729fb5ac172513a6e1081f03842a000bb75ca990681d96410904c9504281d96541905ae8e902db65944241ca6ed5b05ca994681002cc036594c1006532005cac18a7d9653090597590e81fed6539044941df2dfb5ac172a531a0529c32dd4a016b000fd64505d6e50e81127ca7fd6b0401d4c0810ca73080405b21b25a65aa06677e00da96005cd9ffcab49a5f43106206087a643a04036991c10614a74a34a12b1582e5a84183a7cc07400ba941051987902c1bec3f03a8ad01a9bfc6a91f0025884411bb3b29bf52c1eb9fd4b050bc5dc40a90ab2e975ca92a0545bb3eea281015f1680281d067172070ecfba6a0419418819005a673269cac03f2e4c16a166d6371351271331311a14d46ea6b147d2a707f060c150c76328050e829a58b546c130b8428c28450eca968043b2a1e010ab232a7f52c10654e86ed700077667358c4e4772a13ddad0451c50f5212f6e44de84c2a56ec064196bf6ea19641a86b43b0568c3a18ca010c8632805c005e82921ea54e8156d1fb3734a32a1004a1af41b83b21d60100c8752043a83fb1d601161785d41fc2c46ac063cd963219058940365914146a274076320805cf4036590c100db647051850b432990a010fe6b316a5ae00d965505dbc32194a010e865280418cc5712802ea194157a0741ecca9ed4b045fd1cf23ae9a81)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5d8c3d438d0944dd6e4c34efce22f3d001a8198c4dc18f5066061c019c1ac9a83e3654c8641060bc294036d95c10053213044fd3dc98432a1c2013f80e07ee00ca872054fc1946941878009642304d8018e973200db947052dd4ace957fc6ac03f6d14113e7261220ea0ec2848c4908770732db5420905594fec4b56bea3b55281b9ed54a04ecc3aa18a01222a86b54b0432190a0100186e0096541041c440700af5ac12f3b8008e54cd923317977e35c53d72933b008654306e57f52c112d0ac018bd8c402ea50c17234fd6dcc418e044183b494bdc07907b76b1a06351818211f5cafd96a0537750ca6438044953504dc3b18f439075832a19201536008654105c84062962a0fd6fe4f858491cb1707407676617b6346196304a46818bb301836354a8b08721080418b0062901e18e6a2e50e810dbf94caea3552c12ad34c018996063965fd4b0431a1ca8f96b0509848002832a0ca012cca150681017fc3cd88100b47224ee341a81b1cf05c5899be03e9bd0c47a062c42a5d4a01060ae614c86414fe241b58b802a1c8814a5375cafd98a050f032a10e010ca853806a2e55281dba8549052e1ca15068172b5005f66ea4e400fd945043bdbdc03590c8178181cc05957fbb2ff66c100feca2057e02a594a0177273a1079c0006543004decebcd003857b818a3fed321904cd52ec2a590e01 0x10a864280401a2063b4192c7a56771b15b95bd063fddadeb5de5d94aacaa432e5520112cfd96219044ed6cc4f1ef5ae44f5694ccd1b469c5fd8841d509c522d2a51e11bcecfd98a0721b552c10ec86280406a917c77f5b30639c19266711ab7a7127063e5dcc4dc4e51a45ec573f1385a17bd065e82a59520113c0662a47f112f6b81a206558017a5a70ad33113657f3a9064c8a9de7e353911eeddf4035508c166e00ed544041fc69daac7d8dd4c944cde8c4d448d1945dc01772a40ca8728054d4eb48853f418b76879568c2a4cb44c95ece9c329d4e013a4122060c01bcb00ecb93051e47075320805fb44f0aa1a986a55dba84190403fae54107d424328410a07fa504241009ec6f418a949edc1f8288a844bc2e19a7b953a06a2e54e8167f077005ad3c819237767626f61261340b5d9654090449df90c85502c10b2178fed41090658b506c101abc49c4bdf8110619c2d4036195c1d853219055c41dcbec4815a4dcd55632710f17ff1de0aefd9654904c086f9ce83f84802b17a0fd05ac3d030f6009bc67ab0681e006d675009b900ee7381340fc13c0086322048dc1b04d6ea350ec113301a9c4f818370ad283fd5ac1c4bd43e958cdb54a49ac032a1d017a60ea7f83018a877e760076420807655082413803550cc156f06f061d96f54b059b003f6e5411b633512c1b30f312d) (cond (Nat.blt j 12) 0x112412e2c03af754a61b044bc4c006f41e66e71dc8c3947f4183c2e9231061d0197a1ed7e7737063d5bac18af13513007d0a45402595141fed6549044b41f03fc8d04b03a46129060b4989fa5caa5068112a00d94130729bb52c107a01bb5bb87817b418217e37a9066066f97dd7d5ad46842adf36d0bf1c3cc617c22c5ab0a85e54054ad12b11bf5b95b847dc3ec1974060d83fb2a2010e42e21241ac060a05fc8f5f904b04984ae593546c11bd01ba831795e25f011f817d1c36a064a019676b21ec060f419f10631e87fe066ecba81908c01e02ec0061a8186817023a6f96ef0e301ba17a020ee7fc066e4184a0c3f4dc819b30f96f8176061a4f9006e765fec19b806025ef57c418a32e77f936d263116fc5d82a590a010fb066c51c83dc5d14a8506194eda9f258e816ef1f90f301b91ee97b818a02e47f636a26058d91d1780bd1418630a83208048d10fc18a76ed1f70f1fd9651907f65442410619006e01b37b65ea48d80187c2e0060ac96ee7b47f236623c7f4066c59965321905a9d79dde5dec3c11fc3d03f47f95f41ebb5bd52c119aa87c84948e0032e9c01a7cb86a0432e1ca01b86d54b048acb064fc7432258b0a01aa418752b97eb339060921ee50e816e600dcb870721f552c133c0e42db803b21ca01226064e9fbc29c84201a7ec86a050adca19468121892a1b256c1 (cond (Nat.blt j 13) 0x403f2a1012ac2280fc8718047942921e98c6811e722ca6cb43a04076d76c23f06181ec0196e76076477c7b80649819280a067c13e26676196a52c12750cb86580419f3067c418b306599c3602a800a9656042a550e0100d95410419c18b45ca98a1d7858d5ca4ad003b5514117213e6c6b46bc6c4737036a2642b0a5b943a046b45cc29d4ca011a5079ca7ed5b043f29ca0101d8058c18ae7397711fd36b0875328046ae5d750ec11a82e501cfc18a123173e060c8e27d79ea84c0f76e2680679d03f42387a206581cd818fa007532405d6a50e817b02ad061e0616a0711742e4067fed6409040365cd4118f6fa1fb5bd0ec12003658c4101cdff6590641060527641a04a6f5321640b0765bd0ec10a96328040061cdcc9cc4891177d12385a943a05d808e819b900853260418b02290608c0365d041726063a81898f9d1633386326306f44ec4fb5fd92c1085210804f98f81e809f418682c406113afd9610904cf5d4a586c17a0007f1db4192b6fd161fed610904036584c146d752d61b051e32bb5d681060943294ca01ba5d43b04072112416b28aa007227207217310f322b061a8bdc18a21fb7f56f56f9558c419b21233c2a594e0132a532641b054c9902c1532610b0421d50e01dba61090470ca752804312f3ae5fe163975d64b049fc01eb73c063e9bc018b4237fd9640907fb590641 0x100ab1ec5fa4197506e66f341a6a4f70649890c9d58ccc9ced419220fc87580489c1a402aa1cb069a01edeac3ac1b019f01a45b17af00a9650041834060c0c917f98c1e7c3063c8184182a4b475a632a0498c07f8066d819707a606083729d9241ca7d43b041f93a829c07b12a4141a62063f819819ea7f5066cde95ea4196d77377147526d060bdbbd840c86502c10e507d75a932a041f8182300d9633059076063a879807ad06206799ef4676f1018fa2691bd060aceddbac21d486012d485902c101ea82f994c842411340aa133009edd7ec066a9df1e81ee019640bc2c43b21ea23c1e50b816622f068bc1929063c4680790e90df8bd8f2e61340bd532d41b0491bf1e70638c187fba7d53b0407a5278068d019be1727e90669dde5df419610c8753804021d4d0120dfcde4192417b2f16e15eb295ecb84025900c1532940b04025504c10b50a31bc0a112c1e2965d41b042bc6fc6dc1877062ec498077d77e27127e1a04c19b7772776064e818eb31288321d4a0100875240421d482013773711732e95e3fecb949057d0025904c10ae2356ee9b50ec11a82fe320526410a0478018b312346fba7d43b0658f506c1061b5ca98c68101ebc999dcc18e04792019ac6790619c4dd995dade8c192f50df49c4af48bc02594d412ba5ec6602a82e036e062ec9f078478cea0e803f2a5a01))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x5d4a506c1675001894b81ab706d42c7401d9480132900752130419756b006ab419601dbe0600b763406df250e815f6ec9fd4b043cc3b25960167201fd4310567b16f17a18abc07f44ee4ec17900b8731042dcc42012ac00db83407721cc64116a01ffcd0603ff402a1d46010619818bc514801aa9063c8196922a0e91287662cc805c8953052e0f42924e6527631a0402e9cc41fd9631904018c40c10e90a7310804c9904281578fd94109040060f95903b2dd6014bd52b243843b1794186b01fd1ed038438838c07f37e350fcc2a1d5201069cc2a1d4e0106a802a1d4a017bc060e06064881a2922547e4a00ac6f46f27b67fe00a542404294c820146c1380a52108056af21f592c12761610e23fe0e3061880064adfadeecc3eb063f43fdbedb8d4fc9e87384988811e41ab67f9279135c87d94b0437f47b64ba3f2065a429d50e015a74a50bf27313e01fa0192824fa018fa6e02774767f60fc6f82cfb82a150e01b85d94b0403661141060cda9db951bc7acd844801ab0273061ec7e94e4cfc32e1d6010cb8538051fd38c79829d50a01163a7cb85a055fcbd42dc7bc006489f803d1bc0197c06091fc1ee1ed019e221ae14d09bc0365d141965d94b047cc1874061c91d8d90fa01a2c063a038c193f42247847257c0feb7580418310b3160ba7d94b047abfa5842410639c3c329fa5ac1 0x5aa08e4998b921ee54e8122e2e2062d4506cb019e11f11f4181c91fec954905c81dd21f254e8134bbc7e8b6a7300061d018a4062b96061c039529019ef1b8332576574062c83b2e1e0106ca019bd1ed00ea874050067bc68c3e4afda888cc6c6597592c11ee2bd0fc963804aec03fb25c1fe9654904887c963a0753a58e8176a2e6107c7b23f5ac167d0c86538040065a479479c416a1bb52c13e1001967561347b078c795ca190681dc86549059842e194e0100187d14606a842a55ddcf4c8430b41a77a312247947b0a85328042a85d14b9b88ab4ab800086530049cc3fc4b51e000a5571067b8bfd4fcbf40060f82915c02bd1b81f89066e5e00a8754041839068e41bdc0a85218046060b8f536407854e0bdb21f50ec100dcb85043b2e160153f85b632a04bd80581f55a42a119c1dc01d94c0106bd419b1583aa1d60100a87520418300629018ac06bbc1a3036607857857400a5324055e5bb43fd4dc96ab2f15e70a763280696d8ca81a5b862a04806c00b8750059ac47a7b65d43b054a83b2d960100187c00cb943041827cb9fd4b0542051c0521727cb7fd4b052b8ec96a069fb25a810eb8758043fa9d601638eafcb8a04006089406d8c1801cd0c8197d008753604188184595d854e418716297fd067533543746004310104d989ad4983f0187a62417a1a56222ba0002e5d401279) (cond (Nat.blt j 17) 0x40063c1c1314f0068ed6e91a8193e1260679089018202c026194411f0065b53d4698032195012fc1751287a223786b943a044a8dcd7c58acdec70c85328049b578832e14a0108fac18b10f83201f50018ea852941b0614a586c10f21be0f16a61b32fd013461064d4ba87a44946c95e401274e6068c56c120fc5e806dc47e8c8c9dce88bd08ec1a33066c0f808f44f4dd0fa0dd99a8c88183e001a2506485100fecb5043e819b82a87b65e606dbc036610411241f77b10629403f611412ee2a73a03e42f0a7cb43a0419ab064fceecdbccdc52364ab76d6e33673763653bf3bc3e1ecafd8b05d6a18a810eca7580405bf36d3b7773064ecbe92f41a2887cb43a041b673be3665fa3bc3ba0c8cc3b21960163f5e1060cc1a282f7001aa84ba00cb860061b2d0e8100ba867042a18ca014ae33647e37d3ae3f40018f1062d43ac19a92797a75b70f64b5068807a41a65063d418eb062fc18a10670685b906d89206df81d0690e356ec0194c8c13781714bc6b43fe3703fc7a2061d8fa8bf8ed0ec8da4ec03a994a0164cdc8424a7b643a041e01e42b2a3b25a813a000feba407abf2da81eb6fd4b05ab03ad94a01001b31067987e41ddca18c6810a51f787c943a040062a4187937c181b7217896d643a041b731e30be5aa067062c9a1bc7b80e94a8067cd6c018e86a0061d019f51a90ff33c2e5 (cond (Nat.blt j 18) 0x4b8cca5042812e1004e01b11a82a148201527310a040424064c81931172069f8e5370e0167637265061854c41a7c63945ca402ea54c1681f01a62060c1ea9ff818f256847e3223294a185b943a041af30668c1937064d518c02a5d4011f306ce81bbb2af42e1d2a96b366148641060c402a14881062361068b32ffa62811e7e96fd4b0489f2ba5968100cb8d3270ca8528056c4aa6a1ae52c12aa528641a04d8003f7064944e98a84381c05948e0d986ccf808d0ec9df818e64722f62fd47506ba019784381e906ec5091088021949013ff0086320050ecc840064f4fd0b13762300a76340419f42e47f206eac5848d01aee06b8819ea065f93f13e8aa4fe8eb802590c413e7433201a6c6253bb1b606ed1fb418e10693334213e30d3dd1ed1fd0b8fedeacdd50b4ff72bfae2813fe46306001ecd3f518d0fc32a1960163a3a03fc3a23fa4e60cb652804fccdc6d97b4ec1cafeb6a040065d8eb04b8fc97e88b0a841ba3060a04e53e01a6362016f2b63fa3be3e64782b52a600193312d5f922b0609c4e13dc1a625ff4c80c19754f32a03ab2a83b30648cacc1a640a3c86d43b04ad10fcaa53b80063d41844d93d41a605bf46f18032e1881065884a819e822806090c885edea0a948f481f54fa064884c44b97e18c8e0a3275b85d43b04908fcc18b91203281fd0018f2254a18c6811e00f7 0x11ad2321af631985320904ebc6c83fc9dae17b52c1c86ed4b041a62a7eb86a043e2196e52c101188196f1b056f06ae869472b828e06bb81ca006aac1aad06fd02ec1aa12a3061fddd5d8d8e5f95dc57b4df5fa41931177061cd2f0af0580e912f82dd90e013b53a67f63a900cb870052a5c872a04ac86832e3b5ac1237a7b865a045ec689d98043c102d46a95a41ab44b77e3098cc043b0b40d2d8706b9c1c791a956806acdec1ba05c04e4bd1f898a81aa617e66a066d9388406ad50915b95c08959b05e46958e8f395066ca4cb506c10fc3c0141aa217c668068c1580fd04940101aa106b901bea279061d46995941ab066d0053215046ecac42067894f92b81a3401cec18a17ab1e36e50bd2a9010d42b89d818721a356206ab59a81b0189ce852e80d2c1ea9ef14ca506c162b2e84bd06c951d404331a15600c1bf1171274061c01aab6680607382e606a1763394b106c901a384743644bc060a19b1d898815889f8dd0ddf594c82414784a801e0aa17417f53e06aa4183e06aad991b564398a024ba2b84a04ac6623374af06facafccf419645c18fc43e002a45f94f41aa83589d2dc19ab757fc1aaa6958c19c5cd8fc1be84710feca58041b2006d943b92b58b15912a9e9003658d411f86bb63f16c178b87d43b0419a41c3bc485b932a0764c84241010a90e45ad99e96e4ca81))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1273068854e55e4f8eea3652c1067c019e2a65b94b069d6d0ec14b20719d94a106c14b90019b93aa6d5f01af206ea81a26071a4eec1c2f1f6141a4e9c18fe26e0cb8628043b2e1a01067e0becd8419fa1f14b8a85b94b0418ad7393bc4af1bf5313e34e9017068c0bd93f43072a450094103040066cce915e01af94bc5230678819b8ba8d96b0404c1a2c2f213756e26757606bdc18a80629862cd1018fe063f16b1972e52814770ec653804f01056b068a4bbcdb418bd57306bd14cae46c1140066e44a4036e19415641c32d94e01001a7487b543a061ed94e81622db5f94b06d97652c1652b91b061f2d4e81066b91a803721941ecfdb6a07197652c143a00ac818ae1bf57e06ba46d03a9d0708c1afd06af01aba58b9d04f81bb2e46a20c7081bb05a62e32ad43a3cee41aeb4e71f50792eb12900ac418ad701afc06aed51be57d06ba06ccb983a4f4f71ba6a108b8c1ab9070886d48e98e47d0ee0ba84a09fc1e01a6d4e62e2380086d08e5fb0ee005a3a75b94b04edc1d504201011ac6e55e01ae31ae40b84390a4f20d3069b018663a43a64601b567c07094193a4785c1bfd2e57f22be06ad01ab62ac081baa5a02bd2a747624ecd0b448c7011a86e15dc1ae21ad3cb8038c94f100cb872051069a818643a23a443e541bfb064e0b8dfc06cd9e8af019e406ac01af52aa0629802a1d441 0x1067e19982bd7c81b7306af019327787761714f45ea0c8643805382a1b652c11250eda8780419fd875a92b058528002a97ac1b61621167065d5dcc0067d0af42a41c385ea06d817b01b6d06ad8192c00dc963056068cc7875b94b059f01ca3524385068d81a28067da997252c15fda7c643a0565f6065c19b1db82812f45893f85c02918c978babf71a814f0001a2047f0a306ac019265e606d9c1a2e87b643a05776f06bc4558600dca85054b721b652c1163ecfdb8a04b065a01a7407a001f97841b6206aac19214f7ca8d96b051e97e91ac19f2067b9463400dba450403b29901063a92cd2d4066f07a06a9c18fd6335b33eb143f53bc1d2996e4ec1068a8196676606ba197290e81dbaf94b052bc1d400d2eb6dbe52c1064f81a6a0700019611ca069ac0063c0d07306a8018f65e2067b86d94b04f16d06c4fe758643a056a03d16b81c7ba7cb65a043aa10e014ec067c0d0d2cd6a0193c3e016e9b652c1069940067a81b56c01b31069e818f046946adca9109050e994aa46c1ca6d94b043b2996010019e606fdce06cc818e50cb843804ed819c1bb606e9076ea07527a062f019a8062e8032e1901381a2532806f857f47061f76e104241db8f94b0419e5062cd1f834614f5ca8d94b052fd38018700e647b7418400678018bf06206ec41b7f0ed8438041bc1a2000db8470418af3af) (cond (Nat.blt j 22) 0x124193f06bf50e98c41ba7070fc6669667141bba12d5330618c19b13f856f7f10b70d7a54d15a14d6ea19524162a1f30199c1a7757f4eb6635b4db86549047d81bcf84076f52d5655616616254e90018e406180bbc19a63ef2e806ed5db94b15915818a18914dc03fb2901001aa2666073cc18e27680e906cb184f600db94504193700db943058a81bab06b801bf206a90789390183c060b019a21be2e406ec5da994e506c15275ab631940b047314f86c18881a53994c43aa1ca01069946dfabf65a810600ea7218051ae9f194a810669b19750ec1014f001d48481067f4ab02a1c86016fc87b932a0400bb06bf8a06ad14d068d94a506c1162537067e40062c81c685fa06dc01c2806fe16c1890182e065d01a600ed3bd73c2b606e8c00b80719d7e41b6f0709c19350d6bc1a3f5a6a7b843a04192c6a8001a344250658c2d81c655f706db57e41b7a06b8c193906f2ea0c1d28064ac192918284ce07c09c02e9291ba58941a390690c764380419a26285f47a24bc4bd06c912f9f5c00b45f706de01af70708c1b2552b37a5a20a01651af06fd432a18e0117b5ac632941b0558c8e50f40068a81a81c6007706dec2c41abe064d01c200748c1ceb064a01926067c819247b607c063d018f22419fa668215896a97a84cd0883065f18a93d97b044e3144a460688a1d6a4ec1741cba52d001a28 0x15fd5b606b060e03f8006bbdabc4d99b4192f7b506de42954c19d558c1bc19a5065a41b2f7b936a207f4032e980106d801b2c65a943a04187b081ecf001abc133072881c70064b1ed83b61960100dc867059a06d158d9b15d87ac2067d81c89c55a44bc006ba419297b3069065fd48daed49807b26a812f06dc81f81b28dba653904507556006366987a652a04fd807e775a942a049061c8012a66d5a706d069a43a1c860132f87a632a041ab500dba85043d121ef0049996a50a81061b019e20df816881a642f376665a932a0402bd52a52b67252c0a5015c848818fb7a106d941c53f19854bc1825064d59941be606bec1c71070dcc997b419bdcb9fe4b054a83fb1ca015b1063dc19695f9639ca9e43b051ec3298ca0143032406aad9c548d58d4980321c8812fa6387b887a932a041be62ea77f57952e063001ab40fb06ca119419018f477a06cf819f006a52806350196a064b81caa63c06bd0c0bf00ba755056d01a6b07491229edc0194c98106032d53a576701a38603066d1ce0b9e9ee4ca81015d01a34068d83dc1b3a066071999c19b81aa0105e46fdd5f0b86d43b046e569c1e1cc419af0cb932804b8c006ab59b41a31069959c4d0658c3d13d59a53dd3c58bd8b54e4032995015370ca521805cb419ab13a2e0001aaa0f1ba7d96b041a6166d5aa063a5dbc1b337d3f419237a9)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1067a419b71a42029e9d6e4ec117962f26106b98d17a13876a6f20d0d11cc18a60ed06af9cb03b0032a1c016255b966d6af1f60e71ec005a18e58cc3a994e01654b91b05ab9aa96f55b9b983d4192806bc83ba9f194e8116f005bc1cbe072b10067a05f5e06791ae996b2070cc1b6806bd81af26a6287150b85885909cc3a57dc5a5aa85d21e994e8100dba6505952a46c16bf064941af55b116a704f05ac0077d150043103041aed158bc5a9ab43a1d4e01072a8a067885dc1da3066a819bc066f819e06b4077e41b76067b01c3346730187a073d81a360e1736653a91b057e4706cfda876e9906414b8007066fc5d01da0066a419bb06784599ac5006dcc19e90678ca75a643a05c8849c3e03aa1960106bc41b3b6b77770b5a65d94b042bc1d90420156967767d0600b5063ee192a46c1001abe285801cef6a106fdc1b6d0678c1caf06cac19bd06bfc2e190e014b2192b85066d0bdc43732fa064b8dc92fc5901b2072e1630e75328041ae175a843a043fc013c072ac19b963372d06b8c298013b072a98a4306b898c80104e81b674a406df419337b9081c790a2063fd59c2a407b80cb863804db0197f7bb0649d5941c224f1004dc1b644a167a06fec1b7a0a0065a81930068b1fc1ed82995914c59d81fdd071e01abe06af01aba062b966b0302070845d14ed5e81ae4067e1112443f 0x1075c41da31b606f8c1a39074959892a418a906a9c18f35e3067f41fc490547a6af138667001e3e1b507591bd81c6c074901fc1b01d9c8018018343c183667a381b6227c2c5066a839c78c19a40e9071fc197a065e00150408156d72d72b072d17841b3ddc865190419fa0ec8638044804d1aad98c006ca81d6007b1b10726fc70b060c9bc81c68281b3e2781c4981e61076ed8b81d20073b8280036a19c10c5f01975065cc41769948641006b81ba76743d1b401ad06e98a72246c5aa66d6e601c958956f9c85b9cc5f1001b38078ec1db56281ab06ee13d5bb01ba40b941080418e10e20f10cb8708042e58c401a86eb071b01d235ac1c5d0794501ba81c6b073f01b7a2e10e87508045759410a040078b41b3d071b81bf54e5067cdb1a46e7071a01bb10689c1b7d6694a20bf065a419676fd6f90c1b31116957a5afd69cca83deea19064101bfd8a41af3065a4006cb95f85b97940078a4906a5cb7ff0763108041801d2e17f06eb01a2206de01cee073e98ac8842a1942012b8677659410a05ff81962065811edbd9bd01b2662e103fc98372190641dc8631904c8498c0db863190432612ff001af60d90621780749dae41c2f6bb070f01ba5067ed39c8a50f8590ee89801b236244762fedb864190401765db841801e2607495adc1c2d06e8c19f96b906dbc1ce5076c019ef067b419eb) (cond (Nat.blt j 26) 0x41e39069d81c205260dda17be1ea5528106cec18e5066a40541c3c069d01bfe076901db61e9075e1ca81ca006fd81a6c074e01a6606dd87069881a3e063902b856750c19a656e86b954a055ac2c46c12a9b841a2f6795f55730649529404c1c3a141a600638831e7075d9ca01c7e068f02b01a7276073e4b706dc019a206ae120739c01950581001b3e13a06dc81a6c069c07941bf2069a01a627223c5dc4e15a9c8019a206681cfaa32e5281629064001b3c074d84e01b703c1c3606ca01d7e076f59881a68069a81d721e306fc01a66141e610a200654260431c1ab77bf7737e30638dcedce571a906dac1b6308b301884d589dbf401e106fb81a64074c19b58e52d1295ae92d59c858c0070c4c070cc1b25075ec1dba63f0699c7801d6f721071ddc8c1ca406fb41a63074bc1a3d6374a66ae1ac06dac1d2106d9c1b6366c4a46b75371a756306385ae4d9d9c55ac006db0b070c81a6a06fd01a66075e81dac1bf075b9c801c767220728c1bec069881d2e068f026364a56ad1ab06da81d2006d981b6266b0696b6536062c82a15881a266b85ec670063f15a91f0006cdc1d311be072a802590441132241c30069901a66071b81d6c06fa81a60070d002e61181067bc02e5518106680197e7bc009542105ccdcc40259484106d881b3a384dca865906a1b552c15c4a97f1bc80070a41a3d (cond (Nat.blt j 27) 0x47c01c3d06acc1c29076951076bc1caf071f41c69070cdbf1af13bdcd568d006aa41aa506dc41aa3060d41bbb1f11bf3e8069fc71ea00cb8740518cd903e07b01c2e068f1f981a76b76d94b04efcda8da5db2d0e81a5cb43a041c2926eecfdb7a04006ddc8a81d790759c1c3706ab4b6f6281a7f060843b61d601069f01b6a7c1c22071d93a118c1de2076a1ad41ca806fb01aa67207fa06dca96e10e8175b843a04d881bf63b800dcb77041a31068cf1d7652c10f40ec75280761be52c1ecfd87a0405c8841bfa071b93810ec1c2e06a91bb419ec764073941c64075c01c720628018a227f33d073f45c0e9cea01af606bd139cbd4eed8a1be13cc1b6a001be355606fc48801bf9075bdd841cb70ea752804b36900ea754041df41c1c6f6ec061fdaf4cddbdfabf662811342bd5a6774069a0196206ae019e24213594a502c1063fdda43a948201a5b832a05884183d00ecb84040387e1ce43a9d420107a883a9d5201076cc1be70708c1a79072b4b881a731603600ea7538041d64069b81a6a069a29dae52c10b916073321a8062221a32760b106dfdbb7abf6e28116d2b317fa7c843a05da41be77ad5f973feafdc8a0419a877e65b910a0459c006eb92c46b0abc0329d4816325f700206de87b41bfa069c1ca8994c985f40081bbd1ec075a5da43f41b3d007adcb81c76072bd7071f01c3e 0x1069e9db81c7e7fc71ba0e9cabc0070801ac1b0516b073cc1ba95f156885b942a05ca01c2c070b95976e1902416f206ecc7b81d31779067fdbe402a195014723b1001a41bf80676ee7c1bfb06ff0199a06806a076f41db5066f42e1c860160036a51c106e8c1b7f07ad01cff063edcb0e773077ac19ff0638c187f062e418770648d89c1a7306ebd2d3fb58ca4106ea01b76060c1d9b2e3b52c1074af2e3b56c12ac07af54c57a1d9c02ea1041067dc02ea14c1139076e01c6806ff0e842e194a0100a8750041b347261392e846807880f2e90b8521804d53a942a07661482412e7072f432948201a5b942a040070a0f6576ca06dd81ea7063b9bfc192e2ed5b006dc01ea507699fb01bf606ee03b2d0e01062ec5fdad9cf29ee18e8100cb94104bac19fd963d42b041b7e066d0032e194106d941cfb6f606794f84cde9ed94e813e13a2d9653290418e907532180400748c63ff42873d06fb401c1ea3008078d40241e260090789c0241e28009078ac0241b6a00807bb80201bb90a972180401c1d2f006074c00141d31004074c800c1d3900207af0006eb88d41daa076901c62075c81ab806b070983b69d60106906f8450758c594036e9d4122000dca77041cb16fe49af81aa706dcc1aa5060a45c76d94b041c30070b9cd0182406fd81b7a0638903e23c1a3e120001aad230075fc1d6d)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1008643604218c860100a9644058d81ba4009643306086502c123806080182c081af406f8018786b876b002b4196b07a7bd064f432a08601071c2ea350ac1002a9cc45b8183c28193a7686f67fa06bc01dc00aa0a973077207885dc41cb1064ec19615221c1b7d20a060ec96f57f906bbc1d80070ec1ec2942ac2a42a1cbc1e20770072c002a5d4810799c1abd401f2a07800532120401d50d011a0178064dcc064ec193d4fe00c763405dac1b78009632505886502c11ddac3060d21f298e816ed7f106b9c1b80070d5c9c2858981ca80c8751805af9d69886816beba6d42b05ff41ae306ebc18676a773a01c8c18266bb6bc7f2c7eba6a041a0186506b84007b06f07c8c1ee907cb41bb806ea81870062809cc991ae839d48601070f418236b8226001ec1d6c06b07906ab89481ebb079c1cfc607c841ee706aa01f2b06ed819be06ea11a0187a6bb06d99ea1fa18c98809c49881c700729a1aa55281863a92b0594ea4ac106f8c5d43a194e01074f0ae4007607407307ad81e6b73a341cfb06ec614e50ac1065a11905c88081d3a06ef018a856d7301a3070d80075941d01c81c5be01eb4079a5ce01cf906ebc19674a30098641057c419fe15e807d5be41c346ac06480182e72e00953250594e50ac106d89486502c1137075d9cfc19617f73a86e97bf2b0681ab3001b1bcc1df2063a81a22 0x41a6f06f97fb2992410ca952804c901e6b7e60a32fb7e1077e1bf6d9750ac1062c01c20001cbd0f00ee1c19a37b4075d41c2b0678d9941c25fec654904183200eca65041e3d7e219ef47c81d632d8ea54a8106ef81f81df3c65d42b05972d0a8106fe9ce80076ec2f03a42e82fc3a03a82841f7207dc01f3606bbc1f7a070941c23068b41bf74b70638c18bd06ed41e3b7f71f66a12e0072fc1cab064cc1975135070b5ca9eb81c35141835072076bcac43b618e01073d01870072987b4bf021fb26e0b70722f22ed2f72fb00398a981bad075fc1a29001db80e60b70bc0e5078f1eb1d0c1f33070892d018e07f41f367e2bd072a01930070a9c9d98e1e990a81060d4ab5cfc186d002d439438c3911481e3a7aa075a81c200c1d3a061b18ea50a8115cf4f001c730b80b50e30e20e07670b40b30e1075a01bfe3d0008764104031d9101078d9e981ce6601e7e0787a7582bc1b52c150c8721805ce4b77b072847b877a02672e1060ec506c8c197b0aa46e1750ac17ec074ea086542c136967506e9c1875ba8d95b059dd9d81b2e0c1da25f8002f01c6d0ac0ba77c2bd6a27ac2097ba7a6673674667061cd9d81c23076857dc861502810cc06fa800b80af0aa07cc8906fec18f5063a59c5f9c00b7071a81bf467f7797a97b77a3ba8ed6b04a772a8b942a05af800a60b60719c1c680a773a0b4) (cond (Nat.blt j 31) 0x122c25fe04894818ea10a81522076a214e58ac11fa3600d7f94e190a817712f4061f15e4ce81afa004b81fe4071cf65884241075c00072f84ac4b84b01fac0679c1ab9077cc9068074cc2941eeb07a8c3941db3067841c697f2068848ac5073bc7bdcfc8f102760fc0ba4fd100194c9c10bd074f01d3a06391bb15942a150a010e0065bd1c979d4cc0072f16f4182532c062d19b5ba80073dc1ca9072f04a849c4a01e7f14183f079e419bd7ee076bc1c65067f4188037251c1070f19f81c3e063074b819b67e476215ab01bfa0095327055802e41d37062d41e2e07394a22c0f60b81efa65c42b04b84cadc741c36776001cb6073cc49849048c1801d2b07d07b8c2f5d076ac19b967b7ea070ec6071b41fa4077ac19bf06ac44066cdf840258c8c14819e487ca93a041ce118c200072cc4841cb012275a0c1c6a076a01d2807a07b801e780ba07998ab09ec7900372a1c10c41800f60fe0f1064e01934060b9ef1ae01ce26ac001de5067d4806aac00fe0fd0600b6066d15d51b53b5ce81a7a062c1ca0ad418beb87d42b041c2d003ec3f43e81cae0f4070e03ad4b02a53b02b432a59601074ac18b7194d01cbd069cc18b3060a432a146014b685b941a0400f70f9072a90066b1ef41d7e070d16aca2fd1032a50e0157b2bf66c1075b18e5f9818647eb001ca70f400a964607fb2a5241 (cond (Nat.blt j 32) 0x4183e060d018e5b65ed4b04186077042200590186a360067f4183e060ed4d81879062b5dbcff0016116416707ecc19fa060ac1a3a0e1074a0183422e76e0f70639018e21357a475c863a0401381391631617e9162165216841b7053b072801fb10619c1864063c81d747e1072b01e2acb7ed4b041d7700ba76704183207e9c1c72ba7fd4b0420748ddac8a5df43c819f7130004f84d44fc4f5f94457d06db14dc1c7c07eb418630618018ee073f81d627bd072a01fbf067e81aec078983e018f209dc81834069067d819407e413c13413e1600f70d4d81c7b07eb019f3060901a3323d7bc0729c1e2526e2a8061895f01fa4071bd0b9d9cfc81b6b060fc18eb075bc18715818e94340f075a863a044b4013c073bc1e06072ad9a0362a076941d7f06aadbf7f6594241004f04e840728c3cc1fbe07df01f31060801ff20729c1da5d952109041a26238081cfc26963359db01ca0075071f98f4cf018e46a76fa004dc4bc4e01ca1065b41ca57f51a507e981c25069f4013812e137139501dfe301fe107efc1fa506da01b3e07fa41c74071981932265101ea6074b81cfa00eca84055fc19a142f071ec1ccbfc19350758c18bf00eca66041cf47723682bc36a12533b0e0001ce613413312613612c0739c1fb4067bc907e881c7100d9545041dfa074e82b01ef2075b83b098ccac1e5daa10e81 0x127e061b4282f079c81b3e4bc1e9281a2c4a47e843f061c43781b26523072f05df21f50ac1064847c14a8017f1aa1a9073981ce406688d80bf94a47bc1c6e065b01aeaa7cb42a0401a91a7404841eaf0a0ac1e6e0653218041a3f069e41bb50738cfa819ad3a40103069c5d41d7800ba8630440649418f74b50ea8718053c81ae0875b93b041b670068c91a1345fc80a0941e6806cd03ec1ea917107481f8e5976d2c1965d42b041cbc072d81cb007fb500628c1a3616a4ee52c4a2002285f128000c1ff700317d2f600317b07380014192d00516f066e00105a85d8be000c5d419fa006073f40141d2e004074ec00c1d2200edba004016717216f17117312a181dae074b81cfc073c1288cb019f45af56906490a841b2c072a01fb7072b8bad094183707ef43b2d0a01072841fbe0c1b3713b4fd4fe08488580da81a274e84bf005c05945bc5b44074b16b41fb5072801d621284a0567072b01cfa06488ba61ee50a814e836c27e7ec072dc1e352b8074dc183f13c233061a81affa8ecb6a051c9fbc01611627f216c16e16a1254419ef066aee9f592c15a9563ba7db4b05fa01caf07fc01fb006ddc1ca7072841cb307fe01c7b241838061a81fb807ed81e31fed2109041d7e067f8186d24ff4182f061a8183a2b0963ed2b041d79075ac18f7063d46060bdf8c4063ec31380f013766c6e6136))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x4022b07580022a075840229075900228075940227075980226075b40225075b80224075bc0223075c000a90629000a8063e800a7060cc00a6063d00076b43b698e01007b8fc801ed3e3001f8e8c007d062ec007e0ed642804007c774007d8da801f60a832180401f4062e001f31e1001f93d00076f9cf80075738001d0ac00075b43980076e9d88007af403e61141001ebb5b7001a8036d9141001b403e59141001ac1825001a9d88006b5e7006f91d0006913c001a02f001bf07ac06cc1981806f86d01a81906f41efe076c0e401fff07ed018a324286d073f01cfa073e01b22073a96b019b60679019e8072a298ee4ac107cbccc53b4ee8953387b954a043b298e01863b92b0594ee4ac1074943c8ef81e7f865d94b04fb0ec018b300dca650418ff27b075b41838369071ec197906bdcf006dc1da40611b368189c1b518807fdc1fac061ec1da80a08c1e70167062e5cb068c19e8072981b30073b01cfe079f01aac06d981b6000ecb64043b2d8e013b963b952a045941eba06a96996d0ac1062b49d819418333644b60e852b0738807181ae1b2686c01d2f07bc41dbf065adfc92981ced07ff81a65a7c943a04187506dd85ed4f41ce053c006c1a1ac1ae5d22818700819b506cb41ceb17807ff01aa30698c1874011646ac6bc6b57481eee17d0768091c2a194601659321a041b7026d4a1 0x43002f418029282fc0a5d02d82f04b42801eef69c4a947c0019bf4e912decfd86a0400a5c42cc2933182e9d07be01943c01d4391e00ec86604d956e41bad128072ac02e549417b74e5061079d82f4037299c107e953cc00a5b42bc292f00b9325042d5807bcc1803ac1c002a18d810e80e3542d61b2e52814710a707cb41ea0f2d0a81002c43d828350e1062d530a5a02a81e42c97068ac38c2f82dc1a291c2bc1e03c81ee31210c294cac2e4cecafd6b041da0066b595c2d41f7e00193100fec720403fb29810e800fca75040382f83c0c07da44ac188182a079a4192d191b0013813d16c003d06d800f3263004dc4f8bd80134363004f01926004dd3d4013347d004b11ac00ec066a400eb069d0027a069ec027b069f8012d06aac012606ab8012d530004b91e8012b7fd004ac9d69ee55281004a69dae4ec10049ccf40126278264004949ddecc0276124266009d448c197b004804bc00ff963d52b0400f806cc000fc23e003da1f2d0a810099d8f210a81003e82c800f7a86b42b0400f7a63b42b0400f5a6b952a0400eb06cf4023d653842b0400ed963d21b04026106e88026006e94023f1bd008f87c4023d06e9800a0676003901fffb2e124100390e840062f87d000e1fd96329040062ec1c7a001e3fb2e4241008c818b80ea008c7f6484241008bc1d3c008b8488022d0f5008b01d3d) (cond (Nat.blt j 36) 0x400f407707cc81e03cc1d8296d0a6ac3b4180612b0a106e0ea7518044d84c42f8b5f006fecaf98b076e3e5ac1077dc3e81eb9875b91b0400a6983a029686c3bc1c81f2d07a1250aa0f90ee0f020707ab59143f9a06bdd64c1fc19f2081fbd53a52b52607bad3f01b54a800ee103f41af61d954c0ea0a59c29a50e7681c41f2c0791240b60f10f300d5421041f3f07600d9523041dbc06f812ac1e9fb400eb10307aa43a84b84c029a20e40b30ec4ac0f3066ecaf96b041a41efc13a076e819e70730710ef07ee0006c0fc07c9c1a81a7d1690bd0b0003a04b41a83a4206e069883e83b81a606800e706a0a4c8c9829600a5f8381307c941c83f41b03a03d8706e092cc4d94c91c819ea067e44dc19b54b50040e20a4fc297d0bf483981a41f240710fc1260a1801a81d1f95cde18f50ac1066cc1cb7caed86a0419e10038c1981f211280670e44c40c1a827e2734066c41cb5068e419e00120c20f10e20650a4b4c84293b0a5e42ece07c801b43e019c38d2b84c54b51b419e5067d04c819b04b0003c0293a0a5e02e8d0e106407bfc1b03dc2a41fee07ebc29a20e607ccc1a82f01db306ed41a7506f46c066bd2b419f30038100ef06ba0480283a0ec5b90a4e429770b93018c1efe06b0f60a82c706ae1fbc1e42dc1f3c10307eb838c3941f3206900d9525041daf06ecd1f81b5f8004fa (cond (Nat.blt j 37) 0x100506e3299750ac1004084d4015107490014a069c001060ca62180400c4c8014e06b940185c00181ac4d80185a00181b04f00181c495d3583880181b81b3700506d078f80101b01b2d00317f00306d0708c00d10e000316c00216a002301af3001a4a70735816f4eb0c282e101a632f917722b63d0bc069cbf6e192410045818da2c584580186e060fc1b2c3ea4fd001983559281888070dc286c1a36a34ae3e94fc078cc1ced1270cb95280400c1f21005701aee00406bbc00c1f6200207dbc00db12200212201955644d74316e06ba01b6e0b4078b04dc49c3d83a43a81ce6069a81f6a06ac838d2a1aec8d84ea9d710ec10fd06ab45a828622ec070b41a3600e2974cd685b41a20066d021614bd068901cb8069901a68060cc28be0e71350f712e0a0804a02ac3905a42a4049958b68506aa41ab51780e40e71210a7904904b41a241270b1065844e04e803b5494107da05a01bee062c83fa98e011661322e807ff42fe997b52c11ef068ad7c0034b5560e913b00ca86304321886010b313412512f06fa41f6107fe45883e8b919b00104d00142dc01c2979007203940182979006381c2100516e00416c0050ff0050ff00613600516700513a00413a0040ad00306edc00c1fbc0020a5b800a6bc29710f80f107b07a064284bc29240a506c919fc5064f803fb1d0106b00ca750072bf9d681 0x400830a2a00111162))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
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
        exists_eq_left, v2526]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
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
