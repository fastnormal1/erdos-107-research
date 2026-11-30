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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101500d97610404c28002e5d9410028c0321d9410028402e1d941001fc02e1d8c1001f402e1d841001ec02a1d941001e402a1d8c1001dc02a1d841001d5e0098765040073700261d8c1001a4032e94810049003b655810048803b655010140098757040480261d5410018802e595010018002e59481001b8031d9501001b0029d9501001a8029d9481001a0025d940100198021d940100000007c100987450404402e59101014008764504048021d90c101b00765460406401d951010170076542040000005f04032e8c810000002bc100b963604010021d8dc100000003c100876350402801d94d8100800765320401801d949810040076524040000002f0401d94881002a0029cc94100298025cc8c100290025cc8410028801d8c8810028001d8c801001f801d4c9c1001f001d4c881001e801d4c801001ec02d0c941001e40250c941001dc0210c941001d401d0c941001cc0190c941001c40190c8c1001bc0150c941001b40150c8c1001ac0150c841001840250c54101f00943130407401d0c54101b0064315040640190c4c101a009421504060025084c1016009421104050021084c101200742130404001d0844100e006421504030019084c100a006421104020015084c100600542110401090043217040000009f04010840c100000033c100000bf040000007f0400001bc1 0x10edb8380401b90cba8380402770edb7380401b50cba7380402700ed97380401b10cba63804026c0ed96380401b00fb96380401ae0cb96380401a90cba5380400e90a985380401b80e765380401b60c765380401b40b765380401b20a7653804017d0cba4380402380ed94380401ac07654380401770cba7280402320ed97280401730cba62804022e0ed96280401720cb962804016d0cba5280400e90b9852804017c0c7652804017a0b765280401780a765280402230edb4280401610cba4280401fc0ed9428040170076542804013b0cba32804016c07653280401f70edb8180401350cba6180401f00ed96180401ee0ed94180401620765418040160076521804012b0cba30804013c076530804013a07652080401380765108040000004f0403fb71010078003fb6d01003f803f2e901003f003b2e901003e803b2e881003e00372e801006cc03fb6501006c403b6a541006c803b6e181003c0032ea181003b8032ea101003b0032ea0810069c03b661810069403b6610100190036e600100188032e610100400da980040000003f04032a6101002f4032e9c8101f00ba9730400aa00d98750400a800d98730400a600d98710400b300cba660400b100cba6204016c00ed96604016a00ed9640400ae00ba963040740366194101b00d986104064032618410170a600b98650405c0365d941) (cond (Nat.blt j 3) 0x100ec650c8424100ebd90c8424100eb83fb6ea0100bb03fb2ea0100306e00dcb970402e81e70edcba80401e50edca880403a40edba880402e20fcba880402e00ecba8804037b0fed988040087a4015f00dba910400c7fc0088b801f92b70cba9880403750fedb780401b20edca780403710edba780402af0fcba780402ad0ecba780403680fed9780401a80edc8780403670edb8780402a50cba8780403630edba680402a10ecba6804033c0fed9680402a033d0edb96804027e0fcb96804027c0ecb9680403370edb8680402750cba8680401720edca580403310edba5804026f0fcba5804026d0ecba580403280fed9580401680edc8580403270edb8580402650cba8580403200ed98580403210edb75804023f0cba7580402fa0ed97580401bf0cb97580402390cba6580402f40ed96580402380fb96580402360eb96580402340cb96580402620ec76580402600cb765804023e0ca76580402290fcba480402e40fed9480402e50edb8480402e00ed98480402210cba7480401a30fb97480401a10cb97480402bb0edb6480401f90cba6480402b40ed96480401f80fb96480401f60eb96480401f40cb96480402af0edb5480401ed0cba5480402a80ed95480401fc0c765480401fa0a765480400e40edca380402a30edba380401e10fcba380401bf0ecba380400bc0edc83804027b (cond (Nat.blt j 4) 0x10138b661086410138365d08641012f8fd661d08641012f3f5908641012ebb5908641012e36d908641012dae9908641012d3e5908641012cb65908641012c0eaa61908641012bbb5508641012b369508641012ab65508641012a2615086410129a9d508641012925d5086410128b595086410128259508641005a36e4c8641011fb65cc8641011f0ec661cc8641011f7650c8641011ee5d0c8641011e7d90c8641011df590c8641011d6990c8641011ce590c8641011c7550c8641011be550c8641011b5950c864100397f72e4241003d3faea4241003cbf6ea4241002ff72dd824100cebf65d824100eab721d824100ea36e1d824100e98dbf661d8241002d772e54241003936ea54241003f3f6e50241002bf72e50241002fb6ea5024100d8f661d02410029f7259024100c8b6619024100dd0cf661d90241003bbf6e482410028772e4824101088cde61cc82410108fd90c824101087590c824100393f6e44241001df72e442410029b6ea4424100d88cae61d84241002f36e50424100c9e61d0424100fae590c4241002db6e48424100c8661c8424100b8a6188424100f9bf508424100f93b508424100f8b6d08424100f836908424100efbe508424100ef36508424100eea6108424100ee3d908424100edb5908424100ed25908424100ecbd508424100ec35508424100eb995084241 0x1009cf72e4ca4100a8b6ea4ca41017cb6e9cca41017c3721cca41017bb6e1cca41017b1487e61cca41017a93ff661cca410099772d8ca41009877258ca41014c13e661d8ca41013de61d4ca41012e26194ca4101784a9b6e50ca41008e7f72e4641009a3faea46410099bf6ea4641012c3f65d864101483721d8641013fb6e1d8641013f1397661d8641008af72e546410129366194641009cbf6e506410089772e50641008d36ea50641012e7661d0641007ff72d90641007ef72590641011db66190641013a12c661d90641008a36ea4c641013912b661d8c641011ba6194c641015bffb50c641015b76dd0c641015aee9d0c641015a765d0c6410159d28661d0c641015976d90c6410158fe590c641015876590c641014fd0f26190c641014f52ba1d90c641014eff550c641014e7b550c641014dfe550c641014d76550c641014ce6150c641014c75950c641014be5950c641007ebf6e48641006b772e48641006f36ea4864101187661c864100697725886410108366188641011c90ee61d886410068772d48641005f772548641007a36e548641006b2ea548641010c661d4864100fca61948641013dbfb508641013d05cf72d08641013cb6e908641013c3fa508641013bbf6508641013b05a772508641013a86d36e508641013a05e2ea5086410139b72108641013936e108641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101ca290ae46c101c9a10ae46c101c9190ae46c101c91ccae46c100ebd4aa5868101bf90a9d868101bf9cca586c101bfd0ca586c1017ca18a546c1019918b61da506c1018ae1d6506c1017b2196506c101bc9cca506c101bad90e486c101ba550e486c10179218a486c1018d9da15068101b99509d86c101ba50c9d86c1018edb90c9d9468101b88c9d9068101b80c9d5068101af8c9d4c68101add0dd8868101ad550d886c101ad9086e42c101ad1086a42c101ac9086542c101ac1086442c101acd0c9d82c101ab1085d82c101ab0c85d82c101885aa8c9d9428101aa0c9d9028101a98c9d8428101a90c9d4428101a88c9d04281019f9085942c101a850c9842c1017a3fb61da4101798bdf72e1da41017936ea1da41017896aff661da41017816a4bbf7261da4100bbff72e564100bfbf6ea564100baf72e1964100ba7f72e524100be3faea524100bdbf6ea524100b8ff72d924100b8772e1924100aff72dd9241014ebf65d9241016ab721d9241016a36e1d9241016995bf661d924100c83f6e5524100acf72e5524100ac772dd52410159f661d524100ab772d9524100aa77259524101493e61952410148b66195241015d14f7661d8e4100a8ff72e4a4100a8772e18a41015b94df661d8a41009f772e54a4100ab36ea54a41014c7661d4a41009d772594a41013c366194a41 (cond (Nat.blt j 7) 0x1013aa16a5ce81013a61ea58e810139e16a58e8101395d6a58e8101dae1d658ec101da61d650ec1001832873d92b040060cdd0f58ac100182ea73d52b040761987d42b040060aa9cf50ac100182b743d42b04006099cf2e4a8100182473ca82a0401afa3c982a04006081cf218a8101ff9cf214a8101ff1cf194a8101fe9cf290a8101fe29cee4ac101fda1cee4ac101fdd90ee4ac101fd550ee4ac101fc29ced4ac101fba1ced4ac101fb29ced0ac101cc68ee58a8101cbe0ee58a8101cb5f99cee58a8101f91cee54a8101f89ced94a8101f81cee50a8101ef9ced90a8101ca21daa4ac101eea1cea4ac101eed90ea4ac101ee550ea4ac101eddd0e98ac101bfa1da90ac101ec21ce90ac101ec50ea1ca81010e616a58a81010de0ea58a81010d5ea1cea58a81010cd4ea58a8101e91cea18a8101e89cea54a8101e81cea14a8101df9ce994a8101df1cea50a8101de9cea10a8101de1ce990a8101dd9ce950a8101dd1aa61ce58ac101dc9a9e1ce54ac1019a218e54ac101dc590e54ac101ae1a861da50ac1019fe1d650ac10198219650ac101d999ee1ce50ac101d91ce194a8101d89ce190a8101d81ce150a8101d8550dd8ac101acd51d94a8101ac54dd94a8101abdced0dd94a8101ce50dd50a8101cdd50d90ac101cc9ccb586c101cba50b546c1019ea1dae46c101c9dd0ee46c1 0x100196d062e21fb65a810018b1caeb96a040062bf23ae5a810018adc7eb96a040062ac18b087eb96a0405bfcb8d96b0405bdcb7d96b040062ab21f65ac10018a8b87d96b0405b7cb7d86b04006292a1f25ac100187aa7cba6a040061e018a087cba6a040061e6a32e5a81001877a7cb96a040061d4187a87cb96a040061e21f2e1a81001871061daa1ee5ac1016daea7f56c10168f72fe56c1016caea7b56c1001837987ed5b040064872fb656810018ffbaed95a040063f723b65681015df2e3656c1015d72e3596c100182b987d65b040060e21f2e9681001839a8b965a040060de9ee5968100183587b965a04057987a965a040578ba9fd4b040565dcbf94b040574ba9ed4b040063972fb652810018e3caed94a04006386ebb652810018bfa8ed94a040062f69fb652810018bbd6ed94a040062e5dbb65281014cf2e3652c1014c72df652c1014bf2db652c101ff21db652c101f8e61f592c1014a72e7552c1014e2ea7552c1014972df552c101eee61f552c1014872db552c101fba1db252c101fb21dae52c101d9a96e5d28101f8e9ee5928101f861ee5928101efe96e5928101ef616e5928101eedd6e5928101efa1daa52c1013f61ea59281013ee16a59281013e5d6a5928101dfe1d6592c1013daea750ec101cba96e5ce8101eae96e58e8101ea616e58e8101eb21daa4ec1)) (cond (Nat.blt j 9) 0x10028c842010752108068ed94a81d96521904019a89ab8ed1b85ac91f1bc4d994c9d86c1182a1d4e011a43f85bc0a7543804da5fd04e76595064101acd9f5aa4ebdbf1ab4fb51ddb81bb065a93613651e10a8743804294c82014a11773a3627d964109042a590e010056f76a842006689b9dcfc294c8601286f598d2066ad8ee96e50e81b9fed4a0406a44346746a03a60fa873805b98fec197d3e3060f99d5ad9b89bd9ed1db1d89cb01c41bf658c86414b64ae0f87438042a190e0117447c07641080490532108076594ca410a8653804fb0182bd95410907b55042410fb9548072e7b56c101ad99dcfbc19717a8963d42b04183166872d63262a0fb9428072e7b52c1019ebaebf66c10019ebcbfed9a040067a72bfb66810019e7674bafed9a040661dcbf98b0400679b2bb6e2810019e1cbed98a040066ff2bb662810019bdbaed98a040061f32bae62810019b9cbed97a040066df2bb65e810019b5baed97a040062b3a5ff5ac1018b772fe5ac10018f5a8fb96a040063cc18f887fb96a040063db21fb5ac10018f4b87ed6b040063c818bb987ed6b040063c321fa5ac1018ac18ee87eda6a040063b21fae9a8100197fcbed96a040065f72bb65a8100197bbaed96a040065e723b65a81001977b8ed96a040065d6a3b65a81001973061aa63b65a81001971c7ed96a040065be9fb65a81 (cond (Nat.blt j 10) 0x76ea1d2410feba88048b11e1ddc18255fe076420805ea9897b55082410ca9548046ac073a77340391f85cd0681d9dedd2b01a2e0619c2cc2dc1dc321d4e014b107f0a14e30fc873804900ca8730403f2a1010e200ca964042cc32994e010e26fe47edba65490432194a01c8fba6a040182e9ca91a9da5fdd4f829d90e011734b90ca87380402a1cc81064943f29ce010b801ca9c951dd1f52d53bd995bd5cb9ce1d9018227ba7747215ab42700a8734041cc2a0c8601381a3b068ac01d90c0152e52a3643e0069a8fb94d87f83f2dd20156f06c00a5426068ee1ca812af0a5210804ff95b81b03f2e0e010fcb85806df2596811a31ff83b752a042a150a01d97521904ea82a5d520101bf01a9b99bc8fe1bd90d81ac78920a965380435b3ed6532904c17806501be5bbdb8cfd41a0f17b72217d0a9654805bc86f92882a1cc201007430205f0647ed430468062adb89be418b80fed6580438f5950c2410fe985805fd985329050d02a14c201736dd4c241537642a043f2dd6016aacb7ed6b052a3b762a0406e51b11b963165bd1ca018a06b772473800d9651041a018231818655b25ae06d00ed655069ee55281a7fed6a043e9d020101afdabdaecf85bc93065a365d4ca413d0990f1bf4188d46e71eed0bb65950241062a8fed6a06a3f2da8100ed645050904217540a059b42a1c8601226 0x11e41ae3a8753a42b0698f50ac1063842a2e9b50ac13af965d42b042f898194f50ac108753080421d4c601baed65a054d9042810638bfb50424153a621a0658b506c101eadebc1b41887067d92acd065e4182200a9644058e15f08f0ed8025904c16295ad06a84ae4230b9c4c819b81b5067010f90bb6e9d924100a97300418ad0019def05855b54cd38c1f418ac084990ed0dc3e09bdaa5107b3c00667bb16053207c062ad389b891b82a1d0a0126d7630a7642804cfed64090439885d902816200e72ec01dfd55819ea47f2a57f618480214c860100854340616a50e812a6069f80365914173501de9df5df9c069d91676430068f01a700f72ba2b87f70853208044f76e9d8241ba7ed6b076e9d864143e468fed6419042a5d0e01fed610904036590c1ba7d64b040365d0c13b6974d61b04394ca9d06816e6063bfb5fd92c1baed73a04076b069a41a38063b81a6700edba004192c06694197d176168062c449848818757ed068f9ec5e8596a50a814ed865a93b04a821d6a4ec10cb8658041a3c0fe87580459c60f16775235ed632a91b047f039418bf426017c51c4dd432e1ce010fe8738044c403fae1010018fb7f477c77073d72d4ed4b5068dd90ed061c1ff86a43a15a443143453860ef0c18be29be5bc432a50a011f001ced3ad70eb1a72922cc0ed063e5caddb9ff159c321d0e01)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x401d50901075420804afc025951416f67f4642910b048bc5edec418b4652a91b040875a94b04ce83a1d4e016f123900182c0a20e30075434045841b75102d41932062a0fedd4ea4ac10096213059cc0060a03a81b7206c882fc1a3706c6ec06b753d62b04cccfe4fd418a4064e82c02c8a86ebb5d681174067521760b053bdf8c2a54860195d742a042dc00e406cb81e0183907f1beba8ed5b0403aea141068cc1a250688d7a16b95d94f84993f03e01d884201064999bd90a75428055905b44fc5b04d059c1b66102a8188c061064ccfc214f58ac1064c2ebb616810019bd1ed0a51eb47353a762a042e41975064b72e3b5ac1baed64a06eba5d681a3b862a05ac018f11bccbfe98a0400b60a00a2985d64b0614b586c10658c07f57f406800a9746059f908840c18270e81ac063dd4b8a12600a7544044f94d407f37ee0b07f27f10a52a05f22fe67c3fa06b999b8195780198025908c13ff7350096403055670068dd3b019418ef5019fb00eda6407fb59524154036594c1063d02a594a010f227450a1acba7ed5b07ae9d92410fc0a97538065d750ac10875218060e9d4a81521640b0420c842010028419ee06398183c3af24036588c13bfb588641531640b05ce98868108731080407be7b97bd07b0704b90669c1a246673e506ac49ad8e505ab4402ea514163c062076062fc1835 (cond (Nat.blt j 13) 0x1ca7ed5b0450790f41f90ca721806e9f50ac1a7b942a05cc08ec0061a5cd43c0a2402fc066c402a1cc4100ca871041880321cd010eca73804ae8320c860100feb95041ba0e990a8172dca6e94b04007412b2f3061f52841be3060fdbbc7bd18c7c51fc5dcba723ae9a816802f1061ec187f069c41aee2af27d0662ab0e874280419a947e06f81bb1180584af8506595288036e994176373fdbaf96b061f2d9281548289001a6c13d2ba2aa13e061d81bbc6e8061e862e82e2c87ed5b06e9b652c100fec8405c8fb2ff66c100f00c8732049e03fb1ce0143b3f6e2812ff6e99241063e00061d01877061e019f306e804acba02a550a010e90a307206af81abc573379865a94b041a60065d418e90670ae00975470580a964280510aa065dd1c91b11c01bae6fc6ba42e12f3cbf21d6e52c1875a92b06e1fb56c1109ac18f02b1653a92b043b21ce01109ac012c0f01ecfd96549046e818233832194e011f45201b20a96e80feb838046cee97b52c183b652a04ba6d97b52c1131c8feb6a040124584b89b8a983a2e9bb52c119b840061801863122061901f03dc19bf00a8751047062223ba7d96b043a0700d9745041d06883a42f41d5af53cc1d8036508c107983a942a041e41f01ec0060f43f01d81aa506e884302e9d4e011fd0e3975d64b043900060dc019508010ed066d421d50a01 0x1063fc6f8da81aea1bb1e3063d01aec06fe002a591816ed62b281c02c4321cc2010c8731804794c0613a5db8754904a27a5419ff068c5a00a9732047a5ce50428173a651a0479a597506c1ca6ed4b045980063d418f71b4063d85a4d8018ea6e416a060e849d7063b81969067d41ae206cf41bb706fa04b8cf0cd9e389f47936e98ca4106a79dc402a58d8113c1691819f7dba7549042c4329d4e012b0ca7e96b044abfa59524112a12b12512c12d0018ef1ad76b1623390638daf458c18331204bb4e51381f537713a13b13d13013e1321601310018ef3380638818e606ae01be6065bcbd82f82f4f7785fa4fc146a46a81a233262f21ccd01b860700018ee3370638418e506adc1d81a6806fd42d401d508810b52380c7542804dcc1b6844c7755f74f9653942b0469442f22ee3221a60ccc01abfb2e524106b001e81b41bc1b800076541042c418ba6b413a5787704f400965430418290095403041e041b2324c7eba6a041d41a1c069078ecfd98a058b000638818e117f76b4ef00ba9430418b8066fc1aac1ad1ac160e994a8112873bca9ed4b0499403b2a10132306f005e818b0062d01aa80f9407f8e3227c98c57381849474b22019bf005e4d8c298c945f818af062cc19ba06a9c1b2006c88199577b13d23906f2281f907056f4c19be00ba765046a069c932000ecb9305c383fb2a201)) (cond (Nat.blt j 15) 0x5d001820060880329d84137f37d7db78e681a7c0669019a028cb43f1d72e12817fc0609aea3652c1571008d019a77fc7fe071b818361f87fa064b04dfaff662817f10eb87380418e6061b169800c840012b8a86b94b041d4c420150c9500feca780403fb29010fec878043fb28e01a75c94b043fa9d601c86ed4b0429d4c201a3c862a04306a84b9d0db865490406fa536210a047f36e1886410019ea3a72e1069f000a10e500ec87405d72e52810ec7538040065a43b2e1e01a75b94b059b03a9d4e010eb8658069fae1a81737069c80070c03841ab306df4e881b2406c8819301fb06c06b41f8838c49c7bc4a08801b7b32c37e0828530bb51ef10e06e80064d9f8449849cd9c2b1ee47fcdf4e84192b071c5df53bd0e4192f068d81b7e16f0c1990fc61b9dba641905ee860b900bcc194e0fa00e96470403b590c100df0192612006052e068d40064c4299ecc1c69071d42a5906012ac5e21b200e964504025040c107c06390bfbfae4424112b16a0fec8380698ae46c183ca62a040064a019291e73731ec063f41921068a01af306bd41b701615371e406da8a42b0f85210eb0f91f1068b0ce4dbd707e60913e0c1c8b9f29fb5ac10ed2691b01a47a45ba161165162164007bcdb7fb2dda41782a432dd4e0175b942a050904fbf6590241fd96419044f96d04fc00b548291106a001920 (cond (Nat.blt j 16) 0x41b3006ba01c3e3623d00bb3754299653219044b4021d5141062a53fdea5206f94f068991db65329043b2d9601066fc1aec4b5875d94b04700dcb75052c71d7652c1a3b742a042c4cd3b3f61e810668819acd86f94b057fc00e80ecb73805d6e192815a0062b0046f120062ec18711e8177001c6706ae41c2f33314df01ce006c85df01bb80ed8658041ca806618df419f82a200cb8740461c400db8670438418797ed3c07264621e3062d0006788a8419f4070a81ca406200ca87404cb41c6107a06acc1afb070ac7e81c37072e89f4032e1c810cb87480418b876a5ee5e0376061a01864065d86840365094132407a060ec036588410a86208052085801f01a641bc062bc07e4061c01aad070ec1bc1c01d4ee01cc021d90415ed00a764404187a1d39113260a7521804b993456536e1486410019b65b7062bc1caf06bc1dac9b81bfe32206aa01c780ea7638041bff070d47b81c2b46eb86d94b0429d0c2010a74208042a1906015e40064203041cf9061af6e1882413818c1902069c4eb0196e0692f5009b4186f1ee00d964707658842414b7fed620904035951412f0007542604bdb23b596810a75208066150c241a3c852a076e1482410cb854804007190329d8e01071e83060fd96209044900069c41bff069841a21376060fa5950c241db8f96b04baadd7652c175cb64a07b3f6de81 0x12f72f307c07d064d18f03bc18f0061909ec2cd10075436041d2fdb8632904a4be070d41b3d069843fae9e010ea62d1ae3ef0ca85480432a18e01064876ea1924116c668075f02abfa58864137bc7e965a04021484c11b9dba8219056880068c0bbc19fd3e533507298580df48c02a81c0186f061b5bac19f53e70ae2713760e50ad0a90ac001a2f068c074b606ac41ab7339334072941ce008f901b29068ec84b4064e8df000f32ea0701b263d62f0638c1d6900d962507f6588641007642607f6484241229001a2a4b23337b40672fe4ae06cb40068a419f94af068e8e06aa8cc88f8ef41a344ad3752280619c1865075cc19ed4a506284db82896cc50065203042a051671800689819f723f071f01cff072981c6e06d801af83720647c1a38060301b20067cc3ac6373226064c418670619418636e1075c419eb06aa128c1875061fcdb029d8820107f5b0a3b852a04297721482411630ec8548040067c81cfa072841b3b06bcc1c6936d69b0e6067b81afb068cc77ded82e81b75071ad4b0606a8ca9018e227d0a8642804196d7f9731532641b04762e62a00b87320419d523b73f364a3b752a040067b41cf5071f01b3606bb81c643685560e1067a41af6068b80372e1c1641bec7b00b437a1331d0b832c60ed8738040061f819b01390b633f0ec865804883721886410019e7073bc1c76))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1012b01bb900ecb84041cf2063f41da31931683f40669fe58c86416fe36906ebd39b6dfe5ac1234004f40329cd01fecb919059e8e001aa82e1065dcfd01b428c1df3069d44e84ec4f41ca44ed0670c18ad6e50fea74804fc12b80365074f4197906f981df13f61d28c374fbc196f6b73625a130ca4186d42a20196b070e9cdd5bc53eca3b942a05ba803634a14772194641070ddcd3fb5442413e8962d51b058b000c1867009651305be9cc04e4f9403ee084e0f9019770669cce8400fb5c984ee18ae46c1063841aae067dd7ee1ee552813a6543910b04e98033840ab81d2a06aaccd42e82ed9f04b4192e06288036548c10f006e7c1d730733f706eb8e070881bf40779419613e1063b765484241fed52190418ed6a73bc2753af87a954a0721bb56c106aa2a1ae56c1084944a1212d131010ad0a45b032a18a010ca86480510ca743804021884c1064c432990a013a7a6b954a041a741ab707cd6f40069b0ca81d663ea06e859e80365954166d00d952504036508410639418c18f100da960048cc193a965d94b06597552c10649819fc00ed545059dc98ceac7b84b83f0eb41a781fa0ff0cb8618069f2e1a810086211043ccfe0032a19810ca652806996e52c100dba62045f0d1e45ae001a3c072a01a3d361072c81ced009865304d941ae106af53913893069bc1a6d3f44be341a283f0 (cond (Nat.blt j 19) 0x162d077d5bbcea418a717b06af58ec3218860173472e86a942a061ae50a81077d8aa431d886014a806abd6b7ae7f52c1ecfba8a054bca9c006c80ef81de356a06bd01af80b9111f81b7f06e9c307998329886014313675f3065ed298006bf82dc1de1da65329041b7c56706bc41b7007590196b15ccdd4e98ac1581b75622372066f10b8006bec1d380b4067cdeac1db9077b50474da63219041c21201d61074fd5901901b6d06bb98d36e988641dba65190402a589813e400ca65205900c8656055f43214ca013bc43e2e737b06db40067ac1db1077951b01c20209074c0a94194eb9e8cf987077ad0f9ea4014c84c1578d96531907f6594641d96510904a909c8014840c1062d8f4a41a20019e5076ac1dbf006321304193a46500cb86304e981d28076b98a402a1d5010a87548040321d5016fe0c854380430818bf7ff0e806ce075f90019be076901db843f7780c05bf5e343406cd9dcc18a70018f20669032190e013f5db86419042a14ca0106cc97cc0073cc1cfd066e08c8032a0d814fb064b41db343876f06000965350509818a42736fa06073e06ff418aa865b94b04038192a076c01c6106f952e002588441063fe98ee4ac1863b92b0403298d014b000ca86104ca7c863a0471680fea738052ec2bdd7218e810fec758052de8f1d8a813f7066a819b6632941b04db0e8c187d5a5 0x12ff22d12a02e9b656c112e069880076b81cb800b98560419ec77c77a46b46c00ca865041c7a2ea46c0a8654806e9f552c152f074bc183b550c241061cb8fd5b072bfae2810cb863806e1bb56c1002941dac076d16e42e41b6706d8c1881e67078c10dc1e615f71254ed43c7c400a9630041c7b6a6071d50a76e994a4143b7a9073a10b81a356670f2065ed3c16068c5b010a96d81b607c1e2d078f9c079901da94345f44ea321072844881db10b643600976300513802a50c0100964360402590cc10097431041ca20689c29504280679c19fb72b865a42b049a4bacbe01cf7739430a04aa7fb54824122d0075423041a35068ac1df30728a1ae5528186a954a050956c72a7b56c14230ca943804b6292e529f5ab001b793fc441dff078c3f658ca4100fdb950658f54ac15a506cbcb078cc1d784235e34b92f0071c03c41da00a5071079a402a50d41079d98f0b9419a00738c1cb5071e5bd2196a4ac107a941a213f423c2be2eb7750e33fa4646330be0e40659c19f95a90770ca643804ff0fec42712beb86d54b057fd54309056880563273eb9fd5b06e9b552c1fd5420904006cc402a58d01062c00258c8c1015e01b22099b8f901e3e064a0057706c841ba0075c81dd3063075a832e1d6010650ec875804321d52012c1e36078d0df129cea4014c84810c8542804fad9898f832148601)) (cond (Nat.blt j 21) 0x46a5dc41a2f06d8c6afb3f6ea815f82a737a66c76a001bef06fcc1e3e4280098657041abc63c060b95841eb907b981da30eda878041bf600dca87041f3a503fb29a010eca63804d843b29920107700a86320402a190817ef067ec1a3f009520304f06ffc4c69ae1528106ce41b37a8cb95a05ef08c77214864136e1e5012901f30ca6ed5b045bc1aa916d6b37e757b4b80002a1d081069dc28493469c1ab50748819eb07cb4e7b907398329cc2013354b74ed5ba5ec17806aa93ec1a367e44b547d574b87d54b042b01b82b8dc41c00528068eae994864106a2b2a365ac15b60eca87804006ef51e81a7007ba001d508410075325046d00329d9410ca74280418b40a87528041d45ec1aa90ca6548041ca5073d41e2d06a801e7b07aa81e66066f81e3d07c801dbb5c1fc1d90c20174b6cbf01d38073e81cbc06fb002ea19c100ba865041cb600a86120402a1888120032e18014a4064e95908b47e52dba851905200865110654b546c1081d6012b001bad07a80d07bd81e23069d818a84a0064d95808a47d4e3c1a744402ea54c163a952a04036ea0c15fb075dc3b61520100da857041a6d00da651041c714bedba521904029948c1074d44ba8d54b05df41b3b3a1fd9520904c948cc4c00079d41eeb00dba85041ac1b6237e067b14d07f47a58ea14a81ba8d95b041a6600fd9550432e55201 (cond (Nat.blt j 22) 0x68ee54a815ae06ac41af31e487c954a04029d0901539071b0bc029c842011b406a917c00070e93e49e81f6707e957e57c41e72067fc19e50639d5954fc5cc7fd5e1ae41b2d5a3235075e818773345aa566ed6fd5b05ca0494007e8da8c1c3e401ab318334b06c947f41b2b07a0b8654804294007b0eca6580438002a19481001f7e101c39078ec50c3b29d6011461f706c941d0007df0019484c1070db729886416285781002a1d481754a62b047c8007ce4cf0329d5201066f818b80ca87580419ef5e1001c2a079d59d01dbb43f0619995791bb06bd060c1820067074b4df41df2401de65e0cb8ed5b05bdc1aed001c2d07dcb29b656c106bbc188ae0de93ec1829069ec29a9b2e568153f3a9070c40070941e704e343a501aef401d64061846d99bd5d01eec07be484c6009542504182806098c9d3dd3e14bc2b96e96f81d274f9078cdbc8a6fc53d076f81ae400d5433043b888ffb50c2410b00ef0b20b1b86ed4b040070801e6b390d4f06ba8b074fc183c1b107ba4329d4a01075b99a4032a1c0107da01a720095213047074800329cc81a7b854a054d01a35068cc6c403661541ba7d95b057f56bcdfd3b06068ef6e3e56c1776070a4006fdc1e62076a0e07d841a6b42c181ae10065425041d35660060c95941d654ea0668018265ac1a31bf1a6ba85219041ab7068946a1a070a81bfc 0x11d9895a40072b01cad56b4c18e9536078801ea8079e41dac07284fd84e59ace981b3ffed650907fb59464183a742a04193a4e7065f81c6a437ed6f54b054d0056677022d0e87a200b8743058a81be3069b41da452977300965030489c1970078e489018ea060ea0ee50a810a832080402a10d01a8cb73a0402a1d041071cf29f552c1001d6c06ddc1a2906284021d0d0163206bc83f488d08489406e106adc19232336f106b85a8dffdb700075a41b74061f81af02252d7840071ec1ee64b00aa06d942981dba077b9afc18b707d881e7607f941ba106abc1c3d5e0479541d74071cc1c6706095b951bc1ae506afdfddff41d640ecb5480403f6d54106ba5006d843f4806bb72e7f56c100cb953041a3d061e7b27f56c1063c0fa7ec96a06a3b25a8147b1e00ffeafcb8a041979001d6b062b81c6a6bc5e106c98a901c3e07795406b916ac7dedf25528150f54afccd55b4a9c1ca0a7ecb6a055272b6c954a041ab7061fe8ed90a813adb86c95b04af69fb21a81473dc8620904007189ad08819c081b60706e432e6a27f0eafdb8a043aa1ce01001c67525076e81c803595081076941a7a34cfc1f2d070a11901b6c5ab069f1aa81f720628018a247b0798403b2e5415e8c96ed5b044069f818ea1fa6b806aa19a9f983a9d0e01a7cb54a0400708c1fab00d9542055e4390f8cbd0ea41ef667c))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x59854a01fbd073b1cf84f81ded182b55068d81a3e066a02a194a01a8ecb6a07aa3f5ac1068d7597f52c1634071f18c81838633001a79063f418ff401b77ca865490403aa19012af20007ed41ce473613607f980194c941078f9cbdca41fb207efc1e3c079d81ee6077d1bfdbc4c84187d341e66639542a041a2e068a003b2d9010ecb6380418780ec6528043ac1b2b0618c8cc6069bc18f5061941b6f3ab2a96770ea652807abf71a81eafd96a07197652c106d9c007bc41cba72c07df81ecb9002e18c816e1eafd98a0419ba63f408c88911c819e8108001cbf07ca818fb078c9b941f41e306f32f507ea01cb77291294f40ee723079a81eba0ea06506ea41dfe7a7a7c854a04390187207fe01b22060e8186022a06506cb8306be01af673673872c3a2061901dd1c06c87d95b040072f01e2f6e207addc80189e90187007fd81b20060e08a039c1dfb063e01eb29f65ac1076b81d7c4f0079981fa2a7c954a057cc1b2c066f01bf6062f018e0065e81ccaf12e1aebabf7228107be019b3239634c86d54b040078a9bedd77f00b9540043f818f207ac4282009af1ab81d01d57bc1b2610183a368222001cb6072d53a81da25ec6c1e286f9063b418f1079981fff5c021d0c011d88dbf81db3210dffb2e56411e4fd9650907f6548641127065860ea54a814ed066901c7043dd96f54b04077c 0x42e194a0153b5f2118a9281e850810c01e36074acb844e6a0f54ac1061f01e39464ba7d52b0419e94a0572677001d345f2069f81895a51c09069c95a159d9c9a841a7a28ba81ebf07fec1ffd770ca8ed6b045f5aacf9c1a75a8fec6a041fe8067981d504201114bd9d818bba3c652a05687197b52c157e00add9c21ee54a81670017a84dc207fd4282606207fcc2820173079fc1ebd078e5dc07c87a4fd57fd881db91fdaadb881a76001d2b5602e107af01ab5064e4192d064ec1bb306ec46a892c7112b91a9972e528100ec8640418c0074a01ab211af01f39064d81bb0064e0626c00db862041bad1c1ff00a0845b94f01fee2bc0fec868040064d4193306ebc34b007b841d64074f01d30103b2a1a01001d2307ad14e0ae419251a207ab81b77064fc1fb7079f81beb1a80a5074b82a00074881cee537079d52d8f0c1aac064c019324610a0f01ba806d9a197252c1061f42d89b40074814d50f12d13ad8f99b41a662b607fa41cf876a16a073b01df9079c41e7307aad7dd7d09b02c42b01a64fec95490599818b1335068c41c31092c50f81a69217b801198c19b0066c95ca1d7252c1fec94190400678ca917ce0f254a81101df563ddc87549058ec0073e14b58d9994ab81fe116207a8c1a3a066b18f18e8a858ec186087c952a041ca34a9965fd4b07b23e5ac1001cf45294a8632) (cond (Nat.blt j 26) 0x11fd074fc1e6a0669cbf01eaa1d8b12f53f61e9952812f5061b9dd81ca8070a83941a340c83208052fc323706df41b7f236ba6ed5b058ac00759d894707b895f0bf41c2f102c44bc1d7a0668d8a0bc9d4f90a08c1f311f71f93200a0b8283b07be01e6e4e0a63d52b05ed888c06237ab7a56e806cac1c292e61f123307be01e682e3064c419612e40a2ac0075915e4be8407afc1c2c6819a007adc1da3074f1eb84b1acc3f58e03a82068f8ba4183e0be2b6069981c24060c13d8de83063e82b018342b00f5001d330758c183106fdc1d2f078f01d74365368379c87d54b04182e4f43744a12730b1067c9a9c1a36074893bc2d0058207bf41d78075b01d390601a57ab001d6057547c541a7e4f406a9962f60a0a538c86f45fb1ddf06a98dc64ee46506cb1b9c1e3d066f8383b952a042f01a2f271637067bc05fc07ba41eef952d41b054a5042815ab001d3b5f95704ef412f8309bc4fbc1ff1441aa17776b36ef5f607fdc7ad1dc1a796796a82f107b982822067bcb394e5a8018e5316b16a9b88d27f281a40074e81d3b5f856f4763c1a781b056e56d6786a716540bc028230a0d06841ead07b958b528de9108d0cc1e39074b8b904f0b88192c0ab078f51a06067b92955dd9f00074e41d385f756e4ed392f15b55b19dda98590f0a08828331a007ab01ee407ce01f2f06a8c036a5c01 (cond (Nat.blt j 27) 0x428a30bf07bf0dacbb59d8197f3677a14fc01d066e02d8585ea0007bd9c7ab7af07be94b42066d419b7070bcda4bac197d3651ac019894ad4a003b21cc1001da51fa49107cd40150808107bf987790cb6528041fb173607bc5e98286b0a1f02e028690a1d81ef522325585ee9c841ea563d06ba81978066c36ebe62c166f07aa0707096d97652c142a63a842a076e10824165cb84a042dc18f5ecfdb6a054880075f07c49201f2607bb9053a079f81ef60a19028750b1ba8d96b05be4021950c1dba854904196c36636707e9dcb07e5ec18cc19a607080196e66607ce02f81ee777cbafd98a0434fd4faecfba6a041b42c00281fa40639418ed72b06c4264f8018c890a0f4286e1bb07b9c1eff0769c1d6843d53307f9cbf81e772fc065980075cc1d741e9201fa272707b89ddc19af5a807b985f81eb210306eac19f90f713b076981d6706ee41931064b41e3e62edbaf95b05ea92ac0066b467790c2ecbf04e41da40019ac15de03a1d0e0107b81e8ded4032e1c012f306ea019f47e206eca1f2d5281063bc0075b01d6d62a066a16841ef707bf42833322062301ee7070d090b61342fd07cd81d60627087887c4bc5a958b41e6f7ac064e01962064f89d56acbd47807ac1eff067f15a96a4ba93bd6b09d0ff5cd86a118518c0075ac18428272c1ee65a0321070cc80b513307cd47ec1d7e 0x10a4a9be41c32016078b81cbb067c41b6d079e01e220a3f41c270658529cb077d01f7f077e941ae076ec02e9d8414697f6753b92b043b2dd601012067b41b69076ac44fe0718c1f3a078a81cb7079d01dfe0a3e41c23064f528c70a1901c390086545041b72865d94b041b6f071fc1ef607bd1fdc73f30f5065cc187f001dac3c28e40789c1cb4067a81b66079c41dfb0a3d81c20064e928040065321041dec3e006cfcac4b06db483b5dc865290440b201cd9cb41d71075bc28b9061de96e10e8100a077881df60679428f106fec19337bd32307cc81b3f064d51edd9c1de807dcc1dee206881b61076bc28af43e06dad6803a994e010ec653805bec3c43cc1d6b007076901df30678828ee06fe0193207794ee41b382aa4787e607dc01deb145fc1b3e074981dac076fc1dff18ef1c837218ca41a5b863a05c881b643ac439004077c019bf0a3ac1bf5064bd1d5f8c1de207db41de8a65b92b045ec1b3a072a01da8076ecaa01c2a06d8a9ee196813a94366fb0018c307da81ded077941db90769838d4845d819a4064d81f29070b0dc0032e5141001efb0617b07b407ad41fbb0a1cc28a007cddd8030708019ae6686677e40838c3d9c174076801ab04e57f2203e94b8006b9c1ae94e47f1001dab7c1fb973e07bf4881807c9577f41c1dbf103081c324e2066e1fb99f59f9d813f40782872))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x1077901b62068914dc1c7e0ec8638043dc0077981a41de2077b81e21078b41e35079841cee06e801a2407aac1e6b0a4c01c7e070e819c1972065d01e274ba3fb7913c1a2aa85b94b04706e9cfbc500a86550402619441681ba7fd9652905d5311261a713333e003281f6c301e3c073a419ff06dec1ea6078c0292b070d4196f4b564776f5bc0b86538041cb006c801a22001dbf281e3a0739c19fd06de41ea4078b82929070cc196d4b35c1e203f406dcc1fbf067bc1de7060e41dbb73a2e5314b80361ccc13e2071c8035d4c410a4cd1814f590a81001dbb077ac3077d8186f4331028f37376f1181e360738c19f906dd41ea0078a82925070bc19694af4c1dfc3f0076dc1ee406df418f54a366d072acfc9d6190a8106be80076e5c0828f1101e28067dc2923070b41967077e8fb81b6d4ad067a41b73073841db5077d01ee21b973143d3bd061b5cb94a1cd4afcfc418f33f2072a57c019fb06be40076e1b0c1e27067d82922070b01966077e4fb52b01b72078f419e8073801db407b842932072c86e1cc01c3243c3bcb8c965a05cb1498f8cf948840641e25067d02920070a819644aa0799dfe020a4c01cb8071806bc00789019f30a3fc1c290658d2a5fdc1e30072f41b6f079e8d07ed41db1077c01ebe0a3b4a524071a475dcc433bf06ddc50ed87580450649818a87f83ba63f729 (cond (Nat.blt j 30) 0x1078d018a60a2fde919c0fc829a80a699b701fe5627073f120a0ec1b76081df27a206ed1e9d376e074c9ee400a2a02b91075d4283a06a7a30a69c1fe4064079e819828f90a4b58641bb9119bda9028be078cc18a50789c1ea60a4e5c7500779c506c8c5b1df8379f7b05ed7afec8fd6b05ee17bc00a2902b028a63c283858025d89c10a2ede80dd97210905a801de34ab266079d8025948c106ea829a20b9541804026151c1073901ba606eb81e2c061f9f1ed7280a3c01e20078fc1ff234f3a00ea72180478003fae901a7b842a055f82a188601eb8fd4b072e7f52c10eb8638046ec1b7d001e24061d81e6b079dddc9ca41ba445ddc1bf80c406ab9ea4007e0788c18755828e97730a5dc1fb45f6070e5c91de81cbf073ac297563f28f84b6828ae1e46ff077dc1e6a079d95a85b16f4ddd2068cc711dc5ca01a3541dd81bf7009753505d4e50ac106aade98007b06e899c4547c076d029d88601ec9fd4b046c800780799100a38c28f70096525040258c84106e85dac296d63765d542a04ee0036551c10a5b41faa5ec073841df9061ac1c2f6fa770072d50077b55816cdbd46e8588db480a3fc02e50c010ecb438041a27079a8032e504187c942a0696e50a8173f6f90076212051bc0077c81864079941ca0076c018ec7606f7675471a5b642a046a83f41beb76406aadcaddd8006b0c28b4 0x5be819a2078f95a41974065d9f8c29e000a54340574eb7eb31d4e58ac107bc58d82a5d0a0106cec1daf076a41dab5b4627001e64079d01cfa079b19063d81fc29320a59818be079801ebf4463b47f17ed0669819a451f9090df99db5bd9f8c1cf85b36260659b721d064106c941b657e4001e62079a97063d043b207d0a4c029647ef7eb0669121c1ebd06689f88f062f01e3e075c81b68077c01b207e1c87d64b0588d6c3f6584241073d01ae807eb40079bc1e3f07a30283f475079e94063cc1e67063c5de018b9078ec57e11ded01d79075bcd7bb875d64b04196c7b939ee25d4c864100dcb85041ee7070b01c2a5fe5ab001e6b073c41e764018ef7710760798c18b5078ddbb41c79074ac1cef0065431056a5ed97f05b8193c7b577c001e6907d8819f307984e063ac1d018b3078d54e829b1072dd0f41cb35a85fb87c965a061f25928137f6e1069f429a714196585c964a04607ad41b60dc8721905d8402428bf472078f018e6062b81eaf07cf41c2806ed81b7e43b2ae7af37c069e81af00a8543804600a75210489c1caa0ddd1eb01d227a706581cf83b2e160106cec0079801b7a078e018aa150dcaa81eab0a2ed1b9eac1c2437806bb0373d527641a041a828fd0a4c5ef1ee01aed065bdeb9ebc1925070bc1db506cc5ec5ec0000a5424041939073f5dbc195ee81c2f06bbc00af)) (cond (Nat.blt j 32) 0x1063f01e7e5c37f7076f01c1ff82075c81824066c019bc076c81c9ff419c2a9ff1807cb59071c17c4007ac41ebc076064d5ee8509fd81dbb7fd7b74b206e0bc079f58f8a5b06635f001906ae046ae06d07aec1d419340a4a42ec1e7c07ea41a3a2724a4009642104025508415ed6ad6601c007207a9418f70c20779c1be74a406dcc1b757f87270608419737bf079a4007ab0207adc1c419307b5079c1aac1ea4064b9eb829fc542dc296a0a5f90075b1ff4963e141820301b3e077e005029a90700b60a5a4297d079dc1eea07bd819bb060801c39060c0032e50c10ec9658041e350a4001ea8079e02cc29660a5e81b429234b6070d029614429a60a90aa074981eb3064b1ec5eb81ea0063c827f31b04e04ad07ae40079ddd4ed0ac17b80e706ef01bb86c28e90ecb86804007a903dc29f4341e7c06906499eb41e687a607abc19286a321fd41ef907ff42bc29620a5d818ee079c01eef3f65e306dfbf65042415a1a5b873a05af8c85902c17f54e9181aab0a8531805fadd4e506c1537641a041ef906ec80079f41e6d079f01ef20a5ec1e750639c1e6907ba0292762a7ef065ec19a77f2078e41e3707995d7e87f14a14e50ac1074c85d64b043b214e0107bd56e765fd92c1076b4506cfc0079e01e68079dc1ea37418fc079c018fa7a10a3063881e6407b8c5078f01e2e0a681de99dc1fb5 (cond (Nat.blt j 33) 0x10a8bc1deb07a941d35060b1ff00443c4467843863800cb8330402e1cc014fa063e01ffb07cbc1bbe0630a3cc1eb06230a2d13a81f6507fb429a20a6d81cbc066a01d685fb060e0183443444188007acc4d81ebb064b43b89f0e0638dedc1f22063e41e1f0a49818f74f92818e942f22b077bc1c7b070c41beb06cce196e4ac1069d8186114183d00b8643041bef4ef653b92b04183d079d01b7c065b03b2d0a01001eae07ad819280e97e82418f4073682921063c83b2dd20107bf09d9ec440638d0a48941c7506c95fa01de907df81ce9643b90b0418a00ecb64804007aa85063c01bd60a3f418ee0fb57e07dec1ef94b41027ac73506cf81e78073f818370fa001ea91018ef06e57d0c1ff207ce8282007be019ab066b41d3f077ec1ae15f00b3060d9886502c100207de01fe00e20a5d429a907bd909c1dbb0728dea419ab001ea607ad838429740a6a01eae064801ea207c841ec19387c282f281cc53f6060cc182f0679819e8060981d81ac4060a1ebc1825097d59a01901bec06ea01b680609c05b35b406e84c990428106fa1207ee41b36001ea307ac81eab078064d423f30be0a5c429a51c1830060b019e507306807bf819e30608c1c018fd079fc1db3076c41ba9078c41b6173c0608818d9957c9b06407ee01b29001eb207a88606f07c9db07af41dc193607aa819347bb 0x1073e8500cb852041c2f301bab060c818340c3fb216016b9070d14a81fab1007f306c070bc32e14e010a9f0307ea418ea853962b05dc949ddcdad818fd5e74800697f0070c1ad435e6441aa4063f260b586c17bb032bae16811818fb73801fb01946842a76075f0029d89012f20a5d829ae402974527072fd1941b630eb7300a0f108818e10a4b8292c073c41c2b075d41c25061a829d842016afa5b872a041827060a029e10a0896ff2bb61681cae975a05cc818f7caed65a05cc3f5948641063a4007c95d07af15e82c41fa16e60a97418042c42a6706fac1ead078fc1e3d062e432e1ca0101aa3c872a068f258a815752e6075a76e1c8641062d0fd405829680a68002a195810a8c82a66075b029654f8072c10d81b340bc72100a76220402a1898107fb42a32073e15ec2835074b02a200a5ffa594ca41077b5b981879f9653290418370a48c1e7e07ae029290648818b6062e0294c4201060f82a084201062b1ec01fa30eca53804fb0192f0638c28787b400b8211046063ca9721928175c864a042950820100c864405af86079a97999e56991811841920008063e5ea418e76733e7fecb21904193606498032e494107cf81a6f85cb64a04007e801b39753b91b068f210a8107d895fd0fd9c8007f8c1f210f5541fab219f18f10f061d48018fe1291429d906010b76438042dd90a01)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x10f400cb8320418a00fb1ab073b0287b065ac4bc1923074903d436fb004f1b90013b7a7004e819b7004e41826004e01935004dc19f60018bded5f64b040134066900133cb6ed4b04013106aa8026cb65d42b04026a0618002694be009a01c210099d94ae46c10099594a506c10098c182c0018ad0739c01257260098018abfed652904023e47f008f76e194a41008ec1d640018a5fed64290400628ffb58ca410018a1fed53290400f853800187e061a00061f5ffc0061f15a0023006494022f078d80061e41e37003c7fb2e4241001876060d00061d7fb54c241001873060900061cbfb4842410089659484241001fac0eda75804007eb818b7001fac7e5001fac062c8007ea81834001faa063f0007ea04d4007e9003b72801001f765ab001ca500dc98004007e8d4f0007df803b69501001ca000c985204007df802a59581001f7c00a965404007de802a594810029e353d001f7400da94704007dd9ad800a6fc026191c10029bf009764704007dbc02a5c881001f6e47800780fa801bf00a65210401bd167006f04d001bb00965210401b900865230401b700654260401b500654210401b300653240401b11a4006c0019485c1006b8cac07f807107eac2aa2076a029a1534073b11c81b700ca54380429a20a6e9c0f775e342a73075f45e41fb050187e2fe062301c3368036e1c41 (cond (Nat.blt j 36) 0x10a8ac1ead0a498292006ce41b65061f98cc285c7a8081ae77ee0a3066940737182b7e114dc182657706d981a280a2ddccf6e9c864183ca72a0400a3f02ba507f0ae07cac4d0206fe4806d8c1ce70a2d018e20029251224b6071c0853172f0689000a3e8321d0a010087422052801a210085426041b2e72b08521080428ae07906cf42a1ff421d50e0107c901bf212d0a3fe0f294a814af001d2c0acd86142b660ade81ff007fb028f90a3dc28f36a60e906ff81c201200b70a506ae029350a5843fc1ff606cb81b300ace9ef03e8193456906ad02826062dc1cf80aa0c2aa550036550c10029fc6f97b91bb063cc28ab7a51b8e97f64b04c127778002b3a0ace02b28062b419a2066adfdc18ae1b807fb01b3606cd01b2a06ce028a70a2842875069e018b3181cf43018a852306ca000acc42aae0aab02a760a9d04c020ace419aa064bc182c07fac506cac1b372c287e52206c9c1f650629c1cf3002a750ad881e2800a76320402a18d81064881e3a5ba0aaac4b58902a710acf82b72079e02b2e060b41dbc0a4e55881c601e812c0a2c428ab078e01b2606ca03c83c42ab43a60d3fc808196f0fd001f6307f941cef06bbc18a30188888028a30a8ada0adc01e76060ac29370aac88b42a710aaa44ac2a6f076e95801c3e1e606c98287906c903c04b04b41d2206c881f60077aa1ee50a81 0x4197a065fee175d2c11680118c1cb90ca5428041ba200ca75404006c0aeb02be007aa02b7c0a3b419c19bd5c28ab3c296d0a2fc1c221ea061b01f20281ea606ac0707af01eba06af81abc4600a7ccaec5068b9294196b46e0ca865805ca81cab06096ea188641069d81a722a27ac06fab1faa16817fb001aba0a28c2ba80aef01ea47e74b872506ad9fec1c640ec8648059f0006aa81a78073282ba60aee81bf206fc01bee0a4bc196542b5be068a10a9f97f6d886413b7a3cb62a042963001eb90a39029360a4c01b6906dac18ae6630ca8748042c01ac1a247220818390b20a7a42bb800506d94292e0a2801ebb06bcc1aef5a50728c8ac1f3706dac8a0029508810a2f44dc029d0981169068d400a2fd92402ea1c010a1f019ae0a8e41d630adb5d702b7d0aec41eb70a8a53a81828063c01def079dc193c0a4c01b6306d8419ff066e018e30eca748042ba8dca7219045a002a1c981070b14ea1ca8116e0a680297416f07b941b610658019620a906bac1ae757d071ec2950c201222437610a041b6113012d12f13112e63706000187f0ad996542b760aea81aac0a5842836070b03ec6d01836076e01eec07aa01bfc06ff8292107856a101e704fb0a38c1a6a0608653a1ce810a3e028ba070841834060bcbcd7b0be003a5514107cc82ab1774001aa90a0cc293e070a4183307a9428b2)) (cond (Nat.blt j 38) 0x41baf66807edc1a757e7061f3fa5842411ae074a1d0a8841bb2002be90aff41ee50aee42a42a110a3984c0a0ab902a3a0a7f029760b606aec1aeb0aa942cd7ec89c1ee10ed8648056a5bd4196f0cb8648041f3b7366ef079941f670ea77007af5de43a9d0a01a7cb64a04206bec1c6b0a2941ef70028b50a38d1e01ce42bc0c20608d3d01ca04f3002abe069952f19336011d82bb60aaf5d85cfc1aaa069901c2260183433506ab828b569dcc31d50e0100807af82bb007ae8406ec020a40c19f10029720a95a067d06ed59bd8c8007ae0206eb81eb20a5c4607e0aef82bf20aeb81e34076a01ef606dc01965065f829c1f620a6b42a41ba2062c58ec2b607a373e001eb70a5c050aeb41f41f02bbd0b87438042e1d0a016e80af9c2a710a507bbc1af10aaa01e6b076941c6d06307f0b90a40a6d819ec06e8c5f419a33419a40acf42a340eb73b00a4302041b2877f46c0643419a817d062bc00aea41e41e0e0aad01fbf07acc1b7f0c1d01d6b0a6d94e1d0a8100c076842ab207ac4296a0a006df42aa40b5078b41e670ff0a9d42ba70770760aedc2beb067a018828b6065d819f2063f42be307badf0a6c81b7f2437370ace46881c2d07bb418e20e5069b45b83fb2120112323d07cb9606d0e606e0002a1c9011a90afa03e403b2a1417784650b30e11ad1898f2a3596c106f8909d84281 (cond (Nat.blt j 39) 0x41d6b074d41eb1006210304018c40410a5881aa306180a1a42eb07f8460b95fc0053216061654ca811f30096537041a6306bc819a6181b3006cba972e4e81061ec19bb0c1bbd061c01eb300b07f802ba45780668c2ba60aee97f44b44b01af006ba019a40699dbcc406cb81b2c061e819ba07b801bbc0a1a01eb2235061bc1a380feca58069721ce810071257790619d8a80181ea60a4d41d6007ef02ba20aed828f70a5ac296506d981b6a07ac01fa4068f41a2f06ee01bf6067d98900146065b83b590e010abb400c5b80085bc0084d80281fb607f88297f0c28f1082f019795fa06ee01a2d075b01d680b0a84884c41b6007fa09f0008907ef41ea106e8c1d6b068b00202be207f80297d068d41fbe0a5ec1fba0a2902bf00b0902b2306c981be00aa98292f0a2c1bf41bf60f207e13f182a04804bc1fe60a954380420acb82f42ac0182b2106c9028ae07ef8297b0a2882be0068cc292d06fd02bee0b0881bbe0aa91bec1f040a60fe12d07f901b600a706f882933065841d68130075982aa60a6841fb87a30aec01a24064f81db00c18230b726b262752961b0429340040abfc1b220a2b01fbc0a5e428a00aef81a310a4ac1bf20afb02c2006ef02aa26f907a00853260428c3ec4a81fe106cf42901bbf0a4c0193e075944b41fb50a5f01d6306180197a060b02a5e801a21064ec1dad 0x1182bff067fc1c77071d4806b8c297e062801c3f06dc41ab212e06ccd1cd9e4bec29727bfa5cb63a045cc4fd8ee50a810779c28e1a7cb42a044c4006c0670076434042bfa10c0accc4f05905c41a6916206f88193c00d9633045b418e8074d419e206eb41a72068e419a606a901c39066902978069aae1f50ac10019c18c9077fc48c2b34078fc1fe50c4904e45b81a6606e8c5ac7071b41a370b87218041aa106684006306506606112107ab419f70a8982b3207f8c7802af7078844801e3d067d41dfd0b87318040366114113a14dcc2e190e0173d07bd8286a0b8753804a88c5d90281068c08981a7b27d065ec28b40adb41a61601c66164122068fc186b7f7061a406df0c3ec2b2c078dc1fbd076bc4f81ef30fc0b8642804071975e07fcc2bb90afb41ff7069a92d019ee067bc2bb70a4b819b65ab2c6069d18842a28141b7d06e841a66069958ec1c2d0a5b05d81e33db87419041dacdc86419041eed13a7f8069a81a740f6077acf9d3069a697258e81001fef0aed42be9069c04ed8e98986e00641fee0aec969819b10aed070a7f42be862b0ac9429ff06bf81af606ab258c84241665066c41a70061a0306ce41ee1441be9864b91b041da60161e806794283f06f9c019040010a1c80501fe90aeb568419ac0aebc19e500a76300429f70af8989419fa0076302052a019e20a1b41eb3))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x41a63065bc1965202b6306adc6806d41b7706dd41837081ff907cec1f3d075fc1bb7062a800a68c27ff06dc01da2529001b751701b40a6896f01ac3e4b06c954e436bb0638803faa141341bb20aa17b001ce9075a41fb1a6cb94a0407e2075d418f907fcc006fc01ba2db87529046b41aaf002ac2a88069e88941da82c1ab707ff1cf41a3a0640a5ec29790688dea05fc036e194107bc41d75075e42c7f07fbdecda98a9dfd8036504c10a3f01fea06b883c03aa1960106b906c41963cafd98a052941afa771564169060843fae1e01074cc1a386afa7cb65a041b6806ab9fb40741941abe082972067f01d6f075cc28f77ad0028c306abc1ff40b0e9edc2c38081ca0063b81ef60028801d90c8106ab41881abb0b2b828e00076416041ab1276544f560b0bc1a2f533354bc6b8c00762100419b9da72109042c2700a8736041a321428e6102b6906ce81b6006bc01ab57f00eca72806192e42c17ea06df05fc007907a0a1fdeac1abc060d42aa00738c1804d02a34071150941ab2001e01e487aad96fd4b042a7e0738c1ce1132a5cb73a042a3106edb86409050841aae001d41d149068c3aa1d601527241afd541aae06a9419b00688c1a74145dc28bd0c19b30a39c4ac4d41b750fca758053f96fc1aea62f002b3e06d9c1b3506b95f953f539df841b7300fdb45045d42aa3077a80070 (cond (Nat.blt j 42) 0x11bf0a0ec29e677157b26e1cefc48428751f80cb8628041d41b210a199e9c2d8b1c50c19b006cbc1af876406b901829061e01874061ddd72a0a810a6e1e8000f00ac0699c6f029f10a78c29680a5982964079c86481c621c292a00ba847041839077e56f01d29064d400f10ee0aa4c1a651ba0a0d829e106a81db15d89a4021509013b9183b2a16010b3983e8286e1f10a7b41bc1afb0a1802c040a59029620a58029320cb842804ddb8f94b041cf8060d019305b7001b2606bbc1abb06080186b061a800e80a4343d8286a265068fc6d028300c2b044a009247f28fd0296007cf01b25003a839c28cc00cb8620403b2a04147d4a000eca83043c828660a6dc02ea18c14b70ea6428048fc1a747600a69c1a391ae0a78c2985fc7882826ca8d94b0729b652c10ea8428055a82cbd0a0b42937a82b91b050881afb653a82b04fa400be0bf0a6bd7a470a0f8283c066b0283806bdc02190c8117c0a08d9901b7b0cb6438041b720fea878043aa10e01077996f0182aa8cb94a046dc00b90b80b6641ae50a0a88cd606aa01ae13c4b81bfc3051e5007521205ef41ab887b642a0420b2b81ffc0a4a828fa6b8067d81c36074073c81cf00699d4b41b2a06dd018e706bcd32b5001da117f062a85b41a6652c06bc81b7306ed45f45dc6e400b5541ae10a099206a901abd2c806fe08a44a9d9c31d90e01 0x10a5e01f7c0a5c82ce406cf039d88601a5cb43a05db2d0a810a9b8186b0ff06def2bb61e81402a71061b880a7ac02c2c710bf0e706d8020a1ac4072dc1c7f0a7d02af6060bc1f77069e80082a630e606cfc1df01ee063e55ec1b6106f8801230e5067f81b3e241efb0a8d81fb90bd0a7d01a63081def077a4d981ab506ad01a7c066fc1b7707be41cb5064d02abe061fc1d6d1e5068c889c8b47ac8d81c63068bc1af1003901b3d202c6e0b1c80219504107be42c6f0bb0a7c828670a19419a00a18c1cb3061b8fac1cb12256b407dc5ee46ee9db252c1a76b94b04186e0a7901b731670ca8538048841f7006c882b6b0abc54e084281c76ed4b05ea4187c2800fc0fb0b50bd0a7b01aab07c06906ca0286d7ae781a7012721ddc1c212621fe1f21e50a1ec1b710a1849d83068ec196d0a5bc19b706cd81aff76b06bac1830063a06d4187e061a829e07a106dbdea01865271fae1a81061e800fa0b3701a6e1e30a0fc49428791f01fc06aa5dd41e81b260a1ac19c2ec1bbb1423c4003d8296e0a5b01c6c0ca8428041daf06dac1928003dc206406ee01aa606ee82c19069ac780283c1220a1d87b47e5dc830a7d41dc1b230a1a1ea42e029e7066c81b3106be9d981ae6060ac187a061d81879060f42ab70a6ec28627a3076b84071a81b6a0a0e018651b1003d818c1bb706a941bb90af601a6a)) (cond (Nat.blt j 44) 0x106aa8b9e53550a81067a018f026d7e301516850d0a2c01d280b580286c067e41b380a9fc28e60679401674cc068d452ac0aa91cb4ae02067e01b370a9f81a7b00598b4c588d10aac2aa372c068d0b841e64072b07c42aa52792e76f40b489aec2b3f0a29052e3078c89e01a6f063b418fc7e026e26a00d65330403b5950126326b264069801823069841be2077b01a3b068fc1a3c2330058c4fd0201a312be00d654104afcb902ca32b72b8064dde84fe019f40aebc18e90b1cc9fdef09a8036545417a726500da533040364844126000ed525042b2b269ba5d42b041af80060a7b80142a6c0040abdc00c2be10020af880101c3f0030b0e40082c3a003d83b9a408078807f96ac1ae906ab41aea07ca82aef075f840818660a9cc1bf2064a41b71007641f2b0a99833760ed077fc1aac077e42a243f706cd01fc1c73071dcdc81b3c537621a0400f3141dfd06b981ae75c3ac1aaa07c9c2aec075ec2a6006b8c1f2906b881ba5065881ce3077dc2ce3341a6e06d8c1d2110ce0fa41c33fca7649048847c803fb298123373906dc81bf30140e8081dfa06a9c1ce007c901f2606afc1ba20a4b8292c070c8197e127065cc498012b4c2c770e72429a306100b8741041f240aee82c780ee0a7f428720a680297e072f87c41cae072981caa0a7ec2afd0a9d4183600db84504182ddb652c1069fd7 (cond (Nat.blt j 45) 0x42d3807fa01d7c06bf42d3a06bfc1be16fa06f9429fa0a7f829f4078b01e602f426c767072b81c74067e801a907306e076581bcf20ab41ae900ba876041fe80b29402a1ccc16f7085bc1ae406f8829fb0a7c42d6306b98bc49a5d901cab071c419f7006981c81ac1b13102d3814aa81ae60abac9a0bc02075f81ae506ef42d6206f8429fa00698b486941b81a81c42ae8066e02aeadba7639041b3bdba7629042d3506adc1ae306b801ae507bcceb41bb2188f81f33066a87065c5fc8017e06f20d0683c6881ac19c1b8af8036991c10b1e0035d91c106b80036908c1076a499c1dff0ab902ae20b4c419b206f881d79075dc2ab606af01ae106acc1eef3a906ebbfa59064123907cb819a5dba741904196b7ec0030b0800101941afc00306400eba8404014406aa00102bb40030b4b00082d3d005d018191c2bab078e81a6238af01a300a790206d901a7806aa02aab005cd806016f182baa2bb078e4d068bc29e306984bb922f7079c4bc01e3f2a5063e82ca42b026f7ed00d95330532760acfd62e42e50aabc19ac238088e8a941cb8387f41a6a3c1928069a49e41a6e06fc000ace08c002594c410cb65380404d916f16e6cbbc1fbc06c942d660a2d8025909c10a1c41d2d2e40779402a549412350ba143070c81c2c4bc06b9819fa0a2f9ed403fa61010668c28ab0b1e87a8016a5c28e8 0x401020b0c40103809dbaf94b0400c607dd400900a9a80082901c320027c906db400c2e8286f0020b90a7880096105067a80082fc1e6a0060b60a3d40181e44067b00141ced0040aecc0107b84ec0142de6005602c01a2a004441d6c0030b0800082c2d0030800ab1c2b170a5f81f2606c942872001c890ab142c82a9a70864b32d77b070803a1486010a8d02a3885a942a0616e50a81079901e620a7901fac3e977e0729019b9073993f0acc1a220040abc00101b43a14ca01006541cb40074403a1d5010053c1b310047d2d400c285db000c2d680030620a406cac00828c1da800407a07fcc011f1b575a643a040102d600040aba00182b730050aec00141cc1e81a2b004071cc00c2bb10020b28001aa1a6541bd40750725c1dd02e606ba8a24ab820aea42b6b0ab84be41da4))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
        exists_eq_left, v2526, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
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
