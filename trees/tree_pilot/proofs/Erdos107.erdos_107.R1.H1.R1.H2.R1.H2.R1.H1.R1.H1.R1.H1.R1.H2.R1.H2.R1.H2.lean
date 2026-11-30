import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,false)],[(1110,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d084210804013b07421080401360a3210804013408321080401320732108040000004f0403fb7101004cc03fb6d01004c403fb6c01004bc03b6e901002cc03b2e901002c40372e801002bc032ea581002b4032ea08100600ea98404010032a61010000000fc100ca9800400a400cba740400a200cba720400a700d98750400a500b98750400a300a98710400b500ed9650400b300dc9670400b100db9670400af00db9620400ad00da9670400c03b6194100d0a900d98610402c02e6194100900a9861040680325d94101800a97650401002a1d94100000003c106800987650403c02e6144101000b97550403802e5d441002bc0321d4c1002b402e1d441002ac02a1d4c1002a402a1d4410029d8009875504008a002915009875304006700d965704006500d965504006300d9653040068009765404010032e910100000017c100cba42040180261d1c10040098745040000001f040261d0c101300d96430403802d9500100c00a65420402802595101008009654204018025950010043801d951010000002fc12c01d950810000002bc100d96330401801d94d810040076526040000002f0401d9490101600a4321040500250c84101200843230404001d0c8c100e0074321040300190c84100a00543210401801d0848100418010c84c100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x1005883b725e01009d03b6e5e01004f83b721e01009c03b6e1e01007d032ea1e01009b03b6e5601007c032ea1601009a03fb6d201004c83b729201009903b6e9201007a03f2e9201007983b2e9201008f83b6e5201004a03b721201008e83b6e1201006f832ea1201004dc32a61201008d03b6dd201006e032e9d201006d832e99201006d032e95201007a4329d5201007a03b595201007983b1952010079032d9520100788329952010078032595201006f82e595201006f02a595201006e832195201006e02e195201006d82a195201006d06f831d95201006c86f02dd95201006c06e829d95201007c03b6e8e01005d03b2e8e01007b03b6e4e01007a83b6e0e01005b832ea0e01007983b6dce01005a832e9ce01005a032e98e01007803b6d0e010059032e90e01002f42a610e01005e06881d950e01004f832e9c601004f032e8c601002d42a60c601005e81d94c601005ac1d90c601005d81d948601006a432d086010069c32908601006942a5086010068c32108601006842a108601005fc29d08601005f425d08601005ec21d08601002170005e04d81d90860100216f005d44d819508601005c02a4c8601005b82e0c8601005b02a0c8601005a829cc8601005a021cc8601004a84d01d950201004c81d94c2010048c1d90c201004b81d948201004b01d944201004fc29084201 0x1d9843290403a7b9843290403a5db743290403a3d9743290403a1c97432904037fb97432904037d32b987432904037bdc64329040379db64329040377da64329040375337d964329040373b9643290403711b9fd5432904036f1b7ed5432904036d1b5fb5432904036b1b3db543290403691b1da543290403671afba543290403651add9543290403631ab2ba98543290400a9dcb96190400bfdba96190400a5dcb95190400bbdba95190401a1db5431904007fdcb921904007ddcb62190402f5ed962190400b1ba9621904032c2bd98752190402efd965219040073dcb96090400a9dba960904006fdcb95090400a5dba950904027ddb97509040069dcb65090402e1ed965090401b3fed54090401b1063dcb5409040161ba543090407f72e4824101ddcb6209040073ba962090406772d4824100bb09f661d4824100abf65948241008c661948241011dcb6109040067ba961090402a7d96510904027198731090402772c8424100a876588424100af83fb6ea01009883fb2ea01009806983b72ea0100ae03fb6e60100ad83fb6e201006803b72a20100ac83b6ea201008d83f2ea201008d03b2ea201005e03b72620100aa83b6e6201006a43faa62010069c3b6a6201006943b2a62010068c8a032ea620100a803fb6de01005a83b729e01009f03b6e9e01008803f2e9e01007f83b2e9e01)) (cond (Nat.blt j 4) 0x1427650a0404a1217650a0404b6432650b0402fc431520b0402fa435210a0402befecb7690402befeca7690402bcfdba7690404241f2dcb9759040422dca9759040420226dba97590404a11ecdcb875904047fdba875904047d42efd9875904047b42ced9875904047942adb987590401e2fdcb65904043afed96590401bedcb96590401f4dba96590401badcb86590401b8dcb96290401eedba96290401b4dcb86290402781b2dcb7629040278dba76290403adba876290403ab3f2d9876290401aadcb95290401e0dba95290403b8db97529040439dc87529040437db87529040435ba875290404333e4d9875290404313e2b98752904017adcb65290403f2fd965290403f0ed965290401acba96529040370d98652904036eb9865290401a6dba942904016cdcb74290401a2ba974290403aed9874290403acb9874290402a3fed64290402a1fdb642904027f160dcb642904027ddba642904027b3b6fd964290402793b4ed96429040277dc96429040275db9642904027316cba96429040271ba8642904026f32ed986429040166dba9329040164ba97329040370d98732904036eb987329040264fed6329040262322b986329040263db9532904008df002603b4365987532904023eed6532904023cdb6532904023a373d9653290403afdca43290403addba43290403abba843290403a9 (cond (Nat.blt j 5) 0x1879653a04057a879643a040471b64ed2b0405e8430543ed2b0405a8d96e52b0405a6965db2b0404695a4964db2b0405e0643db2b040326cb7d52b040463b64d52b04046157c964d52b04043ea63d52b04043c578963d52b0405b4943d52b040439a64cb2b0405b0a43cb2b0405ae3f6543cb2b0405a9875c92b04053183cba2a04042f64cb52a04042d64ca52a0405a1875b92b0405a2a43b92b0405a0843b92b04057e743b92b0402fca96b62b04057aa43b62b040578843b62b040576743b62b0403fba64b52b0403f9964b52b040570a43b52b04056e743b52b04056c643b52b04056a43b952a04056843b852a04056643b752a040564743a52b04056243a952a04056043a852a04053e43a752a0405394ea875962b0404a0865962b0404e6873962b040536843962b040534743962b0404e0874952b0403b7476864952b0404bc873952b0403b2472863952b04052a843952b040528439652a040526438652a0404ed524437652a0404e4962d51b0404e2965d21b0404e0963d21b04027ca92b61b0404a8987b21b040360543b21b0404f487a421a0404f273a421a040469852961b04043747e876951b0404eb47c875921b04047a873921b040430863921b040476879521a0404e4474879421a0404e2839421a0404e0739421a0404a9437651a040435852960b04046a873950b0404a3 0x166787edb6a04052ea7ec96a04066387ec96a04052aa7ec86a040524c7eb86a04066fa97db6b04063ba87db6b0406396a0987db6b040669a97cb6b040635a87cb6b04063367a987cb6b040631a87c96b04066f62f87cba6a0404f6a7cb96a04062b87cb96a04062987ca96a0404f0a7cb86a04063743ea97b96b040623a87b96b04067cd96fe5b040438ba9fd5b040678d96fb5b0406b187fed5a0406af87fdb5a040430ba9ed5b040628c97ed5b040626a97ed5b0406a7c87ed5b0406a5636987ed5b0406a7c9edb5a0406a5a9edb5a0406a367f87edb5a04067d87ec95a04067b62c987db5b040679b87d95b0403e2cb9d65b0403f8ba9d65b0403becb8d65b0403bccb7d65b0405ecb97d65b0405eaa97d65b04066bc87d65b040669b87d65b040667a87d65b0406655f6987d65b0405e0a97cb5b040661a87cb5b04063f5f0987cb5b04063da87c95b04063b5ec987c65b0405e363987cba5a04063787ca95a040635a87b95b0405b03b6a97b65b040631a87b65b04062f5e0987b65b0403b0ba9d54b0405bc987d54b0405eb374cbd654a0405e9cad654a0405e7bad654a0405e5a9d654a0405b2987b64b0403a2a97b54b0405ae987b54b0405bd37ea9b654a0405bba8b654a0405b9a7b654a0405b797b654a0405b587a654a0405b35a2879654a0405a0987d63b040370a9b743a04057c))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x100ed9550549c036ea4416f200da657051cd6bd3fccd907a367762f0633d7d55bc02ea158172b0cd9c79dd2594a8163d00f9dc52453a87a964a058ec842dd354ac10cb7438072ffb5e81cb7fe5b055d74e52b047b6e35d0e81118fc06780762108060ea58a8147c013c4ca02a5d0e017352a343e32f3bb413e14b8cad16d8a802a10c810a84318046dc9e57b92b0cdd9b98a82a590e01ed52109056431650b06e1354ac1ba4d52b0578c32e10e012b1cbfd98a072ffb62810b73108043a2df610e81fe521090761394ac1013854f54953bc5d8bf1be5342f2eea3552c15fc243fb66201bad984a0432469c9a4db7b654824163501a98f909d4dac957c849653a04ca82a10c20123b437520a0404b84fc2909ae9f552c15f37664e52f253316c3e763f4b94f533e1660a87438049bcfb8ec4d0a8731804183b5948241ed6521904c5d48281437521a04290c4201012bd4ac591b9d09d2d4bc03f2e62014f26364b04ec00ed655072e7b56c15d3a7b954a043f2dd2010fa743804f840765caedb9a040763caedb8a040761caedb7a04073fc9edb7a04073da9edb7a04073bc8edb7a040564ec7fd6b040566a7fed6a04067b87fed6a040560cb7ed6b040560ca7ed6b04053eba7ed6b0406a5c97ed6b040671c87ed6b040729a9edb6a040727c8edb6a040725a8edb6a040723532a7edb6a040721 (cond (Nat.blt j 8) 0x428f6e5cca413ca012a978565a53f43264ccf8ef0cb83ea5d201a9fed6a043c03adf8c32d0c20172d0feba48041d43bc1cc1e43c52a4182e3265a70a27730076430053998bb6e994a415a75f53beb4d983a041e870ea0a9731804ee3b65cca41622b8d974a0612994e810b843080402f90730e70843108042a0c42010608612a5ce81eba8329057e805af115e41d15cdebc8a88a18cd9ccf88bd0bf0bc802a5d001ba7d65b057f405780deb07848e42e1d0e01015b8e941fd1088dc1c9ab80419f41802bcf982b5a0fed978055b0e8c1f55c8ed446ac0b7694974d52b04e985d0590281985bbc1e41eb6e588641010f9e85385bd15bcea83fae62015681f74b60bcb96ed5b0432e592014ae0a8643804b136ea1d241383faea201170015896c8d00ba865072bfb5a814270ca643804007e44b0a07764b653e5643f162428025948c1db9652904ee44d6a32e5a810ca954804321d0e01cafed9a061ea552810fca8780402480773bc075cbfed9a054d0dac1954e97d07f4e8d9d03e1d0e0124021d0d01db97429042e832e5ce0107d07e33907521080481ca01d994b8d95f5366f8390d91f06ed991edd094d00d652504ef01e81ed7b47d87f0df19b41e021d0c201087431807b65d0a41365335333620ed621090421cc420100a983005ce588681839621a06e365ce810b8310804053e73a 0x50354f11001f18adb9d80770eb4a24c186c5337330618d473556f55ad52d12d81861101b81902c41d0c42010ff53a56606900a874205765801b911ad4c1cc0183e73256c061ea92e54e810ca4318040290c4817292c5dc029d0cc1a7c964a0599402e9cd810f406887b954a0448c3fb29e0100b8732059aea2e5928100ca844053d32bb66281017edfada8c29d0c601714d93c4b18c34e3d05f8452001a97e5ad41831fed652905fa1481c81c894f002a590816a10b74a04a2060b5fc4183c00a974205cc03b61d20167d06281c00dcb95050dd1ac18164eb4c3aa1d201eafd98a043fa9d2012a1ee54e8100db8720432e1d20100dcb87072fb66281dc87329057a43b21d201ecfd98a040653c1bc1ce1ffa54f486c1284d029cc42012fda73ed2b0559ffb484241539210a04087a653a06ea1cca41797a000b4127d953109046ec6b69ee54e815e90ca731807b2ff66c11642406f406195ed1a0ca9648059d4182b0cb954804e00b965104e43e5e712c1a44b05e50ff0e873180772594a411a016e0ec9648043fb2a201fdb652907b3f6e681012c56c83b1d34d953d0266c43b07107906701970d9018380eb5ab3e25b13fa32c3342090f80f90fb0d2eeeb65d2810fb0f93853c4077016a4f81a3f83321873625c1f4ca83dc1ec2843e43d818360e95af3ea7342450760cb98380432e5d201)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1b93d21b0406ad0e652233a7b106481567d40772926214183ffdb962904036d94c157907c749653a04cf43a06e83a48f4967801aa43888f9c953f8cd9eb418fc459e4c0dadda856ad5a86e42f08f0aa08a99dc40e0dca9629041e451d59400e06773f43f00e51b70ba2f42a622800db651053d42f41dc8ec8e59f19d055630e5dc973290432a5d2011e10ec9748042e42ec00ea0c97318051e87d99fc3fb26201ecfdbaa0404af00cb96504f993b06b4ba8067c0b54f13297a0063bc400dba95051d92b8bd038cfa0f901b02e86ac2e51e8566f019e82cded93bcc9ddf818ed00ba9630486bb6b76bd4744ac0e13be3e60b80a75208041ac2d9ba32e7b5ac10eb068002bd9d9da1689ec9be81a018765664e76e8067385061f1ae1ad1ae82f03fc3d429061e70a311de84c018e974a653a076e9cca416e4019cd6c418797af6f74e46b576557f00ba94705ad83ec3c42803fb292010f94b06af5617614e4061bc187c57513b41a941f002ea11c1a8b953a042e10c6015666c32a152010ca8318076ea14a41318520a04073b5750796ed0628de959061c8407a0e807b0f24b86776611a61fe56b56363f12316007d133a8c964a043b2a1e0101df18b9e896061bdba94d9cd83b92dd2e418647385720628001508041691c12901e43062e018b6087420805d90312e17e281bd9e19b863c1c8713b 0x1fe96529041983af2a3a5ac15747a701bf04d41854060e029020a24f752f5214614690a522f0ef23116a76c5f046717073e0600ed0a601bec18375700a3062e418135ff481fdddcac1bc49061e8ab8d0f1dc9731905ce594681276fdb65190579b6d948641081b84d40397e2e5cc4241973b21b04d2296ec23107256112c1aa0a46b43e5004b0a76f6e306198182f56860b5f76d4f08985857a43b6a12010eca84804ca09f83896ff2a7b5ac11fa73c01bbc4a0a91dac1dc1cc182b564062b541d7cca8802a1d1010e41e526b1250645bc0bf1f8ca8ed6b0510ec9848054e53c49844907fc1f08869325ce81016d048dae9ca0182653f3c01d0c4815ed254e0ce0cd0cd8db9b851482fc78018680619864e0db9731905998bdcc0a973080401d4c0014311f0636256653d21b043a806e406c243179a4b973a053d07e10a07d805ac7fe5313315371c01d4c481009731304242517f1f362c1f53e701afc3e1adc19dec57ac18f966d62f4f062a5bb4ac10ef0cb9848043edbe569079cb30d1f20e23d001af03d5eb97a018f67f80670645313697e0176064bc18c185ab1f0ed599a98b0f85052b32b3273296b40ecb9880448c2a1d06010ca8748042a1d02011e857ffecb629072dbb4ac10f5060d4da43d3b2a58a41749531a05d254c281063531620b054d8842811e6749310a042d6932e4e81) (cond (Nat.blt j 12) 0x11e7109edcc6482c17256f14640db87480458458858d6adcb0194598006a7e9062842a81f4e6677731ee060dd9c44ddedd8d59a49e86cc91300c02a1d0015b37b44db7a2018b02a01ecc661063ac187f0687e75b66676657711ec633060d59bc4d5ed46c473280ab1300ac27866376f063cd9a478818f566b1775b40076312043f2d9201488fc5bc4f03fb1920100ba87705677d43e0ef6a911d248428101e9dcb46a068c0175a4c963a0693194e814bdc65ed2b044f80061d1d7bc6ac5ab060a99905a01f419720c5a46dc5d85a878569dcc09d4bb5695cb89ac5b09b469818f816d6320ed984804b985b81885bc1b439c06fe16f6c18f81297a635c99dd018727ba5a90ed974805894186d1bd07a0609d9844a94b15815d05a6a2e5d28100b96420418f322a189a10ca92d94e810700f467c5a1973d21b044dc3b2d9201135cb9ed2b040061a937b257f5a1073066632261d97310905bad5e212e5ce8184c973a05dcddc55c95c0498a12812b6f10018e416372a06198f7ae064a83ec9f4036195c17fb6350fb77b0096525055e55ec1b41818b0187f0ae16e5611b11a7208edb98c5d88281572dba752904025880c1063e9abc036a148142100dca87043f95a04803b21ce016e812201c85fcd8b429c6a83ae5920117f061dd5c55cd7c08d45b97d17c85add88591da84b803fae5414fe0af 0x43b290e0100cd018ef3b4409c8b060bd081e9de8c03b2e541ecbfd6b047885dc9521907f59486410a9520804edc057c739521a07f5884241b95d62b04000b6525042c8457701ed50c25d2d8ac10b01bd5751bedb62109043b25ce0126300c917e08b002e594c11b25f11b92bf3373351b87781ba1b6327019a819b700b964305ab98d58cd8a4794cd4abc8b03a1d0e0177533233e3201b32bc6263241b51b701d9999c6dd656b062e81932060810065f8197c5ef2260776f21b216f6ba09aa878c18b82ad22a23156d36333533733b23b76077276e5bd1ac1e41b47fc2ef10ae0183c2854ff1868c0097a0601d91df06d4d12416e7ee062e1ff88907ed6ec197a6b8065f05b41930386c1bc01d545692b02322ab22f73e36133323976c1b21e22ed7fa0ca743804ad418391dce9886814fbca6ed2b045f807781b125cf818b47fa5eb17517306212016a7ea1f76ec415951d5b881aa10e486c10087436048cc32a522f065a4ced595d985ec6f01c53dc183473a651a0405273377f6535743921b05cbc59829d44201437510a05f841b09f1d844f007387f2062b0192400dcb970468c691d1ee6e30685e063f1c5f5d8c180cd16f89f9d2d94e812a20ecb748056e16905b50dd8868116b009621305183fb24864101cc418a5060ed9d42b82859b41b9fb56f16e920097435059999a818f07761f1)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x418b1062b418b33c0372d9c1136dc652190418a74ae47a4784b046e7770a94308042a1c82013347ff532dc94319055cc187000c9840045ac4f088dd9d6d82e1482011049431f70781b0ec8fd6b05fac043942f1ff008f321f54ac1435fed5219041ccfe01883fb2120100ea8de03aa5d2010080a00b5064e58b88ec4007652104cc02c6e594864176b061fc066763d7f200407c0b132576b66653e5e87f162a00b9625076e48424163a0a5235008bc1932079076063e82b978cc949b0a881e0abcaa57ccddcacc1d0187a061d8f065dca17722c19f9918c5b04801b879d79449cdac325d0e016740ca9738043f0aced97486c1c96ed2b047dc022a4360a9064b57b1890b98f068f99b1ab041221e246a062d5775aba5d62b07fb588641010d4562f100064a4bf098d7a8607006d06f06b061c4db8a989e418f123fb2a5a4143311ef179d8b4b850e5482812432a50e01665017a10d85ac880000cba8004de90d18d801ff27242b27f76e0eca54805f8c19210680652f406706306194186907d5b22782a23663e4067fc18e906599ecc3b2a0e017ba13d5bd2b9009742307725d0a41068bf72a4ca416c9d4fec9fd6b04a5af0c9e06c5627f275a8b973a045a5ecc0066c44e50d729f596c142a283b29ce017b000a94300402a5cc01fecb969050e5886811e9300063cf72948641210e94828142c (cond (Nat.blt j 15) 0x101d80ac17068ac19b30615242ff6e86ea12f66421ad8c0cb9638050c42817e58b49eee57b4ac1c8eb96a0418fa6ebba86529049cc32a18e0123b23f01ce819ad6d3f85a81833061dc7441a25069bdeb4be5dd44a58f81d8c42011f72194a410ec863804fd58943a9d0e010773a700b9525040060ccb553e01a697a70669cbcc99c187b061f50a08cdaa80060c86061c0a0689944f7069a1e9819a62f276e122637063d018f2206c1aa4e908c8196a00a743404187b0ecb878049ac9919f7721d0a41738621a04594027e14f4f20698de8419a1069948d8bb4182b38ed1088032e1c016a322c003060cd0a0197f353c1ad019f700fdb95047909c07f0bb0006184b4ee068fddf4197d6b64fe7b52e90f92ea0e01e7061bc18390686ba4e22f7063ac18e77a95ea06087f6c8424100db65504ef0ee86a95cb2b043aa552012ebeafdb9a043faa1e01003b2a5a013f81bb0fec878040065cc2e81882062ec4c0b81b06195ce40142203061a81a290018168866680609400c9b5f0ec065c18196579066bc182806090da18bc4f889c6c418b006290aa08942985942909a800819e900183200dba9304182d0669006c196c0b30b0069a83a15f42f9cc99859060f8984ae4aada6f71a70e51a066b17e179001a287f72685da0b2064cc1aa20e7065ad30097623055cd5dc49d5d438cd8801d48081 0x5ee85b9a8c187c07227f2b30604773f027e781b9d06580ae76ea18a4107000bb424c1f95841ab27f0067c0cf176f5362063a0cfc1ab42a57257b842510313a07d3ee780481f55801ab17ef067bcced66f43610639ccf9c91c981a3900ca8700440fb2bf66c127e07a35b2c07790818ba068d8f07a53d06ab9fb019ec3384dbc4cf81981c01a6472116867d06126a2792b02be2e133a065064e82e818999c18c02e829eec18b9068d41e54f01aad7eb067accdd26f033d0638c1bc1aaf2a072006ae9da1e9c2e190e0132e00ba86706ea3b5ac12f20feba78041929089949d0cd4ae402e307453706aa1f9819e633235bacce018be06a06aa89ef2bae5a811bdfeb9529045a8b954a0402bf062c01a2c07053306a91f8819e232e25b9ccd018ba06606a989ddbddbe4c949c4ad09bc22731ba6fd064c007e306f53206a8df8419e132d21b98ccc18b97f913d2390ca8438048e90e14868101f801b14bc1aa07be066f8ca856e3330062d819f90627f66f36f57a60679821484201670722237066ec52357addba742907729d0a4126c2fe062a49a0ab407819ba06852b7f27a206290466d066e029d0c2017a9a7b964a040061ac18a16c1a2f065528069e5edc19b71746ec6ee77f133668060f4b14ed498c197b1214c18ad6fc27e27b061849e10f032e1ce01db86529058b940648c28ea1ae4ac1)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x11b8294c40063ac1923068069069a402ea54c100a954204197500b954204cc419361b21d9f4e062d019b4063983b2d5201065fe8ee54a81a3b752a0418ad518c03b2552011b013d529fd652090407c18e20602f63b0068e8cac19301ac390a4dc019be5634ffa4b952a0418ed3d018c9ca010c8b067e1694b80186c00ba87605d2194a81a86b95b04032d36a3a04f94eb303d0061932c3a9068cdfdd9c018a7065d4183327d6a22e40f000ba8510692e14a81632066d40554329062d8f88e981a320b90f12f21358ac1121460279325065c54c018633fe66c0018b6327512067b8bfc19241a006ac81aac065e01972062901aec6f7067899acff45d0288029d0c812b563c76e00ca8740419b0063fbf6548241dc9520904036548c1d952109072bf662812e387c954a07fb54824106894edc3f290e0115bcf6e18864107ca4c862a04bc321bb56c10aa0292e18a814a0dc8621904aed19418a42be00206c8c008186e0019f70a556806ae5cb1fdc908fd419bb11cf0aec501e8c29159c1ab87f6067d8d89d6fb3681c9d086418ee141e81a6e1726a706b6f906f4753640e40ff065919c418a9ee18e810019f40a25651b15c187a06ad9fd0d81b6f9366063b01b9ef05c1a9419b806c07007243f2bb1b706a0730658840041419f30a15641b0581879681ab57f333f6f8365063ac036ea141729 0x1061c5ba84064876d948241067b819e80638818f872f6773019322f633d09a8da9461694a04419b43e0675064f118c3980065ac2c42c0e91ba018ff067b4df0bd4cf17801a615a40638419ef006520304018840410648c1a032d0c601068a91f1486582c1f65210906d3654a816a4ed9f65b041a2822e3615bd843961b05180193384b952a042f01a600029c29818f50678c6a47d435b656e0ecb438059ec00649c29029418f3066fc19e3065d47c419759484241ea9fd6b045f829d486010b9521804cce9fb25681071001fd1cc1b01a3936a06c902e5d0e010c1b2b5a110192c064a0d99ca4806e42474b952a04007c065a919418978c18418ea001ecdb81b2857e06ac0192536b3a94a6ca7ed5b04c941c0ff0eb9cf72bb65e810018fa07707607836b46c363065a07901a7a069c8fa1091b4019ea201a44066461067d81b2557b573064981922ba7d95b06e9358ac106616233e4a13660018f7075368074065947841a774693e560d0679c506650d806061e446ac6320638c19b13018f52b93200c19e9063fe0e9d4a813a20018f5073366072069d419e583b752a05aa418e0066b8cf419621be83b952a0418903e1009521304187462d1c18f02b42fb537061a94a584281fed6109041976065c18a41a685710a2750cd19d0dc842812b7b72d61b06932dca81001a818b80669019a616c165) (cond (Nat.blt j 19) 0x166e06bade929f2e4e81719320a06e4f54ac100032a1c810ca87380432a1c60112f17b72576da84b52b041ae3241aada7b943a0723b6528167c01a3e706eddc95eddb35bf47b10a29d2d4ac1974b52b052eea3b65e81231066e55c03aa10e01078b94d52b05ed2a32e52813be0133e00ed065b4450606c8819773bd7a247c0dec0ee72dbb56c1064a83892d01aa622c420074018c91b41aa90103bd0ea443064e01a286314b33fa22606ddde854946f59065c81a205ef62b5f122a065e0032a5d011e73740a92b41f33b9005c4196a3bb0e80e706dbdbfd9064d81a26064c1bbc6905dd72019fe067f1794192e6ad34035948c10bd19de12e818e5068d419750659dcc89b81f8ad8bfdbb11e12b12d50dd84281063fec6109041ae5079972c61b068ee5ca810019643b516b0e20e16f9064c01a204c192a6e917e4579cbe4db4ab428819f8064a1a9d7ac1974171dc65209056f8ee4b84afd3a87adb98bf0ec43fb28e014efa8cb74a051c12912b5c06afc1ce8f25ca81db972190401650bc6f3064a819fa3419246e31782d794196e5a557d3b4001bad062c41b730019740ba0734ae3ff2019ea065e07e83f29d20100ca744043b29d201061d5bb81a69064941bbc067d772a58241ca9fd6b05cc81d4f8c1a21064fe8ee14a815b716b2b64ad00196d0b33a60b206c1314a737e0668c1aff715 0x1cafeb6a040067fc1bb94a60c9643805290192e4a3caeb98a07adbf56c11a1c8eb64a041cc1aff001ab00ae06cb10ece5b73a3067e02bc28494ee00d5425044e5bb1ba0b06c941b21070b1ab99d1de0182a08698193730182c0656a21c19f906806d3ea3ee007bc036e5541a96db5b0725b6d6c10ca963804f894e4f94006aa429d0d01b250a807a00cb765053996bcdec406bf9a9c182307095dc402d50941759e819f106eac1941c5af81b7806bcea72d92810028c1d02901d9d993889e54e97d888c036d48c1072069002841bec1e442e13b066ec1c82881d01bc5009865105a85db41c1dbc1af85234e90bd06ae9984036a5d417ea06e065cd5204bdee819a32a9d354ac14bd278537533067b08001f50a84dc1ac187a0708c19b707e07042306c065c5312d066844a5206df402ea5c4166fa87b64b05f981af1009743204021d0c817b40610cb9438041ab22720d2dd4c54b419e600feca40404b667ba8b743a05ab01af51c1a7f0678662dd0e81984b52b041ab506ca4c61082817af0a93108064edc868101fa1b39081e8032e4c601431319420a04006c1263f9066981b4fc9b0fc6a700cb65504196f0658c193f7e864186806fc5e4b406fa1cd92070e01ae306afc2a5c8601a87b54b058e98c058819b57e8b97d52b0432e5c6014701cea0e929f2e528149de5dd53a82a1c420172c))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x100ba9570419aa06006a901a60061ac18fb065915f87c559419a006dd03b003f59541ecafd5b053f0187becafd6b0403295101067a14d93c83290c201643950b04006be41af70f5071943983d83a19075070535181be406a841a7d068e51fc1c3e0619018f453e0e5061d8213610bbc8c87a98a01b6d413dc04a11ae00dba750419eb1a357553206d9c063d4f26f1530ca6ed5b0419714eb008c91f46a83c01c600705f93e506b814a83843c438c18c68003b6954163626f0bf44d108958f97885f87dc8b29f25528142b2050eda8780400ec1a60bd06cd03b4197631b841ba4068e1ebf6e548241001c2722000db85505f5b857c068d41ae30648aa1b6d6c11eb0039c8a81bff07f4e9063c81971638ca9ed5b047f1d0ea9648057e019652220c86438056cc00e317b5ec3b80b40e40b662a2630b3301b2b5664e32b95fc5ea62e63646d0fec838076d48424106df549e0f258a81066912bd7cd5c400bf17946c16f0e00b2081b375620a707099798ae51a4480017806cf02f81ae246b00ba76505cf82f8565798ec85b42b82c18908f42b46067dd5a81b2500d521305dfc1d1ac41b7406cc01a28fd52109050d023f83f55ea0638806e7068982b578cebd8848e81c3700b952305e91dfb25bb56c1067c95941aa8ca7e54b045e87d05064dc18be4b14ab0cb6438046892d1b87ae7f56c14b8 (cond (Nat.blt j 22) 0x56e48062f83b03b8928b5fc301ab134e001ab61fc16206ed858c4d49a98d418ab06a98f7c2a818255e5723fdb650904187c0e906dec1c2600fdb530403fad5c100fdb5504a43a4c1ab006a12f06e9b72a59641062f1d069fc1af506afc1aa96641260ebfecb6590418b75a506fc82896c839edd394ac1fdb74290403b2dd815f20ec7438041aa6c74d52b07abf71e81004d47bc187e069e44d84a01c6b06cb55f8306ea48f58a0036d95c1441f03f5fdc1ab65b7519b401331ed06cac4d04982069fc306eacca43eda99001226522b064cc013106ebc4c84901c6757a072b81b2919d12206de4197f726064a02b41a2b066ec19b906fa526e46a8670b952109049941a7a4a47630a80ec8438051a55ed5b52e01aa776443d67eca8d64b0613254a8106dfc012c604b43fc1bf5061cffb2e564132538743f72c1824211445bc0ee06ff8006cb84a9612b0fd061c4c90d190f85071e81b819295ac066b9000fd9550511ed5234ad066a40729081a745b9063fc18234ac06f808f5cec01c8e93e81928001a7a2697274220629c1f4ff019b019bec1a72004946fc4983e0186c2ff061e0fec40c1b7d2fb0ed678fdb52090402667240bb07a066b4012263b0f306da848c3d41afafdb9659056c92958d1e91cd148402d484c1ba87429048d01bb7001b22069c83f83fc3c4a06194be002e9d1410ee 0x41af90e3018bce89b95a955ed4e001ab17c06fcc6b05f81f03ac186e6ee5b1006a89901fc1afc0667a50650b617b06fc86ac1ce7071881c2207b061cc186f1c1aae0ab0ea73d06af8b803884801af47f10605361222b1533068a95f99ec44b82e400ca86707abf6da817eb1801a7a87c54b056a01ae8ca9db5b04006ea06901c2206b806945d41bec070f01d41bfc0748c186f061a41e41af60600a877f7c2c03a04801825060a5de4d941af03aa6d127d06891efc19a90ea6438055dc3803a42a4bcc1d4d06fd4687cb54a06a32d5281a4cb52a043b21c6014ad061f8017e77317f00cb951056201ae5437674244d41a6bcb9fd5b04ad83aa1ce01062d3abf2da810ea7308041976a7b643a040241ad0ec9fd5b041abea8ec96a044e4580006fc83c1da41ae0065ec18f35e05b242e00cb98405ff128585e487cb64a06a32d928106bd41be3142dcab96fd5b06132d4a81ecfb98a041800c84d52b056edeecfdb8a04006af81ab6071c1198ea96cb5b0418e806b8508ceecbfd5b069f2d92810ad7a0001aba2a92206c1ab8491883082f419819f006306ac84b9cec1bbe005947fc4d85984e1d984d41bbd5ae12d6f4069a401641fe062b41aa8070a5906ad81c04d41bac16513706ee09b18dd10611470ac1818275e70ec72506df84061fc3060c44d212594a815ac1a006fe59a018ae0a9)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x4bd41db46e00ba799c17b57074c04b5106598c066f85133ec7fd5b042d5d32d4a810a406ccd2943b2dce01723065a41935146007a48347a86f1b070f5a66c076c0f8c2903d46e98a03dc1bf9ecfdb7a04036e5d4106cac02e5cc810af6ff739652a042bc196400dca7506a32e5e8106c9401e218193b1e31b5501c364d6b019336650ee1b30748d88bfb2dd64106ca51ec3b2e0e016f916c00b983204193e0718e0e594a81006f41b3106be55a89dc6f86c0f2e56b00aa1ae0709470fd070c4e16506fdc2c81b2f0e94b7101b7506cfc1b2906c84699e81899b882881ab1063e0306cadc9aa7b2de8126c066b459c006bdc1b2f1bb341c2f06c9ddf82c01b2d1bc1ae2e36ae0a81ac0708c50fb06cf4691891b801aaf063d92d41aff06dcc0372e4c12c5881bf463d074841d7a9ff56c1eafdb7a043f858d7dc01b726f2711b81aa241c2b204fc1bf13ad63a0ac23f37806fbcec41c81b290e31a8071b41c6b5fda4b652a041d0206c89588591abc1aba76906e76706c810e8a10026d06bc57ec1c6b1a813d57f064998998e01b273bb064b842612e58a81064cd1b81e5aec1af643807884a962a04026a5f80719869693258a81196801af96e00a7009a819a7061cc1afc0e6006bc99c9a41a82901b210bb1b01a206b185dca901ab306bcdd8819c1af974a962a0445f4dc96219042066901870 0x1268060322071069095f01869067941bf013e5ea336066f4bc81cba5b9064cc9edae4007006eedf3212675c1d34084f57a4ae8bc59a4a941cbf001d17ccc80999707078bf81b568d506db87072b8d18bd86859a01cbe66674a652a05d2a54a8177172f1742f11a307481aaa0f298a81dba62190402fb64e8d206c06b0685ee43b2a5964106da0bb0187f061f4187b2c1c7467e073a0c072e19b9ce994a8135cea54a8100a7423076e9946411776ac073b81c74250e988681064b804cdf0bd018579cb065069c41a33fed650905b97fb594641077b403698cc1076ecb9c1ce987a963a041c6a6746a2ba6d52b07fb544241072f1989cea58a816a1064999910b80616fcb070a88892dd5dc009e6710026818e10022e958b00306fd800c1ab700306ae0010d0f800336c664002075e4036a38c2e2548a16d513c1d7c00da653041bf37f47a406ffc1bfd060a07dc1daf070fc19ae06bcc1abd071fc8c81bef062e818e8fed6209076e94824113b271665625633632b74d62b050e9486815a82706be2313bf162072fd0e884281061b6e8b586c1006075f4018d84036e99c100c06dfc02c1cfa00c155880341b7400c06dd402c1b7600a06eec0241c28008070cc01c1cec006073b40141b6600ba9770400c1b6400ba9750401ee3311ef1e11bf081d627731be637007b46f81c351ee1e00f97c1c61) (cond (Nat.blt j 26) 0x106b6347e306cc01ab73ed1ed3b1002a029c280abc2842d460b61a71b51b61b776c373063f81ca11786ae00a652305d3294a817ea27d074941a2e6eb06cb5a9c3b190e0106aafb3ee9a81004070c800c1c67002075dc00ba242cce07d0ae074942c02801fd8d100ac0b110dbd6ec506a9818a80f8066d01a2862d074fc79c37201fb06dfc1b2b1ec2761ad17f620087b86bcdada858ac1b27002e42b42d02bc1e826ff06ca835e35b413f126002b02a42bc2e02c4c07b63218e0aa0b324f2802ea1d4100a87120419b05b70f4074ec78c18a462917d06890d892e41cf53746f21e81e95fcb84ed2b043fae1e011ed1f15be12e67467f06c859d401086f10051c32e18e0100407e065a000c19610020659000ccd01f86c000c1f849c0089e17f400a26240a507b06f33132f0680a10aa07e441bff5ab2ccd81878067d01b7f072fd05b4246b4c90c841d35074bdaf41aaa2b6baed98a056ddd2a18a8133f327008621307aff66281770dba8219043fb1ce0173ca82a04007907d0700785fc076216b095a3061c019ec06fdc193a09bf01b676e8060d8d816c0007907807c06f06f889b97ec1dc1d81939064cc75ab21688186f067ac02a1cc8106fd4b80cec1920072fccf81ca52a05ae2e96be060d01870072e41b6506bc41aa47bacb8ed6b072ffa6281332e96fd5b041aeacae964a0400725f5 0x100210b07400431bec6fd5b040101b7c0046403299441003341c1cdc0081bc18f7002075bc00c7384b00086065880083f511ad002149239001a41f03d860fd064c42f4fc41d7ab96d52b042fc00860e623000e9c30fa0660e10f3201e41dad7350bd873a52b05af5585ffc0083d01a6e0030f22bc002074cc00ec3a40e31c3ccbccd901cba4ae0040ba1b200706100eca84040143d003b29d010030f26210020b8473003a01c3637c0bb308101cba2b200ba96506e994824133a072c87a0037959706624506f9c1d27101fffb2a564122484a952a041d730038cdd82b530ae06f901d24068f5981fbc18f76bc2220c1d7400dd43882b120ad0760c1be3068f01d2363f7ee063d9aec8861d294ac1075c8040ae43802fc2a82ecdcd9982c81801d1ae01b7306cf4187e464062e8aa4025945816b86e66e52e15fd2ac19e8c5072a07f81be41f7075d07066c4801990e2b70ea0600be0bd0a80b93710e6782c003fb54c1201c5ad5fece808887068dc1b6c062dca99ad9b91b8caff23ae5e810729418ac1f4460439521a050e5842812ea06efc1d6f439210a0419ab83ca92a0401c2d15)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1693]
      cases h 6 9 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
