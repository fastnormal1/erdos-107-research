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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002cc03b2e90100000013c100edc9604013a00edb9604013800edb9404013600edb840400a800cba840400a600cba820407003b6610100400ca984040000003f0402ea6001001f4032e9d01001ec032e9c81001e4032e9981001dc032e9901001f003b65901001e8037258c1001e0036e58c1001d8036e584101500f98650404c03a6194101107000d98650403c02e6194100d00b98610404c1a80365d941001b402e1d941001ac02e1d8c1001a402e1d8410019c02a1d841001941c80261d94101700cba540400bd00a87510400bb06c009875504008e002e01a40261d4c101500d96540400a600c76540400a400b76540400a200a76540400a000a765004007e0097654040000005f04032e91010180098747040580261d1410000002bc100d964404010021d914100000003c1008764304007b0087545040079008754304006900765460400670076544040100261cdc100000007c1009873504006e008753504006c00875330407001d94d8101a00765340406001d94c8101600765260405001d949010018c0290c841001840250c94101f0094321040740210c84101b0074321040640190c8410170054323040540150c8410000000bc10076512040380250848100c0074212040280190840100800542100401880043213040100108408100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x44f83b720e01009dc3b6e0e01009d43b6dce010079c32e9ce010068c3b65ce01009bc3b6d8e010078432e98e01007983b658e01009a43b6d4e01006ec32e94e01008cc39d94e01008c431d94e01008bc2dd94e01008b429d94e01008f43b6d0e01006bc32e90e01006d036590e01008941d950e01006a432e9ca010069c32e98a010069432e9c6010068c32e986010068432e94601007e431d94601007dc29d94601005ec32e90601007cc1d950601005dc32e8c601007bc1d94c601005e836588601007ac1d948601007e032d08601007d832908601007d02e908601007c836508601007c02a508601007b832108601007b02e108601007a82a108601007a031d086010079829d086010079021d086010078831908601007802d908601006f829908601006f01d908601006e82d508601006e029508601006d81d508601006d019508601006b42a0c8601006ac2dcc8601006a429cc86010069c21cc8601006941d8c86010068c294c860100684214c8601005fc1d4c8601003e432e9c201003dc32e94201005bc31d94201005b41d94c201005ac1d948201005a41d944201005d829084201005d021084201005c81d084201005c019084201005b8150842010059c28c842010059420c842010058c1cc842010058414c842010059c03fb6d010059403fb6c010058c03b6e9810058403b6e901 0x100cfa61d0824100bae6190824100eb3650c824100eaa610c824100ea2590c8241001a76ea4424100b866194424100afe618c424100fdcb210904032c98721090402b998621090402bd985210904023e0fedca80403770fedba80402e90fecba80402e72380edcba80403710fedb9804036f0fedb880402320edca8804036b0edba880402bd0fcba880402bb0ecba8804022a0edc9880403630edb9880402370eda9880402352b30cba9880402220fedc7804033b0fedb780401fe0edca780403370edba780402a90fcba780402a70ecba780401f60edc87804032f0edb8780402a10cba87804032b0fedb680403290edba6804027b0ecba680402a00fed9680403230edb9680403210edb8680402730cba8680402fd0fedb580401e00edca580402f90edba5804026b0fcba580402690ecba580402f30edb9580402f10edb8580402630cba8580401b20edc7580402eb0edb75804023d0cba7580401ac0edc6580402e50edb6580402370cba65804023c0ed96580402ad0ec76580402ab0cb76580402a90ea76580402a70ca76580402b70fedb4804017a0edca480402b30edba480402b10edb8480402af0edb7480402210cba7480402ab0edb6480401fd0cba6480402220ed96480402a50edb5480401f70cba54804026f0b7654804026d0a765480401620edca3804027b0edba38040)) (cond (Nat.blt j 4) 0x100697f6ea4a4101187ea1d8a41005b772e54a41005ff6ea54a41005a772e14a410059f72d94a4100fcfa6194a410058f72e50a41005d76ea50a41004ff72e10a41010f2e61d0a41004ef72d90a41005b6ea590a4100f97e6190a4100f8fa6190a4100f86e6190a410108d0c261d90a41004bf72d50a4100f87e6150a41011e50aa61d50a4100ede61950a41004ef6ea4ca410049772d8ca4100fd508a61d8ca41011bd08261d4ca4100eb66194ca41011bb6e90ca41011b3f650ca41011abb650ca41011a37250ca410119b6e50ca41011937210ca410118b6e10ca4101183e610ca41010fae610ca41010f0faa61d0ca41010eb7190ca41010e36d90ca41010db6990ca41010d2e990ca41010cbe590ca41010c3a590ca41010bae590ca41010b0da66190ca41010abed50ca41010a3e550ca410109b6550ca4101092e550ca4101088d966150ca4101080ff61d50ca4100ffa5950ca41002ff6ea5464100decea261d9064100fd4e9a61d5064100cce6194c6410028f72e48641002d76ea4864100dc4dfa61d8864100facdf261d4864100ca661948641002b7f6ea4241001df72e54241002a76ea5424100f84dcba61d4241001c772d9424100ef4dba61d5024100db2e61cc24100ee4daa61d4c241001a772e48241001ef6ea4824100cdcd9261d882410018f72d4824100bbe61948241 (cond (Nat.blt j 5) 0x50ee18a81017d10edd8a81017be1d6a4ac1017c1d0ea4ac1017b990ea4ac1017b150ea4ac1017a950ea0ac1017a1d0e94ac1017990ea18a81017910e994a81015c21d258ac1015855ba1da54ac1015b21d254ac1013e619254ac1015a21ce54ac1016e210e54ac1016d990e54ac1016c558a1d650ac1013be19650ac1016c10e194a81015f56b90dd94a81016a9d6d08681016a18ed086810169a1e908681016919690868101689ce908681016814e908681012f618e506c1015ed4b21d6486c1012e6196486c1014a21d2486c1012d6192486c1014921ce486c1012c618e486c1012d614e486c1013fa1e548681015b13f21e508681015a996508681015a20e50868101599ce508681015918e508681015894e508681014fdd610c681014f94f5d6108681014f196108681014e9ce108681014e18e108681014d94e108681014950dd94681014c94d908681014bd3821d6482c1011b6196482c1011ae192482c1011be146482c1011b614a442c1012da1e548281012d21e484281013ccc5d94281006c7f72e56410078ff6ea5641011907876ea5d641013e76ea1d641006a772e1d2410069f72e19241010ec6e6ea5d9241011d528be61d9241011cd283261d9241011c51fae61d9241005f772dd5241013a76e1d52410139eea1d5241013951dbe61d52410138d1d2e61d5241005cff72e4a41 0x1dcbf95b04072bcaedb5a040729c8edb5a040727a8edb5a040725c7edb5a040723a7edb5a040721a6edb5a0403adcb8d95b0403abcb6d95b0406763a9cbd965a040674bad965a040672b8d965a040670b7d965a04066e6ef87d965a0406656ed87cba5a0406eb87cb95a0406e987cb65a0406e787c965a0406e587b965a0406e387a965a0406e5a7edb4a0406e3c6edb4a0406e1a6edb4a04036dcb8d94b04036bcb7d94b040369cb6d94b040367cbd874a040632365cbd964a040630cad964a04062ebad964a04062cb8d964a04062ab7d964a04062895d964a04062b876c94b0406a5875c94b0405fb87cba4a0405f976cba4a0405f775cba4a0405f565cba4a0405ff876b94b040679875b94b040628987b54b0405f9876a94b040673875a94b0405f5622876984b04066f620875964b0405e575cba3a0405e365cba3a040669875b93b040667875a93b0405e95f6876943b0406635f4875943b0405a1865943b04063f758643a0402efcb6d92b0402edcb5d92b0402ebcb4d92b04063ab43d92b040638a43d92b040636843d92b040634643d92b040632543d92b0402bfcb9d52b0402f1ba9d52b0402bbcb6d52b0405a6b7d962a0405a4b4d962a04057b74cba2a04057983cba2a0405ff875b92b040620a43b92b0405fe843b92b0405fc743b92b0405fa643b92b0405f8543b92b0405f6))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5b94f8cfc6d75d0e813ee9f652c1663b74d92b0432dd0e0100cb874072ffb5e81cbfe98a075d3a4ac1fe921090405a55e55fb7704ad4ff12b2b74250ce9dacd9a443b9146f461c8012b13f94b13b84a8381dbd7e9791690ad909029d50e013a56b1667ba5d94b04ed8036509411b9ed921090429d4c601653921b0404a9dcbf98b040725ecfd98a040723ebfd98a040721cbfd98a0406ffeafd98a0406fdbafd98a0407efcaedb8a0406f9cbed98a0406f7caed98a0406f5baed98a0406f9ecfd97a0406f7eafd97a0407e3caedb7a0406f3caed97a04046ddcbf96b040738ecfd96a040736ebfd96a040734cbfd96a040732eafd96a040730bafd96a04072ee8fd96a04072cc8fd96a04072aa8fd96a04072dc87e96b0407abcaedb6a0407a9c8edb6a0407a7a8edb6a0407a5c7edb6a0407a3a7edb6a0407a172187edb6a0406facbed96a0406f8caed96a0406f6c8ed96a0406f4b8ed96a0406f2a8ed96a0406f0c7ed96a0406eea7ed96a0406ec6f187ed96a0406ea431ba9d96b0406e83fbcb8d96b0406e6ca8d96b0406e4ba8d96b0406e23f5cb7d96b0406e0ca7d96b0406beba7d96b0406bc6e1c87d96b0406ba6bfb87d96b0406b86bda87d96b0406bba87cb6b0406b96e6987cb6b0406ab6b787cba6a0406b587cb96a0406b387ca96a0406753f3a97b96b0406afa87b96b0403bb (cond (Nat.blt j 8) 0x167400a9532042a1ec57f55ac5ed58d5fd6bc0365514107b6fa07a7203418a31e40096547041d4b4b52eb4b900a8542053f939002995001ba8d95b0550e486c159e81ec432e1d2010cb6548051d76d94ca41074310805abd4c6482c1015bc1bdbd4187843b57307c7a50cb7548046e17c01bdbb94f01c01c5d983fae9e0153d16d53556f5a16750c754380401d50c810754308041d50c601b65d94b050b3a5950a41c7d865a042e1d0e0144e0cb873804cba8e96b055d61ea50e81221e990e81dba642905df16f032d94e01653a92b053912a90c6482c10a00753108040523575643920b0454e007b29c90057334f07a10052057276312a12e0b8643804b643921b041dc0072525db864290461cf001c13ed48c186b6fd0a64108061d2a4ac1563127176e190641ed864290432e19601240697e5c85cea18a810694fc0a86438050d884281db8621907b61886410cb8648072ffb628101495785e853cc756700da92306d5364ac12750cb543804052152539cdd68eddb652c16a04ee00dba9104036a50c15744e44e65325383e01e6b75d94b05bad4bc32dd46010cb7528043c4aedd6a18a8175a864a05a4bb42bb64d92b05d69886810cb64380729b64ac172f0114e40f44bc4f852e5360f077f41dc1ac18997b16c0029d408100a751204029d4c8100a7542051a8ac11c8ef07a1ec032d4c201 0x579c7dc491aa56fd58cd942cc19c8f5f8540e73775335376291ed2480cb8548045db85209076e1486417b6376e194a41383b549407e60ff6be5ba62c15cea14a81181f005b8060236354c17807c03f5a894f0cf82b1ee83818887982a19520136f752c418b3060944944b17cd8a43a85085210805d2e14a81ed95219048b0052743b6148241ed8521905ead0d484281ed86529041d90c201b7d864a053dc04929818a87645ac536e950a415b31e30f067552f33107f6eb07a4a700a654106eb6196810af000214c941343b1fd59c569d4accb43d4f2256ab0fc5e35f36210bdba5d92b043ce14f64ac17a7b7d854a056813e1bf9ce9486816e30bab65d92b0432dcc60107300cb654072ffb5681b7d543a072ffa5a81d54e92b043bc006384380300ba756056d97b1e81ce03cc2d83c800be6bf5795eb6a950e77f73730fcc02ea15411002a14c8137f083bcdec3c00457a02edaf15d8b73424fc002a1c48137ded94209058886882d1280a89cf8a91d903a55f16b81c5ba831d4c601479066077316420a042a18c601db8632907b618ca4107a0a2015d86995b9ec56e032e1c60126d375431016916a02c5ee96f8747827c0cb7538047b4767b2402550c416aa060e9de965721a256a46400654230595250ac107c464697610b2df61968106b06806771d796c4057e00ba955058e402a55081)) (cond (Nat.blt j 10) 0x10cb7108045f82e1cc60171a520a04bdadf5952810c5c0032d910112f3c0106818ac187f06763b59482417a4009521304fa4f8c4844dd9cc8dc067a0ae06a1a10819690a11806270af6790691a00a26a10ad13d2a516c72b061d45f198d9cdd9c4f8019509410f8db654290429829e594842410a80a21770a40a90a70188c194024840c15f266e0a84fc063f9ee99d05ec58db88cf98f859c18706ec5a63a81702ea62a23a0f60aa2a057a241b02e19520122f22b66b0f60b587a654a04fbae9364ac1063a032d0c60110ef990ea46c141baee9b656c1004f83cc186f0f4019b1c17333e0fed548058d44f818676e35f957d37f16756d07666507f4f3063d5ec44e8193f1712e16212315ca773ed521090480ed6c02e1944114036548c13b63b0139124061ab6ea19641ba6d94b058f83b00b86d95b049b04904d54f00008652305da998921690764ea063b1ea18b04d4183e6ba5f057437613e2b86f4165060cd1a87f802a1cc810c58058847b35ceac2c80365494100186d4bd5330fb00193263e38594590a91dd05843fd8e01c939818e87a412d131060e9ad97b15c0dc84e919002a5d081062dd89f613a4ac1b7d843a04e9fa5484241d86e95b05b53112ab7d643a072ffb5a81d64e92b040635144f04e17aee1764ac15be0cb853805cec3d1287617a4ac1131133001952e418bb (cond (Nat.blt j 11) 0x59fd3ddf941a81ac1b0fac025884c1061c1a98ad93b81d8842010cb8708043ee1c20100a8702054c018bd00fba810406781202f65f0060c01881c46f418e62a06a02b06b46ea063b15886482a590e010ea50f1e513bb7d954a07b654824142f0d86438046885d4a885a5af81e800fb67b2ab6735bd6c5061b76e994a412018b56bc137073001978007543504196c6700f82ee5e8065e4183e0692786782a86bc1361377e6336e948241061a485291d6e45062c9ae45904d048e1ea5928187a953a0569e1ea4868116f62a134135006c1cd418b91e066b6736a74e527900a8742042d16902c06e05f02f85f42f006690f12e70618c025948c1522060817801846b5db018b61bd6702a06a4007643004413b12b2a1ea5528129ac01e11a09d11982c05d03982b0d2c5c05e406650ed2e35bd12b7fd786a9cbdda418b31ba66d27d6a16b16b73f3139346a01d90c601b64d52b0449edb65528100ed955041a9eecadb6520904185ce948281431520b05aa01d8c420126b43f0a70a30cb8638045bc32dcc201b7d863a042b0067517e0629dc8cf9c69cc859849c44b521ae6395a33f90ad45ecc029948c165a889982881f82a85a85ac066f67317c062958dd2bddf402a5c4813c025c84410cb721804e80025908410bb6fd73763916d63b26b67f6f31ab16836f0ae174b7d921a04ee1cea48681 0x578819e333649cba9dae52c1a7b865a04036e50415fbfdb9429054499650c681178db43109048dca864906a1ad0ec10eca878043218c601ecfdbaa04afc3fb21e0100817126d172dc86329049ecfdb8a043b21960100b5636f15b1061cc036ea1412ea00a86520432a1960176e0e7fed94290499498c3fb29e011e3169168167db9420907f650824176cb94a07b2ff66c101c95bbdaedacc8a07e019217f976d13b0ac112dc18290819af5a71ec1665bf52d2e13e33e13e513f1b0061f44ad2ec58058858c5905946f879800ab0d2d818286b213a3306fe061a819ef5b40818703819f362a6c5e45e000aa092d418271f61391386b16ed7233b51ed1645bd2bf0cf8c6fc4a46d406ec1f5063f9ac14a1fd81ec2a41f01f4ff04e04dccb9ed0895ae1ba9c8819b7066e517f0383061a01f8c574066a96a87b058cec16f04f4af840e20096433046f444af1b422a185073212c490742878803dfb819b5066dc29dab84d8cb07cc18fc7687b27f42236b66e86ea720066a879c19a85a81615282bcdba8549044e42fc2a14c6014b44ac2271390a8653804c5508281db86549041b431cc42014aac7d863a041b3b61952411b901a944b4c8c1f9f95952486c10096545047a1e9daacaec18611730f957f1a673a541a043e81d069a1e950e811af6eb2af0019a7066a42450065f09001e1aec79018ed)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4dd002e5094100b952504032509410ea7538042e0ca75c94b042e02d168ea12e4ac12f676ca84a0407fe069901e81a71064c819385ee77c067898f115aa009653304990b842dd4c6011f4db95329041a285ed06890d9cb14cf4bbc1a89c08b0300db865042b5eb0843e626001a3f14032e1c013ea43c1c07a50ecb958057622001a225e5773066e41a3b07200cba70069f2e5a8153fb2e524101785dbc19b53a3065cc03b29d4100ca870041b005be76c066c81a3406a3a0068b42b832194e01dba86490419ccc97e01b4de2a32e5a81074071073018a018ea470472061c021611367e8524001a2666d068bdec5dce96dd0e81a5b843a0480653eb4710a7510805fb9faaddb612c12e37bb453e6972d0e81468001ec1d4b8cadc18e329984da6cb84a0405ff062f41a27a75b94b05d6a10e811f563d2a976cb84a071bae12817bf0fec65807b3ee9e81001c818ba064a01b250f486c162d2b9fed2109043b299601a6cb94a041b5f0feca5807213b4ac1a5c843a0405a27305f0062c99e019f11c19e17aa2767b062042c063a18b103f40a7631805d8c0190c4016eed9431090449ae1b652c1776a5b863a040067c832d946014ff1c3b2d960137e062f95e9ca17a019e9a7cb65a046066c831d8c6011a06e61a175a863a05ba86b94b0407396fb3ef5b301c72c066c53e1cd15d1c881968 (cond (Nat.blt j 14) 0x419e34e106af52d4036e90c100dba45042066e56dc2a81b8012a626686f96c0193265a843a0538de9cb2401284bc7a600fed93058ec1ab5064ec3ad8fdfb504b1060851481ab76ad065bc798186da65d94b0403b6990106ac536b1065cccb8192100a85120418e6065a0c4a8c76d94b04183f2819b10ed6518057f9468c8281453ceea364ac11b4ba3d92b071bb6128151a820a0568d2d7fb60824106490197e653d82b0400fa62e06aa0192e0be6327e00d291fd0415a80193e1918119019621b97fc1c1aa620186025a981968323062f019b05a677e0797400f962d06a9c192d0bd6317bf00db94305289fc8036ea041edaf98b059f0193ac6eda4a050ed0fc193d1b47f7ecbf98b041aa0a85b94b04183900a8650059f819602fb062d0197a063c17a9dd81c7fb648241019d8193406a831bb6528132b07a20183907cecfdb7a0400ed069ed895ecd2bdabc1d9efd9e4193900b954705e6227b06ac501a730b00af0e66a832c328324136ea10a415b50e4329a8cb94a043943a406217af4ab6ab4737e3069e41cc1c5abd972e128101ec57fdeb419f300ba963041a746f606b916896814e90a089029d48601062f69ee596810038c19655fb7a900db94705bc01abe063b01a706f206b8018ee0096521057dde9599c19770a50bb2eb319e55b418ab0629f6e484241dc9210907f6484241 0x56060f83d44c8196c286064d9980de1c8819ea066c92e819b406bf0186c2c18bc061f01af17380ed4b8062e0cdcec83f8c061ea972d8e813018a9062e53fd9fc3c83b4de5fa435370f05394b34af4419ab531d364ac10019695e71215e56fd0ec516320a040167077fed921904025080c15ef516420a0439c0060b41ae872f06bc59ec182906c3418350ec6e9129064b58dcdbdbe419e1066ac1af30618e996e52c1062c818720e34ae062b8cb4ea03d329b652c1061be971d0e8132c32d4f0062b803aa1d014e9060e59ce9bb65281a8ed94a071fb652810fea65804197706297abf6de8163f6e10a41eafdc7a042fcd98066f7fd0604e1060c41ae5065ac3edaf4197f66b107d8b061f4183906ab83801a370628cc88376ed94a0419c18fa6fc38013506b8d9b5fede6bb065f47d0187b06ab02f81a3506284c8019690f924197106c801ae10636e10668ccf81931481919a76ebe62c14be060b9e7c1978067a8e1845b65e0077b83d92b0441e70be0648418f9061f548c199f0e065cb83a040131066fc192f62d0bc061b84d92b04012f241abd06aed99dfd580658c3cdd6bb065f4ce0192b3018f16b5065dc7b81831061d436637020bc5d6212cc19bd1d8ac19377d6d478c012e4786626b4065d87b418306c806af01aba6667f45c19620f271ae8197c337064a8b061d1d063c2ea3652c1)) (cond (Nat.blt j 16) 0x441aa1a63e975ca84a0432a14e010bf67901c06cd9cd0697f65042411b062f1fd01af8186c06ac81b3416a4a0695a0391106bedcb01a3c06cb5be85bc3a86883b2e5a014790fb0e6061f418752803fb2d41feb94290403ae61010c2a1946010fe43f17116f015881a2256006cb9ec01b7e066b1cb01b30dc8654905cdc19a71a81f56330ec8638043ae18e0117127500706bc5ad0186206aa1bc03c91c01b2a7e4414f82e81a2a0054100076e50424117613e067f14e9c981b2a16b1754283b80c8651806ea1952417300ca863804197f5ff1a01ed005d8a06c91e981b746ae060f018b60b25ea170084f10b1ce02f54e00175241b237a506dcc2c57a45bc1aec6ab060e5bec19bd065d418e50638c2ccef5cad4dc49c19f37357314f33b9061b5b0c3f0ec418a9060a43dce95ce69bb21281005cdaa418371c1b217a306dc42bd79c19730b15357334f1061adfbdcbdca419f116d090bcebdbac18a70609d8f58ec4bce8c3d85a0c166005c9aa81838181b207a206dc02b979819720b05347344fc061b1ce1aa018367324f06f8066e81ae916c06388ee8490495fb9cb9ca019f00ecb878045c0588494ffe97218e810c3db6e108241635303c8063863632b0f12b11c06a5060cdbcc1af406bec1d819a14f70619c4a17060fc3d84cc196d2c7092dde32a63701bc819a006be9a901832075 (cond (Nat.blt j 17) 0x5af9436a066f09062e36e9d9241bad953a0419ae067f802a5cc816b70873108047fcc6948281fed420906e9750ac10018bc1f20a6507b1ca818b8060801bee067f01ba0060881bf0067f84c9ec16d01a74009532107fb64ca4100db93305aa41b761296650b8651805bf8cd1ca819a000b983005aaffb654a410d8651807fb6192410ed8718041af51240a96518056067c1ab21f654e81fed94090594a502c100db953058e12faa2e54e810a87318042a0c4201317520a0400736f7062941b6606db4c06e99e8468c6888081a610fd7777c006906ccdbd818a42de8069018b006db01ba576a068a83cc4c1bd018a277e201b6a1a20ec072060e9de83c81bb3069b019bc4721bc0ec7518046f06e0fedd72a0e810ca8518076ea0ca41518320a04006d98506dfc18dd901a246f0061f9de83b44a8fd01b2d17e062a9bb8187c778a76c94b045ec1addcdefc1b6706dd81b74066fc197d1320054312051a86d2196e52c116f286d08b08ac6c1a8cfcc3acc011b018fc065b01b627e406ec819e006d915d81a36219c19b994e50ac16296734db0e87318051911803aa1c6010ec871805bba1e994e814a1061b76e995241015bc1a2f56d601b2206106cedce419f97f506ce41b3406cf45c43ac1a3b066ad34610ec75380470e153617216f0cb9438042e43f418a506ab4187d2cf9c6d5d8c88819b3 0x1069dc0071c01cc9c0192e0c87318055876e98ca41070941af05a6dba5329042f1495ddc197706ebd4cc1a6100a9722041ae6009732105fec1901a2152506306d80fc818419e706da0193106ddc18bb17b6a316dba6d92b04ddc1a7000a9312040298c48107434bff6e994241fed950905886542c1631950b045009431205e0096437061ee59281001913e90e988681431650b041a2c27a2f2642950b05e00196606df818fa522067c93d802a5958141cea54a8101d2390658c1b7b063dd3fc19ef4f344ae48cc7f41aa9068b52064d55ec18633bb085a44ed7068fc0064d018f64f257a654920b04f94c6950281bad943a041a3b00193e06dd818f24fa066c019ea064c13b95d81a262e72a93c029d0c4166b74a653a05fb018a29653109041a33653920b05d294c68141a530a0421d04201010070b08b01928063a93995b800c84081064d41b6d4f106785ce994a812b973a962a04aa47b41a79067f4029cc841066909b0025480c1667137129068b452ba069a421d0c60100a7423050e9486812b8067c80063fc18e14bd565060b65950824100a543004c6908281067b8ad0009ecc0081bed0020699c0063987f01baa06e8c182a73472e060b1ea01bf8063881bfa068981b283e8068a04dc4f02c029c1b71787d915c03b651417b96b567113500da953056f104c1a7c441a16481a22))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4ac4a24b0038c38839019bb065f55e51380258c8c1061b99f01b6038cf818344672a26200668019e806edc1a6056828192e060911b1180cb418e8062e9cc10d83b619201060a4c8d0e01ae5865a93b050d43219520100dba65054e96b019b22ab00dc86707b3f6da81dc65329043b195201002e02e42e819b1065cd5bc7105335279066fc1bf757b068c57ddbb43090dcc9018bf7276ef368060841a3532236c062dc00b70b81819be06fd8197257a068c1bb0021d0d01066bd5b61ea58e81009632504cc4182743a27506c850c6542c11418f243a2fd43b5c19f606a896002cc196d7b9066e41bf1575069942e41a2b065c419ab65cc6a42c12c18ec063f9b9a192a4ac12c9068bd5954de590c42410e87438043fa1ce0147f0e864380518fa3f6da81db6420904c5d08281002a4a94f0668419637af066bc1be756b068ec2bdcc6482c1063d1ae83941a206bc0074312041ba0065a41c3a007531204014c40c1731950b0418e273a951a076e5442415385e006e06be01d8bf89881aee06dcd09590c02994c81068fc1880654a92b04cc81a6d56d954310904321d0e0187b954a04007b277066841bb9064d54f41a2d53106bc41bcbdc8ec1ae7069ac1c01c2e06be4398952f5af5692cdfdf2050c1b2306efed520904cb4ba00065c4193352f5b72b6652920b04184066dba3d52b04c6a48281 (cond (Nat.blt j 20) 0x61f69928103f6e90a4106bf0251da1706ab801311002990c811d2dd4841c32004b44bc1901a35071b419e95f106a9dd8d2941fce857941c28067c419ed0689c1e8f0797ed06fa4bbc1b7b312d4f8c32190e013694b506b981a705fc63a921a042bc1a2126a06bec1c5d941aaf10be85dbaf95b041830f95431904dd0032612a5b45a61e14f9004a432684f8c64d92b041b440049cc895bd932e4a810ec6438040124122123320068e819fc066f96e81bc18c18b06be06e8a14ea4ac160dd5f84b8c1b6f854a92b041a28071817901a7a73606c363873a92b041bbb47707163f06fe819e3066fd2c990e546c1f96431905cd48f002484141064981a7a36700dba63076ebe5ac100da86107b63e5ac10ed853804c00865450418fe3260c8543804fec03219501070e18a92ec19ea00dc85704422123457f5652e2ecfba5a04bbc554cb92a0404b6c54d92b057b43b150e012bdecfdb5a040066a019e606af0df76550c6413a00019f2070a819a65ae0699168819e468272051632d0019b10739c3a8b9c3b03ac90678c19a55a16562818776a506da57367060f51c0aac2f58a4036ea4c15b2067c12b419366e0feda92904182b00ed925051c803b6a10127446533200d52130418ec062f81aee18888182e32843d06ba8720246d06e436076069a0006f9c1a615b3439062cc19b943ac8eda6a048 0x4ff8d881bee77800db657050ac1b6f4f30ed954804fa418e8439521a07f5484241db521090403f65541ecbfd5b0578d932d4a81076005e41a3362f1802a589013f4063a819aa061f81a7e072d98e81b2a17e069c1ce484281439210a043a1cc2014fa00dc02a41a7a072c81a2e63606bb01b26071b41a36071f01c67068b01a32069b01c657a80664f717b63a7f43f20718d96626386640780b700edc800419a300dca670440614222296265f80e50e487cb64a0403fb2101526064f01a01c2000dac1a35518cc1afb071a01a31071dd8fc1a75072b41a2963106b9de8c1a2d071881b396ed2438588c60709cb21dbc3fb2a20133fb2e46413402ea44c143a910a040366069c01ca8068918b01afc07f705c4f6383e82210fd73a621a059f51c91d57fc1bbf13d06985a9cfd04844f0480ff0036406cc81a6e072981a2262a06b81df0d6e60874308059ec1af907c645b8f942e57ec7f91c10e9482816340f962a06bc81bbc068f97f1a901bfe43a210a05d960f298a81ba2d91b06e8b546c1fed91090594a442c1133dba65190729bb56c106fa3fb544241004f04f4ce0e070b52fd8881c2b0ed8738041a61071e419f55fd06bb41c0588ee5eec1ab376f4b10ab5f1068cc0321cc810ec8738042f4de93bc1b7300c76440463280fec7380579c7b8f9c1b217231f1fb6928161db3b6be5ac1)) (cond (Nat.blt j 22) 0x46e41ab1069cd9bdbdc19819eb0ee0625c19657735645e2435379070950ac18696a10f00f10f33818fb22746d228064c5a9d5841aad3a64630fd0fe491001a7e1b81b71b9069c9ca819419ea0ed065b955694b906af81cf667a06da86881ab066e6f60615819647725635e143437807090192a063e8e069d99b18f84a9580180f21988406e9a196a52c14610e86538043e44ada904a4e8ca006cc6d81a7b1b5069bdc9c18819e70ea065ad256606aec1cf367706d9c5fd9a449cb4b674c158fc1b6f7ab427072b81a77072f41a7106ab4f52706cdd63fe00ba9510418fc639521a05fed6127632e7f56c16246a212537f1801b01b11b206aa41a6b6676ef7819e30e668f064f5dad4f16e90b4dc41bfd067f41ab70a43297f9864a21b04193a063e01d90420106ebcfe1506482c1006b06b81a733a91ab1ad0e23ff0699da066fc183d06a959d439039439c3b618e016fe06588953d53253367a06a803c19895428063f94c402ea49414ac63f4f6e88424106ac01ce866c06cf05d03f1ba08064d9d914d56ccda81bf6063b1e801a68183bc2983b194e01dc65429041b76543a21b053e41b293f000dba550418ee20928c3401a41a61a5068fdbdd2066dc2e8193b0a43108054d52958e0c069f18e9b88d009632104192f73d52e5ac069858a54ac1aa9073859941b3516d0f50729c3b594e01 (cond (Nat.blt j 23) 0x50c959d68801ef06ad8fb01ae86b806aa849c1f44a04a81f9ad051da99cb81a2212507906e065f1ea95ed7e41bb2064c81ce156300c8742045cdad418653bf42c0fec748041b6ac7eda6a0419bb007ac1ae406a99a89ca81e419fe12107506a065e1e995dd7d430065437041af1074a5ab41b631b647a16f001ab01e91e81eb1ea06a91a801dc1cc1a01976201bb40c1ae2728067f03fde915d57cd198ea81c360604324eb0bb075571061073b1ae15c85b9a081bb8451d199801e71ea1e806abcf947a41aa30767c19fb67f072067065d4706ecc02a50c014e90737d0c02e55bdad85b180096430050c83f83fdef43f10e41aa506afc1854e41b690eda548050bc184036a5441064b5306806906aed9fd5b059b8ec41a98b01ac380006aa478c790efc1a7d67907006c43f3a3067d4fd03e96983e01abb721735065e41815d1390c0fc0cdc01de13f5141da23ee652921b041bb04e1006fc1aa71e03bd1e1281a7b73306e067cc3d81977795c81ab96776ff06a7c196d77b56c5ea43d3a1070b419330f80f97b7068b50cc1ae7073fda8c1b730fc06fa4bf47caeb65528153206eb8a3eb338075410805906482c1143ee98f486c1da65429041b7422a5631e373a641a0401ba06ac81a746706f8067067b0f9418d0d8de81c260ef06b801cf867c06db021e10a23e76ee4be001a7f3b51b71b8 0x41bb44ec7c18e62f5008ec19018b34e84a50637334a206ed4010c4101064a90dd48681169dae4ac1060f10dd886815ac06b85bc5d6e18a81008d51fdd06ce4dd01aa1062f41990dd4428101c06bec8cd0c51f5b5418ab36c411f0197b06fe5bcc1dbb072841e240679d3501cbb00b9642041bae06ec9ca832a1d20100a8744041cbe542bc1920302a10c201437210a054bc1a66db65219041a67f965219050dd4828174b653a054932a3e5ac10ec06e843f290e010eaa4cb72a06dcb646c1001aed22546f347061f4cf82a594e0146d065b01dac071c81df5066e04141cac0cb062ba12e54e814b306de5af5bad5e00222420076a81be86e257d071c01df3066d801d50c010065435041ba046a2032e59201061dc1a312b80609c182906dd41b776e7b75d92b055cc1d4842016b7068dd2b40a4b953a041821539210a041a2c001d23067c41ce806de4006b807e4fd81cf306c801af206ae01ab406af01d386b06bc07489ce01b7212f0a70a300ba923041a2b07742a06695ecd691889706f8d224a11b9dba72e7b4ac108e950a828c1db70b24351e3007d87203b21d2016e472a501be006bb81ab06ac7340a3068a04ac1fc1d019a27b05a15ff7ec069881afc074d1ae01b6e06ea04c6e97486c106ff50c898c7807f02bdce99468143a510a05946482c100806aac1f81a231266a706ba419b9))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x419ae002badcf64ac12e95ba00aa53cddc41bff081af5062b418b10711400096203058810c5882c10a40a843180402a50a87418041d01e2b073c41e74068dc1ce3079b89c41a395fa0096535047fd4c97e0afdcf01a325f776a873b92b041bf706bb58c6482c126f84b631a0505d4c2810a841080407607aa070901aa4002909ed1e41e23073a41e6c068bd8a01bfb4e50a307d77306b06c063cc1ec1cbb07999106aace0fa201db77637b973b075b01bf16b36a6283b290e0106ab0cce1cf64ac17eb0628c187d062842a1cc201070881bf006006a0075302054901a994e442c1074b84e28f2dca81070011c9f901ca0077f01ce2079941a285e965cb81bec5244a2543621b05e9de941aa90ed8748056e1cc818a4a4b762a041c3b073fc186f06befe5884241b4d862a045e00061d01aa0064899e692e14e817ab77d0db874804007426b4694bf4b5073681be706fac1b5d8db06dbc18e3648064ec3a89061c419b957a3aa0ecb6480469418fcfecb92904fe292e18e81b63d21b05c86932d8e815bb0feca4805cb59f4006cb09901b51892b81b1cf15066070b0df41841dec070a9c916fd2296062f13c41cb2078d419f80640654c1be006f9040e3a4b653a055cad97486c117d3f1009841be14ab06900b9644041b64204728061901bb637f00b98400610e486c1010ed6c802e1d0816f6 (cond (Nat.blt j 26) 0x17787681a6b63d91b0400eb2e2079a81d3007acc1a76159bd4b10064c83883a9ee94a41c3c541c66067070d81be6077d8193a63700cb98405dec1a29571069dd6881d69068b421600e60c0064e18d5de95c01afa07199e8029466fa079a18ec19b00a80a40018e50733fe065cc00e72e02be2e107af12f0c009764004025d0d41526064b060e47b40ac0ad523064d01e64074a81ead069c02f01cfc07a9cac08bc977c637201ae4569071905069c81b300738836310a1070d03b2dd20145bd4bb8fa58d08d905eb00ae9490389e89bc83b29d20142d06885100384ae8ae01eb62ac064c14883801e60074981ea9069b02e0622b15de18cc456506b801928009642505ebc29c2a03aa1d2015b05667364327704c19fe62b072f0e01fcdf9c1e81c2d001e3c074881ea5069a01e25071e81c3a3ff06af047e806c9018220639959c006decacc2f01eb1077ec1e3b074841ea40699c2cd3f42edead3e81c2d181c37601c273ec0608d92a714026194410af7f03ed7d89c1ddaf1595db01c2a531620b0418e17e306c841b3b5f70b7621805dc002af0b807ab52b41e37073f41ea00698c2bd3e42dde9d3d81c2900a7540041c324c1c2250a881f41c2a070b82c01fc1926073b81e7906ad8025949414f653a070cc19f52e076d628281cb3158881c9d9c1c2553d06c8433bb6260668edf654e815bc 0x1141cf9187f9e9c1aa1076ed3d4032a1c817a44f70ca6438053d4d30006ee81bee32944ca04b95cc1e3006fa818b2077d41c6c069981d74b965429041cf5543b21b041b20070e01b26627db54309041e2f06a947e1e841a7b076d402ea59c1267077a01be8078e11bc1df3264073c01a7e00dcb6305fb56c95b01bbb0609f2a76d6c1da9fb5b043a990e010eca96805fc41bf34ec2634ebfdb2109069936cac1c64db2b07b3f69a811f700306b880081e750040800fe2690a8743805de9fb01e2000bcc1bbb0fc4f1079ec1d6107b901aa70f353d0fb42c7eb53a071b41981c770780719c1841ae759a8040f00a965480418260cb965805d0a40a0060fd8dc5c07e81cfd7b107f06c9c19230a1072ec1d7f0a306dec02f00f94ee794e83e1fa03803854ddb065a01e78074f81ee106a903c01af8071e01c767b03c1e2a7b807199ca184647b2071e846a306c8818fa063d018f8865b92b041c670b70e15e957c0e2643910b05df81da61b007a0e900bb43d93ac1c755370f57e55340bd31ed5c9557af070fdb064f51841a350718c1e75074ec1ebe06a85067a5610ed0719c1801c7107207185806fc419650843108045ac18f40ea07f0aa00db923041afd068b40254c541075c81a380f1065f029693218e810978dde5da489028d1e004e6dc86529041971eafdc8a041d720fea74804025440c1)) (cond (Nat.blt j 28) 0x15b91f01f11039c182c0fea738056c69ee50e817b5736737001c41b4eac187b064cc1df73c1aeb3f707407587c641a04c00feca407fb190a41732733408803a994e0122007900e9c1b0e981a81a003f6e54148025908c156907da7f6e4ca415ee06a071dc9acb9cffdb6429041ce206090036e180100db86704fa01c76571064e0192887b943a0772190a41077a81b3649ce9952e4ac11f67fb00db925052e7f6e4824106307e068a5c943a9cc601725653b21b069f194e810ca6538041c637f1ca8d94b0558006c5f0dd42e590e010bc87b643a069ed90e81a8b643a041c670778403f6e141fdb832907f6190a41008643205bf43b210e0106093f6e18a41db8f96b04032e10810cb8318043dfe590824142b738621a04c61082810a731080400c1e69006070a1ca80141bf300dcb97040145981835004060c800c1c3f002070891cc006fb4cf018c190cec1e650798c5859078a01c6d06ff429d90e015a5060981c7e7ec069e01aba06ac01b20063901bfa07699bd88b41dea51fa01d280ea8438041b3906ccd406ef520ea8738043faa1e0106df43a9cc20128032a19c1ca8db6b06a3255281a64cb2b041bfedc9fb5b052a7c643a07abf71a81eafdb6a05344058cb81bf332d078d41bef06ab41e61078dd1e01dfc26d289c01df1183b6a1e0100da867044c55d818b5077e01c6f069a41d77 (cond (Nat.blt j 29) 0x100fd02e4fcc2d42dc3f02801c01fb8071076a402e58c01074c96dc197a078f98f437ae061c02ec1d1df0cfc1e3f6e54241075376076fcdd001f70b23f00b4062d978c1eb40e507ca36a190a41181d5de45ba1ae50e8172c00fb82ccfb42c43d81a41e81a96c81fb206b6386ee201b01d2d06d06e061a402e5948107388afc19a4068d219364ac1864b92b07f6e54a4152806f36e543920b041db64305607f165b943a05dc9dc400ac1ed3e607312e075076078d83072f01dc1e01e41e9dd8187e07c07d0cb843805da01f85d01fd2a428028428800a83e41eb0aa0a60ed5e07b5074071501ea4556060f01856a44b01efc06bb818aa06480196c07200cb8610403b2e101075c0ff4aa4186c1a1ed9528106cb418e90708f2dbb56c1077a0ddc1ae0fed521904ddcfec19b783b621a0403be0a13bd078a593051066687381fb23e5ac1075b0a987062f0825e8579c19a24fb00ef02841fc1e4eec1f401950cc10065427055066595f88061dd498187d063cc196166407895ef7e5950a41db7f96b041d671560650667a83f20a07fd73b521a043bca062e3f6d50a4173b541a05de56fc197a4f3001c41d4ed01e4ecc1dc18105780b764380418704ff064e81dfe07ba8fe81f7740196a07900fdb93041e7100feb9707fa590a41525ca7e96b0418e8061f818725f9073b8183049306bb93ad40b1 0x42f5cee10681003e88ec3d90d43e10d04f43842c57e41ff90b273507db018fa067b189c1ef8129102e42e91293b01ae0069f019802e190c12a506b0b2004210004edc1d7206013506b7bd0ba078818d91e800f50f713a4312380f30be0ae5f6066e41e7d063dc1dbf07da59442b45e41a21d2e4ac166b7ec07b801e6c064542bc38018210be46b0f92f8062f84a7b654a0402e994c1074018a41b79064d41c6fdb6fd5b041e343e306cb0abcf911a01a2406f010b03c43bd0ad0a83b44d189df9c2e02a17c019b3079dc196707fc02a419e307a00b9626042c07142a7f6d8ca417fa0b7068846c11903c86c418b73f600b6530041de4074081a01b74064c01eb06763af001c18c81c41d01db7003b10988b43a83a032f97e266107cf8e182cc28d7ac18a206290406c902077d13841b0284022c42612c4230e94250eb0e70aafdb92190418a20ea8708041b21126459d43a818a50ea7438042bc1fc1fe70a0076e1107ce8a00ba877059b1dcc3f29ee55281076818db9fd5b049b7f6d486412a1a64b52b0419f10f5577061dd79c02233fd0be0e23fc1250e3061f9ee0187a0ea8728041ca10ea72180439038d1982b83881d3a07cc802ea19c166407da64b92b045da1ee48681077943e03bc029cc901535068881870067a17832a3552c156fa8cb54a041ce00e52ed0e606bd818ec3792ea))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x418c1dbe062883f41c26061be96d90e8107bdc1c2f7e106294195a881e2d13a73b921a04a5bb06980007cd41f2fa73b92b041c2207091c061f9f004fd1e41981d6f1261e112d060a4f064c44c02d48a14f41f27011e44f19d11e05fc1e66065075b839c1936061d1b8dde44fc1ae0008642504021951010ae20507ac81d41928063e129d4b43d41867065f81a3a74b652a041ce7072b5dd01cfd281e2500a743405b95ced88681130001c74073a7b854a041c6ddb8f95b04047017613317717846f701d65314cc1ab70a70be064b4186b6ba13623006be5f841afb6f53c1c01e7707aac3a9d0601073803063c1afc1dfe0ed12b44013317446d27413146e175681d630bc064ac18690fa1b56b876e0f306a219f8306fa41ab5281af9194d829518d4c4afc1e6d078ec1d3b34e2e06be06e12a07aa59fdb7429041dfc009c91ad807585a9818277fb0ec0649c19231210ea074e5fb8218842010800f507d004b84b19909bd1a45c11a02dc19260ee06ce832dd4201768843920b043cc38d3f818d3074f003f6e0c10f656b06f84021908c1fb86429043d81b3906bbd5a94b149cad41d3175b843a069ee10e81841920b041ebe0eda7380490be1c1def73b641a043ec50b86538069f619681531640b041863001be406fb98fc1e3e03f6dd52417a007a901be2010e02983f8036dd941062e01de6 (cond (Nat.blt j 32) 0x41975061d43bc1ceb06307585c9040c1f250075436041c6243a0618def81dfa079d91ac700af85ed2e06fd2dc1aa57229843109057cc1da4065c81872060074f81df200a754306e97612c1079c84062941fb60bd46775a643a054e988681060f404b21754b15ee075fc1da31431d90e01061fcfcc193007a880299084173f068c41a330fec758041dec3a600ad12b55070a42576075ec04ad1701721b44ac07907689406957013d13f06806a070a01804e43f01f6c0fd0fe1281296716f717318e0b507db86b469150f348406c13b26d12b5eb077b0192e064984c01ef86310fea758043b29d60117b20e8c18b417c005b45bd2a92a46c5d076075fc4e9113c1701360f907da43e83ecb07dad20f03c1995b41cff1250f80659dbd0a097a01b2f26a061d01a01c41f27078e41c0e166012a45b05b92a04d44959b50449070c81ef462d49c075075f84e44ec5bc3e01f680f90fa281f6a0ef381d30065a81db400ba765042c01cfd0f6065942126061e0b069ac1f21070e41b9fac1c05901e375404a74a617e1a7073075f0188e064070885b41928064817a43e803a9d5010eca738041cec065929f2e1a810ea5308041dac062b297190e8117337a0059059928528059c4b43c01f600f10f2ba7e96b041f610611c94c1b01d751301322039850749c1961076adb741cf50fb0ee064f402e19481 0x54e82d18a43dc1ded062a81d6d071cc1ea94fd0a2941de9078cc1ff51a4174762075fcb2b806e8d9f4c68da41f7507fb81ee1289064bd881bb5bb84eca9209058884b1e981a1a6dc741ef84f3062854ea4868107acc18fa7fb07cfc1c7f007f02d44061fc187e831920b052ec02a0c48107bd002f8066b54ea1068107ab819fc063d418f907ce9bd01c7a013b5d8818a806dfc2d9d8401f64ee2f56ea4ec0ab6202af441eb806cd9dd01ef607af01e4186007580cbdcfd3fdd80192606df9d8404ee4ed1b16e91f54eb2f4076ec19a9062a42a97fc3b41de3062801b35076f41dbf07fadce1e62a1d8b1690f9c18fd065f5b91d8018a60600649d58032a10e0107ce17071d9cf81eba073b832a15201060f2a16e4ac1d952109058e1486810139cbb93981db5073e419a30628c1c41d6f06cbdea01838241eb506bfc1e697f0111e802994841079f81eee63a852a041d6f01394bad391b801ce6076c819a0062801b2c7a50fa076d9cbc2e9886014a142607ab418b2bad854a04c8c18b3072fb2fb61a81ed8f95b0401a52e64bf6bb076b4197b061ec1f02fc1db55ac0f516c13c063941a41d675f1074d41c3b076c41dfb07ef476650fb00a84320579c1ea86b576e4032988601caed86a07fb610a41bad843a041ebc4b7061941b3c079e018bf7e007c901c64012e8b812e47847801da7)) (cond (Nat.blt j 34) 0x488950b567816423c067b42bc4ba864290419e81ee223224222066a08b19fd9e50cc1c2222b1e1001deb53a2601fd1fb539220067ac4e130b30ad00fdcb504467518586996e4ac10a4b48e08bc1f3f13ea6ed95a0419be06e72006df818f20679019f01ff220078881ba0066908a05859d50bc89c053623c1fb1f923e33c1fc0679c4d0f0af0a97a0060d81fe907f96e9950a4106dea9d2e4ac107c841d63074d418320688da9438cfba65219041e26077f84cdd2194a81465a86b95b045ba85219041822dc85219041903b2152010658dbf5c90052d23307d066f121f3066f84ac6067b8280c74c852a072a3656c1c8ed95a043b2a1a016f56f4014a07a549dc8c7ac8b8cb81e018281270a0941fa707ae41e7f077e41df5077f5cf0036ea0c10678818e2072881b6e0b062d3c1fe007ed81c24341ef40b1074a01825074f01d3edb952190428e207eb53e1cdc021884c1dba8219046066cc193b25fd1d32a0a817f4064f1d2a14a816f8061caa32e5681fd9521905be803254fd6fa22552f5b5061bdec5fd01ef407ad81bf800a62110698f64ac13bc3ba33006be83b1d0e01013e8c846f13e5bd81de807de9cbc306fe01d2c07e981fae0fa077c019b6062d818ad077b01ca447c062cc1e3c064c92a56c402990c017a907b8c01be1bb4f72ff2204f94f86f40779819b4062d02880218c841 (cond (Nat.blt j 35) 0x4bbc02656a600aa402a1d0410098c02a59181015f5194057c00a764404023b060e4027f00b743204027d123009f0029d0c81009e82f002362a6015c4ae405701ed015bc3e4056e12b015b46d4056d23027576827356c1188ca801986ec1a2a065a0186d2330a0801ffc07fe81cf406ec9a13d57d16b0798819ee639064ec193d069d03e080dcbc4c019700065431040068884e06987f8027056a37056922f22b230063068ac2f4186a067ec5a111829670a0941ff93bb073ed774a652a05aac1d78068e1ae81e3c11cac23db890edcc819f27347350159c2ec1923dc8641905cddcec18f9065f1cd9cf4007fe41cef075f41f3306190022a56526b22856422b067d858de0be1f11e11b306889a85a905b49947064809205ec50e2065f01a6a0ecb758043cc1d6507cc426e872607ebc1ced0089958d5888a5c0bc67f16b2630b66a50b875b643a0419732346a0064c0026722656122456067d0c18fc1770a1e089c19f211a0ba169238067a07b46f5a801a220a09080eda658044f82cc2d81e2b0bc7366e47223ee1ee07ead0dc1ce95eb07cb41a65075843bc022253e53f220225602e19ec59c8d819e6728067e04078a8026422322153e53d2245c2dd9e85988f87a86e99f44f1ea018f900ea864041ba417367d7fd13d67b470065b81f2a0b26e16ff07ea01ce6001ded1ff53c1fd36253b 0x69f259681012b85e0036c7bf00dac1be1012addd003ac53300d829f2592810129ea16d92c100d91296a2e5928100d8a9ee5928100d80e8d8d804a0a8b864a040678a5b764a04037e5fa011eea2d9528100decac80478321011dea2d50e81011d5dac0331b94d92b040374874d92b040669068e0066827e0199c18b3011b5eac036e236019909b4066327a0198698ee4ac101980990036807284036707290063d072940364072a0036412b00d88fec06395f900d8210e442c1001832fed8659040060c199402f726b00182e060a00631076a406302b3018bc19e2018b90d43d402ed077a402f0077a80333077bc006099b8402ed226010beea1886410018225bd00182173100ba0aa807ff5aa00b9b6e54824100ca41e74017fc1e7501fe92f802e173a00af8b9802bd2f000af1f9002bb2e200ae832a1ce0100bf43f1d0e0100bec3e802fa067bc02f91f100be0329d0e0100bd82e9d0e0100acc9e805ed23b017b0ac802ac63600aac32a1c60100aa82a5cc60100a9d88002eb0c743180402e90a743180405e1060ac02a10ca87080402e40a743080405b9060b402e1064c007b500fed950407b36ad009e88c8027400eda95040079940372e1c100ee1e9003b76b6009c5c9403b51ae001e3f00dcb6704027100cb9640403b01b100ebc02ea18c1009a96fc03ac00ba8570402685650028e8)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x10f800b8732041a6c0a1e41ba106b901a790a4942b49e42d81bef00417d1a00bf1770fc1790b71681320fe1e206ea829ac0ee1780a1d81fec07ef9cc0298290293606a90bb6a1b656c107f0e200d9527041d81ab737467e0ae072f8488ca58f5c88017a17d0bc1740f91760b41651bf2c180186a062a0293106df428cde4c84817932c654d92b05afcda0196f0a0901f0dcc1d0293418287207fe01fba854b92b041fcdc4d0a3fc3fc3b03af2a3596c106f818e41fae06a99bfa9f2d528183b521a041ca6001ba57ac7a9069881da737837c37b006e04062841b761760b516d07c3722fa0c1ba4060a5eac1a610760a3d8db41aaf06b0a4c81e2a738652a0401740b316b1b608187f07a0f016d0ab13c06184292817112616c0a1a81fb22e106b07406c06ab4da81ca006f901efe0f80b7076f19d1be0bfc01730b216a0ef16c0aa0a7fc706dcc1e41c7d36f06b8cbdc407afc1ebd00a75440402a151010a3d428f10757a607ebc00a7f04e02a150e0106aec1c3f07eb5e92e17652c10768819a4005a85b42b03ac6bc1b7707f843a81b73069948e09e459c2dc1b81ff516b07cf41b41ab936406a988e41e3d071e4292f0799c19f906af419fd062e828653722630018b07bb012e81aef0018ae5b9012e01b6d00dd8182a00dd4182100dd01b7e0018a94ea0018a8ed6f95b0404b1067ec0367 (cond (Nat.blt j 38) 0x4ef51f81ff60c1bb81b7062081ec18a56fb0a5b0006c9c1a00144d07e01be00a0a86b4c0b62a20a5e04cc1bbc3c1da406ba46f81aae120076a8b94019504c10638029d5060106c901ea406484008d884c47d41bbd0a09c6a890b327f0a5d44c01bb9301da106b986ecea84a45f029370a4cc3f02dc1af607fc428ab7e82a01b23b82e2062f81b2306bfc192007a8c01f41a9202c8ea4b0ed9218044b81bb712713a0a39c01950d81069a830a4d02ec2d01af30e5065f81fee0a2a2e36552810a3fc9f06b8ed0aec196807da401a5102b829829661f03a50a5a870cb9218044a478cbd8183607cc42e41d3f0bd06a944c59b01bad1ac7315e0ee486810a28801291ed26d0b03f4129ee4868126606dd0f943fa9c601004987a81bb20a6d09a89904906846a02fc39c5c05fc2bc2b43b698e013f03e71a42c80c29c1b71370060e81b693e20fe5f52651b3061d0293b079e428bd07bc49fc1bf50ecb868049b01fba063955f57980246886943904845f82f048c79c1baf07fe44881bab37c06af89c41cb10a59c1e7f07a841a310a3c431a1079dd7d8021949410a4e03b81f7406ad818f10a1f0ea49e801a30e206af01caf1e537a0a4fc71a017a12006ea43e44b028b907bb42074d4182c0b806506fcc1aa72bd17d0a49c1f7306b989dc287b07cf49e4193c3a800306ec06883847903fc1ba8 0x45d45a8eecfc41be6123130301abe2620a0a903ed0059c7905a46ec4f01ab606fe41cbb06da41ea32b00a500de418c1db822c0a5f81b3607af02b4d1220c1de00075310044e41b3a06ae41935066ec1baf008a8ddc1b340ab1662aa0a5f07f41eba1be0612a40cfb41abb06ce4eaa9ed94e81064cc19b942206eb44d0016a0a5e81eb82a21621bf1641c2824104843b0192306d902079f82842802822064943fc18fe063fc00a08c3120064881b632a116e1633af06adc1f7707f86cb94a041923063f418fc003704fc6f05b01ae75fe06ed41bb9162335081e7b07dd4eb41ab5005808901bec27e07d07b063dc4c418f600913d1ba16a0f81251a906acceac00c3e0dbc1b2c0a5d0813e22206fa89f04f06e45a45d818730fa06fb019b206b917ec18e407fd0329cc60106f844b818f3063d01bb10f61231a706ac4df0006ef8622013a1b716713c3b52f406b8831601623ad3e30aad0ed01bb807ff04881ab02343bf0f5b8d943a0400b4547f8dac1b2807f064bd5984138076c84b01aa706ec81bea1200a2c9ba959cc5d5028183b641a05cf8013606efd20769c1aec1fb1351b21b006c9cf0b93b00b10a5c483681c7bc22a60a2c41aeb070c4296d06c941eab6fc063919e01bb91b873d0633828af0073671af382e02c029701fa3af0a5d04d41bbe441da606bac7804d06c42d01b2613c)) (cond (Nat.blt j 40) 0x10ecb738041c7a06e881b7313913732e06cd019a30a6d81abc07bd0293800706be47f05ac286d1aa07a130077bc98c5fc7d29ee18e81328369077e01ebc00db845041ab91ad2e5064b829350ca7518049e29d6d0ec10a78c0075077c8206bd07dc5984a01905e41c22077a81b2f1a512b23e17a42144fac1eb806fd8c8c58029e273a078e819b50a4c8cac192732806db0ca8007423d1a406fecc0a4c41ab5083bcd901ae61ee4000841761f307ac81bfa23c1a307aa01f7e12512a6af6b93b717e3c0204d18d01c8688a0a4bc1ab31b70cb9548042c5706cc46ec6881bbc06fa83e84b419ae078f04f800701a020292d06ac41bf72390c1c25062a81ae206a843f2e1e01065c4b078f07a4fb4cfc3e01ea45ad077c97840101b85f860a4ac1aaf1711ed065b85cc8dcadc28eb0a0cc3a46e01ea300cb955041da0061e0196e0a790296407eb03f50f425bf5e10b006ea81bea161001b01d2f0690680f57770eb001ac5ec30a4a01aac2ae17006bd83f84b21ae55281138079fc19aa0ac0ab17f0a0b41de912a7bf7b806dbc1929064c0006fc01a4ab05b07a45b871850c4e84ac4a8282e073804b41ea8073d82ac2a829b60a0b04a4206db8192f064a1edc1929077a0bfc5f807bd064b01de72fe17d008c05a879c1cf806bc98a4029d4d01062e86d41ea5124301bbf001941de20ab9141681e5 (cond (Nat.blt j 41) 0x10a5d9b073f81f7e0fb071b82afd00dba750429e716106e986e41c69cbed87a0428ba13452d0a7d01bae07cc807488900a4944c41b690aa9c28e50a1ec287706ddc1be10a7d42b78247c01b2752307eac5fc5b802a15001062c45d4292a065fc1a3b072d01fae068d81f3c0a6b040a6d829720ada41de807fe821a406ac418a67b00a6a80079ec1afe31a650a05eac29a801916a1721ec07ced45e60ca4318045bc02550d41caed84a041af9075c05f8055606d84287306ee4286f0a9fc4a54178134075c47076ec2923072b41aaa07e9c1a2f18296b073cd0068c6eb595281077b81f72865d92b042a2b0a6ac2aab0a69c18a8f9521090419750f3caed64a040407d430a3e0490afddd45841fb4068f41dbc068bc03c28691f400a86420428f606ce8286c06ec8488d17172d0a2d81b680a7982a780da864804296706bd81af47e800a8656043881efe0e506284196f854d92b0450a584ae9cd41d6300a5432041db413f00da545041ffd178c7eda5a042a246301a1632075c801c807396eb619281068881f640a5f8029508c10e000ca544072bb6168100306bfc4d41ce02b10a4e00081f65006886b49981f41df213328287006bf04c05b87fc224532c101dfc07b80616b1b22ea064cc19bd1c293a209f829ea00906bec4bc2aa31a0070a41f01df106cd85e45fc7f06b069c1aee0a36c28fb 0x428ec00f0a900b8653049bc1ab1c86d95b045b428e90ec86480432a1920117d0709c1fed067a36dbe56c1067800082a210032710031fb0030a107ef00101ca9004262003072840082b24001ec1f02aff7dc0a88c89980890c296b0ff0729429771f5074f41be206de06f8007a6028f2642a3007db9e0a6d01bea6ef066a4007907a06e95d682a211a8586c81ceb2242702290c293f1c2969069cc1ca31f306afc206e88286f0a7b42837068d92881e731bc06bc81be006ce42975076a4dcc00787190a8801ba41a7546c41cea0a5a01ca21f206af941f40a5a81ca40a4d01a7258296e22800b864204293d0a1ac2a790a9bc9fe8ed94a810a9a81cea07af2932d8a811e4b62d91b040073241fe12905d426b0a6a429fb1a11fe22307f9451d5ac1cf1073a4282d1880ecb54804032d51011e00a79cb087ac9981c7b0a6955ac2a690a1955b15b44b000703544429f817e220543620b0402588141543610b04025840411bb5301b407ef81ce21f756400b8644041fb900b85400429362621e6181bb10a0f81bf80a9881ab553bb52d91b06932d4a810019cb2029ef6f32a18b646c11e074b862a0400640828bc0c29fa07ce08146fc28f4071882b210a4d81bb407ed800631c41ee13706dbc1c710620ac8029350c69828f306f9c1fb50a2fc1bb3a5b864a041f360a7e00062061169ee19281238))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1266073c10a06ed0dc8f42d0283230006f0ea06d0603c283706c9830758c283b06cb469429230a6ec19a00a0841cfb06ee069c28650a1fc1ee3060ac2427401d3d00afc9cd3c41aa5003a01a8ab8d0b08029a70a4a4a8c6e86bc6fc28390b10a0bc29b906caddd47881d3b2851a50a18c287d07dcc1be427227a3a9f19528106ea41ffe0a8d81cb0ba6532905ddc8d83a99520152200190390af82af30eda6480428fa2a0073a08d44072a01caa0ca65480419fada653290419f80a8c08908a41bbd06e8c9cc00e0701ba0067dc2a2f067e01cb522222706ef01ba2272002fc1e341e6078c029a41a80a998036d94c168417e0a3d41ce323026133e067d50cc79019f60a8f41cb3c8ed64a047fc1df8001842f02bf4501fbb0a8ac92a206b901d2f0a3f43078c478c29a11a50a98c28fba7cb64a0520100b917f541c3b0a3ec6b002a191010a5e1cb429aa2a300965270440c5d61b2e5681067e51067c800b60a0c4286b06ec95e09a000b51f81fd06ec55dc99c0282cdca029a507ff47b09ac8943073946ac7b41f651fe1721710aa9c28f3da86529054d8e341c34067b819f5002c485dc9829a31ea072bc8b01ca90a3cc3fae1e0106bc36e1946410aee82aa30a88c2aa51fa009521504cc94d45d0fec3ae552010aacc1a2bfeb91090429aa06ece18ae46c1002ace1bb079910c85f41d6a (cond (Nat.blt j 44) 0x41be50a0c0b8c9b49947981d26073b81d3227d27f00feba4041ce50698c1ce1241a64c8eb65a0723ad9281201cff77f1f608296b077f42ae106fc81bf306fc0a07098d2792a00ac941c32389b801290aaa030a0d8ea43210c60122e070909dca0ac8c012750307be01c2312d06fc29d6e12c100d482942a003a995010ea543804bd01d300a5e850abf82aa8272c7ea64a06952e4ac13bf0aae1d72e128100c0ff0a433826e0abf81ff206f9c1be50709f1fea16810709c9d1d3218a81003242a550e010022e300507900a65450400c3d9dac008bd40082a2e001a99082baa0a0f48b028650a7941b377a1073c46bc1ce926e0a4b51808b41fa51b21b0068b09981a2b001e03cc1d980a1801b2f3019a9075b0282a0a19029e406cd86b8292c201cfe0a79872bf0a9e89b4a889f42a76224073c0606cac192b47a227438521a049801ae80abcd0e084281a3cb82a06e0b646c1001cc3b81c4190283b06ca870759c283f0a6fc19a40a095306cc46a429270c2268073ac1cff06ef08c08d41ee7060bc6010a9307580007106f0ec0910a0e41b28141d650a0f41b2f1a70a495de4a941cfb06688ac82c240a48c99c1cf14291bc4383e623e3c2d428330688c6b0d068901e2706d91007aac2a6b36c1f2001c01b900a0e01b27101d640a0f01b2e1a60a491de0a901cfa06684ac42c232e5082922 0x47e82afc070b41c2e29607184b2b47e17be003983a41c45901b82a69009643104a8c2a2c0a8a1fc419f907ae029a4078d81c2b070b01c3b070fcaac28f82b2069e81a7e2212202b542b069fc29a20a5e81d685000b80670e40e706f16206c33327a078941bfa06ab428652a22f8102a277f0067e01eb70a68c1e35070a81c2b070a01c3a070f82bfa0a3dcac41d3d2201ff0ad9c1c6a0a6842979081a79072e4ad10a81a7e0759d30039858019f7069e41aa3776074a01ce273c862a042eca9000b506406b0e213f06c067078881aaa27f06fdc28622773302fe0a1d828742030aea07f02941d6c074c029b60a4e819363c1cf2078c82af60709c1c370a3d1f1e8747d1ca8ec65a041cf72ae001882cc4f04f419c1a828742752f42ae078801aa806fd428600a5d05102a3a0a790297a0a5d81d2e1f80b81c1c76073887c82af4070941c26069fe172d9281070e01cb306a8803b21501069ddedcc7b42aa01f0660b013906406713a0bd2722f12ab0a5c40372a1c12f80a1b8031951410a1bc1dfb06a8c1bf00a0ecb0b300a8654041cbc1ec069e4fe4ffc1cae073aa9d6d92c1069c803b195010abb01bfd06ff81cf47b10b1bf72150a41070c03f214e0110a8a14ee4ac17ab0ecb858041a77004c02b35070e01c36dc862190400a44da59b12e2ff074ec29a52eb0a59402d95141077c01a78)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x43f8dcc8f82b2832b0a6f01c7f3bc2f2006884946842aa70602e20613737c28b96cbd02079d41979075cc3a029b94640769c1cbb002b46842a42b9406068bccdc9e0a2e01d42a6a0a2f82b38071a41c6a071e41c7d0a4d850a88029e236822a2a80a12360adf01fc73e3a8ed95a041f41d310a6dcbccbc01d39669eafdc5a041a290acf9fea9f150e81002a45f44802a84882a66071981c79071941c750acd0db9a0a2d01c5c590241d722ef336076b81974075b803b2e54106b8838aa32d9681fec92090429b146222f854c92b041d7e7c1a9fd41a2354cb62a049db62109042a188601003d41fc5d02885d43e83b2992010a2c53f43b8032a1841a7c864a05fa01bec069e01ce943443a7e7072899cddc41cab0aca41c3a070ec7ec1c6e0a7c55d02067f02b77071e81c780e7003d81fae1b64ac1071fd53218a817ec7eb005b85b41ec3ccd1cb80cfcb0a2942a370a2accd08ac032e55010a6901c7d00eca74050b90d01d713ae2e4072948842b23070d01c35071901c68103981ce30c7d5f95d32e4a810a7a9f9c2b6656d7e8067d41c7a005a83bcac8ae41aa50adbc1c72071c01c73002a32074f850059c3b41d45a02a6d18aa02a310a2941cedcaed95a0438832950e012210a6f41a7d5680a69c1e390abf41c2e066070f8ab801641650720a5f088c29a43262b742742d075a8e9c1c7e 0x10a88c19b95e4069e3b2fe5ac106be028f81274a3004f459478058da2fa3ab3b1302cb307af41eb30a69c2a21069d89d828f70cb851804a0aa101dea542a3408c84c981fb00a0881aa9003ac5848ac19f60a2ec1fed0ae8c1aa8a5cb83a04196c067c801611bc13913f20286358bd8e9c1eaf0a7f4de09d01a720a3cc70a70eda758041eb80a3e0036e18c12741e000ca752041fe807ea91dcbee9d364ac1067c02b3d53fc7ed84a041ef0006d42a3d0a7bc1cef27100388f0740adb01c7d071f81d24241af708a8ca9429ee0c6ccbdc01b4381cce941cac061c0beceb823ed0c2baf004e0380dc429ec0a7d09b89d41909a01f3c1a80aba06b000bd0bf3ac076fc02e9d5412770aa982c41ba706c077d81ce0281ce100ca734041ee10ca3108068ed48681002c86b42e42e02e84c073600ad93fa550a41073ec1c75071d0df42bf5269a7cb84a049d729fa56c1a7cb85a049b01ca1061955b018ef2f00a4f8be48c8f888f82ba4077c81b7f072e29ed50e812a4072e02b63064bc1eb92352340aa8400b41a70663780a9c060a6881d78102b3e071bc1c70071b41c7f0728f1fb656817bb0898c3b0293b07bec01a40b21a536206b9c1abd074a9f075e848018098029fc0a52f40aea81cad0662e90068c69030aaa4188b8c2a6d0a1dc1e6b0ae8c1abc075e5375c864a041ae5461074a01d7e) (cond (Nat.blt j 48) 0x4db800c4c81b7d003381e220033cba80082cbf00212f075c400828f40081c32888068cc0affc2bb70aed41efd06dac1cf8073f0d80d9c1aaa36f07bcc1daf07dd48b819f7076de972d928106be81da806d94ddc2d4017b17d10812b1fe1a11a328fe01d6f07590c941dab0a8fc1a365a5008543204acc1d41d6c0a3c01efa0fe0aec8293a0aa82972e12815fe067e81af7374069d80202b7e0083a40073a80063720053720043730030adf0008f8001f30fe1741203e406d0b09944910aea81cbb072f080b0f0ac0af4ad82930073ac18af33a07a0a6a29d324ac107d9c2bed13806fa121f40828e107c8c1ad6a17e801741f10fe18aec292e48f88ab8f072e41ce90a6981f66137441da2401a42ba827a2a6072dc0329d5c106a0b08c1de95324ac10ed33600ecb5406a3b2d681061a4cf4186806f007b03e4a072d41cb40ae8cb0660ab0a88c20a9ac2a2d2be07391933333e3e642e2752a1005a05c05b83e0ea02a2a242ba20b4941cb40653250aa102a242a62ad2b31e92a032d0b807c00cb856054ea18a81073e42af2073e1ebc016b1e816d0f5241df91f600fecb70429fe141cb0072bc2b7e181842bfd2b75c2924072fd45e932efeb9209052b8399f0da5438041cf400dca57041861060fc186000580274bf4eb8e06acc013f1651671e20dc2fc3ad3b30a9a49d01def2b207ad428ff 0x10020c8a100748000ca))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
