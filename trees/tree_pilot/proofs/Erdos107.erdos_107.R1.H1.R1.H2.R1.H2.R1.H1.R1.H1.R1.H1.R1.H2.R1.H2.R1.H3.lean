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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,true)],[(1693,false)],[(1110,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100000013c100fedc404013d00fedb404013b00edba404013900edba20400a400dcba00400a200cba860400a000cba840400b600fa9840400b400ea9840400b200ca98404007800cba740400bd00fd9650400bb00ed9650400b900dc9670400b700db9670400b500da967040242cc0366184100700a98610405802a5d84100400a8761040000000f041a80261d94100184032e950100b00a98510400ec00b87550400ea00b87510400e800a87530400e600a87510400e4700261d5410024000e1640261d4c1001dc036595c1001d403659541001cc036594c10029c02dd940100294029d95010028c029d940100284025d950100000017c100cba440405c02a611810040098747040000001f040261d14101f00d9647040740365914101b00d96430400a10087545040700359514101a00d65430406001d950410000000fc100a9832040064007653604006200765320403c01950dc100d00654350402c01950cc100400d962504000000af04036588c1004006542504000000bf04019508c1001940210c8410018c01d0c841001840190c84101f0054325040740150c8c101b005432104058021d45c10000000bc1007651204048025084010100074212040380190850100c0064212040280190840100800542120401880043213040100108408100000027c1000008f040000007f0400001bc1 (cond (Nat.blt j 2) 0x49e83b6e9e01007943f2e9e010078c3b2e9e01004d83b721e01009c83b6e1e01006f432ea1e01009b83fb6da01009b03b6e9a01006dc3b2e9a01009a03fb6d601009983b6e9601006c43b2e9601006bc32ea1601006b432e9d601008f83b6d9601006a432e99601008903b1d9601008883a9d960100880329d9601008d03fb6d201008c83b6e9201005f43f2e9201005ec3b2e9201008b03b6e5201008a83b6e1201008a03b6dd201005cc32e9d201008903b6d5201005bc32e95201008803b6e8e01005ac3b2e8e01002f83b720e01007e83b6e0e010059432e9ce010058c32e94e01006f831d94e01006f02dd94e01006e829d94e01007b83b6d0e01004e432e90e01004dc32e9ca01004d432e9c601006c029d94601004c432e8c601006b01d94c601006a81d948601006ec32d08601006e432908601006dc32508601006d42e508601006cc2a508601006c432108601006bc2a108601006b429d08601006ac21d08601006a4319086010069c2d90860100694299086010068c21908601006841d908601005fc2d508601005f425508601005ec21508601005e41d508601005c829cc8601005c021cc8601005b81d8c8601005b0294c8601005a81d4c8601004e81d944201005ac29084201005a41d0842010059c190842010059415084201004f828c84201004f020c84201004e81cc84201 0x100ada6194ca4100ea7fb50ca4100e9c3c772d0ca4100e976e90ca4100e8ff650ca4100e87b650ca4100dff7250ca4100df76e50ca4100dec3f6ea50ca4100de77210ca4100ddf6e10ca4100dd6ea10ca4100dccba261d0ca4100dc7f990ca4100dbff590ca4100db7b590ca4100dacc836590ca4100da76d50ca4100d9f6550ca4100d949fe6150ca4100d8cd821d50ca4100d84befd950ca4100cfcbe79950ca4100cf4bdf5950ca4100cecbd6d950ca4100bbbfb658641002e76ea58641002df6ea5064100ba3b6590641001ef72d8864100b93f658864100b8bb658864100b83fb658241001cf72e58241002a76ea5824100aebf6590241008bc9e261d90241009dae61cc24100bf09d261d4c24100acb6594c2410019772d8824100abbf658824100ab3b658824100aab6590824100ab75950824100aaed950824100bbf650c824100bb4a9d950c824100a83b6584241009fb65944241007ca61944241009ff59504241007ba618c4241009ed950c4241009dcb2109040272d9621090402bc0fedba80402270fecba804022517a0edcba80402b60fedb980401760fedc880402b20fedb880401720edca880402ae0edba880401f90fcba880401f70ecba8804016a0edc9880402a60edb9880402290eda9880402270eca9880402251ed0cba98804027e0fedb7804013e0edca78040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x50cbb661d641012e10c37261d641012d90bb6e61d641011b3fb659241007ff72e59241008d76ea59241007ef72e19241007e772dd9241007df72e55241008b76ea55241007cf72e15241007c772dd524100f8bf65d524100f836e5d524100ef888eea5d5241011f3b21d5241011eb721d5241011e36e1d5241011daea1d5241011d0fb3e61d5241011c8fab661d5241011c0fa3261d5241011b8f9ae61d5241010a7fb5952410109f6e99524101095083f65952410108cffbb6595241010876e59524100fff7219524100ff6ea19524100fecdb36619524100fd3fb658a410069f72e58a41006f76ea58a410068f72e18a410068772e54a41006df6ea54a41010c3721d4a41010b8e9ba61d4a41005e772d94a4100f8bf6594a41005d772e50a41006af6ea50a41005c772e10a4100deb661d0a4100de2e61d0a41005af72d90a4100ed3f6590a4100ecbb6590a4100c9cdc261d90a410058f72d50a41005e6ea550a4100cbf66150a4100cb6e6150a4100fb8d9a61d50a4100ea7f9950a4100e9ff5950a4100e97b5950a4100e8f71950a4100e87ed950a4100dff6d950a4100df72d950a4100def69950a4100de4dd365950a4100ddcba261950a41004f76ea4ca4100dbbf658ca4100db3b658ca4100b84caa61d8ca4100bb76614ca4100baee614ca4100eb0c9261d4ca4100d8b6594ca41 0x1cb5d62b0405f1943d62b0405ef543d62b0405a2965d42b04053983cba2a04036ba95b62b040369a94b62b0405e5a43b62b0405e3843b62b0405e1743b62b0405bf843b52b04033fa96b42b0405bb43b852a0405b943a962a0405b743a952a0405b543a752a0405b0528875962b040526874962b0404e9854962b040522873962b0404e5853962b0405a9843962b0405a7743962b0405a5543962b0404af4f8876942b04057e4f6875942b0404f4873942b0404b7853942b040530965d21b040533654d21b04052c963d21b0404ea987b21b04057165b421a04056f87a421a04056d73a421a0404e2874961b0404a5853961b0404a3852961b0405644bc875921b040470865921b04047d854921b0404b6873921b04046a863921b040477853921b0404b0879631a040473859631a0404ac879531a0404aa879431a0404a8879621a0404a6879521a04052d4a4879421a04052b659421a040529839421a040527739421a040525539421a040522758431a040521520758421a0404ff658421a0404fd538421a0404f6658321a0404b5543621b0404f7536421a04046c873960b04042f852960b040468879620a0404ab543620b0404a9541620b0404a7543610b0404a5546210a040233fdcb969040269feba969040267fdba969040420265dba97590404bedba87590404bc434fd987590404ba) (cond (Nat.blt j 6) 0x40726caedb8a0404a5ba9fd6b0404a3ba9ed6b040720caedb6a0406fea9edb6a0406fc5fed8edb6a0406fac8edb6a0406f8a8edb6a0406f6a7edb6a0406f45ff87edb6a04062da97db6b0405fba87cb6b0405f9662987cb6b0406395f787cba6a0405f587cb96a040624d97f65b0406e263a987f65b040620d97e65b0406bed87e65b0406bca87e65b0406becaedb5a0406bcc8edb5a0406baa8edb5a0406b487ed95a0406b287ed65a0403fdcb8d95b0406aeb87d95b0403f9cb9d65b04042fba9d65b0403f5cb8d65b0403f3cb7d65b0405e4b97d65b0405e2a97d65b0406a0c87d65b04067eb87d65b04067ca87d65b04067a5f2987d65b040678a87c65b0406765ee987c65b0405e567487cba5a04067287cb95a04067087ca95a04066e87cb65a04066c87ca65a04066a87c965a0405a83eda97b65b040666a87b65b0406645bc987b65b04066287b965a04066087a965a04063e875ed4b0403a9cb9d64b0403bfba9d64b0403a5cbd954a040636875cb4b040634875c94b0405a387cba4a0405ed65ca84a04062e875b94b0405e9a65b94b04062a875b64b040628875a94b04062657e875964b0403a9ba9d63b040622875b43b040620578875963b04052d576876943b0405fc574875943b040572879653a040570879643a04056e879543a0405f4758643a0405aad96e92b04033d 0x107b87a543a041e54fc052e3646a74f24fc56631788d42c7257231a472b63212c1207722c02ea1cc116967a3710cb87180418c7e89e21ea5528163fed6210904892d4f58ac1b54d62b0402950c0100ba5330432d50e016b10149002ea51414e7556dc02a50c814206f76ff06b57c00a974005bc59d9be05dd895d9402590c8172a53000a87420402ea114106842a00a84320432dd0e011f272c4a446e1c1d50c2010754318050d884281843921b07b64842410174e44f843027ab7d854a041d0c42010640a85318076e14ca41ed853290432e15201280325412cd2f54edad9a8d4bd4cce061503b402e9914100ba74505ae16857956f4029d0c811b672a36e7283f833a1b83b4162dba73290432e1d20147243c1741660a75408041832ffa6281cbfed8a049d49ece427fe921090429032d0c20156d361ce810a731080488406ee0a965380582ad137012a8a998812992914c13a12d03f2e620127d543fb662012f41970b965380420024c4c9acccf8ee89884f0300ed5bf4fecfdceac1dc70a753180475aa246c86a08018c89dcbeca8c4bd6f4db46a6e9f596c1ba8d65b042a150e0100a754404fd56941c468eeb65d2810a87438046ac043a424531620b048d4290c420100b958a1ab803659401ed6532904036551c15ba3aa12c00ad42b56bcfb4cfcdac29d50e01cb9ed6b069ee59681))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x43e950e01dba54290405a80e957200dba9105c995ad5d56a5c80da42e41e8707100da653046905e03bd7a9bed8f98b81b81bd57b44b815ca53f8fa802ea184127b27327f6b907b5b559e18bc4cb59cc1f032dcc2012ca302fb2e3f9ac138f00f6fb45ec12d13894d1eb95c15981b06801d42d03ac1a81ad8a8d92eb66128147b3b70e25a31bd5b10ebba8d64b059b82b83bc9d89b89e9cea58a810a9621805acaeb6552810b73208041cedf610e81b84d62b0432e10e01cbfd98a042cb67f99681d84e62b07f9884241014e019c34aebad854a05ed42d158428828c2902b405360a4702ed8a9b9cea15d197a23b64e40a96518042c46b568402a1c4810ba2e0541e8aa032dd46011c796dd7652c13f046ced9420904bcc7b47ad45908281359d82a144201316420a050c8ac0052d07b4c2c9af97c4dfd03ad1a500a873205de12e8d0722a60cb7318055dc2c42c8a8d3bc2a14d55a5da19ac1b801d50d010754108059876e150a413e60a964180490064103050c5882c14f50753108049d2df614e810cb853807b6150a41077019d19c8fa8ef81882a590e01063014a13f84138341b028c02e9d18100b874204322666c00db5ac0fac2a58ec1dc6b4c8c0241a13e94894904d04c81fd7b96f842a200a871004aa8c871a059fc06ac7a6291fee9358ac11a82626360b8731804884029508c1 0x10eca8780461a64e50f84a9f2e16810fd4cc5446c207e07d4ba07312037c0fa0fb00187d529061c01fc02e589410fe07f0f837a0f9001b96f41ec1e8016a32e5681477011dc962190568c1dc6b2a2e59681a7c965a058ec032a15010730600feca7804062e4ee26a63e00dba85052ec01d50c811320c75438053b418627a469dd028d94584199d21764d2d54cbed98a06ebb662810cb8658071fae9681db86429043b1d0e0125ce46db96219055d01a019c195474ca82a041836ea08641438210a04008621080449dd0a864380405fd4bd23962d07500ba855040295094100a85220402150841dba842904183c0085321076ea0ca411614a06a000a85320552a58a81060918c0395cf772950a414a10fa4e34b5060a9db0036ea5415b4372bb662814803b295010ec54380470f833100a8430042bc200257346d0ad0b300d3cc403b590e01db96209042a8043f648424154cb92a04a0032a196010ca8438076ea18a41438621a0400feca58043b290e01ecbfd9b0432e59601a4cb92a076e590a41db9210904280bf3590c424107a017a83e510fb3e21ba6bc4fa47847246246c1231ea32d96811432a596011f2cafed9a043f2a1e0100c0f63bd6b71b54f55e546d0f4467cbfed6a04780fc10f032150e0100c86540723fb5a810fc8738048d10d95c9bc6a7fb5a8112b00fa954043fae9601) (cond (Nat.blt j 10) 0x122e067a3b852a057c17883b2152012b721486413802b553d5f51fe00186a0fb6b25dfed25818c280b903842bc3d98883d43fb21e012eb0638d067353f4f52ed6e10a50764f10a80aa1e800cb874076e1886415bb1b43002e9d0810ca74380429d0c20100ca874042ec3fb28e010888d7b088407e3c8ed65a047c47fd7890d4842811b8a3c852a076e14864101a903b53903b6612014e72bf6b30b21d40a00726657b7062d7fb5886415301dfac0372a5c11eddca742905d2a18a8106c071ca8ed6b0485b80715c00e667d52b06385f98036ea4c14bc00eda95052fcadc3b6a1e0100dca8705aa41b46e42a06816ed6cc9ec9dc9d478c02a151010ca8548042a10c6010a657e0c1b469c6b469568869068c41e6a7cb84a05f067014885ed6d89d818b85646e667e63a56e1bd1e51bb1e01e40a74318057e55ffb3f662810ec87480406704fe07f4363f41e70d9e83b2e62011e84b1002dc18264fc3f2174062952c8aa99f818934ae3cc0c02e19501101a01b800b85438044b93d4188066a0b30794ae30d3818a12a667a7849c02ea15c11b40e11b36032950e01061942bb2bae568112db96ed2b0590f486c1fed21090403e70629c02150d0152e0085423041c41a81f000a97f866006f4a400a965404f8c2a550e01db95429053ac58c6d018a152d061d09e59b510098651051f0186c 0x100ca866044bc5929f2e1a8112501cc94d018e8770063e5dd9dc8ea058428803b21d01777101886060b43b2192015b0ba8642905401989ef8f0745b21714b476cb94a049d18bceb4072c76c66013b7418285ac17206e16f3b4a7cb96a04329d4e0100182d37f533065f9fa41861061c9d95cfdccdbfdbbcf143f41802c54b55d41c5f57b0b80621019317e77b906a0ea75380595818245626b20a86538041a85949941b00578061bc036ea0c10ad4e32d4dcded8e54bda9d7dc29d4c201060c0eb36ea192414f10a86218054dc865290505797989c67690a764380403aa1d015a31dfdc3fa99601a6ec84a040dba754904dc58bd4949303fa9d6017f6eafd98a076e990a4100ea864043a990e0100193d7af0ea7518069fb21a81000219084146f7ed7abdba76490401381c2a1946010eb86580476a33f15f3302a8a469b84ed2b0400628c19600a75218054d9fb8d817f818e14f40af17a22a401e43b2196010ec87380485b83683707f46784b600c86450696e18e815ecdc863290696e10e81516320a054ec29d4420143e01f94cdd7d4029d4d0122746666adc8642904c55082810b86438047ed48dce1886810018b253b5b746133b2220048dae818237d3e81813f8bd8184189ba9a0e9568781ad9f02dc2a18a9fd1fb8bd02a4bb0825cf1b91a803b2e1e01232dba74290419ee3259681)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1456b55a4183500a9732056d83b660e01062ad5fd0848009843104513917c1ba11ee8ff98814894821ea54e810c87318040303016e9898b994b000c7894946b807a4066a818ae062c8fe8197b5ae1b36a86a03f81337b4176245f06d0a0ca853804b538621a053914887807a46ac6f832a18e01863b92b05d72a12816730ec753804182a30077d3f36b1065d169c6b019a56fd3fd4256a167f72d6793f13eb12c7ad7ab16fdba8549045d01e86b03fae9e011b70ca851807aff66281db8652904865c062a13e93d868c685972a0e8175ca83a046cc90fec758076e10c641c7eb86a0450c764380418665f6003190c601119e99e0ef31bae12810fec658040658431a040210c481061ec32a0c601518320a045d007681b1061b15c84fcef99f0193f0658d9d03b43b818b1063f818fc7a87a6444f03c15b02e49b402e9d1c166158e063b818217f77b106816a0ad0bd5eb0f6177060fd3b46a03fb29a01a6cb84a04ab19b5b958d4f9418716f500d94330697210e81639c86ed4b0697218e8113650c42416fc4ba0a76318041f98a41f401a706188ed01935061d8abc014c4001943d21b041ec3e52e3213b4ac101ce8183e063c1de04b94f832e1ce01062882f82fc3b6a16010e0063fddf1de0eb99b15881a418340615b86e20ca64380439820793bf13a07827e17507a07c2750032190e01 0x16f907847d2be01ff0196507022b08180ec90e18d007fb47172f22a0609c3ac3b21c601061815a99c11b8182a1ee281a202bb07d076310804199d72e528172000b9425041c48f94dc3b218e010cb8638058bc2063bd5ec3cc3bc046a23a1efa8cb96a05d6a1928101dc51c51e42d5bcc19210e586cb94a0418ec12800ec864054a43b190e0123564cb92a0407ec063c1189c8019e3171064d45b07ec33d1b1bb9bb1ba02b50d01d90c60113b0bb22e060c42fc07ea23316f065a418ee4600678c036991c1063a56f41a3e062a418e7068a47e019660629c18753290054312044ac18c19a90669d1eb690c4241fed420905dc0036d95c1d953109041878422cb5ed4b0418bfdb53109076e9082414f10e8731805887cb53a049c04bd4bc88880b301ef819e4063a018ec066d47b5ac9ac06dcfe9fb8032a1c0126e1b112d52ddb8632904263c2221ff22001eec7a81a2a062d42e42a18c6010064310049c01e88db94209047ec32e50e01007fc18ba5f6063b9de17e82b81bc2f0186e063fca5e01ad42c066b41a2b061d818b86819bc0639018e02418740c75318049d9aa5a9dd72e12813f07e42651a865491af02a1486011bd1be1078c6945898cff65082416782690a963180401ed1ec0671b90ae318420a0418a9739007dd7b818b2062c01a23061b818e67705f20a60670b4063df729d5241) (cond (Nat.blt j 14) 0x12e02c183d73706ab03067909b91e4797fb594a412653ee0018752be24183b1fa067d1ccc18b906aa81ab9006532105c881aab07363006900ba96105fadeecfada8c1c7fb58ca414644b24ea065062c018a2068a0eec18ec3ce56a141bcc658828100a931204192cbad643a04cbcdd8a56936500adc03fb64c106c53d1cd8d7567542960b05733b0e85438061e908281432e8fd95a043fa1c20100a0874318050b81824448a402ae621675069f180628c19fb3ae062fc02a5d081063b02e4032ea0010feca880418720614641e05380604a443406a99cc8c8c210c4201743961b0501bf34cbc18f433f52828321d0e010e874380421d0c201465425439610a06e9758ac1fed6109050e948681952d61b04052732d4a1531954d62b04698a9b23b656810018f8562564caed94a04ca154e187b943a040739621a054e5886814429c027763e34888a42c5ba0cb87080402c1a63009642505bac19744f10a962080519818be060e863a2a4b962a06a2e592811f7063b018f6176cad984a0612e58a814fc2ae009b87e44635fed620907fb590a414252a41a1063c53e4aa8aac009b885a40060849a9985994698196a1a15bd064e419250648df8d8ad1dc3e47e02e849c1d418b9062a41d81b161852641710653b546943d47563372176b6774a1069b15dcb8994e486c10873108061e994e810019f4 0x1060a92903ad799ab0b8c3b65d2010be0e05e3063ec18333e10a70a6062a40063a8ccc3a579002a550810659c036e954106098bddab9e3c75e000db95107b67d96c10b90a40649018f60a5069f0ef04066e02a88e866741c38c006394cb81afc0e42f46ab07906f6cb00fed6505bd02dddd12f12d82881922063d0b0a3069e96f329f996c1237156f4ee432e55201066d0299d2a54a8166fb95d62b042f40062fcca01a4bb856ef4b70cb9718052c01c82f56b8cb8a84a893a08b82a82a42ec8f5c65882816290c87108040062ecc901941bc2e96adda5decba81a24112f52cd2b529432e5d2015b207d5a8066a909b29f596c12ab2e9263423063a53d4ebc35b34e53292292320018b80b706bbc2b8f2e767e396a1de19d1fe8186476a328341d818e80774f4436ca9ed6b043faea2010ca97280432a5ce0150753a00954320419bb0ca943804025cc8417277756270ca9318042c8c650828101cd89c92eb23ae56811fd0018ac2f50ab57c7ee3f773a2a142373e060e0aed9c8032e61013bc06b8828432e592010cb983805da41abe6672613f7321577262066f759484241309b29f2e56810cb951804032e5501271277009651204e80bc432a1c60123d00d6515057bbae7f5ac100d6211072bfad68123cb54ed2b0402605236e70a873180402a1cd01839521a04c5d082810a83108040)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x17e53215670b9065a50e4037215c110ed08435c54d62b07b3f6d68136c00bc90ac032a5501271feca9690403b2a1010019351347e332a0f7623069a5fd55c4936406ac9fbd5ac192b00fecb505bb1890e9323ae968113a67fdb6210907f5884241ecbfd6b052b1532d8a81ecfba5a04d800064b4dd84b17f5eedfb4ac81a7606906a91efd3fd84a443347837d2f00754772472ff064f55a7fb6a5a41585066d819aa53427c0f8c8eda5a04aa54d62b0697650e811262c0371064069fdee93e849d7e13378069c5ed91fc1c0be9fa11cd1c8193856448bac18a00bd6e4471066c05f419befd9542904025509410095423050acdf402950c812bd3f6066e32bb65681068affb650a4100a73210423f01c1a334403690ff0fd27f439620a05525882810efbad943a043fc19b931a540a0400e1ba3d62b04fa5ce948681066d43ecc6908281009c018499d48c0481a6d7a84e86b60f55e6068fc1b24060d17c018264ae0c1a6f4e0317b82e5790fb019e60649b29f592c143f2e727f32500cf50069ade993983cd7b8c065c818325e06b01c18683cde0036550810669d6f56ed0f0196d0b006b8d7ad7a4fdeea3552c106488fa02d02d82b53b9a81a9019760ef0b90b80ba521960b041a2d43a210a05692e8b586c10018ee337062d0a0699403fb59c106bedfec1b2477d2fc77f4e54bf132e7992c1 0x41afe32606c81cf41861060ec183f067941d500638c18e167b5730ca954804506cd16d96f15811d93a4197612e06a069c819fa06300eca86042fc4f02f8cbf6e5486416760bf5ac0752108044e01b81b5c8402c18ba536062f81c05ed9b019ac3704e657a325069a850fb2fe62c12634704b266d6e706db41ab967106b42342200f8c906ea03062a818bc06b8c18b856c1796740b2067e0414c84c895d95f01b819ec06690ffae9f592c10b4069a599d39cca59c4ca02bd4c40065e0f845dd9a07062e819a84e2321069981ae1062d95a99c82c019f600dba5307b6bd96c12fd2fe57257806a06090e941af306bb4c943f66120132517c66b6636e10ec8438041aa80699018e132d8a814bf0644bc065f40065c8eec1985c5988bdc1af1060c0e841aef060b01820060c8183406e9c1abb2f27367383674bd32800a8654051066852fcca52ecd818fcfa43f018fd0608c1aa532a0ea543806ea3b5ac10e800ca65407b2bf5ac1333a8c965a04edbb27f5ac1703b260e012fc0eecb9fd6b04cb772550a41a8ec95a043faa1e0100feba407abf2d6810e47ea00eb954043ad50e010019610608c5818c4ec4ec9537006af9fed5dc19370cc9179d4cdfcd2ec8fd6b055b89e40064fd336e06af1fe55d419352e406af9ff419a37ff57b0edfecb96905be01aa72be06ae5fd15884f58b836150e01) (cond (Nat.blt j 18) 0x5117fb2d8a4106500b9623041aec00cb964041875438001cc1b1a0608819ee66a7fe18c1403f6e5413a250b8c7e81a3908f4112e62e901d881820067b19a018f423b67267006c801afc063910d90e36e58ca417777354b24a80019c1bc1b790cb6538059941be67fd067a5fd41823061bc18eb33543306ba5dd59bd9b48e69f2d9681fdb9629052b81af7067c4e062ccecc3b29c60100986330772a1924147b23173a4a1233001858fd842c18cbc0443060a90ac02e594817fb00195e06ba98f0f070ec1aa67f4067801b6318706790a301bbd7f01402e5914122fa75b94b0418e00eca75804dc8ae4accad81a2900185906b99fa01c3706a89fc019bc06cfff6d94a41ecfdbaa04e9819ec6367ea06be018e266063e06bbb6d94ca41069f53fc8eb6e594a4136d1ec1e52b872e2be2271e81e93214256fe1e6019fea5b2d2c11007e30617e9066d4032e1c8162062862cfecb4290481d9ed5bd79dfc5b951a403c1b6142106af1f9819b27b406cd5ef98b81c2d069e0026188c11ad0096427041c2706ac01aac069f9c98ad432188601fec864907fb2d9241fecb949042a1c42010ea8718046dc3cdc6508281a86ed4b056f07a6d9750ac100206cac02019a7009065f002019af007066f001819e1005067d00101a2500306ba40081aea00684206a997e1db85e10941bf30019a11a066d3b0 0x16b10608cac41b3b060b72e7b52c1062b89d5eb9ec8df6a2e54e811e2002c0e06cf01866068c8183406ed5ab81cad06be01b380613ea06088182a34f06fec18a8060c1900b97320440649c1e41af506b9c8330074062adebdeb69ee54e810ea73180400ac0ae0ad06ce0a6aa06189d3e67fe24b06fdc182c072a41af406290183e3e3065a01860068b01a2e06cd81b6c06d881b606b4064d819346a207167c37c06980182a00cb867052f002e1940133e76c7b0479062a8dbc19381418b6a64b92b04cc8cf29fb2da81eafcb6a04cd800a70a667e06ca81b2638cc81a76331eafcb7a0400a51ba0708c1860064a0a9d5b1ab09001b2f6a106d8c1c7c067b488400a30a20a1067c82901b2e060d0ee530ecb6580402e9944167e060d8ee9fc86d81a22060b81b602c1b2406c881b2006bf8032d9141063fc57ad1018f76a7a75b43b05a801b32064a01a3436e1aa1ae52c131fcc1abf069b4ceccdcc9de8ccb4187d328362329064ac007c06cc95ac18f657d001ec1ab306ac69ed94e81562a76b94b05fc41b27061d43b2dce0177272073b651a046900077076067981e01d41b22674060b073b07e81ac064c819f806cd818a2066a0187c2ff670a75b64b069ed90e81a5b643a041a2936306c9c0372e1c1063a9ff0cc1584bccccc18ec33d328538060d1ce0cfcbd1186a1ae4ac1001afc66e061)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x10f806a2bf1e70f6013b01ba70628403aa5d01062c01a7c06691c81be002e59041061f41cf606d841bb90ec063d4ba8aace00b96210539c806cf8c3e32a81038d9a7eb96a05e9ee53b4ac143b003d13981ba1062ac1a7706fe818a306ed56f5bfea5bb4ac1221439739651a06d97486c1003c13881b7d0629c1a73061d418ed1bc2e2065edbe41ba70626ef06184187f0628c196b0a84bd0e91f74bf4a97ff536420a051a96fdc654c2811f1db953290400ed0ec4be06de418a3069bc18710cb973805d068e8187e6ea060f0ba8187a06eb01b320730a6a8b653a04ed96c418f107fcb6ed2b047edec018aa42f839651a042a1cc20100965320549032e54e01739510a06e57486c10038c1b6f3deec2062fc1e81a870c00e14b306db81878069901ba239ee89d12c4acc196c6ea06de1ba1306f9db801832061c01874072fc1b2a06db02f82b01b2840eb49c9eb061250fea73805489bac2b032e58e0133e77043a42547800ed42504b96a17b52c1012b838c2f01b69061cc1a3f06df49bd2b019676e306c8cab8ea09b5e94e6bb060b4186b061bc1cba06c9448403fb290136cfeb9429051cc3aa18e010ea873804032a1c81061f1b88ec032194e010a2c8eb96a0400b40618c18674ee0ae0fea71804d9004a40b206cfc1869068d41bb8064f5aec1b6907d06be41cb006bec2bc4068841865 0x10f60629018a2062d03b65ce01064e41baf063b41cb0062fc1bf112428ca01843913c9cec1941e5d070a8012f52106ef1cb818a0063882841a7e4af0ae067b01caf062f81bf0071f41c3f070f41b7206da01b223b90a76218052e94e90b4193b7b30739d39c1baf060f5f3724f83735fe7250669dcdc1ae50fe06f8c1a67374066fd09cdd419ad37637708fd8fd41a6f2fc4b0013fc18327ee37c251cc04fe12d12e06ee5cac187d062fc1f81a7b4ac067a41cac0638c1aaf072c019e106fb497230f20b506b8c3f0df41bb1007643604ba90901a3e0c273473c3754af3732bc2e037f7f437e0a44fb013f04a81bb7729068f4187b062f41f01a794aa0a90679c18e106ab41beb3f43aa5fa3a13f64ae5f14b67f13f84fa0bb013ec4a81bb6728061e818bc07b069e12a5c80de81ca906de8036508c100d9425043b41be8066981a8db51b5cc29ee50e8100d9213057d5fb0fc57b001254f612407606ec418b7723061d4c8c18bb06a9c18b3074881b6d066bdcb41bbb0632c406085ff5eac1ba922b3e4a76ed4b052f11f8908187662573e065f8b9c1b6a68fbc8d401224f47210096423041ba60689818b07fa0fa062e01aa40629971ed3a0060803f018e222f2e572c7aa532640b0429cc8201719320a069f2e4e81b93d42b0400fb4ed06ea018aa7f40f4062c81a7e062801c21073e41b64) (cond (Nat.blt j 22) 0x52e5c650c281579062f41ab3001c06941af607257722a0a506fe01bf4061f80259084100b954405e073e803259101072e512bf381b6d76373f76100dcb67041b2400a9744045e45e83ea1c601066f8025d08c1071d9cb49061ec616a7f596816fea8ed65a048e42c89a019b5061ec9a562aa322a8fd54a05ea9ed00067069941aaf7a92a82a92ab2ac001985e4032e55416f10669c1a6306ab6a2d50e817a62a92a52a8005dc18c9dc6d8dd5bbd9d419b106b946d4006006217407506fa061fa0698819b806ab1e91ab1aa9a803a1cc2012dce50828101d5641711727c5e07dc1be5a9d954a041c402a59101071c003f6554122c066a819a86f26e825cb9be0036d94c1068ec1aa50eda83805a899e1df002508081073e003a1cd010ea973804cd1cc6482c1061983a0c42010145391ec06ee802a55101071f4183f0095421055fc4f89b04ff2a3996c1070f9acc488036d944172406b99b901e48bc1862719520a044f49c3f55082417707eaa9ed54a041a7b06fbffb548241062063b93d52b040247273008066d40204e419a2007065c401819a20050668c0101cf5003073d80081d22004d14981be106efc18e77330638c1cb40629429862418f1068dc18b7066e42c8573d0629c1beb10182d7bf060cc4b48ec4b898801cc40814ec73e531640b052b57a51076004c548c1bbe7300c60af 0x4beeea150a415f60038c3a5bf0bfdebc1bb156b5775714f36f0534dc85429043b214e0101663bcaeb98a056001cb46a8067e818244c00be1f60bd5e8072067cdedcbdd4c5806de5ed5ecd78da241ae16a55746ea0609461304cc957a48141b3906294010c40413270e0e58868153a12c1a8001cb0064c04704a400b91f27b106af418213207af5700a9743805ec8bc81b7465f078127db974290400b60b906ae95b5b994ed5d41ae606198182e072b01d8bfcbc400b65e01ee7af06dc41b1341206a00db943049d41a7840e3419ea5287ac06ee16e9de1db931232b951b91a42c301aac063e95cd3d41864b9ed65a041841ca9071943fae5e01a7cb54a0498898faff59681116bea12d8ac1781c3dc8eb54a040073995fde561070f49813f87f47f000ca8738058995f43b29ce01007896d1e066fde8cb8d3f41b65069b7f6e50a41b94d62b0402e61101009843304026150416c036e554173d0f22a877b00b974404025d0cc16b11e0e5506816ad7e80f3122739540a05d4e033e00ed6250418f4063c13f5ce504281b94d21b0401b407b5a677311991aa1f8cb88b8c3f5ce5506812e560010c40c1338063ac01b15a3008543605dbc1a6f241af7062f4b88320c42014b700a84340403214d014af0f2fb59681006ce1f2d5281a8cb54a052893e05cc01a87670a9431804187a4bb7e81a02ae))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x106ef81a7072f27476c1a4061a81a6c235063b9da01ab20ed8538055a8036a15c16326337685b776e3a5068f81cf6069e803ee594106f950972a36dac15305a6221ecafb9b07f6c842412a7a54db2b055d800fb233075dc3e98944802bc1a306203e606ff9fd1fc81bb633206706af81cc1d0aede41681607a7e67336e26e372a06fa0cd81be05188cf195e41f44fc306ee9688c727062b17cf72a58a415a367e2802370f80fc2392340fe0f66207bc06d060f9b855847ed5d17a94a95cd4ce952d8ac16292a8da8542904a436678063e99e40075c83d58803e43d83cc8d88b83ec2a81a2b5fb7ef06ec57f5fb4188ad9957b06ae5172e33129ee41a8183b3e16bd2c1d5c94f5fe7e106f8daf85a81bc1b8cb4035884c10790095413047675676953d21b0418f66770c7d57914910c8e80f0c854180400f606ed95e16932a3596c16fc66e3bb3f6e2813805f8074e1798eb07e418fb4ae66032d5321e4003c03a43c81d690ec5f72250ed0ea0a1068897c9f91f981ba864ab41ab04086b40097547041adbed5c5c90c9c51bd160009653005acd7c81da9155a194f486c1060bc01d4c48132f003ad7bc1cbd2818775a6003a839c3997c439089c7fc3b0a07594a881da57e006e895b01ec19fc06aa802550cc16fe3216ae7b15eb5ed79ef4ec57b95904a86060ad7bd9a018e90c7a074f7425 0x11792b20662b1705f9ec5ecc9b8192a5f000fdb65041aeb060b58b9e9c1927074a5e93f6e58641065abf6e582412a73b52a872c2c29dff41835070ed1072f69f2e528187b543a044d818253ba0b9543804fa5506582c13bb83b541a04eec01722a84dd063f4019480c1006210504cc419bb065eea2e50e8142227e3fd060b001d040813b2072cd06588281317520a060ee506813b300a90a8c5b532c02e95041070fdb542907f6d882417ec066c83aa1c20100e3c58c9f0588627e1685f977277b77d238063c81d38063d1dbc03f6d8c100ca855056ece801a8196efb62109040089f569c0109d81835003060c801419e100616006ad80141be30f2005067800101be100dcb97040081d74002071a800e808013827313126a133134137132069a18e1906ce01ab006ab81aac5e945e89e81de01bee3b706b881aa0069c12664074a1995de86060c1e936a7edac106f8f2a76dac10eca97805dc418212a406ff4fe15856a8ad818fb23251533b3f69681622004b44bc4b84b04cd406aa41b330e20698d8ccc06fa41a7b73a27f7775e477b3b2069ac1d23766076d1de41aab7a106f9c1aa72aa1af26006db418f90ea7308041bae280329d5415bda7c543a069532cac1dc9fb6b049ec03a99501eafdc5a07abf6da81c54db2b0490048c9884a04904949904a4a06ca41a7f0b8068e58a4036e5941) (cond (Nat.blt j 26) 0x5fa9fb1de41ab563c67011dedae98c019b562e0ef0f32b44f15e30ee3e76e3006c06c4ba9aec1f86b81f46d81d018f86367e97eb2ae063d916677e0779778061d047bd065881ab26a906ad18ed9bdcc83b2e520187cb94a04fa9de1cc41c7c6b7066c93b9895a802fc01ad1ae2e707b07a1b31ab6b80c18f56337e67e82ab063cddd9dd45060d45adda11b17b84c1cbdddc19bb62c73006abc1ab1a8ed95a048842ec01ab1ac1b10752e5063ccc99f91f99da4d00cb956041d7206ab8193e001d86bcb8c18f162f1c2079f5d90193d2c1d71006a06a4b886b8b841b0ba4395ae897e17e310263022b2ab5ba0069c1ac6a0b80b8c6b4194c918f9edd8d07064dc19b50b1075f4be8ce7abf59681001a4b95ac0c88c8c18d780eed193fae58a41067c802bc2bf1a90672e40613200e06b5101829eafdb5a04bd42b0262a2252a55b400688ae81a18b9ab419ef06f9c01a11a006506d06c2ba06406e1a66370e9078c9ec1ee5eec9d8a064e01932064c01af47ad075d9f68bcc9066b8cc85064d01d68a7b543a05b0609c18230ea843804bed89aa32e52810af067d41c63078074325001a45f4ad85f01a01806881a866337ac7b57b7272064b01d721419aa32e07aac2a1c8601064b57cc1aef060c41d2d7a81c3c47f54942b4182307185721ce4182d063a61ee54a8187b521a04dac0064065178 0x44c42807fd0d81db3435065fd0c801eb0b40ae3241f010197c7f730bf420793653660d0a8d8418ae060881b3e071c8d8801e91ef1ea0ad6f41ec0b20af08b4290c197b7f63606a07f9065e442fb07f07c901af3069f4187b1aa436424078910c86b400ac0b60b51ee08197a7f5290a13d19d8fe19b801e83211e41e76f20b50b41ed0ab67e7f724021d05412f807c7af43a871a05095ff818202b706b9daf81ae9068dd3c432e5060106800954120402590c0100a84360599dd8d0b19bcff4021cc5c15f0135006fc780be5ba82b42b079079428dfe1fe8c1350c1ae106b8d3ac02550c0122b66c3fa5ee133002842ac2a878ca133065bdfa824e966b3ed663006f02802906fd9cdfb0196c076c819eadc62109048131077c0366006aa95c62b04186c067a8fd4007d1b91ba2f30a31bc1bf7f27f406fc5a183ea1ce01065a9f96a3f6d68112d32e66e7e70659c1dad62f067948e4cc8dd0cccea4300d652505dc4186c77456006491e01b801a51d0d9dfbccb41c3d006d06d4bb82882846dc6c86e4281afcbc06e81e1fb5fbcac99adf91df418fc063e98e8a06bf05079cc1e3342106ca1af98c8dc1cdc4065a819660659019e27e1076a8d958cc2f8fe58bcc9c37ee32ea8ecb5a04cc8cc001b21b32ec0767eb7ed0f066062e6e13f43f6006c8bac6c41fc1f9af01d41e8bc8ba86dd26687e1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x4510307a9c18e9063ad6f5187b961a0418e23b7075e81d6a061b99ad1066c10912078b9306a9944bb54006006473c36f070e41a2906ccc19ed42e064dc1db50719d8f819b7078b41da54231407c18c180da83d1cecdb81c3806cc819be0638819ec281de2067801860437521a041a2742c064d41db3071941f37110ee1468163b076881e2ab4d952a04ffc00ef6cd983c01ea87377c3e9c22d06cb819e800b9540041d69079981c33009761304cf001d840814b2b52d61b0418baa7b954a041db9066dc18370678402e5d0010758032a1d201422a8d954a041db407c801c3a079e018ba062f1eec3b2dd201063fc18b33a8075ac1d3b060fd8f20ee54a8106690fd02a10c201077f50dc84281a3cb72a06dcb586c1001e790e120d465464009760304021cc581466431760b05cc6582c10b16660cb4318041a6484b973a04197d074bc18ad062ddeb801838c18b0005062e40181bea00606fbc0141bf200406fd400c1ebe00207afc01ee3281ef6f91f43270b20609ded9a9418297fe06f40c806a490a407ca4806680197e7fb66660707098607d46507e0c1e29ed95429041abf061ede901fc187d4ac074d5ea01ec6c01f90d10e10dc01ec1ed0b61f23250ba3260b00c6065f9fe4e2ff101ecd9cda018250609c50709118d0b0d8da8dff0197c1cbf82881f277b5061524479610e588681 0x41a2b6e2469063ac0073e81f81f0280eb49b828c28572c1863729073e036e15201338064b41ee106dcccb83070f5fe9b841b5b801927072841cb7a4b753a041ab40628018a100e9c4dc1e82801e4eac1ed4201860726073d69ee152816bc6a306ac81ae06fc0096215041cef071f4025840c10ec9648041e656a56bafec9109059d59da14b246c1001d8e801cc99c1e418fc0c206da8906588183f070d1ad99f41aac6a2073a8007507107837e12931a9418f7067cc1a21067f4b11ac818755c007026726507437d12807776f07ae018fc2da9018f6185065801924301b68075f01c740688019fc283b655201a8b954a041881872077c81ab60678a12e54a817d3b0187b4ea0098ddacde81b41c0019484c1063d418f1074bc183866936867d070b4507ccc1b630738c1c716a0a7b964a041e3a763b8ed65a059cd9bf2bae1e81677675679001b8dd419f7067ad5077b4076506d0fe37423b06a063b01b3c067a019f6501dec07ce019ea067b928431c032e5941061d01935632060c89063bc07630fc375121068061a01b3a067981c6e00b98320692e60e81075f818f6060bc18ec1880b8521804186806a843b401220f836e0f706337106406773f071a81b360678819f0431064e9106398e077981f32067a019e4061918067b8f075b90077901f30070f01e6f17a831960b041c63066bc1866) (cond (Nat.blt j 30) 0x1683d06c1d5917b57770feca48045bdcc81cb00a87408042a1d060100754020401d5048106cc02a104201081b33063bdf9850c02ba06406c1a92e106394d4f832900ae50060f818ee06afe93214e810140e90ec54af819018500ea7e4060386981a559dbd01cb323c4ba738326b96d21b049749610a0418e9560749310a0418e9b93d61b06932e4e81005dc384fb0828391b1a02b83818c39860ca8418042b9bf81ca0ba853290418a00638e1254c6810c8531804bf14f52c01ca900f9c5f03172142fc2f0917b2b30e1781c7a1325300c84318053b418bf301ab753b2fa0729d2b80102fc1af200817858e8401d51777a3006505d9da0015337500449cc800dec41ba800207de40302dc5a14172068f0206ba81ab26f14e412800b0b61700b22859c5c5316f0af3bc0b10b345eb81a3d062cc1a33078d44c01e79068fd29054a00f6068ed0d047376b57757a21f5078c403215101c8ed94a05af019f16e2008282cc5b5eac716c0af3e1164405b8f0ac068e818b0068c01e76431078c84b43cc1d6e068f1284036e54c147cdb9f65b041a367e8074ecbf65b04e81c944847c41e2d42f7e6c84d62b046bcfac0142a4186e00a0a54a30091620cb98480401c5812bc0189dddf001458c32e5020100316157f0021600e4001fc1cfb0a113507d0a00648d830306190ce9ca8192f073e425c18a16e3 0x40083441c08b400c49dc9c010bf41f818e90032fc237214ca410021c18e500212506b064980081a018e200207380007b1048419c8063a9d8c19b1224003076f80106d837fb0031b5066f800c6c5dd400c1ec194ee00081850b0fb80202006d81c1fd03e81801841e41d5e1ad2ee2ef0780621b71b00fec84805be8dac19b8066d04ec5b0ce5db8cd4825cd402550081749531a06132e4e8106cec18f776442e4f486c1003bde0731b16069cb8db)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
