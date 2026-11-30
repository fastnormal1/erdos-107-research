import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,true)],[(18,false),(617,false)],[(18,false)],[(1693,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100400edb67040000007f0403b6d8c1001f8032e988100298037258c10023400a3000008f04036e58c101b00f98650406403a6194101900f97650405c03a5d94101500b9765040500361d8c101200d87610404002e1d94100e00b87630403002e1d84100a00a87650402002a1d8c100600a87610401018c0261d94100000003c10600098763040780261d5c101c009875504040029d950100e00a765204030029d940100a0097650040480261d1c101000987450401001d951810000000bc10076544040000005f04032e8c8100900d9636040100261c9c100000007c1009872504000000df0403658981001b40358c941001ac0318c941001a402d8c9410019c0298c941001940258c9410018c0218c9410018401d8c94101f0065327040740194c80101b0064320040700258c541001f4025884c1001ec02588441001e401948481001dc019085c1001d401908481001cc01908401001c8028c8481001c0024c8481001b8024c8401001b001cc8481001a801cc8401001a019c018c84810025000650640063210040063005321204006100432120407c010c840101100962030403c0258804100d00642070402c0190808100b009610104024018c41c100e00921030403001c840c100a300188414100828018840c1006005210304010010840c100000033c1004210104000000af04000027c1 0x44ec3fb70e01004e43b728e01006ec3f2e8e01004d43b720e01006dc32ea0e01004c43b71ce01006cc32e9ce01004b43b718e01004ac3b714e01006b432e94e01006a031d94e010069829d94e010048c3b710e010069432e90e01006801d950e010068432ea0a01003ec3b71ca01005f432e9ca01003dc3b718a01005e432e98a01005d035d94a01005c82dd94a01005c029d94a01005b81d950a01005b029d94601005a81d950601005ac32e8c601003943b7086010059c32e88601008903f0c8601008883a8c860100880328c8601007f8324c8601007f0320c8601007e82a0c8601007e031cc8601007d829cc8601007d021cc8601007c8314c8601007c02d4c8601007b8294c8601007b0214c8601007a81d4c8601007a0310c8601007982d0c860100790290c860100788210c8601007801d0c8601006f8150c8601001e43b710201003e01d950201001e803fb6d4100300fecb1040084001d41c003b72d01001cc03b72c41003c003f2e90100b00fed950400c500207000706600edc940401403b7244100500feb9504006d06500edb9504006b06300edb930407003b7210101f00edb870407403b6e14101b00edb830400b800cba860400b600cba840400b400cba820403803b71d0101100edb770403c03b6dd41002b0032e9d81002a8032e9c8100f00ba973040000004f0403b71881) (cond (Nat.blt j 3) 0x48bbb648424100eac9e36e48424100ea42baea48424100e9fe608424100e96e9c8424100e8cbba61c8424100e84e8ff988424100dfce87b588424100df4dff7188424100decdf7ad88424100de4def6d88424100ddcde6e988424100dd4ddfe588424100dccdd7a58842410022eb00dc0dc89e6618842410022ea00db4dbc9e61d88424100daee948424100da7e548424100d9fa548424100d966148424100d8fd948424100d865948424100cffe508424100cf7a508424100ceee508424100ce65d08424100cdfd908424100cd79908424100cce5908424100cc7d508424100cbf9508424100cb65508424100cad95084241007a43fb72a010079c3fb72201007943b72a2010099c3f2ea2010061a400eba91040106f000c7a802ea58c10000000fc123f0cba9880401b90fedc780401b70edca780402390fcba780401b30edc8780402350cba8780401af0fedc680401ad0edca680401b70fcb9680401a90fedc580401a70edca580402290fcba580401a30edc8580402250cba85804017f0edc7580402210cba7580401ff0cba6580401fa0db76580401f80cb76580401f60ca76580401730fedc480401710edca480401f30fcba4804016d0edc8480401ef0cba8480401690edc7480401eb0cba7480401650edc5480401e70cba5480401e20d765480401e00c765480401be0a76548040 (cond (Nat.blt j 4) 0x404bb721a90b0404b94bb621a90b0404b7421a90b0404b521a650a0404b34b5621950b0404b1421950b0403b8865940b0404ad821940b0404ab4ad621940b0404a94ab621910b0404a7421860b0404a5218650a0404a3218640a0404a1218540a04047f521760b04047d421760b0403bc317650a0403ba479217650a040477217640a040475217540a040473217510a040471421650b04046f521640b040332fedb869040330edba769040375fed8769040373dca876904033232afedb959040328fedb859040326edba65904032c324fedb949040322edb8649040367ed87649040365fb876490403633a2f9876490403613a0e9876490402b4fed954904037cf9875490402f4edb6549040336f98654904037698754390402f62eeedb942904037298754290402f22eaedb932904036e987532904036c9874329040328f9865190402ea2e2fedb9090401202e0edba909040325364f987609040323362e9876090402bafedb509040274fed95090402be2b6edb95090402f8f9865090402f6e98650904026cfed94090402b62aeedb94090402f0f9864090402eee9864090402ef32e98764090402ea986540904037d2a4edb630904037bfe963090402a82a0edb9209040324f9872090402a427cedb91090403aeed861090403ac2bf2fe98761090402ba98641090403affe921090403ad 0x764fa4ac1016be58fa4ac1014ff2b658a81014f6eb658a81014ee1f658a81014e70f658a81009eb1f618a81009e30f618a81009e6935d8a81009df0f5d8a81015f58f2d8a81010e69f258a81010de1f258a81010d60f258a81010cdcf258a81015ce98ee4ac101286a2e58a81011fe9ee58a81011f61ee58a81011ee96e58a81011e616e58a81011de92e58a81011d612e58a81011cdd2e58a81011c552e58a81011be8ee58a81011b60ee58a81011ad0ee58a81008ba9ee18a81008b296e18a81008aa92e18a81008a1d2e18a810089952e18a81008928ee18a8100889cee18a81008814ee18a81007f90ee18a81007fe96dd8a81009b20ea58a81009a9cea58a81009a14ea58a81009990ea58a81007c9d6a18a81007c1d2a18a81007b952a18a81007b1cea18a81007a94ea18a81007a10ea18a81007a54e9d8a810079d0e9d8a81011f21d658ac1011ea1d258ac1011e21ce58ac1011da1ce54ac1011d21d650ac1011ca1ce50ac1006d950e18ac1006dd50dd8ac1011890dd94a8100de5cb258681008810ea58681005a50e9d8681013ed8aa486810118a1ce586c1013e1d20c8681013d9520c8681004fd50dd86c1010c10dd94681013c151cc868100fde1dae42c10138a986e42c101382186e42c101396086e42c10138d395886e42c101385086e42c100eae9ee5828100fa61daa42c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4067bbad965a040679c8d965a040677c7d965a040675a7d965a040666cad765a04057da7c965a0405eda8b965a0405eba7b965a0405e987b965a0403fe87a965a0405beedbf94b040662987f64b040660987f54b0405b8db7e94b0405b6db6e94b0405b4db5e94b040638987e64b0405b85b0db9e54b0405aedbe964a040635538cbd964a040633cad964a040631c7d964a04062fc5d964a040539a7c964a040537a5c964a0405e7876b94b0405a5a8b964a0405a3a7b964a0405a187b964a04057fa5b964a04057d85b964a04057b75b964a04057965b964a0405b7876a94b0403ac87a964a0403aa85a964a0403a875a964a0405ee875964b040566db5e93b040564db4e93b0404eecb4d93b0405e9cad963a0405e7c8d963a0405e5c7d963a0405e3c5d963a0405e1c4d963a040321cad863a0402ffc7d863a0402fdc5d863a0402fbc4d863a0402fccad763a0404e1a8c963a0404bfa7c963a0404bda5c963a0404bba4c963a04052ba8b963a040529a7b963a0402eba7b863a0402e9a5b863a0402e7a4b863a0402e8a5b763a0402e6a4b763a04033487a963a04033285a963a04033075a963a04032e84a963a04032c54a963a0402b775a863a0402b574a863a0402b354a863a04056c875963b04056a874963b0404e2db8e92b040566987e92b0404bedb4e92b040478d94e92b040476 0x55f81a5d9d2a194e50ac1965432904299b0a75438041b3297652c1019bd2953b59a93cc2dcb0a9317fd49d1e4752b213bc2bce3d20fc8748043f21c60127387b921a04da0d811990a90883006dca857fc04a066a4a14e866552c52247400c962605494032e48c1a53b92b043f294e010be4ea0ae0fca878041fc02a18d015f473c00c9636057bcf9538c03f2e1010fcb838043f2e12010fcb858043f2e1e010fc8628060ee50a8183b952a0614ee4ac1874b93b040365094100d9525043f214e01620ca8d94b07217652c1ca8d95b0721b656c1843b92b042a10c2010a85438042a19520196543090404be53c6272602367645b60fca728043f288601cad753a0419c6fdb85685cd51bd08429d48601d75e92b040d7fe96a0763fa5a810fd875804e8ce9c295086010fd7538051af5d7a52c1019abb6fe62c1019a36eba62c10199bb6fe5ec101993b6fe5ac101aa7a1fe5ac101a9ee1fe5ac1018fb6eba5ac1018f36e3a5ac1018eb6dfa5ac1019ff61fa5ac1019f6e1fa5ac101af57832e365ac101aef2a365ac101ae56f32df65ac101adf29f65ac101ad59cf21f65ac101acd9c6a1f65ac1019be1f6e9a81016ed9b6a1f25ac1018ad9aea1ee5ac10188bb6fe56c101a9a61fd96c1017fb6dba56c1017f36df996c1017eb6fa1d681017e36fa59681019fd68b2f659681019f72b659681) (cond (Nat.blt j 8) 0x10bb318c419c4b402e194c1008652506196e52c149ff199a9d2e4ec1a7b954a054a9591ad04e018200ba0fdb64806192e46c10a843180590ee46c10a864380404fb4fa0ca8628042819ccba5fbd2f4edd1e42a42b42c4efd2842a018304af33107e13b7e700865350594ee4ac1653d92b054982cc3fad96010fdb658042dc025951414e94a5ca7d65b043f29d201a74b63b05a901a42b2152d8ac10754218054b148a0ed90a8116d013b575345746eb6e90eecbfed8a043bc180c0616276fd4bd7a838c8d02d30fdba48043f6e9e012e72231ff06963d67906000ca534040329cd011bd0a96ee1290ef7af7695f35bb4e50a7530805e7dc9c1e41800150c081cbfe98a072b650e810aefe943090404e22f95e900a8622057f04902e02b8fc12f902620a86538058b518cdec06646601f61ba0fdba5805e942d52ec04bf21491590bd10ab14f58ac15e32b1103f43fc03294d810fdba38058b4adc07a64e820329486010b51806a04b95384aa778798b10894803813f99ed588900765300460fc875805d202d9ab4aa87b03f294a016390f5cad875a07a594ca410af014f0ffa1d6e4ec16357079c2c406784af5304a2414d1152a53a5705a86734f64f86384930fa0f0280372e0410af6a600b862204aa8798a80c0feb62805eb57fd8ec1ac3f6dce016bc06b1aa0b26b147c22a72c5b6 (cond (Nat.blt j 9) 0x12a5009630504187c061c018e1062816991b94f95b06906881d54c00364c9410fdb748041e41e82f9323c75b943a043de9d6e4ec11b600d943504321d52010ca87580498dd52e4ec10787360fca75805d0ee4ac11a6ca7d94b042a1d0e010a76428061d2e4ac15b80a742180407625790ad0697e95fa56c060e8481bb939178868978188019dfbc5f019818af061b95d91810f90d94b94f05d05c94c94813e314f64ac106a06b0700c87538047a81c818c3f6e9a010bd0b90ad0fdba88046983e832a1d2010ca87380432a1ca0112322d87b954a061cee4ac187b943a061ee50a817216eb4003194d4107687b654a041dc1e03915869ed50e81087b0829af82c40075431807fa50c64157bcafe96a041e403299581a54b62b0450078c7968ed90a81cafdb5a055fc32950e01073a54b92b04087b653a044a65b94b051f832994e0114067e66c57ee954329041839171a64b91b05acafdb6a0590ee4ac10ca64380404aa12c3ec670015ed6adfec8b48a5abda9ccf4c858d41ed0e405330670d5e8407207a094c1fe8c808a1a9806fb5315320660cb86280402ea188106f0670b66a95de89e816c548dfc42dda951ed5dc4ac4a43f6dd6010fdb878043f6e0e010fdb848043f6e1601cafdb8a04be418607ff3f13ef3e74bf4ed4e34b14a9753b92b042dc2e02a1d4e010ba875b92b061d6e52c1 0x44b82a190a01643952b0599003a549410b54218041ab553a4ac10b86548071f550e8117a0188165fe21fdc7f818f61a777a0786786f67745ddc0eab0f61ca81217b495f528b5e1b83e92b04565b06143400c7324071f6e8e81c7db83a04fe47d404018f00725f86f045da83fae1e017f03a300ed8630403ae19c15edc3db62a076ffa5a815b73a37691f35b963d42f3ca859f47f729f64ac1cadb87a0418756ff6e700a7320047b0fc8fc03fadce010feba3807176e8e817f47714276f7174bae965a044f459859c68403a50941167168d76e94b054d81c86d58a806336e1062ccdc4b85cec03f28d0101ecd7a5fa802ea1dc1060d58c07b10883f290e0127316e4f16695bb062a45bdcf54cd8fc9f561ef06900fca74043f29c2011a50fca738043d08d81869d6e52c100ba755051d16b8e829ee50a8100a87300402a1d081769163063f83f1c860100b8735045895dc647b3651360054325054f05e41c82f429188361ba56c11f3062ec3fb61e0187db64a042f02902fc05b8060944fdcc9ba82dc3e802a1950117300a87500402e1d541854b92b042f839f2b6d96815f15e70e72330018215fa23e297f06f0029d91010a7643805607bf964329057b43fad9201db7f96b0555a3cadb74a061d2d8ac138321d0e0101dcd6a818b762b57d061ac4c5bfd3d57cc6cd7c58c42f81e9fe9273372b)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x16ec2a84ba7a600ed92305cfdbec92a334c0b44ed4a12360b72a527d239b86e94b0432e1d20107b5f16bf0ca7438042a1086014b1b84e92b0431d08601c7db84a040737679fe96409050e11a0f0ab574eba7649040278ba7e96b0432e1ce010a727847400dbc1e81ecfcd1cc9bc06744ae1fb7ee00a863205aedbac03290d0100ca63404de4dc4d9cbf72bfb5a81065901938662065a19b81930064b49b84ac19262cd6325e00087327041cb60fa4ac1318f0ecafd83a0499c50ca72180554607203b67f600c75340528d1b4acc691bcafed5a04189c07e75e1e21701ac7c180185eb806b1271cafed7a04a31f992c87ec1f03b01f43c03b9a980060c599dabc9ad2847b9f842fdba58ec19291ef7bd0a12f307d065f8193d66552d5fd62b5ef07f0e106f060f89972b61d2815b606736e366ca3d92b072b61ce81cad743a041b0196506d224639cadb62a041b98901972b6e0e8100fdb85048e86061ac9a329f64ec11bf7bd06fcadb73a052a01863072d74e92b041c8aec2dd086010e267a01a8cced7dc18ee0716394750752e70b36b3dbfca7a042f01d43f29c60100ca73604e883f1d4e01a7b861a05f809f8036e9c010feba78051b10d83fb69e01baea53a071f6d4e8100eda5704800e96460418c03a509c1643e92b046944cc5bf61b952c1fd8654904039508c176e0361ba52c12aa 0x5bfc18752b20d0a50b4ba4bac3f72b6dd6811e91e717901cd5eac02e9d1c100ba84704036dd0010feb848043fb5d201062fcab08c7135d4e816350018b072e7686ba066a09b8183c7a43e4066e819be6aa1600a806190bb81828065a019ae6e465a07f2e62e40f4c4d873a04afe1cfa4ac14bc4e23fc0feba48041837061a43daeba1d6816f26302a52a42a601b89ca4b95da53edfc41ed4541b8183534ba41e819630608dfb5ed4814b843bcaec8d92fc8dc182b0f20f3063ceeba5928106189ac93e0197d7e800a5312052d43c994e486c12276ee2362376a02282710f223832a2390f36281642a76fc01c95d95aed9c7fa594a414a23b82fe060f93d1f911f88996f818cda0de860ca542805c8402e25e4cafe97a04f063f98cd7d5adc4fd1fc025909413640ca4218056adbcc2a1d0a0133a01ad81bdbf4ae47d9fc44b5cb4711edc2893ac03ae9941060c1aa8eb81978066a0197cc7db63a0419ab6b16750bf01be8ad93b0519f1c18262c3219d18066a003a589010018f15ec6ae1d1b86d81958f16a806af6f72b34e9069cafeb8a072bfb62816803290c01060808cc18265b67240af6018284e27ae149cafe98a0418ec5e7421e964329042a1c86011af5a363501aa5389bc1cc0ce0cd0d8803150d810ca4318047060a13d92f8691eb898cd906d0ba0be059c329d5201525001875) (cond (Nat.blt j 13) 0x186b954a058f84e0066f23c6a10db861804ca007ae73c4fd6af0a96528042a59520137b2a363b767a64b90b04db802a191813230db86280436e10e01864b90b053f02a1906010b5009641505de0fc01e000689c47b11e14ed067ac32a08601009821304072f7a345a8802ea40c177923506690cd41a25068841a2333f46d5e17bd062b51bd4dc18b5060bd4e418354ef0cdbcdfc9dc329d4a015fe01cb1ddc8cc19a2333068841a23067fd1ac18ab5350ca731804182c4e80bf009721104025cc5413fe061f13d8187233a7ee46e062e94d80290c4817b7469062bca63363967b066bc02594541753962b0569c329d4e010a500974300458489002550cc15fe060d3e5950241654b90b04bc836d946010019f6067c819f47767683f83f6061e818765625261ad7fc3300002e485016b6068fc006395beddf5bbc19bd2a3061c5d8dee4bfca8818756c1a2e062c418af062ac18a90629d19cfe7136e8e817e4067b819e2067c9be1af8193b174ca4d93b04fb418c32d086010ded08a02881ac1b966ba4320fb2f2c4db83a0400689018e07786ea066e09f8186c7b43f4067a819ee6ba17016f068bdab019be6f473e2fa4647e4063dc5b9989d80c80bf81978060e018227ea654b93b0595364ec12200fed65805ba5b9419b7066cf136d8e810fe6b446a343f295201333ca5d63b0729764ac1 (cond (Nat.blt j 14) 0x4eb418eb061e4281facf9c3ac07a5074069f01a78069e9dc9591d4b0064897a04bce9802ea18410c1861060adfad2851fceac192f0649418e90639418775bd5bb07e062cc18ab3e55695652ed6a57312290086425043ad042e0e80ec7e8001a77561069e41a754ad063fd7944b0e8c36e1ce01538062814c9db81c0ec1ab8db1ae9ce136e47c2a194a0107a3bf3e71d1d4e9cf8418f322556d0e8063a50acc69c8281143a159018ae5f20543108053ac186b53f2e77ab007521104ec82a1d460101bc99b9ed0394fd006b36f1069bc1a71069b41a528c18f352f061d4e8cea418234a7063fc466d7bf0e40c7542804fc9ae1ec888d4dd90a810019ef069b01a6e069a818364a6064995a0182000cba5004194e94f069d402190541063a5b864a04ff4cf032d0c60153e0cb5438057c7d950ca410a8754804e9407e10679de37e069901a66069891e818ec5b20a873180419784770639d48c18693770649c18b5062c4186132a54dd4026195416be6ee28182cf98540905984b47ba7b854a04290c42015eb1e05ab287c4006785ee8de0026184c1068edf843f0dad4941869060c5fed5f402a5d0814b21a84b000a87520418e1067bc18f9063bd0fe10e58ac157e57c7bc061d0186c52a29f0096517042a1946011818aa0629802550541081a610ab40fb4076166c6b47a03bc32c2e196e42c1 0x402a1c88100c872204025c84c100ba724040371c9015dce1bd9bc0d06290186e4f44f2065d0196a2c1a3b062a76b90b069dae52c13e416d1126b612b12d06c27326d6d0d8af818f40c7543805af438b1f6d96810e03b20018315b106afc2e5086010ad00974270519d1c42a5d0e0106b3a562c5a8009652504fed0bc1ac8e98ec006ac81aae061e93a8196a060d018646b206ac02a93901934570062d8f90fa826be6e83a66f473c06d6b40797640b51b43fa06106501ee9badcb5ac4291a07b46f0786b30b40a63f942d0a72380a8627251b41a4e8969407b96ea72c3e813006ab1388193216a56e062d0f88ef0357a06299480196e5f2063a15f823a40a3651b9ac829429829d190812201bc5ac5d842946c4299e46312101ca84b9ab840db872804e85cb5cdc1d170b03f72ff7e36a73eb0a87528040068818e41d41c82b8fd509cbf4321d4a016a40018240a9642805c91737c458d91b1a90321d0a01001aa2061b018367f64ac4aa3b2064e819305e8062f95d0243a283e00068a179c1aa14a3064855ec18f70a75e5062d55bda94025d91c10f5643962b05d0e586c114ec84ac4068c8294025940c10a50687290a666b2aa731543962b0479818ba6a473801fe81b8fe4fa4290bc516a97350018ec063a07dc285cd0fa1aa0bc00069e4182d4a10649d6f418ad0618d28c19317ed0fe463))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x40061f41aa1061e97905c41afa009642704026191c1009842304906bb5de43e5af41961731737068c018b90be00a9752055a032a10a010f406a8419ada8b954a0614e58ac107a0ca8538041932470a85b94b043e9bbc3fc480fc4484006b981a7353e426065f86cd8a16f019200018727fe069e01ae572f00ba94305dc03c1ca1fa9ac81934153c819419703242ac5ea069cd0b9ac138819664240638818ac56253e066b819a462a628064b03d8192413e5e25be0c1c43ac5941cd4dd9068107517c0f80f62fc2390746f7064b43ec3f0fb43f404a64b41640ca742805bb40061adf981ae0062e018a2061914a10a148819a8065c97a96b818f44220c1af80074212043998e52852ac9b8298f8199d78dd0bf4370a76770a80a946b42d0633e3001a71061a41abe0618948019705ac063c908018a0524065f018b6526066990999a0192c06c819c1ca01b2b06606b0e513f06c06d26d182a594e0143d0065431054092a8bc01f89fc07e111f3f53bf0b8641805cb1df1bb0006ae4183d4fb065ad69c18ed3fb061ed3fc1977062c548419a16e97bf069e43b03b49f040cb872805c3f23bc0b8651805dc406fa72076227f2ea0676ea064803b83bcf803c00060f419b600ec9230403aa48c106b8c1ae166300a9212040324848106af41925064dc19350b93f94f30658d5fc18e53f306617b161 0x17b80621350650630085212052cc1942f01873733065d458c5910d4c001abd1ab06dfc1bb125c0b7286b41b3406ca818e2574066f17e0193e46c7b606e9c1b6a060c1a98bc880087641048ec2e190a01464462063a87ad5ba1c6e42c1067943a4ba8021d45414b207173c0a4651b90b07e5944241150b8076d7af7fb06906aa13c44a1cd40062bc1ab506c89db1f7ae12e76606abd1b11a95e9bb94801920063a818a6066e96815f1d462664067b019e2064f19a1998196a065898817f01842bc68d400974230438c2cc1844d81fcce89dc2c9cd4196b13913a42b0db65280406c60919da0628c0062ada06bf9ea84a9bb81972062d93b830ef0ca843804b8c1ae15a70f2067a40062a581ac5f45e806bf1ea04a1bb019705e65604e6066c99e06fc2d42910d9080af02c9fb19d8aac252a4e043c066a05f8197a065d98897e84bc197e065911d82ddaa02e168819225f637e061882e51a82e80060d12f41afb063cc18bd5634e70678cff1895a8d7fc388cc41e48c91cc38dacc3903951a4006ab5606be829c484025905c117a0097413041b3006c887062e818aa061f14f94f118019b6066b86a02a1d06016735e35b35ef0ed8738046e42bd0c0fe9d7684aafed8649042dc186d00dc86104adc9c4197076c7703a6a7c865a04006bc802590d4134c062a46857a425e71be43123727a3f5763) (cond (Nat.blt j 18) 0x4cb43b429dafcbd020fb4a147f064f48a16b44068b438dbb4077410186a06eb41b64063063f16b819f6632065e1299fc0ef83f994e58ac1062a420e74677f34b176d0ea01c813b9db03a40061e9fb5fec4ed194590006d81f063e16a819f262e065d12881b720be4b8204a1990206e8018666bc3280e8251851f14b01922001b3f7818f75a9067c58b4197306dc42f52f43214860163a4a0009721204f06cb58d444610db87580436e14e0106bcd78c1cc19fd0018e506db02e12c8212263e0e3063c98b83e4183c1630d1d90ec18fc526001b6b0b706ce56e4193f6333bb4b3064c418eb5a14bf068850d1afdac448c006898481aa98f019a04396365241ba063e93f00063901aea061c01b375818ef5a1067a5894196b4797e3163727066ac3906e01a5706db41b611ba3860ed13a401a6843b0634eb7f9064062bcad019b37b30f177108009ea0006cd4bcc2063dc18e757b063067ccf9c3ddeb4be0006cd11d32b6196812203b562962d063fc19735af677067d4006cc91063a95f019e4620065991d09118a86cc1b3c06477677c7be46c1f515ab81aea5ba067a019f45761818e41d8b8346e26413712d7a80e3422065f02a14860136876b0eb001ae106cc0f063a15e819e25fe065911c870c872180589c32e1d60106b981816d819f0853942b0432e14e016281ad06cd9f060620770776 (cond (Nat.blt j 19) 0x41c45ad2984064bccdc8bc006aa41b274b4256c019685a01694ba30183c77606eb1fd01a880db65480402d9494100b653505ce194a81748653a041a61069de9f2d8e81065064f02b9398006a881b204ad0db8748056a01960ba8f96b041833a86b90b041b35576301e56b1db12c00372d8c166d067841ba13eb52dedf965a049065f0193600dca6606932d8e8156c52800da761041a690a7542807b5fe5ac10609c18fd0ed743804cf9d36d8a81001a7500dcb83041b81b330609dd84b852dc8bc2c4f0ca854805491df018beedfba7a04f903b5d520154db62a05d76d8a810ed54380431d486019854329053cc1a3f065cdd32a0e81001a72063f02f42f81b7100c96200419e206f064a16e81a2263e066912c9a441bb931406212d007521304025d490166612c06c9029818b2105b45b93d818b40ca8528052ed1c449936e95650688c2a150a015b0063a818fe112a00063d81b6b06a0648d6d419fd639065fd2b5d66353b0f40e92419e50678d2a443e52de8c30688419a56e766153d22e12423832b4a546f4ab66d0710cb743804006da56b56d418fb065ad4b57b47ac1a356676bb066c40063d419c192006da1fd05d1ce019bc7ac0fea86b95b052848a87fdb8d7c419fd068cd6ad0e194a81063e01a92880063c81b65064063f56bc19f7633065e529dfc45c5cd419b906e94186b6e1 0x10b4064e018d1a96c01814b9880ea97a17e018b07e20a006dec193a7ea070805c9d32d8e810688caa41ab73ed007432704182e3c1af006bb1532d8e8184cb63a041a24067f3176d8e81561c8db65a041ab80bd3e10e14a0753a92b06176d8a81a5db62a0419e7141ba8565ba7f96b0419e2edfba8a057ec3b61520100f54a873a05b0eda548040066841aededf964a053f4187f7b927506300eda40041bc1b81b691fe7e243cb62a05d0e98ac1068d819f2c4db62a055e43b1086010fc42180403b2918100fca440457710770750854218057b019b25343b00da8748072a3e5ac135ce97006c49ec1b74ca7e96b04006af96e418717a34ef0617ab06f8419bd0669c19690645b152da8cb63a041aac2673a1069d9fc1db20f2d8a814e45819f706d554950a55bc180de81bdda4006aec18fb06cf53a80372dcc14eb741b384e5061b5e9c1bbd00cb870059065d9783236d8e81065dc1a6fa83b92b04f0da862807b6be62c12019b4065b9b5a606a9018640c1a3806790025950014b0746d1e37b7c006acc1b314be4c18625a40600ad5e006dc9391606199e816d90829f2d968146b6819c19370db854804de2e3e596816fb7ee1e81640065801aae6c2a16ec3f818bb13e06185decbed5e4a889a69f6d8a816360eda748041a75637723069fc19f37255a90eda43806936d8a812337e9))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1062b418b306a8d3071fc1c73437642a05d06c81ce990a81769ae55281463067881ae2001b70067c81b3e0f5065e55bc38418f1271060d41ab9060ac18a9062bc188a846c41ca300b9315051f51f29d2e4ac13b961d06bec19bf73cb62a069ced8ac106af48881a790eda738050f71f699681edaf96b040067a81b36063a418230b006adc1c390b15670b9269060b41ab1068fcbd8191f941b27781a3957f07f06bb435a7069cc1960e994a813933c186c12e0128d5941bb20639c18214210730740a04b50a90fb0a8061acca0006d943a81830063c0196e56406ec418e6060801c361a6071d9707962e076481a66069882b15e82f02b42b825a43b44200724a207307f4b40a80fa0a7061a8c9c0067981b32067915e478958c2d418e5265060a41aad7ff070d41a370d8ac180bc8185f84b06c8cc6a12994e81068d0f57a061a04a80067901c690638c98c182706aac1c35061ec02ea54c17fc06a981a70068e0182429d2994e817bd74a953a0729b656c106bf40254c9c184ca63a041971068b6e9be56c1572604883b61d20187db62a040066e88e5ff41aa17f30087434042bc1ae40b073a652a045a65b90b041862001b340b9064f460680655fd533062d5fbd1bd6d453e60d87438041bb506ea55a02a8b842ad7e82b019f40874218058ac19a50875428040066b41afe06cc003ae48c1 0x1271001a3b06e9c4a8ae8187e06c881874072a81ae806ac01a7a743a92b050f04c17bc4c41a730a785cb63a04187e068881b6c753a42b041943b5d4e012ab1350639021d48601001a35064d0186e5b243db62a041ca32b3543642b05536d8e81060ad4d819fb33912207f62f00ed544044a01aa60ed430804499d0ea42c1001a2e06de97ac1a69070b96ac6883f4192d2ad061c41c7f0619c1c7d06dbc1b6d06dac1b650a1854a63b041f8284b9c1aa0069f01b701f95e20a300c54020430679c4b058a1d698ac10a34350a70c2981a6a0a5001a2a5e7070a969c19290618caa58a44f10d0581d52a42c10a1069a029428c290006dd019b70649c18390f7061841c772fe4610b3007642005d32d8a81062940372a1415b40bd00b6425041a775b9cadb64a04bf0be01b2a0e64600e57e806d902801f13e019be135001b6e0f1071c41aa5069b41a37067e68f2d8a810f3a5cb63a056ec1afd06cecbd90c003a94d01061f90b697add2815720fb11fddd76dd2810fc00ed7540400075432048dd3f97e4006d943f019a05760e8063e01832071a02fc20699019f00eb5b406cd10a5fd0006dd819a7063dc18310be06b9401d948010fa061801920065f95d018ae062d06d81ca60675aa27738f916d024a320f8060640b706798cdc1ae6061f8a8c0067d818f5060bc1c650bd0bc275060e41abd) (cond (Nat.blt j 23) 0x45edf9c1b3b071d81d352614bf3bb0a9a7cb64a0436d90e01c7db64a061f2d928106ab41ae506ac47b42980321d48175cb64a07236d928137a6a447c56306716847d066065ed8f96b04890a52d538006543007e550ca4115c36206ab690ee4ac1a84b92b0458836a10e01137001a7e065f4bf418e106d9402ea1c0146187a652a043dc38000c86548072361968157d0c8543804006fd41a770688c5e819fe5f8064d1ae02c41976071857b8bb418ac5f4062c01ce62f6062e839d2070945b0dc01c6d071ac1b600d76428041b7d0ed86180403721c410e013a068f52c403fb61415f208198d0f706ba00065c418ab06cec4e03f44a8306eb69321ce8106af11a81a8006ef0196f062a44fdeac1aff071987c12a4032a18c10718c2ec1aea00dc76104192b6af060cc4c1e94d8ced01aa3a5c764a057845a830730075425053c8047500e87540418630e85438051845a3b7ee1681001c676240e10e2001a6106f901a6606ec81965061dc19236a70a0169067b41bad070d17841aa9eb7f96b043e17884d01c2f061f81cb41f50b522606d1b912a06443e781c656225f806ad98843a92b04021d0d8106db81d41aee22f3c8ba1d6a52c1202f02f43b610e0184db62a050a4b80ba04f8506506c46e13f068a44f43a83210860185cb74a07236dd281069d8043e3685f106d069d42a44068941b6f (cond (Nat.blt j 24) 0x4d94192433e064a86f81cbd66a064e019f8065801a20064a01d3e0db7218048cc02e1c9c1133064909acd873b42b057a5bad38c1bf5070858a06d8d06bc459050da6428044843b6a1e01a8db62a04d958b19e08b0bd81aa4001ae8367064ac1baf0648729b652c133b0ca65280419731ac1fc13c001ae50679018fe074d01aee17a06fa0192006689c98d90192806eb09d41b6e06c803f60ea50a8183a642a046a41aa03371396e6065a019702281f987db42a044e83b61d6010ed8538056f614e98ac106fd0006af81c2a070f04b87841a6506836d27d075bc3b97ec1bfd441db6066f58ec3e01aa734e1ad063dc5841b7733d064841ba5065ec19716cf22f2234fd069efb63e52c100dc84104467987a642a044dae9be52c1001c37069944a46f01a60063368278075a83a57d81bf8301db1066e18d83cc1aa2209288a819766fa4ea357f81ca3063c81ae4a86b94b045bc5c052ff0d87538043b69d6012eb17606f9cfda97210e8166806ba80070801c32069806dc1a3b071f85ac5b019b362b32a063a4196b793c0490d8c9cc1d650e45f106fcc706a8c1ba33230d86528041dab6300ed069f036d90a01641b90b0436190601328064f418e917f7eb06cfc8c14d96b57f81be5231061cc1ab50eda538047c04a1690006fe81a3a068e402e1d1415f2065913a402e1d0c1066ac18e54ad629 0x1071d01ab46a50689c19611e81f7a7cb62a049ec1cf13a6065a81bee067904e4706ec81b322f3181bb413b13d1bf1be07026992e4ac106bbf1f699281434a74b62b050c019ff0719419f542ba75b92b05c8088c1abe001c6e06c881a213a1065961ce98ac106cb19f87c0193a13306eb01d2c066f818e2a73b92b041a47b5ce190a811fa06ba03f01dd0b87d87d419fa0718019f01fb1fd1ff06ad81aba73a852a05be40071ec1afd071a44dc8801aa467a1ec065b81a2e067f0df0196006f901936075b019b4066e85b4eb0af01dae12d73e0a763a071539070f19881c01ae606bb02a01bec1f256d31aca1f2d8a8187cb63a041c7b06e881b342c1c261ac0e3070801c2e00a8434046a8cbc02a1d04106bc038d4a07dcde454391b90c6fca00875440438d38419a506e94db049400da6528044fc4b04a8006bd4dd4dd019360075212041bb700a752004be12f01aae065e899cdfc0070f81c7006bc819f1371064d41bb9066bc19a907c52e1621f5069e4e84ac41da312262f070c41941ae106f855884b01abb077a9ccd9bc784192b07585539abc4069ac98d4b43b61ca014766a006c983c81c2232657657887db65a04197737c001c3b069ec1aef071b44fcdf8ab81da00ff1f2069d99b01e58b01c2e06212906ae019ee36e064c81bb6066b019a652b06af81bbe53f48b6ac06be01cb9666))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1067f08b5af44e49b4006da41cec06db81cba06be89c41af5074f1ba48841c88881b776eb1e423d0cb653804b841a6c066981dbc222071c01d376e42662b3075e08e4de469cf8cfb019b0068a86f4cb819c1b72566066071d11981be006ea86f9d72d8e81072ac1ca12d9078d01df52070bb141e660bc190f4423c76d381b777674489022a2273067e5becf913c4006dadba01a282fb069a819a406c8998079090bd06ca14ea50a81001af506da4019508414390c85428041e2f079841a666e40b60b73e6066a8029908010086420041dee070b0197e06c819a09ed8e81b221bd1be0c1bee06e8028e14ea4ac10ab0a51bf001b6306988197c6e053db62a041d2c3e1066941c29067fea16d8ac127b57e52c10ed53180440771f70b153a641a04192153a821a04ec429819b6001ae81f30da8538042914e190681001ae50748c19f600da54104036150410eda428043b610a011ed0b21ec0a607e001b34072801a33065b5ac44854b46a8aa088cecc197706bf44c42c04c82bc3d90a57c87dc8c466291ad118e02f56808ce15298ac1063c96801b6e220edfba5a04006cc41cfb068c0ec0197422173223006cf01928543a62b05cac6bc71e8001d3a073e5a981a2e078941ae606ba836e14a010085427047f5cba146e42c10fc06cdc3b50c6017260da8548050ea146811e11eb001b28 0x1075f5ca89882cc98c1bb8264072c81d7972627b067e01ab842e067c81c76069987b47fcdc061e52670ba00dca81049947e04081c3706ffc1bb9385acf06d841b7d76d1f2408a45c05b85bc0078c81a642baa8b952a04ae81b3f32376b12d336381b7b16e001c6a4272b806888006ea81b3606aa419e300b65270402d5094126e481e2d077dc9bc1d726ff725427067ac1c6f066ec3b698601298e8036a18411230c036ea0010bd2c006e901aa3066f41df32390729c1a3b1e20eda838043b6a12010b983a952a044fa1ea5528106ccc5801b6f73f161c8db54a045840069f419b76e172d43a852a059a88fc9802078991c85e85ec006dacfa0006c9c1a7a066d09841a3262e3f72a8067c8aa402d940c12f106a86a36d5281001b78073901b2427b06bfc1d626ef07c3a4271334069dcfb819ad6f5267067a41aa93f7066ec1c3f066c41de7068d57a0f9c423e4240086520042883f0e908fc6b41ca00ae2610af06df1c989f8fcea17652c1067c4006c841ce127806bf01d3f6ec26e07933106bb8984e84aec6bc1a743eb066a9bc899019ae07790ba484b552e23f23006f801baa071f899c5d869c1cb0072981c20069c14f2d8a81069b41c2510eb01d81b3d1710ecc5db64a05288315086012690699c9a19dc8c0196967622f22e001966069c019aa077f00190854106cb41c8fa2e1be52c1) (cond (Nat.blt j 28) 0x10feda38041bef4e5073cc19ad071e41bff261073e419af071fd9fdae01cb3391f41d66072ecf06ed434bb1769fa5ac1001b791f43f746a06c94206bf56cd9d01a71065a54a80068e81a36064c81a6c5290002d9080106fe81e3623c073d01bba06fa8ab4ecd78046bc2e7141934181b6e1c1ae0065a3ae3e5ac10eb875804006dd41b7f3e901ae0b8c1930a75b42b041a330da7538041af43f606088006db0906fcc1e2f235073b419a3071cd9cdab01ca700dba65051c01d3906ec84072b01c3e2a54ae5b80d2c01828081ba85f006be01a6c6b4064b01960068c1d901af25780608000799c1b46ec1b00074ec1d29181bb0ca7db6b041ca92a25b5070ecaac8b01bad2b954cb62a0729f552c100ca546057b12b97ac193c57273e001d2e074901ab7067c41e272bb06cfc1a21076981da273506b85ccdcbca9c037254c126a0bb26b3e32a3060072981c3227c2ac27d3c1e3c40500ca876055bca801c21072fcaa019a71e827e073c41b6907186a1b256c106ac1dd31f6d528164aa938caac0073fc1bb306cfc1ab2432067d81c7a2b606ce9cc1c27800ba6570419eb278078b4aa53b52b041e20278075edca0aa82d4db41b2a27d069a01bb64f12710c1cf0874a53b049e41bbb2bd2670629c9a09c4006ea81d2d06ebc1cfb06ced8071f81aae067a0ac81b3672c2741c8275078d01dfe (cond (Nat.blt j 29) 0x1cafb85a041d3d725067cc197d0738c006eec1e1b89a9d3801d7807089f881cfc6b8073981cfe067d01cea6ab066f9bc0352000a543605fecdbc1d3f6e773106fdd7b56cd6c8006ee41d9b81a952f81d766a96ee7b607180443706fd9198186007383176d0e8153a742a041d38001cc1bfd3e907ae41931577074cdef41cf7078dc1c3d63b5af06d8c1ab77780c19ff067f71761ce81723074d9bf819ec066a81cbc001c41bfb070ed79c192d5ac060cdcb818b700ba6410402dd90c16fb074cd4e990a81066d81cb8001da206ec01e22634067a41cbf6b71c1b41bf72740678c86ef4b5075f847b7078c41cf10728d106fd53cd8dd8da1d3a4ac15bc7a8066a819a64f8cadb54a05fadfa5c981af7727001d7d06a071a94a8c52552d081bf206fb9da418326503c0075f01d7e06eb019bf35ff4029d504126f2300686b20ba8628040150c8416e84ae075dc1bf0070814981ea807a994b3fa59064142600c754405ab29ee192815a077f7395a1c7db85a05cf1ef17c69ed9528173f6fc001d75075cc1df5627066f01cb20600718148310f64ac1079941bf92664ef073f419b70728d74fa5222272019b5007542104029d51817f115084c06c9c025901c1081e7c5221f016b001be167e06bf402594041068f01a745bc53100ad81bab3bc2f0001b7b070d81be2078fb2b6d8e81073b68f6d8a81 0x41c66071881e31060a81de10b806ef01ef207bc11dcff95c8006fe97cc1f66079b1bdc1d3b081821071841de00b73bf06eed5c51e4006fe5bd82074f1106cf01b2a7e46f74e3001c6a06fec1bfa07ca80190c9410076430055d81e682645605ef466070dc3bc1c6d08f073dd0068ad8f01d715ea063dc0070d8187a0a1078077001bf4079b82c5bec1ac1d797334f9077881cfb07c981c3b6f17b0070e43468070c41c2b0074325054072b833c0062bdbfd4dc1833001de106fc41de310ad41d766ee7326fa073e02b81cae56e07c8c1c01c38071a15a41c2e5ea47a0a24ed3c1a20a7b865a0588cd9002e190c142f061b8006fb82adbd41941d7372d4f3076f01f200689c1cfd6eb7aa53172f079801c651c1cef216ec1a23634075a71f690e81063bb1f694e81dae964a076ba596810709dd8578d7f57880078ec1c6046a07400dba72041ce900da8700419fc62d0758bb61952410639c006f941b72079c82881c2c070f1b881ae67260c1bfa064f908f1d7652c1071dcce019f3001cea075a1ce8182472c080a5b942a0419a206da01aa6001c3106f816e50901bf7078c99901ef2067e41cef07d0709df9c1e63074841cb366500a8656043b14881e6c0d7b01db7064c81af206bd002e18801704254001cfe07190187806fe99881b6a061c81af406af81b6437406a881ea45f20668018b8)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x4025900c106c841b3543e001841caf341cba061986074e0183e52a06ff81c20687072901864072c81ce207ce10fc5c73d92b040321cd81076c01a601ea1eb070d81af6071b1c941bb82482bb067c81c7cc5da63a041d7b076e5bf1384b85b893809ac0749072d818620feda8804183952506fed50c76428041c7e060f81cac07c99f07cc81f3c076d01db04373ee87a643a041c3187a942a05bfc1c66c7dba6a0769ba52c1067ab1f698e81001c2f5418324fe06fd04fd0b01c78072981f20641f2c0618002ea19416bc6ad7b3301bb51eb1a4758643a041da8076d819265e2538642a041ef3061cd0b01ae9a85b92b050b01baa429071b81d6e1396ef153eea2d90a81a8b942a041c3c062a0bcdcc856eed65e94b056e00071f8f901af6070d80194c9411b5c7d653a056d7b59502410018346b207af01ae806b9819be4f3001c25209c01c6b060ad1cc1c793e11372a19241081ba806da01ae607ba018f8063e81d78075f01a28069a81cfe6af060c80071d10906f418e5071fc006ffc1b3a07ab81ca607bf03072e81ef0076726068e1fb01d2e5245c1ded56208c068d81da8076801968063e81cb207b990f41ae406e98006efd5b41ef3001bff0c1bfd07cbc7201824079cc1d3e073c01a3a6a2074724074b01b387ea094881deb781bbe56007bc95b00081b3506cb5f9c18b1629001c7e 0x100ba75704036e948100db750043fb696010fed7580403b6a141d74e62b04187fc5d743a071761d28106fbc00a550f07ed41c34071f019b6066e81878061e9ab3176dd2816f37206f4001c7d2940a348607dc81c606f60788b29764ec1077f58f41df907ec81c31071e5e8c1d695ab066cd7bc1875061e5aa43a1cb40071ed2650076f0407dc1e881c787675a0079a41c3c07ebc1cb80a806bc0192a00a5431041ab500c5434041dfa01634b38f07e07cfd7801973065c419750648c1df9077cc1e2306abc1aad06a941d7f075e41da75f0068f4187f5e1075ac1cbd0a7003073ac02ea4cc100206f800081de9002078f1fe800c1f33003061e80101c63006072e00141ce5004073b800c1cf3002074a00078cc1e30127070ac1b41f6107cfc03b25801432079dc0181c684e6005071a801d9094100307d800081f7e001cb50694b3081e29120070901f3a07ce10e40071881c6107cfc1981e6a073ec1ce919da5fa18ec1dbb141be9101f37070fdcb8183d0695674e3078c01c2306f069e41deb0778c19ab06597176dce81073d1b89f816d01b74639c5db83a059cdfb80070fc30b6781cb6073981f3c06307c98193a064e01de0076e9df93a01a7406653b0758138018b04a4001cb009d072d41f3b0624ae0c1b2306cdc1f255f2064dc19fb076e41d3f069cc0072bc18dc4ad3c1cbc0c1be4) (cond (Nat.blt j 33) 0x41da7001cbd0740737e4066072e9ea57881cb848a079a040c1eb7062d803fae14106af418af1818f7001a01ac19c1cbb0710e107228273973b201e66401af206407ec01c7e73467c078e01ff1071c01cb87e25a56e807caddb018b65f65ed062e0183f62e001c0380707994f063841dfb07cec18c1ff0071bc1cb70709d7cc2062cdb9ded0192d061f01ce9001dc2fc1cb906606f07006207eb9f801cb67a55be07a9c1c7a4060799819aa0799018e007790e653e92b041c7b38186a73b79cfc1df907b881ab106ae418375eec4db53a07136dce815ee063cc18ef061e41ce50b752180400ba0c18bb681da7741fea071a41cb107c981aed06c8550ee4ac1060ac1de2564063c019261266e05fc062b01aaa001a42e1b07e9c1c75062e41dbd1def16fc1ca3601f350f407ccc1caf0799c182b061b441b506b941bfb854d62b05dc43fb616017fe062b40072bc1b41a01a41982d4191807f941c647b477907e901c72062d81dba11ee56f01ca006b981db614186173255cd81cac7b6c54d62b046c0187607294182853ba5b764a0418310629818a86206ba4018aa72272f36d001941cac641a82c818c185507e841c6f009642104183d72e062c9173207ad5ec81ca87775b0079e41c6c00e9325041fe0070fdebced41e2f078b41e2b065e4e067dc1e3f49dd06b01ebd0728403fad941071e0b (cond (Nat.blt j 34) 0x10af0ac1419fe0a207fb81820073d9f957f81ee7072e8187f079c81bb6071e14622062a1bd1d072f05e01eac06990182866c73e57a062b018b0077881cf45e31a80a0bc1cae06988196a07a898c81d28d7eb85a052bc18a8d85e92b071f614e81002b81cf50ac0b30a841ff01f81cf27e15fa0a0ac1caa15fe81f6707a801b2e7bf104b81df612f6e206ca9cec1e704c4a419a2679daeb64a041d31062b41b19d71f610e81073889001cf20b00a40a50ab0a90a707b0a0a01ca77f7079f5ef0d581fe77f9073bdef97dc1ee0072cc1cb500a8644059a41d2e672c84d92b0486703756732bc67407c8c58418a9068060883210c601072f889643109057a9dbd4dd086816600c531080761398ac1c5d843a040073a41f8288407207398d07bc41da2063901fff071f81f3b070e01b3876b4297e606c062947b0d8c1afc75a864a041b357a800ca75404007d07f0a4281bc1ce3062fc6079c41aff077d41abd0d8f85841d2300ca744058b80073902881ec1dc4079bc1b41ce1062f41ebc681fb97eb7b05e907ac81ca56f70fd077941d776b106be41a2d078fc1e6d67906794031d0d8106be81ae4064a819700f86b200eda5505ae40073841ce007807706a07ed9fa01cbe7ad5e607abc1ca20619c1e3a07ae59cc03618c010fed638041cb0062e0307b9c1d78062eb10f58ac1241e71060f41a29 0x1003c0fe402c02a50541003f002590441003ec025900410028697b400d2464530f229448306fe01cba074e01934a73d92b05b0668d8c01ee31e47049418ea22a53a130065952edfa18476075a401c3b03a5012012107ac01b7c06d81f9c1e36065a80101dac00ba9130401038debc0181cee007077b401c1cf6006073dc0141cf80040a1c80101d2f7ff00407cd80117f000c1f28003131064c800c4c0192d00207dfc0074a02fc2f8182f0b10a0f81ffd074941cbd073ac1b141a707aec1a73060dd9ec19256632027b9002d01d260749c2f42f931c1b3cc4da73a041a97f01a2b0af07fec182d0748dfc98ac1ef40739c18ac079fc1be3072941858bc18b5721073a46941eb9069c4183567976b5a70648d9841def07ad41ebb074857c06d5dfc283c072ef6bae1e814b10feda48041c6967f141975181ead074cc18b4738521a0693614e813000ae127074801d210b80b70b4341a260aa07fd81828073f9fb58981eef0738818a7079e81bbe07281c62a062c1bf01941ce41a007ad01a6c060c19d1d9968818b4062e01dea77a0a0dc1cb6079f05129d764ec1065c69f6e168107aa01d2e062bd2d8a2400b40a707fcc1ce1285f41eb3069ac1899e5806e845002cc2d01e780a607fc81ce0245f01eb0069a01eb2069a81840369d08163410369d5201541b7e0ca54180400ff073e01cf90b0))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x11371ffc75d93b0401351fdc74d93b040133a74d93b0401f9c7da83a0401f9c5da83a0401f8c4da83a0401f5c5da73a0401f4139007c8aa401ef22d007c713698e81007b01b32007ac9b401edc4da53a0401e8269007a717690e81007971f590e810078c182f006eea16e4ec1006e6a12e4ec1006ddcd801b4875a93b0401b2754a93b0401bf1fa003cc8adcd800f21b71eb006e43c4a8800f0643d92b0401b3c7db62a0400ed1f4003b2996e4ac1003a8fc000e947f003a018ba0039c18640039948400e536b003901bae0038c197700388f9c00e1066ac00e0062ec00e0875a92b0400be874a92b0400bc873a92b0400ba2fb002e52d000b41a4062c000bb076a001a40788c017c1b0005edec400ba065a0017913e005e04c800b7060fc00b6061b000b552c002cdce0016c060e8016b0fc87380400ae763002bc1866005b83e400ad5b6002adac40164060f800aa57e002a1cc801610609c00a75ad0029832a146010028c329d4601004ec321d46010028032a10601001f4329d0601004d4321d0601001e832a0c601001dd9dc01300c8731804012e537001d85c00077c10b8007100ca752040077a95d4012800c875604012600c874404012d008654004012213a001d700b2001d7200c76340406403654d41001d6c061a406418fd01a00a942504012600d64250401240bc0048c019509c1 0x10019e21b20ec069b81f250a2859a8406f073123064843804c3697a4ac10028257331b0068841b41f2312f83a521a041a250ef0fb066cc01ad1a913f52506d9c01d4c48106c881fb607bb819bd076b81e700779a594c424107fe41981ee90fc1291830a0855ac19fd16012b12306888c5d082815400ff06d8c01950d41185e01ea1e995281100843a62b055e82875eda6509042bc00a1e47ea550c4241065dc4dc1d36437521a041ef5006b41ee21ab1225c5b42962076a81e6c076881e640e21740a0f03e81f641271260ef0640a5c058c036a0c810a30a16201740a1bc286512e078cc1e3107ad4035949413c31cc42012c1ef129b8dce150a810054213044068e01cc1c431d0c6014f59843109043904b0007fb802150c819654209044a4c61082810e000491410301606c9c31d4c601122985310904013907ab824c1b240f807481bd01ba00c3c0ee04742ec013807ab41ee31b20b70f73c5841cff06785bcc3bdd5298ac1738421a04ed42e1a009a01861006881aa9006a36a3a5ac1005e81aa800690cd8023e27a00984186000abd4f8023bc7dba5a040239c7da85a0402376e4008d81aea005ed88c02342be008cb217592c1008c71f6e9281008c7176e9281008b5ff8022ec5da84a04022cc5da74a0402284610089b2369928100894f88022406bf80222c8d654a040221c7d654a040) (cond (Nat.blt j 38) 0x1fe95329041cc6e41be1874a63b0428028fe06b8c03db50180a067d82938c7fe96a0419740feba880419aa062d05a41f3d01e0fc13e1f01ac0c85418041de9003604a80105f400c5bc01079c01920b70081f600807af80202c801c2b80181a280061fa00607b840187d00141df500407cd00107dc0107e001029fb0030a8980087dc0103e400c7840146c801428a90040a2a800c28ab0020a8c801f207c9c607ef45b84d42075dc1e6f0a2d45ac3b41b3507f16600507ef04d06a46bc6c85b45d47c41f2607a0a2f9498307ea05ac5c85a81e78079d81bf61780a2a85903a81e29f6e128112e1371760030a6b01fbc07c806b46c01fba1321731ef07c901b3806cc81fb616306fc11a41f05890a83a02c428a812e13e23b0c853180401ed07c8819f11eb1620611a616e06cd802a1d5c1066c0813c00a7535043e828aa0a2905a039c1bee0fc06c801b3013e0a2e002150d012aa16213b73a421a0429a16990e8112e1300ed85db64a07693a4ac1064a44e001e5076e81e7c1a20fa1ac0a1d1916606cb81ffa3f107be819e9066a45945f858c78c4e86e06d028a616a06dc84b94c0c0c831080491c1fed07212813500a6540041fe81280c29f45a707c9369ba56c10a90e00a2941d6916a06f844b44d4187d0019e507fa81bc1b2a07fd86b81f280fd4f41cec8fe96a045a04c9310310c42010e1 (cond (Nat.blt j 39) 0x1138069ec19be1fb008302842a8f542cc7981bf1221758421a048cc8888c4021508c106bc04fa9d7652c1065c831d442011f91b712e9643209045d9460c82811e40032270030ab1a400430798010b1e40041f000407813b0030781360021620030a42ef004077070069d00106b40102845fc00c28be0020a584007507e60282a1ec07bc07bc212906fe81bf4207b87a01e280fd1b51660019c1b01f81b41bd2224107a479cc9019751633e9ee54e8106aa4293c00ba651048ec1a6f06efc480f069cc6e0006907107a3d41e807bb028261261e90f91621b114293a0a4e04f9b905ec31d042011fe418320a0540a4b8292c13a1770c754180479c1e2101f06d0650764028220f513ea8b953a049803f6a1e01dafe96a046e8197b00eda65041f7023816e1a917d06bdc0210c8411ae2bc1ef12aa8b654a041bb401f781bc41f6246e81967135069f0292f0698c1af40ca654804fe03ac1bb207db29f6d92812331aa16901b06f06c0637461ba07af86f41ff80f81bb077d001d085811a2007542205d2194a8113107e943a1d21486811b21782771b817e013499067401a41981ac1ba506dfc80a0e428231b05bc3828fd1e1064a41be90ed1a113d2c6b890a007b87a653a055b2594c824107e8612948681107b47f105cc82810c8410804006334a301b791aa87a953a041b7e07ff16d470a3d84 0x100314f0f4517320a0401080c851080400c9bc00cb1790030bd4d8a8014189bd00101841b27005441821690868100320029508c10046450f30070647950060631ed0062270062280070e006187a543a040142982f8ed80181fc0142b0036ea0810030a1900082873002a8f6540ad581bf42211002ea15417e36e01ea06a8803299501))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1693 : CC8.value h 1693 = h 6 9 13 := CC8.value_turn h 6 9 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291, v294]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v617]
      cases h 0 1 2 <;> cases h 2 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c8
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
