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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,true)],[(18,false),(617,false)],[(18,false)],[(1693,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400bc00fcba40400ba00fcba20400b800fcba00401ce00edc940401c03fae5410019003f6e541001881e403b6e541001801dc03b6e4c101e00dba91040000004f0403b72181001c003b6e1c1001b803b6e1410028c032ea18100284032ea081001d4032a61010019803b6ddc10019003b6dd4100600feb650400860077c03b6d9410057403b6d8c100b00ed96104024000023c100db96704018036a59c100300db86204030000037c100d98610402402e6184100a00b87610402002a1d8c100600a8761040101a40261d94100000003c10660098763040000007f0403b6d5c100c00a98520407c0261d5c101d00987550406c0261d4c100b00d7650040000003f0402a610810140098747040480261d1410000000bc10076542040000005f04032e8d8100a0098737040200261cd410060098727040100261c94100000007c1009872304006500e632504006300d632504006100b63250407c0298c94101d00963250406c0218c94101900653270405c0194c80101500643270404c0190c80100190019484810018801948401001800190848101f00a321204074020c850101b00832100406401cc8481017007321004055400632120404c014c848101100432140403c010c8481003006520204020a00621050401880062103040100148404100000033c1004210504000000af04000027c1 0x1278e642109040276f542109040274e54210904027265421090401660fedca80401640fedc880401620edca880401e80fcba880401bc0fca988040085e00084e001b81e20cba9880401380fedc780401be0fcba780401bc0cba8780401ba0cba8680401300fedc5804012e0edca580401b40fcba580401b20cba8580401b00cba7580401260fedc480401240edca480401aa0fcba480401a80cba84804017c0ca98480401a40cba7480401a20cba5480401760a985480400f60fedc3804017c0fcba380400f20edc8380401780cba83804016c0ca98380400ec0edc7380401720cba7380401700cba53804016e0cba4380401620a98438040167076543804013e0ca98280401660cba7280401640cba6280401620cba52804013d0a7652804013b076542804013c0cba71804013a0cba5180401380cba31804012c0a983180401340cba2180401b70fc32180401b50cb32180401b30da32180401b10ca32180401af0b932180401ad0a932180401ab0c832180401a90b832180401a70a832180401a50c732180401a30b732180401a10a7321804017f087321804017d0c5321804017b0a53218040179085321804017707532180401750c432180401730b432180401710a4321804016f084321804016d074321804016b05432180400e107654080406803fb710100300fdcb10400a75803b72d01) (cond (Nat.blt j 3) 0x100ac8ba7b6e592410098772e59241004ebb6a5924100b83b61d924100afb721d924100af0c87a61d924100af7b6e9524100a90aefb6e5524100987b65d524100be7a61d5241009f4ad7b6d9524100a8c8efb659524100ac7b6ea0e4100abfb6e9ce41009bfb5950e41009d0aafb6e54a4100aa7b6e14a4100a9fb6dd4a4100a97b6dd0a4100a8fb6d50a41009a8a87b6e4ca41009ffb6dcca4100897b65cca41009ac88ffb658241009889e7b6e58241007c772e58241003abb6a58241003a7aea58241009b7fa5d8241009b3b61d8241009ab721d8241009a3ae1d824100998aafa61d8241008bc99fb6d94241006ff72d94241008cc7afb6594241008a4987b6d90241006e772d90241008b4797b65902410078fb6550241007efb59502410037402e984c100ba47f48d7b6d8424100322d00986130402e52211b9ed961090402e322c27198761090401efed651090402e4ed821090402e2ed721090402e0eb721090402be26798721090402bc2befe621090400899c02b92bb1e2ed621090400899802b62b81e5db621090400c3bc00899002b22b406dda621090400898c02af2b11e6d9621090400898802ac2ae1ed98621090402aa2ac1ee87621090402a8fe521090402a6ed521090402a4e9521090402a2f6521090402a0e65210904027efe4210904027c984210904027af642109040 0x401e9a8b961a0401e774b961a0401e5a3b961a0404afa7b321a0401bb753a61b0401bf72a961a0404a987a321a0404a785a321a0404a574a321a0401b7429875961b0401b5427873961b0401b3843961b0401b1543961b040421879521a040479548321a0401ad543761b040475547321a040473427321a04046e21a760a0403f5874960b0403f3872960b0403f1871960b040466821960b040464721960b040462521960b040460421960b04043e219650a04043c219640a04043a521860b040438421860b040436218650a040434218540a040432521760b040430421760b04042e521740b0403a742c217650a04042a217640a040428217540a040426421650b040424521640b040332369fedb9690401bdfeba9690401bb365edba969040363fedb869040361edba86904033ffedb76904033dedba7690403372e3fed97690400c6bc02ea5cc100cccc80cdfb6e5da4100ccbfb61da4100cc0ccfb6e1da4100cbbb6a1da4100cb372a1da4100cabaea1da4100ca0db7fa61da4100c98dacac7b661da4100c90da4bc36e61da41005ecc97b6ea564100c8fb6ea164100c87b6e9d64100bffb6e1d6410048cbf7b6e9964100baca8ffb65964100b88be7b6e59641009c772e59641005abb6a59641005a7aea5964100bc7b6e1964100bbfb6ea124100bb7b6e9d24100aec9cffb659241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ccb10f58ac100cc150f58ac10129f2e754ac100cbea1ed8ac100cb4dfea56d8ac100cae9d6d8ac100ca6a12d8ac100c9e9d2d8ac100c96952d8ac100c8e152d8ac100c86a0ed8ac100bfe9ced8ac100bf694ed8ac100bee90ed8ac100be610ed8ac1007b696e60a81007ae8ee60a81006e6a2e5ca81006de96e5ca81006d616e5ca81006ce92e5ca81006c68ee5ca81006be0ee5ca81006b50ee5ca8100bb29ee58a8100baa1ee58a8100ba296e58a8100b9a16e58a8100b91d6e58a8100b8a92e58a8100b8212e58a8100af952e58a8100af28ee58a8100aea0ee58a8100ae1cee58a8100ad94ee58a8100ad10ee58a8100ad552e18a8100ace8ee18a8100aae15298ac100aa5d5298ac100a9e14e98ac100a95d4e98ac100a8e10e98ac1012994ea60a81004fe16a5ca81004f612a5ca81004ed52a5ca81004e60ea5ca81004dd4ea5ca81004d50ea5ca81009da1ea58a81009d20ea58a81009c9cea58a81009c14ea58a81009b90ea58a81009c54e9d8a81009a92861d658ac1009a11fe1d258ac10099a15258ac100991d5258ac1009891e61ce58ac10098214e58ac1008f9d4e58ac1008f210e58ac1008e9d0e58ac1008e150e58ac1011b61d254ac1011ae1d650ac1011a61e594a810119e1e590a81008c550e18ac1008c550dd8ac1010cd0dd94a81007a6a1ed86c10079e9ced86c1 0x10119f29358ec10119721358ec10118f15358ec100ce56ef2f660e8100cdf2b660e8100cd717660e8100ccf13660e81010f2a1ed8ec1010eaa16d8ec1010e2a12d8ec1010da9d2d8ec1010d2952d8ec1010ca152d8ec1010c1d52d8ec100c9696e60e8100c8dd6e60e8100bc6a2e5ce8100bbe96e5ce8100bb692e5ce8100bae12e5ce81010a6a2e58e810109e9ee58e81010961ee58e810108e96e58e810108616e58e8100ffe92e58e8100fea15298ec100fe1d5298ec100ade16a5ce8100ad612a5ce8100fd61ea58e8100fce16a58e8100fc5d6a58e8100fbe12a58e8100fb5d2a58e8100fad52a58e8100fa58861d658ec100f9d7fe1d258ec100f95d5258ec1017ee1e594e81017e61e590e81016d76eb98ac1015f16cf6e798ac1016c76e398ac1016bf6df98ac1014d765f98ac1016af6d798ac1014c765798ac10169f6d398ac1014b765398ac10168f6cf98ac1014a764f98ac1015ff6eb94ac1016fe61f94ac1015ef6cf94ac100de93cf2e758ac100de13c72e358ac100ddb2a358ac100dd13b72df58ac100dcb29f58ac100dc321f58ac100dbaa1f58ac100db13972d758ac100dab29758ac100da321758ac100d9b21358ac100d931d358ac100d8a15358ac100d81d5358ac100cfb28f58ac100cf320f58ac100ceaa0f58ac100ce31cf58ac100cdb14f58ac100cd294f58ac1) (cond (Nat.blt j 7) 0x1ca5d64b04295086015bc017bf6ebfa6c101ddfb6fe62c1011b72ff66281011af2bf6628101dc76ebb62c101dbf6eba62c101cdb6e7f9ac101d9f65ff9ac101d9b61ff9ac101d92a1ee5ac101cd765bf96c101bafb67d96c101e8e61fd96c101cff6eba56c101cf76eb996c101c91cef6e7996c1016bb6a7996c101cdf6e3996c101cd76df996c101aef65f996c101dce61f996c101aa72e7596c101a9f2e3596c10108da972f661681010872b66168101a872f61d68100fbea2e5d681015e6a6e5968101bc765bf92c101d8661fd92c101bb765bd52c101bef6eb992c101b89be76e7992c1015b36a7992c101bd76e3992c101bcf6df992c1019e765f992c101cc661f992c101bb76d7992c1019cf657992c101ac9ba76e7952c101b9f6df952c1019b765f952c101acd9af65b952c1018ef2e7592c1018e72e3592c1018df2df592c1018d72d7592c1018cf2e7552c100ebf2b66128100eb71f66128100eaf17661281018af2f65528100ea696e6128100ddea2e5d28100dd696e5d28100dce16e5d281013f6a6e5928100db616a5d28101b961d6592c101b8e1e595281019a19ff6e798ec1019f76df98ec1019ef6d398ec101aee61f90ec1011dd7c72e758ec1011d72a758ec1011cf2a358ec1011c57af2df58ec1011bf29f58ec1011b721f58ec1011af29758ec1011a721758ec1 (cond (Nat.blt j 8) 0x11c3f162b4a3b952a04191285a58b8c05226297a4672243f2a0e01060b49a5db4fcc1e0abdb8d9ccf19ccc3f28c601376336a3b921a056bd4bd2851e56fe8ee08681a3b652a04ab41c98f5e3d440af40623ed87549059ac27371e30712029006244fa0712a80fcb628059bddec8846b54a43f2a06010fca87806a2e48681a87b65b051dd6dc06647762be061e1a070d87e65b040361d5417fe23a73e3e43ba6726642be34c00d654504019509c1ca8d65b058bc2a1486010a7521804ab403614941ca7d65b043f214e015e60fca71804aa7b821a049e004e77b56392b300ca83604036d90c16351ad7002d950010fcb548049fc800dcb81043f6e0e0100fcb8404ce03f20c6014ef83b521a060e594a815fd012f12d1cf8a9818600fca21805216b6ef1a30098327059b92b890fcb878049a44847105e47ac3f290601568a4b821a050c4063673872824498eb29ee10e8141bdc3f2dce0153c016e8036e1dc14a6666734d87e64b0439520fcb74804599bc0e8292e1ce817210fca43804edb2b59528100d65250404ab0fcb988058a8182c839642a053a43b57d5aa429d50a014fca7b965a04047ecad642a072a3592c10ee5ec0a84318042dd08601ed87429042a1d0e013a8437521a056fc05a513a6e60a87548042a1d4e0100c875404e854dd90a810c854380403590941ed8542907617992c1 0x403f6e9812818a72e30a206b7e77b707b0fda8380403728c417a90fda318043fb68e0146900eda850403f28d013eb3ab0747a16255a5c3d872a053b91d01dc3a4c905b02982d43f2e0e010660aa4f13330a6019e5ba1bf1c99cd1fd1b895060ad59802e1d48100b8754042e1d4a010b8754806a2e1d6810b87538043f2dd6012217ab43b0bda5b873a05ef1ec83f294e0146f167cad875a042e150e014395ff5ab4330a853180402e14c814f30ec531760b043f2d4e010ec2ff1afa3b521a042d5086010ca310805aa32b614e810ea014f99942d4bb1ad1f81ab9ac1af01f41f81fc3f21d6012f51f77a12c1983f2a0a01703f2a120106546906637323b22d1b55eb57b4bf7af4b7739642a058810caa2dc86810e2a87b64b04bb05f803f2dd01a8b942a043f1d0e014b52f9087421804052b1e70a8721805db8ea8dd17892b8053152f6380a87b36a16a3060f49e5df508d876d44541fa83fb60e0106f07000d9832041c0e9c1996fd4fcbbc1cc29049c1860ee54a810614ac014b58d1ebd9f5435da42906f5d85ab59fc91f52f7cad873a041cc18b03fc07276e2361e45bc56c00ca7240418c3f29d2014a40a20631fe0b32ba7a01700a706b0fcb84804cee9ee50a810fc84380529cba42a108601014958b1e9d9d4c14183126d7713f707c6e767773718deccee8f61ca815b453442447e079)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x11872007276fd76e76600fdca104cf418615357677b507d060941f828418214828b61fa56c1d87ed5b0448456dcbc5a001d48401c87d65b04321c860101bd82065b5116434072e728006532505fac70675f75ef5af5b70a9653805f91ee1e99cea54a8132f63f00a872204182e0087434061e995281016dd0f43ad7d5a9ccd55a4182b0e9739652a04f8032e5ce0101badfd1cf1cd04790e97c93904e72a7596c10850e17231af01ba5cc8d0ec7f209c4385f04e21370f4670061a12a819dd818f95803d83e0b302e4f0018ed329060b52cdcc4c0eb27521ebdd8c19978c5e46ac036ea1415a636a0c2a54860163b1406b26fe6f64be0a86528045fd7cc5bc32e1860101bb1b88673d5bf0639cc8c18274ad72b0e526f00a853005ea068818604a27dce0025948016f512e0ed0ef00fca74043f29ce010ae1003b24720fdba88055dc06aa5a200a97420418e8064cc02594541062f8be9ff929002a1d5410ba85380402a14c8100a853404384d00a87320402a1d08177a060893b88c92883f1cc60100a8430071f614e817791c02ea0dc10fdba380439c4fc6cc5c58957dc8d79950ca410cb85380793ee8e81784d86a91c129886ec0018af2eb7ef47574a853a05fe1ec8036e8cc13f70fdba78056fa9ee552812234a14790a85438051a84a41d5086016e5015f1a8dbb1bb9cf018207fe73e0f3 0x4b99ea83980061ccca40294c841060f019e4061a80254c941cad952a05377e072060f0c1cb29ac99b02a418b8060f9299ca83f6e1e01143f6e92010bd36e34d982f818ae061f95914b06f44c549b61f952c10a7421805e9805ff3e107c01ee82921ea54e81621061ec182300a732304009be598d7a47d449001783a2061c0187833406f00bec02ea54416340b307e0c2660176061b8cc8e801b41876008d47c5bd4481794072653063e0cb961804ce72e7f96c1061c1d993fb61f94ac112201ccc19aa06e1a106a0018b973259e8c1937373061dd3f42c1decfd4196712c060e550767ad1352bf0727f9228f654a8100ed9550450819a706b17e06701d89da1c06200dba300500a000db83404ec97b01a401f11ef12307f01cd4193036c061c13d9dd0e06f12e2b806b7f23ee12506c09d916887b9ac81f94d8073472a773341b84b41ac5e04d59fc025949c1064b8da8186e4f42b60690ba3e07f03b400a832004fac488c7792b34e90a677f13513413706a06b0f800a973005ce94868107407e064f81d4a941875077d85e42b0441e807807f474a7b953a041fd8ed4e590a814f61a507f1a84e81a71a97640019273630619d3b40399514107507d4e6098e09f93f01f9d88052b46500dba32041d19886a8695d81ce85c07f807286fe7673e10f809dbccfc18635377690f410512525f73316c) (cond (Nat.blt j 12) 0x1a3b852a0456e41fc6402e60c012079c02d9494100b65350429807bf52e6e6a3b872a0465b72b122c01f9c3f9cc80399494106b7b90ca8738072e3f9ac14032e1ce016a601eec4c8b12b06594fe418fd579c87e65b046f9a063894993c28edd4a810ab73d6ed2a162d62b0fdb738072bf6de810be06a5af00b6425045063b95f002e1cc810fd873804036e1cc11402740f41290fdba580419b33ef063cd5e69ee14e8127600fdb84041a72bf6e2810fd8748043f61c60187b954a0432a14e013ea87b521a06a16d92c1063d15e03cafdb5a04a3f97a100329486010ca54380528021508601617e4a9e96e50a810098c03294d81cafdb3a045ab2bf99681564778062d818b4066f8fe0cb0df81e0bf96a1c894ca582c10fdb71804329c420171b320a040065ecedc18bb5617bf065067cd0062846d4186b13100ed85504700ed651048e48dc5ec3b82e458b2b61ca81a87b95b054eddb45d418ad17d32337506f12620589be54c6582c10ec33e0743108056bc3b14d47d0800192f77976f7b878187a3303b0062d090619019ec1ae7e0065d14e94c16a03b5ee803a595c11c2bc199b8de8c6f01d85ec1df2b594e8117c077653e42b04329c860100ca734044e82b82e1f945b4eb4ba4bdc5d418b906a0be061fc5d83994bc20e46ad0a41f06e17ab7a50bf1bb1f526900ea818ae4a80666a0067 (cond (Nat.blt j 13) 0x429028c2b11ec1823014a8196242872c46c069d1cf11b81a783a27ac060f84945e458018666dde868828de882880060b9c9dafcacc18a9061fc02a1d44187a965a050ddc8402594941064f818e673a652a0406e6460065917805f42a8b6ba5ba06398b8830639018b25b816643c064f01a2d065b90d17b8187a2b013976e7306fc6be064d032a10e010caac06fc6e022a063d0183601b8c182676543d06585add6dc18e32bf0688579c02a5cc8176c5b4068cc18f6062b8021cc801983e42b0660f94ac100a8712045945bc4cd8e0ca019660ef0a96548045a85c96ec5cc1837060c499cbd407f70a0067e90d8193a5e0061d13805cc183e061b05a01a05bc4e9e30e997e93e8fe01a7a064c8192c77c72c6fc0ab3bc43c43e166372069901a6800b643504182d141a41a81b81c040ca87480432a1c60143537123b633065845981833767201c05bc1bddbc03f46f84f6064b90e01a60060a9de01a01a50d0dc18c819600f11657661c1bc2a41b9db807ef067d50c419355bb0643f36f74f5064b50dc03594d412e2068f818286bc00db8570432e1c6010cb8748058b50bcdadd84193b0ec1600a4a7b543a05da007ea42b064bd6ac19255b31418f53ab1b80a1088e018231f91f7003d818e00aeca7fe6b0761f98ac17e401ab5fa5fa002a5cd81063d1d9019205ae5605344f46ec2402614841 0x13ff0669cbbcb1f0832960b04b8890688dcf832e1d6011f92bb0b70fdb7580419ba061b19b8039909411ea37b0cba18c4ade96dd0a811ff0ec012bc01d0c941a5b874a05bcc3a8bc0d858bc00699018692eb4418b273a00a8754042a1d4a01009760305bb49c86cc19a33f3065ecb8c18b127f0fdb848043f6e16010ba57f1a76b9ca7d64b048ad3d091236260c87438047008432204150c820143f54a873a05291f883f295201cad975a04063b62d1b83b300187c6b436285b942a040730060e418a26c19eb2232720f6224585f89065d188870c02a1cd8107e065b498d6a4a99cfc9d40060e818392f023c73e0770780fd0019f9067dc03ad94c100ed653048e48fc1e8072a060cc7f47f81a38474065e17f97d0187c17c0ad17f1419681765a456e7ba73a6a82701fb2a1262260061b1aa8be21ee54a81001830060cd3385d86ac29019e30ee068d91c819765fc061e8187c3e263653643406ad8196e7b87687380e73e43ae47a47813b06a9003590d410711c2ab2bfb62812a51ff00a874004fee9ed95281065f032f20a66201a95f20e51aa3346a687b942a04012b17f061b069c6a17c00060b0182952f0659d0b5cc51c5c06b069e5d851cd73f13bb62f06abc381ec48d42988b58651b61ed9528167a065e02c8206188566a520011ac197742b7af2eda7b952a042819f97ea9ed48681))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1069c01b5ea492883750618dcbcb5ed7e32f500b9832041dd7982f86087543805ab6a2e55281060b8df8025d484122c2ea2d95281063c03e05f407af062e418b61fb069a819de8c1c97842e50a5a9c32a1d6011f936e060f03f6e0a0100b982205c9832a086015e37271bc7e922c06f00b985204025d50417f5a8b952a05c9821d48601083f0cc09c051d9d44a0ea40759642a0616590a813a62b7001a712bf4ea2d90a810848c4944a818ea7223b026d010fd1c616dd0e810c85218043f2a160106b26b5a206080329d0e010f10018a206b063b1dd1d32018192a159b001d4c841066f5ba419e34337f34a54370fca758043d1ee0329506010f64e946f3f176d071067c59bd13e12e50019c18e877000a87520419252fb068d07f0673932f1b87617b1060d5efddadba429d90a013819a03284e8061e8cc83067b98e81966bad974a04e859b418bd2f613c63f01d4e0064c2eb65d6810018790638909819ae06176a2f72f64818e4063e07b04dc3b034a05ea4a45e8066e8ac819e4066915901a2b7666780fd2671f5370060a9ed8e6642f92f32342fbc87d64b04bd007701ea063801a2f42206699fd9f7682f51f57fe182d832e60e0146d4374352afcb9fe6b04706680197c762061c96902e13c9391399ba1b903f6cc60127031b720a048b40069b5a062edd8cc7f935be5ea41a630e5130 0x41abb066841be506e9c98c01d9480126937206faa12594e810a97528041a6406a8323594e813dccc1925061e765ff96c13c021d5101087541805d2594681469087410807f9504241001b247f25d8c059c1a3a0693be064a16a818320098653041861062c5bcc1973065d5bad24a727300753200507a01e400d9530043fb54e01064e8d23423b00e652004b21fe419e5066d402a60c01538362069c81a36726c8d973a042a5d0e0157643e0a9721804039509417b2067ebf9950241003fae8e01243a0c8c19ff4bf062dc1a29318650a048c0adc01839c70018fe0c4ec580c8051800639402a1d4c106dc81b7000b6515044f4bf6e9f996c10feba880407bc063e9af93481960065b019740679819ba065f3236e9e810feba7804036e9c8100a972204029cc8410f623d6a90c8731804036a1d4100ba96104187a7fa00dba8604dfdd8488036e1ce01063a07d44c2e8f98ac13afc5dba3a042e01a2876066c1e40c8753806e9798ac16a8c7dba5a0431d4860101dfcdadee4dd41961064fc1abb4f97a70688419a967d0018f0064b82ac18432a18a01381ab909df5e953dc19a7067fd9ec07ba069d41c9eb8e3c1f81f4d23b22637a4a8061a1fa019fe734406068c81a2e4b24ac4e00ca8548049fc7d12a4eec1a236ad52584b753a043496e018380ca7548044ac0063d9cd0e88f01ed418be221) (cond (Nat.blt j 17) 0x106b803294c6016ed538721a041828001879066d5a9c18a36b71ee06b841af506bcd5ed59d6b569c3cc4b8025cc9413713f1060987fc5901824548721a04dc92dc3fc4c4dd15fd494182906c85e84dda96dd0e816acb74e62b044af2bfade810018730ea43f066a41bef062cc19336b11e80e9067dc1a2b7403ae9cc100eba7504187dba7e62b0403b69dc1b73e62b041a66068d81a2c0a306ec81ba80721ec0b1181aea06ba01ae653e5b8ba5e63b042f9cca582c106a882f1468c82817b90c851080400668818690e0435065fc18a91be07e06eb41b479cfc018b9064a42fc19ed76d4801d4c9410f406f83a752a06129d4e817f646c06ac01aec00c8434048e41ef236e8e814b236dce81c8d654a072365d28133a56eba54e81743952b044af6ffa5e8100fe95507235d0e81d75e64b0528419a5d74e52b0421d50a013ea066e4006db01971060e02bc2b803b6e801423065b418a700976430418f612a066e9fdb5d798ac1380214c841069f83a3235d4e81c8dba5a05ce0fac03ae94c1bae975a042a5d520134fa83ec03b695c1973e62b07217592c14745780a97428041ab17ed7631e5c8d543a0755398ac1001b3c060a03f189802a0c8c16ef0775b37b5068fe0e9c86810c831080450a97538072365d6812f20c85318040727752960b04029d4c0131a520a0419fe0710019657fd074 (cond (Nat.blt j 18) 0x1062dc0068a01a2d068804dd2f01aa863a06d981ae27ba06cd0cc42a594a0122dfe6532904300964250419e34a0062d42d45cc2cc0068901c621334b806a918d81abe7b606cc003214d0106d841aad6390a106dac2e590e0187a964a0616a5928100e64350430bf0a17e77eb0af0a60a7d74e62b042a0efc1a600018bf4e55270b10b57f7062842d89e42dc00698018e8123135065f8192e063f92a819f40ed06c0fa0feba5804485badfe4195bf5e27008008195cb97b81b200600019f74ef7e11206f9068f41c306670619c58c42ab7f2b65ce812ceccc9c9846988e04dc9bd3e92e0599d6e50a8164186b0662733b17b95bd13a13906cfdf94006fa818b8070b41864160061993b1ef98faa16e4ac10fc6f522c06bfd9bc39c600d9730057a0035d4c013e7203a096a308584e982d8ea0e001af813106880beaa2d94a812ff06694e983c00067b81af60709c183e13a4e63ab2ff23917e23012f2674f24b013ea3b942a05b8c18633c9adec44c43a8b753a05074ea16d04c41b367bc001c24060ec4dc183d3e10ca83180490c0062b418af6eb22206bd41965008731004700b973004be43fadce0100cb955044d018391350aa24c61482810db753804de98c4400bcdcc6582c1122378131a3b721a05ad99a8329d4e010cb753804fb75e62b04000a85310402a14cc100ca83404032a1501 0x106cf01834181bb04f120892e1f98ac12aaba7e64b04695084cbd4e9d0a815792ed06aac1b35a5b842a040c5d873a058b92d12f07f804e84ea53a872a047f01b30ba5e64b052c4ba0fe80060c0c1a51a40f83eb4ddb08c01b7c06bc018285e413f10dd018604a442f62c063e01bae061a138579801950d411670a75438045bc0060941c6b246886843d4fa01abf00eba85041aec2a853216db87e65b051a4029d510146e4b3177441a78dbfe98a041ba7290e9d4a8106ca0abae654a04182f06a952e0bf81821001a625ba7fe0719036a1ce0117a1790ed3e0201bb306b945c0b87b965a052b82e5952010b9652804a851992ac9f81a7006a814a1180be72ffa628121fefa5fd96c106df92c5fd0182806c82eba5d281001a3f27b06fb41a7e06af88d4cb419f2dca965904193b063842a590a01a7b964a04fe818e526c2f2c4d873a04182606de12ac1832001a3513c7f916e069ec1c2500ba7610591634e87a206bb81abe06ad04e81b5f999a999bae9d9241eba7609041be706cf81b7a06dc00321cd010b17a1db7fe6b043fad4e010689c1c28108a44c44c019e7065dc1a3d125060ac1b230b600d5425044a51c87d54b05594fb85062ec0068b01be7068c41a2413b4e006ad99881b7406b99ef81b381403a594c12260678c197300e6527041826070dc1afe0b10f612535588fac2e590a01))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1181a87bd1a5ca04992d51bd1cc006ae0a1bb1e47bd0a92a106fb418a10a8731804bf41b20072f018781c1a3e066f8506f89fc1f98192c064a91fc18b05252fc4e257c4ae064b939138d39a14a582c13f9317520a072bfae28146e0734b02fc73d001ab3061d19d1284da93c1484be13895e12e93801c65064ab2b6e0e8147e0031b41bd7b60a227a06f98187a06be81822060803fae0e0106eec1c6067147e07c4ed4b72f5002806ec18781ed081cc1a55880061dc1fc1cc7b07ac4fd0c81b2906c1ba06cb54b02069942881a3f0698c1907901bed06f061b4187b068f41b75166001f94a899c99818760721eb1ea13e4311b91257b227606f881b2c06cd819344b9d85e62b04877b062acc6c03ae95410a26ee26106e801b7234193447f3c306fa9400c54360418795f701dd0185ff8d8c1aa4068c07814e9c8681063dc1ba70c5310804c69c8281001ce806fd81bec26766ac4d853a041b39983e62b043faeba6168106f8c186d001afc7c8e88ec19284adb85e62b053f41946f86f44c50901ae906bfc187f4333db8c8d802a1d101064a11cee1398ac1d84e62b0472b743a872a041b65ba4e62b04329086015e3cadb84a0418680659b17610e8122d06edc1b3f400570c5d874a0432d50e010c5421806d5398ac1001c6d4f05c6c06bc48cfd81aed404901abb06bc4021d0c014eb 0x41fc006bf03983d08ac1b6006dd81ba00ad0e7070d81c3e062c818b406ef81be0a5b964a04183f119cc33b607d062e72b61d2810019a706ac559c2ed5981b3b015c129418f2373001af706bf08988c01c7706cec1b710f3101ab55f15f5075b41b2d06cd4906fac2a01a3f070c55942e818ad0669c1bb94ff060d418e93714a4001cb106bec18ba0e2337072a47f5fd8ae81c2606ce81b70074d0a00e964304025909c106acb72a59241068958ac03990dc100e642704183d00e543305c06ee01c7b068e14f82cc19a04f806388247d0a136a070a8182e062981bb20361f90ac1068992c41978001af7074ac7d1fb42e4ac41bfd062c41b31687ac3fae92010f240a855906cccb02069b818380eb060d9bc980ee06fc81c32071dd2d56063994c01a78066d16c11e95849f00073841ae65632a027f2af06fec18af2a1065b53c8a06fc5a9d2d0df54dd5a09e4a905071dae0f98ac1694b9453f066c94c01c3000ca4340418e3279cad854a040072f49ec9f09f419694ee53f0feb82805219ff0a9c19363a14a90629002e1c84153a7312a5cadb73a041c301396b20feb758040072e01abd27853b26053a2763237a07f67ec730064c819304a5062e14fc9c17903d01936109ecdf418a05370c3fae160124a841c2d27e72127f2a0001c6b06c2f552627246d07098cec18ba008e80329d501) (cond (Nat.blt j 22) 0x10659419e987b543a05a9018c6ba7e63b045ec9ec18652bc5737b16ed072d53b6d4f98ac10085423072bfad6813eb001c6727a00ba87004a88197e71a320a04321c4201001dabb87e63b0403ae11c10a237ab43e62b05c60c8281c7db43a04fb1ef002e908c1a7b421a061e90868126e06eeeea398ac1001a2506ecd99402ea50c1077808f01d79071d01dea0669819b600874240402610981843942b061ea50a8132e52b6b806ed0706f8099c1ba0ba8e64b041ce82bb75a843a06ea3996c1301d3b071ed6e819214a7001b3a067f15076e01ba0071c9ba10fc193006df81c706e63eb06eb09cc9c81c6cc7dba3a049a018737390628c18e906f9c1bbb0feb878041c3e06eb91e9dc0ad9db1d6a5928107389ccea2e59281074fc1ca0074d81c76071981920063f0fac18a60628b2b610e814ebc7db53a071f6e0e813c5522067841b6d06baf617d92c1a8b965a043cc2a150a0106dc8006cbc1af70728418750aed84e52b0432e10e0106c94dbf6ff9968100ba861051881d7f65a521a040219454100a8656042a1952012f8001b2623f06da81baa063a88b418260f20e62ea070d9106bf96d08d41874061c84fc1c81cb140b06ac96e003f6e14100fda85041ceb235c4db83a041cf1060fe1ee59281071903cd3942a1d06010a874280418b806bd01924066903f690e01a4db72a072b6dd281 (cond (Nat.blt j 23) 0x107f1725b6068fc006ecc1bae2e7074b81bf206fd01c200a9078b01ce6073901ce073c73a4b343f086a81b6c06b81b99aa01e242bd063a1eb81bee06f90193e070c01dc1ca207090cb1f881d3906bd81dae073b81f85c41974068f93e96d529400a8078ac1bf307395ced2c81bff2e62e5072fc1d41bf107406cbd8ec1ba51c1cf7073cdfadd84321d0601081c3a2b5066f8af80069b5fa41de9078a4a941de2067e41ce17370738c1de05ddcc380ac55d8187b3b47330f3072ec180cd836e1d201417320a05fcc329042015e6001ba406e841bf706fe42881cb92e006e63506dfc1e2506fb41cbf7354ac065f4cd5aa41981beb072f5ccd0e01b2906aa4197b3e706535ff4e66707795fa4ed1facdccebcafc1bc1c2b061c4c3c90676ed065c48074c83fb61e010e606f3fa370581974067e123b72ac6b4061da1f6d4e81157d96acdc95d13f0c8210a582c1062829d6d92c10754208040076fcd2a71a737f2e857f061ddef5be41ce14f938f40fe8006de81a6206fc01bf207b072c81c24061a8031d0d816e5065a71f610e812b72b6c7dba4a041dfb06f8c1cb572b4a2007432105c06362a06dd0197232a67e6c1be0072c9ca10b41afe069f819703bc682a5086017f1c7d943a050ca582c1639076dc9cc1db00679def4d9418403b610c10f75670b84218057a1acd9f4b84194b0603eb361 0x431d08601066fc19b13ad001ab432b32a2fc4c1941dab06fa81cb2070e0be87066d8bfc19a606de01aa653aa73e62b0403aa1d4100eba86043ae1ce013ef06c916a4df1bc0ef81a6273a421a04b22b071bc1c675651757f7765181d39321063c419f728588006f98c94c90bd8d070c8bd01c6e7c1da506f901e2a070f81c66074901cfe641b6e06bf81aee060c0182e3b81ee3f900e653505bbdaadab5487a952a042b41a3c068f895621727f4762c75d64b07176e9281074d0321d460100c75360418ea75a421a0717690e81da4e62b0402fb2faa8dba7a04bc4bac3fb69e0107098ba01c62071b93075e41bb8070c8193a0c8754804197b7fb2f6073fcbd418e1062e71f694e8187a543a0769798ac187a521a05d29486810db871804e42d7f70669c1d23001a7a6ba07290b8c1def068981c3a181db6071993e81de12f12f02e22c1d7106ec01bfc070a81c2e52133600da87005fd5cc5fcdcbd2074841cf706684197d6948c4d90f98d835a652f2fa271066971f550e81001a2906fdd5d0298bfd6ec0069d81bb4073981cec070d802a5d481076c41c614f5076f0bb0bac036e9d01141d6b06ea81c242e17b206589fa9f98036e1c010709c1cfb073c4c065ec1977513f44c048437f50669c1f3f990ca4157f62f068f81b680a01720a106fc8006ed06ac1b6d6e7078941bef0728c1af7))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1060941d6b064f41b612bc3e50a2077a01c27071cc1cb33e33e46a76a86a906ac4025d49416a93a44a83ed6ab3bc17e7207386ae067d0b986981ab2075c1abc1a28067b96940070b54c81eab209281d3906ad41be507ab41a630a0077981c25366365071c4cf07c01979066fd1b41ce76e11d6ac3fb692010feda58054a0036e908100dba52041973060bc182b074bc1d6f075957c803294d011726fa076d419ee06d818a96f99fc00709d4b01ea7068f41ea500c872204031cc94100c8736041d30333066d81cbe6b81e406ab01bbc0f4077076f41bfc1e7464381e62076881af4071f81ca85a312e22312922606ec18999a0ee59f19f59f84959e40321d10106a94de41aa70c84218045c86848061c06066a81cb2060901960074f836948601dae985a0614e5cac1066fcb805dd5d96c0310c4201068f8006ff4cb19f869448c1837765072fc1d69843972b0419b21a0074d8006fecca81c3f071d4367c1a3060d71765d2810759819e60152a1ca81066e81ca83b7064d91c8006ae4cc0cbc1c3d0738cbfcc84c898093f01a230699c1b7d001ab832f32e3205c1ca4538072d8fdc1c3c2fe071e01a41daf06fb81c68071e8b066e86066a94f8c8c706aa81b7c06bf01b2c214956c494363a46b66f83e03e6069a01a6a4ec6c5065c18066c8ba4cb4cb018f8063c313694e81c7da54a041d36 0x13ae3ad0739c1cef6ef0af3c2dcea48076cc1daf85a943a071769ce81065cc1da506ad432150601067a8187a1fa076f82ac19760fa517320a071f690e812e90ae85a421a040078073a01cf23e8067a8196e32fc4da73a054dd08681076b819640699b1769d2816e71f30678c0079801d01cae073915bc1941ee806bc81981bfe067075d9e06fb10801aba0668019f4074901976201b3600ba871059a4032a1c413b206cc0321d4a0100c8752040329d58106acf176e0e8106b992f81d7e065b019e6074980078e55a01ee179f060075bd706f941ab3065e433f906dd41ee3069e42d81dfc070ecdf0dec1ca7072f45541d25073cc7d90801d7d076bcdd803150d011f2065d9ea858c1801d68068b01ae606112e1e1001dee62600db83204056407afc1a754a00b2077e01c37079f5eec1d67062e41ebd4c1be106abcaa89b03fb5ce01070c01b7065a6c1d6a06b981bf6068068f8ddcdd81ca2073881e60078f819fa7b61a700d7520041ae90758e152582c1065c14e7136e8e815b9075f46ec1cff065b42074bc4b01bfd661001e3006bf14fce06ef01aaa0ca972804fbc1ae106fc42b01db706ca41df2070c41c7d22cca8d54b072a7552c11c2f5898369086011b80097427076ba61281cad974a0612594a816fa472001ab5071cc321d0a017aa001e25070a81af153407ab4306ec41a7f27a) (cond (Nat.blt j 27) 0x1002f01cf607ac81a6e060a81a726ba62a6bc06c9958d9fc0077ac1a6f07af1ca98f94ac26a006612e22640007a90026180c106cac1b2353a842a054ac1d70002dc18ab101de31b2069c400729c70630b6073c043f30da875805bf18a9ca01aa106ef42006d018a8069b81de0001ca7072903f01e62072841801d7106fc41a7d4e96f2101cff071fc2cc18f1073b41cfb07aa41a6506395ac41de96f76b3da7e65b041a6e06ee94e43c81a7e1234f17254366f97aa4e94fd675069b0ad13fc1afc076e8361486015230f252e36101d0b00f9078fc1c7e073a81cec074a9e065d81934068d90067881d60074c1106eb01bbc070a12069e81a7c4e64347667687a847b67306be018f806be8f06989ff8ea57f8a066809069a819a63b3276681de806898600975400550a582c1069c81a704ff43e064d81a6283a521a04c5d08281360009c8d954a050e83210c6016f5002a073a100ba7550545419b906ffc70f0078d81c75064ac8068b41bb3069cd0addfd9a81af17f55f5065dc18b9076f4197f06e8c1a714bd73d47206bbdcfc196d0749c1ce3073bc1db5076bd4ec3843813fc38a129486810c1de60779018ba060c83c4321042010f3003fc1a6813a87a954a0403c2890066d01bfa00a8723043a81e30071bc19250feda88041a2606eb01a6c42477866306ba9deb69f98ac1065941cf5 (cond (Nat.blt j 28) 0x1068671670067cdbfd2fd5d1bde1f550e81cafed5a04ec4006fa01ea30fed85804036e14810fed8480403661081074d90e5299da91c1d8d2fd2c9b851b5d9c5bd2ac1ab00a74208040073ac58c1ea9073a029c1ae647e7f276d2c4c43981ac1ce6074d1494907bec1aae06ae854370a8751805da19f1d8001d484415686428daf4cd89b697610e81001ce713f07a941ce40a306b891e9fb81db4070d01ae052c7ac735067075881ce20f6074c018642a36f657d4e16b906cf81b606d99198c36150e014b157206c84e94329cc601a7d543a04073da5d874a0441f014007af01844e41e7f072f81f41f21064d01eff074a81d60201c6847c06cd0b73b4ef0ea87480401d50c8106ac0196a38021d51410ea4f81ec0a20c54318041832431760b041da323653a821a040681d81cb50e9132079e01cb7067e419fb0da7218076bae1e81079a13c91001cb712f079d41cb4073076901c2406ac13f1df02e550e01724072c43941cff06c8c306d841b6b06cb41d41c794b0009542504183256b7276e4001cb407b901aa3070076841c2106ab5c894072bc4b01e72072c41cfd074ac1d33383aa10e014b600eda8705af53b18b8b06fa41aad4657b9199914c426a623613a23b077a47069ec7f0007b841aa000a8434041de50bf128079b81cad074bc1b29180250c941077ba9ee50e81263077a41a77 0x1079b939c1922062a81dba00dba40041a37063fc3f84a41e6512a06bbc00748c5ec1ee1074801d6c076881dac0bf07d8c19760a3281caa070a81afc771181fb0079d01e72079a818e006598ac14c5cb84062d01e3e06bb1394bcd4f41eb5503a13d45fc19e24e64f10a8540805399dfdd52582c1001d20076a430799c18e51c1ca7075a42801e6f0658d4b818ad078d52c02f01c2706be5db9cac5e84bc18ed075fc1e71062f45e01ebe073f5595f941cfb5b66f04fa4f206ddd4e9cb0bc09d41ae927d17d0c54108041b6677c07c90196006ba81e64001ef9073f85d81ebc073ec2e85070941af75637e376c072952e41f81f3e065c41cf912d0759c1da7067b4706bf40150c94106be81af077a076d01abe0f26785bd06b8069dddd4ac1ae606bb9ca10bc3c0a90272c5b34f706dd1de0495ca49a49a002be729077941b73a4b952a040101e82d81cf512917207ae01cf70758c1a39063f41a3b5b0078d72b6e1e8106b881eab22353300207817007ad81cf50b407ce0196b127436435075841de50719580f30f50c1c7f76b063fc88cad01e39578061d52f1dd81ae5001dc2cc4981c2e073068e01ea9177100073d90d10cd60f10f316e07ad01cf30b20778c1c6306bbd4edeec185d901d81d71073c41d3f06bc5de12a5ff4182b301ea817687d952a04036e1c8106dad3a41b6d101871)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x147747607f881be006ec0ee50e1d4a814aa0788c1df700dba82050cc50e7422079a003b69d4106facfad0cc1cf93e36f64e9001f2e06ff01d7e070982b01da04c18e8079c81c74073a0e950d01be4073d0406ef01bb406eb108c32a14a01071ed4431079960ea54a81077c81a645af4a206ee0006fe41d7d4018e5079bce885843bc1bff075ec1c23071c46a81ef0074bd1c11bd9b4025d49c13f50c026149c106e8d1fc1a61077bc1db506afc1ab9065841e614ab079cd0b4f99ec018a54e3060fc0075e8d063881e6c37f075e01dae00a9850041825076cd6b41927069841e63077d41a6906afc3c01e6d001d782c18e0066f81c6c073806941eeb074a91ad1a81d76076b1bd444e64e77aa06ef01ba2079881bb4073c01a687390f206988a889079d01b2c6a91c3060916b01a60077d0b941e6c4650ef2a42e2069981bfa061e88cc1e3800b8744044d81bb51fd1bb2b0001d2b075d89062f802a1cd01078fc1a650ef071a419bb6f206ee41ced072f41bb10ca8728041da41a107b9c1d26075c81da847d009854505ea84c92c5df9eb48b969c1bb1068edbf01def2ac2e02b10799c00749c1d72141c66066e1bbc1bb6073a81cba06eb81da2075c01dbc5a77fecadb85a051e81bf37a84bb4af7a0001d700c18b807988dd45f41ee3074881f6807aa01bfa076b819f42a2079d81e70 0x41832069f01cb07723b358ed4a6aec5d973a041eb7093b5fe10f00070f81d7a075dc1eb6077801c6830d06307ecc1bea4e606fb07bc1f35075d019ea077881d41a28077d9795fe54d5ff018b673b06fc18dc74b85f13e53e42f1069905c81c660c032150410ba17a201a7157900687176a1281742960b041a6e318420a040061b17b41b385f2001d73075c01eb7076e419ff076ec1b8192307ab41a211e807cb81d6d077bdcc0ecd6f9fc948c5e14b81877438721a05ccd5c81be8063898bc1b60377c5d743a04ba0b9cef01e355e8069b57a97bc0070d01d6d076d81c3edca75490402a5d5815c1fa706ef92e81be01e307ca41d68066f81eb207bfc1de2381db6069063f81ea84a94a807a801e7c00c84360519f236e92813f000ba541041b393f41c1821a8b743a041c7e7277e94fa525061b9cac1be062736f00b74230510fed758072bfb5e81066f43d01a254e0a85db4b057900076ac19f1076e45076b418018f5079fc1ca11ba07c801d3f4a047f0779cc85a721a043c432e146012cfccfd427207e0071dc1ea3065a40074fc6dc1efd074f01daa3eb076d803729c4147c47b203b893660778dc0769df813c539d3f01865061c5c92169d0e81c8db53a041bb5079fd4ee50a81001daf0768ce070ac1f7606eb52a46c81ef8074dc19ad076958063b41e77073b41f7d062ec02ea4cc1) (cond (Nat.blt j 32) 0x10a60728c1dfd0b00698c8a81f70076bc19ff07fb81c27070951d14841e71061acf8ddd81cb9070ad9c835b54fa064941877749652a057d8007bdc1881e46e11e0fc00071d81ef6077e028c1ca0078981c889c1f6d076b01e7c4f6073f0190194e073d0d62f0da54380402950d0106290fe41eee00985470440c282b095c070ac06dcc1e6b070c41832061953ec1c250738c1abd770073062cdee54814fc0067f81cf206ce818a6079a80071c41df307e071ecfd802a150c1077d029c193c07b981ce8074f08841f67076981fec064a81eb6068a139d3981eaa3e34745ee100365cd41061d419fb066851b01b37072060a01eb913853b00eda5504ec00071b5c077c4290193907b8c7f81f640768c1def56a06db41b73060b20e950a8106ff81eb64a243a3f506c7b243807d872b6dd68106bacecc1cbb062ad3e54dc0077e01c6a0768c1dec4ea6190a95438041ce7079bc1cef07ba41d81a31077e41947e81f60075fc1fe50648c1a93812fc1ded06e067d41bf70697af581a67241e610789c1b11f91901b39132465072f5fcc182456083a742a04307b9002150d01064063ec1b71001b2014025d514106d94c315420a041b6a0875318040071881de6079074b90fd181cc518400718c1c61381de3071acf401981fb606fb53a41de5078068ac1bef0087214047c41f37075d819ec072e01df8 (cond (Nat.blt j 33) 0x4010c40810f1001cb5078e41e7706af41f3b066a43b01e65066841f2b06adc031d0dc100c8743041e35069ec9901faa077a41a394a54be0087540054b04079e9ea8ff02a00214c80147d06edf135d4e81011aa129c868106ed05c9054c8281001cac07ce81e2e0b9072d88069d08f41fa3077881f2c5c1be40e906f881bb81d1f949818fc2513ff181ef606ba02079d01b6a001cab077901e2d0b8072d41a7307cad60e806edc1be347d06f854948f01fa2077846063ec1f391c840ff8507bd41aab17406dec1cef0e27ffc8fed7a052981ee4078b8197607c801eae4ae060c5fc91912ad1d90c5482c1c8d754a045a000729c8e01f7e076f41f27481bbf479078a41a6f0e406ecc2d01cb106ef548550f98ac1063d81f340feca880729f952c1241ebe3f707dc432e0c601181a2f0a0f54ac1aad0fed548040150c8c1078c41f4032a5d01078902dc196c07bd81a6a073e01d6c4f74f60704b646013f06ea81a304656a709b99bb59f81ce00a33b31690a4001db823007dd81db54f64f50788c18264fc43e0a2077fc5a19e028cf800071f81e220b5065a81ef422f07dd41db44274b606bd01b660719002e10c4107b9c1d7307a852cd28418a35fb001c7c07bf01dfe0a9072982834112d01b6806d906b41c62079f81e7407e075b81aec06b996e13fc02a108c1523077ec02108481001dfb 0x41e670fa066bc1f390a0fc197d0e453a53907aec1eab0e64f81ac0e70c1f6906ff53e82060e5cc01f2d4f9069bc19374fb4fc072b41ef50778c0079983e419ae07ce09cc1fb9077e01e64076e01d683e8074881ef406ec81b6e4fb07cb128019384a7064d0fa508c1873072b800a0941a354e7074940073801df9079881aa8079903dc19ac07cd94dd4d81ea20ed073a9506ba028a607d9819b41fd1c34b24eb081ea80e3068d01a2c06e906a41d2447572d071b81867481828001cbf077e01e610ec073a43d81e6f0798c19ab07cd41ae150c341aa707a841ae7182394e52c41f2d27007ed81df50a0ec197907c9419bd060e01c6b5670a2941f65066cc7f018b1067c41af3067841cff72c7b707cec186653c0b506f941827060952ad0001f2c0a2901e6207d9019b21fb079d81f68066d03d419aa07cd01a3c1018f2067c01af25384730ca8418041c39418320a043dc007d941a390a2841e3f07d8419af1f80f20669c1f310769c1ea3079e41a2706dfc1a21075dc1c694b9386a05fc3001df3078f81e7c3c1ae207d8019ae079c81f64066c0287e2220e71b007380bd819b8078f01ce406a883c41aa4076989ac1fb1077c168c1b2e06d901a66071a01cfa060c018616380608818b87bf071a81820181a384b80c1ea2079e0d068805f869d505d82c1001af4063b10ad4ca0c6582c1461))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x107abc1b690609c1aa3072941ca76e65a31e106ca48ad1d55ccde01c2f6b0a5d974a041c205ac06cb02072a01821064d9789fbc18af0b807db80078b84b01e790a2a5fd018b05b7001e3007a901e7812b067801f6a06bd8d241f3823c06cc85a4406af8a941feb078a95ad5a81eac07ad828ba0a2e028a207df81f7467b067a87e01b66060901aa0072881ca4c4d973a055fd1bc1b25795bc4b82f11f55b4007fc81ea2079d84a419be07da01af42c707cd8032a1dc12392a207fa01e270a1b55a159c1eb30a0f15b41b2310036d94c173257357c62c072803c81f701f4c4d653a05ffc98c18ed001fe80789c1e26073b8494032a1c01062fc1d2d066941eff079f41e71066e41f6306bbc0329cd8107cc08d09f41fe30788958d5881eae5f2061cd8dd085bad49419ea064f01f6c0709948d6881d57e769f952c10874208041dbc7a6429650a05c910e4007f881e21078801cfa073a01e6c0ff066d01ab223027907efc1dfe0a19019a2079a81e7807aa81a4390915ca97b803b59541061b98c8ff056e563f5ab067947941f67070853f8307be52fd480196708193d0749cfb018b9001ff84f606f065f8c95f941cf0060901c787e356e076e01ca2001fbf079a43f1c9d7af721d524106ab89d41fbb075a13f81822072b9f940079c41dfc077ec1fbd0738c9d01fba077e57a4fe18b8186a 0x10799860a1c81a818b700da75205df01c6977d5665e500cb965042dda0a3f81ce00d3db5950824152563a066b41dff060e01cf36fc001eb0163076909d028772e8076c01e26101cf46fb00282b2730641626df063f41d6b07b8c1eaf067dc1fa106da4c1f707e8f2369ce8107dd0907bb07f01faa07ab1b77a1c1b3c5b612c072e999819b65ad182ce9ed94a81543652b04369d0a016f65a700a7541041cb412b009b41b375b12b607ff01e3b6a30648c1cf3077f5698b846a93b40079801ee626c07aa04ec19f007de81b62147d81fa407af07c01f7c754601aee075f01df04a25a03a5070a818bd070f1af419386ab1296b77ff072c94e1d0a814aa06ce4ed96e47dc6846800074881f2a07bf032a5d601072b418770709d6a51fd5f81b335ad001eae137654063c81d6007a9019ec07dd8ac41ff7078d8f703101efa07ba94919f818fe2002ea54c1001e37079981da207ab81ea2135067a81f7406c81307d895d55d018a5076a948c183457e1dce457ba001e6531907ab41ea1134067a41f7306bfd6481f612ae07fd01e33079fddb4567bfe65439054868f594a8157b11edfb69d5241008544c123418eb075a41e7d07794aa81ff0078bd5c15bc18f71837347b51e31b06e80ca7528055d0de41ca6072e01c306b1120001ea7079ec4b819e307db41af940c07cec1d6f23f2a807fb81e2d) (cond (Nat.blt j 37) 0x1181d3e005075ac0101daa003076e40081e28001eed5e05bf2fa0a180ac46801e35077841a3507efc1ba74c1e29381bf518407edc1fb317906a8d49818149c1f2716c06fc4283e06ae48c81fab07f940294c8c1daea53a054e91e8291ea42940401e262c1eea17d068c81b30078c8ab8bdc283d079f01efe070d81bf007cf899019381fb46b4a336f466374382898a18e418fc3a5063e41d26074a018ab2aa061cc1be43f406bc908c5ecaa01fe62ad071f9fec5e40075954dc0079b032a58601001ff400dcb8504007fc80372e0c1001ff800dc973040079e96a4007a8002e18d01001e7166300286c62c001ee5079c09fc1ebb16e0688c1fad06dd4ba0282e079b428b3067c44e16b96b41eef070141f2f07bd44e95b0880307e841bff0709c4073941dab062f9ad5c9818e1779064d488588d9a888c19770739c1faf0618978c1ce906da52d56cf2369d681227016b16ac31381fe07b941eb916c068841fab06cdc1b81a81f7927d06dccb98282c079ad3c8c06e9c7fc1ce3724001c24062a81d78001e6c075941d3316a06c06727b07adc19ff07ea41b712e40a0a81e6907ad41ef507f841925075cd4225281fb30fec83804377406e635c87ed5b0418b807d8d7d41c6b529568066c41b000a0a81e69074c81d3007bc89e01eb4167067f01fa606db9122207ec01a41901922075c0b842827 (cond (Nat.blt j 38) 0x4006e681c61061c12801cb9067a400c756300307ed40101bc1d66005640321cc010055818b60046dbd000da00873270403c19c1a5d06406dec1c2b201a673b9141f710a1f01da74b9076d419e3101ca7073a41fb3476070cc1c630dea91c41cad3f6065c29721d28107da800650620670617c1c29181a650c1971075c41f273ad067a4030180199a0643c18453b607db81aea0a0881cb0070a01a640db8758042878076c4021d4901075b01b760a0d828306a7a4c873a041f7907dbc1c27061d9d8c020b24189d7d9070901b740660658028e6072901b240a0a01cae0860a0c81b26060eccfc1f76065b019360668818f007be802887dc0616419428e5064fc1b230a09c1cad007543004183d6a085b964a041ca50db853804183c065a01efe0678004c5758070d47881cb1341f25065ec197d062c81a2d0659c1c290cb431804194ce4ed828ed073e80141f790065d53b00055d43aa0044c1972006101b7d78032e0c8100307dd400cf070980087071ac03c628d21207fa01ab40a1a41f6207cb81f2006bb9ac81ae80a0801ff0071c01c6c07df01f7806ff045fa3e00729bd950ca41439cad954a04196e00f0ca341fe506ac41f3506b9c1ff3071ac1f773bb07cfc1aeb07ff41fe37428a3075c4286607bf5d6e59281072b84b1cbc021a0085c0206473007151cc01c44a70060c1a22006600 0x400832419ec0030ab066d40102841f620040610db87280400db060c000c28c2853b40081d3f001f89701fc1b428026bf066881dac3320022819aa002601adb940082873002074072f80081fe9002079071a000c44a500207ea00085001d018d00780750769024216313ff001cc1c41e4907ce41da30a2b019a30779403721c412ef067e80181c0806c073a4c973a0428620c43a2065f4ba29725d2812e907ddc007106f741cf4065c92ed8))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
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
