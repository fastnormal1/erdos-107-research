import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,true)],[(1146,true)],[(3567,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013b09532180401390c432180401370b432180401350a432180401330943218040131064321804012f05432180400fe09875080400a609865080400fa09874080400a209864080400f6098720804007e09862080400f209871080400ff0c321080400fd0b321080400fb09321080400f908321080400f705321080400f504321080401803fb718100400fedb604000000af0403fb6c81003ac03f72d41003a403f72c410039c03b72d410039403b72c410038c0372e9c1003840372e941002fc0372e8c1002f40372e5c1002f8032ea501002f0032ea401002dc0372e0c1001e8036ea081001e0036ea001001d8032ea101001d0032ea081001c802ea1d81001f402a61c01001b802ea188100400e8760040000000f041d80261d9010029402ea54810019402ea1481001c00261d5010018402ea108101400da742040480369d00101000ca7440403802e9d08100c00ba7400402802a1d0c1001800261d10101e009874204010029d914100000027c100a754504006900c654504006700c654104006500865450400630076541040000008f0402ea0d8100c0098736040280261cd0101a00654370406001950cc101200dcb23040000001f040261c90100e00732120403001cc840100a004321204020010c840100600321060401000c840810000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x1243bc0203e001c59c0188800148840141d402a1d4c10031bf0021f9007908b02ea1da01007888dc3661da01007808d43261da01006f88cc2e61da01006f08c42a61da01005c43fb71601005bc3fb6d601005b43fb65601008e832ea5601005a43fb61601007e032ea1601005943fb59601008c82ea59601007c82ea19601006a07f4261d9601004f43fb71201004ec3fb65201004e43fb61201007a032ea1201004d43fb5d201006e43fa9d201006dc3f29d201006d432e9d201006f82ea192010031b00031ad0021b7005c4798261d9201007d42ea55201006d42ea15201004883fb70e01004803fb6ce01003f83fb64e01007ac32ea4e01003e83fb60e01006a43eea0e010069c32ea0e01006942ea18e01004ec6c0261d8e01006fc2ea54e01005fc2ea14e01004d026194e01006e42ea50e0100698261d0e01004b826190e01003903fb60a01005cc32ea0a01005c42ea18a010049c5f0261d8a01005b42ea14a010048826194a01005a42ea10a01005d0261d0a01003f026190a01003ec5c0261d8601005b8261d4601003d826194601005a8261d0601003c82619060100598261cc601003b82618c60100588261c8601003a826188601005b42e8c8601005ac364c8601005a4324c86010059c260c8601005942d8c86010058c258c860100584314c8601004fc2d4c8601004f4294c8601 0x1d76532904017cb7653290403a4dcb4329040132fe74329040130ed7432904012edc7432904012ceb7432904012adb743290401a5f7643290401a3e7643290401a1d7643290403761687654329040370edcba1904036eedcb71904036cdcba71904036adcb8719040122fda8719040120eda8719040171e7643190403661387654319040360edcb21904033edcb72190400f6ea872190400f4da872190400e9fe74219040336edcba09040334edcb709040332dcba7090400eafea87090400e8eda87090400baedb750904032e120d7654090400fee7653090400b6eb743090403280fa7654309040322edcb2090400baea872090400b8da872090400adfe742090400b4a8732090400ee76532090400a6e7432090402f4edcb1090402f2dcba1090400a2ed741090402f20e476541090400e2765310904007ab7431090400f576431090402e6dcb210904007ea872109040139f7621090400b6765210904006ff74210904006de74210904006bd742109040069b7421090400e376421090401e80fedca80401e60fedc980401e40fedb980401e20feda980401e00fedc880401be0fedb880401bc0feda8804026b0feba880402690fdba880402670fcba880401b40fedc780401b20fedb780401b00fedb680401ae0fed86804023d0cba8680401aa0fed768040283e40245a00207d40282f80)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x194ba82a04047d64ba82a04047b93ba82a04026e873a72b0404a4649872a0404a2549872a0404a0539872a04047e439872a0404ae654872b0404ac27e654732b0404a7b9d321a040234743b21b04023c872a71b0404a4276654721b040274653721b0402a9643721b04047b270657321a04047947c546321a040228741b20b040224743b10b04022c872a20b04027d641730b040472264654720b040279643720b040260651720b040275641720b0402a9631720b0401f4431720b040238653710b04026d643710b040234657320a040232657210a040267647210a0401e8437210a04043a546320a0401f4434edcb989040432edcba79040430edcb87904042eedcba6904042cedcb64904042adcb964904042cedb654904042adca6549040428fe86549040426da865490404241f6fe765490404221f4ed765490404201f2eb765490403fe1f0db765490403f8edcba390401b63f6dcb98390401aeeda87390403f61e8f7654390403f41e6e7654390403f21e4d7654390403f01e2b7654390403eaedcba290403e8edcb7290403e6dcba72904017efea872904017cfda872904017aeda87290403beedcb6290403e01b2e7654290403be1b0d7654290403b8edcb3290403b6dcba3290403b4dcb832904016cea8732904016ada873290401f1ed763290401a2f7653290401a0e76532904017e 0x1d9ea76a0403f8c9ea76a0403f6d8ea76a0403f4b8ea76a040564dbe876a0405e5cbad76b0405e3cb9d76b0400edca9d76b0405bfcb8d76b0405bdcbda86a0403e65bbcbda76a0403e4c9da76a0403e2b9da76a0405325b5cbd876a040530c9d876a04052eb9d876a0403bab9ca76a0405addcbe75b0403a176eba5a0403b3dcea75a0403b1d9ea75a0405a5cbad75b0405a3cbda85a0403abc9da75a040335c9d875a04057dcbd865a04057bdcbe74b04057dd65e74b040531dcea74a04052fd9ea74a040573cbad74b040571cb9d74b04056fcb8d74b04056dcb6d74b040077a96d74b040569cb5d74b04056bb65d74b040569a65d74b0404fd563cbda74a0404fbb6da74a0404f9c5da74a0404f795da74a0404f585da74a0402f2539cbd874a0402f0c5d874a0404ef86ca74a0404ed95ca74a0404eb85ca74a0402e895c874a0404f296ba84a0404f095ba84a0404ee52d65ba84a0404e196ba74a0404bf86ba74a0404bd95ba74a0404bb85ba74a0404b952365ba74a0402b696b874a0402b495b874a0402b24fd65b874a0404b14fb865a74b04008b9c02ad4e64f8659874a0404f2cb4d73b0404f4654ba3b0404b396ba83a0404b195ba83a0404af94ba83a0404ec654a73b0404b8549873a0404e8654873b0404e2cbad72b0404e4654d72b04026e743cb2b0404a195ba82a04047f) (cond (Nat.blt j 6) 0x401ef142e01d04d0a011ec7b90b900ad4364e500ca871043f2a56011803b61d414be4690be0b80702f10fca8680455b02bc2b436a5260fc8658054accd772190a415e67108801e72bd0f80fb96580402e595010b96518041a41bc8fbb61cca41ca8d76b052a47c96a02e550e01335a95d74b0401be2c3c82b95c4c9401bd4be4bc0fecb88043fb2e6012ba56a2fc6735640feca38043fb29a010feca88043fb2a601dca320904a9772a0ca41dca96390772a592410e709632080538c035d91412f82b807d57800ba76404cc42e994e010ba643804bef72990a415ac096421804f9c067fdcbfeab0405b1dbfedaa0405afcbfedaa0405adcbfed9a04067adceba9a040435cb9fe8b0405a7cbfed8a0405a542fc9fed8a0405a342fb9fed8a04042bc9fdb8a040429c9fea8a040429b9fca8a04062cdcfba8a04062a423c9fba8a040423cb9ed8b040661dcbea8b0403fddc9ea8b0403fddb9ea8b040620dceba8a0405fedbeba8a0405fc3f3d9eba8a0403f5635cb9da8b0405f83f1c9dba8a040631dcbfe7b0403e9da8fe7b040561cbfed7a04053fcafed7a04053dbafed7a04053bc8fed7a0403bdca9ed7b0403bdda8ed7b0403bbca8ed7b0405ffdcbea7b0403b7da8e87b0405fbcb8da7b04052dcbfed6a0405f7dcbe76b040420dcea76a0403fedbea76a0403fccbea76a0403fa 0x107ca54d72b054fc8a86d74b052d57ac05fa2ec46c095310804c94073f63a636464db9543906e535cec1095421804035cc9c12bc0a13b42e45f0095410807b5cc4241004310004026c36212b0fd17d0a80a90b9652804b94ebc466b63147f36f27b2790b95218054c41d95b01b8af92c01eea575cac1013d49a099ccf85e4f4029049c036a1cc13e93bb1ee1ea343f2d02010fcb428043f2d0e0100b64020402d9088100b54300402d90c8100b9432040190c84100b953204a953ed8721905288bd8a34c008ec8e8ebc6f8cc45b002e594810fcb65804780eedb0b96508043dcea002d90d8100b94360579920fcb5380402e54c01291e86f76a58ca41682e590a010b9631804262f2e92773eb00ec91b82e5086010d0950fcaf4a9c150c4201016c49d5e56ba94d72b04033f271629102d90860126c44ea190e1cac13549003ee460421870b076a39d2c157600390a1b046b34ce56ecdbc8253b002244640fecb48043fb2d6010671b33200e15b00651d1a003b69d413353212f70087320044c5c0b9653804a3a13731aa1d6d4da594e1cac1da8e76b0539001fc1b73ce2f212d5d8642849d9a1cdf823701a7007ed76d60a0246902e590e0100b5434042d50c201656b8a814c3b61c824123d017d96f16d08907e02e55060100d7325049a05011dc035d09413f63660b54108057c4997b5c84241))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x405ad5a35a6573217d15ff2ebb5ec100d874205de53a50e44d43fc261502011af56a2f12cd0792efcb8ed7b042b401d084415364b66f693b872a0402fa5a757c5a05703f40fcb768055ad4f54ec2b832e5960100cb9760403f2e5010fcb918043f2e4e010fcb948043f2e560122f360069538259d8d98c426098541807b69c82413fe2cd007420104b80bb02550820162a33a364eda7329061529cec195ba73a041c81dcdec057706153052e2275627b3eda721907725cc64100a872305e859d55b9da86a06e76a1281b9da85a04b858804db9532906e575cec16e00730f30158d4ccedc7c14954ac02594c4167a672853a72b0594e9cac1098530806e769968136eeda632907b69c424194ba63a059ed0ed0b524de854a72b05306823d842a71b064ee10a816b04ee4f4da6e74b042e990a01014d7b6a0ca412bc2ba67466c0fc9538050cd0972575d2c1248f6a175d2c15e91402194c8100b653204bdc1e5d2380a693b542a05a9803f50ae0af572014fcaa54b1bf13f0e806e53b93d0d30a77b6aa6a86a442c3feda953290426150e01b85d74b04c2364c3f2e16010954308043d8bec6e90fe4ee18a810a756b3b6a1886415e5436210a0405362a05a06f300da95504036a594100da98504dd06b4b4203f200d754506e575d2c122b1eb0095434042550c6010eb0ba5438058cc44a90aa 0x42e059438cf981b43976bf9da810eb4f100df87fcdedae829cb84f5934f020bd6e761968106a3e31621a7d87ea2b04fc90b3fa8842410cb531804914a007e9cac03b69cc177672e250353ab61b9d2c1b5d863a0618e9cac10a600da72505093b688424109631080618e886c1009a86e74b0478d69c066e36b6aa00e7645051853ad2dc03fa9d416ae76ab86d74b0568c32e196011becbfea8a07aa190a41017d0f7478059d0f49d9c72d0c5afb6a192414e46a8017c8d94d16569cad2e4bc91e5ba59818b04f46dc57b243943522a1e406e4c316876313e1761b9a64d72b0530d5006d062f2cbfda6a0405ee3616282458567274b52ee475060950dd3bc873f739098210804e982dbb6a086411610cb6538049bc8e502d2c0dd8ae425484201b3d652a0594a1c6c10179cce91b9884e90f7206351323a200da875044e52b5af50bc8c04c85a83a42f851b81b426a2bc00fe875044e84a8c13bd94e72b05bb6d7650e8100cd5ae5e0cb953806e5b5d2c13791a76e9b64d72b06d7590e810cb6438048af2ff9da81d64e72b07f9c84241010b10c0cf04c17cc05b35ad76463d5ec5a70cb974804ff1a90e936e5cca417e36b7a83d72b0440980a137c4aa139728036a150e410786ec47a00c95684fdd9857f97e168c7b07c10ad1c46d1badc8c3f25960147e4a453e96cb74a059945df6a190a41) (cond (Nat.blt j 10) 0x163a2ad0f732b1ee5620a47305701671681293eb72a73c0065321054df6e18ca4176e12e7c3f769c842414794631be019b1fa9ec17f83fc40fa210f871fb00fa59d99acaa03c8c998d4490f99d8d18c3f402a1ccc17361e84be2f725fa1eb9e917f13b0fd8fd0261486010cb9548044ac48c3ec3a43d91b11890e83dc4b07de56e98e81b85d72b05df832e15201125264064c4d853a041936179cac10b500f8198999d8b09fc3a4bf47812d8bbc3ecef41a4c8d5894d04e44e82b81cdd30b50a7be7765fe1e8098421806d76a12811deb9d890983bc7bd44e10e9cac1b84d72b053b5d843a0432e10e0123b6f6139cac16c2b406657324320ec0f25e8183a53990c08e46ac1bd198573a00edd9909d83803c8b0064323040190c9415372f26213b272f42f0e92f8217cc70ef4e30d7943988d90b41b06a21ae9ce81462736005e06f50ac6982d50c601460b5d864a05ccfb618ca4100ebd8c54c44a17ec9b82e0bb06bd48ddfcfd43801f04d03b04fc3e006303ae63b26d0b70e9a86432905ded4bc4997e4ba86b5485e9519c39439d90e9cac13f43f20cb9438041e2e769928112f0e71260f30ec43e00954240432e14e010ef06c2292614a9c6c126cf614a814f8d85e74b0403a42630ad0bf5f02e1346913e01c973a16e02e76e61f60964308042590c60100964340576088b2ff6a28120343c 0x117d0c5ec1943ff6e79dac10118c6807c47d93e806eb6f56f65eb1e232a07909fb468c1d4a150f006ec6ea6f04686ef5ea1e106d3296c3f6e0e010fdb848043f6e16010fdb86804bac18bc062e10dc18af0fc974804583b6e9c241edba71907b6e9ca41dbaed7b050f3725cca414b00a25b277a063e02610c201c96d74b05fa8914ac21929cac177d5b9643a70b04885ba64a040670421a70b076eb9d2c183ba42a0406b62f54c183257e47a177176dbae76b0468c5de0ee98a81c9da65a054d884281eda62190406ba6e142e00cb985044d9d2ee31961dbd40e4250a83f8500db96507b6e592411664f7edb6429043b49f88b488c182801ad50a5476b4038109995418ed2ea203f6e56010fdb9380420609418210e822a465203a4901ac9099ab51768342f508c032e1901576e3b5ec1db8ea7b04f2e400edba507a9c8424123215eec89032594e010e3c9da86a04fa87e2a135cac1060019fda8401d0c84100a732504673dedb8649042c4fdd9d95f05cfb6e1524117417f12f3e2cbafe7b05c56a7f6e39d2c101a886edb8729055cc7b76e39dac10cb86480403f267e6746796bd6fa6ab66a66863c6360f20ac63e2b10fb32f12d1f23ef76c76046c1262818356e36b30cb8748042a0857356516a16b0a706a765733106d1fbc662f7734c2129222556600774468db87209047891f406703ee)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1322062f9cb98c18f08cee171d2c100b8750043fadd60100edb7704e3af660062a87f58a9d060e87b8032e1d4166b1be110e96acfa9bf5d7818f8061bc62c1a889994edcac12240b5c9fdb6a0401bf0accb8fe7b0419d694017d061a98c8dc4622147995b864a052807fc03254d012a606d1b9060e82dc7e588210a9c2c1482d90820117d0723e301cb52ac891d6c60ad00a8545047cc7b129c8e9f987d1a987d418a419b88712601cadcb52a42e17f50060b42b8021cc9416ea060063ad5f8eddbc10458a8884da429d28dd30ee494a195b873a0590618573fa1bf142a7276a16814a31ef1e87e22365f06a2702806b018a00c9320805af727614e81120018c47e4187706585efc5987a8bd53b50a88cc9f190a9c6c1061f24ed90a811ae07b13f5cd995d4047747b54e841e561af16d5745fe1334e62f21bb061f8d949e4bd192e1ca81eda6429045bc4f4047d0ac3aa6bf33e07c1a627f33c2321f32fc060dc5989cd7bf6db9d2c101ca11ec58cee0ce869007276e26bc480372e04100edb85057e9cbc6c82911ccd379148f58c3fa9c86414343ec3200fc54380403f25501011d1fa8cd41cd6a0ccc5f42817d801d88441081d474704e97af011c8032595010c962180432550e01edb96290519c19c06f16fa46d07932e06c5a132c1764644680fdb65804db4698d5ee0713a706e1a0 0x17a615d99dd03953e42e509448dad9a998a07e419f10649018e63e312422d062a15e02e88d03f6e52010fc4f64f40bf0c9541804ac82ac4b91dd5ba52e1ce8133f01481e89eb1dc03853d42d5085fe57817f08a4506781a89893b6d90e41063fc2d4ff03fc3e032d90601062895c93bc8b8ac2152e8ec15a90b912f6f112d3b0013f1db02f56f08953a41920065f03fadd2010664f00b00fa0649018e166f093b03d07a0285323362f061fc04fa3fb0ac2762a10aa143e88c818f44334354ad0fdc938047aa4f2d8a81277edb621904077b1fb56e2a636a62e0ed3f31e701dddfd0ed07897765062bca5b74e667726e53ba72a064ee9ca810fdb5380418ec1032d50e0143846200e7545048e5ca0a80054ba72a076d79d2c127d72501db9f95eb5da02ac2b48b93a48c018286b8653a70b042e432e9960101dc0b66b739063e90063c89bc9064803f7256010e14a995ca84a052e3b729ca4112a5a8009843404182b95cba3a04187200a832107b6e8ca4101385d95dc830e63a01ea72d00dc98504dd41e188819230685a45a6681841b59e004bf761768661238063a018e137e3241e872f063c0632772b0638ddd9ccdc858d41dc7209298cd74640663b80618c7dc5525061cc03150d01c5da84a0448656e10e810b51eb072316c0073d7644bb7276fd0730639018bd37a32072b063b00372a0c1) (cond (Nat.blt j 14) 0x13740fd060b8eec1944b55c4f94b863a0418e41256281f245ff5058c82815e1c54d73b043150420101589fbc19a5789f018e6068a568819fe063c1a8802e1cc010fdb7380403b6dd4163546e065f0ff89a02841dd88c18f906b53b872a049ac4e01b43d06edaf0053d7ea649dc18e1068983f6dd601edb731904193f0a50a63fa26409abc701f9def16274062f81a2157a067d818e81607aa1390648018fc63e56656856a1280f01f10716059d59252e9ce812a10f53e00f85fb854b73b043f255201832a70b05de08e44997d09f00443b41b4196c06112f01f85ed94d0ab418fa409b9e904cc193d065d5094f62a6a87f54630d7d17d88f54a4e52500cb952042d01b17dc3ac07bf7b47a21312ab35fcc18f84236a6628389b018b6067e55c819ee06380a8419367a006584b7740aa0ea4b72854635380639025fe30a8c6003f6d8e010e563b842a053e8401eed4b8a268064c9df0193d1cbd42c838c07ba52d2499c18b1067d15b419e9062eddf44b09f08d81f031265354f60a0eda84290418b8277014ac8d3b6e552410e02395fe13301ed818ef76b0e17791283fa064e0192d77700ecba7042817f842624fd0bd0ac439093e44848dc2f81e17f007b47a97771263f85fd4382a0eda854905f9d0d418ec67a1ee08980ab029018e001ec9dd449060818eb0671ed639236063d40524 0x4196100a83250402a1c9c1063df176a0e8195da83a056dc1866061a81f47a99c56f419755f72255e928187600a86250419347e02019227ec1f00c94218043650860100a84250767aa1281ea8f76b04ffb276a12810e1008061b95d15d88e08f90e801cb573068e568cdf89dc36590e010c964380592e9ca81d9ea86a04690fd82edee0fdfaa3dd2c1765063c4dec00d680aa400819ba00343d0027e900182930e57c3419bd066eccd849463f33b26ae4612710648019625e46f00ca94df98f13fcfdcbc81833065e81930c5d943a04dd09bc994db400609ca30b066e4fc4443f26f06581bb0dd55959b8df818616ac068f819bb1233343b06707264ab0c1978065c08ed780bc08f099c8f56c91dd1d48f818a04f5260c3d652a04006094a2019b73ef00fdba5050f09b0193d6e937253e066e0480cc4eb59b52a1589aa59acdec183e5e1061c8dbc18fb37026b3270b5421804fab6a39cac153e0a95b126200db650049956e81837471064a099c182bc5d643a0400819a1003065dc008197b001978065cc19717bd08197c36c17e06801ef85b422636c07bd085440061a402e9d48173300dba750407f65694282720652a3063b41a305a90689418f76a924a2c26bd2007f50642a2063b01a2f5a80689018f66a8209298f91f419ab16e7b8068cc1968064b8192c064a8de59b15e2592dcec1)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x418f35257729281da4eb2b0690f2cac11c00e306bec1c690edcac107607295ca43a0657190e8100ecb7305fc1d066d834f33240604ed2018eb95da43a0400b0062d43f7196010fdca980771b9d2c1edca429041862189b000ad062c018774e200feb7504372196012fb779da4e72b055fc02a1084186cb42a04999086dc2c10018a40b2062a429819a606ba419bc7ae9c842412276e30638818f20699818e817a06af419af06f13f00853200419e606789c918b8cd58b0cc04dc182667c1ee098410804aad381f95ca73a06572d8e8113a95c863a0402d8c941dc8e76b04372152013298edcac185cb72a0657298e817b6dcae76b05886dc2c10fdca8806129886814b52e6ba3e72b0769b9cac14ad95da63a0418aa001cbadc8424100b72130403ae9d41daeb76a0772badec17f74a60dca6580418b5a63cb2b0653698e81001981d41872062b0196906ab04f818be7de8c19390649c70608c02dcc9411419aa6e85f217a0db954804be47a478c94b847895cb73a04372552010018c1841c0186d0659018b977e721ba0b05d8589d90edcac173c73a3642341745af95cb64a04036e5481061dc51bc00ea875054e92c11c100dc943806532dca81019060fc7e969418b184ba72a0652e9ca8128b00c9644077279dac10ed4293119cb1fb1f800186058183a601967065b41937069e84b01a6f 0x1165066a1a90032dd90100cb75404186b3701bd0ef4b01270688418eb43d1e054cb72a04ab037150e015f6004b45e019650d953080436550e015650054302059e01bc2f41875004a44a8192a2abeda4329041b21065e12d92c818271730e442b00db733043859959d4036dc9810b706d942e42ec1bd5801b4193e001927064a44983c01a3a068f01a2600a5431041a61427101a41c002dd0541062f1a00b721104b8418ed53c06807b064e81a81c400648448c3fc1a3e00a7431041a21081b3067a475063e4ee1cfd9a8ecc3e438819385a20f827d00192312c67c068801a3c7560ca4318041a6b00721010419610b606b85cf003ae9cc10afeba710905cf019690cba438042adfbe10e9c6c132d30ae0329086014fb6e90a41ba4e72b0437210e015333660dc9658046a8c98dbd3fb73faa2814e432900ea8650419b1ea6432905fb002e99101bafe76a0400fb0628c18a1062a48dbaebdd2c1066f94acab86e74b0468818f73fae2810018ee06b94032e9c0100cba77041aaa06384032a118166107a0787bc84cb72a04a94187b062877239d2c1066d9c86cb74a0404fd4bd063ec037254810018e50e27e03e407a06a95c89c8019e206c946dc1afa067b05f17fc28a572e0e8106117a95cba4a0402e0c8c100b63270477f006e06f95cb74a041bc68c1c41867feb21090418744f527a) (cond (Nat.blt j 18) 0x5c801a3f3ba7790d2bd2a41803908f04e4d061ed08438d5dc3f7ae190a410bb01f8c197d6fe00ba72304182c064a9ec038090fa5b90019a3066b019ae06698690036615c1066f419b943806280c8d3c41a7b610ca4100da846043690c601eba4329041b7c3f8379281b3d067cc19b7065dbae9cca4112feba720907fae9ca416f436b95a731a07adcc42417a33ac069dfae18ca4186cb73a042b037219201005c8197d1a1062bdfed598906085690c84bf21cae82c177e069c83658c601863ba2b045b436e196016ea001979065b1bb05f05b401d48441096521804bf81a6e4245ab57f1372ab1ff062f9addfd059e58ee8ac17610c96318052eddd800a9ed953290403b72541001968167065ac5a018662e91b20ac123953cb2b05ab1ad0183b062d418770f97617335a00e54b6065f8967a84a731a04fd80065945905c41964165065b8196806994fec18632e63ae6b27a32a2064f5689af837254e01067f1a942a17736edc87290402dd0d4167546a95dc84a04fc418e72f6201a3d843cb2b05cc6c82c1062b4013d064f0196100a432504183b1a75002614d81069c8f0699856796a10a0ca7210904bec1b39060bc2610c601a43b21b043b418e307f0a100193642d15dd82d019e6065d419303fd6b1464067c018f2ba4210904fda0e990a811e900ba645040066b819ad0638002e9d881 0x5300cb85004be41b3d0639d7d8ef0fe9cc8dc01aa500db852053841a21862ba1b0465b6101a6b00db932064f618a8126d6682e901aaf67aa16812e747f009903f72160193c862a045840067941b230dfc418f1872ba1b057acda001b10659c1a797af006dc799fe01afc067f41a720709c193e1b006aa81a78065d13e41962062d190ee8ac106d4bc2eb6321797260c95318045e45d419ef06426d5e91a1064a01b5f8801b41b8067806d81c24068b0183d72873046e66a00cb65404fd432d94601064e5eacee0276106bdc446b33723e06bad19c7fc5d86b019ec0019bc061ca1cee8ac15e233f006bc6cc1a2706d849a5c8dcad994fc41be106ffc18ec6fb10193e17032e5315266ab62306ba06a90f2dca8163295dc43a0419e70019b01ac1b0062b5c81988032d94814650688c18346f742f06ab95f93b4188406b912c1bedbac5bc19e50c3f898f73aa1a8132b063f4189edc01a96f5068855f58060e069069c01ac066b06a1bd10b15ed3a81aab062a5bf18f8fa91881a20061c5c092b8e99be1ba05b098019e25c0066cc69c6ac19b206aa918018a877e069a04067fdbedbcc1b390639018303a41a22617e21a072363d3e977c092c9ed818fa5d6e4cd8006cf12ae54ee8ac16e516923d066fd5e468c18340019a8066c1c8ddec1a650b306a9d0f50a018a506da9f9447e7065fc182f)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x76bad96811e21780659e53694e8117fa53b70b046c91e436e9520154a621a046d000689019720698c1a7b4b25344b7536ba73109040068b01a22230067f1df4ad598419e263917a301c6006bb819b43ba401be343706af018ea3ad064881b6263d069b6536e0e81165062ee1932cec106bf03721d201141af77f73ad2f6873b72b061cf2cac1066ac196d7ef00b7203054b01826001a25067d5dd81af37f306ef0ea41a36069c9e9e5529cec1873b32b041fc18b3138954cb3b04006884895dd4aa98d849419b7067c5dc81ae33a906ee0e941b3b1002e1c8c10669018a006f4fb0b40b11350ae2ad0dc9518041d40222067d07d93ac1b38067b9dbc1aae062f0a9d8cc19b466f063801ae006698eb00214c841068c81a6a06a8c1af57b71710b24b44b34ba2a80985318044536421a053fccd46cc1ab11b23e40649468c39869a576992810019a90669419ab6e60bcba6e74b0589437214e0185cb74a06172d0a81064a459c01eb063b01872060a9373d53b401aec087881abc06aa819a6063e199571a427806c890d5ce42e53e18f49ecda00067a47a9d9c18eb060a41871494e8f06bad381ce9cf01a2e06a8c1b6506d841b3f7ad062c418af0628d0d1991ce162f90e04e314bdc6d041bf5bc26f30032e4c01ea86219051ad390182906a9cff1cd001e51f406099ce41aa006d8818ae661 0x403ae98c100eca67041a365c1bae069c1fc41b62068a10b8506ad41b3a068c8843627b190ca41065c41ca26f01a81b632c6b66a01b11a2001a747f2069f81aeb228201bb4065a9506eb002550d811a1068cc1a6d7ee06cfc1a2542b0085324041c3342006ac41ae10087426041f019ffa8421090418fa4ec1b666232707c1b05b1eba6429043be16990e810619007eb069e01a6d17b068b41ae40699dfa01b65061943cd0901ca72210638ce06ab01abc06bdc02610c0100a943104a523067e402e9c9410f1060f3ae884241061c53de10e886c10985108053e81bab5b80ec009432504187296cba4a040259088185a631a056908001828081ba66bd0639000609c6f8026e069941a6006c901a3a7bb06cb019f23f800a8521041b37060dc1c2047406be41a7e06ad8fc40294c8410649819242f13e967d068066b0193e3a006df8e0e41f24f17e84ec0db854804bc8182feba632907aebddac11ed2024ad67c16e1e36661e10099c03fb2d411e7b85e72b06132e8e8116e0fec848046f32179cac1008d019f41a70fdc948046f653298e81008fc1a3123e2332e4670067c5b5c193106dc41a2b7ac06bac18f96ac063f41afd0678cfa5f3e3069c01aa8067f59b19a01a7c94dc83a040372508183cb62a06532d8e81feb632904b06ca897fe1aa4ed4ec83ca72a04b806f13b4bd86ca0f2dca81) (cond (Nat.blt j 22) 0x41e01bef5bb00cba64041a7606dc01b2506de81c2413d47817f10db48a47e47dd965ca43a048ab72b9d2c1301a6a00183130306ca81aad060b81bab062ac4e4da0183d06fdc1c2113a4a606dcc99c19a91e11b909399bd14bc7c53888ac788006ac81abd060c01b29070804e41aac2c32e99201060b01ba9062a44dcd98183b06fd52901b713f506ecc6fc1b75468073ac1bbd36d06df41a63469072060071c939948c19a123f1e785cba3a047069904feba70904790fdc32e90a0100ae81d47903fb21601224c86e74b04006a90182506e899f1969086810651b5001aa806acc1aad069a01b6c06bfc1aa20608c1ba0062804b90fc1ce206ed0d901a41be006dd01a3a4605c1ae706bdc1b38071a403ae99416c1be7501bf506ea44b91a51b07063e53e41977722235ba6e72b042e4d8402a1884117260cf01ba906984197feb62109051901aa132d8a81b84e72b046bc6e4006ab1ffca8c1aa62a106bc1506f841af8381bef12846316a1a700eda770419721ae069801a7a7fb06de01878126437072e81bac061071852d41b3006d90846a06dc85b402e190c116d0b20639419fb068d50fc7e44eba4319045ec18dafd9a87c65b290e811f2009f01a3c06ed002990c011786bc3321ee224ca6d74b040069e4a981af6069f81ae8341bb906bc0606f9c4810ec8b41b7b22b065bc02dd51412ef 0x140c06ae1c9dcac1b2506ab08b1c8c75a40f7065d8aa43067b17c018211ae23257eda7eb2b052888c81be9062e46d18f06b86bc1a3b001af42f82ec38a72906aa82ac1c2272372506c8e576e0e8106b8c186406f8418e110021cc84122c066881a76062e9bfc9803a81ca9476070b01c2a0ee0e90e55f806f901be6063a83b21cec82c1068dc02e828672506a9829c1ae0061842070a81c26065b029402e706b9c1be725c801afe0a606ff41abf061801bbd062f41b3c26346995da73a059899cd9c4472306a901bfa0dcfdfa419e07aba5b643a0402e42ef0a306fe866fd06bec03b6e84172006a848841be306785796576e92810c8c01aba060ec1bb8062e0edc1cfa06fb1bde57720e8106e8c2c86f08b819fd23526a06f8c022a1a3067c802ed06ba01abf2eb06b88183b07e06fbc1ab7060e01bb5062d41b2c06cd01b6d163474073dc1be919bf0ff36ebf9ec13f9574064b81bbe42852e37130039d0941a83e72b0418644236ed06ff8d06bbd1f12b508b17610e8106de51e51fcff5ae9053400183606b881ae306cbc9b01ab2060cc1bb0062c04f81e41bf0071e53b51981b27069e0799136d061881bfc5bc066b820685700e3069981a458019625341fe6aa36f0e41f85f9138062b81b781351f61ef230001b3406af0adc1b2e26b06ac4183206ebc18af13d40db0186106fec19ad060))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x106ecc1af7072a41a2b218958881be5067dc1c73065841ca306e897846a8706188f06aa41b68a72cb1b0763adda81061985a41be9862cb1b05894033506cc41b3206c8418a227f129701ca50689c46210728cee9d981ae7071bc193d073a12d41b7e5bf132872cb1b041a3a06a929cac42c10648c192b26306f94006cbcc981afe061fc1c6c64193a06dec25bc5ba3c183973f06cf4033106c8c1b28325601ca15018b706bf4187e06ef41c7f067aced9d881ae377e067bc1c6b064e41c7b06d881b72071c418e706394788d06188b94c06bbdcf81bab06cf003724c81060de5771d2815b05e25e13b65e3064c51c179bb71c4241862a71b0579c1c6f30593cb72a07fadc86412b22b314ad298b1c6c100ca4ca0bf50071dceb9ce81abb071cc1c75071e41bab26a068e49ca98adc2c12019ea93da62a0479978c032606be01afd2f806bc8187306ec8d071d019e03ab73706ae1dcc18bc1b72ba23b062e815084201070fc192d071bc1c71071d41b3606db81ba706eecaafae9c8641eba42190419eb5b65b526f23b3aa5b70984208041a32067e118d90adc2c1a62b71b046fc49419e273326537827c93ca62a04006be8bf85071b0e8dcbc1ab006ba8186b070e01926072c51f8032e0901068861cac86c100b8213041d2f52c001af62ee06bdc1af106b98186706f9018e4072b51e82b41c24 0x106c814987072b84b419ee071c019ae063844d83fb25201201bef14cc4d8ea179cac14ea73f5be2c4eb6ff9da8133276d9681001c31501b690639c1c2f063901c351a0069a41ce706bed484021d8841071a819a877977b52427685ba72a05fb13940441b71063841c3217d069981ce406be019e60669802150d41062d83fae160109388ca1fb5dd53c003663988ccb256e9ca810feb9480432548601b9ea85a050e0cd44b5cc800c1ba500b765504018da8dbc014dacd8c014d9c03b2e8c1003073a40081cea00d901b3633606f981bad06dd41b30062c41c7e06fc01ac1cb4072c81cb0072b8196c068d819fe3e962d77506bd9ec462ea061068b17dd7d97f4fad7e01802c1297ae9886410c816aeb642190488459c1a247752a73ba2be06400d841b3306cb4306ea818ae06fb41a01caf06dc81c7b065a5e5f35f50658c8e92895067e57d0fa03e41cf452a3e677206bcc1cb1068cd8a819fb072ac59c5d9cf89a899ae179d2c106888033f06cc4ccce066072bc18818e506cac18ac06fac1cad067e4f91dc01af17ac068c58a019fd071e41967072a41b7006bf5db1da01bb94075f25f15f893da72a064f29ca813e45f11635e0525064fd1fa172d92815705f3414981c7e93d852a05385dc74a04f3502e12e250b8d1001b2b33932d0600729cef9da81aeb762141c7906c9418a62a3766) (cond (Nat.blt j 26) 0x1001bb9071dc1e819ef064881a3706bac5072c419a1068f5f814f46e88f840698c7f432d942010669819e41fd0819291e53a6064e81caa6be066e003ac3bb06edc1c75078068d419ed064801caf7be53b1b800b7621041a601fa066907ed7b419a07e1063dc1bf11f8064e9ad9bf5ac019a2063ece98dbcea41be5001d8eb81bb5067ac18fe06ab42074a41d2706aac7881926061817b1cb01ae11f27bc53900ea4eb4eac1d41a32077bc7e419ea063d418fd06ce020708c1bef663060fc19385eb073b9cac1970720073884e0e9018f93f636d06f8ce8c182d528001d0192706c06cdc1ae5369068c41dee1f82c19e906493faa18a41a862109041c731be7b87ba06adc1aa7068ac19335bc2b5077c81ce706e8e1ae9ca816b416573500a72130548c19375375a906089fe01be6d63ea2b0403718d8196cb72a0429403724c010d96218041c280608c00719c1d6c06a37e3ad06dfc19819bf06aed800986220402618901072841c63071fc0258c80100983200418f6008632504021cc9c1071946c01db7069e419fb067e419250086435041cf60094320052adfc8ccc1b29254bca2003fae94136c7a77a90cb862804ccc59fae3ddac195cb62a041bbe0d9521804183dd9eb85a053bcb013070e01b7037d06dedb3a0070d818eb1a7067c9fac1aac071d01a70073b9886e82c194cb62a041c3a 0x1073908dc19f2065d1be003e63ea3e80b2341d3f0689c1932064e81a6f078b01b75236081c60070b1a80187c401975628074adda1cf41cff3e16eb064d90ccea81c203e0061a93bc00b10a906590c074f81b7406c88e981cee068981961072c87f41ae6069a01d2606184694e815e0a00d9634044061881838061a18f2dca81070be53718e81001be23f03e10a50ad064f47e41a6214ee1fcc8073a81d3a06dc01a2206990183d37c00d9534041ae1074846813d41cad06dcd5e41e26fea7329054f90981e8036e50815b6070a888000a1064f02a47d41a60101ce8074d81b6c067f8183937800965360403258d013a7064bc8a41abc073f05ec1c2f7af53a1aa4671000a607e3ba067ec192e0698dd341c2e7ae201e2022a1019361f206aec1a3d074e41cfb060d81b69539545e88a119a5ae9ca8194cb53a053a069ce9003b70a33bb7ab070ac1923064ac1c3106ff4186d0fea8680419655f806bb41cfb065f5ce1cb402590d81074c81cee3b1073994d14d98ee9ca8146c337001fcecc1bb407d3b7067d018ff0649c1a3c072d819a6119891b418f51f82740c192f220061a41e215f51c19e8066a088daf8196295c873a05c911a819a95333ae001ec1bb207d064c01cb40669198019f20ba7218051a818f21f5271068e41ca91e8066a41ab1068cc8801cf1064f65321ce8142d17e4be37b)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5e7d0ac1d2b6e1568065f0707c068fd9a819fd6ac065d1fed3075b5da82068dc19ff401ce9424627456a418e2636498d18dd8d40427070a90a90d9e075b16ac197369895de4193b068d1ae832d8c60164ba73a07b6d8ca41c5db64a040070941c2e0ed431422070990990941c28650cda981d256bb562065b9fd4d0759dd9169818e0062e818b87ab6b51cbb1562077484ba73a057d01a2ec5db84a07176192810748003f6e141fd863290403fe0e742b3fc0708124203ff070a13073fdad418b4628062c81978075941a33629072dc19f1062e9e95a814f019687ef1c1d6173e00cb966077258ca41068a419f10c531080589c1cba628ed864290717618e81001c220e14253fa3f93f8073e5abd4d81af7074dc4062d018ae062b1dfc1972067ec1cef067bdecdaa419a343d00954020432e50201001bff0be4223f6241972101cf66ac5330659c19e6262261067b032d5060154ba73a05a9130638c18ab46f66d065f9fe41ab2001bfc3f33fe1c63ff0bb20fc01cf36a9530064f019640678d7e01872063881924062a88fd1b90b4fb032590601067a019250679819fa070a43150c601067bc187206bbc197bedba209041d2806d9b13658e814272a300506eb00101c20003070cc0081c6d001bf20b306c901a70068a0e075802073a819ba55eec1a767f9715d81963277073807fcf8019e0 0x1133728404d41dac07656dd8fe76a05ccdb958c18c40475471066071c84f52852812882a419c1b72077c01c20569068801d3e070918a81af45a6067f90b81eac075f81dacc4da83a041db1cba7219057ddb886df60f9cac162d62c217eb6ffaa2811403618d4195b863a052941da4c4d953a042b4ab01cb601f781fc2841b6a077a01bf8561067e01caf067d81da4c9d865a0474e66730698c0711dc4cdd46a07d07f06da01de65ef6bacba73290419f106bac1c637f6067dc02e9c9c106e981bf453d07a801d72067c819f4063cc1da0c4db83a04bdd6c923f4075a56cf61b9cac14e1c4d863a041a3d863b72b040071b81c6b4640719c19bf5449118d1c04b04ad60718d1bc1c6607600ed9850559c1d22073b01cad071f41c38061841c790db874804036e088100da82204036e0c8100da842049e0036a148100da862055d5ad019b457ac9db76a0418f1073c81e70478edb720905b981d6306aac98a0ee9ca814f200b83210568018e206dd41b3b5bc06bc5f916898869c2c157b6a67e1074e36cf9cac157600b8621041824db6e72b055d41cf10cbe97cc1d75066ce5536cec10e7478001c2f06cfd90e9c6c1725574002079c80070dc1c2c0f643a074b819fe6e46ba56b065f42533071a49a40070d818019a96c1d2d6e30c1b7d7b3fea72090418e9060c5a940428070b01c340f343742c) (cond (Nat.blt j 30) 0x14bc0f2060e01b2e0659c18c1dfe06eb1ec57a1ea56cd8e9e85de81a357e86b077c075d01ba277b06ba98a046ba06fd1ad1e91e941c76078b9bf066b2006901a374bc072e43b85fd2ec3c4183706cb41966062077f41bab7b057a077ac65e77a85b26397a0779068d1f9c0315090177a075c81ba077906ba189bf69c42416b706fc5ac5e85e881c73078ac31484201c3d852a05ab40072fd2d539138c5fc1cb4068c9db1d575077981a786ff075a96f41ee3077e01ba6066cc1b2806585c7ab5e400c9546056f41a75fdb9549041a2195ba64a04315086010c54208040315088106fb81bb46356a1070900325098100c6426065529c6c1075aeeb1506814e66b2841a70b045070f4d661075cc1c3ba85f74b041d740c965280727ea1a810688400bd4b3077e4318842010c92108070f6e4a81c3d862a04afc392b841a058a000b4067f7276e1a813305fd7ff001ca800a8703054861c2c15e313c95ba42a040071e42bc2b91f11e9dc15b94ed5c94e96a41dab067801a3d6e4011dd2981b058c2b42bc1b52a01b7806bf01afa077d81db2071d16b01c260609d5bc1a28068981a24075910d01c2a15058f1394f5fa721090656e1ca81069c36e3e9ec1326327012891cc1c740684a40a94770690ab0c1b74077c81c2256b068881d60070998b01af65a8068810c01eae076801dae063ed7c97e1f 0x10040c3c94afb6dc86410041be1300e400408c940101e67004069d9dcc0101d210b90040b6003063d80094897ec04f55211bd129128069c53d06f83a13c84ac1f087a900a7215058c419e30689419ab068f58896cc3150c20176c4ec068981a600788c1b23074a9cf0029c40c106ad01c70071f81c2607991fb418f7962ba1b07fa9c4241c3d962a04197000488484207b9019bd067fc1d3d6400bf073d93b53b84804853a86d93e83801cf0074078bde8c1cdab59bc186906ef419ea301e67077f48cc9141d7d7a466b008643107176e4e8112e4e4077cc1a3493ba42a041c2866f63073a6a86ae001cf24e90bb1b24e60fd4f64f766b070078ac186506ee419e6201e6377f06f6a9077e48bc5077ddbb81aa507c841df36f10f0119b81a320b2133c5db83a07176d8e816f617b002e41ce906d078a01bb47366ec6aa076d9a901ca0013886b93c82e01ce806c0789e5ae90e8196ba73a04e9c1c216686297336a16a7001ceb4e24e11ab4ef07380806907890183e06ec819bf06cd0196d77806a91cac700c9542043254c201329068b4e06ff81be46656b106eb81d7e6e60c1daa075e01d236222ee081881c70676003d41e310dd012fc3c41a3a068dc183d63c63b001d75074818a86f401a5068e12f41cba0ef1a0)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
