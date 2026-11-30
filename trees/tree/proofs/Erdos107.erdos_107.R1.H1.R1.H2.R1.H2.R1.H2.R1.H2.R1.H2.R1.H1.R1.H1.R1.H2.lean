import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,true)],[(1674,true)],[(2253,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x401003b2e0410021000f30e600dcb840400f100dcb810400ef00dca860400ed00dca840400eb00dca810400e900dc8750400e700dc8730400b800dcb640400b600dcb6204012800ba96604012600ba9620400bd00dc8670400bb00dc86304007100da86204006f00da86004006d00ca86404006b00ca86004006900ba86404006700ba86204006500ba8600402c0369d90100900ca7640402803e1d88100800e8760040180361d8010046402a1d80100000003c10a5009876404006f00dcb520400e100ba95204007f009875604007d00987540403002a19481002e402ea5081001c0037210c1001d40261d181001cc0261d10100000027c100a86420400af00c65450400ad00c65410400ab00b65450400a900b65410400a700a65450400a500a65430400a300a65410400a1009654304007f009654104007d008654504007b00865410400790076541040000007f040372cc81001cc02ea4d01001c402ea4c8100f009873404006e006543704006c006543504000000af04037208c101300c872204044400987240403c000007c1009872204030021d494100a008742504070019509c101a006542504060019508c100000023c1008732504040024c850100e00932120403001cc848100a005321404020014c8481006004321204010010c84010000001bc10032102040000005f04000013c1 (cond (Nat.blt j 2) 0x401ff0dcb5380402710ba953804022f09875380401a809865380401f70dcb4380402690ba943804022709874380401a009864380402630fba9280402200db97280401fe23f0ba972804022a0eb87280402280ca87280402260ba8728040143f4036e60410030fc00cb9810402201f30b987280401fe1f10a987280401a00ba86280401691ed098762804022b0ba95280401e9098752804016209865280402250ba94280401e3098742804013c098642804013a09865180401bd09874180401fb0ba93180401f90ba921804008f0021a80021e10021e7007806cc261c8601004b026188601007b436cc8601007ac2e8c8601007a42e4c86010079c260c8601007942d8c86010078c298c860100784258c8601006fc2d4c8601006f4294c8601006ec254c8601006e4194c8601006dc2d0c8601006d4250c8601006cc190c8601006c4150c8601005c4261d0201006bc2ea4c201005e85b4261c8201005ac261c42010059826084201006942cc842010068c28c842010068424c84201005fc18c84201005f414c84201005ec10c842010049c03b72d010049403b72c810048c03b72c01004840372e981003fc0372e501003f40372e481005bc03eea501005b403aea501005ac036ea501005a4036ea4010059c032ea401003f803f72141003f003b72141003e803b720c1003e003b72041 0x1007fbb2dc8241007f3fa9c8241007e81c72e9c8241003db9d9082410038dd94c824100ce7721c424100cdf72104241003bb9d90424100dec2edd9504241002e5d94c424100693f9c842410068bf5c8424100683b5c84241005fbb1c84241005f371c84241005ebe9c84241005e3a9c84241005db69c84241005d329c8424100295d9484241002d1d908424100bb03fb72e0100ba83f72e60100ba03b72e60100ce83faea60100ce03b6ea60100cd8b88372ea60100b803f72da0100af83b72da0100af0372e5a0100cb83aea5a0100cb036ea5a01009ec3faa1a01009e43f6a1a01009dc3b6a1a01009d43b2a1a01009cc372a1a01009c43aea1a01008dc3b69da01008d43729da01008d832a1da0100a903f72d60100a883b72d60100a80372e560100bc83eea560100bc03aea560100bb836ea5601009e0372d960100ba82ea59601008e43aa19601008dc36a19601008d432a19601008cc2ea19601007f0a80261d9601009a83f72d201009a03b72d20100998372e520100ae03aea520100ad82ea592010089432a192010088c2ea19201002239007ac9bc261d9201008e4372d520100aac2ea55201008d43f72ce01008cc3b72ce01008c4372e4e0100a8c3eea4e0100a843aea4e01009fc36ea4e01008a4372dce010089c372d8e01009e42ea58e01007a02ea18e01006c48d4261d8e01)) (cond (Nat.blt j 4) 0x1008b76a1d5241012eff7195241012e7b7195241012dfb2d95241012d7f2995241012cfb2995241012c772995241012bc5e72e995241012b7b2595241012af6e595241012a72e5952410129faa595241012976a5952410128f2a59524101287fa195241011fff6195241011f7b6195241011ed0cf72195241011e46e7f9d95241011dc6df71d95241011d46d7dd950e41011cc6cf9d950e41011c46c75d950e410109fb7210a410109772190a41011ac6afdd950a41011a46a79d950a410119c69f5d950a41009bbfb60ca41009b0fefb720ca41009abfaa0ca41009a3b6a0ca4100fd77218ca410079bf9d8ca41005e7dd94ca41005df9d94ca41005d75d94ca4100faf7210ca410068bdd90ca41006839d90ca41005fb5d90ca41010ac5add950ca41003cfb2e9c64100effb721c64100babb6e1c641003b72ea1c64100ee7721d064100fff6995064100ff76195064100fec4ef5d95064100ec77218c64100fdc4ddd950c64100eb7f720864100eafb7208641007fbfb5c864100e9f7218864100783f5d88641004afdd948641004a79d9486410049f5d94864100f94495d9508641002b7b2e9c24100de7f721c24100ddfb721c24100a8fb2e1c241002972ea1c24100dc7b721024100dbf721d024100583f5d8c241004935d90c24100893fb5c82410088bfb1c824100883b71c8241 (cond (Nat.blt j 5) 0x64f21ca81016f58f21ca8100ae6eb210a81016e656e1ca81016dd52e1ca81016d64ee1ca81016cd8ee1ca81016c54ee1ca810178d9529cac1016b65aa1ca81016ae56a1ca81016a596a1ca810169e52a1ca810169592a1ca810168d52a1ca81016864ea1ca81015fd8ea1ca81015f54ea1ca81015ed0ea1ca81013f656a18a81013ed96a18a81013e552a18a81013de4ea18a81013d54ea18a81015bd5899661ca81015b55819261ca81015ad4f95261ca81015a54f18e61ca810159d4e94e61ca81015954e10e61ca810158d5dd9521cac10158594e1cac1014fd90e1cac100ac594dd0ac100b8190dd0ac100deb1cb506c1008d6e8b1c6c1014a10a61c68101591d64c868100a95949d06c10158158d518c868100c8a5d2a02c100db1c86902c1013f14a61c281013e8ca61c281013e14661c281013d88661c281014d59521c2c100c99885d02c1009c594dc42c100a8190dc42c100ae18dd04281007d7fb2ea24100bd3fb72624100ba3fb6a5e4100b9bb72a5e41012effb721e41007afb2ea1e41012dffb721a41012d7fb72124100797b2ea1241012c7f721d241012bfb721d24100eebb6e1d24100ee7b2e1d241006ef2ea1d2410129fb721924100aeb2e615241008efb71d5241008e72e5d5241008dffa1d5241008d7b61d5241008cd1ef721d5241008c7ea1d5241008bfaa1d5241 0x165ba84a04072765ba74a04072565b874a0404734e4975a84b040721965a84b0406ff965a74b0406fd65a874a04066b95a864a0406b86f9659874a0403e1cbae73b0406adc85d83b040433765d83b040431765d43b0404fab5d873a0403b7ba6c73b0403b5ba5c73b0403b3ba4c73b0404f23b1bac873a0404f0b9c873a0404eeb6c873a0404ecb5c873a0404eaa5c873a0404e895c873a0404e654c873a0403a3bac653a0406b695ba93a0404e096b873a0404be95b873a0404bc65b873a0406af654a83b0406ad654a73b0404b696a873a0404b495a873a0404b265a873a0404b094a873a0405f395a863a0405f194a863a0405ef54a863a0404a863c659873a0404a663a649873a0404a4638549873a0404a2677654873b04062ddc8e72b040539cb8e72b04047ad83e72b04047ba73e72b040639c7e872a040623c84da2b040621c86d72b0405ffc85d72b0405fdc84d72b04046ca83d72b0405f9c85d42b040468a83d42b0403e8763d42b04046483da42a040323ba8c72b040321ba6c72b0404fbb85c72b0402fdba4c72b0402fbba3c72b0404384f5b83c72b04043683ca72a0405f7b9c872a0405f5a9c872a0405f3b6c872a0405f196c872a0405efa5c872a0405ed95c872a0405eb65c872a0405e994c872a0405e774c872a0405e564c872a0405e3b3c872a0405e1a3c872a0405bf))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x425508601421870b079d084241a9c842a042e003f32e5067a9c865a040626eb9fd8b0407efedcfa8b0405feed9fa8b0405fedc9fa8b0405feeb9fa8b0405fadc9ea8b0405fadb9ea8b0405f8cb9ea8b0407e1dc8fe7b0407bfdc8fc7b0407bddc8ec7b0407bbdc8ea7b0406e6db8ea7b0406e5cb8ea7b0404e7ba8c87b0407b3dc8f76b040769dcfa86a0404e1cbae76b0407addc8e76b0406b9cb8e76b040761dcea86a04073fdbea86a04073dcbea86a04073bb9ea86a040724dbe876a040722cbe876a040735c9da86a040733b9da86a0406fccad876a0406fab9d876a0406f8a9d876a04072bb9ca86a0406f44a3bac876a0406f2b9c876a0406f0a9c876a0405a0b98c75b04047bbac875a040479bac865a040765dc8f74b0407abc65ed4b0407a9a65ed4b0407a7d65e84b04073ddc8e74b040668db8e74b040667cb8e74b04077fd65e74b04077dc65e74b04077ba65e74b040731c87dc4b04072fc87da4b040775965da4b04072bc86d74b040729c85d74b04076fc65d74b04076da65d74b04076b865d74b04076965dba4a04062db87ca4b04042fba5c84b040763b65c84b040761a65c84b04073f965c84b040427ba8c74b040425ba6c74b040423ba5c74b040737b65c74b040735a65c74b04073365ca84a0405f7b8c874a04072f65c874a0403f7bac864a04072b965b84b040729 (cond (Nat.blt j 8) 0x13849f72b9dac100e75450418d0851f42e550e01b9c875a041c0294fb54fdb82cf190a810a673b01bb16e568d1fc1d41d8fdc4bd2dc26150e01eda854904032a1501366675532635601832643c72b04032951c16773ee35bf4d899acb06edcae74b07b7295241edca8790403729541060d960ba543804be7b7150a4100ca64205b12707700dca65043f0ff12b8ef9ac41e1cb41b2cf194a8106c01af51c019819fb72a524106871b0723bb07172001aed1b8190195493b7294e411f1a53c72b05a0603b872f6f36f106c6fd6ab1b653ca65c73b06a571cec106c5e20fda658043f6a560124eda9e74b04b06d01acd5a1199c7403b71dc100edca5043fb69a01703f72960158188f22c6f132c63b00a954104d4e53ad6f26a01ab0635b9064a96c74b045a99dd8c4d98ca02e9482017226e252f2697190e811025908601062063a5c842a043e80a64d72b042e990e01edc6429056011acc9c29697219281006c4a8daa80203f729a014337f75ea5bf21b0e16b809542080564b646e37e005432004010c81c166f62bec74309044f4250ced56780ed58067b0fdca98050b6a5720ec16b100c8730043f71ce014e0a95c72b0490fdca3805b942548420118bd594a1c6c10ba6538068f194a81bafdc6a04eb4063d2d1f01c004b76205e057123ba93c72b05290db1afdac58ffb71d0241a95c74b046 0x10ff01d958c1ac57f13e03b83bd6b881d898f81ba419018fd4643ea2781a427677306d76f3be36a3b86e10fdc638052cd2843faa4e010c6521804e8d1e7aa1d024172d521740b0407b57ad3ba33e6e343e7806a4062cc352907028b31dd85f45e54b50f41edcc08dd00a006e47b00e7645053a93f03d1b943d9eac3a82803ac06a6064a5ed1df83cd2fcaec18f813d66d5ed101e45373017c99c98a13c857b377d7774be2ba2b8b4ca83a044edca1a902e81dee72196815ea3700b952180407376245ee4ea0e00e146217a5a06a30a652206d06e0620a90ca543804e062ac1a002550d0100b965406e571cac1b9ca85a05da85c41bd4850c4ddcdc48ad52a1c6817230fda5380439ee72996810954108076979d2c10e6edca64905c5a577a0b952a641a06cf294a8101ca4e99ad59812f02c82cd5cad0f1cac15bf6252418446ac62b0743a307577e76273c5ab2a123d63342700da96507b6a592416f807f0bf07d017c92f09283144062739b5ca83a04029088d908d1cb401ff95a874a05e63213c3a22405ed00cb6410402d90d8172c37767a1fb6a552411f80fda93804dfc8b9c643a05cbdc94cf3b6a1d2415c7dd8ac4d4dec2e594e01019f0190dcf6a79dac172b4be0c03736a25f32c307d076681a59e81ccdc6d7190e81729018e4183b00ca65604dc19fd2f96a98fde9772b9d6c1)) (cond (Nat.blt j 10) 0x1061f1f85fd59d95d0415ce419794e0466183060d41833060bd0e8fc0fb8f81cf5cedcc4e1ea1f0220401893c03a65aa1d68100187a7bf6744be1fc7f3065dd1905b95c8032e0cc100b873005cd4032e1c4115af5a843fb2e6012fc7ed3ea7351e44fa1ea29c00b9651053a4b3f37a60965218041e807b97ec065c10f401d0c80143e66c4b643273b7391f62e80b96438042f8192dfea954904a0fecb3807b2e5524117e00fea8505376e3e94ad07b2a511dfb2fa1d681072fe87409040065952f82e5d4a01cb9e87b0406614ab7b63af0fec938053d0ea9ec4036e4d0114b1731710fedb680437258e01b6dc93a05081ed407603e71b2faa4e8127a0fecb6805c80adcff5ec807a363853612c6ef6a066463a12d5ec0f106900fdca404194190d10193a4a12b72b51e17b67b04273fb3a70aa6fe7c9dc69fb72a1241fea8749059ec02fc7e172d6467b33020022b3171017a803fa9d41fe74329042d8300fd41e5bf8022d7290e81843a72b04ef890b401dd9dd1b898b54a43fc4816fd960bcdee0fcdc883a42c919d9cd985206585ec1eb9ea8bbee571cec100b543404aa6d72a4e8167e716a91c8db5c843a040210c9c1ea84329044a2d72a12810ac3a62682ba3b096a874a04032a540100ca65006d7258e817750e20fdc958043f719601dc9e76b043914bc1b80739062a53b86e026108601 (cond (Nat.blt j 11) 0x107b1c19ed5345384ba2724623761e40629c18674647af57426407c09fbd1b9107d5640a60f6060840060d89c478c19ec007421205bf83cd5a9ffc3d01ed0a972304ea1ff92c1a65e42b07f90842410018ea060bddd1ec418635e20720737a706c060841fc35c7f0b07426cb5c874a04bd5cfd0ed2b52bc18a00653479c0772061852a0ca8f060fc1a9ecdebd6a9823013c1018a5061bc186b6ac3ac94b863a047863e72b0405a72297b87fc7ac060f97d42c002d50c010f47decc197600cb6440403b2d9412a0192a1ce9ce32fa196814fbdcafe8b04246401c6c18766b775fe3a1bdd2c1006c4627ddcfea6a04006080183447b7a26b55b31a91c1f818b40607ae2fd00965360418311403b2a04172b22347d47f1a11260dc6538048e0b9018c7a889828dddd363b542a0407fb76060182f47677f77d5ae1a40fec738041a4400fe87507aa3f9ec13a10680f8781942ec073c6b651df5e95fa5de4182b574fe7532904498494032e98c100cba510402e94d813dd8dcb9900ba93004192e14d8cbad0cc1830cbea65a0418635bc0770bc1d0c086a4282e990a01ea6f74b0405a312b4e3fea870905bfa52ea0e8146b060a81cb2d79d2c10b54218064ed50a81060ec687dd0842410ca842807aa3dd2c101ca95883d4021d5141063f1dc81ac2a56bc1a83e83daa179d2c10b50b22bcfdca879040 0x100b8430065b210e81063802594c601060bd4ee10a81531870b0610a9c6c10963108041508420163b421a05bfb2d39cac100de9ea0186f268063061063cc18b524a7a665f9402e550813f9062f872bbb9c874a04ebadb21d281062a13cc44ef343088cc03d200dd5e8c4aca0ac013d018233c389ca93e8e7ba4b256c0018773f3062e13cc18223732616818aeecb95390402e5940177d063a9a77f06089aac9857c5bcc3eb2e79dac1472db9d2c1cb9e74b072db9cec1061f93a44242202edc8d3cc77b34ab56500db1de818614e41220b64218046ac89829c2a02a40a94e72b06a5b9d2c10b94218042e590a016fc00f9418aa0fea9580503620e04eac96e74b042c4006198deb2d79cec123100e732505b8800a80af0fecb5804dd8192656023422e6aa060ced4f1cac1123062d8ef43e9badafc18a20ed0e800e7425045e80060f9bcd7c479c1942f018727e07dca4a0819f653d0d38c9f4dbc2ec5981868371461061b02d12dd69dee82dd6b4701e881e83901e44888a98a05c05bc000ecb95052d819f353a4e027a1635a40818af4b47b70b45aa100060f0183b067c82913854e49e429419b10a821c95ef857f40fa571060983ec48d0bc37254e011fcdcfea9a06a5790ac1206001837067b82812f54d49d428419ad0a40750b6491b4ca42a03fc18220a60f70a70018697a57707366fa)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1064f86895ff2a39d2c12763e80ba84280729b9d2c106089800dca64043c829d5e4180196e7772b0c64e72b042a807b500ecba5045ecb5329054e4032e95c10dca538040064ac192946a43e7fc0dca95806a5b20ec1330ca9e76b0419202bb6a90018ed7a26a02760f416b0b00800ab080157a97b93f0196106494192346443042e7f67f47ec2f42fa32a0818a55200e70c4f16b80063b1fd41aa20b816b1aa5ad0b96218052e9a2ac0b20b8a96e42b042e400668818e767a12a12b060fc187506b060dc1a6b08193f064f419394f852812c2be2245bc2b475fe05b55995a0cf01a060643b63b46b40660018e606685e95606a7e7067e8187467912912a060f8680288032e10c100cba550402e94c81188816e1fd118819250c18fb4f45641282ba00b653204abddb41a2d76116819bec00648d09256e10e811ac2b795ba84a05da85a4042b523063d80065e018bd062f94e802590d81063b81e8eed0fd9bc3fc4801834727643b72b041a82590c6010668c18340dc64380402e98c0163ba72a058ee10a814f96e926e1f322d64ca82a0402d908c1821a70b05643b821a04183c00196c3ae5419330dc965805dd5ec5eec183e6630f300b8530041a2600b9643050a45865ae1d28196c874a0548c18ec1e96e52a3279ea74329065b2a128113095ba74a04be8bf986f86760608dec84cd96e10e81 (cond (Nat.blt j 14) 0x13b13737ab1ba23c06bb57cc82f6000190c9411a393a642a04dc0197b1b7277017ac18f40feca3804824bb8ca8cac1a347a666e33e33c2f206ba17c0c8818fd1f5fc74329050bcc90bf4bc0b642870b04f985c52ab71b9d2c1065d28f190a8100196a065a01f9ffdbf4bcc5c47a01ac4a91fc1a2f7a16693377b3064f119d412b061d419e00668819a02247e94751f91fa322203fb296010feca68043fb2a6012fa2bb2ef2be062c69931cac15bd4e30ba54280419a72e22712e006fbafec6a0400659019610658dfe1bd8bb05a87841dc19048d1e1de81a287ac124066e4cc1b80d92d7218e810086327058861c2c17bf0fe1a6065e07b01976060e40329ccc1ca5e73b043729520114197f4ba4a60b9541804954a621a0729b9cac1001937064e5fb9bb0b885806dc1b5a0f946e6384363266b6061901b00372a5010a906976f067f5e843e419ae1f21e71e82f0064a9edc3e85f819701e433900c7425046d1c88792d72192815b926295a643a05d0dca65804600ba64104f0ba4218043fb6d6012ad772928100fbad931cac12a5b96c74b043a02e5946010db96580596908681dbfec9a072939cac10fdb65806db7292810036d90e010b7579385bf6e7b1ac1dbfec6a043f6e560101efc19bf06784197e00ecba304b00edba704922500ca873057cbb2a1c241062a8ba419f9060fc182f47b 0x10b85fe653a72b047b87181a780dca968043067ec02594d015334e52ef018a8bb9af019b963ba82a046a0196043f1e0005ccd2ed23306ce8006791ddcdb47ac18bd1050b15f7181aa526122a3036e3eca8749053d989819f1003ac79818bb00eca710403a9c8c10ad5f30dca638041981aa0066c52f12e06871d39cac11e02e60e30e443747d5819f0298ea10a810db653804dccdd02ec1a2e0fdb93806e4f1cac10003b72801064f01a770db9538042e550a01b9dca6a07b2a552412bc612c4ac80066d0197b066c553b406417162e064dc1a746f607a1d60678c398372a5201141a2a067d019f0531527523063941c86a1a9c2dc1cf2ba196811f70e027953a621a042e54c6010019ae066bc197640ebdf16cca6e73b058a019317603361b428e4a800a9543058bc02990c015037290e013e73a94650a37e16a93771f0064e08c2e571d2c1ca5e74b042e54c2010b653a420a054e990a816400669019242dcdccb4031d8d4100c764607b1d0ca412ba064bca6a03be0019a0060fc196876b2b200e762504e8105fa0648db8802a595810b10dca9380403b2994100cba6705cb8c9068803b1c8c143910acc29033b73794356793671e028192822026206690fcd7eee7194e8101aecbccc9c2817f44e807622a937800ca6430440c02e995812f03242b45f85f62f2062e08f42906ed6e99a80375)) (cond (Nat.blt j 16) 0x11f90fbd86e73b048c03ec90a40ac00b9536076fb2a681062d42e4c42010fedb48064e988681b4da63a0769b9cac10018e77bf4336b14792fab9d865a04196c3a52e98e8194ba53a076fa196815ed0db5318041f8029edfb2bddac100fedc60772bddac1062f9ed90a9aa11c1a80da0cec36d50e01a54c72b06e7729681dbeca5a043fb6e601001a230638818b87b63ac22a2a11370ba068dd9f819a76110a939f89aa32d94ca41006532505a88da90881bb93bd0b20a50701401950841677eca642904206b90fb01868061f81a777ea0a93313380ac37a001abf1225fb56f0a8068f00066ad1919e019a106af8e802e452a33eacafe76a044829721d2810fca538044f404600b5064b19d0197d06ae84841c84a18f81d7b2a1c6410fc6ed3e523e061dcb805e418d90a1c6c14f200b671065e81ba0065f81a387716750a773907900a653204e904910c9bd0f8819a377227b061d04a01b81a6707993a542a040067cc18a87a637c1fa2711270aa0689c866e065dc197506ad0032a0cc106ac4037298810fa4c2f82a8d881b2b538670672068cc1b791f510be03d4197f4ee06ad8ef8031d0d412f8060e5db49d8186f711a41a62089b48d92bd75560ef005f4894193f227018c41a200096434054e01b6415a0019ec066d199ddfcdd47cc18e5301aab06ab41b8d56d3ed00ca823041f14643d0d (cond (Nat.blt j 17) 0x57f87d1bc01ae90ca531804fbc9d0192d062bc19eb094310804284006ab81aaf06ab1c9419f872d06784183d0fed768041c6b06588186043606cfd506dc818e45818f606c8c1ae506b8c1ae100543260459c192f064ac02550d815fe5f800b54310402950c4100d7325058b45a16d45a4937b0d95418045b2e5760ec10a35836e992010dba41806576e8e815ac66806acd068c8281632870b040064d4806d9418e96f7067a90ec1f81dc182b0780640650ef09ccc18c0063e81934060b1281bf939819b20cf4836e9520163d164001a01e81aae535cec106a0b941080652988681001b34069e4192e6f00678d0d01dc1c018240710e86f8066a8182c2bc2bd067c41c282be17d6a45ea06e06adc1864001b3369bcc1d9bdc19ab763064b4182547900cb863052f9bb81b81b3c062b81866063801ae16bf71c42415c6d14ee94a8153b862a048d5ae40294c8c100a5421041ba4066e98dd8d458bb6ea1e410dba3180436e90e010dba638040298c48162c2818380d95438042550c20109543180767b2d68143a621a043fb64e0112806ae50e88428193dba2a05bc0006af01aa612554b863a042d18c61c2c10953108040069841a3e00653230418f406c9018a8a63c72b0418756b96b5066a0fe5c55fa5600dca92043fb6a6010ab0e0481aee066fad531cac140182606acc1a79069dc18ba5b0 0x6576e92811ac6bb31a420a040db5e74b043a0bc8006ebc1a7406bd1f0615c19a906ea03c950eb0629ccdcce01a6c3395391b0081b2c779775062c5c941cac070b81a21741a761e12e72b86c1b78069903c4bc439c006eb81af3066a018a6336337069acce18e019fc66c067f94d1e06e9c3c540ea76e62c63606da41b270c954280419f362766f531070901b341e81e206df12ec2ec03fb2941101ca922806ab5c9bb6ea02412287b33617a5db9e87b04c014b49d49d022a63a12771f206784076a069e5d8819a03382a4770728068b87c40069b01aec5d93d99419a106e803a8d0e306e901b7e2f4452e5000ed8730773a1d68162f0dc54280419f26246b806cadd981a75241b3f06c841afd62c5f0067a86e54a13d86fc78c36d8860106dcb6e7b1ec14b07aa00ea873041aa2721fdba80905de82e5d0a0100b9744041c7b27a26a065d836d90a01001a6106b842fc2e12b8197606dd403fb214100fe877041be628c00875350548c5e8706dd8b9803ae1cc100fec7504186f46500c753505d81cf1bb01c7306fd419e8068f46a0ab89fc36d50a0106cfb6fb1d6810b6018c419e34f906ef42c0032a1c411e86241fa06bbc799cf02f41c6f002d02b427894a3001a3506ad9cb019ff065a818624b67344fc0678819e606fbc01d94c4100753270401d50841071a82c02a45fc032995012f0))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x44a8fc2d76192817e506f535067b418613fc3f13ec3f4065e50ca1c2c13f14f906cccc8c4fd4c81841c26066a93d6a4f5cac17a112547d22d27123122ca43c72b057eb69b9d2c1b5da43a042e994601b5da63a076939cac10fd95a421a05458c82810b95108040134067ac18c192506e8149d5060d41b28581bfb065fc196d06b062cd4dc2841bea07712d7b17b706ae81c70069a41a634f26f35ef3cff8be86806c06a002e54d011a02221b90f906efc19b206cfd8c10d43e83fde924ea10a810e493a821a043fb6ce01222064d4706e80acd4d88428113bfe842190698b1c6c11bfda6e84b06cf698a810019ab4e41ed536421a04d883de99320ac1b5da64a043dc0066f550609c1ab6741cd2aceb95e418a55297a956f068ec1c627a306ab04a04981afa4f9201bed065c418f7064fc1bbc06906eb01a78125072b1306f181aaa0fc1f3102e10a1da52fc1b7a066e538036d48601b5c842a0400dba5380457755bf6e31a017512e1e52a5001bbe77e06e94bac1ba71201217a4068d9fb819b86018a052456a070f41aa7065d90063c81b6d4f4fec710904182106bd3fb1d0a4106f98196a064e02ac1b08fc2b8b89d982bc2c5b9836e996010b15bb6bf17c145c47841b722a112a5fb5e90d95428052854ee90a810b642a210a042ddea02e400bc0d953180400c84001066b52c657219281 (cond (Nat.blt j 20) 0x1276d6eca4a05d841804c0000cb96706e5b212c126e4f2001b7b06de01a2f0a7061e41b6c0af5c1941bf0067f430f356d068950d019f906eb81bb217856b07a070fc19e3066c4395bcc9a85dc1cac610a47950a9bdd4c81bbc42742442c098ed88dba53ad2dc9ac799c26f789c4184006ddc1b7a177068b8298187806dad5a81e47634249a41cab06406eb43901bb10ae581bef067f03c85d971e46f642656c068910cd0a01bbb42342b066c1942953106ff4fc41c64067e1be8035d0941070f419e16f106a8d406e89d153bc9b10ad3b2a5b5d2c100b9636052cc4eed8f1cac12a62667977d975c01ec41ad2c4984006dc41b74263781ba70be06eac2a1006fa419f60ec170446f9bc01bb5068a01c25067c8cc418f0574072948c84e908127f61c28019aa061c90b508908d4ac8fd3b829908601069d4d30006dbc1b72261701ba5068981f8187006d8c2981be7067c0ccc1ca30bc06ea4e067d03a85b8f1bc6ee06ecdfbad7250e81dc9e74b06d7724e8107080cb018eb56f22d1353fb35fc6d7590e810669109cff0ff5495bb85ad4f81b5b981a7800ca932041b6606af802a58dc14bf93c821a0504e1ed821090699360ac1d64e72b0538aebfb5a81001b6306d982c1006df41e803fb5d0106ee819e70bd161b95d73b046b9b801ba5233067e01bf506788c841b77063815901c75222 0x41bb43a45b5069b41bfa1e05b30e207491cec1c76da8e74b05a67a06bc003b2a10173f0f0070892b0806b857ecad96a463fb47b3f9001c7a066069d03b018be0aa070d51e4bed6c83d01a3e76606ec4e841a6a738076a909c1bf7067d86f46d81d2e728060a9cb81c214ab2a0688070fc03b728c13fd16e0ee181abf36b5f906b9cad10a569cd9f6db9d2c1b6ca84a043d6a139cac1b6c842a0402fa2fb463001a6d0e55ab0a3070b81a630749c3b41a3773f72106fe937271b6062dc1baa5a90b86794727310768d0801bf0067bc1c79454495c060d642180657590e81060acb0d964380767b29a81001bb3069a0196653c07e06fa5af9a722071d07881beb0e0071e019fc062c81c2946d72c2d3f49f0c9019ea075f8fecc355ad6981a3e074883a01a3273a6fc06fd4e1b106e956902cd9d0f40ac05f0aa5706ad111630dba5180596a10e810711a806f94ac886701ddd0aa0259442010d9651805468c8281d9ecb6a05dc83fb6560112a004f58e01b4d38006eac1baa45be41a3f064f41c6b1b907506f882dc1c6f067cc18a907081191c8d4cc02a594014f32722fa067801d743f100ca8430596a10a8153f57a068c81cf60bc06899cb9bc01be9643a72b046901b785770a6667feca879076fb29a812a116d27a201aa595ba83a044cc1bb7361db5e73b04036d94010db6518043fb59601)) (cond (Nat.blt j 22) 0x4192406ae01922060f01d744c1c3d061f81ba7060e8d981bbf134edba84907b6e9524138c0c1c75071cc187a060b836e58e0106dc18fc006f8ca00a98430418ff06acc18fd072c87f04fc6073b65ae94e816f2070bd194182c06dddfb0446e0087403058a41a390db652805ab80062f52ec4cc1be6627064a40241aae06af9485f901d6e3ae57212c1219840a041a34001aab072a87d04dc606df8196b073fcaedb9549053f41d6a01b9c1aa9063cc1dac101c2e061bc1ca81f21350cb9538048f52f18c93edba01b6f061b01c67092d119018a8125130001bbe46506484490006fc41aa6066915e9da81afc13c126065b97c83f81a28063c02f01c67070a41c27062c12adbf01e0929cf929002ea540106bdc1af1dbae76b04506a8969ce9ee7210a81db9e76b0436e4860100186806ddc18263a2562b9c864a041827061b55940076d81c2b5a076600a06f0b3070807981a7d0f50639c1bba5b90e8066cd2d0217806bbc3a5b8da8c186b2b4001be70b206ffc19b24b3101a7c065e95c01bfd6f22402e9940106bbc1b43ec1c3c06995d9c7903cc18e506ee16dc39819fd73f06bc41ce306ca4ca0bb4186906b9d5f9584206207353d2ba53a2bc1af00a620378430060e80071fc1be506f901a79065dd5b42bc1bfa6ef06fe03e41c3a0698ce881ac18c036e94010feda58043bc18e147c2fe (cond (Nat.blt j 23) 0x54e908681724060982c05b03b654e01001c61181af607106fa418e03e223f238071ec18bc073d468819b6075a9cf874fa4295f8218b81ae07e2074981aaa069e01de906fc41da34fc008642704c8484a8073c819b9075ac6d01ae35683bc067cd7a41bee2714e73342b82a75b72aa2f4073a8ab0c5508281a65c82b048a17b48aae9b5cac1001c3c06bc41b01c76062dc1cf023a17d06f9019b107595ce432594e014f4423062e97ca5721d281073fc1aa300542120419ec5e206f9c9a8295086016f50ba5218040294c8417fb06ee97b1194ae81ba64bd001c37065071bc18b006ee41bbd062d024235ec077b54d4006fb81901ae92d2b08c41cff072e0272d064cdd9d9cdd941c6253c070f818ad061d41bb06757292b84b400a230072dc4881db2063071b418ae06edc186a06ba01ce723117406eec19a8074f01dbd071d48a832994e015e156266f069a41a21064c57fc1c2400a874407f9d086416a1101ca2071f96f41871b3c842a056f41ba1120b3d652a043a59f405e5063b00210c941070a2e7210e815e5070d4abc3e00681c64062941bae36d06afc1cbe22816b06ec8197f074cc1db42211c1971667702994c2010698019285fa5f606dfc4980150c081063a41bfa06ed84a01869fe7430905b901c7967821a540a056f8182d0dba218040516cc206bb46dddbc1867070d806fc 0x1076941cb6063dc2c08b0b98ef80071ec1b300ab078941cbd070a49e49c81cb5063d81d2f1bc0708c19f007691de01854d118c1899a1485bb03d019c3dc1a6a073959b05e81d6006b901ab2068b9890ab01bff2f073814fdc2594c2015818f9078881c2a17717653a842a05ce98c43981ceb53a210a048c88d01923001c770a7072c418f206cb01d2b2751b806ffc19ec07681dd1d53043f3f3068a98801c252a8076e418c18f6078841cb926e074a4fe1f06062e5324bf734781d3c66a66406b80fb41af62f6139cac1200254c84153e0d9521806e57612c12700c1d34a84c72b04ed08885bc5ed0060d40074b01b267f2102841cab063b01d2526f1b206fe419e6075e9752a4393ed2aa7418f02684b020700a8425042d883be67748ad4fc09281bea001d2a06c901fc1bf7063b8fc09b49981ca9063a81d231b0067901d7876c554a10dd899663c06bb9fc0032e08c1077e01cb006ff1984f925729d281074c81ab6552d41daf5283e92a6341cf106ef49a8800cba81041d2d95ca84a048edca709042c210a9c2c13b76702cab8fa6d971cac163b821a041be1001c66181cea26306ed81afb07606fb818e53e726423d0728018e1073e869c19bb075bdd8cc4ff42e5fd358cc1ae57e7074ac1aaf068d41a7d067e57bc1bf42773dc8cf8836594e01441ded06fd49ec3864eea0a811f4161160))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1301d78078fc1cf70718cab0284ee5a894ec3d5c985065d9f069a18f8b981cef66d74ef018bc2650b11b20b0772001cb4078e0ac8280391ec56f01b69075a07d41c3c068a41dbd0e8075809e4b075df6a3b1ec1eda8719041cfc1b1078e81c62064c53634eda870904d944b40255090106c0698d8e41c3e2e1074881cfc63d3602bda82c71b058f5da9db01b02e994a010965208064ee94a8123c76d52a210a043e01936265267001caa07594aa0a842e81c32064a4b62c1547a72e3072f16c81b3f068f58cc1c382bb071f01d81d3e7c3adb946e81bfa1ddb432a102014e34ad008420105ab7faa082414bb06463f073e40071e1be5daff9d08241672003073d87062c508c1a75679073bbfa9c4241012eea10842414bc3ec6a806fecb99d800072801d3b282c01cba063ec1b35074d09f87841c28067d41da977d0665394682b9072c81a33629070b8ac41c7206c078a81ce2277067069bd9cd9c59b41cea3f617f52651bc40329c4c13bb0c3892f94986bd50748c1bef3fe27c3ea93b842a041bf8073c1cf52dcb8d2e5a940071f41b320ad0789c1cbf070ac9ec9d01cb7063e01d311be0709419f207699de818d4d91941919a948dbb81e25070b47069b0a9c1ab4070841a306262ae6335a5074f8c843d83089e81d212e9071732073bd8b0cb5ce0006806cc41d3027a1bd0ac0709019f1 (cond (Nat.blt j 26) 0x437250e01560063d818f406381df81c61070dc2508420177972506bdc02e595815ed330065a82b01e7d001d7f073901b79075e01a77527528070f0b882c0c0678d4a4fa04947d159486ad081d38074d8193d063c43941c34723001d7e0738c3cc2bcb2e106de01d7706788f9c4907cd59076ea328067a01ca9069d949949c1c3b528081cf5063c81c3d062c9dd87f01b20280075f41ce20f2073f0193d0ae28b801b77075d819e13e61231f256319aaccb01c760768c1a75525526070e949c1e6a2f60608c1e3906e9ee57292c1062b019ee5f4edca409043d61d6902c1219750a0400ed073dc193806dc82a452bb075c419bc3e10fe1ed53e6a44a5075f98b579019e20728c1e6c1ac5352ba078f01da807585bc018bc7f05a05e5074ac1cebfec95490419350ec963805dc818ac06be0fcd886102c1001cb90a50e9071841938079841c690798c1cfb2b72b006db81a6c6620719ded8ba978418da298ec21a82b6074f5bd1be17d81af006aa1a98c94db54fdde9ca99a04c9dd02b41d2b0749d998da599c1c2b0ac174730003a01c60064dd925ed57801d01c660a406db41d6c2b61f9068b41de1079881cfa2af0ec075909f4f075ecef04d076a553e729101d2a66515998036e4c8127112476c66693a652a043a01c2c001cb50e57b25bd06da81d692b31f6070f41a2a076f83a41d6127a 0x41cba076d1e1307f17c184021509c107377877006b66f2f306599ba9106bf819be06be81e77071c1894cb58bc1d1ce003219141ed8f76b04197c073ac1caf068881bb052a871a058c493e66791b2bb5da81b9ed76a043b2a4e01064ca9d76b044001c81806ca5d74b046ebfdcaa046060001bcdebaf76b07fb5c42417614b5c6c1b9ed85a04006a076941af80768c1d7b065071ec192c34e06306f99da01da7075fc193a3dd81b63f064d9ae81cbb075c50077d01cb506aa019ac6af2c196e060981ca1071fdaf2ebb21a81baedc6a0447b27b666ebaed86a05ae3fb61c641001941d76060071d8192707681c44035d08c1baed76a07b23f5ec1fed4209041b333e166776f00181b06f99ed83ad94e01072a81d7a06bb41d78075c01c70064840321d1c100c874505606ee5cec1d7a075c8192d0edb93805cc8d631064a1ab01cadb3c742a041d7a3d5077edab5efc3b729a0153cdca871905aa98fc63c9ebfdc6a07aff29a817a1ca8fd7b07f5d0ca41014305cffb5d0a4100fecb405df83fae4e01180401d37065b81c7795b874a057c83ae54e01feda879047b9eda6a041dec07088197067e7b0778b9eca6a07fb5d0241ca8ed7b0407e8075841966071bc1d6306ad97cd6e0196c5fd06ff97ac02ea1cc1006076901d3d065881d3f065901d61065981d3b0678819bc066d8032e1cc14b0)) (cond (Nat.blt j 28) 0x123a073e01ef9077f01b6f6b6066b4025949810962108042e81dfc077d019af0a466f7b5070edef41941cf0077f81df0077e003b6a1410eda63804a0ed8658041dae7b61a81067fdcb42ac1b750aa67106fd45b3ca62a05e62a841a07fb2a1241001de80b2073a01979078fc1f6b077c81b65054310804183a06afb71d0c641066074981a75002d01ded067c81dbd0095302042b81c2f07bac1dee06d85aa198dec41de407390197506aa41eae6ac4428c1a47101d64073f81a27068effb5d06410667fa067b3c852a0400b00ab073841de106bb9ff81b6c4403b5d141665862d41b046002b41de4067a41cec226073881ee5077a01b3b6a263d076f82a01cbe065bc1aa3073d81e3507d841de6067accc2e7b5d68163f5d4ca41753d41b041b6806cb81b7c660073d5ac3fb50424106b9dedee7b21a81067c87ed4b0509c3fb18e0107585be003298c81dc74109041828001e37076e819bf073887f01cba07e072d01de2076d01dbc0720c1b2306dc41cee6a906af41aa1ebafd8b0454c1e62181aaa6f4001f01de0070076e019bd073807e81cb806ff41cb2076c81dba506b3c862a058aff61886410678c1df2ecafd8b05bc0f0eca638041aa5001cb3078e81aba73a335074b4d241b6e28007b076076e01db0065ac1801db606ca41dac072b0193d069c41e7667406fdc1c21076c819b7 (cond (Nat.blt j 29) 0x1001e2e0f8074b819bf07a941b3f078d01a39074f01e320edca98042b5dcc1b320ec07099b9ee7b1da81003e81e2f067a81d75078ac3d41d2b066f01ea2071d81e3506ea01e31078cc1f326ef06799aa9b7f8713067f81a2c0f406f906074ec1cf0068f01a3e73f101f01acf061a01bb6079b43c82e9ac02341d02ac1cc3a800f307ae5dac1db4062b7f5d042410750ba0e3061f03883b83a000f70f107adc1e30073b41a3b769068e54ec1e3207d06df42ea10e01075c403aea1010f0078c81e2a067942e9fac3a41c717f3078981d26066dc1e7d078d01ee31c1daa062a771d086410e10b6061e02ec3ab2a35d2c10e3fd7421907aff5da81003c03ac1e2d0b507ca01e2b06df9b95a81f983901c6c7ee078841d21066c81e78078bd406ea9a984081dab076941b42f41874074003bc1e7906abcadca874905407f0be003b41a2f7320e8071a41f25078a01b7b6e267d7eb077f81cfe066bc1e7507e85807891e863d42b043902b01c1ff0187006bc160fea63805700feca6042e81d3b063fec87490400e80788c1b766bd0e3078941dfd066e02b41df9073e419aa079c81dff068901d27077dc1cff26123fb608641fed87490428403b61d4107cd01dec074d9d0f20ac10bb081d7537706ec81b400be073d01df4077f01a277346e9060b43b718e0107b79cd01866001df8067f41d20 0x41a34129079d41d75068981eec073801e7d06b069f96a0d081df913d07106188183a135001de4163079e81a7f079b00258c081079cc4f41d73068901b38076ac1e7b06a801da900a953704029d4cc1075fcae41d77079f44941eea072f01fbb06c801ec1bf806aa0f06ad01aec076ad006df8772b009652404183d060d428428828c40b70b90b812f00eca85043bc3af72a55241001e6d137075b41da706de82f42be98b506c10f50a10a27ad12b0a5004e818f406db8f0eda93804f001db9138079b41a28076cc1e69133075a419fa07b801fec079c41a763bb06cb81da1dc75319041ee1079b81a7357a075d81e66068ec4c418c1d78074b41bf7069ed10617220b96308044bea5b1d6c1063bc0194c08106f061d81bec654dd0428100ed985041943b658e01b3ca82a0470a800da41306a0b506c1753a41b041cbf96da75a07fb69d241001e3b125074ec19ec061b01aea06c801d730798c03b691411c1ce3da75329040127079801e3c068ac4841cfd069ac1fbb078f81a6356a075a01be7076893069855ac19f7078e04881d38067a41afd075c01eaf0728c1a653aa07b841ebffd8632905b07bb01e79fed42190769d4c641081db90fd4418220f5001da6078e01a27078d03f81d34067941c7f078e81a3f00a8743041f003b261410fec868044a444c1cb47fefeca74905baa5b29d681))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x41f290ba103945bc0076d41dfd00eba85041eb6201ae107f91507ab85e01dae068fc1f270b90f10ea13716d7effeb8749041938001eb41c5d81eb807f885801ba9073dc1eb6070a5dc040bc0bd181abf06ee41eb206adc1dba2f4076c81eac076b01a3d07c9430b70e81350ed863805fb02ac017907ac01ab5076e0bc85d01eb607f804f8186f16d0bd141ba7073d41eb40709ddbb2e5486410b90ba0c1876076bc1ea9076a41a3a0e9082a8017707ac01abb07ab81ab3076d8bc01dae07aa05c81da8068e41eff079f81e2c16e0a40638c2d5fa41c2d07cdc017607ac41c2476b17107acc1fbd13b0789d0a41c640e30ff005d45c01eb207ef04e8186b073c4187307a981da6068dc1efd07ab81ab3076f01aaf5b90df953079f01e2a7380a21697ee7448aa575d2c116c16b001df817306ab56dc5b81eb007ee84e01869073bc187100b9837041da9281ea30768c1a3407be81eab06ac01db90a0981ead070802f41ea1069b0599aa95d72b06a5750ac1071e01b05a0b0fd6f151fa6a5720ac1a95c42b0403fb29010b9070c7fb108641076f43f6e1fb12c10feb83804016907a881aa7076c01ea006a941ea406fdc6065210805ee01a7e068d01a6213b73d16206a891076a41d3e5ac079c41aac1dccc1c81836863d72b041f01c6f0630f3a95ed4b041c6a6e7ea8fd7b04013f07a841e79 (cond (Nat.blt j 32) 0x10bb07c841b620a50e9dca4219042b0294299d4e90ac112c0a90a70aa0759801b307ba0c06adc1ac1ee41ae077901a7506ea41dfc07cec1d2f07bb040a0b81b73071ac1b7b06bec1f75075addf87f418b10a10e60b8164060a83fae1a0106bfae1fb52c1129006c01eeb07ba41aee077dc196e06bd81aea5f407b94906b881ab407b846ac1de1069c81f38074b01eb7079942f418294eb0b54bd1a34ed07bec4062b818a65671781a407af41b2047d1a50096426054883c41c791280869c4ed4b01c7b16e006b86a41dbf07afc6945885183d401ad07b88606ac46a01dbe07b901ae9077b01ebe07b9802ea58417777ea06bc01b3433f07ea41da2075f8b1a01a31600eda6580729b5d2c1a62d71b043c001a807b841ae6077bc1ee3070d81dbf1440ddcc1af006bb02823075f81d7a077e5dac7fed7439045ed406f001ee1070d03081fed06af019667c190007ef5de9cd401a417f07b841feb169076ec1ebd06b881deb07afc1c3241de447f4069f86e2e575cac106b941cab075e6ea3b5ec1001ebc070bcd77617c07af81fe816606ebc1cfd2838838cc081ae35e5006801eb9305ec1ebd07f9c5941bae073f01ebb070b9dd490e10e22c1ae407adc1abc076fcbe41db707ac41db1069881f2807ca86077fc40c3c4207a9c1e35064f05dc2b5fc82f84e84ec017f5c1eb017a076c01a61 0x118407fa5ddc3ae99601072d41969436210a054f41e3d070d8007bf81881aed0c1da1071fc7901d6f07be81dfa06aac1f710a1f41f24071dc4d0e078e84d4196b07c88282506cac1b2d62d1ab4b600eba64054ec19660079c1ef81e2077e01aa907dbc287b07c881c75132301e3813307bb81efc06006bac1d633c18c18e507db46edef01af907bf890ec1af1019bfaea1e41073b86f4a068d93c1ddddc46d818361241bba63d72b0401e407be5d06ba06fc1d6007bfc1c723018018e26e607bcf72a086411ab075a41ef4077d01aa507dac287712e201e3412f065941e7807da46ddee01ec1f2207bf01fa507e8c1db926395ba82a041b2406c981832626060d069018331af0659803ae19017e71b71b1eb8fd7b046a43bc192a006fc1ef01ba077c01aa107d9c287307be81c6d12a101e3012b07bd1806b8c1ef606bec1dfe07be0032a5941060d4196200dc723041ce5701f7d076cc182f06c840077906f06dc1d3807bdc1c6a118062e8025d504107bc1406afc1cc1eec077b01a7d07d8c1b7b071cc1ba30ee0974108041f7c075c82fc5ac1831241b26284c80078e86e41eee481abd07107ba86d01dea069ec1f610a1b41ef206bdd0f01baf0788828c1fb407d8c1d3507bc01af5077e01ee806bcd7f470098650041be8067d019780a4065c81bf600b9634043ae58e010a10f1071b81928)) (cond (Nat.blt j 34) 0x133406de40250c48107d840250c08107a981e6c064dc1bed1f0076cc1df907f84bf41ea2403b219601381b7c201f2d5b806095e9c0371914120186f73150035d9141ca9d74b047c41d3b0ed178fed870907b63dd2c12e800dc84104022f06db41cb3079d87b42fc1d37001ef322e063064bb1935cac100d7213041d70fed2109047ab193b4ac15aa01e07b816dc1d7f72301d2286c1b68079dc192806ef81dea07ef8507afc1e7b067981d7e074b81cb0079bde987986ec6c41b66074c06f07e01eff069f2a535cac17796a1843d71b06e7b61281019065a81c700c183e01853e7ae061f41d79d742109041eb9065a00581ff30768c8841ebe6f0064841bb71ba00dca61041dfc0098654041eb0075cc26148601079a41c70071b01b381bc1b1edaf76b041e2a074947b439402a54d41069b82b2a761968107bd80254c4817a61a3074e86c214f5cac1854d72b06d3214e817f00b43108041cb800a1f5181de7077ac1e6006be41b27073cc7a41d15e41cfd4a4379069952883b6a56010eda94805df81d3343d5285a20c1b2d57b00b9544041d3043b00bb13fc1b37066bc01f0141de607fb41f3b0789c606bd01b22063c01cee07de01ba6574074e81d6c4fa069c83ae4c60147e00307be401c840410028a007c9c1f2107bf41c7a1371e7077f41d6806ab81f7406506bf947e1465441e3d138 (cond (Nat.blt j 35) 0x5df01ef337906798027f0074325041f33b5c743a046e01e3f07fc800a1b81f2327c0b10a38c1eaf362701e6a079c028f77f20c1ff1070e01c36fedca89041a8cc8dd0007c94286c0af27a681e680a3d5fc01f01f2b077b81f41aec00c865004035d894106ee01ee706dd8fc41f6b0a2f41f630a2fc1eab0a1d402e99501078e43b7196017e72240edca38043b729601187f418c282a06fd0db68f218a810ba510805db818ed5f6a5c621a041871b610a81002906d04a57c41b0192d07c988801de523f7ed6e906b8c1adf8610f5cac100288283f26d0a2d01ea007ca81bc1efe077841c0d078ec1e6307ae01bab073c41bb5073b41eb400a9530041cc1dac204d03b694e0107107ffc7d3b73ddac10799857f67fa7f5068064a0306db0186c074b01d6d32a4e811f71fa2391ff1f5075c41abb071073009a039c28c1d7023806aea9535cac11fd061a41bc1d29071072001ec1b600f60e5076b0007a26506e8c1eac07ac01ce507bd81db9078dc286223906906cfee76996817f0002835079b01de5078263078e419bf00c7645041cc1ef3076d802619481078bc1eac07fc5cc01961baec76a0419be06fd80321d0c10769c02a590c1078801dba1f707bcd5a2e5b1cac106afde0096320041a1c337073a9a7e8060c4412400edca405f00dca93041cba7ab07cc4007b801e6223906e07bd99 0x1068e81f0d06f881bf046e6a5076f0ac84f6ea3b1ec1661064e01c73070ec4cc1de5078942e98860107ae01e7e078e11801b2c064cc3a418671e1ca6d72b04407ec81bf95605f00f7077ed1d2d3298e810e5063dc1d7c0ca64380418ae0e906fcc0b5ca63a043cc1c2d46363f46406fc5188ec839f2935cac100a643404182100da6450690f5cac10028a42b207aa028af47621c068b81c81ea007a901ea60a3e41f6f2770660a4f81fad07ea490b707afc1bec3ad1c1c642a6b5da93a043b6d4a010c1f65b5c742a041c41e71066cd55f60028a02ae0e307a9028ab4721028f527306e079f029292418240a0e2e761d2810669d291ca0007ccc287e0e12ac0a2a5607a891c3fb6ea2410a3c89c1f07e982c01eb806f94e981beb07be81fa206badfec1f680a4dc0254c40106a079e108c1f7d06898dc01e7e17212006698c159c41da8129071801c2c076c89e01e6c07da4290fddfef2a75cac108283f0a607bf01d316c8c800bd2a8070a81f6763662a06fb858818e61ed0639418e27a40648c1e2a7610a810028780bb07abc292107ebc1be607007bd428ed07ae4286a066079d01e7c06e91ff06077b01dea00fd875048909d4206fac289eccdf88c42901c800b907cec1ef700b8642041df9076a5bf48bc02e5918100287307aa82d81841e6f0a3f1fdc28e807ad0fb4600f7645041d28)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x12e2001c797680a58c1dc03baedcfeab0403b8068e803b7068ec03b6ed8fa7b0403b416b00ecc6dc03b233b00ec7b6bdd2c100ebfb67dd2c100eb45f401e1621a70b0401bf421a70b0401bd0748801bc074a401bb72a006e81a20006e41d2a006e0192700e884a003a1074c403a0074d8037f37300df81d3800df41d3900df3fb6a124100de89c003792b400de3fb610a4100dd8d900375077a40374fed4329040372078e8037126d00dc3fb69c24100db84f4036dfeda40904036bfeda209040369079c4017d36813e005f01eab005ec1eac005e81eaf005e41eb0005e01eb3005dc1eb4005dbdd484241005d01eb3005cff5084241005c7b5084241005bf71084241005b769084241005af61084241005a4ddc0168060bc01671310059a9d084241005901ea50028ab00dba810400a2a8e90007eb07e8007e8c036a5d410028a63240028f90e7001efe00f765504032400fed430400a281c84007e88036611c10028f1009864204007c981f8007c943a4007e8802a60dc1001fbb009853004007ee00360c841001fb9531001fb800c732504007ed8029cc941001fb1673001fb006188007ec801d0c9c1001ef4007541704007ebc2fc007eb8025c8441001fac007521204007ea9dd8007ea401d08401001fed00a72030400f500421030402be0f30ef07ac01eb207ad01f2907ddc28bb (cond (Nat.blt j 38) 0x480748a4e9d0a81136a1d0241401fae06507e883b724e0106fc41aef0a3b04074dc19e6280070f01afc2760777f5072b830a3dc19e5074e01d30341fa006fc028eb074d820a9cc1df613407eb0b0a10028a81c1dc6001c34074f0182c0a3bc1e01bf007ee80070e41af92730fd3028767be0c1c33074ec1fe50a3b802a58d41066d81fb80767c1932281caa0737f100bd01af70a3c819e0074cc1d2b201f7b06fac28e6074c42834078a4af41f04184bc2d9486010a9b6db21d681006874a40b05b0a52e106cd4006d06e7eb0a1fc1de868b801b3496da72a0428c1a0007206e5d2e818790779bea1d024107294287c06b065e40070b89a03842fc40a3a419b7074a828330c282b074a028bd06f881f7207006ba95c84b05b98006e881dfe06f2b2001c25074b41fb70a3801aed06f85cc01fab06800388283307ef81fbc07ed84ace0a1f41d30076c028bf073b0206bb01be072f07ea819c00e107ed41fbd12a34287c076bc1cbf1ac073ac1ffc0a0c81d2f0a3881be90a2f87e029710680769c1ee906f07ea41902f4cb019380a2b8025884817e10ed92180428a400d9321045375202070d09f9d9800a5ac1e252e92428780ff0fa07e07c36f00ed325041c3e06ea803b50d410a433b18400296807888296a1828750fc138ca9d42b041e42902884ecce4cfaebfb22810feb95807b1ff52c1 0x44cc2db23b5d281343ec1cb907fd43d02cc2e82e25b690a81060f40072d7213b4ac11770f9001c370a7a470aae828b00a9901e01da153ada7432907e9d0ca4100a7425044b01ff60a717b066e818b2b6ed84a043c610f68ac1072a019ac001c81d7b534079dc5d428ee7029e30a7841e2f0ba077e41b7906dec1f3b0e10f50a3a01ffb07ed44804882d84bc2ddd8c0290c9413428260ed965804196220cd862818320688aa5b10ac1075e8cec292d3690668819f607fa823373b00e6072c01fe80bd0ea0680af00cdffb290241b5ca73a042b05880077e81fea0eb9658050841b2f3e23640028e54c1f320789828bf0ae14193b07ff829b80ec0b107eb1ce82b4296f077c05b01a428af0a2b41d34074a02867060ac34203ff3af3e1368079ab2a761ac12f23bc0029b80b6079b0e9cdd0ea219750ac10bd00f078882a270a3841f2e0a2ec2a88bc29b40e80ad07ea1cd85a01b6e0f506db03cc1fb20a1d429b60b4077b02a64075881c68642929075a89e42873b6ca75a0403729c41101d2e064b81d240a1842869066d81d660a3eedb2a4e812ed3ba3f918efc2e41ca11edb214e81001d650a1b81fad077bcc981fbf0ae07ee46a85c42b04ce42ea14e0132a3b6069ccfd419b1b95ed4b04ee82d214f50ac1001fb6b6ca85a0729fb52c1a85d42b042bc00a2cd70f7073901cee0a0c41b20)) (cond (Nat.blt j 40) 0x10e6060dc2a2813c7aa0aaf01de257b077981afa06ae9eec40a9801bfe074881f7e0fb7f70c182f95c643a0428670a1950e10dc9c800660e40b70778028e57b306bdd48d7d9cadcb400650e33018640fe07fe42d81dbf06bddee0183406adc2a251392612627a70a6f02a230ff0aae55e01de306aedfec90a5d01dbb077851c01aef47346a0028342c18630a8904e03f41ff87a60a888036a1cc10630b416916a06fa453e146b0c3dc186593c842a04ea01ba642b001860dca8709041f70429004a83ac3cc036a10c1061800060f03d828370699029b243a07fec29fd1310a7ec3dc182b7f30eb643805e8c6f81976091911a51a8ac11b048c043d43c43e26712d01a0abb41c320ab0aab81db456d076e020f30f216b062981d62062a828a5066801b700028251660a8b590abb01c310a3882a760b70aa0aab41db356c076dc1cb30a6c0283307fdc1fed0edc748041bf206db84b0197e068ec1801cfa076a01db400ba8360429660a4e819bf068bc6e419e400a63270491819ec063904b6ca74a0513c03ea1d41201af4004abb2bf5ec1066dc49019bc072f800a2072ac19b9441dab564137139ecaf74b045066d3fb29c241402f8007f072a0e0ab841c26068c41daa0a4f419b60aa881da8561076b01974075f82a6b07a90d9d0d43fad96011ed729d2811236c19b1066d82a651641019e2132 (cond (Nat.blt j 41) 0x10790ec965807aff72681c96d72b0400a10acd01c79241a69061c43c81a018a013a0ff0a29c2af5077ed6d01dff0679c1af03be0623d9982e594a010086525044c818b206a881dfb0a6b829c2a220fb96580429ff077b8283c070e028780a8f04e01c32ba8fd7b04bc25aa10a8116e070130a96d72b0419292e0b6eda4a058f48807f419fe0018018780a8e45b44c8282d7bb0790acb02ab60ea0abb49068bd55350a9c41d3307ebc4b023300a7f028e82e3760003a42aec0780acac2ab5201a2e534502a7007eb84adf061dc4c4282c0f60619c1aea0609c2a3816c074c81eba077c81b2a7eb0a7b42836070c83b6d960100db96104b00dc96705edc286f0a8cc4bd6a01df31651382a1069f029a4077ac28f47e295a621a04ce54c58e4dd1ce59461c2c193a651a0406018700a8c45944a828257b30a8bcf0710e217806fdc207e9c4f028613ef451e405c186f1290a0b8032e5841101bc5d46af727ddac10bf17506fd02a2e1620a089ec02a2c304886e020a0f8ec503b43ec437476003fc29641210be06d17406fcc5cd4061b02a2d1611260a085ebc2a2b1270eb070858d428bc36d2e01ff4750f93eb013061ac2a2c1601250a081eb829e10a0901b02f42a8317217326ea35d2c106fc41fa10ff298cc2aa40a2e83dcaf8fa51cc00bb07b811061a448c2a24f218a810edc958041ffc068 0x400c2b6f0020adc001200ac8c1f25078a57881e2d0af0ad881ca70a2d46077ac1a3d0acb828fe0a3f019f50a3e81be91680a2a425e006d841b214a047f06aa8ae8292e06ad81e250a6f800ff0ac881e285e1078b02b82b610729828b4141a3c067d01dea0acb428f906fa059c28a80a9c18fc28fd072886d41c34085881fbe17942c4a04b606c901b3847733d078a88c029bd003f82b46d01c331b30ac841e275e0078ac2b600729428b3101a3b067cc1de90acb028f806f9c59828a70a3f01e250a4d07dc2078a429bc068d81a372b30ab981bf14761394b542b003f42b06cc1c321b21e80ac801e265bf078a82b3f0729028b20c1a3a067c81de80acac28f706f982a6e0a3ec1ca006cd836994e0147d1311761373ab13d23d0a68800aa0acf41ca20a2c04a03ec2afe078916f41e28071062a458d2067c01af93e706b2821b113e3f0062b00242a449c2b3c0728428af0fa0abf41e235bc0789d1067bc1af8077e42c41c018a81620a19c1c630a9a45f42a670670ab981a3f064dd4ccfb01f670c5f05ed2e48f4183e06d852801f6dbb2128100706e062982a6717b0a70ace82ae4068f54c402ea1101061c03dc2afa078816e41e243819ec077d81934071f87204fc49028ac06bd4f8c19c4e418b90a2801dfe06aa41e220a6d58c819e00ae0a1901c600a9905808a41a2a22c3727b69281))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x50906841d6e7b6928132b6ab26c6a9069a89a4023916306ff41c7b4bb17e66f1b50a2fd2d81aec2f10029f30a7dc2b38078f97dc1e62067d81f3a2380addc296d1620a9c428be0a28828780ad066c81aeb1b8142ab40aac01f36071a82a6f1a74e810206cd83071e92d018ab2ef0a3880481e3d5f6078ec60acdc1e6107ce48dc2b76072ec28e9161062c81b32069c43acd94907e8481d7e92e93cc1878002b36078f17d41e6006ce08d85801b74060d41f38068a01b345f306fe018b0061e13c939429d3c13904f8023513f0aa1b5078ec1b730a1d418340acd57d01e3f07cdc2b74072e428e74e03fe4aa06cc01b7213d0689c1b330a2fd1c818772ec06cdc023413e0a9b42a46d02b34078e97cc1e3e0adcc1cb80a3992c81b36092fcff4187606cbc1b3200e2330adc81e39067c42a6c0a2e419ad0a1cc287d5f2078dc02e50d010acc81e3c07cd01cb60a3903a0a06890398d801a6c2f2101f7c2a90bdb9ec84a048b06c06bc6b92d08061c828a74edda84329057cc024a22f0adb81cb30a3848c0025d05410abd41a705ab96a843a042c41d65074ff72a10a41b9ec83a04fc08986a428a31a80a600eda25041d7a0a2a06b000aca41e2f5e8078cc1b2b2291330a9881f86a41b670a1a418280a1cc1f2b06fac18a443306c9d7984c418a3061ac19ef07a07b0050a6ac01088c01029b7 (cond (Nat.blt j 44) 0x1311ed1f402e551810a2cc9cc5f43a07cc990c0a8e01fe506cb1f882b360a3e42bb2073dc29252740660ace81ab5208e42b3e0a6a81cf50639402e59101b5ca64a0402e9910107f801fbc36106fc818e600da9450421eb0769ca841aa5069fcb989f8cbd3905dc04be4bd1760eca958053892fc00660a2b028f228292626c0aeac1cf00a3f89b5f0accc1aae00d86450422fa0ef06a84b887a8eb81aa5628002ba9073b828fc32b071d01aa41b93ad0018c191af08d42a6a2dee028a92691730be1e923ab94c73b042a2d074802ab60a3b860a3f829770a7942b290ae9c1cec0a3e89a5b0acbc1aaa1b81b51bf468073c81cf0b9d843a05ab878caccad8306bd0f2ff06da41b6506d881aa1350c06b729b612c13373a0273001fb1079bc5e2e761928101e2630ae881ce716d0ad8c1e6962206e841e67079b520c6a028a306189ad9ec81e65009653204b1b20c1cec2801fe065b93dc28e901b682b60079997fc1e6a06d8898530ac9c1aa20a9f43906b41e643c19fe06df81f6226016a0adfc2a610a39828aa0a2802d419ba06bcc1a76060fc7802aae0edb958046d90fc5b86ec7801a70622b9da84a043068c032590e0106ced7e99a0187f06cf8bd468c2b818304f60688c5953a805c8f05981e6206de8287c060ec28e25fb07980b0adec1ce00a3b818b706cdc1a76a96d84b0418b70ef 0x400a92ae1b8187cc28f8073d028ee0a4d02afa22e1c28f00a4e829720afb41978076981b350eba538042a7206fac1fff07f8c1fbf07acdfe95071ec3ad50e01070b803ad9501ebfdc5a051f932280020a494aa42be8071b41c293a3074a402a80af9c1d2c0a4e819829fd0a588296022e087bc7b47ac1c76071c01c285f906580197207888193e00294288aa0a801ebd0ad9019429fc22d36e0a4f429610a8902b682a70af981d2b1b10aaa029670a4b428e70fc227278343b6e520107507aa82a6f076a8297709be5fd418f206bd81d7a06ddc1da00a2a01ee0325079d87b0fa4286846f7b33783e02221e57ad7b42b32b0002801d01ea90a9b81fad07ec402e50d810a6cc2b650a4d81ab706be01af306bf5fecc942a63070986dc6d9fb41fe4076801da20eda5480461ff076e694f5cac1b9c853a06d3294e8136ccaed85a053e440d3c53d0007906d07a882a6707ea93b93b43fae52010eca948053c53b8027b1a50f01fb26c0a3941ce10a2ed90a4d540a9801fed181aea33d07ec421fa4fd3be062b81e6106d8400750a2eae7150e81c54d72b041dacbaedc5a041e6b06cf400700710a2d89d86803ac7d899cf0a8ec28fc5029302770690acf41ab86e9391fc2aee0c1cb86ac0829ad06c8c18e934292032532d001c1f901fe507f853dd3b07c45f41dad33506aacbb0006e06f48292a)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10b1941b630779c28b5074cc8cc3003b5d0c1daa2370abcc29360a99c29ac0a6a81b61070d49e1d941b624bb077993a50d428b40a9ac9848c84d256a10a81003ac1da80acf09c2e7218e812e4082bb006cf8fa4c078d4064296a081f7a0a2c02a6722e0cb9000ea0e80abf1a10292f0a4ec1da507e9c1ab5077842aac07bd418fc1400e90e70abed90c292e0a5a01da40b0ac7d81d70074b256a10e810aaa81ef3063e830039550768828a607db88a82a636a427c072e80508b8293307e8c2a3c0acd49a450a98828af22b06ae18a55bfaff21a81575c87fd4b0719750ac126d0101ef278074ac1cf356b572002fc29600abcdcdd3076e03f428a62230050af940142f42c40182a380082418f60070a8e80202e80250c4c10070b9009421304014afc0109bc00c2c2c0020b0b400b12b60afd47801d3a3c2ae50a5885a8e0ac887ec8d829200a3d8193106ed01930082bb607af19d41bf407b8018b51277293b3064a41cf8002c8e0a4c480a1dc2ae40eb921804c1f90a3d04b9c862a047c82aff2330a4fc2b743ad077e41b220eb9518043ac00af0ac28292d115bc90abf48c4ac8aa81ee70adb8ac42bf0074d42ae01651bb1f60a3c4192c06ebc2bf2237378077e4a8ae5b1cec10a9a429360a3c8293c0a5d0dc41ff0074c81dac06fb82a7507f89ff42822070c856003ae150118ed1822d 0x15b85a20c1afca65c72b041c625a95a806756a2b5001d84981de30addcaacbf01b3e0aba82c2707ffc3fae5a015a41eb27e079987b02a80067124074077842b75301fe30a8d8aa4be81b3c0aba1a601f3124af02aa2074bcad90eae729d6811e307ee02a7b0a3b89a8fbc2b7627426d0a5c860b0901af64b0093ad3fc9cc7ac297e0019c1c84882c23070841dbf07f841aef067c43b2a5a01b9ca53a0429f297b52c12780798079829000fe06e076ec1fbd0a9d832b60a9f028e9265064c82b6f2a32f406cd81b7706ab01af2073942abc4fa07bb41ee3b9ca63a041c3806fad5f9d5602ab003f01b01930076e42b6d2a12f206cd09982b6f00d8743040371d0c1074b41da352257c06dcc1aa8070d41ce10aae01d7f0759d6a94fc5b13c48fc18ea003e5d069076d82b6a27e2ef2630a6902aff7710e00ac07c801df206fbc2abf4e7077f87088a0ac4c1000f806606877007bfc2abe077f42c6f06db41db52620ada49f4bb81bee4e6077c4186c0a68c2b6b0a9da569d0a810748828e22684f32a923d2b60a5d07072f86a419bb1aa06cb06b13854e89c01e3a0a5c899c9d07c88e400f606668bc42d40361d0410a9ccab0ab84b9da74a0400632a923806cc45940583c8188bb419a50b14e922fb9ca83a041cb81251aab9fd74a06e7b60e81272078b8296a26922822f078d800ee79d981ef5) (cond (Nat.blt j 48) 0x42a2a33107688c8cd9c2ae9b9f743a06a1fb52c117d074801d302765655e3002e02bd716850d65b702ab0078fc2b2647b07cdc1b060ab98bfcc80490cd81fc3142be54ebdc6f74b04bac3fc00b420599a402d85901f39b9da43a0430ab8cbf09f90ecb84a88aa8ea00245902d02a971664d5082ae22fc078ec2b2207ccc1a11dd79d5cc1c6b2710b64a40a05be01216340d217594078e82b2107cc819d1d81fec0a4b8ad0aa420afe97995c83ecdc49c0b90dc96f401cf44588292d2a80abc8fb41e390ac8003618941334081e7a4e40780051602d034a4d1078dd1cc2afe0aaa0b8c99ce949b56a0015212600540025948810030a7cc00c2b61005078fc018a8c0142ba90040aea80102afc00407b13506f9c00c4d01df100513666b0050a6fc01429e00040a78400c2aa50020afb800c2001f01cc50a0cc1d3b0a98029eb2e40aaa81f3d07ef42af007894007b0a6e0297c0a5c09e09d4bccbb41da2077e82aef0c9cc8ec2a710a7a01f38081aff07ab81abb072f09841b382f80aaa4b88023c07fac2aa22742712b32272ee075f49801aba001bc296e276273073c81c300b0a01d660a5e8bac1df60ab9c2b76066e419f807be019e4063dc1ea8075a99fd8a0ad0006b12807807ef41de50adec2b7907f9c9c8ab42aa02fe79c401b600abb01f35064f0d2e00aa981fb10a3cc9e49bcfd05 0x400830661a416300320b8000cdf400c3c4ce000c3c0b9400c2afd0030682fa0020672ee003a01943881843801901c03b1506b7818c30ac802afa5e2334081b73235071f1ec91855a91c8cc0b9c29cce001c1b85f540eb06c06a7418820abe4ccc1d625aa2a80ed47f1ec0b72e05f50a60060690ea7419d306d06b5a80a08c2075848d95d8a9d7d0015e481981801b429642bf56107692a7b61a8106af8cdc8ac8c41a3c091b8ba0bd49ccae801777039ccdcbf8dbc7a96d42b0453220019018818180e30e5385d41981a02bf80b090bf0db6e729ce8114cac2af207ff4282553c0a8ce19750ec12302e92ff2c8f429ea0a7c3a9ff52c156eb9ea73a057ac9f800644d506025f1700b70afc4aed1985365865d72b06a5b5cec10a8b42b2c1a34f100fd743042901d7c0180bc16c4db7c5742be918bc0bbd2d003f5d181))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2253 : CC8.value h 2253 = h 8 12 13 := CC8.value_turn h 8 12 13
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2253]
      cases h 8 12 13 <;> decide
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
