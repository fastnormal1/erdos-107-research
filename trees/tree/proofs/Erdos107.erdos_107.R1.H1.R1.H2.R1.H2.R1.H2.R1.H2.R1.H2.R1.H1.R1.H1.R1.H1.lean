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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,true)],[(1674,true)],[(2253,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x403b72081003bc03b72001003b40372a1c1003ac0372a141003a40372a0010039c037261410000001fc100dcb760400e200dc87604012d00ba96404012b00ba9620400bc00dc8660400ba00dc8640400b800dc86204007f00da86404007d00da86204007b00da86004007900ca86204007700ca86004007500ba86404007300ba86204007100ba8600403c0329d90100d00ca7620402c02e9d80100d00d97640402c02e5d90100a00c87600402002e1d80100606100a8760040102840261d90100000003c107e00987620400be00ba95204006f00dc85604006d00dc85404006b00dc852040074009875604007200987540403802a1958100c00a86520400ae00ba9420407c03721181001a00261d10100400a8646040000009f0402a19081002900319514100288029951410028002995041001f8025950c1001f002595041001e802195141001e0021950c1001d802195041001d001d95041001c402ea4c810000002bc100dc832040280261cd01001ac01950dc1001a401950d41013100261c901011000001f040261c88100e008752704030021d494100a008742504070019509c101a006542504060019508c100000023c1008732504040024c848100e00732120403001cc840100a006321204020014c8481006004321204010010c84010000001bc10032102040000005f04000013c1 (cond (Nat.blt j 2) 0x42ea5ca01008fc3f61ca01008f43b61ca01008ec8843721ca01008e436e1ca01008dc36a1ca01008d432a1ca01008cc2ea1ca01008c48883661ca0100212f008b87fc3261ca01008b07f42e61ca01008a87ec2a61ca01007b837218a01006d436a18a01006cc32a18a01006c42ea18a01005d07c4261d8a01007bc261d4a01005b426194a010078037210a01007a4261d0a010059c26190a0100594261946010078c261d06010058426190601004fc2618c601007fc2ea48601002400106c40101e801cc81c10021e50031e90021ea0078c6d0261c8601005c02a188601004c026188601007b82e4c8601007b0260c8601007a8358c8601007a02d8c860100798298c860100790258c8601007882d4c860100780294c8601006f8254c8601006f0194c8601006e82d0c8601006e0250c8601006d8190c8601006d0150c8601004c02ea18201003cc5c0261d8201006c02ea54201005b0261d4201003a826194201006a82ea5020100598261d0201006982ea4c201003882618c201005bc580261c8201004f8261c4201004e426084201005e82cc84201005e024c84201005d818c84201005d014c84201005c810c842010018803f72d010018003b72d0101e00edcb004016c00fba9404016a00eba9404016800dba9404016600dba9204016400dba900400f500fdc840400f300edc840400f1 0x4027b0dcb9680403a90fba9680403a70eba9680403a50dba9680403360fdc8680403340edc86804026f0dcb8680402f90fea8680402f70fda8680402f50eda8680402f30eca8680402f10dca8680402ef0fba8680402ed0eba8680402eb0dba86804023d0dcb7680402a70fea7680402a50fda7680402a30fca7680402a10eca76804027f0dca76804027d0fba76804027b0dba76804022d0dcb95804033b0fba9580403390eba9580403370dba9580402e80fdc8580402e60edc8580402210dcb6580400ee0dc965804032d0ba96580402be0dc86580402a50da86580402a30ca86580402a10ba86580402642e109876580403210fba9480402ff0eba9480402fd0dba9480402fb0ba96480402ac0dc86480402730da86480402710ca864804026f0ba8648040089fc02312ae09876480402ee0ba95480401bc0dcb9380402ea0fba9380402e80eba9380402e60dba9380402770fdc8380401b20dcb63804007f0dc96380402be0ba963804026f0dc86380402360da86380402340ba86380401f727409876380401a40dcb5380400710dc95380402b00ba953804026c09875380402280a865380401e809865380402a80ba94380402390dc843804026209874380401fe0a864380401be098643804027e0eba92804027c0dba92804022d0fdc8280402350fb97280402330db9728040231274)) (cond (Nat.blt j 4) 0x1012fbb2195241012f32e195241012e86dff9d95241012e06d7f1d95241012d86cfb1d95241012d06c72dd95241012caa5950e41012c06b7dd950e41012b86af9d950e41012b06a75d950e41012a869f1d950e41003d72ea10a41003cf2e990a4101290687dd950a41012885ff9d950a41012805f71d950a41005efdd94ca41005e79d94ca41005df1d94ca41006a3dd90ca410069b9d90ca41006931d90ca41011c85bdd950ca41002f72ea1c64100883f21d0641011b05a5d950c641002df2ea0864100597dd948641005db1d90864101190585d9508641007d3fb21c241002b72ea1c24100ab3fb1d8241007bbf21d0241007b3b21d0241008f7fb1cc241008efb71cc241010d04c5d950c24100ac3fb1c824100abbf71c824100ab3b71c824100aab729c824100aa01df2e9c824100497dd948241005c31d8c824100485d94c8241006d3b21c4241006cb21d04241004b9d90c42410089bf9c8424100893f5c842410088bb5c8424100883f1c84241007fbb1c84241007f371c84241007eb2dc84241007e3e9c84241007dba9c84241007d329c84241006d7dd884241006cf9d884241006c71d884241002fdd9484241003c1d908424100ab43f72e60100aac3b72e60100ee43faea60100edc3f6ea60100ed43b6ea60100ecca8c372ea60100d903fb72201009fc3b72e201005b03f725a01 (cond (Nat.blt j 5) 0x552a1ca81016f24ea1ca81016e98ea1ca81016e14ea1ca810159656a18a810158e52a18a810158552a18a81014fe4ea18a81014f54ea18a81016b15f59661ca81016a95ed9261ca81016a15e55261ca81016995dd8e61ca81016915d54e61ca81016895cd0e61ca81016816d19521cac1015f994e1cac1015f190e1cac100aad94dd0ac1007e6e8b1c6c10169e568c8681015950a61c681016999521c6c100a85949d06c1015fd689518c868100cca1d3282c100ea1c87282c100cba1d31c2c100df60cb1c2c100caa1c71c2c100ca21d7102c100df9c87102c1009bdd97082c100de9c86902c100fb1ca904281014a48661c28100cdd885d02c10099594dc42c100ac18dd0428100c97fb6e6241006bff2ea1e41006b7b2ea1e41006aff2e9d24100bbbfb21d2410069f2ea1d241006972ea1524100bdf2e6152410098ffb1d524100987f71d5241008ffb71d5241008f7b69d5241008ec5e72e9d5241008e72e5d5241008dcad36a5d5241008d4acb2a5d5241008cfb61d5241008c4ad3f21d5241008bcacbb21d5241008b72e1d5241008af2a1d5241008a6ea1d5241013e3fb595241013dbfb195241013d3b6995241013cbf2995241013c3b2995241013bb72995241013b04e72e995241013ab6e595241013a32e5952410139b6a595241013932a5952410138bb619524101383f2195241 0x40728b65c74b040726a65c74b040724965c74b040722865c74b0404b287ca84a0406fe65ca84a0406fc65ca74a0406fa965ba4b0406f83f5765ba4b0406f6965b84b0406f4865b74b0406f265ba84a0406f065ba74a0406ee965a84b0406ec965a74b0406ea65a874a04066395a864a0406a36e6659874a040676b9dc83a040674b6dc83a040672a6dc83a040670a5dc83a0404e3b9d873a0404e1b6d873a0404bfb5d873a0404bd95d873a040321ba6c73b0402ffba4c73b0403ad765c43b0404b596b873a0404b395b873a0406aa654a73b0404af96a873a0404ad95a873a0404ab65a873a0404a994a873a0405fb95a863a0405f994a863a0404a3639659873a0404a1637649873a04047f635549873a04047d676654873b040477c83e72b04036f765e42b040473c83e42b0403b8763e42b0405fe64dc82a0405fc93dc82a040634b3d872a04063293d872a040467b83ca2b0402afba8c72b0402adba6c72b0402abba5c72b0402a9ba4c72b04063a654c72b04043bb83c72b040439a83c72b040331765c42b040435b83c42b040433a83c42b040378763c42b04042f83ca72a04042d83c752a04042b83c642a0405f265b872a0405f094b872a0405ee93b872a0405ec63b872a0405ea53b872a0405e896a872a0405e695a872a0405e465a872a0405e294a872a0405e064a872a0405be))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1017ffae7f22c1017e3b67ea2c1017efae7ea2c1017e6e7fb6281017cb67fb2281017d6e7fb228101f93aff7228101f8aebf7228101f817bee7f72281017b76e7b22c1017af6e7aa2c101eeaebb7228101ee179ee7b72281016dbb23e9ec1011bf2ebddac101defb7ea1a8101ce7b7e9da81011a72eb9dac101dd76faa1a8101dcf2baa1a8101dc767aa1a8101cd36ba1da8101e92eb721a8101e8ae7721a8101e82a7721a8101d9ee76a1a8101c96e769da8101ca2eb61da8101c9ae761da8101c92a761da8101cf6e72a1a8101beee729da8101dc2eb72168101dbae772168101db2a772168101daadb7216810108eea31d6c10159b21ff92c10159321fe92c101ec3597b12c101ebad97b12c101eb2997b12c101eaa197b12c1014eb21fa92c101e9b1979d2c1012ce1d7712c101e8ad97712c101e82997712c101dfa597712c101df2197712c101de91ddd97712c101de29975d2c101dda1975d2c101dd1976e928101c92e772128101c8aa772128101c82db72128101bfa9b72128101bf25b72128101bead772128101be25772128101bd9d919772128101d89976e128101d81976a128101cf99771d28101cf1976dd28101ce99769d2810119d3aa1d7292c101cdad97292c101cd2597292c100dfeea31d2c1013c6e631d2c100deee9b1d2c100de6e971d2c1010e52f21d71d2c1 (cond (Nat.blt j 8) 0x7b1d0ca41015914d83fb69a010feda9805b0b67ec62d5e033215dbddb415084201c86532905f4bb710864116301b91badfa17b96f09b1caccc82e990e0153d7e367a3e56af1bf7a800fdca4055914882c999ced8182966500c8321056a4e0770780fdc758041e71d484241079380370c941a64dc2b06a1770ac13866fb23e22a5ac00dc43506a5b712c1a87dc4b04259086016aa50043b853c42b042e994e01070133014b9ed19aced9a816b06c13d02918e4ea1fed4915f12911f01981925971cec10676f209852180614f1cac1a85c72b042ea14e01014a1eb9dcce4fa5e10d1f8da93c72b05ae806b352053656e5bf7374f27676375264f80620630640fdc748041801910a4ae4886a7618e810fed86805cb1b8218f10ac1062063a95dc4b0425508601c74210907b1084241676d87ec4b0404fc7a27670fdca98053d4eed58d5f53841c5898dd5fa15a4032a15c15b947046836eb93c72b06a531cec1a95c73b049c5c81b81ae90a694f1cac10985438043ee94e01854c72b0495ec2e9653c72b07b71d0a410fdc658045a030a542180404b2e742109049a771b9d2c1011845b61971cac1edc74090425948601521740b0406734e04f652e57f6f74b20fdc718043f71da01ba8dc7b04031c84412761e01be6eb6a567fedc210904fac8dd6e8037109410e80188f6e7fa2c1017f3b67f22c1 0x40261940106381d85b99cfc3f65960107906f3403b2a14100ecb85043fb21601dbfec8a043fb2a6017036e19601115d96a130bb0f0b85c72b05ea036e14e010ba0019627f27f07ec4f53af3b93a3155064a72e1886416e11d9b86c74b0496e42c02c193f7ef7ed7e94f23ac4e83b63a0054310805116706497b21886414daf425884201ec7431906e5b1d2c14802590901095430807b2190a41436210a05ae0076156256600d752504031cc941b65c72b040371d58196dc73a05dbbb218ca412b62b47797730fb9538053852dce9437150e0113600c7425043fb2e6010fecb5806e571d2c10c2ad5b82f9c9321b9d2c102d531cac10db543804036d9501dbfec5a076ff9da81c54e72b054a805e3dbaec8b04746646e061ceeb71da810fba65804056f7ae57d5690608dfa0189695a5450f1196fd40fedb98043f71ca01dbaec7b054a805f748a9dd9807235787fe7e3756c803b69d413d48c035cc9417b76a757e00eda8504fd5b9c1ede995843ac3a58b96f55bd0d43ee59601b96d73b05cc0a0b00b1682b80371c9814762e84f03262fc270328683f6196010b20b93208042e5486017320fda63804fb95dc4b06e7594e8100eda65041b04fc1b8062356a7f07b50704e006f0646fd015a5fbded0e57106f77a535778772082f5888bf418c29d2fc06a55e6eda8749076a3b1ec11e8665)) (cond (Nat.blt j 10) 0x116a018e1ddda892f802a5d4c1064d03ac03f729c100fcba50403fb2d8162e66c0f00ee0740750628c3a43f6a52010fda958043f6a5a010fda9380403f6a50100fdb9004abafec8a0403f6e801522edba87905cd0fbccf4ce4186406091ff95b4fcd58f2d94ca414300fda53804e00ba65604197e3c2e950e01062138eda5429040625062f419d89d4062a56ad2d5e9c506180183ea63c72b04fd04b83ee98e0106d3770690a62108041d40621060c81841882d588c01c84041fdc7109047082c01a17ec057c5a44f406485ea9c9c2c6d971c6c12fd7e807e3333317f67f007f53f535423139dbae76b046d04f17e028428828c312dec854290429018f407e017b84f9e9028805f957757f6464ef063f1df41902b17aee1b1cac1b86c73b043f1ee0f84cb418d7951843ee54a017ef00db854046b44f54dc2801e81ec1f01941fc499dfd7a405f457257a51669c793904b44b84e9fb5f9dbf54d83e8fe84c01844d2e171d2c1017c9cddebd200cb877053c42857b4d00ec875043fb1da01ba8ec7b076ffb1e8159484ec4becbe4036dd90173306095efdee5498ec8dc836d94e010dba6380403ae99411ef0fc0074210043e72e1d064195a874a0405e51443234bb2774bd7e2382c436e18e016f343e3a82f07fd7b15a4863c72b0405e267277d00cba8504032e19c100cba8304021d9441 (cond (Nat.blt j 11) 0x11fb06380183b6330afedc74190618b1c6c133d0ff7b4b96c72b054d8842810b9530804dd802e5950101dbc1dc1e81995f16f9eb404691af1f362b01a91f8c183f063bdbb94a81b819a16bc16013e0e666013f443a83b08901e03b9db5bf1ab95d033b21be1f200dc73304013f270061d449042819fc5b6319d02d18e869d98b6179cac11ab1a7b9d853a041863019cc1829106c478ccc761b9d2c1b9d865a04052c7fe0609128bb61d02411af7a41e51ae865c42b0478c0060d801d084811a97c18005ab5a94770a9dcfe76a05dfd8dae77196811b401ecdee5af93e9e065c42955a98d02e1fe1df5be99985e52062ed00620630650663c19ea07b065f4261086012802594c41061943f654e01060f96a42bce9c186a5b3118a6e7f9da812402e58d01433060c80c84e72b072179cac12ba2640b9543804006080df8de00218c9c1ba8fe7b0721b9cac15ff01fb91b1380183937401ea9ca14edfa41d958c51aa771da81195a8e998c8186106095689ddc2f458c6a0720901ff9ea1e89c99ab53a4d065814e429dba41d15843f57fc3f8480486e771da81060bc8da9e76b07b6a5924100e764505594e958b4183c060815f5dc82e04f868ff908424186c742a0771ff92c101fd9e801b17ec3d94c41fc3e03e4182807976424a37136f060d0182e0bd57d46123317700d742504184182e575d2c1 0x142d060a8f8c18f02286396352332af0fd17d067c06805e806f613613813c13d2762740ea06616006500fdba105e9ddb5bfc19a7060f968dbbdbcc88eea3b5ec1067c43c00060e018b0104917a5acdff1df45dda07c061ec2b99b55b419e876f53d4b7062d018b60ad1daac2d8824a3eb0fdb9580406f1060d818ae064544cc196c1a5068cdef9ee965c3955fd800ec8730448579819ed6b01347760aca96c72b047173078061dd9a54e418b00b96218042a321b90ac16a50b000fe8750761ff92c1dbafe8b04ae1400182e5bf061b5aed5dc19e612d76f7f20fa6a97b6068ac5f40321d0c1a96c74b04186f0ee1e61607fa21fa9eb138d08c18b606392d76a4e814e46240fedb5805fc0da94c72b04d0b9421804d00b9644076e79dac100182556e066f47943c5a81eb41a2200a953506a571cac12418b11a01ef5f618720ad81a01cd9d806bd060883fc1938063f018fa063e17fd2e52ddf81ec8b067fdea9e98372a4e0100dba83042bd5a403f6a1410eb5b0066ddf8c7d81d57c81a30ca9e76b05fa36ffb2a811a40fdb93806a571d2c106c2ae6b2179d2c1d8fe76a0460018f04af7b6063c97d418ec4a347752d5277e200fecb405ab03945f8d91cf36bfb2281da8fe7b0448ff9d0ca411377e237b12912701ffc589ac01dc18f900dcb9004a063a818e8063992a529de88847d4715f1527)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x16bb5bb621870b047ac3fb2da010db6218046e8fc2d931cac100b65240498596a10a81421870b04006291cfc68419ba241e10b5f95fe5f9d1f4193c56332121acc4d41ec7d0c8c7f02e42e5946010b9653804a066919461c2c153e0760f50b9510804192a1a56f3565b5dca3a0728f9cac101199088192b23a53a00187c0704257bd062fc1a211696f77bf475064d14d418627f153b00a9657041a2b7b21c372996012f706f2290b96438069931cac12f723206227707cca9e74b040731061d85cc19ac1717331720a40750617179589df068c05d5eec1a8ef5edc1e01a3a062e44e02fd974506899fd8372a560146c0ac06a064b40250c84122e06d1a8061899b41dc1e1e371b9d864a043881edb98072d061c818e8623062c5bfc4f9bb46a81836068c05bc19a81e172f0e40bc0648018fa6bd6656631ae30866f005432704250c82010a43208051810b002ea50010dca948043f6e52010a306a063a87a4fdc2c519dafc0068bc18ae12d0b45ba068949882161108dc4804b0bf005b9068917ec18a96f722a0fb0be1ba6bd0bf0b84ef0d9521804013e4e523401c88590197ddbaf76b07f6ea1e41dbafc8b041a002e995014e6c8fe76a042e9486010dca53805acf2979cac10018b4060f92062844804a9ae45d97bc19fc5ad067e1ebddd5bd436e996013f837e0638c29908601178170 (cond (Nat.blt j 14) 0x59fda95ee468c0063cc196b067ec1a7860dd0dc078018a3060d16a11f01b35067a4197906c9039c2e98860176d4a1136a6dc72a053c05c45bc007b069d41865060cc6f56ac7067a019e427b5ad14187856f6ef6255ff642871b04193206693a642a07b1d0864143442e1be06101e9c1dc182f0c19e45a90678019e21e906888262117d47523c06b36b00da0aa1680187b418e95b15a91481ae806a66a36a0ef0f001e941d4182d4e3066881a6f1b73c187c1e706881d955271229062d1bfd7fd7bc5069e818a8060841d9684d9c197a4bd060ad4f52c42e0197236956b0b40ba6308042ec3b7fa18c241ca9e86b0407a1064f819b22d8d41aa00648dbecbaca98689ccd7ec36a1c6011291e2067ec4ed4e898893622a253c2e906ad8beda95490402ea58010dca968045b7b2a552410e30e50fdb96806e761d6813720b0c85e42b044f0077806890b0fec868058ac18f96f12e1069846a5cdde95dcd28e5aa1d6810658cafd4f037298e0100cba67047c86ab6ff21a8120dcf19790ac11350018b6771060adfe52bc196e575571067f46cc19ec0aa063e5b4ddb4800cba65058e0fd8ff256990e81065895c437194e011a400a6532076ffb1a810dba53804de4fccabcab4076a062bc28d0e019b50db9658046ac19e44cfac1a3317b7290608dfc529c196656d063841c8036e99014436d90e01 0x4b88a89fc0036a594106047f00c743307b710ca414252e83ff0fed76804bb0aec1a277a62fca64d72b04ba00064b49f1fa9e603fb696012b52b623167306b91a64186d5019f2065bc18f6247e003b219416e41a376c32e12014b948fc18f91018e9062ad7894881a23066dc19e34bc5e4ec6432905c8d49418f0a9dc64a05df05bc0064a09dd92b22b1590065ac18f27e54c8b4566f06b815061a47d1b84681da421019ee32b6b9063b01967068c0ef4c063b97841a227b50b712401ae018eb66e06afc1b6d7321e909854280419fe5bd3206f90639083bb16c12d133001968068b418a9061c8183813c3ba2419f91e700196766b06af11061941a2c0fec84804f2261b20629c1870060d84e819f72418e71c1b69c84210904bbcc800210c9410fec748050f6a771968195a843a05de4be019ac0019e366406ad4273e7363202f1123066c4ba5be8bd8bd00068905d0c95bac7c8ba00061e0021d5141064dc193d5b54672fb2e73232f70b3009a0a2a22a31c1a217b6107f81b2a0819f1067b56e84c018bd061f5aa86a00065c018f806ca44f03b1ed490c7f4a898fc1ab02672a1185060e421e472d6b15fd170065d05e039c5d80065bd8b1ed0800edca7047eca818f41aae26527f103060dd2f4197e06c9c4e8e843fb20e011a4060a05ac19a5062e44d4af8fa0a894d85b58d0bd94e801f3)) (cond (Nat.blt j 16) 0x1062a11dcaf74b0478c2e594a01135652871b065b29d281c96e74b04c9fb729c2410fec9580657290a81421a70b040067ec29818202bd063b93c819ad06be81abb12a17b2a1c241ca8e74b043fc2ea10a01003fb29a012a54e937533d068b98f40063a15e01a3706bd8186e42c062c0aff2e39d2c11ea108424107d95b843a065ae10e81068a41a2363863b842a043a0192646300ecb65040063855c53a550e60095434058d01a25013fc196006ce818f1062fd5bc1a2e63506bb41afd061dd8c418651bf36232106006bec2ec98cbf51061bc74230629cad9395b874a072e3a9ec1ea7432905fd818210e9cac100cba7104193918781f900065c019e813c062bc38c02e594810f7620006421204e13c1cf46f1bdc84ea2b05f8372bf9ec196ca72a04029c84c17edfea210904186c00dd4a138c96e72b05ee80062bd884bc41aeb2337e1332062941abb063854fc19fe6252f5065baa131cac14e295ba84a042ea10e010628210f1cac11c2d43a97cc2d9086014620fdb65804db76ffb2681fe843290725ba12c100186d06b848a5edc1aa30dc643804ee89b0494bd43902d02c02af6ff29a81c64e72b072a3f9ec17ab0018a0530067bc1832060d81aaa06aa1ba1290aa81ab22383722beca74329044e8abaebfb1e813b895ba74a043f804bc061d018fd065d8706aa018ae061f14b019eb5f2 (cond (Nat.blt j 17) 0x1062c41c2723a063d4193f066b019fe06dac1b6d769eca8749072a1d0241068c403b2e9410742f800feca4047d8cc818e34ea1fb12c1244c823bf06ba41ae76b26a617006685df00067e1d8c19b0101ae806b99ac5d4f10ac16a416ea96c75b04197e0019f5760068a81ba76f23f21bb3ada96c42b06a1710ac1064b0eb96f81a7b6a23a7066a51faa5710ac1367001a61068fc1bfa22d77010606af4fb8edcfb589299710ac122a2b53a54670618da946c8c801a76b95c73b040068f81bf722a00b9637047a81a6946846437e3af372001a3c06fd48a2e4f10ac1630370b87dc4b0400b5064a96e81a79063801b3606ce019ab56a0af36b441ab906ad59f8580df9cf01b3006c984bcd062e8406cd14b8cd1d80da1190794cc43f6e1a011e5db8ec7b058b0006ccc192706ad99ecded9d41aae06ac81ab45b7069d819e606d8d0f4aac36e54e013645267bb2a08641eca87190656ea0a8163ba82a064eea0a8109521080419631bc313f836d94a0112607d47f07f1e3002a418fe141aad6720a333f06ca8dc9cc01b2406be848d4f84d01aa9324060065fd6b81a6d06cb018a4061c81aeb462526064dcbd588818818d4a3b729c641069842a71b047824ee10a81540069f4c802941fccedc53a063c019f4064b018fa5aa069a59c0186e26d37ea74210907dd0842413ae4fc06bd83d1ff0b 0x4ad04ac03ea1d41feca209052b84851f9d0f28ac123fd84ea2b043fad9601b6ec74a055b2d7610e810628448c006aec19aa14789c801aed1b606689306ed01bac42c60193a00feca504193b063fc1c737752a64a52395f9d87ea4b04a8bfa90864176506122e00f066e019a663806bddbf879c1c3206ec01ba6064d819380699419225018fc6325e806bbddc956f64419fb3419ed6f406b8c02d94d0117fb290241b95ca4b055d42800372d80147e10025ce6e729ca81659f17983fb6da0147b068c036e4860177c009521204865d428143a875a40b041a71015b9618029d00c14dcdc880006e881b7a3fa064a0192a065e06063b81b2906c9c1b236ee6e61b00678419bf0db9638056e56cd5add8ffb29d241edca429051c470fedb38055634067b5de0006a9018e912006e8c1a34063ec1b01c3d00a8743049bd606df01924170edca74905de4183f4f10699c19ea38606c881b206eb6bf1a9066e02e58c20196ca75a0558c0194c081753a40b0490018e872a42a307cc6065903fb25a015f706ad1aecc06782e729d681c9ea75a04dfc18a595ca72a0400b696ca42a05bfbb7290241001a7506db8589db019bd068e9390183206d901c2e2614aa065fc192e33decb8749056fd9a65ae1d68106aa41aef6bc66c420ea42109045a019b43fe753a42b059729ca81cbea75a04187a001a6e))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x418ec93a842a048e002b20fedb480598cbbc4b819674374324f106ef01a41bbe2390af2002d94c4106d8c1b3d770776069dc2e54c6010688419fb73d72d536421a04cace94192a063d361b9cac13af864c72b06d3618e8163b06d98c9418b1002a18f10ad3a81c772fc44ba01af63d9a9da803b61d41064a4cd01bc6063bc5067d4306da9aa41a320b9541805a81df8ea800054321045b875b601da5a9c606d996d45b4006ab41b793694254e4664ed8710905b06ec019ed44032a1dc1064c01be1065a003b71cc114de01a25067cdd95a8c2d50860106d844e1da2d76a128123042ea96d74b050c402bb00b9532047e01bab067982ea1c60166b6f766d2f127223006c88192f2bb2fc27a001afb3f613b0ac100e72130418f4fec21090403b085c100fec75052a003b1c501001c4fac193906fb41ab306a8819f50678c197506f959d51941b3473b22406c7819bb1fb1ef96ca84a05ce01b25201c83cc18be13000a87410402a1c0c1128063b01c3d06af07bc1a6100e74250499b72b9d2c10790f22e0fec8429076139cac14b8489b0006d801aec066ed9b561f373106bf802d50d011250eb96580479419b1062067ac1b2a7311fa72306f8c1bbb43b067065a51069e03a10070d81b3806aec1ab5068f0029d0141fea740904029d05410e0fa7432904029c804100ea87504029c8441 (cond (Nat.blt j 20) 0x1686136060b8bdc3fc83cc801d3a36d07f066b8029cc94113d062cd3d8a9d2804e1fa54fc03b6a18106ec769fb12c1b5da73a0400ca2fb541d350a9070e9badddcdc43ee58e012f106e854e818287a23643236ba062b81bad2a27e4001b7a069fc84720eb06795328183b074ccd9829c1c380f7066fc1ab20698c19e72617b76f506e981bb20e56b75ef5b900edc43052b92f403fb1141b6d853a04df4406c9eebfb6281061a4cff61790ac106ce94892f40074b4183112912d001afb06dcc1a7806cd8c074b001d908414c1ced066f4021d5041060c8cf43b8182c07e06f065f94f03a89b0036e58816eb0fed968041ba77ae13b0819e046306bfc186a0ed12406cd034fc112dcabc51874b312d4ba001af606db818295396e906e99eb44e81d2733a06c065ed9e5af4182b061a448c19f506ccd3efb6e9d2414b595ba72a04ab3657b12c1d9ec85a07fb1086414ad1274b4001d43959e41a312631d4cc18fd0caf81977266ec8f76b041b22001aee5313ba064add84aec9dbeca9a040063e44f89a3b23dd2c106cb006732ff13e065dd19c8f41bf0269068ac1b2d06f0bf0669cb850074c92dc1979d742109053a018ec0b96428065aa1d2810612bcfeca879051c03b2a56010eca93804606db81c97aed771d2811e20649256a10a816fbda8e74b06d76a0e8101df00254c8410689eea35d2c1 0x41cb1068ac0194c941060a81962064f81ab63e707f065f0196c43b066b95c01c3b0f064dfd59daa91f844e40fed838043fb6160106e4f5075a81d2106bbc1ab87c9b54c09bc1c3f569001ae76f30608402594d8106fc51881b272700748c2281c3b067d8b94e982a139807ff06c994882d1bbd4d03071891dc2508420106080de1fb81b2d01ff41b24067cc19b95263a10d7e54fd49d4f6d3614e81065881bf700ed402e551014e0065f8d842e50c2010eca94805cc8006af41b6c36f7f706bf899c1cfa6e906e8c196b2c8ef6179d2c1b3d852a042067acae8ded2ec1f40070c51b14c0db83fae4e017e77e133c1a6362852c71b042e550a01b9ec85a04012d2c1c32070c01c2e070a819357ef7ed06bd84a43ae58e01541c3d070ec1c3956e141b7a6e02b636c7f43a836b06a801a7a7ea6be42d36a060f8ead095388fa3f9d08641fec7109044a4dccd9acf618a81006070a5fa1156a12b12406b8c1c23070941c27070ac2e04a01d6406199fd10d15d8ac849c18bc062f9ce92f41c3b61d06415217b1060effb1042414b6a82c41b06cf6a0a81001b2e06e901aab06e981b3a0b30a4067c448c19eb066cc77c1d3f58dc8186750c943dcb0618c18a112413b069dc1b6b5334ee180372a4014b74b2101bb77ea2ac7bc0b65218057e6db6a16814b816100606b15da5a001b2906dfc1ba10ae)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x157c06c00c8643048cccc8181c901b836950a01001a6e864c42b056a9d940069e01d30074e0032e9dc1074b4032ea1c106c764061c81cc1c6306e941bfe1b006a073947fd5953561074981b6f06c832e18ca41061d5c9c1877005432007f1d0ca412a80d965380436994e012a1fec4329041938678141ab45277342a24a65a100db864058a56847dbaa3f1ec10729c1820dbfea6a04edc047fd9eba6a043fb64e010fed958043072881c7e93da82a0419b2001af10619c1bef075c01a2b5793f5578a84b72b06576a1281001b26073f1cc81860061070c4ac01d6306fb01c6f0679819bafec7409052840371d9016f46f000dc744041b3c06f941b6a066956bc19775a0071d01b7806cb81af736a0b80727777b56e7070e802a58841066895f05068c860dc4218047d81a330dc642804dec6f74b04bccf7b3400071d52c0182c3b2001af100a964104183606cf41a2c1d4e43ac1b6d72656b0954318055dc19efdaec85a04254c42012836950e017ac06090bb0eb14e98868100031084c10689c3e54e990a8100c64200403b189412e6daec65a05e943694860101b073d459f6e7b1ec13eb06688006ce81bb3641a2d068a53817cd7bc2075d81b34070a1af55ac9813dd5e49853d81ce54f952d63f001b7b164612fcdf97f02a97c81ca35f85ee00fedb4041a230b5162060941b2c06ec41c34 0x1db8e74b076e3a9ec12b2fea7109049e004ba076801af800a871306e1f286c127b72842417a5743a10b04006fb81de806cb41afb2efa82c71b072a1086417a1edc71090426108201edba719050a9c4281001ab87a6681b60062e82594c2010660e5074fd9f569818b706dc41da1073887c4706e901afb06bd419fb137073a86073c01cec5a793a542a041a2032d32e101d039dcf1cf96e0db1d914e8842814418bd06c93dba2a04057e181b01a8006ac87b00372e84106bbc4c5306dac1def06bd4192d068941b2500cba7505df81b38062c9f0be074e19d95fc18b0075e818ac0ad071f41ab2181a36069c15ef6bb1da81d9ec76a0436a14a0174194606795dc74a057d5cb96f4db0db4006d941de906bbc192777909653180590b8074c99c15e41b32062a81c321e452e11cc054e15f363a852a054861c2c1001df006cbc18a7076e4633b069eccf57a5cbc006ba9ca01dba72c72e5a833c734366d9eca6a04d99d5b653a421a06576e92817fb0036990e013abdaec86a043e8006d841d5db4187b07c071b01ba22eb075f81bae0709c1caa0ad1b953306a841d37204ec1a255e71674bd73172d065e41b7a06de01c2306ea0efc19e3475066d56f81cee072c81bb606db01b353a80f656e4a17b57f372553b071e018019819e13f10645bb0a6065069c41d760dc52180403150841101c27) (cond (Nat.blt j 24) 0x4206ddc1aa77b53f43f3001a0665ba42a04bc407fe072e04f89a8192c12d073f44982c81bb86f4064c019322b90bd0bf07952669700fed94043fa54e0110b919806a19c8180191591fc9eebb6e9c24106ff8bb58ee90a8100995fe42e920e30779c1b3f06ecc18690a20054312041db63bd064a81c39078cc1b2c4b80054212058e99c8be8cadddc02a109411f8694f821f006aa81ae05a6181bf9016fa57b1d2817ea224336743a21b07f288424106dc00070c81e2c4b1634b84c72b04c8e576e128106cff6e39cac16cbcdee0af60869c2c1842a70b058ee08681315420a04258c4201001ba2063e81de4072881e236b806dd9ec86a047845cc1ab14a762aa84e72b04be8007906dfc18f90ed077848c41da33aa066d403b1d8017d3ed7e13b1f902941d21124074bc1d2b0c2b5ad01a42d1e901c87e85dbfaa086416e72a306ef00074a41d2d0ea753a81db006ca01d81b7c060c9f8818f6788063d0284489ae01c2322e1c183e062985194a8427b5ab35ee2e0b286c1323501b61feca1090400e76939c1cc1b79063cc8ac1d26074a8183bfec8219076fb21a815257b10fd6b300db932049f018a0063b96f81daa06c88182c7bc600150c08107a063a43a81cba06ff01cf806bbc6d41a6f0ab43f93dc72a05de36eb9d2c106ef24ee90a81307b94c01b281c1cfd0fbb82c71b064f6e0a81 0x13ec1ba1a0077ed9ece4bb1c86ab76e5b9d2c196b874a065ae9d2810feb958058fcd070901bec3c58f2e10ca413ef001cf35e1637070880065ec1cb4743ec2b059c04c99bc1e340718019a834491d881ab2a64ec2b06a179d2c11351370dba858044d58e10ed92e9ca81001d3c074e8e065ec8d9ac14a01ef5061b402594c8107a9d4b01e7306298ec018ac061a9266906688e80f981c285b1843b72b04d06ddfae3f1ec1d9eb86a075bae12810cb065c00070cc1c21062dc1d76065f419796aa2b3076d81e276a723c075b01b7b0c4c428436590e01065b9d10095d843a05f903acde81afc001d30065d5adc02e9514100ba950041db0060bc1bb906cdc02dcc9410759e196dcec106e9418af075b9a881d6417f2ab6700d64218045125aea12813b75657af2b5bb1d2812c1af0372001a792c1bb1001d28074a41d3f061d01d61076a656e9ce8137d00a731504de8cf49941bba0a5dca21090418b9b84ca2b05976e0e813310fed6580610f28ac1d6ec84a04006bb57e8cdc1ae532d062009f01eef07bb4be19d06f01b366a606aa9ba80190c94133000a543405fa0d06f88c53607606fb9fc81c8feadb29d28110d8656e90e81180290c941005a81bb200db952056c43cc36590a0106203290842412f800ca84507fb29c24106dc8007b801bb106de41aa97b73f637d37a0002e994017f7))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x1edc4109044073d419f25a7078a41dbb071901a365afb5d863a048cc1dacd86e42b040074e81d2e06fac1a6d00c8753041d6a1f667d53c06db94fc1ab27ac32172e078841dff63c066b218b106c1072c07e48bc1ab9001d37071d87d19ed4e9ee1ea9eb81be406fa1694031d9541101a7d733073a81c73081f3b073d02d8fe81e223fb6f745b900076855b41d6c6e23fa6b6865c43b04ce81db8001df31f06777b0079a8bf01be4074bc18ee076bc19681401d08081075a7fb108241edc420905bcdbb489dfdc1c37073a15e801ec6737a22f707998be01f34073b48f418a83f36bd16f6f0077ec1df7077d419ba06be019a2073841ce76e00729c197818db5f8b21948641b3d652a040074ec1d786701e92f506ef489c1f3163f6fbfec7429041ce9295e4fbc1aee06be81b283f06eb6aa7f42a03f106dd845f5065e81c326aebafed6a041cbc1e57590e81007959b1dfc1bb56a27256a5079c4fbdaac0075cd4fc1f2c07394bc019b2077cd8e8627c4c1bb83eb3ec6f626d6e70769418a41e41c8071153c99ad5d6e5b712c106bd5ad2d7590e81d64ec2b040071d01cf706ec81d6f53b07ca018a0066b89a5b8c1ce12ec077bd8d8031c84c12773b6579d2c100d9650041a8ab41bb16ff00dca25041bfe13806dc81bec13906de0ef81eb753c00c8747049f59e44edbb401d509c107c801eab (cond (Nat.blt j 27) 0x41e25068e0a8c9801ef4072836fb1da8166718d941a75069ec9bca0c96218053b65b29ce81b6ca72a041dfb073fd8ee9ca81008e8d9bb6e90241334063947062a48a01cfc077e019bf001aa4071b803b6e9416f307aedcdc1ee5070f4d909e88dcd8c1a2507ec81dfe187854984071fdfedff4dec1bf3069ce5ae9ca810d9621805f945e8df0192b1b800192e278b87ca4b041bef069a41c7332e001de1069f1eb01f7a5ad0ea06488192c738edb8749049e2576e0e81066900076f81c2110d06d8c8bc1ee933b0708c1f2a078b01daf076a41d300f21bf00c741504bf81e3d077cc7d5dbdcc9dc0fbc1ac1e6f6ff5ae0731b826f6ef071c01c3e0e66eb4301ab43296da84a042cc0073841d7e076eca00c7641041b3f22b33706ffc1f75269fec6429041f726a0063db9ec6b041d2a06b079a8be5ba846e60ec07ab41d75078e01dee729008642105cb1da8fa4194af41b46c82941c381b6ca84329040074f58a41f6e075941cc19b46a90a95438041ce4066ec1e307297284f506cac7885a403699501001d7522307af4cbc3fb6de016a900db9710445b2381b6906c9c1b3306d848fd97356e307da40365d5c11aa0fed75805c06eb41cf46d3bc0075841dad1fe6a57b456452c6a406fc81b7606db9ce1595cc00371d1415b400c742006e5b1cec1077e18981dba6fc077f01ce8068ec1a67 0x41a2700feb85076ffa1a810feb63805a981876001bf106bbc8b5ed8371d4a010a6521805edc007827a3a606c06b901ae63a707ca01cfa072c0af41ca006473607bf9de83069a01a41ff507aa41e612245695c19a40096522041981bed2297b2073841ab51735e2065001a81ae407c981c7e076072b8e94aec1d653a406b89fc81fe0278078f41a70481ea507a8c1e7f0c7e4606fb0a6a893ba72a045c45f0880007a841a3c06cd019225419484201074b8a752a41b0419f8077a01afc001e7e07a801abf072a5d72f07bdddcc1f21071e4dfc7d06bc21fc066cc306bd41d6a001e7507ee82906dc1822067a8ee42940079e01e7c06aedfac5d819b1067d49ddddc1854dd0428117b277240079c81da607edc1e340699cdec1ab96a80a126f0718c1be306b859fc0329c8c1079172072c01cae060d01d65676541d2700a42050419f11763ac75bedba41904bb6ca75a040372914106a887af67b2da810701f2b82c41b045cc0077d81d7e641faf068fc1941ab3071f4dd0aa81ce75e237306ac499c406eec1ab91f7ec7fa4b041c7e9084241076e41d3c7a13a411e81df85a59b45127069ecd001df306ac01ef2071a81c7a3712a7073901fac5bf37006ab89901c38341e29068f05372070801c7406bb8ea01db800a752505dfe5ae9d68177d65ba72a059a5fb4594ea16e8aa00077b41fa8)) (cond (Nat.blt j 29) 0x11a106588283907a8c1ea17f916f63e138001df43e9070c4e557a01e3707ee0183f329071d58f4dfc1dbc4a3341de20c1d3706abcd9df8018fd267097acb001df3072b8fa145e707edcd078d8ca18f0df8c0778403219141074d41aad7be063ec99418fd168065ecaec7f41d29073c41ceb6e8067fccb45f81ea053f064cd6d8193b2291360d96508043659460106a85c8596a0828165a421a044e81cfffec8209041a20d6eca4a045aa90f20ac100efcdb41b7f0709cacc1f2d6aa779099ec4dd29de904b81cfb573061dc884c94032306991e8c006a9c1bbf074f4be80075941de706f908064b01fa17be5bb076c4031d91413bb07af81eba07ae01a7d172069941da4077b8196b07f8c1eae075b81d6a6bc068ec0254c0812e863642f10da01c2206de97c8a9c26a57315697a2074a01bb62f700ab41ca13b8734b3dc72a04a981862061d8aa419301e30769c1aea001de22ab6aeb9ec76a05cb4a989d0007780aa41f233b50a707e401de8081ea60788cbe88e5de9ab1eb5cb01eb4075a01a3f001c7a07aac1e37076fcaa01f22066981e6706980032a1c81224077881de63b307fbc1af10b962206085ca81ee8075981cf5071d5ac1da01a3d0669d8d01b6173507ac81e6c0768802a5944122806dc018381f9daeb86a057f003721c41207a019fc0b7fc4210906e1fb12c1061fba1ff12c1 (cond (Nat.blt j 30) 0x46dc1aae078cd5f1ddc0078a81ef60646e60709c1ac196f07f9018215fe07fb8ffc1c672f65cc20694706ba590f1cac1201cb807fc41da0075f81ff46727220c186c541f330758036e992017b2067dc1a3777f07ad8aa4e98a941fea001e273fc071909101ae6075f1c801a17ec1feb0611a2072d99c01da25fe081eb507ac4de019f63e4074e8e94ca8007bc8bbc1801ce3241c7d776b96d72b04db0fe81c621c0190c8c106b8c1d796fd441d7d72517f072cc1c210065430040194c9c107d96a590ca416bd2ed3a4062065981fbb7f806ae0ae81dbf2b7066a21535cac17ec001dff079d59072f003b71dc1071d5dd1f5f2077a0fcce858ac1c3b06fecb9c1dec0d7d5db8187d777065ac8f81ea6077881d677fe6f7081ab51aa7f8076f1bd19959bc007aac1ea7067b03b81d3063b320001dfc077a893f1070e56757c01e3f060fc1f267a6201d330c1c27072ad1b82074fc8d8193d5a01a81a307aa80077edc073e81938074c97bcfc01968288ec1dbf4ba27a4fe07aa469c1a7e7f556c2a8064f88f00181de83ef070ddb081f6d3660658d6fd6f8193b001df9697b41fbd662141cf8064d86060f01f237a33ee070d81de32e207cf08d48d0193a456f46941ea913c65a843a041a2b4b70da4218076bb21281001df5081838597a41dbf3ea3786223c197e078e01fb91e6761077f41d3e 0x13c5067a4207a9d2f01bf70639c04c4141f3f06bf81e2506af12c4d068d01efb071901e6bedafe8b041b31071b7fa1d06413dced06b6001fa5076941821068dc03c1e677ba281ab60ffb61d241071d418eb06d9d8c001c1a2e07bd4dec2076d818e006c817a40301ea30799070c1cef4b207a9721bdd2c100a378101a2b07bc81ab70798856370767f8b9da64a07f2190a41181e2a070cc0078d47078ffb6bf22c100a9745041efd077fc025d008106bc41c6b07cc81ef0066f41bf7068c41a2fedaf76b041e76076dee76996810738c1aab7b3001f2107f801eab073c9e910a8bf81f7814287b07cbc1eed07bac1ee96f106fe81bf806fd01bf2068b81a2c068a949c02619581079cc1d7d075dc1db4072ac1fa77aaecaf76b04237a7a36ad3deb0ea81c746f007aeced9cb01a22068901ee107680bb0cd80427081eea06fc41a2b075d4d901d77075ec1ff007b98187577e07cf01da35f67bc0688c19ff7b8071bc1c6972b067b41eb8001daf078c4be81cee070b81aea077dc1c81b18941976079d019ba07fac182806b21bf4ea0196285dc74a05aa851a62e67a07ba17ed8ec74a0420a1cc1ebd07aed2e4595ed41da606bb818331741a92a217b23d06b805cc0078b81dac076ac1bc1c2b14031d514106b981df3073a8e92a771d2817b6daec75a04ac4196e0662f46a577b6f75ff))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x107d993073bffb71c24106206d99a8419ec6a2079cc1ef006c9819ac56c09843180446a506198fe01e7a0728d90f1c6c146e7719281001ea907500c8703041bab07bdd3e90871c2c1edcf74b06a7710a81001d3f07ad41ea407048184e0a18002a614c1070f0398ba41eab06be01a6c07cc41b26319dc1ee67792c19226fd067c01ee20799c1c741c18634ed060801cfe064d81864061f5ea9ba83ae14e012018e9077c41d370eba538041a6e062f819e407cd41c7e0a85438041879061f41d2f4f285c642a0771bdd2c1001a41ea5074a81f7707dc41c7a06bf1bb81e2306393fb71c641edcf76b0594b1c6c16e101ab93b5fd9ba81d26071d81f730065402a594c1068f825f637506ce018b2179001e76062070bc2e41fac079f818f56f02c18bd0edca98041e65077ec1d2a06bd19fc1f69072c81bb02ee177a9c752a041b35061e41e38061e01876001e7f079cdf00ec8710496a1070ac1e7a0a0c01bf5068f419f70a1a41f2266606ea41b29078c05068e41efa06bcc30eba638057c018b86eb180079c01a370b307e981bf75b606fedaf4287d67007bba4ea14a8101a074d41d330eda9680418b46fcfedc749041ba7a9dc75a040581e6e4437e106edc1ea7082828068d419ef06b841bf907be89071f418e906c856b12f81e28067ac1abf077e9f9c1aff061bc1f60015079b7fb6a1241 (cond (Nat.blt j 33) 0x100c720504007f94031c80c1001fe300c720104007f847c0007f81ec00079c01ef307cb81eff0bf06da0031d89416e60a707be8fe81c291350a0a01ef672176c5660a38c28d8c41c3b082982e41869070fc60b1061bd8d000bd062f029ea771ca81fedc40904031d494107cf41f2b4ba06f9c0070e81d2007ca818f2001da5060e41ef406dec1b63078b418a97647620a1f1f142a80076981eeb0b712e0a0841ef3076901feb07291d0edb9380403b6e5010edb958043b6e52010edb968043b6e4a010a38828750a294282806d901aae06ac81aac07ee41f7307de41f6d0ed9638041d3f073841b6562b62cb63c72b043b6d8e011828f36b606e8c6c01ea61003fb714107606ff0ce84bc182e96dc75a0418e5061f418e406cdc0076b01d7206499c841c66075d018e36e906fe8ce2e71d4a810638c007af41d7806a981f6b06d80480c8c1ee507c81ff0e075b14bc1f227e82c3b694e01241a2907bec1ea0062d83ac032190410eb8658041d670c19210edc658041d6e7018f6001e360a41d37aeb71968176c677a5dc74a0697710a8124f001df7064c58e00078c41fc03dd914107ad81e41f01d0036e9841077d18d40078b56dc286a0629de98187c669062a5d941961001ebb07abc1ec1c68783c81fe507addaf8199d06c301e6d078bc1de463b0eda958041b6506a9418f5064bdc981fa6 0x1007bfb6ff1ec1007b7b6bf1ec1007afb67f1ec1007a7b63f1ec10079fb73e9ec100797b6fe9ec10078c5f401e2edbf76b0401e0ed9f76b0401beedfcb6a0401bcedfca6a0401baedfba6a0401b8edfc86a0401b6edfb86a0401b4068dc01b3edfc76a0401b1068d801b0edfcb5a0401aeed7fc4b0401ac13b006afb6fdd2c1006a7fb6ea2410069c1ce60069bfb729e4100693fb6e9e410068bfb6e1e4100683fb6a1e41005fbfb729241005f3fb6e1241005e859c0179162005e3fb6dd241005dbfb69d241005d059c0173073f80172fedca29040170fedba2904016efeda62904016cfedc42904016afedca190401681210059ffb71064100597fb7086410058ffb728241005843a40160fedb70904013efedc60904013c0a2004effb708241004e7fb508241004dffb704241004d42a4013400fed8504007884eb00078801860001dff061840077f8ea00077f4032e9cc1001f6000fc87504007cf8182a001f3d729001f3c0609c007ced2c4007ce85f40077d1a840077cda900077c8032e9541001f2f7ba0028bf121001e7e22a001ded00cba4304007cc1c90007ab41f8007ab05a4007aa8484007aa58cc007d99a001fa006188007dfc9cc007df9084007de00210c9c1001f7d064bc007df1da0007dedfdc007c881ec007ef4031d8141001fbb00c760104007dc0031cc141001fe7)) (cond (Nat.blt j 35) 0x41d2b0a0b81aed065981bbd068f01a3d004d829a512a0a1dc1f280aa8058080a5f41f3c07c881ab806ad87ec286d07fd41fa407cd81f24077e81cee063941c360aaac29630a0cc28f70eb9218041e21073bc7f8036e9941101cae068dc18af066e83ae18e01069c01aa9076a7f71d02411ae069c000a0b82a7b167dc4210904ac01b3c06cd8d44f004e42a7912f0a5f828700bc0c29600a4f8293c074a41cfd0739c282c07fe02a6507fb8186817f077cdf9c1ae7063881af1077dc1ca90e11c3a54b41b3bb9ed86a0401370ba0a1a9016e07afc1d610f81270f774207ee41fa71fa0a8e41c39068c428f60a0901cfd00286d07bfaea3712c100dba8505a881b380a19da0a9d05801c2a072d81be40a3ac1ce4072c8f1a206cc81b30305e01eee0729018312aa147cc1a20772ebafc8b0418b8a6d742a0429f10a0375b9ed76a0400a9c01ae600d87430761ff12c107cbaed76a041f7107bc418b20a0803ad94e01865dc2b07aff61a81003068f01abf066941b231260a1d419eb004a02ac2a680a0ec1ef012d066905b02e994a010708428e6073b41ff41641710a5e41bfd0a2f81cb7103b698e0176506c91d903981d3a00c74030402829859c1bb4068dc01feedbfcab0401fcedfcb9a0401faedfca9a0401f8edbfc8b0401f61f1007d41a38007d3b6fea2c1007c81a39007c7b73f5ec1 (cond (Nat.blt j 36) 0x1070ac1c803ae1901b8edc7a041cf756febfdcaa048fdc4219041b7700283d0a5f41b26069c4296186c210a04036e59410a7e8297d07fb81d62069881d60068c0297912d068ca18f70ac1b93dc2b041b7006dc9d069568ebfda6a0400a2a46dd3176070a81c2607f881c680a4a440a5ec29790a5d41e7e074e81d380748028670a0fc2a7e0a09c1cfa073d819771b806ba14ec8a418f27e35f807ab018fb0954208041e37073841e7537d0a40a1901a3d06dceebb61a810100709c1fbf0719429261650a6d01c230609459828a607cdce27d07cac8073cc1c67067ec292c064c03b6d9601145c43079e82931071a82a3d07fb06dc1ae4b9dc75a057cc016f071902929073f8287f1bf07be01ef4badc75a044ec192f0711e51bf001f322c9071882927079b81c22073b8196f22107ee81c600a4841cfa06ff828bc066e01a6607bd81832063cc19e61b394ba63a0418360a4b0192d079d4007cc091c40a4e41c2007ee16c428ba0a1fc2a2707fdc1fac1b0071b81abe2350a4bd7b87a81b22063bc5a81e2e079c81d74069901ec2865129068c43b619601864dc2b040181bfd07ed56b8283e0a1f02a69071b41d310a4b02922074cc1c3d7fc0a890293207ea46b40259408106ae81af206bf2197102c106efc1e211234bb441b650763a630006fe81fb2070e01bf60a2d028350096530041a2d 0x10769c28a00a78829e60a7a82a690a99c28a80a0ec1fef076b41daf069f41aaf0c5985dc3e078c1c3d070fc2935061c42a3906dc7e9d08641060fc8a01c6473a1384ef07fa8007ef41b390a98c19e906ae81c3d079c41f2f00dc7250771d0864106600dc421047e42930196c8686e1fb52c1074e400a6fc29e10a78c1fa406bd02a620a98028a10a0d01fe8076981da8069d81aa82c507ee01b34a8edc7a042a3d06ad01b61079ac03b7298107ef81aa20620610feb868056b5f074d401c29bf07e801af00a0c01da40a8f880a1f429bd075f028750a1dc61fe0c1866070881e7213607f801e3afca87490428a60b922306edc89c59dbe0072006da003f6e941fda87490400a8e41fb10a6c829b6074bdcadc84de45a04c56cc1fbb001f7a06ba8282a075f01a6c0a6e41d7e0a8e03b6e1a0107ef428760a6e81ebd0a6c029b40a48c28aa071a4183f4e54af487de4ed50a81074b1ca0036e1cc138986d653a043b594e0100edb6406db594e8100ed8640402d94c010bc0edb538054817d4006f9dd0b286c1fc7421905d0f042c113616907efaa0b706c10c1fa706f9c2c8007d906201b601f29d08641076070bc00a69c1ff8075b01c38060b828f20a8901a6c075a81a3a07eb028650a89829a30a6941b3206cb81b3406ce019290a78c1a79da74219041e65da8fc7b042c4706bdaebb71e81)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x106bd82ea14a01538421a05486102c17a22aa06cd05c72a3dd2c165dc42a044fc1cc02240a1a01ffa0a9f81ea00ab9c296a103069b0297007989ce8287606cca1971cec106bb029bc06bb81aed06bbc007fe02a7c0a984adc1c78064c428740a1801b72001ff70a9ec1e7d0a59c8f42ae40a980ad81fe90a1948842afd0a2a8287d06bfea5b1cec10a6dc29b106ba81a220a2fc1e3e06dc01be20a5b028f90a1e01fbe069a252a14e81071d429bc0a3b01f2506c881aff27006c8419f106bd0a9c1fb777a06d96a7190a812aa001fbf0a88029fe0a7e81f23076f428e47151e31e2078ec1e7b0649c1f25078cc2a3c0a3c01caf0ab805cc3081ff306db4ac81c730a2b01fbb064b01db106bac1a3907d941b6326d068c41a300a3d01a3b0140a7ff71d0ca41071841f2106bec29fc076ec28e20a7e01fbd07d946a4483f5d0ca41248e8806ab81dea16a575d2c100eda94043b6a4e011d9941c293400a7e41efc009542604196f7682a606ec41b7d5e4071ac261482010a4f01f642a4127065900076bc1af5065b41baf0029f3076c829f507be029ef0abe01aee076999803b03b654e01182a6d064ad5e819b40096526041d280c1908420106a8c18a1076ac1aa7068ac1a2d001f22100255090106ffc00a7b4283806dc81db0076c81aa006aca10b1c6c106fac1bff00eda640580029e8 (cond (Nat.blt j 39) 0x429fa0a8801cb70a6bc29b50acd87f89c41b73069ac29b10a4d829bf07ffc1b6c09f9018ee2bb1cadc0066e9aeca5f6316420a04007fb078c7ec5d41ff02682600a6c8029d0941448ac2aa4072ac1d7b075942a260789c2934072cc29ab073dc2b3226d16a07f8c7cc28271429f6101b6f0699c29ad0a4c81ffb0829fc074f42afe063e8b84a9c1966071b4b981967060b41b282e36ba0a4f01f652e41782e5001d6423e0a6c01e2406d9c292b073d1ae41b277bf063a4ad94ea10a812b1001d620a88c1e2400964360429f2077f48ec1cf30a2ac28230a2fc28ad06fac1be706fa41e292bd06a2a31429f80710789c1c7357c06c9c1cb3062c58ea10a81842c70b0403210941527254a07002590c6010a7b4990186895ba63a048f90c61c2c1a63d72b0418be52307006bf18ea086810ed6438060871c2c1075880074d429f622f0739c287d0a2e428a7077f41cab2029ee0a7b020a0dc6947f5ed12bc18e627706ef400a2981caa0a2e01dfc23c0a5d818b322e07398287e0a6802b21075d996ea0e8195ba83a042fc9d01bba0638c1929077b019300819a47fb7f7070f1fe5fe802397ac062d8ad05edee65b710a812c3b65960112b0028a0072902aac071f02af100985420489c1cbf0a5e41ded077cc28f256806bcc18b595ca74a041c7e06ed05f09b8282e7f2a85c74b05fc2a131c2c1 0x1072e8371d0a01073c43b5fe86e41e801270a20a180282407b1fb1ad233278073b028282a60a7a81d300ad85a442b7a202bbe06d8402590881062842bee0afb1fe019223200094325041fa82771e6009543605b1ae0a8c82a2c082b6a073841ce50a3b41e6106d8418f2073b41cf71eb0a1f418eb0710720765b70751b506ea03a41dc00a8c429e40a0801dc7dc32a10a010da8428042ab71ee3c28e4641bfe078f818e806cf81cea0029200740a0bc1b6c07dac1e3b076d46a828e50a38c18a22ea1ed6ec0eda9480429ea0a5b4507df02a33075c01a7800c8635041e6b079cc25504201416320a040078d828e20aac428e4076a028be060957f81a3007fb29531cac10788d7fc193b00c8625054ea086816800f707207fd01ac5f41ff81eb2680a6e8a17307fb019f92700748088c9d82830075b82a2f078c0293d688d0197807a901cb40aab41a781e40c18f6066b1fac282406bd02063fdac01971078d82826065c01cfe065bc19230099c1cff0a2dc1e27065adbc1ac81d9ad5f063c81c7b6e0060d5afc1879001ff21e922117b07fd89b899829b82182320aaac1cb2076881d6c0a8b41e28073f828b60a0b870789802a590c106a941969072d4595ac1d071e41833061dc30a88829fc0828b7078c56981b31072f418bb30d394d165355001e7264073f028b40a8ac1ff0060ca5aa10e81)) (cond (Nat.blt j 41) 0x4292b076ec2a7a07a841e7d0bd2ef2e82e200c7105041eb863b0629c82bf06eb4021d054147c0a6a81d695f0074b428ff181e7d0a9b829028b9227142a65b71d28106de59371ca8164ca72a041f8283e1f9006dd5fddcd481dbc1832013e58943895f802b92e00a1cc4e9406f8c2b2f0b5064d8cd018391428b307cb42b740a9e829f700c75050430a9a41b76079c0d441d6206be0e0f406ef81b797ef96ba85a04bcdfa44f46ac1b350bf2002bd0828b0077c04dc2c8cc42870441be00a7c0ad8192d2b70a4801db00a9bc1daa079d02a6507b07d06bd8c2f00a7e81a310f27e8066946a850a0004d82c500a1bc1bbf0acac28ff2b5064c818352429ef064b0ad8ae8af02931076bc2a6e079d42b2d0a2948947f49d45076a41e730a3d42bfa0a9925771ce81065b420a7e01826060ac18a2064f4bb81a2f0028f31fb2730aba89b11a828e50718419a27b596dc72a050e01f01c701ab001ce90a7bca84ac98b0ae02a62064801e6907494296e0608c29f507a941bb70c3dc806ed81d270a1d5ddc1b2f7b295dc72a0428320b87681ac008a87b0359486010a0c1ee002ae6282b40769c2b7f060e02a3c079ac1b6b063f020a29c7f47d41ce50748429eb7ff0a7c41ea106ecc1bb211edc3cc282f1ea00acc1f200a7a8506bb0031d01410a7bc1bb10e706ec19771ca81a65c72b043bc6ec0 (cond (Nat.blt j 42) 0x1001a36061d428ae06df82c322fe0a5887f3ea1d024107c9419ee06d067b428f91f313b00293e0a58028b817f079070a0297a0a5a01df80aadc1ebe0fa0a98829e9107dccdcb801fae668071f819018b10669c03729d411a207abc19f30a3dedb71d2811f0062f57061bc19790ef061f006cc98ab828b517c076070942965077d42ab40a799d0f70ac10a8f82bbf0a5d81eba07ad82b7213c0f60e44c1be86647b406f9c1a64276b84dc2b0429250a1fc18e535500b965004cc85f4406684596da74a0610f70ac11f7062d428ec340071fc1c791fa16a1402b67a4065f41c2607a9a5b61d2817af062d07e2dbb6128100293b073ac2b670a5b41deb0aaa81eb106e86e5b5d2c11ab06ead4941ba6b64dc2b045bc3ad90e010029370ad8c2a7c0f507aae5769d28106ea8196c1ed0739028e2b9eda6a06a1370ac10eb95380418a70082eb2780a2885a418c1bf20a5902932077882aa107aa01ea40ad804a82b3e0e42bc073eae371d28128197006988c8440a3cc28e10a1b430a9d83bc1ea55f806e944b41bb4074c41807e41867fca870904196300292f076fc2a7e061c0186b0628c18750029af0a8a029600a4b81dbe0a9f41ea40abec9bc8b0186e07ad8a9032211fe778fa84329041d37061a419320a9c81ea1001dbc1280a407a8060a9c41b7d061b41834062c000a1ec589c06fac293d 0x10e8070855a0192206fbd5a55c46b419ff70842411b306fa400b1901bec3301eb001e25076ec2ae20b18c1beb06190cbc7a800ab1b112c1c2c22078901dba0ab85007ba029ed0c20a4a8a809e0c801d68076982a6e0a3d01c367f606eb828418311380a2c88b1fa00181db90b18424fe0788c2ae007b9c6c0f0a3a42a81c3912b07e8c5ac2bea0a9b41c3536306fc01bf207936b7351b522306eb44dc2800141e220aafc1ee61af076e0e0609428e80a9070e02ba617012a07c8028a807ca8ae4bc0b80293a0a4a089c1be8061b828b407e884d82924060d4ca02a6c0a7bca98da8029d4d41070cee769d68195da72a041ba90028e41ab0a5070d02ba216c0a3e82974126342c3c06084ca0a18407bf028a407c98ad4af029360a4901be4061a828b007df82920072b81dec0a9a0a88d902ab3070c01dee070bc2ab965da72a041ee716f263264a87fc4b041e6a470006a048c28828e1070c429710adfc28f72831c19cca8adcbf81aa236108292127726f074fd2fc2a65077ac1c2d0aad81c2c07b941f8197616d0790029700adf01f7a162079802a640ed070b02ab5070ac1ee407d06f905b01f88e00141f2b066941a3b061e81ee30a2cc2ab406e8c19f41029310a2ac2181d03bc07fb0a1f81f202e62b61fd06ef83b828fa96da72a049ec00b0d0c80ab41c01ef400182f07bc428fb2ac))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x41da5075fc9c32e108241fc7410905ed41dad00f0a9dc1eee2b30a7dc03860a1e42b6607c942a2c0ad882b685e907cb429e9077d4ac87bc29f60a5f4019080c107bb01ef800ba871072e1882412b60db86480401c90ad8c1f220db9438042a2e0a1945c41bf372207c8c1efb07acc1eef06decacc1b6ecb86429041b710a8d41b7c0040a8f800c2b6f0032fc0032a90020ad8000a3e870adcc2b713252fa2f9068c41f740a8ac20acec2b3913c47a069b81ef80a8bc29ff06e90eb80182b702f807dcc1de90a6842aa30a1b428f97750c2a730a6d429a3072f419b6078e45065bc2af82bf07bfd9ec247806984ab40142b6f2f7072a828e007dc82c230aa89dd01aa87ea0a89c20a6881e380abdc18ee0a6d01efe07be81c2b0f23383220ac95ae0287c07fe01dbc122063f078cbacde018c1ab9063fc19e707bc000adb8bd9dc3fb218a410a3902ab70020adb0bd01f6f0b0802a7f77106a95f9c1de50a5f4bfc28790a3d42c3107bdc1e3507fb41c280abd01cb9072f41efb13c06fac4941d3f075845a819e406fd83b83f41fc00a3d06ec4d82d41c640aec029b60a690293807bd81e340abcc1efa06fa8b0a4a01ca40edc748043b71da010edc758043b71c6011ac00edc74042ba70aecc1fed332ca8ed7b042b6b07ea028ba16d0a9c829f50a4a81be81a911f901c39069dc30a9e01c22 (cond (Nat.blt j 45) 0x113f077fcdab2dd0ca41078982b3b07d8818ef07d981df8081b7c6f86782f67e0064dc1c7700206a2e60a4ac4f42cbb0ace81f610a9a02a6e078a41df12f33732b90a6a41a2e07edc00680690660ae842b7d6ce0afd82bf40a7b82bee07d901f66070d019f76f42829a82f22780a09890abb032e51b9078a01dfc06de8bc36fb29a810a685f8c00670660c70aba880a698bc0c0a7b01f62070c82b7f07d9003b6d9411eb06ddc1db707894ab06d80065062142a6f0aba060a690c882e8842012732429e907cfc1c2f0adf87c4183d00fca7507fb2886410a6ac07c18418020a6809c060afb02b790a7981f3e6ec0a0902bfa0a5c02b754c2b7707cd818721bc0a5e81d2e2f00a88d4e01eee0018050afac2b780a7941f3d6eb0a08c2bff0a6841f3b070ac2b74482b7a07ed42ae30a9a8b0dba49faea3f1ec1076c8ac87900782b760c29e307cec2be92e200dba66041b6e0adc4f07ea81dba077901dac2ac1e201c602b70382b7407ccc2bb433750ba4617d17c0a5e468c207c9c501b360341fb00aaf861cb9a576dd281635278cb8421904799ef81db6014602bb033333d402b6c28b9403b6e9c10a5d01fac0aaeb2dd0864100ba87304b805d880a98c2c6e07eb109c2abe0a1d028a00adb42c661a01f6062fc5f41ba406dff2e14864106de81f3107cf418e90f893a652a069b6e16811a01b7 0x42b2706fb81b3e06f84297506eb01c2707adc1eb9072a01bf30add82b7c06fbc2b2d079bc1f750a3941baf0a5dc1a39070b81cb43b2070b400a77c607ae8c8cea0b9403f29dc100fca7004bfcaf4ad0e8cee028aa0a2e86b829fc0a79029640adf42b7306cec02dd09410a2fc1ead068c41cb196db74a041941c7d2f60a2b0068284bf829630aa9840a4f4293b00ca7220772bb1ec14029b92f737b0a1cc05d20ac88ce46104c4036594c13f200ed96404ad4007a503336342b3e07dc418ad3c2aff102aa044bd41ce03f000fca8004bc0dd81bb7200481e01e8cd02a7e3cd0abf4b0acf01f6f062ac2573241bab0cbd8293b56306fcc1feb2e9001d9107907fb02a7d0aaecab8ca828683ed078c9a981cbd06ea81f22001d41dd00782c2afb3e4004210104292607fa8cc480ace41f6c0a99c2a7b30183e0ca7418041e3963a742a041e242fc067f0dc0df428682ec14292e082ab72aa0a190fa5a881cb906e981efe001d0c0a0955b72e1d02410abc0036e1981072dc1ba3072d81beb001c49102af43ae32b00d6534042b323712ea2a507bc42ab24f7b87fc4b040181b8ca02a720c2bf3067f01f690acf81f650b2d02b662ea0a4bc2cbf1610a9e01e3707885be0db02c2f102071edbdc1c7a2ac2b0546d4006b06d06a142a710b2f82a770b2cc2b6532700d8653042bf1067e8ba0292d)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x106fe436508601073b8036591010a3b0cb800bc0bf0be0e00786829797c1ef3069ccd9c29f95ca0a3f46070fc8242d310b3901b69066f0507cb48802b0db4282d36b0b1b42a770da821804cb8bc01b81fbefc82109041c2f069ced9320ac1072dc00b90bc0b1c42b240a9dc29fb669060dc1fbb2eb660072d9ccc1cab2400bb0acf820ac8c29fa2362ea002e8cf81b700a8c400b60b90710a6a02b3e3ea0acf0182e065ad2ec2a3c07ed82ba70668d8bda801c652e81331eb069d41978001c02dccfc29f13c24829713f63f50a3e41c370b2f0406d8419b4001bc2dd10a5c0fb8ccc29783f00aebc2bab07bc01ebc0a9802a3a33b0a9a01abb07ba01eb2fc86329042b7c002cc1b42d02c82d5407ba06f8cf029ee3b30a5d01a683310a5d828f21430b1a82afd0a9c029f4662060c01fb433e2e4072bc1ca4fca6429058c01b41a69001ac2cc28f0065f4a3ae34296c3ea3370a8a81ee207af019f6079e81bb807f0a083f210ca4107ec4cf4c841df773f072b01a67069ac00b10690b02c296a40cb4297236b0adfc7e01fae0a38994e9cac1653b72b042a382fa0a8b0ccc036d958106ac81c34074ec1e2f06acc1a670698e576d9281072e41c323b732a1730ed543804de15371ca81002a818840a58ce941f213e1241ebd3b72e200fca8504af8bf86c8ae25b6e0e811bd0a8e429ff0a79c2b70 0x10a9f41f2d0afb02a333230b2ac2a230acf018eb00fca7304cb02a3e0acd4eb8e8818ec5ea0abf400f20aa383c420a9ec1f2b0afa82a3132137b0ace829b306d5e177b0aaf82afc13126d0a0dc2a2b06aa8de578000f10f0342a42a7a07ca82be907fa82a3032037a0b2a02a200ada871e80aee440693260a8a82b333bb378b87ca0b041aa606aa020a6c56fd6f82abc003b43bc3b829cc0a8b8bf820670a8a0ee4282042007ae01aa2076f02a60142b720b2982cb60a8c060aaa82a7807ca02be707fb8de0cdccd41e6216d003b03b83b4298b10ffc1eb706a842b710b2942cb50a8bc50aaa42a7707c9c2be607fb42a2d3773ef0a69c300fca7104cd4ccc1dbc079805ac2a3e003b029080eb0a9d41f250af901fe50878c2bb43fd0abd82aa707fac1aa10a8acdd429ad062fd9a16ec1eab073982ab806ff546a90a894dcc00e90eb3fc07ad031f4069f82af50b2882cb20a8b0032dd0c10a9cc1f230af882a2937306863d332062f400e90e7181eb2069f02af30aa902a7207c882be107fa02a283720acc4c9003b65941062fd9b018bb63b0040e700edb6704008394280007c0e23600a694ff418c1ef7069dc23ea3e3076cc2a6b0a8d41fe16750aec800e107b0e20e374297c06207bd81a760a990da829fc68d0a4801fbc0aba490b4d01c620b39cb06db0c066fc83670a8e84060f41f7c) (cond (Nat.blt j 49) 0x5c7dd30194d13f07ac8b91410297c0b44c3072a8283e26044207da018b90b0b41d390a0f029c1ca53740018ca07b6c1944f83d8188c1870c1eb14c297b0b34820a0f48fd0072a4b8c2cba12a0a2acfa41ca40a0ec2c2c725074e07801caf26736f01d0f50af881f240a8b01d690080795dd06313c641eaf442c340b0c01f7554db73a041f6807db03b5506011260a19cf94a072800084dc1aec00507c840102bba0030b4e800d706c00246501a0eb1333944060a2a03fc2bb607bf0ef81cb20a7b10d0dc4dac8f25b6dce810afe830b0a82c2607dac1f63071e218edcac10170e813006d40d0c28a50aecc1caf0a7a4db81d3d0ad07be50c4da08e42b81d2a64db72a048c01ea210296c0a0b82901ef60c1d3b00f383984b8b06b07cec2c220a5ac40aec42b38071902ac1d3b7b7074e8db1536dca8107a8028803b59501004a493cb481a1012b0e3201f320afcc1fec070f428ee5af064f02d7c0722b00b30a2f002e1d0c10b80ae9cefc1d6f65db72a041d6d0020b48000d0cc00d0f801028a80060bc0a78c01c2a2c0060a9c40142a780040aac40110900102c740040fd3a10033f80023f8003e83e43d43e02c82b620aa8c2a3907ccce8cca42bf22870a6ec1d494330a6cde8c2be2071e42b2496ba73a04029d08011372730a7ec2a313a7b9ca42a06e5f292c106480865d0281003d03cc4 0x4008510480014b0e654db62a0401429e50050e407c00613e372d8842410060b1e00182fc036d94810050b0f40141900142801fb000506c07c94019c0a2072840141a82841ce7004642801ca000307f00cb8650400b207906507807c1785c03ae18013c407e901cad06dc02c6b0768c36e952010a6cc28714a0dbe865a041cfa073ec07c1ec5d02c5107407912c0784dc74c06ff5db858029e30a384ffc1cba16b07b8436e10e010a1b81fac0ed6518041d7e0b1a81b3276d0a1c41a710d95108049ca5690868195a821a041fe2cb821090436e90e0164db82a0690f1cac107596e5b292c107abcdec9cc04ca06206e0705c1b45a448429920a6d019fb421b70b041aa33ea071c441340a6ddcbcfcc2c36072b836e14a010a191eecbb01dab65db42a040065481a02841ad31650b7b429a807db81f2a0b0cc1b2c46d07bb01c760ad0a188de81cab00306b07ec40091e80083e829fb00316137f00216042d00b06407c))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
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
