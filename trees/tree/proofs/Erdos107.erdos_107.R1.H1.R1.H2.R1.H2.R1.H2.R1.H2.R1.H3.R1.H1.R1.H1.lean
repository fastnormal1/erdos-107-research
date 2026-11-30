import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,true)],[(632,true)],[(1418,true)],[(2493,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f824c84201004f018c84201004e814c84201004e010c842010038003b6e501002f803b6e481002f00372e4c1002e80372e44100b00fda940402403b6a50100700dca96040140372a4c100300dca910400b10ae00dba900400af00cba940400ad00cba920400ab00cba900400a600db9620400a700ba9620401c0325d90100600b8760040102e80261d90100000003c10b7009876204007c00ba9520400b600da8540400b400da8520400b200ca8540400b000ca8520400ae00ba8540400ac00ba8520400aa00ba8500403c02e6140100b00ba754040340365d50100c00d87500402802e1d50100800b8750040181f002a1d4010040770098754040000007f041d00261d481001d402a1954101400db9420405402ea5081001bc02a15081001d802995081001d002995001001c802595101001c002595081001b802195001001b001d950010000002fc100db934040000006f0402ea4c8101800987340406402a14c810018001950d8101e00654340407001950c8101d00d87220406c0361c80101900b87220405c02e1c80101500a87220404c4009872404044000007c1009872204000000af0402a1488100b008742504018019509810040065424040000005f040195088100000027c100873250402801cc8481008006321204018014c84810040043212040000008f0400c84081 (cond (Nat.blt j 2) 0x1007948e0261d4e01007e836e50e01007ec2ea50e01008c8261d0e01005dc26190e01006e026150e01008e035950e01008d831950e01008d029950e01008c825950e01004ec3b6a4a010088479836e5ca01008bc36e1ca01008b432e1ca01008ac36a1ca01008a432a1ca010089c2ea1ca01008947d83661ca010088c7d03261ca01008847c82e61ca01006d036e58a01004e07b8261d8a01007bc36a14a01007b432a14a01007ac2ea14a01005cc798261d4a0100790261d0a01005b026150a01007b031950a01007a825950a01006fc36a146010059c6e8261d4601005f036e5060100580261506010078025950601003e42618c601006f01950c601005c836e486010025c0105d00101f401cc81c10021b60021b8006d4698261c8601004b826148601006b819508601006e836cc8601006e0328c8601006d8364c8601006d0324c8601006c82e4c8601006c0260c8601006b8318c8601006b02d8c8601006a8298c8601006a0258c860100698294c860100690254c860100688214c860100680194c8601005f8310c8601005f02d0c8601005e8290c8601005e0250c8601005d8190c8601005d0150c8601003944e0261d4201004d8261d0201002f826150201004f825950201002e82614c201004f44b8261c8201002d826148201004a8261c420100494260842010058030c84201 0x13340fedb980402a50feda980403330feba980403310fdba9804032f0edba9804032d0fcba9804032b0ecba980403290dcba980403240fdb9680403220edb9680402730eda9680403210eba9680402ff0dba9680402fd0cba9680400bc0eda8680400ba0eca8680400b80eba8680402f20fdb9580402630eda9580402f10dba95804032b0fda8580403290eda8580403270eca8580403250dca8580403230eba8580403210dba8580402ff0cba8580402a20eda7580402a00dca75804027e0eba75804027c0dba75804027a0cba7580402b40fdb9480402b20edb9480402230eda9480402b10dba9480402af0cba9480402aa0db96480402ab0ba964804006a0da86480400680ca86480402a20db95480402a30ba95480402bd0da85480402bb0ca85480402b90ba8548040089d402602b309875480402bd0ed65480402bb0ec65480402b90dc65480402b70db65480402b50cb65480402b30da65480402b10ca65480402af0ba65480402ad0d965480402ab0c965480402a90b965480402a70a96548040088a002a41bf09865480400c7f8029d954100a806f821d95201008d83f6e4e01008d03b6e4e01006943b6a4e01008cc36ea4e01008c432ea4e01008b036e58e01008b42ea58e01006b8990261d8e010089836e54e010089c2ea54e010098436a14e01008fc32a14e01008f42ea14e01)) (cond (Nat.blt j 4) 0x1feb8659040231db865390401f3fe764390401f2fe7543904022bfe86529040229eb86529040227db86529040225cb865290401e7fe764290401e6fe754290402ebfeb83290402e9edb83290402e7fea83290402e5eda83290402e3eca83290402e1dca83290402bfeba83290402bddba83290402bbcba8329040221fe763290401ffed76329040229fe75329040227fd75329040225ed75329040223fc75329040221ec753290401ffdc753290401a2f7543290401a0e75432904017ed75432904017cc75432904017ab754329040265fe75219040263fb752190401afb8652190402edfed75090402ebedb750904016efe7540904016ced7540904016aeb75409040271fed730904026fedb730904026dfea73090401bdfe753090401bbdc753090402e3fed72090402e1fec72090402bffdc72090402bdfeb72090402bbedb72090402b9eda72090402b7eba72090401fded7520904012e7543109040239fe72109040237fd72109040235ed72109040233fc72109040231ec7210904022fdc7210904022dfb7210904022beb72109040229db72109040227cb72109040225fa72109040223ea72109040221da721090401ffca721090401fdba721090401bbf7521090401b9e7521090401b7d7521090401b5c7521090401b3b75210904012376521090400e176421090400e07542109040 (cond (Nat.blt j 5) 0x405e196a853a0405bf94a853a0404335ba659873a0404315b8649873a04042f5b6549873a040429b83e72b040427a83e72b04042ad73e72b040423a83dc2b040421a83db2b0403ffb83da2b040331865d72b0403fbb83d72b0403f9a83d72b0403fcc73d72b0405af96d872a0405ad95d872a0405aba4d872a0403efa83cb2b0403edb83ca2b0402ff865c72b0403e9b83c72b0403e7a83c72b04057fb4c872a04057da4c872a04057b54c872a0402f3865b72b0403bda83b72b04057595b872a040573a4b872a04057164b872a04056f93b872a04056d96a872a04056b95a872a04056965a872a04056794a872a04056564a872a04056354a872a04056193a872a04053f63a872a04053d53a872a04053b43a872a0402b293a862a04052b96a852a04052964a852a04052793a852a04052563a852a04052343a852a04052d4fe659872a04052b4fc649872a0405294fa549872a0405274f8639872a0405254f6539872a0405234f4439872a04052127b653872b0404ff643872b0404fd543872b040275653852b0404ed63a851a04052264a321a04052054a321a04026d652871b04033d721ca0b040335832c70b040339721ba0b040331832b70b040335721b40b0404b8659870a0404b6429870a0404b4219870a04023b652870b0402eb521740b0401fc543710b0404b8216540a040233 0x101487b67f22c1013ffb67ee2c1013f7b67ea2c1013f7727ae2c1013ef727aa2c1011dfb7e9da81011cb73aa1a81011c36faa1a81011bb67aa1a81011b327aa1a81011b773a9da81011af67a9da81011a727a9da810189b6fa1da810118b2f6a1a8101183276a1a81011872769da81017fb2761da81017f2eb21da81010e7a1bdd6c1010df61bdd6c1010d721bdd6c1010cee1bdd6c1010c761b9d6c1010bf21b9d6c1010b6e1b9d6c101a976faa168101a8f2faa168101a8767aa1681019ff27aa16810188b67a9d68101896e7a1d68100fff21b5d6c100ff6e1b5d6c1019d72f6a1681019cf276a1681019c71b6a1681019be5b6a1681019b4fdddb6a1681017c32769d681017bb1b69d681017c71b61d681017be5b61d68100fa6e1b1d6c101986e72a1681018fe5b2a1681018f4f9ddb2a168100f861b2dd681016fae729d68101786eb21d681016fee721d681016f6db21d681016ee9b21d681016e65b21d681018b65aea1681016c25ae9d681016ce9ae1d681016c65ae1d681016be5aa1d681018b2eb595281018ab27595281018a2eb1952810189ae7195281018929ad95281017e65aa15281011b72761ce81011af1b61ce81011a65361ce8100dde1971cec1011965321ce8100dce196dcec10118652e1ce81010fe5aa1ce81010f656a1ce81010ee52a1ce8100da252a18e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x12ac1ec5626a263066800eb9530403194d012b400ed957044cf1b550e81fda8709076a3f9ec1eda874904efd6e75539cac1517eb6a39d2c1421870b042ea10a01017c01a41a83fb71a0142742906b00dba85041ad432200b8730043fadce0100edb770501b917162d6b352d4af43d27d2653370feb968049e86eb2eb5d6c152f0f966f5fd6354cedcecc5ff1b694e81264da5e72b071b690e810ba5218076939cac12bced874090569c035d094100e7425072eb5d2c1da5e74b042e9086010ba542804fcc0576ebfa2c13f3617583fb712010fedc3804fcdbf5bed68d4ed3993892948b488c5ec2b45f57cc03b61cc15f623000fe875048c4bfcbed6dbae76b0402e94d0100ba544052e596313698e815e15f722926722f32700ba930054902e90c2010a90feb93804aaae7a19281ed87109049982e990e011ff096421804f898b825884201c3da62a058aa1c681003fb72e010fedc9804ef8f812f10f9080fb8f91bcdb819e59b87edba879076ebb62c11fa16a16812a5b25ee5e25261381fe2fa00ed875076eb9d6c11032e94e0100fa03f864a92b807000f9d99d0ddae52d5bb07d45945844956b57a56e5484b947dcbd72eb5dac1c9da63a0528b69b9d6c100f8d0cd1b43e652ea0e814fc5e423401b93b3f6e68101b97b7eea68101b8fb3eea68101b8773aea68101497727fa2c1 (cond (Nat.blt j 8) 0x1733731065210804d80cd3aea08641eb85219043258c201c3da82a040194c001102d8189cfe5b6e16810fd963804072c53c46c4f85e443cfe7432905c0cba6480590e9cac10c9643804cc08d81908420133d542871b058824e950a81c6dba5a06e979d2c1016c92e81d54a3aea1c241eba8719054c002ea1c414b500eba830403b6a1c100eba730403b69dc100eba85050e803ae9d415335b10ee0fedca8043bd2b1ed9ba97d95f5083276e9a8100b76550403ae98c1c9db76a0403b699c142f60c8d50e9cac13e40dba548045b45c6e9b9d6c1c9db86a076e3f9ec115bb8932e435210a043250c201096430804a2ff018c00150c8412fb2f97a747b42f0baba5e72b075939cac11d1d64e994a8194a652a059bc32508601c9d643a07276192812f6016fda93a521a05bc9d653a04794324c42010c9431805084063963456162c6e26a242622422000d7325040214c9c100863270725b5cec1c94d73b04e621870b059b0f632870b06996dcac153394a653a0729b5cac12e494a621a05054c82810c941080400a30a56bc07146246431b5ea5ba4fc2ddb96b14cc32e552012e30f96b367566d3614d464ba83a0656ea0e81521870b04fc03fad920166309652180403b6d9c12b9d65e72b0713594e810114f25b007900fdba5041e9ac514391ed17d6616e50cb96380432e5920150abc3fb65a01 0x43903943983bcf9007ad7af0096524043a46806be98adc6c11a000186a3bc009643605d8698edcac16f00e23bc6a83e062f1f6350d88987e003b69d414f353b4ef17a24ea4e8f24f5cac10ffd85e72b043c8483276152813f80f30ea431520b0436994e010e7da6e72b064e988681000250c84172a0bd1a00bf10ed02e82f806241eb00eda8505b910a87e8183c56a5b86363702e02bc77e7287647345304e410dc85bc2f45f8ec803b699410bb0b7005c45cd4c94d03bd8d16d96b16895d95a02901fc280a36e2be2bc2ba27e77c72676273267a6214f000c94340403254d01c9dba3a04db51ad50edcac10a2c9dba5a06eba98e811f2c9db54a0429828f6ff9d6810ab014a54ac39968c1e01e55e41e94fd5b56b41f00372e8411671697aa1201351360740720713782bc75cc10eb25b5d6c11ddddce5cddcc532bd2b9c4dba3a050d12d832590201532870b06e8f9cac107e64a320a0418c02b572956558dc55c5763d06b57b06d0724ab53754d06142f4b1ba8e74b041eeea39cac10cba6280432e98e017802a18801782c5f0c96218049ccd865aa10a8137a0bb0ef63e6e6061eba5429041f25a950e8163a521a043258c60101adc1c850a6eb85329042d71b6e16810c652180406232a1ca8fe7b043f258e0100fca9404053d5ce8d4c402a5944133ceba87490589d65655dc5ed737735)) (cond (Nat.blt j 10) 0x42908845bc036a18016aa0fed86804db81b1f8837641e01c23707ec10b1aa0198c68cd84bf47ec07b2334060906f06a91d8fe06e86dc6e0073f5b7da8e72b056d079078c6b87dc4a4294800e7525047e9ebc1821dbae74b046a051f666c53ba82a046a50cf1b6d4e811a71a100edb5505df469007aa7fc3f03f21af1b11b81b31ba1b95ac002a17cd79418cffcd8cbec391edc184036a1d41da8ed7b041e85fc19419819d4d52fdba41894c5fc429d2ec1a07e184270ed1a111b081b508cc95e9d0b46b02d86d406ae4857a093a842a0400cba548043c0489bb406aa39df0fc90896f897f00bf1e5ed852190694adc6c1c3da52a046b43ac5124103a039d0d8842810dba6480418403f42fa0e60e700d0663f30e60e50067743ea0ab53017516106476ca54b72b0442f276952810633f017e542870b04612812a0003258d010a6129122436521a050c82f4fb031908601316420a071b69528112417712201ce17e9f99ea1e99e81498cb0ca06a8032591010c96418044941c44d428c2ee94edcac1c4da53a045ca5294868107b12d07c416320a04f98032362327126f6b313c3ef7697793e5c4d963a0406675f16b563c2252233c400feb750403b6dc410c388bdc381ded2b406392205c888c0be6b26fa061c97b99b11808c16da8eb7b07b6a1c241eda8719053adeac3dbfadc42413e01423f0 (cond (Nat.blt j 11) 0x16356c18a7062eccedca8790418f16e63640fdc858052bc3f71da01061f8183e00edc750440fdc94804a83727adec117f1755e91ba00eb2532a0e81dc8eb7b050b9798072176f7b7064bd277d77b3d18c187162326243f24187d4018b16ad1680fdca9804ecb72bae2c1060d5584039d95412eedcae76b05bb032990e0136a4a0edcb8790432e1920101dd4a5fd243f72e60167c622063fb6ebb22c13a9060b54e51f4b96e72152810fdc868077239d6c100192c6fd6f5edcba890403f72d01017d17d889088c7b88dc5a43941a114907f66fe6fc3c18fe060c9e99cf9b94ac0ab8ab160e35148159089c8edb84984942643043422922a26000da63405ffdfa51bd4bd0dd0c5cbfa9bdd6c122a00da930050a52cc3fb64e0122b097b8183a22e22f230008b036508601428d9ea64a0406e30bd5ee1fc1fb1e622f16106024a5ec21bd9bd076bd2a638c2a44ec0619818f81ac6bb7367ee2300a77740ba863805a946b468d1b5fc4250c82010c4320804183b4672381b157b1ac063a46b8036591c11af0fed64804033432c22a01afc2d979c7d47d06fc8a04e9900edba10403fae9415e343b7e37bf20d8402e9d801181e403fa9d4100edb730403b69cc113800da87705abc1c807676b4435064fd6f56fc7b47b06dc8804c82b917bdedba639042e988601060a47f0694183500fed74055b0837a 0x1437062bd3b437298e0100dca850419b773d77e3e9b9ca63a072e79dac1edc87190419ba0fecb38054aa1c681061dacf294a8101ff02c5a910e8fc818ae064d1eb9af9af13f93993f02bc2ab6ffb2a812b17b37b106284372e5a013e000ec87304acd6c72e79d6c1ca9e75b043fb2da010dca96806db294e81dcae75b0400a77c27f23e8064a9ad1aa82942980790bc18a34f37a91b04eb0a667948af402ea1cc16b067e0a4063c0192407506b7fe7ac7303ac4cbe0bb869d5f87947906c018247b620623b1a91564fa062b1932a0e810fdc6480771b9d6c11a35a50180d6907cc0063946b13d515f276e16815b81f101e94c2f11a02e767707d07c4ebedc9549053983254c201060f5ffc0150c8011018bc4e600c9632043f718e0117c1ad1eb0098b9d0842410ca8428045b003fe061c9389dd9c89af1ae8eb9dc1bc99e13810801d08c818b6061f018e0453a8032e58810fdc96804ba003aa1d4162d95ba72a0470c95438043254860195ba74a05487a9d0ca41ea8740905df4033edc9e75b048c15b4006963e065a1e99cb5bb9839bd9ac1ab92f818ae061b8186a2d310f00fdca4076ff72a816a22a853a0018223bd063f0dacd7bb72e9e41edcb43904032e500194ba73a07723a9ec100a7325057ec06a47d8d3b7258e41dc9e76b04ba09e4183253c1fa22300b72006385de5c62f2736b5)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1062a818ac0bb1610b1068f818e6061f818294be064d95d1f066b04fc19e0060e9ef08e83fb2a6015714e100eca8504197e06591cc15d96d19c19d99b8dbc32e90e011303fb2a856bdcbe76b05fdcd061c037219201204c8fef73fae28112ceb6f75b04372992010dca43804acaeb64a05ba990edcac1008dcbfe8b054ccf9c32908601cae864a0405a41250cb6438072badda815306e2fdcb87906192dcac10cb8548072bae1a81eb8f75b05c8403ae9941b64e72b05ab772ff9ec1dcfe76a05932dca810dc64380400737eb4a0063e14d818a8532061801a20061b9c90032ea14165fe5dec9c436e98e015324a200cba6504193f063ac19256f15375756316353300dba438072eb9d6c10fec75805082eb21528169aa6d931cac12da8083b8c85e72b06eb219281643852b04bb9c643a076ffb1a81c64e72b0400fec868049864c72b04701f8038f23f9d681dbfe76a0436d90e015610fc86480436e192013a9dbfec8a04069ec919c18bf060d41a276bd0e36cbac4dbafe7b04bb98ee9ca816cdbc53fb7a00019e676e466063813f1ebd19018bc4fa06090186c0679039dae97997a8bb4c85e9c02e98c814efca6e75b04372d8e0127c31d2c3fb2e6010dcb93804372e5201cb6e75b0652e94e8193b652a0418e3063f57b50ed94a816ae3700dcb43804bb32fa192814e852e0af0018237a2 (cond (Nat.blt j 14) 0x106528198186f06588036e9901365ba6c72b040061f819bb53f060c419bd561060e5b06b1b400ba86405fe13b018731242d3812e0032e594100eca75045dda9bb2a1c24173d365366066a4da18869971cac1b65c72b04037299010db65380418620b7dbfca6a071979cac12b072f0019b2536060066c14d018264e2061b45ac37255201064ddfbc1b213b8066b44886a0398600cb9420439ca1631d0b109baa3f9ec1fea870905d819b8cec1a4cf4183f65ba72a040064fdfa1fa81a3d283f468cf94833b72e824113edcbfeab058985819c802dcc9416ed467dcbea7b043fb2520194cb73a040064cc19381d3dc1bf2e3a9ec173613c13a302cce7203d4b1043e440064c41936443d1db403f72d417ec77c77277a067f0ec069c1a3306098ee81928062d8372e16010fdb858057b002a0c941066ec197b4f1db8ec7b076e3a9ec172172f00c7325055904d2e531cec17b31310b000cba7307b2e9c241dcafe7b060869c2c16f3cb8e72b053f952e0868142f0dcb548040060e43905a9cf418b5062cca060edef5dfddb5d8c1a72068fc19f8067b458c5e15ed3ad3a41a67063bc18a7066a4196f0658d5e5ced6856fd9ed9e55fcde84f0e9109d5dcdc0dc4dc8de4182a00ba43004d9c2e90c6015bb5710fdb4380478ccdbe854a076fa19281e85210904580fde93214a81dcafe8b04b001830 0x1d9eb86a040067a819ef23306eb019f40650a00ea06606cd019c182646a07917107b060d06b46bc4981d418ed0678818ac068e96f81a3806406ae91060a83fae1a010feb76804dc1f9110b248beba652904a8c50639b73fada81dcfba6a04aba8fe7b05ec8065cb72a05972e0a81124eb8210905eb992a086812ff0018f11a122706c8002e9948106390ecc3f92677b65e72b047ac19fc7aa203fe972dce810019ba066fd406aa82e81b7c067915581b245c1c1fd90e81a41aa20e40639418e7066c987e41e4061f01a2a5ae068a088ffaea1e41347a01cdb541870b05ed0aac259042017a500e732504406be0eb03729520166fca5e73b0419f403b2994a413a70e3d9eba6a059d43fb65201ca3e72b0653728e810018e000ca864041836062cc30781e24d7c372badec17a70327ae9a81c9eb76a04df5e900066b019a7062ec18ba0a706da419b10085425040210c80106bbc021909c169f810913069b02b818b1065f002ea1d417ad1ad067cd5dcff019f11667e100b865507ae190a410be854b21b04cbddf1de9f809db2a3adec1feb210904036a19010609c18a2dcafb7b06997acac194ca73a059729ca81065061e118773fa9a81ea8fb7b040062a8032e1901edcb6590402e194c1001977060d019e2566060e019e0068d8acba870907b2ea1e4136336f00fecb404dc1ebeea3b1ec1764)) (cond (Nat.blt j 16) 0x1068c99801ab4076061f9c9019ba3e11c6a80372e0c1cb8d75b048bffb6e1e41062e418af06cde5ae14e812d7d01aa8dcba87905bcceac006bf01b30061e18e81aae6fe066c802e59441cb6d75b041a26068a01a2a06e061c81874061e819b23b91ae0cb85280419a7064a418bb6ed6355ef633069dc1a7506acc1aa337432900d963405bc1bb80325944196cb75a065b6dd6813a3ba6d75b04fe418a4062811000003f0772f9d6c106226dedcb70904187bec6f75b045b87b554e5a4cb52a069b2d4a8100da63204369886010fed63805cdd886dc2c158032d8881067fd7ac03b18901061b92b7593b0ac10da4218040369918100183c061809e43b72a601feda87907fb6dc241edbf75b0729b5d6c10eda638043b690e01521b70b0403298d01a6db52a06936d4a81068cc32988601a3db52a05c8c3b68c201854b70b040290c081067a8197e543b70b041839cadb54a044d40062cc186f5a73a7060ad7bc1a636b30659c2bc6e81ae512700ecba1041866065a0dbc686a54842414ad2390dc952804300853250419bb5e7228068dc6a9a8c024fdc6343fb25a01c9eb85a040067d41a650698d7a5794372592013e396cb85a044001926067c83c81bb4067f01b42a06dc1a60060c019ea063f40215054120fcae1484241008521104fb81baea0842412e53760e294da83a04182d7bfae1c241 (cond (Nat.blt j 17) 0x402e9c0c1ba87409045bd19ea1ee02c106a981928063f95c3b72e02410a10f20e40e9d9eb85a05de9376e95cb74a041ae5b7421090406ab06bfddbc1a234f214842414b74018f432127b063d8ebc19aa5f84e108306399ed14e0cbc4065a0197e06491ab01b287762c9cc6806841ec517d1875e6201a663c1ae224ad01aa028000a87030418e47b206e88197e064b0192a06489aabb6e9c24106c95dcc827017d17e078521ba0b045e432d50e01dcbea8b0578002d50941068fc806aee1d2e82c12ac069e29d084241018a18917f018b6168ca874090499c1a7518029d0941d9ec85a04a9c36550e01019ec1aef73f067cc1a3d63306dd418ff063f418f72eb10bc86a4bc3fb21c2412636220018b367906bb5cf419f1069ac763106dcc18fd063ec18f52e9fedba8904bbc698bb7b23dd6c12600dc8528057fae7214a81edc8709041aa077a001a6567306b9c2a418b3737067b4fd09994063ac30818bd521063d47a99bdcac1abf001a642654c18ea13077867206b99cd819ec3f3062cae9b1d6c106984032a1cc1068f829818aa07106ce0193e063b83b64860166d72166b00d9624041aea068e01aba96dc75a05c9ee5b1d6c17240720edcb98047881c3fb721e41fedc70907b73dd6c196dc85a054871c2c1a6dc52a0693714a812f4772854c70b041a3b062ac031509414b7badc54a040 0x43ae9520196cba5a0402a1500107b1ca1672327ae968120cd81bac7fa01fb5cb41ba17f100ecb83043ae15201cbeb85a045981d8037255c1105843fb1920116164c953a04cbc1ba57f3017803b258e010ec964805c981ba27f00a04793f2181922ba8fd7b07b2ff5ec1ecfba5a05532dca81140c54d72b06d535cac10ec543807b3f6d681031bae1681c6eda5a044063e018f6ba8ed7b07ae3f5ec1065900ba5d72b069535cac13b7014cf5d0842412f3ba8d74b0400bf06ec4a6ef06d8decc1a676a1065acbccd39b0f07eb6392f82f6063ffb6fe9ec11c85b66000bd00dcba70476ec06d81ec01a640652372a1c241066a59ed9a772e9c2410659962090eb7e66342f373e2f100b87030418f90eb00fa87506576dca815af4406e606ce9ea81a3e7f0064801b93cc1b1f50cdba87090419e9675066e419616e7fedba790439c03b6e941fedba0907b6ff2ac106cfffb69c2416ff2a1c2417ab63d63b0db543804a9dc0ae06bd8a6302e62e8781ab477ea1d0241069dfb6fea2c10090634e8061503e818fd7e56bb06cbddfc19a1065dc192d47328b179fba8709041f82f01ab0064c95d836e1520146200dcb73042a03b654e010ed96480428dae03b725a0106cccab9e84af5dd6576dd28106bb0901b4e064c0f26b306c9dddc1a2d0e77bd063fcca8ee019b36214ea2419a3065e4196f46b))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x402e19441fecb65904036e15415a306ef0183a7a40679019e0db52109054c81c2100d765505babb2fdd6c164cb52a04036e99410eb864804186a2e80ec643806d935cac1ecfd76a04197b0018ac0a7063808d8197a06ab4260ba81bb2066d8006cbc594b9d6a018675aa06fe6d975cac164cb83a07b3f6da810edc648041aa2c65d72b040368067affb2e1e416188819be067b05901c32060d08067c01c6e7819a00610af06ea84feb852904afc032e15011ae0be06d06a001b650ac06e9c1831798ac3b25520113c06799a065f055b50c03b2590107713c2c1b8196d001b620a906e917f019b8067984f819e46d8a01c2c060b83b6552015c197900b75250419e8071996c4406096a521a0470ec9618041968137069017dc19b3067844e419bf76906ef6ea371ec1063b019e40718aa5b1d6c1060ac1c250b1441973516b02881b7d20f6c1c7adb8532906e175cac1dba5429041ae2065901962ca8ed7b043b29520127aa5cb72a04180076006ed00294c841066d49065ac1e81b7528b7ff5ed066a4036ea0c113f00fecb50419ab5819c193d06aba3d72b041a0d42064cba3a045ccd06ee727b6968106098d8805e70668c19b112900dcba00419aeba8db7b04196307206db402150841a84b72b05fd419b1070bdcd41ba97f906fcc1fff6ea1e413271aa7c1932ca5d72b04180032e9581 (cond (Nat.blt j 20) 0x42590c601339067ac1d0258c42011d58018a80acb85e72b0402e1494100edb820419e923c2d8ea086813bda8cb72a04cf0006cc01a3806dd81972433065c3ae990a41330baedb6a04ee46001b29060068ec1a3d069ac1ab906cdddfc186f7bf7bb074ec1be306dec1c7d0718c1c33068bc196d065c4196f061c59bb2dbdd6c1334cb8f75b06e3b5d6816fa5340a8068c90c419e42f2333062b803fb6d4100edb6204ca8194006c9c1aa94019ed068dc1a6506acd898409de5ee41d3506ef41b75070f41a29065ad9a1e648801f57c019bf0e006522e06bb006252d306ed81bf806ee03c2e175d2c1001b20623068d80372e1c100edb810403b72141068c42c09a06942c49d41aec0c1d7f083dc2a019d9d49066e5fbc1840068f81aac7727b206db81c36062980068f41d7909dc41d2d06ed59801a21001afa068b82b499432e18a011a1068ec3cf6ea1d2415e35b706eb179418a5bae168106fb43a5886015f50e45270e5001be606e9c1a290b2069ec036e9d41066f819caa81aa4075d81870061c82bc18c5fe572dce8106d941c21061f41879070b56d5ea43b42bd6f97807fb6e994a4106aefb3ee9a8100e843a97cc1ed8f019f8068985f81a240726da4c19f6074898d41a7a073e81e019badb85429041aaf13e141a419ab0acec8fd7b06172dca810ec854804006bac1bb706bbc19ff 0x41b3b06ce5583b6dc424153c0c1aa4238228001aaf074ac1beb06f8ded5e941901a290689f2a36dec153a23606a8889803a1271064841be9001b7606e901cea062f01cf02e106ae01af206a897ad3fd0064a989423a04a10648018fe06fa178c9c0006adc1af106e8c1ce9062ec1aa15ea4fe0738c1afb068a44f41aa90f7426073ac1cef06a9c1aab06c947d51ff2e3f9ec100dba81055b01973232fed71090419fa5f7396816f55fe98f5cac15bd5fb5bec9eda6a043fb24e0193cba2a06e8b5c6c100a6213050e8842816b1363009642606e935cac100a942304006bb41a73067ec1ae306dd41cbb062b44bcfe01ce1069f56a029484201063801bb8063c17a41b243704e847053f225067b803b6e801130001a7a06a981ae006dc9c0c1cbe072e018b80b05a7dcb8529041a6f5a45b80778c18bd064ed3b01bb546e5eb063ad7b40681a7606af831803b2e9c1069b42b4db41c35068e40070d81bf6feb854906e179d2c1069a8ff55f81bf2001c2e070a41d381c1a252f3541d2e069cc1aed213a41afd0b9067ed7dc6071ddfe57e214edcac1b85d73b07fae14e41281c663019f4595d4fa43f29520136826b001be206ce01a6e074cc03ae1d41067fe152dcac1071e8e06bd82c819b01b706d1bd067d01a3c069e1ee19ec1ba000b76250418b9065e4197b0064321053f8d81ca10fc18bc)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1edbfc7b041aef001be4072c01c6a076fc6e81cb867f0fb076cc032e61413f7075dc1bf106dcc1af90a0064dc187f63e074dc1cfd06bbc1abd06aec6f0aa0efc1df5071f47fc1ae9728081aed2712a42a10642b23e6001be6064d003dd9541064e41c6f17b6bddac1daeb86a053d0fa13949b81c273bd3bf271daeb64a049e40064d41c69071ad400da6440419642774e77aaedafb8b053c13849a8ee49b4006b881a30069a91a53bc1ae4076a41cae6a70a65218042abb6e14a41061d9aec1cea06d981af807d060b81bf406fc81874061c92cd5ef6a3b1ec16b3073c41ce1074fc1a7906ff437258e01b85c72b04980fa41aeb2653e44e086dc2c1067b17f81a6e006520205ca1ac772f9d2c15270da62080450729dac1086dc2c163a842a069b2d0a8142b001d7c3e167a061ac1cbf0720619c1cb70780054203041bf6060b825908201101a6353c07a0da6438041f6992dcac15b7001ce21c1d88064c01c6e4b314006c8c19ef7ab6aa06adc192f06cf41b3f067ac0190c941064a81abc06ed01d382652342672643c5e81a36fedb7190499418b35a2863b72b049cc1c6a181aa83a7141c78535852b70b04250c4201316520a04066b265063e09a09900073cd78018f310006eb01cf2063c818e4073e01ab406be81d306285eb0d96438047852b71b076e14864167e06aac3064941965 0x5180372e1a01a9cb86a0439ccb97a41ae40c1b3453f06c53006fec19683b100a652305298301d06b981ab82e82b60752e61402e657c53c0fa52d0740dca53804ad8690006b9c1ae506106cbc1801bc1f019670019322b2b6e1a810f606fd90e1b900072d0f077c5006b72506d881bb00f35c1ab2077f598c019484816ee06906afc1a018bf061dc035d494173b6ff9ec1fedb74904af81d30068f01abe06ae216dd0a811f307b06a0e2175069d74e72b041c38070d818b8062d90c0aec1d2606cc8aa8aeb2a35cac12bdca8d74b04b8c5073c1be41afdd08424106bedbf74b04aee9b6d0a8101b8c18b4074a02ec18b0074803841ac1a8187806ca64d72b041b93f969800778c275bdc1c2006a901ea02f10790b9075a01c01ec1c2e064e81afe075896e0006fcc1cbf06a8c4a81de207791ab81ce70728450659c1d6706bb41aeb1ec762078941cad071941ba1062bc1af9074b5ce0196b1d7c109d006ca42c0acd9b81afd52806bfca8d3e4fbcfc52a4cb72a07fad486412acdaeb54a040076f81dea00ba877041dbf078ac1bfa06fd1cf50ec1a3c001bed072e41bf100edb75041d3806a889b41b220085320041977072fc4881dbc06ba41ae51e400c7655041822739db8e75b076db9d6c1077e81ca20096534050c41aed073c4196f72c064f50bc19393fc78ff50881aa906a9f6bb1da81) (cond (Nat.blt j 24) 0x1066d9a95af41b6e06bc1047606de09a7ee1486410669c1db7067841dbb2c60ea07086e150ca41072c81cac2ecd6eb75a043b658e0100d963205f84bcc0076c819bc076d81de44390a7ba6432904b981e6d073d42f80071d81c740e35fc2f806d90ba00073ac1c38078a01e3406c166071941dad065fc19ad076bc1db11ac0fe071d4388400ba8600419666236796e74b51a9b2dd68146b23e06db40073a01dac066d81e25078c41a458c1c62076a8197c076b83ec1c720bf076f82846a419aa081e68066c0b859dc8f44300076bc1e3000db875051f819bc0788c19c5841c60076a019a80b86be2e0073b81ca66bccb85219059d919ccdc2d8006b881801edf441eb0066b01960066b81ca447c081dac6ba066e9af0006b85007ac43f01bef7c1e24077d060f6074fc18e5081f41af306bc41ec1b41b3b00f07ac019ae066a81c29781e41ae0064f9ad8ef81ab0143d41d3e13e0788c1df3063901d6200b8535041901aed0fa06fb41bef073cc1ead066ac1dfe73206dbc4815e118c5183b0ccd7b81ae9081b392ef2bd07c067acbb5bd1534d941c2233d0d9e8007580bb568c1c158c1bff2bea65b73b041e819e967833b6f2363001c3006af0b07ab03dc1bea06fb1a075064e91d819a6071f81eaa066a01dfb72f06db01bba0fd575079b818e8063981d66069d819b40630fa06b903ec8078 0x11c1e6f0b31ad070b81f2c37d06df89e41a2673b0b707ac81d3a0ba064f01ba6076a81dba7e5067d81a28067c92d53a16a43dc1f8600cba75052d41b6b4ba64db72a041b6006cf83b590e010b8edfc76a041ba6001e2d06ec44e0ce42f4ca41ba5001e69079d42b41a469c1bba0729819c1df4077c81df0077b81dea067e819ee067805aca062213901a221daec1a1af5a4ae07007137e2ca841b28061185063f1b073a01ce6081ba45af63c06088d06298394f7818e6062d8c94cc0fa01aea411c0e00c9ffb6c86417fc336853db2b05a120323062b418b306b9d423153355fcd1003e9b8c18a2062c98e03fc1ba0334324001ea7074bc3e00077b81ef2067b819f0073981801ae000189b079881e6e0a61a0071fc1de7066e41de9077b426b407bc419ed069bc1a6b067bc1ce54a76ee067f5bec1b7f070c5bf41b216350ed06df40071c41cf86c185a077881e61079b42945fc1c7e0779819e616300b82130419b70779c19f1077a419f7077ac1ae37dad117200af4a56ec00fba85041e2406e981b7c06bf97008653004e06afc1abb073841cbd072ec6062ec18ab0f83bd32d4652fdedcb219055c7b23edec1853cb2b04b935bb216813cc8400b52246ae5267f27e6863b10b055f83b718e010fec63807fb6c4241061ea14b6c6c1ed8fb7b071bb6168100a078c41e3d07516f071b81db6))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x4988037254810ec9538056d4a99dd0186a067a01ce72a50ab069a02b1c9c0071841cad07ad81ebc07ba048003ee9d41061981cc1be20bb07cc01e28077f81a6e2f40760ad074f832950e010649cbd443aaedafb7b0418f295da72a056c00072b41c66070e8036a1c41a87db4b076a3edec10a2075e495abc9db75a0727b6168100b754504ee0bd7b2bedec1076dd5329ca81a54db2b04a8bb3f69681001a3b2e8076ccbc00064c819fa7a9001dac075b41daf07aa81eb60ee1e806fec1eac47122ecadb75a0432948601a5db72a04407bf01dea17d670073d01cf20eda538045803f4192d067d7ee1482414c007a901eb00e81e20718c1efd068f44077bc1c75065ac4f80076954076a01eaf0a30a14fe6c1ea30e71e10718964e806e804811aa176dca8106dd41b73201efb068ee152dcec1077b01dea071c03b6152010659e936dce8100da873043e43fb69201ed8fc7b040074f81cb0079f418f04cc076801e7b4e00f806db003f21d4107a982f8d06ddc7f8707a1b806fac1eef0779c1dbdcb8532904196410182c06d336073f0706bd1976dca810e00ed653804d001d79079d81ea20ba0761b406f9c1961076c41ce1387075ed2ec3cc1b6900c7213072e1482411c1b7106ebc3bc18fb067b51c4259482014b9fec210905d92e17b0ac1071cc3900075b41ca5079f01c01b93ac036e1901 (cond (Nat.blt j 27) 0x41c666711c5f8506fe81d2d0749c80a1242076b81d33060a50f919d2c11e41c2447e6fe072c81cfa068e81ae643c079d80077b42a07e01819c018e312a071c4d881f2a07cd85b89a01c7b067e41e6d08ab8880f9819f51a6001e2c067e01e6c0ba06ad0359486010a61f6799b818e1dceb86a041d23681c6e1270bf07bd0036dd8810fed768041bf400db726040372c8c107c8c1f2f167261071d01c3e176074941e578d0e0cec1ee6070a802dc84c106fec1bf906bc52883e9bd7b72d02410e7853b42b041ef6073bc193d00eb4250418250c1aba079b019f000d9642050a19c4196b065ec3951f438d49400da5438043a87cb4b04ded1e81de05220e036e36f06aa8cf81e2233f001cf0072841c7f46d53ca72a065729ca810d95218041922d9eb75a051f6a1fad2c106500feca5041db93380fec538041dfac54eb2b06953acac10dc54380773fa96810037254e0100c9650041a7f066ec1e2f001de8079981a41c3207ab81f01df01ed00b8321041ef60ea0e856507ba84b82881bf1228070effb6cca413a83b80f8073b418002dc80c106f841bbf06adffb6c824137fb6d0241061c5c1a00be072dcb07cfc1a7f066de1536cec1078c0bfc2073bc6066d07078a01a78001eb1edfb76a041cbb064c1de9f843b72520165da72a057d09066f81c36001cea2ac0649cf0ae00186a07ce019b2 0x1068e41ad1c9aec19b5067944bd39c4b55bc0077b81e6a0ff0661c3068d81eaa16707d9c1f731ab071903e81cae181f2c07180a941cb8067b84fc1a0a12237106bc9ec45e01c3e0ad6ad436063c88842b019b4068e0ccc032590817a73a0063cc1a6f32e134135001dec075d41d7a0fd07188407ca81f6507dc46a4594a8c1d24077a114340c1d694b7cadb76a047f9fd01a2b06f841eaf001e65078981e66077a83ec1c6000cb975041f27390c5aa0187b6c8424100b7521041e2b00b542104036d094107e841c75062d01d68077841f3e07da86883c41ca5070d4c070dc1c6566513e27c072bc7060f02d29976cac11351f7074b82881af807aa031b40a5064b803729cc107b4e0001cbe1fd068e02a17f99b8ad14931976cac1ecfda6a041d33003c04e01c69466a6db75a041df406ae86b83b699201001e38075a81f780ed078801c6c062ad407cd41f61179070c83a01c7cdcb2109041c2b00fb875041c2c070e84cc9c41cf23f2071b97cc3060c41c644617e3077c81ab61372bee2c1074d15804b40075981c6c076d03067e01aa0079f01d3306ebb6badda817e0001d3f071a81d37076c9c892c01cfe074c41aeaa65cb2b041e7943a081cb5072cd285b4b34b5074a818ed001c68720068f12b10fb67b29a8147a001f2b07cdc5bc38c1c3212b269071f01ef8182f02a41c721f9363061)) (cond (Nat.blt j 29) 0x10699c1ebd07df01cbd062c01fa81e012f00cb875049a5add2c01b341f6e150e4106fcc0150c9c1068b09e01834071881b7427908aa01cb05a0063bd6d436b306bb00060cc8b01831009941f77281cb8062ac1cb05b3324075ec8dd0d6e175c6c17b506cd4007dd48072d818a9073801f3e072b81df8077c019fc4312a62af36007ba003b2a501fed740904c800078d41da207dc81f7e1b6141cb300dba730403729dc107cacbd018a4072ec1f39074ac1fab072a45a81b71066941eb306fd41bbb26606f8c1a3d068ec19b907aec1eab5b506fa5db01cb5077cc1df1067dcbf55dc3b298e0133d16a001d7f075f81e70078c41e29078941f7207d881f6e07de86c8ad85b8ab01d2d072fc4981905a065352f226b06ab41a2d07ac49901dbb076e41a3b068e41eb907aa47f1da8507ec41e39077c4186c072941be906f8c1be547c0639019b7065b4197306bdd6a06f56cdfe81de707ccc1cb5072ad5fce995ec19bf0dc863807236dd681081ca742b550ec1d702401e21bf6b14376a256f57a01ee819f1508910f97e07945941bbb3a23e9072c40079b01df007da41f751ad121071c05a4a9c1cba068071981c620718080fc7f626407cb81cb00729964e9141af4068e0dcc19f006207ab05841afc06a12f00cb425041a82427064841ca362807c73b07cf81d3706694186e06c06c8c1eb5 (cond (Nat.blt j 30) 0x1070cc8f41a2907b941b6906d9c1ce93ea073b52d41cbb63dd6c164282207aa8032e99c1073d4184193406d84a071dc5078dccb990f5cac15fa073eaebb59281064802464463468466011805001b73864d72b056064baebb61a815e5073d4006a075c81fb74cc9c19ea5f4baedc8a041cf3001de62fd4cb85232506db8007ac419c1d6f07fbc1cf507ed01f3f07bfc1a7b06a84cf018a0072a48c4007ad41fb3066073d018e707efc7dc18c1d6e07fb81cec07db803b729410630c1f3d07bf41ca7069e41a7f5a62a9b85c73b041c605f633e2e15b80042a60800054323041ef10a0940079c1c07eb41fb91f1060073b9d781f68331063841cf807dd81de607fec1f26071912101e30078a01b38068d10c4aa4afb72a1c6412e643107acc1f2b079c4eaf72dc424123e001dbb741cf507dcc1a7507bac1faa07ed87b81ceb69b63907d94bc81fac00dba5504036d9441062f01ce10758c1de13c1c21401bfd068ec19bbed6f75b04b063817b10b03b72da01b9c864a041b3e061804e97d47071e81cbc2088818fb0eb6438041b27b6ed75a0403699081070ec037299c1c64d72b040481db807fb41f24060e01b2417e001c73072d57a818f4010073a01f6607df41cbe062c44068c01bf6073909ad0bd2c8bb41b3627c060e06071981b782ac072d09f569018f35b91dadc1af000f0739c1f65 0x50a81cf4063fd5a57dc192156aa94c73b056ec7075a7f2ea1e41523ba8c72b0418fb7f2da810eca648041df653d65db82a049ec03c1ef9074dd2b52ec4ed3ae532e0e8122a23200b8325041dfe278a65d72b054e0390007be8a076d41abf5bf074ce576dce812b107cd81bae063a838403b69901077b85fc18f4063c968c1fb9074f53952d40247074c01d72076c82874107cd0b01bb007e801f60073c81abc0dcb75806a72dd6812ad4b24e20060a1cc1d2d078b41ced1c1f7d07ddc1f73072ac1bad06da41de53b73ebfeb8219041d2e00307ef400c1ffd002077fd5a8007fe41fed2310a0078981d38074b81d260a0ec1fb632b064843073a0036dc8c107ddc1f71072941b7106d8cf94a8c8074a4183e3690a1f41b7706fdccf1e981e6f06e9418a50629c0081feb07e074b018ff141e38076f0b841c81f2e0a188007fb01f41d2b00dba53041fe937b074d01fb2076902824074892e7b6bdd6c1069bc1aaf079ac1f33070f4007f9c1e81d28063ec1d3207ec01e200a0d41d2054facdfc03b7280119360af01ab107c84307dac1b6b06cf4dc49f76ea1c641071f818373be0a1d81b7006fc01d2277f079a0d8819ccd418a006df8007f901dc1d25111063e01d2f07eb43b8dc75a04dac1c3e073c84e41e64001df307f881d41d23badcb8a04e4cca41fe365a063d4036e14c1073e41cb5))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10325b9d6c143463d47029929486814275ba41a320a040076d81e2c06cc81bfc20f9c1f66079ecfb46001db5079c252d94e81cbeda6a041c256c1fab0a2b6e975cec1060800076b4eec4079c98d49d6532e8e814663ff062070b8007d07e079d17cc1c01e6a3e03bfc9edb6a058c80076b5090fd72e3b5ec146066e07690dd8f88eec007da41f68077d41d6976d07885dac1da70788c1b2d076841de920035c84c1073f81d32fed21090403f6dd410d3a18e18dc1d383ebbaedc7a041dbb01dc003b709413e806cec19e7001f3c07d841da6076801dfa077f01b2c064ac1ff647906c981d7a07788192a06d9019e75ec3e750193b00dc723041b656334e34e44e53c8129069078d844e7badc85a04193b065e997720a81405001f380649c0321494100c8535045821c70b041c21064b95dd5fc01437215201853c72b041f7806bc29975cec1101e3a00287a15aa29b721681badc86a041e37001f2507c8d2e61531cac1001d6943b4e10778c18b5001db006cc81dea06bd01d68077a01d6e066d5888ed6ea35cac14284b154a821a055a9acd2c52c83b695201571a5dc83a0694f5cac106fc418fe01b681f294c1fbe06be8ea81d62076a81de400dba87041eaf0edb85804036ea00143b0db8528046d4bc01bbe078841fae07dc01f6e06bd01aea43d061ec1ef8078b418ba309a53d09c01cbc (cond (Nat.blt j 33) 0x59ac03fb71c100fedc505feae4f1cac1077d83f71520100dc85104283c1220f9077b81aeac85d72b041a2cb9c863a044c41c38863d72b041c6d0fd068a400e707b901c6e07a992f9dd43bc28f00aa6ee078801b66074a14074b01c68077b81e300a1915a02878077e12b90bdae9328021948c10086525041c7606ec81ca82ba00a652104df01eb406680cfed85290536b800a4323050e98868146133d0cba31804c6948281002f81f2f0a39c28529402a548410096526041eb2079edda9b8c1ded4244b3070f41df506cec18a307f8c1de307b8c19a6141dbf0669019fe070c41c2f6b10639e92e14a8106cc0b5656bb1210e907aaf2bb59281caed86a043a43b41efe002e02829360067ec19645e95620cba618057e002988441365367366002d41c3c079d1d8daf01de63fd4ac070d8187c07ef01cf80054325041cf9063c14f818bf063f01c27643a52b04df8193a063f41d6830dfcd8818e4065ee14b5c6c10a08cceaeb6152813615e20eba43804d84d8c007de02bc1d41db6077f81e380a4e8282607fa01fe607f901fa206db01b6206da019f14fb1fe0659c036e1dc106d078d41dbb06ced50a0ac03b72d4147d0a0f81cb647e06884197543552e481cfe00fed75041d27074c41c7dba4d73b041b7a0cba4180471819742ef063801b653f153407ee418f2062b82131060f90f8446c 0x15a30672828a4001cb907bc52983854a43cc1cb3079ac1bb1063e4283907b841d7307f075e41d77078e41e7b07ce40371c4c106b141ca8065b56856ed68968d6903a04078d149c1a734460e40e60c1cb6062fdca0eb618f1cac13ad07fcc0072c01e68072d81bae063d8fe81a7007790ce0fed7bcffc00a1fc196c071fc4002f01e34072d01eec57107cc81e6606eb01f3410287e071f81855f95fd68039214b1c2c1852c71b04a9419b0070a819b2722072c000b9072c41ee90eb0798c1ba9072ac1f69075ac1dc1d6f078c41e2d2819f2067d01c29195f15f4385c842f41caf0bf0cfd50ea086815ea001d41e2b0b7543c72b041d68078b95ed6881a37072b81ee60e8072a01e6006e9818eea43d72b05bc44076ecfc805760edc8680418306c00b2070881e2a5755760bfa4dc82a041ef40b70f63f25e2001e3a06e801a630728818e80a0a01e28071d97882003070a4d852a041a2f003f81efb071cc1fef0ad07af55881f234af071fc1f3d00d8651044ac58c9584c41f6212d643c72b04356d56f00edc65055bd5c45573068ac053e07bfc1b75481af9084c44ad5b55b81a2a570572001e2206aebfdc8a06eb719281dc6f75b0400f5071901c6a64b852a041e270ed8648041c78734068d04f02bc4a0fd01dfc06456472a72fdc8f75b044ffaff71a81001c71062dc1ff707abc1f2f760)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x402214a90088178801ff062c401fd43d007f1bf001f9d9eb76a0401f9069f401f9627007e35bae1681007d96e401f3caeb75a0401f12ea007c818a6007c41a26007c01a34007be9b2e1681007b5b9001ec96b854a0401ea94b853a0401e894b852a0401e50edb8680401e10dcb7680401e21aa00785df001be0edb7580401be56f006f578001bc7e3006ec32e14e0100283800ed9850400a588036a5881006d0ccc007ec1c84007ebdbc4007eb9cc801b100db8540401af00db8520401ad4f7006a8036dd501001fa700d865504007e9403219541001fa300c865104007e94f84007e9018a7001fa34ba001fa23b500292b00da94204017e00b854204007cf8039d5141001f3c00d754504007ce8031d5141002863008743504007ec401d50c41001f6f0ad00283a16400283972d00283d72f00283c72100283b0618000a0d41a250028340688c00a0cc0210c9c100282300c75150400a0d43b800a0d0af400a0cc031c844100283100742120400a29c99400a298029c80c10028a400a720104007cf14ac1efa57f07d811ccfc32935cac172f0eca438041aa9cbaed8b041a790690ecb438041cbcecafd8b072f61928106bf000e3072d41f735a5501860415981c33067f80133078e82941cba07bc95dc1f38079b01bb207b89ce81d7a57f13b7e152a4a70a1f838823bf0b9060b81e645b45a4 0x428aa6af07bc0287007e882aa50a00c18f95bf6306ec065981f746bc631065dc1f240a6f01dbc17f07bd05d01c6adc8521904ac81aef077bc1af1001dea068c02970077c028240aac019b1068c82828302b0282607ac01eae0a2a01db2076b01dae72a0a6e9ca76908424107c84606ea931330769c4c01d6f578081f711b962e075e40077b8282607ab03981eaebaed76a04283806e9e9b71d681077a819600ec8648049ec1c63002822061e418b307c88196fba4c72b0723b5d6810fba43806ebfb2281002aa57b8fecba8904498182606ea01ee2001de30a10a9941e7f07efc1f6d066ec1ba807d841ee11e206abc1d6d076941831001f74077881cba1a807cf81b7d07e0a007a802e81fb607ca81abb2c1f22068d41ea20e80e607d881fe406dac183b32eb61d28100ca54404b201ebe07bcaebb5d681caed75a0403f61d4100fdc75041f3e13e5fbebfd76a041c330759c9f41db9a9c864a04186d060981f64400079cc1f3917f07cd41b62079e41fad00dba77041ef8068ac02e95181badc75a041ef01296aa6a307de01e7407da01db6072b81b7100a64230402e991016b7069a45f48ec1ca227300a6421043b698a0100dba6704182a06f543d72b0559c3d829a65f9cbad54b0429b907ce4323c076b72fb61a81060a800a1af2b61928123506fb05b3b2ff62c17f700888fcc02224a9) (cond (Nat.blt j 37) 0x41fbc062f83b41fb406cb41fe6074a01fb00a1901a694f0066ec7d81ef007eb01f6807d801bebba5c72b042062fc1d212019b6064e41930063c018e0071dc187f078b418b7063b418e6063940078a036e90a01062e80290c841077eae8f1cac106db036e8c60143a521a055b53f81aeb1e40689c1e656ed4e7001e280a1801fa6081bea07ef81d201ee07e901be307ea0283c4e807d80398192d064bc18a607ed01ee2073e8180672f7390741538c69840a39818e2001fa70789c3941ee712007b847b41de9061a470a2a41fbd062d01de3073fc1d2f0a7c429a707e8c1de506f8818b21403b2e1415b107ec03e9ba9cb4286d4b7daec86a041f25062fdd0a38dcd868f6bb192810019ae07e8c385b844062cc1c6107ebc1faddcbe86b0419a25fa0a19c1dae076b018747334bb0018630778c1926066b01f7f07e841ebd0f80788428390aa8c1ebb1e7077ec28b906f9819a506ec819f906ed1afc03fb21410a1ac19a97402e90c81066908bc1c3d06fa818ef0ecb968043b2e4e010a8ac2ac2ab03b8076e429e707de41bb8076d53a81dfb0619036d08601b4c852a041d7906cf3f721c241001df90a0c41eb70f1077cc28b30aae4807ddc18fe33a06eec197dedba429041f2c076b81dba060e803fb20c106eb42508420100fdc87041e3542a871a07f61c4241010077c82b8282a07ac01dec 0x17b37727a2008cc1e6d5120a8dc1fe907c9c58c28a10a28c28a50abbc1e670a494c91ca81ffd0a9ec3ec1aad070a029ed2de8bb6bf22c12eafeda809054881e2b078b41e290788c1cadbada53a0428b1537062b50941e680edb43805486a02c1062e0ca6d3694a810cb4218072f69528172ffedca8905cbc1937074900078f41e630a1eca72007fcc3c41aa30a78c8a480a8b41fbf06ff82a710a1e41efd07c8c1f211aa0a2078941e21077ed5c5df5df01941db51428ae0783fe26b1b6086f46f8688ba8006e8f61484241fed8709050980078fc28751a6078846102a2907e56d062b428776fc07fbc2a6d074ac8941fbb07bfc4e01efd13707be6eb71da810709c1c7a1a41ae72a00c87030400a1c028720a1d026f90a2e82aef077e1dc468c00f80a1bc28bd07f841df7770273001e3a0f80a1b828700a1c82abc07bd81efa078d01fba07ee019e5064fd4069d01a2d065841bfc4fa0a7f80369c8c1062dc28bb07fbc1fbd06ccc1fe5074c418e7069e429b9282a230a7fc1e2323fb2a1e4107ce3fb1c4241255a01e611a606cf099c18e76fbedc82190418e3063841a34a63c82b047f14bc1b3536f56106792e8b1c6c193dba2a040078c83bc1eee078b028ea063ec18f3066dc1c7a066e7b2148641062841b2f078bc1b31001eec078c02ab20a1a01fae281bf206ca83b81935064dc18ae)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x10a9e32ea086410a0c42973fec740907f1d0ca4156feb8fc7b058f6a0a8112f7b90029320a0a829740a4d01a650a5ba5b6e9681d6eba5a05391ed800a5c42a75079fc2931075d4292f075b440a9cc296906dbcfcc1b6e0ab90e5690e107ea404829700a9d01e7e0a4b81d6c0a4c01d74cba8749042963cba87190418790a4a02a700a598cf41830061ec1f3cec7432905db803b2e481065b403fae50106c07e8c3fa58e0196eca5a0694f1cac100a54300436e94e01064aee971d2c10b506d8c2908420106d8400a9942a67079c4292107fe42923068d028fd079941d3f0759c1e6b06cc819a0068981c6f071c41825fe852190773fae681b96e85b04007cdc1e770abe428af0a2ac4d480ace4036a09c10c1f7407ea81ff607fd01a210700a9801ab0065f41c385360a8e819f60a3e0282c07fe81b7000dba22042821078fc1d6d0b106407dd5f0670625a6079fc7901b7a06495ce41922069cd6848f01b75001e74131142b342600a2a01a351301320a2b08e81ab64ff0a3d028f207fe81f0029508410b25a40a8f41e2f078f41e2193ba42a04bcdac18fc9c42a3607fd01ffc0648878428bf71c42411f3001f2a166079c04b45b08d81e6a0a4a97542a3a07fb040a1a8282607fd81d68768edbfc8b05e9bb6fddac1070a41b3a077e81cb0078c0192c063ec1e6c077e019210b50639c1ffa (cond (Nat.blt j 40) 0x42877072ec28c29e106676806a90ec01ef10a6941db5076a48069a8025484814670a8e1ec06569a54c72b042a63575068b32979d2c1067c9ec7b23dd2c1071aae7210a81001f429bb0607623aa07bac297fb95c72b051841a7d076881a6300cb955042871eda5329041c403729581d9eca5a051902dc18ea0c2a3a0718c1a23071932a39d2c1009763dbfec5a076ff29681c54e72b041b7a07fe40541c829b037f0a2e0036e950106a7418ba062e6ea31d2c173d070c54ea10a81070e82a3107ae6d531cac177dd9ecb5a0401cf0a1801b029a40a6a8de4296a0a5a01dae076981a7b062d5c00cba830429eb0c1917593ec18b67ed07ddc1ff97aa062066ab5bb296810a90018f2e950a41c742109042a290019829a425cac283a0a0f029a2373426102af7081da806d955f02a3c07dc81ff47a00c00ac982ae90a1c4286907280197e07da400ba5438042ac29a107aa54bc1a7d0abf002950c810a5e01eae00a632104293f0a4f42b41da3069c02b818a90659019620ef06d858e950a815fb06ae8c6908281001a3f0a0c8283478297c36b0aa801eaa0a4f0293a076801a6d075e01d7e0a4d9a57512c075981a340a18018a7342836062a09cba532904255706580b01c0a5e82a7e07aa02938075d8293a075f81d7c068f5857312a068c8283e062942830069ac1d642c283406298c0a5b82a6a 0x42e65ae94e81068c81ab9077c7fb21d241001e02f429fb0a07a206af828b13ea07cac29e10a8f4a0ad8428e9082a2907b9419757ed07bb41abc06addc0a9fc1a300a9cd6c41ca87c1800247d41c7d0ad8028e00a3a029ee0a8f01dc1fc1a370a2c02f0fa41f2a0a6f81cf40a79820c2a7e7e6481a700a1a9facd8da068bc193d5c00a2bc1cf30a79428bf07607e068d8fa154c1a2e0a1a59362002e81f247e90a2b81cf20a79028be07507d068d4f9c20a1a0d858068b4193b5400b907c8dfa01da30a1d557a61fd0a2ac1f290a79e52e9ca8106afc1d7e0a9b0f94fd9ec74a076ffb1e8107f81d0f086c14ff20a2400a8d01bc1dc1ab50a2a028aa0b40a7c8f841df63403b71cc15e90ad981dab0ade01c7400dc756051f880a9d01efc07aa9f8403b21d41075dc1d7bd9eba5a04700eca8704286b063e88dc1fb90a3d41de923bea8fc7b0460a2c8a06881ded3e36ffa9681a54ec2b0400ab0a7a428a15e10768c1c6c06e0a1fcee01ef90a6b4195ed488f67b1d6817b9068fb6ebb1ec10a3bc28818f1681c746c0741e2e0a80a7981dea0a6e82a2806306b0688c287c3b507bd829aa0a0d81e8cbd706adc1ce00aca828ac071a46067eff72e9e41064a027b607bc41a3b0a9a5ec4006906a9c298ecc1d6c075c0192306488286207ea818217ac54ba72a042a67579071c3aa3dd2c1071c00)) (cond (Nat.blt j 42) 0x1070a029710a3ad80a8ec2aa926c060bc2929062941a247eb070fc28af10292107a06e842aeb5fd073d3ae3dd2c10cb84280400a9901f6c7eb5f207088192606ff5dd01c23063a01cf100ec955042ae70b3b54e72b053c373fad6810048839550a5a829240a8e1bcc29740a3901c64442aa206c8c1af81f0069f50bc1f70301ab413b7254a410738803725881010b01f6d06c801a7a0e24829670a4843fc2a356f00a5c428e107184e0a9fc9009542604182d06ac01af423307db88d7b614ca410af883fb5d6010a29b2575cac11f8d95e72b0437250e010a2b4287f94cb72a0419f30029f907d842ab95eb06a89fdb72fdd2c1b95e74b0424e4074fc3cc18f5001f3e0aad9fca572d0a81061bd8c000a8c1edc1af30a3a02a2c1c1cba06ffaa1edd2c1077a428e9074ecc072cbfae1d2414be1e74b54b42bb729d24107de429314aa4b0002c428e20ee0a8b0fec2a420ae9c2a82981e300a9b82f800a20ed0a8ac2c1ec81a6806bb828e10a38c2a273fa44e0bd00a8743041cb40a7d829320789bb6e9d2410778c28ef072b07068fbf72e8241065ac1f70fea8749041d3f7f0076bd2dc2a2f4ae00b874306572dca81edcb7490400b0b49cc1f330a79c1df7077cc1deb0a297b2a1d241069d41a364a91c1daa7f2a87ec4b0614f10ac1fec421904006b8428b407cb829e20a8b01ef6065e01abf (cond (Nat.blt j 43) 0x11a30a3c02ae40c2b26638074bf2a3dd2c10718000be0e2060bf6fb29681005802a7e07e98182562c482a760a9e82a7c46d06af41c6c7f4066ac19600ab802a720a2d0e90286c0a3b9ca01c760a19028e60aea82ba80a598293c070dc1cb1070e04d0187f7ad06de818eb1818b0070e85074ac2b2206ee83070fc029509417a122f002a7c0acd04cc3fa5bb69681070c5fd5fccdb43f01c3d06885be1b843fc02e267a1c2b3200d7a806399df84ec293d061eeea321ec1061f0187b182afc62e074950871c2c1edcf74b04afa9b710a8196a843a0418e50acb19d000a9ac2a733e23b4061e43cc3b6586017ec96a821a0403b695013b60ed54380553720a81004bc2a6d07dd42a6543c06cc01aaa0f27f45fb0620a68429770a4f429317200a3c419b8071c41b251fd070ade0aabce06b893d08819990070b81cf022c0a38c7181c6f1419240c1aba0abc41ba77badcfba5a053e802a10709373f9d681070a53e01cf77b70abb8012b0a985e6fc0a5cc3b8297d071b4292d06cb01b210a3b5a0aaac2a697f0293c029391f906a9819b443806af87f19881c2a301cec081c6b0a8f49b818310a4ac1c610a2c460089c28be2210a4881ec18f706e882aec5fe073d431000ec1290a99dfb884ee70292b06ca8297b0a8fdbe81c6b06bfc7dc1aa4066c90d81abc1fa281cea2260a2f48802937660 0x418730a4e96b401a70ab941fed061b19cc1e5b0a7d41ce9063d4a9da0a7adc44a9500a6a4ad803b2e8c11764610ac98e0ada01ff00e954380480a4c5746196ecb5a07b7f2d681e9fcb5a043fa5860107106f54db82a072e084241005f934829e20aaf01fe40618d9a81c029ec0738018ec27e44827c1c29a016e0abf860ad801fe8062b42c612aa0a4d9a9aea3f1ec1ed9fc7b05536dca8162a06b071ebb7ee9681132001d64071d84a84cc006a063c818e4061b899801770aad41fbd060f198c1a4b0a7941cb9063949dca0a4e429bb312901fe50a9e41b2a06ca41fe10ace41d62071d060abde5a9d0a8195b742a07eea1d241663076e81868578060e3fb69d24107ff429b156957a001fbc0acd01911fc1fe0666061c599eea3dd2c1076dc1865061a2576d0a81063f1ab400c29b313f0aa845bc2aad07ed4183463b26f0d9621804ab4183b0c28fa1361210ff0acc01c6b074e400861c0785b02aaa47907ee82a6e07ef02a7c0afc029780a5cbfb6e9641060c818351290609c606af8db41e79079c4292b1ffb729e411c6a428f606b882aea272a7dd2c10acad8f40685a02aa647507ed82a6a072a029ae07a8818260a5b81abb060c81e6e060d006459c2aa547407ed42a69202c200a6b41ea11250aaec296d060b818310608c03b72d0106ae4da01e74079b0292600fca7507f2a1d241))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x10abe01873cb8fd7b04adcaac186306d941e21663003186f02afa2090aff828280aae01ef6060cc2af6c6eba5a041836061841b63077fd98401061c2bfc0a0982ab80aad86e82af806fa42aae0b38c2b01ef40609c19657af0abb02c240afe939c19ba061b8aa46b8292efed7439041cf51aeba5d74b041f01df446c006dc2af50c40afe428230aacd3901ef17fa0a39418f60aad41be60aaac2ce00affd9982a41ffd0649c1f818f7063e3fb71c641063e8de000a71b50abcc2b2107bdc2c390a78429bb063a001b40abc81ffa061e5a802982af04e10690680a7e090aff029ba0a6c0187a7a97f70acd028e20a590031d0941063c820648c18ed46f164063cc1bed06df41e429270019c6c82af04bf0660a7d870a6b9fd428e07f67a70acc818782e000edba60429a90a7fc1cf307fdc187667d0a30ab9c2aed0ad9429b306090192b0c2b73070adf9c5069cd7947fc1ccab02c66069d41cb0070f10942ba70a2d428f10a4941aee064a9cd41966118e90868117076b7ff1723e00029f3061a01d7a061a4c95a8819280740eba6380400ab9c2aeb7ef27d0018029fa073b8296e0a7c01846b02aea061c41f92e41ffa063e8bb4ab06062bc187da87b20b06a1ed02c1a87b70b0419f1077bd5f95fc19350b09c29ab061f58e32e36dec10648910729c9d819322a6061a01b3b0a7a16b0186c (cond (Nat.blt j 46) 0x107e9c2a750759c4069c1cec29fd64da83a041c322fcd6ec75a047b0292d01164e5d54960a9f01faa07eb02c200a9a01fa4242a24069a81cf5069ac6e018e7074b4292e0a6c01961064f0e8c1b61071da9931cec1ba4c73b048fc36e90601101d6f26746806884365906014685ae26a0689e536e8e8101321048e302a7607df82a620c29fe1b2069941fa60afe82928064ec1b3b23b0a6a818e10a1896c32e950e4117b1e71b25b9070a40382a7407df02a6a074f029f608bf4196606fc0196806fec035024f1418be0a0fc1cfe0a9cc1f7b0a9a41d3b0a8fd5bc19be0c19730798c1bef06dd019f932d079947dffa150e411f700b0a9c41f790a99c1d390a7cc1bf8060ac19652f6006381e270050a9cc0102a740040a9e400c2a7a00607df40181f7e0070aec401c2bf20060afcc0142bf40040afd400c2c300020b58c01e80ac982b220a0b82e94542c2a0b0a01cf50a0d02ae407c881f28142ae00a7902828064d8ba0b9d9dc1e36fc8521906e5b216c1edfcb9a0528029e7064fc193166a2b306db401e40ac890442c260a0c02ae007bf82ae24f10a0c82d600953108042c230b50abe42cf706fc9ee12e82ab70abd42cec348dba5319046e81aa61428e8fd7432904a073f41c36073f03a590e011bb96ed75a05d8c29330050a6d880a6f06f82afc28b0b080282a0aae81ef8060d41efe 0x10a2b2e971cec10b0c4006f06c06ecc2ab207ee87102cac481fe03bd0a8b81ce7077bc1df176e0a7981fbc3bc0778c1c390abec2aa8075e82a7e245069841de80c1c2e0a8e81aa106a9767b2da8106a8c1aab0abc0006a06f06d0aac01fba3ba0a8b01fb8073941de106ec45fdca879042ca90dc9418041de4141a3d76a382af7368067ec9cc03fb1d415e30a6e4cd01cf10abc0006606906b302aac07ee8edc2a2807ed01ce1077a41deb0738029e60a4982af50abdc2a7836f0aaf82a721e8070802af1067e403b2e901076f8187f075ec1a3100dc942041a38068e40068065063242af40aaa41fb10a9fc1d710a8ac197d325102a31066a58a420a9b51c01fef06ff400650620c2cac0a8c019a8066e02a7e0a7c0ec480abcc2aa807ec01d700a8a8197c324628069b56b82a74066e58c40372a0c10a6fc1bfb0a0a400600650620630aa981fae0a9f01d6e0a8a0197a3670ab94607ed0ec42a72069d078939c1de346d0779419b70c29b84e806a81976a0a814e80aaf80060063781842aa407eb02a70ba8cb7b0429e10c1fb13ae069c41de0077886fd1a819b43650ab981db60a895cc42b59b7b7ee9a810aaec06d74dd0aa841fa90a9dc1d690a88c2a6d382a294e20c197533a327063f018c1e75062fc8543904065c6de682a6b302a271bb4660a48c1faf0b08c18ea0a1ad6e42a7f)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x400a10a4101f3fdcb8709058f2d4a8152c065c02825064d0dd400a30a00a107e0ab902aba0a9981fec076b01902b2f0c19b87dd70d802a6c0aaa12acfd019e44e266400edb25041c370a08400a107f07c0620acac2ae207fc0fb41fea0aae01daa0a9902aae242af2068bc71018b60c1e21077fc021484c1068d01a3233a3e7069c01a33001fc1e81f42ae007fa02aac0601c2af0068b42a621403b72c41062cc1a653a10ac881c660aca02ab50a89c3069b81a310a184fd429f90a7dfb72c82415f1001e8cdc1a6b0a7dc1df0001d81e4337e0abfdc0ac942abc07fa8f9c1fe40aaa02a6436e06aa829600a7e81df9068b81dfb069af2e994a41201a690a7bc1aac001dc1d02a36682bf00aae81fe83e507f881cef776077dc29ee077e4f846069a419020a988ab028be076c082a80b0e1c9028b2077b8006f076073141a680aae41fe10a8d41ced0a7ccf84806b91907f9cf901cee077d81df806ee81c600afbc2aaf076840372e8c1070d019ba06ce4dc93fc29e4068fcef41c7f07fb81a6032b7773300065321041a3794da63a041cf3072c0006f0720aad41fbd0a8c41ce90a7bcef4406b81507f8cf801cea077c81df47710a7a41bb6070f02afe0aaac1d7d32e082a3d070c41b364fc0a7841feb001b8eed40abf42ab407ef02aa006a8c406ab82af306a981fa60779c2d36077a01daa 0x11c2bf80a0b81b640a0a01ca60aca0cfc19bd0ecb948041fbd001842d82dc38c38490a9f81cb90798c2b6d0b0c82c220afc82b34069d01e61066ac1a713f218ee44b10a4306acc1f28d9ec86a041b26066e99c419e40aaec00bc0b5f2536e0e810a08fb6e1c241002c42c9c0bc0b9063c82aed102a79072d01e3e0aff41e3c0afb42dfd0ada01c20072981b2606c941b22066a81f2307d9c02d4c94106ab6536d4e81002d82c02e590ba281ca9202b67078ec2dfa0a3d1ea02c78142c2a0afe82bea0ab8018ef07cb81a6c078e419a5435feda20904307ff46382ae307e9c2067ed9ed1541f7772600ebc19e04930160ad0abd41969065ac1fa506f801afa067e59e405420abd019b1065982bea068a400b1502d02d733a507ffc1e345c19632652ea0a81002a029c2d02c42c920ad0c196007ef41fb507eec1caa0768018e80b38c2af1068983b6506010b5c12ec1d20230062f0da800a90ad0a50b20af0b0402acfa42d6d00d9644041ffa07fd02064f41fb207dc01d7d0688d2e42d2d22e6ac062e8da00382942b82acf9c1fff3fc0b5ac1ff307fe41feb0acf01e300b7bcab41e2e4428e90a394ef4197a064f4ab9df41ebac9ed86a042c6c3f6675da82109072a08424100a8213041f670aac42ab507de7b6884241063064f653194e8107dbe53718e8110dfc19b0b87ca0b07fb728241) (cond (Nat.blt j 50) 0x5c183dd1b019fc066c3fb6e9a41066c019b20b0d01b66072a02ba9fca6529041a720ae882ba007dc76fb29a81edfdcba041c264e607facc9000f80f407b4c2ab83c1efc0adc890919c5072901ae6067a01ae50679c007a403dc3e9620283f301fbd67a0a9b42ab7381efb0acac1ce40aa8c2a7f00da721042b2e07d981b7007d90037288c106ba82b786c28ad3f006d841b640a59c1ab80120f90770f7343d130aad0b07be0507c8d1801b2e463201ca03ef067908e01b740a9b82b828b00a998287207cf81f3c06ba42b79681b34db8e72b04372d920164b821a040383d43a890f30733c2ab01c1ef43fa0adf41b2a0b6c02b3006b941f3a07d802a78101bfd07f88bed9b01b2f4670a9a82a6872623422fa65ec2b041b39dbfea6a042b73001c0c082aad101ef10ac841c3423307d8c1b370add00283c41bc3b03b43bc52c3982aac0c1ef03f60ade41b26072e42aae0a6b1fb81efb0a9982982dac06cac29760a8f81ae1668073e4bdd96ea0a8107ef42b7206fe01b7c0060e306d242aaa0b0881b6e6e7072c02b7732ddbae86b0429770050addc0102b780030b1880103a02a7f0030a3d80090b400bb0ba0e50e2065342aa2072bc1cbd0799c2a740a9c81ee90c1e650a4f90cc2df30b0a82c643b40cba528041ee50729c1cac06d9419e106fb819e30038018c2e835622c2aa00aa881d3b 0x10030910a57760031680a6dc00c1b56067b40083981b019f800243c0023428e7002160197b400c64b2e369ec100213d0a294008c06e8c00c9721002281a6600b062281e0413cedcfa7b042dd9771ca810a69400c2bb500478a0a1006741f7800606d07eb40142b6800512b0a0ac0102b680051320aad40104c42ab80031300aae40092a4012b0ae13012d50f0adb42ded0a1e4c066d825380eb06a8804c2b44b44a84a01a4b069c0e0adb02dec0a1e10910cc2ba20aed418f11c1aa110196d066f029f22ac07390032e99010aec020a2cd58000620ab0ff06612b0a9f02a7e066a01b2406de018ec0049c4a82b7f102b33202d3f4762c2b69072cc2b3b07cd81ba40a2cc2a7b0a9f7b2bf5ec1cbaed7b041c300029de3418df127120124141a6a473202b66072c18ec2de60a1c8ff82b2e064f41f7c07de819bbedafd7b041f326e90aea819f20a9dd1bc192006bc028ad06e8c3b6d920106bc16bd2cb8d72b0400f70fe0fc0a3123120251bc40ad881cac6370b788286e0a1a0ff02aee3f806df4032e1c41561069dbb6bf1ec1064dc2a7607cb51ac28bc06de82b2c068a868400a00fd))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1418 : CC8.value h 1418 = h 5 8 10 := CC8.value_turn h 5 8 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1418]
      cases h 5 8 10 <;> cases h 9 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 5 8 10 <;> cases h 9 11 13 <;> decide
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
