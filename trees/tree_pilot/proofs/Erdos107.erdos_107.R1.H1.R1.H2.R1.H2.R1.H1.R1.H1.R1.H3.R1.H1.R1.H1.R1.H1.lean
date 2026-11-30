import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,true)],[(837,true)],[(3567,true)],[(1930,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10042c03fb6d0100000023c14403b72d4100f00edca50403403b728c10000002fc100fed940402003b725c100600edc950401003b724c100000017c100edc8504006800dc98404006600dc9800401003aa61010000000fc100ca98404006300dc9740405403aa5c8101300da97404044036a5c8100f00ca9740400ee00da8700400ec00ca8740400ea00ca8720400e800ca8700400e600ba87404007f00e987504007d0e200a98710400b500ca9630400b300ca9610404403a6194100f0af00c98650403402a6184100d0ab00c97650400b700c87650400b500c87610400b300b87610400b100a87610400af06700987650400ad06500987630400a800a87520400610098755040000006f0402e595810018c031d94810018402dd950101f00b765204074029d950101b00a765204064021d9401010009874504006800c96440400740087647040072008764504007000876430403401d95181001a402a1cc8100000007c1009873504006700876370401001d94d810000000bc1007653204006300b543404006100b54320407c02950d0101d00854320406c02150c0101900754340405c01d50c010150065430040000009f040325890100a00a8712040380150c48100f006321004034014c848100000033c100a8702040000000f04021d80c10000002bc10054302040000007f0400c84081 0x12300ca765804022e0ba76580400c4dc0372d081004d84f43fb6d2010099832a1d201009902ea1d20100312f00dcb3204012e1350fedb380401290feba3804023c0ca873804023a0ba87380402380a8753804022b0c965380401b20b965380401f40b765380401f20a7653804016d0a9743804022c0a874380401a80b9643804022e0fb543804022c0ca543804022a0ba54380402280c954380402260b954380402240d854380402220b854380402200a854380401fe0b754380401fc0a754380401fa1b607654380401f20ba87280401f00a875280401b00b765280401ae0a765280401290a974280401e80a874280401e60ca87180401e40ba87180401a40b765180401a20a765180401be0a8731804017e07653180401e00b543180401be0a543180401bc075431804017607652180401bb0ba32180401b90b932180401b70a932180401b50b832180401b30a832180401b10b732180401af0a732180401ad0b632180401ab0a632180401a907632180401a70b532180401a50a532180401a308532180401a1075321804017f17c05432180401740ca87080401720ba87080401320a7650804013007653080401720b54308040170085430804016e07543080401280765208040126076510804016805431080401690b321080401670a32108040165073210804016305321080405803fb7041) (cond (Nat.blt j 3) 0x7b7288641009fbb724864100ce7a61c864100bc7a618864100df4cd661d88641009dbb710864100cc661d0864100ba661908641005fe59508641009bbb72a4241009b3b721824100dbcc9fa61d8241009a3b725024100dacc8e61d90241005ccaee6195024100bfe61d4c24100983b7288241008fbb724824100acfa618824100cfcbde61d8824100bd661d48241008dbb710824100bc661d0824100aa661908241004fe5950824100bae61cc8241006e7a50c8241006df250c8241006d6a50c8241006ce610c8241006c6590c82410088bb728424100883b724424100c8caee61d84241009ce61944241009c661904241009be618c4241007dbb708424100ac661c84241009a6618842410031bf00dcba20401be1e50fedba80400c6ec0372e081006e87843fb6e201006fc3fb662010031b500dcb720401b41bb0fedb780401b90feda780401b70fed9780401ff0fea9780401fd0dca9780401b10fed8780402ba0fea8780402b80fda8780402b60eca8780402b40dca8780402b20fba8780400c5f40372d881005f068c3fb6da01006843fb69a01009fc3fb25a01009f43f725a0100317300dcb520401721790fedb580401770feda580401750fed7580401690feb75804027c0ca875804027a0ba87580401630feb65804026b0ec96580402690dc96580402340dc76580402320fb7658040 0x13b2edca8690403b0edca7690404b33aeedc87690404b1469fe987690404af467ed987690403a8edca9490403a6edc86490403a4edc76490404a7ed876490404a543de98764904037eedca54904037cedc954904037aedc8549040435f987549040433e987549040431d9875490402a1372edc654904027feda654904027dfe9654904027bed86549040279ea865490402773bff9865490402753bde986549040364edc8639040362edca929040360edc86290404633fbe98762904033cedc942904033aedc84290403f5e987429040336edc64290403abe9864290404373ef9876429040330edc54290403eb987542904023bed65429040239ec65429040237dc65429040235e965429040233a9654290402313799865429040320edca3290402feedc93290402fcedc83290403b7e98732904036fe9863290403fb3b398763290403b19875329040369986532904027d2f0edc432904027bfea4329040279dca4329040277fe94329040275ed94329040273ec94329040271dc9432904026fea9432904026dca9432904026bec84329040269ea84329040267ca843290402653759874329040263ec64329040261ea6432904023fe96432904023da96432904023b32598643290402acedca9190402aaedc86190402a8edc94190403ab36398764190401b3e9654190401b12f998654190402a0)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1ba6c92b0402fdb86c92b040321b76c92b0405e9876c92b0402fdb75c92b04033db54c92b0403ed654c92b0402edba3c92b040337b53c92b040465a43c92b040463943c92b040461843c92b04043f743c92b04043d643c92b04032bb53c42b04036db3ca92a04036bb3c872a04057fa5c962a04057d54c962a04057b365b3c962a040363b3c862a040361b3c762a04033fb3ca52a04033db3c852a04033bb3ca42a040339b3c942a040337b3c842a040335b3c742a040333b3c642a04037f654a92b0403fb843a92b0403f9643a92b04056c53a872a0403f543a862a0403f343a762a040521873962b0405674ff876942b0404fd875942b0404b5865942b0404f9873942b0404b1863942b0404fc537652a0402b3b53c91b0402edb42c91b0402afb53c21b0405354ed876941b0404a5865941b0404e9873941b0404e7872941b04047f862941b04052b4e3876921b0404e1875921b040479865921b040477864921b04032d654921b0404b9873921b040471863921b0404b5879421a0405214b3879321a0404ff759321a0404fd659321a0404fb658321a04037b432a90b0404a9875940b040461865940b0404a5873940b04043d862940b04043b861940b04047f875920b040437864920b04047b873920b040433861920b040477873910b04042f862910b040473879210a040478217650a040 0x4052f677865984b0406bb875964b040439b7dc93a040479b5da83a040435b7d863a040475b5d863a04042bb8d653a04042fb7d653a04046fb5dc43a04046db5da43a04046bb5d843a040469b5d743a040467b5d643a0406ee3fdb8d543a0406ec421b7d543a0403fdb75ca3b0403f1ba8c93b0403efba7c93b0403f7b76c93b0406bf876c93b0403e9ba5c93b0403f1b75c93b0403e5ba7c43b04042fb5ca93a04042db5ca83a0403bfbac873a040429b5c873a0406a1a7c963a04067f87c963a04067d423b5c963a04067ba5c963a0403b3bac863a0403bbb7c863a0403fbb5c863a0403b7b7c953a0403f7b5c953a0403b3b7c853a0403a7bac653a0403afb7c653a0403adb7ca43a0403edb5ca43a04037fbac943a0403a7b7c943a0403e7b5c943a0403e5b5c843a0403e3b5c743a04037fb7c643a0403bfb5c643a04066887c543a0406635fb876943b0405f9875943b0405b1865943b0406605f5879543a0404e3c43ea2b0404e1943ea2b040532dcae92b040530dc4e92b04052edc9e42b0403abb53dc2b0403a9b54d92b0403a7b53d92b0403e9b3dc92a0403e7b3da82a0403e5b3da72a0403e3b3d872a0403e1b3da62a0403bfb3d862a0403bdb3d762a0403bbb3d852a0403b9b3d652a0403b7b3d742a04036fb53ca2b04047d943ca2b04047b843ca2b0402fdba7c92b0402fb) (cond (Nat.blt j 7) 0x5596eb21d681015b6df299681001827561bac965a040060955a6df259681001823a7c965a040060861f259681014e6eb21968101586df21968101fa14d6eb1d968101f994f6df1d968101c83727b52c101bfb727a92c101bf372ba52c101beb723a52c101be371fa52c101bdb71ba52c101dae61ba52c101bcb717a52c1017ff597a52c1017f6597a52c101ea661f992c10149edd7712c1013eeea3652c1013e6e9b652c101486ddb652c101f9e1db652c1013f6dd7652c1017b54ced97652c1014eed7729281014e6d7725281014ded76a5281013cedf721281014ced7721281014c6d76a1281014bed771d281014b6d7719281013a6df619281014a6d76192810138edd7292c1016d6197292c1012d6ea3252c1012cee9f252c1012c6e9b252c1012cee1b252c1012deddb252c101dfe1db252c1012a6e97252c1012c6dd7252c10168d39ed97252c101686997252c1015fe197252c1011fee9b212c10129edd7192c1012f6db2a528101396d72a52810138ed72a1281015cd972a128101aad2fed726128101ab52f6d725d281012eed721d281012e6d729928101cc51aeeb25928101cbd1cedf25928101cb69f25928101cae1f25928101ca52bed725928101c9e9725928101c961725928101c8dd725928101196df21928101296d72192810128ed71d9281014ce196a52c101afe1d6612c1 0x100a753204e9c029d448143a5302740a763180455e54f13eb0a7621805886502c1753942b05fc802a50af1a71af0a7642804b1a94f24ac13757ef6fd9642109061d324ac10a742180405e55a5631920b0467e20018a872d1f56f37630f142f5232697a7653942b053906a069a1d7252c17690a7643805ba190e486c1753c92b055f807f1bafed8a0407f8dcae98b040060fdfdb73b2628100183ddaec98a0407fb7f2dcea98a040060e588eeb72628101fdd7feeb2a628101f8eebfb5e810018ecdcfa87a040063a9fa373aa1e810018a398dca7a040060c57deeb725e81017d6eb721e8101edeebfb5a8101efb72ba5ac101ef3723a5ac101eeb71fa5ac10018bdd87e96b040062ef21fa5ac10018abd8ec96a040062a6a3b25a810018a7b7ec96a0407aedcea86a0405e9b7dca6a04006285786e3725a8100187f5e5b7dc96a040061f69f725a8100187b062a61f725a81016fedf721a810018a587dc86a0405bbb7da86a040061cd6b6ea325ac10018715abba7c96b040061bc187d5adb87c96b0405abb8ca96a0405afb7ca96a0405adb7ca86a040767bafed5a04076edc8e95b0405a9b7dc95a04057dbadc85a0405a5b7dc85a0405a3b7da85a040577badc75a04057fb7dc65a04057db7da65a04057bb7d865a04056dba8c95b04056bba7c95b040569ba8c65b040571b7ca95a040))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x100a863604183a5e606189cf01895a0b2e25e0074075076a7c942a069d720ec1a75c94b0418690754208042957b1ab29f194e8173a642a055a818a20fdc63804292610842411e063c842a040064b80261954166f62f4ed4a9061a4187513d851940b041b29f21468101865cb8032194010fdc658069f2196811a9181942899a58a44de972186814a04ec0a761080406fe13256e311989d03ee90e0101bf04c002a194810fba658048a8689ea01e41ea97219281a5c942a057ea97190e811b1095c400a64218054e990a8106d061b000e74fd5f10a864380407af008654305ea002a1950101bb8488186f0fdca58043f729e016ba6f60fdc868043f721e010fdc838043f721601063a090fe0648402a1958177f2690c7f41e97942f43f71d2011418c0063843edbbc0325d18162c0610096403043f71d6010a76408053b406e00f40fba728043ee9ce010fba7580403ee9d010fba718043ee9d2010648c18e413e065888d0cc91d13b95b04ba9f254a812a9875c93b05dc1f81fc83edd4e01447dc7c60f250a81a7c943a0507b10e1cf24ac118182a018957950c6482c1653921b041d4c42010040c683c642a0590215324ac1653c92b041d508601a7dc65a07a5084241162017bd3ecfed87fd0a8653805486502c13f77a30018a000c9752042e418ba73f2274c3ee94e010fba528043ee94601 0x695324ac142e054210807fa48424101ab4192c0bf060e4cac18670735c91c1c19c4b3ed0ba53180418aa67fa508641536421a0589988bfa590a4113aa5c764a045f06f0395a062016d56fd885ffd4dd90a81001a31063ec18b90ba52180697250e810ab0aa6675fb0fa0660615b100183e0b0068064842d41a5ea819bb06d5ea2da899e018df982e9d0e01400329d0c10076436057062bcd1c0194c80100653220418f34ed008653504fc03cc187a50c424165e076310804552e65aa9a0029c19b20087547059b995e0624063ddf2b4783f728e010aa63363120900ba864053066656c819cebbfa508241061ce8f250a8100182f063c8299ede9db252c1759c8c819f819ab64ab9873e2282260fdc738042b8862d62b0ba6538042e9d4e0113d31f22d2270754108069f594e817210ba731805cf1906810018a4076431804f063a10771062fc18a175c843a05d7190e8100843250610e486c11fd699d6ebf71a810764218042e990e01a64c92b0407fc2d9816a06062fc1c8192a174bafdc7a049aeebfa62817be0ef5680a74318057e4ec4196c061c7fa50c641641907d007f7062e81b41b83f729a0176273816c06b06856e6d514ba18e912767c9a06061a17c8416e7fe7ba0eb4aa5f65b626c062c0186e063064a5b763a04e1ed0b7a5c842a0407f37351690086545058d802990d01) (cond (Nat.blt j 11) 0x419a10659469fb50842411bb064a299750ac10bc603a199c047a064e95f95d81918a8d436a5c863a069f218e8100c8632041925064c43ee8f218a81a3c762a055dd9857b418f700c8732068f194a81317620a0429d882010b15710a53108048d18a83f94dd906810b1004a87c1b068808c18e88c81874060d17917811c02e9cc2010ba75080419340ee27e6c0065e84b5512e09f5c0065e4384cd84b140e0060884bcd064e018e6062e01870060c21f25028187c941a04c46687c943a049ec69c1a74063c4192f2418a314acc18c30e816c009420105d98584196a17f0652ae0f30b316a0a7002ec19741277fd0661610a687c653a042c59e80063b41a706b70c5a19ec192ebfa5a8113e0a30002508441167720065904ec01240b5bafdc8a04186443c062b21f250a81065b1fa402ea1501bafdc5a06a17252c16682a6738542a0421508601064f04fc00628c02595141364264061c8000dc865058817b06d83c1b8019e61f61f8060e9fe9d6190e81063ec1d49942cdbb7a594ca410750b4e964109041d9ce1906810003a5914127e33c23c061a800a3064f03bc3f7292010ef0a37ea7e400ca861043a57bda1340b70b92610ba8658042dc186600ca54106976612810be6b83003a6114126f27307a0bf00c6432043f714e01063a4a0fdc438054f19068153c642a05581bb9b894f108681 0x107806718acf69fa5ac11bf1330e0161620fe9641907fa5042410764108040063e88adcd9de8c80680192601dd5ae48a84f0ab46e8000da86307b6a192412a824037219c1062addc5ac402190c010b20c86438042ea10e01066a82b8695a8818fe00a854104bbdbe42c02a52ac19790019aa061a018784931a41a51a31a20aa44eb8e9053c1e8621c8119019a01c4064f018a60ba8638041e0bcc7ff6a3a5ac10b06f607e1e30019a740684eac3f6196011a1061d01d80250c8c16fb43f065efb618ca41009432504df46809ec1f05dc2a18c6011e1186a8ba84e1d6a18e8106584197f1b31b21ba853c92b0419ba1bb0fd8538046f3617a52c1011a49dd0cc7d0196d1ef1ae00183a105d01f05d45e45e05dc5d85061a81aa9062e03f61ce01241d08dc681cf49d47c80063f01868060e00372a1c1171079459c44981a31173068f45c85d85d45d003f721017286b04ae065b96c83f618e0100da867059ebb698ca4100a963604193c0c1aa1062c03f69ce0106c1731780018606e800dc94505bd5aa45b21f254e815a8009532704193f42f121d710ec1a75c93b04186917506600183a6a400875340419692b51e01a90e27898d9b4182f0ee0018ec060e019af060d058c5882e83d81a96009654105dd5cd5be5a84af5984025904c11458c18418fa063b018a4061917921f254a8157f2b147f)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1069940066c0312f47046a12e37406da402dd0d81225066ac19fb4a37a70649caa4006bd81ae0063a818fa009864705006cd81b3406cc9db5bfd08c021d504107b6f87e6066f819b2065b9c90d2a61b722322242c17f06e064d01aba3fc00a74340402a5cd81067e019f0660061b9df86006532105ea5e94dcc7a019791af1b06f7a5c763a043f694e01160da5e94b045845800068fc19fd0053202045992f82e9482010cfd769ba52c11eb7aa1a9007b87bcde46e86b800ca865805a85dfc7067d53840062e961f44def9e5419f2407b83fdba8bd1af9bf802190c81063dc1c03ffb6a10a412c02e1cc410679c19e3738642a07b6a0ca41e96421907a59082410ca831805ce108681318420a042dcc42010019ee4f000b7534043d0cd407686ec066f0196c4ee3340f30018b300cb861042e190e0170bb499dd9dd952fc19b9001aa40632662ec0ca8648042dd90e017ae001af606294e00986310456f61ba19b807101aa0262088f537ac067806c81b23005c8f9c6f8afce2c1cc3f69d6011a817a06c9c19e276613b17c1676e60018a1eda8639046dbb6a1524100ca85405ae9bc03a1e8801d90d01236066d4ae57e5ceffa58ca4123a16b3e00fda65804316612e0ea13416273feda64290419f81601f9005a0ef46d06985f0ebc5ac0061e090ca8638046ad10774ad066cc19a77332351b2 0x41b367b27aa7642bb0fe943804680f84efc19f9067b5de46ec19b926e060f52f52dc406ac41d884201664061d01872060537210a05a01eb81b322b50b742180419decd52a58a8106783a5884241437621a040069cc18fb0f10c94218059b8657c06aa0436a069a8bb81b2c061f1e81085d82c12b0067fc5d8fe4edc18c19ef586c40063e01b73061f018207a82725a606999aa8400cba8104d9cbac9842a19020177c5643bc0699819ec1ae0168c1a636a7066a419696a55a5068ed584c945c01f9dbc0736123064e8192a0e3141b6f061e018387fc7a41250096433056841a616a50c20bb0bc3630e40bd0669c196776d6a316f068e41f0023c0b25603802622611b912601cb9cc83fdb06de81b750669019a253052e12b0f6360069801a2c1be23c762309849806e05a29721ce811ba2390632850b0dae965a04c8019ac3b6128066e071a12a90618818c9e87bd4d88428100e9425045f4006cb48ec58c30098653046b42c019a643a008e45a4584ce4a80888eb47a82e94c20117e1b2536420a04006be1db018202220b2066f85f80068d4ae41af777376b27c1623a33a1066ec19af73b17d733065ec8c02a190a017fe47e067e0653a862a041873060d50c5882c1537621a042d4c4201011e43294c201494dd88281da5e64b07b6950a41a5d964a042d508601ed9620907990842415ff) (cond (Nat.blt j 15) 0x4025d90c10098643054b94a07b049036a1920106a9c1a3b36712207406df418f5060846069dc1a3307b0780bb077076001ba82bc063c818b47fe00ca862054ad4947a41c6036506a941a3906ded52a18a8100b5424042dc407007700e974504025d0881001afa0b5210805ae54aa1868101facee419fd081bf70620613791e40f27e300ee019bc067f063787f47ae081a3e0d4d8182606be87e03a43ac042557d1e406af40066e819fa068f14d079c18a00096427042190c6011e00682280ee7c3b003b3066ddf950a41a3953106084c0c32190a015263290aa00a7e34270c8651804ec019b43c02a19141587063fcbd0186f442d908601060d93801aae7e85ac5e2863a92b05fbd458c8281758421a042dd4420100840bb87b807ba3fe3a8066b01aec06b9818306a224b06c00197575dd43250c6015b85b606a9927b83a6770067a819aa06ef579802610c410ca843804c10d92a3a592810e03f90610e1105a86e94b0491e72e706b801999f0501ecce8419e52419a5069dc6b8fbc1a270b75308042dd4c6014fd7ed141abd0631bfea8621907b65086410b0677c86d94b042b401ac7ad37b066fc3069c5accb80f1e0073ea86429042b93b847b60b2140069bdac41be8068ec19e30c865380419ec3387b476e7ee0a90ab0ac1b8315420a04b0af738621a04008be4284dfd6dc19e1001b3a (cond (Nat.blt j 16) 0x12684aa141aba001abd2ec00ea8630403b218c175a864a052981ab6001a6106ffc1b310dca538048d868c18f83283f43e8001b35068841ba17ff0688c7b1e00feda10403fb29810616ced439003faa5410e07fa061fea942904eb418a7fea93290421c2881c01841801b6c01fdceac1a29069a42f5fd418b92a10a26396370ca9438059981b26061802c95f82b843e600e9644051ec38c2986843be192a4ac1001b41aa90a45a10ed269001b2a3b632d068b81b7c00eda8105fc4e941a39063941a23067dc2e82dd8061fd4a41bfb069fc44a342f395e4bacbb129c031d90c127006bf8a08182e241a680019f50b852706fe41a7d00e9545050b0ba0ba5290ca4c94ea003aa58c13bd425473064ac183706a8c1c4031d504121d7218e814a5864a90b041ec8d14f190281008a41895d81a7e001bf61380b76418041a7c063915d1d72192811673b500f88fc8afc1a6052c65ca93a0597210e81060b1c8002f4101ba501f886bc19b4142b403f729810cbcb2bf7228106e88006bd419b17bf1ac00eda87042a403f72901066a419e10a40a1009432104186806406291224306cb81b286e408db81828063b01e400f53f3061cc1a3500308db019ea0f43f206f9c1aa4068d01968061c9f06ba01c294fe062a17f11a8182a32d78006ee43941ba97e31ff062c4cb0b889cc182f001bba06ee01bac 0x11e93254bb250864106fac1be546f064bdc9c4a32a18864116a001bad06ba48ac032509017e46e216006f981b7a0708c02dd8d01068dd1dd485bc4a00fea450470b3001ba9071c528d2841b2d068a42e9c8601a7c642a041ae36e306ce41825069ac1aa3070c4800c932504a18890ce9ef9ee9af84e81b740ba7528041ba35fd4ed3fa061f419b16273b13e506d9cb2fc234439dc9fe4b0759790ac1fe4210904006e84c479069941a7d06af4032a1941c94210904ef1686a1b252c14fc1a72a206db01b7c1b04b03b82f5620432522011d41b2f07195fe4c8442f2001aae064e0b881a7806ae01c26a65c92b04b00c9425044914e1ce87bcc0e81a80ba751804bd0cbc1af70ced29f190e8172e4f64aa001b775b512d064e40190c9410096423041a3906ac41cbc072e0029d510106cd01af206dc80329d5414bb3eb9643109041c6947e43e062a8e929d324ac11f2072c82ea14e011e526da84c92b0443be3aa17d17f2a65ff06b8402e99501472263d54e92b04a98006e981d084201269065bc006bb01930068b003b2a14100eca83043729d6013600dca718041c34301cb200ea8670403b219c17e20649019220dca64804031951411c3ca8e96b0419232625b74a706afc006b8819260729ccd02ea1920120f8c1abd062d52951c428498373fa5a813f60f446a063a3217a52c1001abe2ed))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1581e4d00c942104643bca64219047d8019084c16819e8070981c2000a654505285c17f073875dc4b04196876006a88d812a0df81976001caf4e14bf06be419a332d625401cc1c71ca8642904192806b882063f92d92c81aa0072f47fc1b6417c064b019741b64a65b0001cad4bf4bd06bdc19a132b081c8352d0044bc06b801cac4be064a8de86d0abd5f81876067e80071b41917952ec1aff6ff00c954504206a981caa4bc074941ba206d80ff53a819f8066e01878060e8ab0fc8fd0fd4ce47c91d9990192a001b63072a52ed2e41af3065f4c9d7fca06d0065427041aa406af01afc071a818433660700660672e2090bc1945a95f9e808d41c84b87b81a0ced4a0dd8fc01a8fec196a365064b8ad400729d2e52dc1af1065ecc957f41c6900ca86304706a0652e006e06ae81afa06fe81bf806fd0193ea73c92b05caccd4a9d494dce9d724ac1061d81c41b3a0752108041a2f2b84e7852c91b042ea14a01001bb84b006bd01c62063088401bf27f01e17db001b390065423052b81ab206da01c7e070f01c60060c8e98ce8484bb802a191c132a065bc18ed4a54a1069bc1cae072b01b6906be41ab32f212f064d5bb41bad067fc19690658d8f6dbaa5281476474069c18c828f2a18ca411201220608c484bb3613a4ac1012a41aad071e41c3b14025084c1066992811f01a6a0729c1af4 0x108186a066b8dbd5b81a3c371780070b41841cb300ca94304aa9cd81c2453a942a041cb5203d8cac2dc53fd0609c1c613bf06da4183f0c1b7146a525068ece8c29085d502813e001cfc1bff5dd8d5dcfb583a16548c1a370a764180400709ca95cbc1bf5060fdcf41bfd06185cc41bff0dc8638043721ce016295ff46436647a06d8d5bc01b200dca8504006e9163f607494ae957381b806fe0fd41a245018fa064e81a2e067b8ac8183c424068809e8c0c407594021d508106ffce014060e89e01832070f01c361a7351d4186c06cf9590798d8478518c6a11e8186a063c9dd0006e841d222b74d24418f7064dc1a2b067acabc19fd73506fd41839277241ca5072d402a18c812ab06f9908018301b43f1101bfc06fd89f9bb1bd19f00258c9c13ef467191993dd0951dcbdb61b90ac107907b0092c182d3c1ca520cedf851c01ba106ce51dd4fc01d4c84133d060c81bb20818664641e07e60e5002a1886011e006298784af40060a4b06cf50d93c4182d062841bb9090dc18b7423070001b3c4f0290d41c30070b05f69cf10ac106184ff1db51bc18fd0018280739083e80065327051a14e54ed4f42dd4860106e4a4521640b0614a506c1063a81c267e8012ed1cc1b332fc729001bee26c065f81c12e91c81c2a06cc8bec1970001b6f071dc1cb54e5401b939c1aff06ba419a933362b) (cond (Nat.blt j 20) 0x4f80006fad1b01b754fd16423a379465077cc8851ac706506bb5f001cb406e894e9d8a8100a7624045845808dc29c84201375baec87a041dee6990e442c106b9c0681ca8072b81901b6e4f6073807b81da8076d41c41d77069d0ec81a723b33e766c62406df16c80361d48166306d9d4e9d0a812314b322c3f9069b0eb1fab5dba52c1001b6a4f2060009421504025040c106b8018ac004210705307284183b0bc069841ca74e4075a81dae07f2301fe0a20064203040190404106afd509d86c13cd0698802188541862c91b04372192016af6b15b1072dc02dd098106ec85f81bb6ed86109042dc8420100fba54045fd0b697619281a72c91b04fa0183506ccdec7fa58864152a761a04a980071c81cc1a38060c01c7806ce0888182e12733c26742e4f6215b07f51fc7912da1cb246c14f77af001b81ce44b6601a72171060b002c1b421fe4a807067b33906aec1d72070c47fc4901c7e16c001d22070e0a4750a906cd12f01a2e167066b81d375c1d7b3ee0738802619141068e56dcfc92ccee06070bdd8d6c4372196010dc8758058bdbbd2881c2b52f863c92b050f1ac92bb61ba52c1001b2e622066074c42a194a0153a842a04dc43ec1a3e3a562a06006ce93895c16a8dccefc0070bc1cb5384063072e4ab4182b739071941c2700421030442c3e4cb8fec2e87cc1aa82018f4 0x1568070da1d7192c1002073a8b0b30e84a842c4bb46a0f952e070c83e8cdd7803ec183000a077e01bfd076d01cb10a50e7074f53c11b8f8d4bc327800a86440548428cec85f40075ec1d3b201df606fec1db20a34ee3e152d46c421920b0428c2bc3907941ab206ca824250cd06b995f0006fb41cad076a81c3906fd41bb90a8070bd3d41a3106af5aa5ab45e82fd5842f92858a41aeb5fb43e2af001ab0141df306fe01daf4690a04eb072b02b43896a108d098b464070b034ed5fc4e800c8643056fd8ac006af1ac028d5f849589a9f210a81001caa07c0fb1b90a90be077b486fc066a9f881a2a72052006cd81a36073981ca24f9875d94b0539bb6484241463077849b41b6207600d9325050a1985c9403724cc17b2069f18814e01bb03fba76c93b042dd90a01071e95d81c400750f40b706dfd49c1a7906b072fc1cbd072e53f039d22680ba069fc1877092a95f418b1351ad399af56ccab94f4007406a072f81cb80b6451d499c2e42069f81876061c83cc1b7e526069e13ed0ac40655b253c002d41d3b069ec1a630a8620804998e8019c5ac006ded3e42cce2640b6069ed2472076a01c43c148c1a75067072dc183706edc1cb5061bc1cbb074a53ed0a01894edfcc85791c9953b7b618864100dca520599d9941b710729c2dd042012e5007421105fb5d06bbc9064ddae50dd88281)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x47fc1b41cf412a4e818ae405ef655b05067a400f31403b25081074fc1d790e800ea942043910b87847ec1801d28074b01a41c30073c058dbc81de4071a04c4498add3946d04a55d81c81ae8dcfe98a051e84d418b54f862b5a3071c5d001c72067078d41c3a06bc1e0749818f000ca747041e23079b10f01d27074a41ced12366b66706fcd52963ef44021d09c1191fc1df74e11b052d007642605557153f131062954ec1c2511194edd8d46c801d4c081653910b052f41b3f6005e41b407307753e001801e2e070cc1ae95c1cff063a5994f40fa41ce70e86e9076ec1c3f1280fd06abc1aeb0d78d88cd070bd58029d4c20152e4ba069a8a918d01ae452b061895c01e80541cfd063a599490e6781e2c070c41ae70639d98c1beb00ca76705ba01e634fb074803e92e81c24076da61508641077982dc4d81bef43d43a47b0764208041841c6200754240610a442c15ae5f412806cd81ab8653c91b0594b246c1124437060f939d5d19900341cf5581cbd0b11300be0f3062f58e4406a941ae100c8641058f0206fa10d90cd1d1b070f16c17c1b896a93f41ab44f8016dd5bd4d1adc0281cf2062e98d93078841c2606af018bc6380dc7538040329d5c13ba077b81e37427073d01bf80b96ba076b01c300f90ee27f4ad245f002590d410a8420805cea10a8153b529642910b041b2a061e835f0 0x44fc1cef001cb807698906bf1f16a864c92b046812e41908420156f0054212041b61073d619724ac1571101ae0069a81b3e06bf8032509c10619c1d270fe1373b0074a58e5086817fe001cd2901c39001d2e077c81da506ee97162076d01de42f30ea864805480b07c1ef381da6302a1086015b0301a642559cbf1191389db9bd9bb01aee0745e66f0215f818f0063b018ee6f20a84318041c755a31ba1919025330d694bd05e9ecc06fc5bc57b57a0124a146f537421a046e00075947cc01f51e922f001aa356d3a45ff3a252d57f001d241381e65a8341daa076e802a1908100a9646042a508601068e4b980190c841069f93cc1daa0fe4f4141a040818b46ea06cd95c8356837f074b97e8df52d94a15e80078e01d29072ed90e482c11ad06cd0b9d4dd8a81c7c069901c3c0ea2e6062b804f00651bf5a14f1079b55bd4d818b16270749c1c6f0ab23606dc42e00071f86f9680ff5cf8ff19881e35074981cb8071b079c1c7a235069883a1cf01c6608aa428c2dc19b806dc001bd57f4ee06cd418ab2e206cc41af12e4065a54ea18681437610a0419b1004b13b01d7e0f70ed0ea16906f070d81de8501981d32247190d01d641e7221141abe06be84070891c11b59812b81d565e413e06bb84f13fc35ea6fc0e8425e965219052801db1001de00c8ac3d47101d62075f03ac50e84321e5) (cond (Nat.blt j 24) 0x44fc1bfe068e0f941db2437210a041bef063b44f4006ec01b70068c819e80a20060728d3b8b077b81e7e06cd52fc422936206dbd18419ed0055a84f34f0072893b4a077b5eb1f90025d0cc14bd08d810fc1bc19eb06db4007f4fa06ee08077adc317420a041a2922506eac0078c06a15a06069b8032615810739d7c41de807c079d81b2106aac1b7f565062a4025508c1649421a0419a30759df0064210056e419aa074c99a8186642f066993ad4d05e13a00078077e45078c44ac4e998d9858841b3506b841c290748c1cb33a8071e4cfd29c19b52019e1062a41af1061a7dc86a0403250541075941afb06ffc03248441070e17b0672e1c1b267f4001d05fc1df5781b311d8ed8dd7ed7bc5f41c25079881cff072bce901c750719d1e01ce906ab5d63906ac72194ca41865c21b0596108681541af606fe8ce01d60070d17a3fb084241729d84ec2b041b207ee001e2f0739d827a3fd06cac1b85e41a3d401eae06dec1b3b00c952404025480c1067dc025884c1066d81d7225d9829945a146f4e63a44e01844af066f0332b5777e03e2ed86429055a56ec04285744b86a8016c95c8efa1b250e810002594d41060a818266a44b74b4317640a0508cc900076a818c5b81ae8069c81b66061c0196c066d87981970074c03721c6010a86518055dc1972659421a051d0ed99f482b1060941823 (cond (Nat.blt j 25) 0x106e8c1aa37f306de418677ef06a0639c3981eba0739d8d1ebc3a41aff62e56706d9d6b42a9cddf8c18e95a853f6654f6d74e92b040083901db33dad50384002d01e60079918db72bfa6c106a8400e106531ea98a5ee07076a81b366b2620073f81db01ec067885881bf206ed0606598196010e853d54e9c868106be41c3762e4ef436210a04196a077800096a0fb81eba06bdc1bf51c006de8dec1820075c001dab41dab13d06fb4181ecc02d94d81076901b305fa0bb3610640789c1be806ea0025080c1067fd4e9d8681379316420a041af162606dd4dd9fec1d6b001cf406cc1be89e53a4fed3ac1af0001da5682d81cb7069c420c1eac06bfc1b2d5e852556301e1e057e06b812b0dc89dc01bf4b8072d41a6f0768dd069c41e3107985bdd5bc1cfd5235b32053c306d9c77e127612f076d41d6753a962a04dc01c7e1313c1be2533001da15210075323047b148d5072c93f53b8280b4cdc40501cb14fc069ad9077f01bbd06df424ed281b6d067ed4951bd6e8dc00601dfb06ef01a6c1ba06d8a9721d2817bb270076bc1d61316e02b0db8007e4fc074901cae069a01d7c0ad44ccc1e2a179581a6a077e46e03250c2012f65b332800a9432053f42c837290e014af28dc553218a81065b801d508c11d5ca9f21928156a4e4269122071c8306ee29db24ac136410d982900381df1329123 0x7fb2a424106ab40078981801841f3f061a018f45aa061d049d59146e0450073801cb83c1bec071d802590c4106fa418717ef06ebdaf763aa5a816e44a100ec943047bdf8c1bb57bd060bc1b791c19bd066dc19e70678c032a48c1078801dfe63d060a81a2a060e9ae01ce42bca85c93b04ba9d6a10e816f84792b218187a36ea83c92b04db9460c828101707cd81be3061a5ad47a41eed7b7060fc18eb070cc1bf366f120069b51f01e2b078a5bd5fecdb2146482c10ba851804372146014f7072f1ac01b2c85ca64a041a210124c1f3106198183a5366b200dca70041ca900dc870041cb02a242f5744db881b2e064803078c90e484281066bc1beb001df4381f2d060d8a81b801b2c063f81b7e063883d40258c8c106da41825155d418ff76d1bf6e50698c4070a403724941625071c01a3462700531020418af3600019aa0bc077b93d006bb061ec1ab707ca01be55284803b6194100eda6505edc36990e010b8295c9af81b266b466e063e19a3aa484241067c5fe40141cf2004071dc032e9c41002079d400e01fa0ef078078ec1ccc07bfc18287f85b8060c81bac061c8a6e000ca765054e95a558c1d90c20106c90021908c10f306bf418ef843910b0610e482c15639843109041c3406fd819fe566065e97d55941dfc75a643a053e179f593a4ac1672002dc307bd87c41bdffd6bc1829)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1067bb613a8ac1063bc00a116007cd01d623206ec0ae002801fc196f08197d07ccc1d612312ff6e93f6001f8192c066801e62141a2a07cedea9cc01b3c06df13d0193e6b9072894e508281079ac006ca9d06e904bc808196c065e81e600c19aa07ce5ea01ce072e06a901b7a077f1adc0079841e0606ca47701ba312e07da81f6c07aa81f7a4bf06fb41beb7f37f131fd41cfb077d41cf300b7532048b81c72062f837fa06fb81caa06791b80182208ebc1ab03ae5792af0668818e8074881bfa001df334eb01cbb06ef4e001c74070d02b81aae516420a04eb0006c9025c1ea5067d81e3a065d01be8067e9fb83073d8007607ca41d352f56b7001dbc071075067d15070a0019504c10054210041dfa06de84943a41f6107d8c1b2007a841f71061a81962060c0183606f901be2077b02dd88601a76d94b048901c70073a018b4006520304014c81811dad9eb81be6065801860072893068e818626b02ee7ec067c018ba10e8c014c40013a0072bc1bb10b7631804007bfc1aa175a421a055a7693a4ac1001a0907cdc193806ee07f018ac07d9c186406fa8193c7aa060981de207ce4182c067a01e2c06dc03ec7e9fb819ee062d82069f8df159c9f400680677ed067b4329d46010dc751804de8c0728dfec7d94e321ba52c11f72ad0fec87804dd81ceb073a41c757a1060d5d7290e81 0x107291e069b83fb29e010ae364061f72a3a52c1eca8429056bc1cf33f90e932e3fa62f523060ec1b4007f8c1ee606da01a64070a81ca006706190007aa468c1954941a03c41f24065ac1eab7c207b941b67068ac1801c7d006881ea80e207bb419149019c3c0196a741f2a07cc01d6207f8418b4070e9ca818687818ba7121d91403210cc1070f41a2d629070ac1fc1cbb0799c18315c02a480c1075f8fd41da676a651920b041e39001801c36074e8192c0b8431805d15c001ea207b9de4fe06591707c901f2a074f01f26074d81c2e181fbb062b81c34074e01c2800a9323041bf5070a41ced0638c4072d41c75943a20b0650e886c107fe41ead061acfb86060bddfd7f41c6301a0658002a50c4107ed818a9070bc1d330708c1ce9062fc1a21067fc1e7b005320404192e3eb06aa943109042061cdded7e41c3f001f607002e19101063df61ba92c1001e7717177359307ec02fc18a3070a41ef700fe97404a0fe7518041eba4f1064dca07bdc1efd074bdbdc183507be41d29074acb07af0c1ee34e066fc19fb067e419b56b0063f4187375ec94a0773fa5281343edd460100fec950418f50b842180403ee1d01b8fec4a0419ac0059c1e6d07ac894e9302d4192feda9329041eee07bd01d2607e94187806ff9bb8182c0748802a4c94107ac8606aecee402a484c1eca210907fa884241) (cond (Nat.blt j 29) 0x1071bc192f6bb101eb500b7536052c03941c7c566b7fe96a052dd5840061e8193276f071f81ca206199200286c068843c83bc1f0cdc2ac1df5077ad541d0739c1dbf0779418ef072fc28018e942200b6532041dee07e1f12018ec07e883892241a641418e27fa6b600eca65041c6feca6429045c81f2e0f1ec65329041861001ff407b881e340f80b86218041b7f641c63eca862905ad58e40072e41cbb7ab7ed7f707b07afc1b7d00594f8402231710088b72be62c1008808d801ff7af004fdec801fd3e6007f0dfc013c075004e83e0013a3b9004e43729ce01004d8be00133673004d4ed401331e1004cc1ac0132065004c4480012d6fe004b803721c81004b03f40076dc032dd8410049c02e9d981001dbd00cb9510407e700b87560407e500b8746040079a57a00079a0025950c1001e66675001e656b8001e6400765410407bc00b87360407ba00b8726040078f8bf4007aec0290c941001eb9537001eb8534001eb7638001eb6361003c01d01c0d20282931d8c1d6107fb81c41d6d071a4187100eda9104e8c1d700718003729c81075948b019fd6ee0619c1dab141c61069c41d7f77773377500c9213041e66064b036a1960116b06cd6a0fb0ac1006a43a81fe806e06a1dcf41d3b0dca7080428221489c19f86e906eb06f8186e067e81eac073801a81c3a06188da01d70061a01efe 0x1781f68070e04d81cf00a2d41eba0a1c418685e907c881bec072a01968065b9bd01f307ab6f2073881db40738179418a6061c068c1cb8081e32060981ca2062c81b740018b50a9065b41f2f7e707aac1be7061f41f67ca853290447a25370085312045201da3a8c643a05e981caa061f80067b419eb57b07cd4307684ff45b55e836a0c601001ea50a1e1df20c6482c1a8c943a042ea0c60101307cf4183107ed440f5070b44ac1ce50a0d41ec1ee3412fc1ebf072ac19bb0a2ce14e486c12327bc37306de01c7c064f1ba1a882060f053f5078919840736061941da57bf4e50665730a1c01bbb00182e401f3a062241c2a12807388607b80d4bc072a019b80a2c08c1ee8dc41b76071e8193a6e66a00dcd4186406ed81da47be4e4065060a95c9373a641a04007af819b607ce01ce04ba0a2b9ee01ca62c1838420079f01e2206ee1fd885700ca643804183f4e10759590aa42c10018292c1f350628c1bb312607bfc2064ec1c7506ee5ec81b7307bbddf0183501c0c18a2071881d9d07b07bf1dddb81ed01cae072b018aa060f3b2190a4172e3fb077f5fc41c6d061f41b3f001826203d44481fb5060e81eea079d01bb606ec81c72064c9af82062801938072a9dd4007cc41cb907adc44b3071fc19af569a964209052e800f206e9c507cbc1cb70608da79ffce0a19028a31c1ea306ebc1bb3)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41e6ea85c92b050f436a14e01538421a0405084ec6e03c9061d01d7406681cb01d7e07fe16d1b994d14a84e028d6e02a4187a52b06e06cd16f8054187f07b8c1f25073b49d4ed8e061cc1ff54dafcc810079855dc1d41f7f0749ded48075cc197f72b0b7061841cc183d2ed6e006975ca62a041ae81761ba4ac1065bd1ea19328ac100ea92304187506094040e0094212041eff067dd3941ce76b906f07de41d214fb06c2002508401061b01d6c065e1c9030769818a0068a962109054880621a90b041814813fd6b40281a81f74073f02881efa073889a8eac3061a01fea21ad0bd46078b95b019f2067075c81d62074f81d6042b067a1194187c5ac060d17d72a4842410a0064f41ba35a942d066cc1e3d060c4020606807dc81cfa0a00a1c41ebe07be13d01c7a0738019f06b7078989a15a9ac81cbc3a92f35b300b7644061d764ac1a75d92b041d3d074e41d3b0af078c41e29065851804a05d018375f01adec9210904193806df90a019ae078e0182c00306307db41cf510286c07ae41ef3067ad3bc28e36b2072dd6b9fb40082864004e44b81c3b001801f6a0a2060f81fe2444881c3a3818b80ad0ac071e01be8071a8182c13b0c95218042801e2b0818737ed0740a1f9ebc1969065bdbd41f317ac7e90738dd9018a723100280183c07f80f1203018b6071d8182a07b078881fc1e2a 0x5e81cf81975001cd207ff03c01e780e90a3cc1ea8062f91a51dd7bcd538210a057c01e3963e381b35001c90073901e700e70a3c41bfc5600ee079d83981a36073892b5bc41de676d065c0c85df5c80cb8c8d7941e3806ce89001c4f07fe41fff0e60a3c01bfb0ed079d43941a390738428a907c9c3d41d65653a92b055f837299601076f42dd8820100b7624044882e0842011018b67674a773a862a05be41da3071e5d881e315bea62c91b041b32001a070e5079b41e7d46c6e8853910b050f41e2e0b8642806a0b246c15e306ca18c400650c2e828e406fbc3841e69079e41a29068b5fd1dc818263215e0da8e94b050e41a30062b04981fae07be81d380018c28c1fad074d4252f1829230018156c18a0076801daa0a08828240e4063e819b27ef074981d2406da81df8074881922062d018e6061b8186c00eca91046c8ab83882e018bf06edc1e6d7ec063d428f207cbc1f2b061a418ef00ed855041e746274640842108056fdba91941a61068fd7841f7b5e01b306c01e5dc44187c075f019a8734076981f81fa8074c02d81f2e07b52a072b01cf627e6e83bf544062c91e5d6a18a810a8077c41e310b2061dd4c5cd56fdcd1ce98868106ce006c1ec1fa5074b42cc1f2b073cc9ecef14061e41ffb65b94c997078fc38c2e14860157c068881caa5260770768818a407ba0562518196e) (cond (Nat.blt j 33) 0x106ded6fe18aa46c1001b42bc1f7f073fd5061f41f3b601a77061c0a060fbe508424100a9645041977141e25421a90b045901b2206c801ff607fb01d7e52e627069b854fd738652a043e50b4d8d0b1d7290a810018fb063e41a273780630a4d0507fcc1eff52b0f7a86f94b0400a706507ddc1cf734187507ccd046a069bc1def0a1dc18e5141efd101868a94210904dd5db2a5281002901881f74073d0a061c81f303519c1dec063881f3a00dca95040324854100ca912041ef50a1a02871073cc1e7f56f36b07ab4282f0a0a41d73075d6a594ca4156b3383bd5ae32875ca94a0402a440c1ea94219041e611ec862ca1b041b6601907b07dac1a6307abc3c03dc28fa0a1d41ea718443e0778c1eef062e4187107cc430a0a42823075b41d6f6f25666fa5a94604ad06d943b418adfec92190405d0f01de1061bc18b5060e91b434dbe11b80132070886981fb80b501543a46b076fc18b50668c1f2d0a4881d6b07f840076503bc2934071983c4293c0f2079e83a81eaa07d981a3a068f918c20b35fa069806904fc1d7813006095e8c18371321331e906be019b84d1a1bd41a62062f87a81f7c071b000754c1e7f1e60ea0a3d03a41ea907d941ce7079cc1a3d0fd07d844a01fb507ec41bff1e956346e6e444282307ff41d6706cd5fd55803cc5062bc1b75065dc19e956e092c04077a41d69 (cond (Nat.blt j 34) 0x458dbd818a44e30a0993880302bd016b073841db906c842861065e45c01efd2761681ae4b4075ec1e39099b01a3943106177f5a5061f4584197500b0ae3d2cc1e380a1f02830061fc1b720678019e6065d01ae4061f003081ca3850ad1a6642921b041e6266b4ec062bc1e3617d063e96f0287a0a1d81bf2066b85bc19f44a6063e01efa7f7165065b0eadcf81eb43a14a7065c81bbc33b6e377c002173007181d360060a2ac01428ac0050a7078fc0105d000c5d00101924004065f400c19a80020a4b000a00e207ec81d323c1e340680a1e418b007db81ad29540a1c0286a076d01c34381bfceda9219043063c7da94a04de000bf07d07ebcc078c510a19c1bb1074c41ebd074bc19418ad07dac1a16b4ea41eeb06a9c18c18b3187075cc1e33a96421904035d9101d7ea96a048ac1f2475d864a0400ba07ea81d2a060062a01f66063512cc60cc0a1a019fa076b818fe07dc000770b92c286107ea41d2b07adc1d297c18a707d9418969ce8c1ee54d2c8500ca946041c24701ee0fea42190428636321b206e8419ff062ac2865076a5688fd075e55eb7250a842c1079e800b50731c28630769d6801fa50087545041e260a0f01c2607491a062894d8286007d81d392b41d2607ac9688df81ee0069f01cf20fe077b81a7676272f0668818bc36c75ca64a0590aa46c162d067e8fc82e194e01 0x400c2281a7b0034800c18419670036c38019400c18f50037819720050bd2028c0102f07ca94219040097076980513e49075e4207294297a07e9c5c059803933d54f8201ca20a0b86d08a002e54d810a0c428a50a0e41b7306d8c1e776fd062ac04974d60b63c5066a02e0a181d7606ae8196c16316d1741710a5dc28f20a6d81f24073a01d72077801b220a1802064f01a6e4bc072881ca40a0e01ae601544e4960f61019a70b7245075d41ab9065ac5885c029b50739c1dbf06c9c286716c0a5d81d771a70758c59030728614e50ac10a0d81b640133cc402cd400a95450419a40b4182075c81ab6065a04fc5b429b2073901dbc06c90286417007be0192e1691b1075f9e881a68065e89e999c57ff01230f0f31b0066cc2074cdda018fd060ddda41d67075ac193d0a18c5801fa1678011387342c0197a17116916c07bf81ce2277076e81b220a18821ac071f018b90a1f8283206b981b6c06cf01e70))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 7 8 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 13 14 15 <;> cases h 7 8 10 <;> decide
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
