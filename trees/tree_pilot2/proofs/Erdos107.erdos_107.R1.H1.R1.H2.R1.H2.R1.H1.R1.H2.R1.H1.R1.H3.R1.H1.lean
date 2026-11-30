import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,true)],[(292,true)],[(293,false),(598,false)],[(293,false)],[(602,true)],[(3021,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001c402ea588101700a98650405402a618c101300a98610404c0365d94101100b97650403c02e5d84100d00a97650402c02a5d841001900321d8410018802e1d8c10018002e1d84101e0780098765040701d80261d8c101500ba9560404c02ea5501001c00261d5c1001b80261d541012008765504040021d94c10000002fc100dcb420401802ea518100400ba944040000005f0402ea508101e0098745040000000f04021d9141001c402e95001001bc02a550c1001b402a55041001ac029d5181001a4029d504100c00c65420402802d9510100800865400401801d951010040076542040000004f0401d9500100000007c1009872504006200ca52204006000a95260407802a548c101c00a95210406802a1498101800a852304058029d48c101400a65230404802994841001a803950941001a002d5094100198c00a5425040064009542504006200854250400600085423040100294c9c10000002bc100a5325040640150c90101700543210405c02550541015005431404006400952130400620095211040060006521304006100a42120407c0210848101d00742120406c01d0840101900642100405d40054212040552005421004040014c85c100e005321204030014c840100d00432160402c010c84c10090043211040100148414100000027c10052103040000007f0401084081 0x400ec0fed9380400ea0fed83804017f0dcb8380401a40ba983804017b0dcb7380401a00ba973804017e0ba96380401750dcb53804017a0ba95380401710dcb4380401760ba94380401eb0ba54380401720ba98280401690dcb72804016e0ba972804016c0ba96280401ec0eca5280401ea0dca5280401660ba95280401640ba93280401620ba97180401600ba951804013e0ba941804013c0ba921804022c0db421804022a0ca42180402280ba42180402260e942180402240d942180402220c942180402200b942180401fe0e842180401fc0d842180401fa0c842180401f80b842180401f60a842180401f409842180401f20d742180401f00c742180401ee0b742180401ec0a742180401ea08742180401e80b642180401e608642180401e407642180400f00ba95080401700ba52080401be0b421080401bc0a421080401ba09421080401b808421080401b607421080401b40642108040000006f0403fb6d01002d803b72c01002d00372e501002c80372e481002dc03eea501002d4036ea501002b00372e101002a80372e081002bc02ea6181002b402ea6101002ac02ea6081002880372dc810029c02ea5d810039003661d410038803261cc10038003261c41002f802e61cc1002f002e61c41002e802a61d41002e002a61cc1001c00372d881001d402ea5981001cc02ea5901) (cond (Nat.blt j 3) 0x1001bfb714c241001d72e94c24100bf661d4c24100a926190c2410019fb71c424100197b71842410018fb7144241009f26190424100bc661c8424100dfff948424100df7b548424100deff148424100de7b148424100ddf7148424100dd72d48424100dcfe548424100dc7a548424100dbf2548424100db66148424100dafd948424100da79948424100d9f1948424100d95d9484241009b46d83fb72e01006d03fb6e601009a43f72e601006c03fb6a601009b0994372ea601006b03fb6e201009843f72e201006a03fb6a201006983fb66201008ec372e6201009803aea6201008f836ea6201005f83fb6de01008cc3f72de01005e83fb69e01008bc372e5e01005d83fb61e01008ac372e1e01005c83fb6da010089c3f72da0100894372e1a01005b03fb5da0100884372dda01007fc3f72d601008902ea61601005903fb6d201007e43f72d201005803fb65201007d4372e5201004f03fb61201007c4372e1201007d82ea61201004d83fb5d201007ac372dd201007c02ea5d2010079c372d9201007b02ea592010078c372d5201007a02ea55201008883f9952010088037195201007f836995201007f032995201007e82e995201007e032595201007d82e595201007d032195201007c82e195201007c035d95201007b831d95201007b02dd95201007a829d95201003b83fb6ce01 (cond (Nat.blt j 4) 0x50cee61d964100fdd0c7661d9241005f7b7298e4100fcd0b6a61d8e41005e7b7294e41005ffb2e94e41005d7b7254e4101096a61d4e41005e72e994e4100eaaa6194e4100f94ffe61d94e4100f8cff661d90e4100f84feea61d8a41005bfb2e90a4100597b7250a41005af2e9d0a4100ee4fce61d90a41004ffb728ca4100597b2e8ca4100fb6a61cca4100fae61d0ca4100dca6190ca41004d7b729864100eacf96a61d8641004c7b7294641004dfb2e94641004d72e99464100d9aa619464100e84eee61d9464100dfcee661d90641010d8497b7150641010d3fa550641010cbb6550641010c372550641010b8ebe61d50641003efb718c641004872e98c641003dfb714c64100e9e61d4c641003ef2e98864100da4e8e61d88641010c7fb148641010bc3b7b7148641010b7b2d48641010affa548641010a7b65486410109fb254864101097725486410108f2e54864101087b214864100ffea5d4864100ff4db661d4864100feff994864100fe7f194864100fdfb194864100fd77194864100fccca61d94864100baa618c8641002b7b72a4241002afb729824100c872e1d824100bfcce6a61d824100297b72942410028fb725424100ccea61d4241001ffb7194241002972e99424100adaa619424100bc4cae61d94241001dfb728c241001d7b718c241001ef2e98c24100ab2a618c241 0x40563879532a040561879432a040525768532a0402b3ba5c61b0402b1ba2c61b0405e9752c61b0402adba6c51b0405e883a421a0404f9533876951b040531874951b04052f873951b0404b6862951b04052b879431a040529879621a0405ba527879421a0405b8739421a0405b64e9768421a0405b4748421a0405b2638421a0405ad527631a04057a547431a04053c43a520a0405a7521920b04047e864910b0404f3879420a0405a1521760b04057f521630b04023bedca869040239edca76904023fecba769040472235edc9769040470edb976904046efea97690404a722fedc87690404a5edb87690404a3ecb87690404a1eda876904047feca876904047d22dcba876904047b4b5ed987690404794b3ec987690404774b1dc987690404754afdb987690404734adcb987690404714abea9876904046f4a9da9876904046d4a7ca987690401fbfecba590401f1edca9590401efedca6590401f5ecba6590401ebedc96590401e9edc86590401e7edc76590401edcba7659040420ed976590403feec976590403fccb976590403fafa976590403f8ea976590403f6ca9765904042fed8765904042dec8765904042bdb87659040429cb87659040427ea87659040425da87659040423ca8765904042143bf9876590403ff439e9876590403fd437d9876590403fb435c9876590403f9))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x6e9f18ec100fbee9718ec100fb6e9f14ec100faee9b14ec1018d216ea4e81018c9d2ea4e81019be61e98ec1019b661e94ec1018c61da94ec1018bd9a61da54ec10199e1d254ec1019961e590e8100ec771394ac101afb15394ac101a8ad3694a8100ecee9318ac100ec6e9f14ac1017fe1db14ac100eb6e9314ac100eaee8f14ac1019dae3294a81019d263294a81019cadf294a81019c25f294a81019badb294a81019b21b294a81019a9db294a81019a2d3294a810199a53294a810199213294a8101989d3294a810198193294a81018facf294a8100dbeeb18ca81016f61dad4ac1016da1aea4a81016d212ea4a81016c9d2ea4a81016c192ea4a81016b90eea4a81018ba62e94a81018b25ee94a81018aa1ae94a81018a252e94a810189a12e94a8101891d2e94a810188992e94a81018820ee94a81017f90ee94a81017f16e661e94ac1017e95f61da94ac1017e261294ac1017da5d294ac1017d21d294ac1017ca59294ac1017c260e94ac1017ba5ce94ac1017b21ce94ac1017aa58e94ac1017a218e94ac10179a54e94ac10179194e94ac10178a50e94ac10178210e94ac1016f9d0e94ac1016f190e94ac1014f61da8cac1014ed5d61da54ac1015ce1d254ac1013ea19254ac1015be1ce54ac1013da18e54ac1014c55ae1da4cac1015a61d24cac1017921524cac1015961e58ca81 (cond (Nat.blt j 7) 0x407737ad987ec6b0404f9dc9ea6b0404f7dc8ea6b0404f5dc7ea6b040730d97ea6b040769d87ea6b040767c87ea6b04076587eca6a040763b87dc6b04076177b987dc6b04073f779987db6b04073db87da6b04073b775987da6b04072d73987dcb6a04073787dca6a04073587dba6a0406f8b97ca6b040731b87ca6b04072f769987ca6b04072d87ca96a04072b765987ba6b04072472987ba96a040727876fe5b0404addc6ec5b0404abdcae95b0404a9dc8e95b0404a7dc7e95b0404a5dc6e95b0404a3dcae65b0404a9cbae65b0406f7876dc5b0406f5876d95b0406e776dcb5a0406f1876ca5b0406ef876c95b04047dba7c65b040725987c65b040479ba6c65b0406e7876ba5b0406e5876b95b0406be87ba95a0406bc86ba95a0406ba76ba95a0406bd876a95b0406f5987a65b0406b96f3876985b04043fdcae54b0406ecdae654a040725b8da54a0406e8b8d654a0406af876c94b0406e7987c54b0406fdb8ca54a0406fbb7ca54a0406f9b6ca54a0406bcb9c654a0406bab8c654a0406b898c654a0406b6a7c654a0406b7987b54b04067687ba94a04067476ba94a0406e998ba54a0406e787ba54a0406e56ad987a54b0406e3634986a54b0406e166f876a54b0406a498a654a04066b6a5876954b0406a06a3879654a0403efdcae53b0403eddc9e53b0403ebdc6e53b0403f1 0x10b762180503eaed8620905886542c1b4c862a05cdc05ae10eb0de9e9cee06d0f72a40ab8ab2e325d2816fb016b003b725413a93773ad796dd794e061ddae6df255281b8c954a04032a54c100ca95105bfdbd4032a61812382e60ca8748043f72120137c00edc850403f6a1010fd874804fad93ab27f00fda94043f66120100d060b0325d52017e05b700cb97105da5f3d680e89d857c0026149c1060d4183300a98250527e33f4b76c95b05b1350b7640804f201abb6a196415c56ff648210a06d32a0a81eda8219040195dcde5ce15a55944140155d8de1cddff10c86805f04c9c90183e0fda8780559d58c2ea14a01da8e95b04056e57237473300edca5055ed5cc3f729a010fdca48043f729e01374000003f056e5ec8f9ceacef43f7262017350ba8718042ea1ca010ba874804bc5084032a50417b46a2283f721e0137b00ca861042ea192011a93254a81a76c95b042e9d92013fe6f0534530a4c852a042d4047a43e27e16a6be01de0025d94c137000ca96105785ce838c48d2dd1dcf94037255416ba278649532a0468d1adb9e99314ac10ba64380590e54ac1074321804c86542c1e532109061f24ca81164014bf72ba62c1014b773aa628101ef663b29e81014a773aa1e8101ee663729e8101ede636e9e8101deded661ff9ac101cfb65fb1ac101cf2e5fb1ac101dd761fb1ac1)) (cond (Nat.blt j 9) 0x1375ea95309042948594c28100196906b008532504d0181f262806480187b46a000002f043faa62014766b46344367f567619cf87b07a98883faa1e01a86e95b046983badb2152814f77ab0b76438053b00637451ed99418e30629dd0e54ac12380b8743805eacda4dade86df21928102d3218e81b4c853a045f57dc0254c94136a26e0763218040060fd9a080e94a00bb43800cb961056a5e718ecc85942c19532109043bc2e58ca016f8268a96e53b050b42dd8ca010690189d8d59bc2cc18a76bd7f42f52217772fb54ff4f9c1bc0325d0810c9743805d9c031d91c10fdc74804bd43f71920112200c9842041c8f9c032e1c410c8754806d321ca810c87218046bd5c51fdde485d94281217530a0418b1571ea65309050dd94a810c6532806d3194e81062fc2d0c8601230321750b042e1cca0100400fdca405fb4eb17a8fb0407f7b91303b83f80631f200ca84205cdc62771cbec846d1635bf24a2c00775e83ea2c3f725e0107c7b646112d3b507b0607be3ef3bb0fdca98043f6a12013f31ed7330b98438049ca12994a812f584a653a051984f16e21294ca81043210807994c8641001b56f8f81dfd798f07f07a341c81823081901a807f65b906c5e5303f6a620107007feda965905afc1820313d4bd54d5cec1f17c58acebd60fd8648050b03f72a2013e5121b7ca96a041c82dd88201 (cond (Nat.blt j 10) 0x10018e20ab16c52313e4bb0e20e06bf275b7c964a047e99d819707b22b24b40609802dd91013a70f00018bf065d9a992a018670a8262678133485a418eb0726bc6e86f6189d08aaddb296c1b4ca53a04cd1ff84f82a95812e05d01d51c3faa5964107e7237270b607516c23b66f177ea8f95b0400a323d67335aa53b418e606d0ba00fdca6042ddad9bc0037295411f15f700fca53056b99b003fa95c1b74c52b05e981d4ee18f002e1d1814a72e106f00e532505f90aa03074092b85a818d1981b1be80062c81ec4f13cc4b92ac6133062a87852bce841fca001e81901ccc86942c116784ca32a043bc0062b81dc4e13bc4a929c2b82b13ac58d9f53841841892ddbd490fdc868044b818a51fa1f800ca872052a53ec4d13dcdac8acadc1e5fbd1fc6ecdce1f2592817ea06651d3258a8174c963a07aa588641ea96329041b8b06813a001bd9692bdbb429829138c4ec18b266d46f060b9af50ed284e7f97f10782f75394f11bf00ca8540402a14cc12430ac7418a86f3767e9543290407ed0b70668002d0c9017d6dba54c864173d2ad00a95130401d8c9013e7076210804087a532a05d214ca810f90018818a547430d4a26e06684ac1fc6b06322c96c43ac749532a042e1c86010658c07d3b41b92dc3c81d81d19cd9fda9d394032e54410e0061dc2e94ca014bf2297b52ed0621b3629765 0x4fd8c88aeb73faa68100b8722044a43c819bc7fe644bb2dfa9ac113e00ea65507fa994641fea653904c9d946810765308044b7fa94c2413390019c18a45b2062cd39018018e9062fc6d419a01206380ba75280418e27818b6064d803726101062815a8029d94412da0669418737fd2ab2a966d6271ab0e41b12674390feca780729ba56c12098c032a14410dca648055643a92b044bffa4c864143297a4ec164a532a0406c18785a60629d2e14062f418b31a9560dcfe98a0507f35fda76e95b04197a3a876a27e0cb7648049fdef41924577062d10062a019710f1064a0186b061ccdc4dacdddefc3fb2d2010b62108043fb1d2013b8cbea87a072dba56c15eec76e95b044882d94ca010dc762806614c8641f9532190773fa9e810ba853805a0018f32c29b73ea62814f97391a917c061d929c18a600cb98104187900cb873041863065acfcc5bc2ac02e1d0815265240a973400dca860773faa2810f54e04bfaa54e41fea9519043ede90be02cd8ca546c101c81ac12c818710e90e70b207c063d54985f9c18183c060d0ce95f14d0888194198316a0bb4e41a006e00fea95051ec19d6a5cbc3c1cdc28400639c39c395bf84060c8ce105be57a0b01715281634e0b4c962a0548c5edb32326506a4b9962a51b047d000ad5251600777256b34f70dffd119fd61254ca8153206e23017a164)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x13dba402383a63c5e0cf86d01a62003d08dc197a5ab0615790fecb38041d50d96906fc021d0c014b31b106506984beecf298a816e4dcafe6b0402325a6718c84ec1928478064981ab5281d0357a2e4147190a9b2c27f606c46a6242fa3878002315a56c19274770730dc984804b8803b299415770fec94804032a5081064858b44dbb29886414245652994a816bf064958cc1a213310b87548041aad00943240652994e81065ad5a97d98f818365663660675760fb9848041a0192c0670653021d4ca0194a532a057d729798ec1519eca7539042e9d520184a752a06e9ff9ac14fefe6321907b298c64184a632a040532761b046a6529d4e81ca7e65b04afce002d47e15b03fb2a60100eca55050f01a7b098431804193853756feca651907b2994e4100ca65304372a1201065066076532806129cca81eca530907b14c864137b16e18926bb8dca7a0771bf96c1ca7e53b07f94c864101eb03fb2e20184ba62a055880b84c53b054883f6e12010fecb98076ffb268152f0db984804007c306fd0843721ca0108721080418b342352d531063f818b75e5066cc18ad062f949d3c40372a501294a84c06a002e610810fec84805999df88d022cd18f368400063e9ed4afd7b42e1d4a01972a61b053d6d325ca8174052f1c9949136001c418ae5bc066a818a4062f53b818ed06a12a34b1b47e0524 (cond (Nat.blt j 13) 0x10feca88044836ffb228123c0fdb74804a06888032e58c1b96dc5b0526334ed32a4e810dc9748058b5bada8c02a54c41749530a0517ab4ae5b14ec1749632a04016b270067d4a0689c18fe063b0d88187aec9621905897b2a54641eca95390459d0f46e42e98ca011f7b7dc96a06df729a81dc9fe5b0729b94ec10be0058bb2a596410dca988057f772bf96c16ba672b4ca63a045888b58ca946c184c962a042dc7ab25b94ec1001a226657f72ac065bc1973065d4197767f401a3f061bdbecf0074324048a430618018264b484b962a04ccd1fdad46904f001371b2066a58f19d9a88f5b862e41152252c4e442e481a7c069ebb24c86414a54a3061b4deddb2a56810618836dd920148036e1d011226bc17cdcafe9b076ffa62811211a00dca878043f6d9201b6dc85a06a1724ec16fa2690019f46377e927eecb9659041968676065901966008432104900ecb85058803721d20100dc874053c99e8371d9201069ac1a690dc7438051c819f1060f0032dd081062bc5a803b2dd410f20019376670689c18376e3061edfbd28e0ee58a812fc46867e16d12500193d66b068e41935064dc19392634a9481ae01f00b32108041cc8420108321080428c84201069ed9b52b4966b2198402e94c0157c061f8187406089af002e60c8147b00b98400610ed4ac12f132300ba940043e610e015b527f 0x163500cba83041aa163600cba730401d0c841063c15d0723c2a00d87438042e5d0e010ba743804ea5d2994a8167a00cba6104eb4ed41879001a7d2fe00ba98005ad418771376a7ecb76590402e5cc81064d40069fc1afa5a206af91c01af05a00e3488e802e1d1012313280639419af062fc02a594416a6259c8cd02e10c6010dc84380613298a81437621a05886942c10019ea067a019e213f0b022a6b8062e1667a07617912c4e813d6aa3881e072a3b076eb84c52b04606bc55e610e54ac1208c02e10c201062ed0dc84281972a51b040069d418e0064d07bc01c2a44e1ac4f06f1256a36732230678c1a4032a5cc1062d8206ba81a730c1932015c48a08a400a6220067dcfc049854329042ea1520106781bb9ab81860670067ecbc5ab0a064f018ba3ea76a1e90742f01058400a31326ab241a43fd9f419b516c4bb066fdbb5ab4183f66f067e8bc07f419f43ed6a76e1066f49c8806b8c1a6e064ec19273e93e74f17692e906f3b72ef5770700fec878044fc1b050720c5cc7a85db2a3a56c1015d019b016f1f41ee1630731622bb06fec85209041c01c4017ddcaf95b05abc5bc7c400698c19ae1e326b07c12b6a40fec988041843dd9d45912cc19b76e506acda941837667067c82f04dd9947d419ec2ec066cc19b506af558d594798b841cc36e1d2010b87408045c99e59bc036e6101)) (cond (Nat.blt j 15) 0x10b983180406e84301b96f6001abc6ed1a36bb1a95f74e7068f42a0183b6a32b1068ccc8836610e011601786e63ba3be1b7eca7429045fc18276a90772f30018e60a520032e94c15b5066e444e146f068e4dd55c41ab6060dc032dd1815bc67e2e906e6ae06df93a11e81a2e438752a055b41f8006bdc8bc1b7206cd93a01a3c5fc06da01aaf063f04ec1a7f4a82aa06c8ce841a28064e2e1b296c156b0a2481f0e3a62253ad06586a5bf96c123a061f08a53008b018bf6e706dbc1b334e5068e57e41f9d0ee060cc8f418a5061edb7b306dfc1b7d479067cda068cc1a2f06cb139d2f52cd28c8d42801e0dbc18e90b36e96f700cba63053063e0a0fecb7806df29928132100a6427057b56dc1e432590e015206e8c96e52b042e1cc6010dc973805ce58868100888d941af6069d02ea10e0106dcb2e3952c10f8ecb8659072faa6281067dc1cc2e190e01c84e52b06a1394ac1643950b041a07d8192d22700fd21ee99281b87c54b0569a99394ac117387b964a072e7a9ac10018a61f37fa00a9503041902d01861dcaf65b04187400cba570418696ab06bdd2a419fd06ccd6ed05bf681ab23eb57f355ee5d2d4ac1749652a049c01a72b8ca97a0418b600965030583421d0c60132e1683b60e16aa4f2db94ac10b96438041966431650b05cee98a81087310805773b621a040061dcefc1a78 (cond (Nat.blt j 16) 0x45d05cf29b94ac1174064980430431069c72a794ec1001b7c06fdc1bbb56d06b85a841bed1260a2069acee41a01b34066847801b2432f06ea1099ef4ffc5d44ede9d20678c192912f06adc02dd510100b765104f172eca8659041b3d067900372a1014280dc8648042cd098032e19c1eca642906d9314ac1b8dca6a04037299010db643804e0dc6438076ffb1a81db6fe5b0719394ac1063d002a4072601be706ead4f41bbd1b02ff165777066cc3fc1c382f606a9c1aab0f6068ecea5eb44ac03b25541063e01b2306bcc19ac0f70a3065901b7706c94196c071a41ab06700feca68044b76ffb2a810feca28043fb292017a0a84c52b04032a10c10fdb8780690f14ac13e00ba8738041a736b166900b864406e5314ac1a94c52b042dcc8601edb8659041b6e067f81938068f82e90c601ec9431906df72528100ca42104f884b83c418e000ec845055af10f94ac1b7dc43a04006cd419204680cec04b8efdda04b47a803b2e941011981b2906cb41a220bd2e606bc41aef7227204fc1b8063f01a721b900eca5305bbd7d418bf0dca8380545f2520068f81bb600ea651040361d1013264340a9eca650904c8900648c032e5d412790db743804a0a7eda742905000dca7606e7729e8113d0fdb988076dff9ac1dbfec7a0403f99541c74e52b0418ab013b01a627a453e98a743a060e9c8681 0x1001bf147b33600a9655041d403fb2941a9eca6a051e5f9d8070b56fc1b331313a10eca98805fd81aa406b881c6806ddc19380b4943c52b041aada94e52b05cf1ce83fc2e1c42014676f1a87d53b061e990e810ab066e50c9942c13f4719320a06df6a4e81a93c52b040376066f0192e06ef5fd019b03fb6dd964112347187ba63a042d81b2012f13213474ba62a043db29884241008069ecdc402a6158106fa402a19441066d4192706fed6b41b21072f0e801d90c6011290074314041ca80d1b5bb4d903e1c86017ea4ee066981960143f03e8000ea96504da819b037ea64e53b05b9cd81f9c3dc19a3edba6590402ec3671ad070bc1bf35a506be5ae41b3e437063fd913e67b4e74e3066e45b2e32a5a8139ad81aee2f43e30e20ee1d181789190ddd19bd4c842410b8632806a1b94ec1c86e53b0592e333aa7d4ec146006a8402e5070a01bec57e06bc9ac8d801b3743006093aa54ca4100a953304b80ce41ca37f633a0b86218057dd42b92bea95fe3b06a1b8cac1fe321090402be06f955dc1aeb66d4b54b9009642504ce01b2f07081a98add0906d819ea7ba43c3b52b93b7fea950904ee0006e8caec1bfe06f895d01ae86a833606cb50981baf2df905890b486a412d7763bf17417beca950904b06d981a6d067b52d4edbb2590a4142e3b30ba62180434315af1602b21b17af164165))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x533402a5900117c768642a50b05d847cc36590e0167a1b9d96e52b0421cc860158025cc8410db97380436e50e01b93c52b045e449036e4c6011b5319420a0401a14ef06dfc021d0d811b07220a06e43ab1b206bd87a0f06bd05d5cee48681b96c52b076e794ac10db96480400a01a873717b001c39061a81a263ec068c8e3ed068c16b803ae94c100fea550419be073836eb952c106cdf6ebb16c166a0678bb6e94241301c605b7067b41bbe4a80790a04be065071cd8941b796fb061dc1a29074d0e946897d45e05d45d002a509c1edb965905380cbe486942c10db921804032a594107eb9ca32a0418bb2bd4ec1001c2c4b6741c6b5fd0076436041b703be06890c006432104fac1d2606d0710a00d5fc183bedba5390419f6001c284b2641c675f906db4187f3b6426530a04ed8a066d0183006bf1bb8ee81a2c1c882a5b14ac17737401d04081719420a050594c2810e50096412041afb001dc1c2d061b01d44b0007080ecc19f74aa36500feba506a5bb16c1066aea5bb56c106698182606ad019ce070f17b81b62071e01860067c81822177070a568019b606e9d1c41881a3e060f81930065a00194c8013e000d5325052b028069c03fb15413019a134ea96e52b044f298f94ac14a35bfb2596410feb878046a41b311819f1dbec98a0436e1c6010db843805d8ae3b252810b41c1ab3 (cond (Nat.blt j 19) 0x16a35356ad3c193d6ab070bc1bfb075a41cfb073e41a730748c1d37069c41a6f060e59f41cbe6272c1b7d301ae728032148810699803b21541270dbec87a046b1cf01bee00d7544075fb15281d7ec95a0550f24ac1fec9209040072bc1cb13e96a2073c99d0193406fc81cfa070981d600699b6dba56c100db760041abc46a6a200976570403a5d541071941c350098657041a65520074f41a3f074a41d6a075c19e59d549c1cb8071981c3c227073c4fdb8e95b0402e1510106eecadbea87a076dfa56c143e3ee12e06f8e9d314ac1dbeca7a048fc372a1a012626fc2b93b1dcfe97a069d3a4ac1fe9210904006ac10f19a81a7a070e41c290fdb768045d5c96df21528163206ed96e0aa08e04e84dc6dc8187001aad439667069dc1aa300dcb81044e8a8c372152010db7618045c1fb9c818b9bf81bb25b40a92a4843c52b048cf5fb21281131ec8f95b0407746604f20728c1a7c06ef10bd7d02d81cf20fc00db87005de5dec1a7906fa46c836190e01075dc4e761bb16c1fec52090436e1ce015206a3d8eca6a05ce3fb2a56410be001c6f4220644234f90a0072b99801bb4736073a818b206990187406ffc7a87a41c7b5f2068a01bf94e30b4062b81a62069981a6806ac019ba071a579018a0601a3c642ec2b9c6c19f6164067f01cf8681b7000a742705c86942c10b972180544fd1f8 0x48f2a1324ac1061d8187a0b7610804018c4081001e2407880010c85014ba6e857a064f81af2072e41caf27a0759113f4069a81d3706c901dae06fc018222ab6f0070e81c3807191e6c031d9101063ecf2f7064a72a54424106ed0d249b96b41b680f21c03b2a4411418630073102044c8186a1bd06ef0687da94a044bc1af506bf763b25281501c261272a4015cc193706bac03b6a441064881bae0a622b48186806bc86e6df6a52810169002990d01072e002a58cc17ba009643005c8c1bb32261b40618c0070d81ed5fc1aec2e5010a01abb1fa075adfd52adfcdae55ac192f06b8c1caa072809ac1d3500a754404f901ba206bd018e206390ba41a2e1fd069d8757e22b00a6425042944f1ed49dc299bfc29c88802e1cd01839621a04c5d082810b831080404a47ec070901d212756b256406bb9f995e47e6e329928106ccc0372dc010f50bc06b8b6faa628100ff5281ab95801cf1071f41c6d42647d0708019727e87aa568069f01a7822a1be56c12eddcfa87a04a80bddce80071f01c725686ab53d073b81c7a071a81d39069c41a6f42b627a76dc5b041ae406b801bb69bb16c112ddb716c142047706fe8196c7e27a4562069d8ba2a1b256c101a994e018fe06ad81cf506ae0b8819c2a58e803699081074dd3e40361918126717106fa039ddb83a40072e01c74071a88d41cff475)) (cond (Nat.blt j 21) 0x48c0191c8290f24ac1327b6dca4a0404148dcc578d80638c1d22073e0b8c1e90f41b610d7431804c075fd106db028c6b41a8035d91010a56e30658dabc032d48c1077807a81f590ed4ac12f0feca65904ba0032e1141b43c52b0436d0c601101b3b1acdbeca4a047f489002e991810054f87265b8065f01b301cd1a30796ba076e17b41ba81320670728831d0c6017c193906d3350659c1c31078e801d0c48126f061887f81aa6175062d81cf5073acad81b50c01e82dd0c601065176060c45dc18a5175171003073c41ce10679001d0c941075c96dc1da937c4eb6b7076cc988bac1b7f0658ccc4ae81a77001e35073bc1cbf072b01caa003210204dc0dc419b90769cde93a4197506ddc1b29064dc406784bd8ae56d5ad41823076c51903721ce012e12e86a02e206df0b8c1960064f8cb81c019e806f80b92cf65ca8100307431080404ec6fa5ac074f41ce9072e41e314c7072981ca4071f0aec19b4060d1fd81dae076b1ee9ed81d3506e81ab81bf00b74308041bf3f954329072550c6414e677f06aa7b2be56c15b00eca878041bc0074a518c1e2b35399bd16981d376fe0a00738c1cb306b901dbc301ded076981ae206af81d2f06de9aa9aa01bee06795431090419ad071071ac1b31075cc1ceab6dc95a05af9383724842412e5dc8f95b04cc2db721281069843c92b042ea18e01 (cond (Nat.blt j 22) 0x5ea81cfe078d018ba634075941bae066f81a7466306ec81bfa074b01d2a074a14f418bc3796ec72e067b018a0edba519046906c01bf74f406ab48b8ee49e53d869ffb14ca410db9748045cce8802590c81849632a04856e3e332d08743080419e0436510a050e48428107183fb144241b92c51b060f6e4a81001cfe5b5008432404ea212e98e81001daa078941de977b073bc18af625634076d81beb065849b8395d26a4bf4ef227072ed3a1ae43073f52e018ad3bb0089c4e80076a18c93b41bf32237b763963a1f7071ec7ec006bc9a074fc1d2f06782a1b14ec16251f67b556a63700186206df85c41b32076a45f47ec18b800c5325041df81712eb821950b057f81aee076bd6079fcd1e906ea099ee1b14ec123f3620db8218076ebf96c17af06c9d8c53b95913c58c87bc18b10d8632806e328ca81b8c932a05dc8ddb2a794ac1a96c53b048cc1be6ec9f53b0659314ec1d8ec96a040281e31074bc1cff077901a34067e819f0066f1da1d91be81e67073b01cb80643218041b69076dc1db5068e402550d415f306cb9ce01d796bc53a06be81e265e906e9169d4881b780628018acc93210907a4c8424137fa85e93b07617a4ec1066b6d854a051b01b777b70e80db72180404a6616781e2e063a551f41dcfc2d402dd9041078ac1dae7f2550ca4106dcc1b67078c01d7fb7dc95a041d2b 0x41bfb765078a0ce41a2300ca6510547380dba838041b77427650a04c9d94281241aaf32d0690da743804260c8201068da7ec5b0402a0c84106bfc1869061ac196b0dba31804260c420131a420a0406e500dba74041bf82fa6e8d9ecb7a055c003b1954106ec00076f9fac1d6106394365d0e011836e60e0106fccbfdb8c6ec6fc5b045e41baa03b6e9da411e926937806bc9cb85dc1bf200db98005c941bef0bad9eca7a040077e82b419b130f008432505cb01def077cd9d01da50768c1bf26a376e7702381ab067e1906fb802ea1c811e506bec036e9c01063c98067f018b65b100da742041841c3d00db746047901a20063801cf23ee6419ea16a588424137d43b962a06d3298a81072c403795165d8001e7506ec5efd9ac00a2070b802e1d1411fc068841b290087432059a019725e42f6079c9db8006edc187f077c0a27106df50b49078902a610e015ef2ef074a95f81da906ca1bf019aa065c002ea108146500a8423043dbae65b048d01ba55ed01b89a981a6873606be1bf96f81abc00a74320418250dba43804006ebc1de4061dc032e954106dd109018660798018e43f20766f6076e418a4984b52b058f41bbb06edd9b019f517400a7653046b819e6071c801d0c8c157a22c83ba62a041c2628da018aa1ae3670b96218042e5cc60108431080658a942c1317620a040076e41df8))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1077b81972069f85b76fb2a6810f9079a01a657c032e99c100cb657041c3d0874328041e69069a8196806bd01d2e078f40365d08100da971041cec559f5f40369c8601009872004d7b82f306be836ea120157653206ff4a06c66706ba63b52b043661020100d9842061298c281072fdda763b29e810a3fec6309041c2ba74c63b0418ba0dba7480406611e6298ca81061f406f6064e19bc361c8601401e360618c1db9064f439418c1c6f536b97c52b041c262657a006bb15a54941bf078210c8201781af14c8424152e5f14ec100029940c106eed37a5d7eba6a05ce3fae942410feb9880407c1e606eb06eb41ebf00ba7550418fc00ba65505dfc1c6307352a777071844b0032995412c365d52010d97218072e5d4e4163e63fcb96509072994c241849653a053ccd07bf8c85d82c197ba53a04365cca0101af81f67726069fec650904183fb194e416350b20765318053b02e9c860100ca513040294c541984a53b04210c86015ff2aaa7c632a07b1bd4ec1003ac19ef06a06d07bac1d6d141a5f5eb077d0182100a9845041826158b81d76064b8af018fa3b1067a07d027fc070b1d81fb83d56001c210e9067b41a01ac1d6b067757a58b41df27ff075d418f958ec01f200b6077d019f500ba822041ee800985440402a615412b806088029d940107cc01eee07ba4183b1ec074fcc9019ff (cond (Nat.blt j 25) 0x16f8a965309056b81fb90e7b7ca53a0439c36dcca010bb001cea77a07aec18e8078f819e23c1c50b41830073d018281c1d64076881d81d62d7eca6a040365d10107888026109c1066f41e293ee0608430658ccb83941da36f01aedb7ec6b04a0bb5e75eb5a75ec0e00e16bf36a0a024077507ad818e3078e419bd00b9742041d3e32b0e207683fb294241ecafe5b041b620a4071f82f26294ca816ea6640bc2ab063adae8d9599e5e98ca81b7ca32a07a9bd4ec11a5db7ea6b0406290ba76c07ab418ba078c019b407abc1ab006b814066c81e22078801dfc47400c87440403a1d10106a981aa4346b428c1884e8280a33b070d81b620fdba88043816f95e802108081071902c82cdac4cf01c4366082017e97e798dba4a076dbd4ec1dc6f53b0419660dba2180692d8ca8107ebc0075bc02e9d9417f60a300db982041cb7001cae3f17f07ba7f400dc98004bd01cb7072d5fadecffa994241ea6fe5b05ad01c67275d97e52b040072a41eac739065ecd0c5f0fb1fadfbd4a95fc037259c1073f01c227e86b1667001df1737062941dfb079e81a7b06aacf5787ed3280708c36ea0a0159abc02a10841063e436e9060115de01b3a063d0029d04811905d94281098410804018366106010ba84a721a048b418ee580071841c3f00dc655042bdeb1dd03b661201001c7a07872a079ac1878 0x75d394ac112993a721a05ca84b1cf6e75d0e814630b93108042ea0c601318420a040679074981b28074b81ee7075d81fe67bc06cb81d2a064a819fe06cc1d942e61060100b9844045cc021d048173535cc82a1ba0021c84810b94108041867060ec18350b98218041b305e527ceda6539042a97ac372a52015f95e9070b98a57941cae07382529c86815a46a6b87c53b0769f94ac1064be6318ca816f972f2efb4da73a069cf14ac1001fb77ad063ec1cf706be5cd8599ca41d6707d801cff06bfc1cfb067bc1c6f07be81fa1101c7b060cc1831076c42c1691af01d6f06e8dc9c31220628c1dff57e36407206095ffdff57c01dad45cae1f194e8172b1c3b007ab067b41cfd06bf41cf9eda650904182e6b907df96841ba0724060c02b41d6c0bc07ed018f8073d01af6733163726075901c6c071d03b9fd830e85bb07f98193816d361ce810e9728001d6207cec1d287a8071a81ef5076d0183a521579071b0037259410769cb5b807f8c19356700d8732805c943980073d5e9418f30679da07c438060ec35eb075a418354ea6b46fe071cc3a41dabdb8ec6b040073cde8c1ee4063c41e67067ad807a436060e41cfd060c50075b45cc1dab07f075acb301e2d0f1071941ef0076bc1f77067a4d078d4fe8182d3c196f2839f6e7b1ac1341da40db7548046e25968c2c1feca30906dd728ec1)) (cond (Nat.blt j 27) 0x418ac1ee07c94dec2ac1de807fc82e5d5201062bd5841b6d078a41de1637068d598f2dfb1ac166c248ec6530904381dd59a7b25d4e4156801fe41cbb1394a0075cc1a3b0a0d419a777a1c277276206212306401ad5fe019a677907347f075c81b6c62207ce4196607af01a6006da01e2412a073911c1d2e98e810629c18a1062941de1631072ec666797ca53a042ed59199007f50658c1a3b07aad3f4286416376e181c51f01d6f06008283113f16073e0c3fc06b10a18d1edf075b9fd01b685fe065881ea646b07aa93f01f3507ae01a3c06d901e206250a462206290187e062898b81be40a132e067881dbe56266466266701ac1fcc1cb513306d9d7f41f34065841eb7068ec1b63077fcf9c182b56e0629418a3062854dd8b42802e5cca01076f325f94ec166153f0a463f01ab5da5fc0193e068d81ea2467061e01ea40a0fc4f81ffa07cc41eb4068e01b60077f17fc18e8064c0032d94c1062943260860174b652a041d67076dc187bb7c652a04c9888e5f194a8107f53963963e5fc84c653a044d5cccef83d01f406a60a1c81ff37e9064dc1ead06cec1d3707cb01b2d06cf41d3b074cc1ef406cd4e068bc2838079fd44f1063e41927061e4186d0619c037195c106d89f517f81c64073b8372a4e015fc76013e12d5f8073cc0314c5412e56b9623b8da74a0769b94ec100eda750530ed (cond (Nat.blt j 28) 0x106ebd2b5996d3728e817ad84a321a0728f94ac1761074f818b0668001da1060c4197f07bd41cf3078f45fc4b0d1a6660064a52f41ea30639c1a6b077ecb1712018e1077d59ddd08286d642d8fa02dc3d8394007680c1a54bc63f1c18e0077d01a680a0e81830065f81ef4069a81dfa06507a881e3c66109d2673e70e46a3001d7f2c1927063958f86062fc1df36756c182f07dc0197d07bcc1a77076a418bd1ff0a08d31a44bb069a41df9063841ea10a0e437194a0106ff01f7b078e860748840e2db9ea6b042b41e2fb75c63b042c1e9806e807db0197907bbc1a7306dec3c1e999e4f89e955e55bd200182a073b0416a065e01a6c06fe01ffe56f6217397ab0708085d8c281066dc19b57a3074842865a63210904ff58e487a3001d776e40d8d818b917c4b31750609c1975069a41b770a2905c8286317184ba53a057dc1dea674062d95adcd5dfc1cf40eb078b06001825065cc5cc4801b790a14ac182861345c05bd9999ac1de9081b61062d598c1b7f66566a06db57d806e10609050a18019b2065c85c83fc280c06de18b81a6606dd15a5cccaf5df42e0c8601073c51ec1a71078a418b50dc9838076e3a9ac166f0e600182006dd01f18a8196e069881ff463106fe98b81e260818b05655f772f07d06fd8677a01af18c002994cc17fe07cfc196c07b881a6607a4a5075e01b7262862c 0x16655b97f500dca9605b9dafc1cb1073079e4007789807d916841cec068d8187207d881f6806ae146a32610a2b81a2006ad1ad81c7277b07d981fb506ed949518c1cae073a0ad45c88ccd26806cd850dba7380418b5153e83b210e98ac1732a61b05ff00501f640a1e0186e066f01f32071d019f222e6a07ea6e27fb001f746ae06eec1e2d94ba72a0418b0285bc5c41e2e001db307af4780186b06efc3b2a520100edca304f07ce55e01f3f06abcb67a0a29419f706aadab41f3d0a1cc1bbb076dc19b70788c1dbb076ccc06ed5fc8889f95fd891ecec6fe5b07fb19464167f076510805ae88f1f9e529cca8167ada7e53b069cb146c1b4da72a040076a403b718c1062b018e00788858c006ec41dad066b41aa106ecc1c39070dc2ac1e65063d418e56a06a51620788c1e210c1eb11371b4077e4692d361ca81062a800602a03f4feca5390418ec6af068c9685c07fbc1df600183b066a41a7d06ebc282f2c1f3a076b41cd9e81f66665159b1e070d59a41e61078fc18ed46e063a418eb070adf63276a0fb8728055881c307b342e3fa9a8107bbdecc18ab6af068cd9f321fa96c167f01bd0183707de81bab1c1bd9841b790669419a70a09c1b7b57200a9857051804c41da006e881f356bd076a01df0069e01f770a1c81ab07819e41a17b53751a07b406a981f2d325ce8106da589818e7))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x1782881ce27eb141fb607f94607ec82825070d01e30070881e7c2c1a7e7c1ee0072c0406582a510a041882e6082013d706ef93074c00062fc1901a330a2cc19e56c1fd7b9c07ecc1c33681d9ad41d6f0a5ac1cbf7e8fec6219041e2807f86e5318ac112794a651a05acc1fb807dd81e2e07f9ee1318ac10feb84806e3b29e8107094186207ea41ffc070ac1e2706fe41e73b4da82a041a7406be9bf01eb6072981cee006510307fb184241a72c61b041d369f996c194a751a06529d4a81517630a0401d440c106dc81da60dc7548065298ca81076c050f9a82c71b043b2a120184a753a041b29060e1ab5ac456a7001bfc077e01ce04d0e0842810b94308041b246af060d5ab9aa84e369798ec1001f76079802839069f01df806298b067e8287a066b0361d52010655b400fec65041ae66e867b07acbfb29da4124329d52016b7b4ca72a04029d44c106599ca994681087510807f994424100187c06af81881f6c5ab1c1e36077b920a0bc1fa72bf069c8192e064b3fb294641b4c982a0402e1c901982a51b042e084201001876701f665a507db01abc61a9c28b2068901c7677f07ee41bba0c192c467072c8196e073b051761f90639160e98438043c066e9060880061d1a07d9168c1f6a06ae966a50a2c01a220a1f819e206f981be87fd6b56ba22d16c078e1fc0add0ac1821064981924 (cond (Nat.blt j 31) 0x1526310a04062a07fac1fef063ec2801a6f0a3bc1a210770bb069ac28eb0a0f81c3f6360a4841c6d079a41c3b071bc1ce9074c41f296fa07a070ac1e45a01a81bf9441a7b0b7342608420124873b6c7c80214808107acca06ad4188192a0b186c106ee81b43b1d520106d06dd403fb1d410628ff9cc86416fbda5e73b05bc0007f9c2836070dc1d29071841c3f07acc1e3d06ca4b841a751f36ef06906dc5be418a00018f20770699828e6067e01b82c988450ac07ba81fe4073c9fed506ac01fe6074a0187b0098432045070f50cc1e3b06c9cafc1baf2b2077d41bf3527610a0400a2dc18ef0740698c28e3067d41ac2bd7f8029944810a807b981fe0073b9fdd106ab01d240c18770984308041c3906bf41e3706eacaec1df12ae20ab405fb063b01c41a600a38019f20680ac072e81fe0071801efa06b06ff04e5b06fabfb18c6410a0b81c2f074842070dc1afb078d41a6d2b96e71eb06106da5bc418780018ea068e0a8c1a3a0a2e8282d070b989428f00098524041fbd070f41ef70a2f41a01bf913606e07b9c1cb7601be7074e5c5f8067068f419ef0650a906607ee41ee3070ec1e37073fdca84c07841ea306a97b6944241181850e144281437610a06616986c1eda6109040070d41e31073e41b3f6ea061c1b95ba5d1730018e2070d9d079067068d81e2c070b8186b5f10a2d819e8 0x16700be0a3edcdc1df12ff26100fec63041df25ec07fe81d2e075d818ed33a063ac3081a340af0b6070f9d981d9cf01ae200a07e0a0cc3072b41eff06dd4193f0e406acc2933069942ec3fd9b82f028f9735077bcbf41d3f061a02881aad0a08c99c19a3609889901f210048c873a1c00a4c4193d0e20698dcd0807c071e40299458166b06ac01f3a06ab0292c0a1fc1ca06771270a4f01cb00a1f418e577d7a20a18c1c7223407c80b160009752304b317a5cd818e80a5dcd0b9832804d98a653a04df65321907b2bd96c10019360bb068f01aaa70293e0818bf0d790007a9419350ba06aa42929068ec2c43d59901a03bdb068a41d35060f81e0282906a8c1ff90728c1ca107bd41e7f06dad784c8c2ec8f41979388e08e81ef7002824060e418e16630a4a019340b9068e9cac1aa807cc81ca80a1d5dd5de8283b07be09071c01c6a22cedba61907b6e98e411360b8975a61b065d698ec1328751a05ca836e0ca010a5aae3294e8100192c0b1068c920a4d021d48201069fc28ff0a70eb63a783941f23074ac183406e0a807fedc881a7907fbc1c7d079e4282707b942981c828be06b9ed35d4a81072b4c652a0418a7062a74c62b041db80ab068d01d69d7186c1a75c31b040369d001177078a41eeda73c62b0456ff0087534054c9842c10873208040a75c63b075d7b0ec1075b3fb0c4241)) (cond (Nat.blt j 33) 0x107cf41ceb7be602a260a5c41fab073c44d03ec3f01f792cc073bc036a508107ce81ce20a4d002a611c100ba840041f3efeca639053069fc4381841f33060b4d983a041a818f701176f065dc1e39481ca10fc06bac296b069f43cc4dddb81f75073a41ee576d0e60a7881eb907adc1ca30e40ba079b49f41b2377041ee1ef41f3b30287307cc42f820bf0797722c18f64b61e90740019760fb06ba9eddef01f3a2c1f300a4a41ae60a59828b9072e9ac4297c0b985280661698ec13c29fd069e81f700a2d7fb29824175d46982c115db5d4e982c1062218530a04325d46011ba0728c1b397600082429aa6532109041836063b000a1cc70a580196c0f1069c9d8c1f6a0738028ad072a01ca2264edba609045bd5975a60b041b32218750a04db8007ae019680ed06af0293c069b83904a1cf829b30ab0c1eac078a81c720b7068f01ea807aa81ab60a0b01cb6072d01f2807ac81b7e5f4326489c019ac06126b26d07ca800659c1e29081c710ec069b41abb2b55f507ac418f0072cc0065983ac1aba0a4e81a6c0e21260a2a41caa07598283a0a0e19d4186f0e30a906c9112c294a072d01f260a4801b7c73c077d8c90998c9c606f900250c8415ee079072ad0e88428143a610a041f750ae93dba2a041c22001eb10658428a407294c0a00a0d45072bc1f2106ddc3981ab50a4d41a670bd121 (cond (Nat.blt j 34) 0x4b89ee81aae0029f5066e44f81b2d0a6b41abf135179136201e803f194c160188286000e9844045067d428651fe0748c1f21071072079e41fe536037594ba53a0512f606a0ba7328069f194e81001f23066cc1b230a68c28f6073ddbb829b90a69c4e01ab97aa06c9d37428611fa073fc1efd073bc60a0f4d0a0fc4bc5cc4c01b41b8286d07ebc292207f844c5b0616af13214c067dc400fe653041f0dc01bea07dd81b7a3b71cae080630627ad0a7ba53294e810a530290d0019b00a3fc4d41fac6002a18cc10a68c1fbd12d12e741aff0a5fc28f2073cdba829b506ad5e981b233d90a0f47d81cfb07be41ceb0db8528041a44a85b8286807bb8193836a07dc8544bcdea6e3194a8174ec9e218630a06e1718ec12b10019aa0a3b41cee12f06bf8286406507ba8193436607db8297e06ac04985a849c03f995c107ad428f807e95700a860304848283200d9844041fb5125067a5df828351ee073cc1ef10738c1841af70a5ddb895c5ee1e80187a0943218041b20321860b04c86982c10773acb8c653a04ea0b9c8619428101b702a2a066844981aa706bd41f7d06bc429710a3901ce56bc0a69c1cf3073d428e207ebc29750a4ec613807d841f3f0ff24f073bc1ce712040d7e238507b8662994a811eb45841777b0b97518040194c941072d01981f380651c1c018fd00197d12206bc42937 0x107623507707b0019e90a4b01d3d31fcc1d2b0a30a40a6f45b81aef7e006cf428a307f941d2d0a4e04065cc1b0e95fe42c41fad07a9c1d27062060a01870074dc2c20e994a81064b4ca83a0419660090a00a10a6e819e616b06bb1ef41c2807aa01f2807ca87074901825061b41d340c2b819640ad06594021cc8013250070a6e019e416906ba9eec1fc1f26141d22061ac1f280a6c03fb152010a8b81fb9fe621090714f98ac10a7f41b6f0c1b350a1ec1eceec2922075065814801c310741ad06a9c1cf57f67b27fd074a400c19e016506cd0287a07e91fe81bf806aa00066fc2922074cc27e9074841ea107a073a45901b330a1e41fed073bdfbc19697bf07c85f9c0078079066f858c1b320a6c81ae413a17e0a1e02921074881ea007fb04ede0680a1b028680a1988958201d2a068f81f283019fc0c1efe58196807ba8af8d9c2061062c5edc1b3c64bf8a2cc8819370649cc94ca800a6c419bd16206cc5d0670a1ac8901d2907c9c1feb0a4801d210a1dc1e0207bf419672bd3667bc0a19472c19fb0a19d7068f41ae313917d076adfb9ee0c882fc307ac4c906d40066f05841b3070198286418a067e8286a223074a01f260a1996068f029b006b884e05f01f41dc1daa07fa8506bf8336511eededc2f81eb0073a06d29f194a813220019ba079f01d41ce413f06cb828740a3f41cfe2ba)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x10a8e01ce206982a1b14ac1633065af2a54c241063e50d50e0075c06106a77907dcc1a2e0aaf828b10a2afb254424107db81a3e772062bc07418f0068062e9b9d1891ac1a6d066dedf2a1281061e428f207798a102a3207da81f6c0a6ec2874774070b818bb0c18be0a9b9fa831d4ca0106bcc00658818f9065e819af016064063063b018028a5072dc1da7068cdf958bc1de9069ac1fff063a018f901671543d181f6c0689c2ab500532070419610669c31d4c201064ec2077f0192e064d80060063a018f3067881cb106ffc1f637e3dc7f95b04045019b5de063981f6706889f07c9c1e7d0087533042a62077e0193c0aa9c18f0066fc1cb8072b01bfcf93210905efea17e4ec14e900268187f0021c18230030a4e000d7076a000d6076ac02c1f7800c07de40401e6a01107dec0401fe200f0a194038292900e06c840341db800c076e402c1dba00a076ec0241dbc008077bc01c1e3200607b840142975067fc010297e0030a5fc00819250019ec0a780292d17107fa81b6006bc9f8c29cf385ac47e700a753304207cb41cf707cbcc07b841d290bc060a87bc19b7074e41b27073fc182c0a1e5ef19a01d33076edef81be30019ea16f06bc027e50a6f8c1690a4b41d3e35fd01d2c0a57e106cf828a407f981b3a0a6e81d2e7250a7c0197406b3a67fa07eb81db607aa01d2807a060a41d38 (cond (Nat.blt j 37) 0x4193e66b4767e16b66b84786bb701f3f06fd41ab0a4c932a0400a30750ab073064d02b01e0b0aacd4063f92981aa24af7bb077fc293b31ef02e1d0601064b5df81cba06de81e3407098292c0b84328042a757bdeca7659051c5fc99d01dee0660a1901e2806d9018bb7bd7f307ce1e8213298e8184ca72a05ef01f7e7a05ab065941a29066841bec63687ca32a04282b0659c19f0066dc1ce55ffb4d963a06d3258e815ad06afdd25886817bc00284288a7211c292d064fc2923067e4300a8744041b70078a82a6c7b44697ea078f1e06cf000730720690796ff14292b063e03fb2da01479069d41fa80698c1cf2065d81cb40a9a96b6ca95a05fdc1f257214ea42c1001cc1b81d41ec1f01ad1d829317ab0abc018fe064b41b7f06da41a370a99da894073c41cef07de41d31069bc2ab8065d81cffec95309059841e3a065e81e367e44f04635e47ae6a30a0d906a8964c52b059848001c01881e01ac1a01dc1e51cc1a6f0a4b91f1ea02aed00a9846042ea102010a3e9bfc28a84028b67e0061c93b01e20069941a66382a6243f068913ac1cec073a99fc18bd67e67d074b0021900810a48c29216a307dccaa7c864a05aa41de007f82df721281144073dc1e335bdb8dc96a04282eec96409040072d01a7406fc01a720019c1c1dff25394ec1c84e53b05a95dd81a6701f066741b519c2922 0x50a92e800ba0bd078e003298d01070dc1faf066c00298c0c1067a8ad028a83f797a532a0400ba0eb141a20066c0db13c4ac9c86542c1963a50b0436e5ca01068898ac00ba0b20e60b80e70b66a7424067fc1d2a4210ca32180494b000a6327057f58a1f8929019c00af0b30b70e40b50a5dd0842b346a40a3fc287d00b972204cfc1c3c2bc67800974210419bf7bf6f7066936eb94ec174ba32a0419a53fa067d41d23632a50b0612e58e815f66210600db94180421d04201419320a04010c40815ec931a50b057b000a70a9065902f02ec1ff70b80ae0ba2c032ea1c10a0d8283006381fb82a2706e981b3e06e801ba24347a9060e5ead28d6f5cc81e78ecb953904025d0c410a1b8182267674b963a061d294ec106087b2e50e4132e00b9640041cf40a5901fac0a1b9d2d8ca81066b41972cb6e53b04007fb42c02c42c81e354ac0dbbdcf5cf01832078c420a9f51e9fed9bc1bc286d0a5857dc1c316760029028c1e82c4193906a9c1fba069d428f206e801b7e07ed01fb60a0c01921060dc1926064a01967060d0192d001e42c019384aa06a992cc19223c2ab7082a240a3c428bd06dfc19c1fb306c060a5ef400a60a10aa07c07e0af10e72e4a90a5912c9ef82a7a0a8f81cf27c1d24074881c2e06a882aeb0a4e81ab0066a41a393a90678c1d34b94c53b041d2f0a8bdff028ff)) (cond (Nat.blt j 39) 0x470a2ec28a11003b714c106fa979c28a8069b58c81a69075dad3618e81069f8012e12513312f07ab828ea53607807de13b54a41db40699c1a7d06cd01cb206c882a41eba749321a0428736bf06abed36a4e81004b049c3fc4ac1d4032a58c16a95326ab66b060fd3a41cae52506cc01db00698c00a1a43f43fc3ec3e84b43f849ca0a6bc02610841282a7f2de902abc071b829e2075901cb2e54ca416f23b657b0ec10adccaec1a2aec3210905abaa530cac1a96c32b042971849621a059d82e1042016740028600f20f41230f10fe12412500dba55042a7600db951042b77cb9510905de42ab10718c29b7074e4d5250abb41d770677327f5066fc2a6e075d41db70acf819fc2029e90a1b59f56d2df659281b86ec5b041f6767707fdd8a446e6ed95309059a0abc19fe669b8ea94a05a881dbb079e5cc1a94296366b003e03a41c7c076801afe066ec1a31d96e53b041d7d003dc3c83a83ec60ab99fb81d6e0acdc19f50600aaa81c3c0a6c01d320a1c2e3259281674075bdca99d98d9988036e1c8167607cf9afc286c076e1fd01c784e50a5d98f802a50941d8ea94a0400e80bd0e50f50f60f16c2a6006de41bbb079e41e7746f5f80a294283342f6b26a563363263e7ad66d07cedaf01c7106007fb429a53c19b20db74180470c183e079c18dc28ac067b93893ac1832068a698f14ac1 (cond (Nat.blt j 40) 0x10ba3218042b610779c2e9d8a0107bf028b6eda765904ec4029cc9c10e974ba53a0429fd4a8338676069b0406007d9c18bb005c05b57f36fb2a28106895bc80139136067dc4ec4fc2aed103acc9c1a2307ad018b912c062e8286687ca62a042b19dc18670ec0680a4941a41da91000a2a04d019f516916c13713913d0785700ace02c9f901a429ee060073a819fb2c18b66f107ac818b707ff1bbc2864068881a2b06dd01cb22050a3c828b80abac4068b81ab706db81a7eb4d973a0418b7073ac1dab0aa0a40e20e8061959d43a819829230670769d05cc8281003941a2c1270f70a7d400a2904e85a1f8018b207fe018205370740a2f82b340abe01caa0a7f81dbe5f40db8648041c14e028bbb8ca92a054cc013312d0a2845944d85842ac46ea6e87bd062bc1ff507aad90738c18829e70aee82ab8065077e41c55a45069814b401d884013280a3a8183e0790ab8d4881a7900a6325041aae062bc00a1f84fc4d458c4e84f9607381f0a7913c428640aad41b95982a01ebe5429a80a5f028fa6bd381b310db8728041a3c0087420041ee86bd32407400972110428a10a4ec28e5ca9630907b6a5424100b9503072a484241061e402d48181b3da92a041a6e00b3202041aa3729321a072a4c82411c01281260a1a44d84d04c520a6dc9067901cb30615390ac842ae5071dc29eb076ac1b29 0x5bb4023aa76d95b040238073bc0235062c80236073c402336e8008d01c29008cc1cf0008c819a6008b81cfa008c01cfd008848b21eea1681007fc8b5daea1681008ac1cfa001ab2dcaf53b0401f40fe007cc4b001f00bb007bed365ca81007c2e530cac1007cd92ea0a81007c81e7e007b96ec01ed06aac01ec0f6007b17a401f506cb801f2763007c5d9801f006bd801f0326510a0401bb069f3f7299641006e41f37007806e1eb401ec76a007ac1aa4007a81b6b007b41f68007b01f6d007ac1f72007a81f73006e1cc401b4ed953290401b9063ac01b1ed953190401af0a0c001aeed932190401b3068e801ae6fc006abb6544241006bc28e5006e81b37006e43f2a6201006ddcf001b60648001a806e9401a706ea0017d06ea801a5062e401a4068bc01a306dd401a9068a001a806532080401a6065310804017700edc9104017500eda9604017362100694032a6101005c418ba005bc03b65541005cc02ea1501005c802a6144100591280017a00b865304016c16617617917a0a557d0bf0af881ae406dec2ba1076f41cf9073dc1b69062a83c01aab07c8c1f21076e428bb06bdca0a3fc2af806a0f6068b8307efc23f36fe07bd5c9c2931069005885ac5e45d45945e02be1076f01cf606aa81db80a457c06b8c2f81b7a073e018a906da01f222428fe0f5d96ec5b04c0adfc02e94d01))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x448848018790ee5029e54524c1f7b062e828ed006c82c7218197a07be82ce306e842c36077a02b3c07af829fc1ae076a04b8a06da000c8414113a6a90b50a18418819b272f06e8c297dfe5320905ca06a41dea065f83658860196ca32a040129141b631ad0a9486d84d82c310778c2b3707ae5a942c6d1e70ac8c61c3b03ac3a43f418241320b40a7b5d0ae80407bd48fc9803b41b7f294c241953a50b041dfb7118c297706de86b84dc00adf42b2e0aca84fc1da217f6c19ab1a30a5d800b1a478c50abfc036e11010839c3983e0292c7ff12d068079882bc29e823a602b2822a002afd1a71230a3304c04802c2b076f42b310b19c1eed1e116e7be6720ad5765028029e72320a606ff818828e37e7071e82842e9906011760a4002c29076ec2b2f12e07a84036d91011a41200a0243f429ee0b1901eee1be062a4196c075e81e7c0fe07bb01f3e4f20b2d43881b737bb66f57307bf01b7622f3428c2843cc3c4186a0bf1429b60db8708076faa5281db6ec5b041f690a2ec18a8001d6e67697f8ec10a2ec183e071cb69b8cac1b8da64a04007bc81d01b6b06aac2af20b2b402dd094106cb4026e627009b58d4026d7b6009b01aea008ffb2be62c100981f94023fdaec98a040265071b4006bb419af008cde80023f22f0ec00981cfc0261b76ec5b04023dd86e95b04023bb86dc5b04023b (cond (Nat.blt j 43) 0x43fadd201b4d953a0458429bcb63d52b0402e98d8116c101c6500962130468c6946c002a4c9c100d0afc82ca907cbc88c1c60062bc1a220a407e0a49418351eb0a6d6d3698e81da6e52b0401e66be067ac30b4941cbcca95319041e39007907842a2c1780b2902c68077e82b6e07cb85c829f6202a740abd02a2e1fe083ec1d83c5a9419700a3f8187f07aa82fc1cbb070f49801cb66a92818786ad6b26b0002fc78c7802a2b0b28c2c67077e42b6d07cb45c41c641c2a736bb0764328042a2c1fc07ad84072d02cbe5b1061da1ae94e816ae6a86affec950905ab02ec1cb76a96a5001c600c2a6f0b18c1df50ada47e7fb254e412690bd101c9ab028f823a006f42c7d0b1841df30ad9c1f271661390b90622c50accc036e10010a8f836a7596ac5a8182e0b507ac082670700bb0d86218040202a341361631ba0a8902c7a0b0f81df00ad901f241f40f912a13f1680790a4f8286a065981b7006eb02d4186e67f0a66a20070abec6e44d42d5e1620a88c2c790b0f41def0ad8c1f236bd076bc1eb100db845042b2a1b5060a8036191010a7fc1ac30f60a4ec286706db41ba9b4ca32a041cae077c001ef0a3bda81fd7fb14c24107d982cc01b312f0af602c37077a42b3d13c07abc4b02c7307bf47b502c7062e0197b07aac4b41efb07db42ce406e8820f27ea67e5a207cac1ba525c0b20b0 0x116600a9325045981bf4079e83c2a1764ec14b600b85220402e149810a9dd0e1da51e7b614c641d85ec3b06a0b0c6c11753f000216d0070a3c801c19f80060aee00142bbb0040aef000c2bbd0020aef8013d1683c3b83a43a058dbc81ba90ae8c1f7531cf43ca85329041a730b4fdbd003439c399bc01ba70b76418042b360a7f03ac973a0e11610a7a02dd04201069a4584385efc2a791391640a7e42d680acec4dc2ec2a63072e42b7f0bd0a99dbdc4fc2cbd0acfc2b2106fac1c29070f9d20c8681b4d853a06d36a0e81a83c92b0763b25681ec921090400c40be0bd6e706df82b7806989bc02a6c0e31380acb829f00abe82c6123213213d0a3061bffb2a4241730069941ba22aa7b42700a9c41be30b1a82cf32a80020bb6e50acb029ee0e123013013b1340ba061b41a6e06e841cf6008bc2cb50b1e41e2b0adfc1f3f1f50a8fd9084d04cc1d69062a0186c2a71a307d0add42a3506dec2be8071a80602aa40b1e01e2a0adf82cb407ce88b81c753c25c9fc28a80a10f30a8d01c6b0af068b0293027000e071d170aa8c2c77078a47cdbad20adf48b41e650739440ef5e20629c1ceb07081b803073a82b2b00ca933041e2e6be068a81fc2a320120a5dc1f81a290a8c4007988b22a7e60a0a140ac802bf91f06e8070bc1ce606fd81e6413006d9c3f03ec5d82a260aeb02a6a0a8f02a30)) (cond (Nat.blt j 45) 0x11a006fd02b76001d41cc1c01d01bc2d3707efd80aaa4685dbc1c3c073906dc6882aad0aadc2af112106bb44dc1aaf1320a6ccbcc2b2717f23c2818f94bd1b5001c41d01c81bc1b82b780b4d81fbe5c2af00aaa0681db81c3b1660b0c81bed0a80738c1ef20b3a46d86842aac12006bb04e41fbc070fc5bc1ee817c065c7fb254641ec9fe5b04798b99cca546c106fbc1b6b0b1e81cb4072801aaa0763208055bcca544281b4da62a051a5c9a98b146c1932a51b06dfb29a8187ca93a041862001841881901a418c2d31241fa31790095323044d44c04bc2cb3128126073edd882ab20aab81cb7070bc7070c04841d24182ae40b2f5822c47307c801c41a6bfec9329041ab7a86c93b046a4282e073effb244241a82c91b0407018db74307df44a9cf41cb2c953219044981bb412a06ab84bc1821060901bef062ec07da6c2d291aa142abd101fab07db41fb5070bc2d250b48d207aac4a4dd81aad0f00608003fb2541736fe932090407981651a012b16c0ea0e71e506ad87981db4060d805d865d0b5f02cb207aec1ef5305fc4a85a82cff063e8036a54410a9d138c5bc4b3b6a54e4117b1a6fec321905082d36a4a8116412ea92c31b042ae600db944042e484201749210a0402e54901068f3b6e54e4113f0a99c040d48c0b29c1eea0b3ead3614a810b5c01f7b07cf41fa506ffc2cf5 (cond (Nat.blt j 46) 0x40083841f640020ad84028e082f930bc1730629849c6a00082f45c0011a2edb2a1681004541cb40032270030ac9001111f50040b417a005301b280050ba074a401c7b80202b680090b006c8c02431e80081ae0090aef80242beb0080b1800202c06a00205e401c5e80187cc0147cc01088c00c8900082d70002061002942982a028828c2bac1a30b5a84d02de507fc01ff206c801c731ea06b16a1b50b1982b240aba82abc0ab806d1e881c21073dc2f100af88816513f0a6f018f606e885b7da96a04312e178774b4d962a0479c1c290a68000a20a30a00a507f0aea42d6707fbc1a02b211e71b20aaf4d0aefc2ab91b177f073d06802c6306ff82e4513c063cc1b7fda9e53b041b01aac0c7946bc2b32070749320a0491a573b002881f42802ba60b5901fec0650aad86b82afe1752818a407395df01cf112e06be85906a0297c241ae5001fc1f02841ec2ba50b58c1feb0640aad46b42afd1742418a307391dec1c68073c01eff1e31ae0aae44b41af907fa41ef50b2e81cb000b76340402dd888100963230480b732080402e589812ef06417e06713147773406afea4b146c187ca63a046ec5f800790770740730adf42d3b07f8dc0aab4695dcc1c60073a02af512506bc44ec1eed187985072a032603b2a4c86414e01b8001d41dc2d3907f85a0aaac68ddc41ce61b91a40aabfb6a54641 0x400830e60ad003497070b4010d17a00428cda5e93b0400de0e24f2))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v598 : CC8.value h 598 = h 2 5 6 := CC8.value_turn h 2 5 6
    have v602 : CC8.value h 602 = h 2 5 10 := CC8.value_turn h 2 5 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 1 2 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 13 14 15 <;> cases h 1 2 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293, v598]
      cases h 1 2 5 <;> cases h 2 5 6 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v293]
      cases h 1 2 5 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v602]
      cases h 2 5 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
