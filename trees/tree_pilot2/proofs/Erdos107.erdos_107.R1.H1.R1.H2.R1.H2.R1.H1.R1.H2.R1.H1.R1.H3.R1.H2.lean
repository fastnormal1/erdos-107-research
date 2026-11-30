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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,true)],[(292,true)],[(293,false),(598,false)],[(293,false)],[(602,true)],[(3021,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1005842d084201004fc25084201004f421084201004ec1d084201004e41908420100e00fedc40403003fb6d8100a00fedb404006500fdcb104006300edcb504006100edcb1040000006f0403fb698101c00dcba5040680372e8c1001d8036ea501001d0036ea401001c8032ea501001c002ea6181001b802ea6101001b002ea5d81001a802ea5d0101d00b98710406c02a61d4101900a98730405c02a61c410000002fc100dcb670407402ea598100d00b98650402c02a6194100900a98630401c02a6184100700a97650405002e1d841012100261d941010000001f040261d8c100a00ba9560402002ea550100900876550401c021d94c100000017c100ba942040000000f04021d91410019802e950810019002e950010018802a550c100e00b65440403002d9500100a0096540040200219500100600765440401001d9508100000013c100765400406802a5498101800a95230405802a5484101400a852304048029d48c101000a652304006000e5425040780355094101c280295094101a0095425040180294c9c100400a532504000000af040294c8010110054321040440150c50101900b52130405c025484c101500752110404c019484c100e00842120403001d0848100a34015084810082c01508401009005321204010010c84c10000001fc10043211040000009f04014840c1 0x47b43f6ea601007ac3f2ea601005b83fb72201005b03fb6e201005a83fb6a201005a03fb66201007843eea6201006fc3aea6201006f436ea6201006ec32ea6201004f83fb71e01004f03fb6de01004e83fb69e01006cc36ea5e01004d83fb61e01004d03fb71a01004c83fb6da01004c03fb5da01006a42ea61601004b03fb71201004a83fb6d201004a03fb65201006843aea5201005fc32ea5201004883fb61201005ec2ea61201003f83fb5d201005dc2ea5d201005d42ea59201005cc2ea55201006a43f9952010069c36d952010069432d952010068c3a9952010068436995201005fc32995201005f42e995201005ec2e595201005e432195201005dc2e195201005d435d95201005cc31d95201005c42dd95201005bc29d95201004d432ea4e01004cc2ea60e01004c42ea58e01004bc2ea54e01004b42ea50e01005d42e950e01004a42ea5ca010049c2ea58a01005e03fa94a01005d83b294a01005d03ae94a01005c832e94a01003f42ea54a01003ec2ea4ca01003e42ea486010069432d086010068c365086010068432508601005fc2e508601005f43e108601005ec36108601005e432108601005dc2e108601005d426108601005cc35d08601005c431d08601005bc2dd08601005b421d08601005ac31908601005a42d9086010059c1d908601004a82e9482010058c31084201) (cond (Nat.blt j 3) 0x40320da876590402fe2f0e9876590402fc2eed9876590402fa2ecb9876590402f82ead9876490402f62e8a9876490402b3edcba390402b1edcb6390402afdcba6390402ee2e0a9876390402abedcb5390402a9dcba5390402baa9875390402b5a9865390402e42b698765390402a1dcb74390402e02b298764390402be2b0a9876290402bc2ae98764290402ba2ac98763290402aa98743290402a59864329040273edcb619040271dcba6190402b02a2a98761904026ddcba5190402ac27e987641904032eed9541904032c27a98754190402a62789876219040332edb5219040330fe9521904032eed9521904032ca97521904032a26e9875219040328fe65219040326ed65219040324eb65219040322a9652190403202728765219040262987321904023d986321904022bedcba09040229edcb609040227dcba609040266238a987609040223edcb509040221dcba50904022fa98650904023e230987650904023c22e98764090401f9edcb3090401f7edcb1090402289875109040226987410904022498721090402befe521090402bced521090402bafb521090402b8eb521090402b6cb521090402b4f9521090402b2e9521090402b098521090402aef6521090402ace6521090402aab65210904017c0fedca804017a0fedc980401780fedb980401760feda980401ef0feba98040 (cond (Nat.blt j 4) 0x10128a1d294ac10128259294ac1011fa19294ac1011f260e94ac1011ea5ce94ac1011e21ce94ac1011da58e94ac1011d254e94ac1011ca50e94ac1011c210e94ac1011b990e94ac100ff0fba1da54ac100fb21d254ac100f9e19254ac100fa21ce54ac100f8e18e54ac100fc8f921da4cac100f8a1d24cac100f821e58ca8100efa1e54ca8100ef21e50ca8100fa1da14ca81011d1d4ad86c100eda1ca546c100ec618a546c100f80eca1da4c6c100ec21e5886810119ceba1e50868101195ce5086810118cee1da1086810119149d8c68101189486d82c101181486cc2c1010f9486c42c1010f14864c2c100dfa1e484281010e1485d82c1010d94858c2c100d97b72e9a4100d8fb72dda4100d8772e9da4100dc7b725da4100dbffae5da4100db7b6e5da4100dacce772e5da4100da7faa5da4100ddbb721da4100dd3b6e1da4100dc8cc772e1da4100dc3b6a1da4100dbbaea1da4100db0cfbb661da4100da8cf3b261da4100da0ceb7261da4100d98ce3ae61da4100d90cdb6e61da4100d88cd3aa61da4100d80ccb6a61da4100cf8cc32a61da4100befb72e964100be7b72d964100bdf72e9964100bd772e1964100bcf72dd964100c8fb65d964100c87ae5d964100bffaa5d964100cb3b61d964100cab721d964100ca3ae1d964100c9b6e1d964100c932e1d964100c8baa1d9641 0x10159a1daa56c1014da61e996c1015894d21da616c1013ff2e3552c1013f72df552c1013ef2db552c1013e72f6a5281013df2f661281013d72f65d281013cf2f61d281015e53c72f695281015df1f695281015d6df695281015cf1b695281014ff27595281014f6e3595281015b662e95281014e662d95281014de9ed952810159d3ca61e952c1015953b661a952c10158d3b65da952c1015853ea1da952c1014b662995281013d93a21da552c1012cf72fa8ec1012c772f94ec1012bf2db64ec1012b72eb54ec1012fa61ed4ec10139e16ea4e8101395d2ea4e81012e261e98ec1012da61e94ec10138a1da94ec1013812ca1da54ec1012c21d254ec1012ba1e590e81014aae3a94a81014a31fa94a810149adfa94a81011cf2eb54ac1011c72df54ac1011bf2db54ac1013f91b72f694a81013f2e3694a81013eadf694a81013e313694a81013dad3694a81013d1d3694a81011872f654a81013c25f294a81013b9d3294a81011e612ea4a81011ddd2ea4a81011d592ea4a81011cdceea4a810139262e94a810138a5ee94a81013825ae94a81012fa1ae94a81012f1dae94a81012ea52e94a81012e212e94a81012d9d2e94a81012d192e94a81012ca0ee94a81012c1cee94a81012b90ee94a81012b10ba61e94ac1012a90a661a94ac1012a10e21da94ac10129a61294ac1012925d294ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x52d7729d9641ca7d95b042e9d8a013f827c018d772ffaac1017dbb3fb6a81017d36ffb6a81017cb2ffb6a81017c32ffb6681019a7b3eea6810199f73eea6810189f72faa6c10198f73aea6810198588f2f6ea681017932ffb6281017ff72fa62c1017f72f6e6281017ef2f6a6281016f32ffb5e81017df72fa5ec1018a263ae9e81017cf2eb65ec101892636e9e81017bf2f6a1e8101882632e9e81017af72ff9ac1016b32ffb5a81016ab2bfb5a81016a189a1ffb5a81018921ff71a810188a1ffada81018821ff6da81017fa1ffa9a81017b765fadac1017af25fadac1017e361fadac1017db21fadac1017d179a61fadac1016c772fa9ac10178765fa9ac1016ff25fa9ac1017b361fa9ac1017aae1fa9ac1017a321f6dac1017996e261f6dac10168f2e769ac1016872e369ac1015ff2df69ac1016fb21f69ac1016f2e1f69ac1016e96b261f69ac1016e321f65ac1016da1f729a81016d169a61f2dac1016ca1f2e9a81016c168a61ee9ac1016ad6ba1eea5a81016b15fa61e9dac1015a772ff96c1014aaebfb56810159772f996c10158f2eb656c1015872e3656c1014ff2df656c1014f72db656c1015f21db656c1014e72db616c1014df2eb596c1014d72e7596c1014cf2df596c1014c72f661681015c21dae96c1015ba1dae56c1014fa61ed96c10159ddaea5681014e65daa56c1 0x42e190e01665195a41cc1d81e16e4f273643952b050e53210904c86542c1da9e53b058bc000ed95504cc59ed3f6a1354ac1a86d52b042ea10e010b862180610e54ac1216530a07b654c241849532a049940354c941074321806a1b54ec1321650b042e18ca01007ad0854ddbd11d46ecfa42818645f45edccd7f57ac6dc02dd51016200ec63832c353ebb648424107607700d9325055881e29d764ec1a85d93b069d364ac10fcb648042dd4ca0164b853a042e9d0e019532109050e8190c860101b9d1d11f99898e992dd4a8138032d910146817030b013d4e954c43fb2ca010fecb48043fb2d6010fecb68043fb2de010fecb88048e4dd419565211af175501982ad1d4ecced46c4706a00da951049931db656c116717f00b6524042d1f62e0b6210806d31d8a8143c01ac4025d94c1eda9659056ad6d5f0b8743804a985e02dd886016f5eda950907b6a54641eda953905d0e54ac1621950b047e010c842010b76328058ca546c1006d09f802e1d1015e700ee8ed83e1b9510b87548049d45b402e1c9010b8721807b6994241eda65190485d942810765108057d42e084201eda510906d3260a81982a51b0404a44a20ba8528076a3a56c1013ad2ed2bcd8c00000fc13a636e3a24bc0ba8748044123a76d95b05a9c2e9d92015e13e300ff8fd0a906a16e802dd9101019cd0802e9d4a0137f) (cond (Nat.blt j 8) 0x10fcb84804be402e6100127c00eda5504db4aad4adbc5ad51ac3d88295d41d94ca010a1c84d53b04210c86010a20720ba63280769b94ec1003f10f56a4d85eb83b43bc8e5ef43c03c7b6994e4100da655050dd94a810ef07653080438fb694c241327651a04acc2e1cca01015fd0c4180fedc9969dc896ad7b55ed6e5db9db11e51bc3e93e53b56bde0ca7548050f981896a85855bc5ac101803dca0f21f41f0303d5ac01fcd0f63a43304b46e606432080428fb64c82410a107a07e011d56adb5f34ad53357b42d6fe5b722779ea5dd81989edf6b5379015e90b1bf56991a9264032e11411002e10c816a2604c97c022247a60b30b537406906c2b06be06e060061062670015dd0a5be968d19cf5e56732e70fcb438051c1699d8d3c08a92a1d9580ef00cb745042987aed3654a81b4d953a05a9488d0edd4a81378138a86d95b043882ea18e016b80b00784f8ed93219041c09d479c2d8c82010b6532806614c8241e953209042ea14e010bd0092048d18d5e50b445e50bf150fc3f2dd20157642a07e007573437184851855dd0ac036a5cc15e25663f86e9102f002e1d08143b00cb744055c90981e8072973256f4330fcb8780508800000bc10fb43b5715b94734f90785613f30fcb98804ef1b9db8d5f1a0fcb768047aeddb656c176c73933a23e6a467833c0ba86480402e19101 (cond (Nat.blt j 9) 0x4d779775773087210804fd0e90d0740637b54b01bc0650754be00fea65041956ac19c91730db841ad5dd6be5ca986c10671c01a64e76337be17b0ac17d0b10a617f0b9732807f94c8641972a51b0765f94ec1c4d972a0401a032100874320440a72bc0618006352634ad17e5b96294bb6656776274b74750634443272bb0c98438050e1d4a81009812a85edeccbf1ce8fa12f18a1b812e0183c16fda6ed5b0769b996c10a116f5ec073b74d52b051fee5f54ac10cb74380432e60e01839721a046ef2dff9ac10cb83180403f99541b8d743a057875d394ac1005b9e981874060eccac21cc86013e44ae5fa4ac7ff5f64a66640b4321804310c860106d984a53b0713694e8100c984205300eda5304032e118146d179cbfea9a0403fa95416eb411e6d365ce815b4b4d982a0765f996c100e65230765f94ac198a652a042e5c8601131133017cc8851ac4f11f57a4e855dddd1fb979d1e400c840c128b0cb8328076e0c42411df6532109059c4b849d421d4ca010cb984805d890f539c2e5d5201975a63b04013337856e321760b04021cc8010b98328051c56f5098a653a05ff028848cbb131250b2008731604021c840198a632a042e608601016d519dce17856fd6f41d90c5cf02fd712a66f76246b2ab5b76e937700b97420402e5d1010b97438041ac7a32dfb5ac12d0d43f2e0a01 0x47a7faa5964172f00fea95045c1ba08d968019832e1c2010660af4e9377fea9429042f5dd1e0e00dfd13e10abb6a48641005b1b908c95f01882b0dd04801859d19c8d0649c6887009543705dbceac18b97e54ab172b64d52b0419832d90e01b7d643a049d359394ac100db83e99b85ed5d9c33a00d9533040254c9411671f51edf6a12814e1479b84d52b0432e10e01002ec64aa1bd061accb02e94ca010cb761807697a4ec14b3fe931090401a071cfc5946d9dcc59005746aa0619d7a16b18c84e803b6a441cbea97a072faa62810cb754804a2cdb7da95a052bc18a3061c11bd1c51d4dd432dd8a017ba7a641ebadf6a5a81136b76da5b06df6a52814370a03828d8dcf4114a946516316447b3a94859d3169479015a9a814d04c1ba15816898a0183f060c0182112b53836a2fe060b88a83faa62017a9061f50dd40cb86480432e1d2010cb873804032e1d010cb8718050c119ae1b656c1b86ea5b040261d0414354a17ad77907900a97450432dcca01b7d964a058ab65394ac1d96e52b06df650e8147943513313446b37900e5325044db65b94ec113746701ab06cdfad7b93c8fe0cd1dc908097e91a10b872080432e1ca011750b60cb97480401d880011ee27606b2f8736b4d872a06d3698a81262fea62090401ab4ec6383f04ea7e3060f58d93a1989a918d1391a889c003b698c1)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10cb640805ba00625061d418736672a5529064ecee419c032e1d81cbfea7a072ffa6281a76e95b059f4027e0bc5fccbfea8a0405f61c2ddfc07988182ea1ca010c87218043a4ed0ae02b8a5ee721950b071361ca810618000639d7c43fae1e010b177c1e07382a6237063bc03fb2c010a607006f7eb7e178025d0cc1fea9439059603fadd20141fc93d93e08ebfaa54241fea951907faa54e41ea9fe5b042b14a9d254ca8142d2ab2b15b75e100da955048b0ee16e032d0ca015452346bb1e5076d86e52b041d8c8601b4d863a053d002310762108048c83894907a6df618a81d86e53b040062e98ece8418fb661062e0df4de498d8ad3cc4060d4182d22d62743dfe932190460702b206e23f9853219046880063e018b5064ddab88effa4842412af00e9325041cc80cb7648041cd0cd09d7f41ac3e47b41a5ab41b401a24624e2063d80008742404182a7f63fc3f2074221eda930905ee54ac0062a07e527604c689be89a16c8dd818b11fb449d89f16889064dc18287f43aa0f11360f46aa6a8063f0de0de9fb032dc8601062d84e52b046d82063f869cf80699fe92f803a71336a7063e4ddcdcc18ed23036b7432dd8e0100b7626052cd7e402d8c901b6d843a04047e4b600743240418e90639d0d418a47390b90b7430805e83e550ca41cbea87a066150c241ea8f95b042ea15201001878 0x12607b8065bc19be57a4a012d062ebb6dd964157d0fdb748044c7b6e196410fdb87804f9108baa590a414a1ee59281062b9d2e58a81a96e52b07aa58864173d0a801e81ec1f89f91ef1ec9e89dd98a018f91e21392366626667ae241dcbf049c1c4186412806106f06a73e06013b12c73a0b64e2095c86010a419a37672e64254210fea878043f6a1e010f6dafe95a056c01840064dc18a36611367351270b14bd06581095d9432e14a0100b8651044996a4193c6bd00ba876042e9d520100a7651048b1e90bc8a8c19aa061895991b03e418a60e3511732cb6fe5b072ebf96c10e20d288299d2e94e812a653b18406790c28030a8003aa59410fda978043db69bf96c1a94e32b06df699281ea643290699394ec1237229fe32109065294ca81da5fe3b040060cdeec3ac8909e09e88cd59c898894183522700197a43c061d81832061b850780ec2742797ba566964e52b043872ffa5a812300b22210018ff6290ef0ee5390f5060bc5061ac3c15cc3f87e5dc4afd8cdda49c066ff0f7a94e52b043e01d03a02b49c1ed801f776f2bd0609403b695c16fe065c1cd97a018b97626263c3a18b8192577277c5f63503ec061805065d0182c53243600ea9530418672af00fe955046e9be82caa1394ac1018998b1d88f98197f06581aa0a8c1a8ef8990be2a13a4ac100cb766041aadb6a1281) (cond (Nat.blt j 13) 0x1c4da62a04cf0192f0019b63a46747f41419642b0009765505b9cea45e7faa5d6410e5061a822aa32407107001285bfd9c5fc403b6e9c1065808064d019327261275b05e80087425044c802dd900106d0ef067e1cf83f9ca03f6d9201dbea87a04186895fdb4a04c9f6dba56c113327a27d0fc011e419b26690699de9425a94402a437e060f19a01a39063d818f432c4aa1f32381f67ac7aa067f819fcda9e52b051e51ef6df952c1062f018ec1630fdb73805e0f9122068f15851b754fa4ac10c732180419edc74d53b071f610e812b32ae0019a27ba66a7e67f6062a829ca00cb986040372e04163e36e00cb981042cd8d47a8193c065819b4cb81823373066a019a62f06b16a50b26ad2f1742c02b418a5068ede85de419f346f0638c5063a43067dc18af4b90a52f4063cc298be16dddfcaa71f6192810e5001a243280efc7da84a0429800f05b161ca4c99337b0cb75180407b97b16617bd38ca019ba061bc196f0658199d5b52a7b6e9da41edba869047883faa5201175063901918c95c819e40fdb848045d402ea108162838fd3b6e996414ab43f062e4698032611011a653a84a652a0612994e81062abb6e94e41dbae65b041a9e83994c86412e7009981973672064adef84e1bd01ec032e9d411301019b34354312fb0fdb768041e36dfa56c17750019682b967e0fdb98807b6e59641 (cond (Nat.blt j 14) 0x13db9c3f2e0e012b44934a047a09af0ac481800619dbbc0372e4410e000fcb94052943f2612010b253c00ec9bbc2f818c55fd53b62706ac019a1069ccae082ba849653a049fcacc03b0067d419f3067c4036e5881063a818002e60c810639c03b6e5417baed96539057dd884accad0ad41aaa065ec020c85812b52792622ad00ea94ad7bc18ef06036e0cabd1ac020183e0cea418ee597b94a9ae1f36d0fcb72804ab51a40067e06060f0186c36972e6fe5c2c9be02cc19b9101e42dc03f2e101251e43f21d20152c0b7065a97d802ef066d003b6e1416b00cbb4b985fc1880060c418818370725cf2ed067e9be4186577b1220a91b80f6faa62810ab341a3a0aa4b80a90019f13627270ab0ac2eb0618c18310fdb868042bc19ec00ba870051c52bc2ad79d497b6e94241edba519042f82a819615ed0ae00b964204193a0c8740805d0ad962a50b0658a946c174b620a044cf6db94ac17e7005c41fddd00060941823374066ed6e41bc791a841c41c8346500eba63041c87b13f0192a5ac07407777a00dc819aa4f3064c56fc18b70feb988041f002e6108100edb97059d16e93e099c193e064881f72365d2811c8ea6fe5b04d8def88c48bc07fb31c7f56a5060c4186367b7c197a20db019fe062c5cbd6c53b4cf402e1c8811ba33e32f4a80fdb7280401d8808126edb7ea6b046f7fa994241 0x5fe9ea02c5dc81a331601611207403f6e9413e2069e818af0e0062a418e5065bc1ab906a99a9d6ac1b20067c419bb067946a15c4031d91016a86b42fe0f374187223d37f12ec7db84a04d66f2ff6e59641c7db94a0460db97380419a66e26e0c94d53b04321cc60123b6b05be87ba64a059ec062eb94e52b076ebf96c106198067b066bd994c0662403f6e541001a7857d066dc1aab063ed3971f6a5a8117d231da9fe5b0403b6e00167a0618003b619411ff1f336f0bbc7d643a04cfc0068f59cc19a7066f5dc418a7060bceb8ebd8f71f6a52810fd00b9644071f659281175229065db65bf96c1673060e48c48d08d6e1394ec167a36a2e90b4666c7d943a040068d818740a5061e818aa06474e330068fce9ddb1cf08883c1ce03c419f920321d0e010c1933069f41a6a66b56f06b9019b5066a45b19e4232e4b70f6635001a7c069a55b819a866c42872e3a63a9334063b0cd4d90cdccd81966338001a3a7bb007543604481d98187c32c067c494f432b4263a9065893e1f88cb8d99388bdc02dd4d0100b7430040763061e4ca419ee7354fd77b142c1bb508dc3217a75a13a6069d41a34064fd3e53d419a57bf32b42f0cee8ef019b13a93bb3205e7ed85209045f8da5390bf00060e419af3a75e5e95321904d9cbe92f80324553b56edb9539055f0006184186d3b8067c14e41977625))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x14675a106bfdabc88818f5126068bd8fcc801a35068dc192706af8183f7ed0f67b7069e0694698595fac192142806b80c8cd0db874805ef94e15d83fae12011670e916284ba62a061294ca810ebeda62190713658a8184b962a053f0ac10a00210c90142984ba63a04ae98ca946c12a9749632a04006bcc1a23068ac2e3f6e196410b97622341ec1eb0658019a61ee6f8422c4d862a0508d094ad4ef07d80068a9ff01a287be0e77a8069a5ef018f23a20699d5d818e60f7060806d9a99ba1afa1d2d4ac142106bbc18371fc00ea954055b07948c47e803b6ddc1060cc7d12954d75d7a4ec14313e03751f401ee4389e8c1a6437d0698818e77a957106e068b41a3106f081a231b12240018e67a806e7b80e17a20698cdf01a61570063803c42067b1a81ae02d10b47dd288af00401b0dec18f145ed418eb7b70e0069815bdfb418bf0f0063d418ff5a100dba5704cb818a206bd31d354ac1067ad5c4b07606a895846e803b6e1c120606b9019ae564066c818aa42923b1fb265dbfe95a04489bd5fcdaec7bf613a4ac11ef23a2383bb3ac0c6321805aaf1b610e81015e41aae3f06a51d6cc1b2e332176067b4a3a517461bad9e765b8cac17c0371068d82ea1c60126756046a3ed015d4dbc18e50639deac1a2e46724036a55013402a54cc16e77b9264533001a72062d9de1e36c063881a79 0x419a03f4061981830060b81820065a84e419640aa078060101a68069981a6466c662061a029802a54c410f006dcd6ec02a4c8c10a27360a02bf5be00197d0e2064edff41d5d060b44d9fdc1ab806bf8187f3f106ad97941935166065d466f572d12906cfc19214a226c5bd4f72bc26b0cb7418076dfe56c1061e418f1c6db74a0431904201001af260fb0196206be4187a060a04c5fc81ab31e01e11a006ac518c1afb064c05852885116f01a3406ce950dd2e00ff0691214e67aa27c234232235066a019f8662236063c91a91acac8ff0cdc8e88e5cbb13618e8100fa8196006bdc1878060984bdfc01ab11be1bf17e58321d060100c8744041a30441960bac874a041b200feb5480403b6d5c1063b599c1aaa47b6e37ff064d41a797f356d5ab5c5f43f82985e1884ba72a058e18063a9886942c1721a50b04fdd0dd886811fe6290c84318061ee8ca81843ba2b057321a50b04ca08adbb7fa98ca41c4d963a0612e58e81cb9ea6b04ae0afc400ee0192e069f41a682aa1f17e07e656057e065d0a1b20792c18beea6210904681d258868100ed4192b06b8818637f10fa7bb069f06a46a85a4186f069e81a65063e44a81a3b068e41a33663c4d752a05b32306199346a7e85a406c8842a61ed0fea84805eedf854ed5e4196f145ac3b41d10c472d0ccc2e536a5b94ec134006adcec41a76) (cond (Nat.blt j 18) 0x13ee73b952a04ee00066c878c19b807b5237682ab5e637a07a060c819432e08601066ac183b065064f5fe418610699c4fb6dff9ac114ec76dff96c100ea653041a5aa01bc6c36ffaa6810bb3bb6e50019a6060d81d53f5d89f060066c8a9578019387f46c1d0182a060f819ac1bd067d0196e78ba11c4da93a07136e0e816aa4c8424183b721a040260c98109a84600ef53dd3acff51e81d94c6013e43ebfe531090579ae9b94ec100026109817370f87218055b01beb064b1fa01b29066801a2a62e3b43e3063e9fa8ee97fbae98c2413ba94b752a04ef180d9751805d00e2b84ed7323c192806c941b7f065f06b4031d0c413a200cb73304ee8020c844198b732a06629cca811783b600ba73304fb4ec0036e9d01067fd9bd88cec3b6e98e4150ec8365d52010138cfacd901ba436766c01a4e206be81be806ebd9fcdd9ce41b7206a9c197772726a57bedb6429041b6b067068064d11876df94ac1065a5fe4021c84810c982180568418f97b563f0fa065b45f819b5c43d52b071365ce813be094321804dc83883261060100874120481690feb9480662dd4a8194b721a076dfd96c10c94108041935417650a04dd929c01647ed3740db984804dd5ed80170573da6e52b06dcf94ac173ba62a0403ae9d411abc8dba7a0404aa62b6ef2e93af47d5694a0067a418eb003941938169064f8196e (cond (Nat.blt j 19) 0x4006dad080b3fe74b652a04fe8047446e56e7b35640b00b1071ec01944141066a018640ab437651a051b80210c4814be4ee075a6fe53a050fc00e1569067e08a4d067f9eb8694b53f2f162c46f074470eda531905c951a019f1062842a82ad8841c290668c183f6e9062a41ba0068fc2bcfb09a02c0fa4fa82d81982d460b80628d8e662d94a810b0266db6fe5b041be20bc066de529c8681ba7e52b040061a36ff6a68100db97705094aa019b23ad46597a632a0538cfd8fd0295edc053f6e0061f819ee533eba6509058858bc3885ec1af17a91ef0b50ae0fb0615f51f8002d54f5b982002d14f1af419e5061d4f80ef82cc186b23c06b9c1977060cc1aa306fb85e019eb067c59e4d5f5314cbb6d94241102ac18760a406edddca52d94a8194a752a0419bc388f42bc0675069c4187706dc01b60061d4183d6c8cbb6e982411e8423276721a60b043ce5d6982c1218750a041dd33f7b8ea72a0419b4ea7f65b0400a9531065b0182866e0c87528041873066e4186917e00fca94041a665a8069901a686b03b33b13b006efc1af406dd1e801bbb068e81be806bb9dd01be1066f819e4068981c4d0720db754806629d4a813f0070a419360609819b0781a3aba7e65b05b9d087f98842410a100e6325048b9cddd941e8aeb6e7996c1b75e63b04fc823be7cfc4fd80c4d653a07136dce81 0x51a13ac18f3c4db82a041c7506ea81c2a060d81c7106bc002a5944106bfd3063fc4b5feca9003b69941070fe52994a81067adbac32ea1201061880310c9010094324056a81a746fc0c87548059dc32610201065c019f806ba8b844cf136e8e810b1eba321906129d4a8194a753a06128c82810628d4c9d82c1edb631904c8e52d8ca81ba5e63b07f98c8641001aeb06fa898848802e6088126306ee418b6db9fe6b051cfb6e9864147b066d90a51bd0bc067526900d984207ae98864106ab59f59843f3fa9886410ae00a1225aa72b068cc18e306de5fd50b90b01c6b4b2575068e49a81aa106dcde8d19003a994417ee42106bb87941a3e57e4af4b44b24b37661598844390640a972b651a07136dca810060fe5a6727068bc18bf06dd5fc50a90a01c674ae571068d49995ed2c41a7d06dbddfd2b12bd2c1d8c321cca014a57ea3fd06dc81a3a422108d43b99d81c212a494a732a043eae9f94ec101dec8d018bd3fd46d062a400f95a106ee5c881b607ee7e606b981a302611bd068a818ba068d81941c62063427650a055d8ca198d8e529909d29d0a003f6d9410aa067c9800fda610567e94354421d0c201007432604010c804147506288c067b03b03fadce01167b74e52b050ad093235d0e81c9d743a05d98320c82017eb0c9831805084c6108281062bc324c42010feb938064edc8681))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x41c2700fecb6059881b26071841c7c00ea970048062fc18790619401d8c9810eb76480436dd92017eeebfe97a04bc023ec43943b00fb15b7e54c8641422001b3206fc818223e5c4d762a0402dd888162ba51a075faa5a8173c5fe3b7649510a040073c01d2d073dda00edb6305af41ab76bb4803b6e8c100feba504036e99c106fd98b81aba06b916bfd4c842415717bf009543507aebd4ec17a7076431804a5fb06bf81a3e57e0da6328061258ca810c76328051971db696c14b14b4069a10a18f089e59294ec100a9637048b43f01bb0062990d1c989e658e942c11a3217630a04680dec0068b5ebd3841b8006f981a7a064a83fb2620167706b9c1abb06ac58b5dd4032a5c4153a068a81834060e92e81ca34fd3774730636e0481cae06bc019a872c47067837906ee085d4c281ba65309053b41cba7aac4d873a04361cca014a14ba001a730648c1a7f06b841a792261622aa5ea071f01c7a06cc41c2f0709019ad064b41929060bddac1baf060ec18fd071d81af506a06ee41bb706ecce99188183537446e23846c0bc7484ef061063dc706c8dc9c606c94d6419251330719818212419f36f328bb0186b5b51419f12efca7fe6b076ebf9ac14b24f613eeba753904006606ebc1a6f063fc4f97981bb5060c51a81a750708018f906ecc1abd222071e0182b43e0649419a93a237065d767 0x1069ac19e16bf3b13b2066ec1bbd27b87ba62a0418f4642a50b047e41835c8d643a060e5886812760c8310804c5d08281001c6007190e840073801cf07f5070bd9a81b2d066bc1aff067841a21269060ac1b2f06aa44067bc1b2506ab41b2906cac788534c5ed5be06aec1cc306ff47b818fb075a8fc818ff063f539d1ed2dc9eb23659281062e80072f81b2b06a9c02a540c1256ec1bea067f8998182866706aa97a81c01b26066b06fca06ae07d81a01b2800edba5041cff073b1fc41c2b063bc1afb066f41b2b06c8dcfc1b695e506e064ed53219041a11d9fe3adbd4ec1ea9f53b05aa09ce12e8ca812e24a006f26500b8633041bc1bfc748632a04fa11fc7b40072c01afe06c8819a463f1b7ebafe5b05f070d41d6606bcc19b5072d01cf70638c1b35067d48f41a3100a9513041cb5068d819e206be019ac6aa37c37d066997fc1cb706d801c2e070b01c263f9430063916f01f88912e86887e5cca546c172f0b82e587ba63a047f08812a018c0072ac1b310708d9c4db62a041d6107a070a81c2c639072c41a3206bf019be06bd019a86a6378379070b81c0966a5fb76a061d01876061cb6fad92810eb640804036e100100db740041b3606ce819aa06a0699835f800a9657059e41ced473062ec006a06bc9463306bd819b806bb819a26a00709819f8636fea7659041b2906fec182b) (cond (Nat.blt j 23) 0x1064b81b606a11f9064071d81c41b62701b7806b81b663073ec206bc8362253706190889381b81b9819ec4396645fc06fe19ac0073c41b3f06d8c19e56a0587e018c2841c7706cd419f7073d81d39064941b77662073e81c7143c0649caf48f099c0073c01ba2073d41d385fb06cf81b62067919fd51f706206d81a07494182a071901b64073dc1a78068901b3a067b9bb0ef8efc19e866106bc03662063c1b912f92fd2a81926061908f41c3a064887c71f699281001cee06cf01b60067899f531f506006bb81ba0073cc1d365f9501da306cf98064881b6206af1763f073dc1ce806fd01ba46676660c7621804ae8ab129cd9418a1001b3a06cf819e067b447cde06bb01d3e481da106ce1dd01aee5fb073c41d3407484182607180192406cc01b60070c01c2e157af2361928157b0739d5f0e9c306e8ddb57b0600db87004192406d98d98ab0ab51f80073a41b3b066f4e3c1b2d075f81b3577106bad7e01c2b57957a06cdd9e07c1b06ba41d3b070b76e3952c1074f1ee01b38481ced073f41822070f01b3c074c019fc06cc98e58e818e8c8da94a0418f50c36e1ce014b706480193a3624be2b0001cea073e9ffc1c3906ccc1b37066e59d0a1ec5c1ae5067e41b2f06ce41b29067ac0321d1812ab00ed965051dd2f01d2b1f6063e41d723fa241d7806cbddac1ae55f257357406ac41cea (cond (Nat.blt j 24) 0x1075cdfd41b7b06ebc1cea72b7236b607007501ae41d727f07f4068f81b7406ae81b7c068a1c981bae073a5af11f9aedca81ba26b5001ce806eb47070ae6150ca414b0075d1addfa01a3c06dc81d31072a81ca8069f11f44743852b04193d064955841ab70688dc9c2dd90e015f006a81890007495ad037e567606ddc1ce46b55f76784f37ef6e5007643205be01d6c62567606ef006b2068dc1b6d068841b7506ed41d2806a9419f7075ac1ba906d9c1a29218b840728c1c7b064e54c88d8bbc3210c20167a437210a041bb752e001bb2074941d68158ac1b6e06dc819f46af065227072074d4183a071d01b6406898193406dd01ba606bb81a41b6c7a80749c1aa8068d01b6a067f9bf0fb8fbc19f806fe81b2206c8154c7ce10a542c1c84d52b04d063f803210d81238068a52dc9a88d48dcba419332b50719c192f2e4061c53d8ad1f061060001d2106db81a622aa061b019f0061062464076c5aac1a3006d9819fa6f80759019306b506db019bb69d964106da48881b41b3f068841ba106ba41b677a3074881aa33e93ea067cc1bad62b675560061b41afd06bed01efc4da73a048b48b18a49060f1df02e8c86010648c029cc9c12382314f142f5c8c07e48f612588681c4da63a041bac0c84108058ca942c1063e905cc8281001cf2073dc1d3a06d901a382a00618819e65d843a 0x13c9e403b6d4c100edb6504e06dc15a0f52433a07298ccc197e061999c5b881c28001be107489bf81d78074b81bf306d071c41a13dc1dbb069581de7062a41ce30669d9b772a1964106ef83b2a1e0113b6a196410b600edca505cadc9d7c40075a81e21074a41bee068071b018d3c81db6064442ea1ce010668cf94bd019bd064bc1de10628c1cbd066841bfb674071e4184193b077a81d7a6f8069f41bb36ba075c81bb100da87204cd41be4522064c01caa072a00321910100d86440763ad5281327141bb90aac7db43a049ac03fad54106d8d4ef6d394ac14f632c071e0c941970060e198dad01bfa001d616f07c1821074801be50718da4e9076b5b201db9061ec1977072b5bd41a3d00cb870041d6706ba19d402dd9441072cc192b6b0075a01bb1edc8659041a340fdc878053bdbdd8f81bf54e7d8ea94a05c90196a0cb9438040481cf906ef98070f134e2077c5ba41a6e06e901d6106b881a6c06eb01de1076881aea06d901b666700609018207ee543d92b041bb5401aad072ac1ca9060b4032dd801358d12d53d55c9be01aae066c019226e52be064801ca207281080031d5101281bb500dc76005c9b71fa56c106edc32e152014ee0fdc768075fae1281eb8f95b0419616eb0feb76806dfaa12814b6001832c6da84a04fd8193d47f2b42b2001d2c6bb37806ce003a5d541))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1070981d6107907772d06bd81af256953f073c9b8819e0067e818a60766e1e93210904bbd4fc0076801bf072f0e52a707498cc01bee1300ea06f901bf418a07e061801ab406fa81aec06dc9bc41df8072c019b6062e81e2f074801cea073d1c88cc418a05e95ec06e8050db871804cc419f33270659c1965063c419e307384ccdabccc8cf14fdac44c4cf82e58ca01d96f53b04197d0e4001d7c0819b2073981bf0077d018b6073c019b43ff073f01bea72b0e12a312c06fb0398187c5e55e806df01e8183c073a1cc10e02cc1bf84e3072b01d226ed07694bcceada994992f1bd41ca2001d7b15ca81e4183b06ab5bb01da406fb41c2d074e9cad9b421d0ca015682e56f806aa8197206191ce92b5da1da9db81a74cbfda8a041cbd077841bff0be6eb6f06ee3396a72a0071fc18e9073fc24e42ef001b786f15386a25bd4e04bf066d0aa00081da5073001d7606e074d41bfa074071e01bd3f81de2077ddc9418366e7075fc1c28070741dee07299a8419ac062c01ce2073a9ca819ae069c97201aa606ef8d8d59d4c019ea064f8193c072e01cb640365600dc872041bf1001d74078ac1d3306fe01c81c7606d4fc077801b9b723060d01d7d6e5077d41ca406c181aa406ef0d8558c19ae3f0565067a01dec062b81ce80658019aa072f81966076941aa806ef81be80b9c7db54a071f6d9281 0x13c19ba00e066ec0341ab200c06acc02c1ab400a06bec0241b2200806cc401c1b3e00606e9c0141da30040769000c1dae0026b301d9c1baa06ba82d8187806279207591ea16dd6a11078801ded067b019ee063c95fc1d38074b11d019f00ef5a5070d07064a819fc6e8078d1ba85067e83618ca0196ba53a04277e34e066d800709dd902cc187506b9cf7a5141dbe6ce077f419eb074d41ba77c40649db95b9c1dea063bc1d29067b56896d019f9078c61ae94e810c86328041d81dddb45953cc481ad81ce5002c1d841ae431e88b077e81de7063b01d26067a95fc19746019e8074c8187200cb872041afd076e81c23113cfaa54c24176a6bc0740c86218041c800ac73d06b80877e1c1df60778c18e80748819e657b065c0186e074e95f819e257546a0e5070a94067901cf833f074b95fc1c2006dc81afa77676cb95a0654ee82c16b80d862180419fdd8ea96a04196a066a832e5920101cdc298186806ae82778578481c2c07298186e4fc56f06bf01af8067981d2a6e823e06ed9b9d1cc19f0063b803510a573606aec1bf1076b81b3b06d941bf5070ac1d66070b43b0ab84dc80096520041dee06cd81966072901870061b05074a01d26074901cfe7200fc06be819e62ed00eb76407afee5a811274f832000feb9704fd818334f21283206bf01cc43077a81868072801bf20e70ec07080c) (cond (Nat.blt j 28) 0x1edca769048d0372a1201a85b63b06a32d4a81218530a0436a086010088994ee82c1062f01c22002841bc2941e0299aedaf01eb973f6b51fb0c1ca1071d418af06c95bc03260ca016bd7bf7e176e32d6e032e001fc1d81d028c1e019c2901eb71f96b307bd063616af06bddae5ae8182306bd58edb0729476bc0c1ae506cbe5ee94e814c187a0634a36ec76c001d81c82841f41d0289ac5addae01ef210cfdab41af507ad47dc1af36456ba060841d67062dc606cbc18b50ccac32e60a0107b941b22068c93001c01ec1c818c2801fdabdad5ad81ef0087431804cf1aa81af207ac87d01af0583660ca016b60758c02e9944106ca818b0062c81c7e736065cad4c8424107784d071c5ff43725d2011dad9b061c818742c7ca5f2d4e81fecb5090402d940c1321b50b05ece5f2cca815c00706aa73eb63210907fad9424197cb63a04183d0d973280400702e32796ab739019b8372612010fdc84805fbb73fae681feba65904071065a8036a0ca012003726001061fc187b06aa41af506084192ba8b653a0529e9ed94e810758c36ea120184a732a0405c67e25fa06a901aee061e9ab019b800db98007a9bd4ec10d97218041c61060dc00c1e620056819f10050c36a15201004601ab200a074fc0281e2d00d070ac0381d62015072f40501cbe013072fc0481e2b012061b404418f8010063e40 (cond (Nat.blt j 29) 0x10e912506da5a8802dd4cc1070801c242ae06291af1b881d7e064c81d26063f0ea1906fe0193aeba65390418a50aa641cb106ce6996cc2c197cb52a04183e0e3004803bc3c43d43b43b03a03901f710a33be72c06dd01e6807c07cd9d9c03d94c4100f653305e07c9a997d4ec1da6f65b07a9bd96c100a6533040194c80100fa636041926ea5f53b07697d4ec100fea33041cf7068e418ed07584de53073c43721d201061d371fa9ac1063a419e76ab075ae9972cec100fb651041af5fb29a8100eca530403b28cc1068e03f71d2011499e5d6e8ec1975cb3b0403ee8cc1071061a000ad0dc72180429c2a819f8076ba5f28ca810fec7480403ee95410ec97480418600029c2d82c839038818ed4bd5b226d076f41be3069d48f48faa594c241063e81d646f40639800bd0b20e10b00be0aa0e20b175ca01f3206437f6ed6f7078a41aff075841d3d074ec19b10659403f69941da6f53b059fc9a5bc3597d4ec1e65f53b05bc403dd4c410b9752804325d4a0106ca1bb09072d81caa238062e81b3a065e01df8db6f53b0432615201076aa61698ec110d84f081afd241cfd2e600294dcd4f0b9dd4e982c1002d4bbe6294ca810689c54fd370002b82802842881dc1e41db006bc01af606bd018f406be98bd9801cac06600fb7310418e5061af2dbecec1070ba9d6d8ec106b8dd4ed82c172323c 0x13f4c4d983a0559ceb81aed76ed97fe5b050f7f994ca410c83218041cfcc8da63a05df0fe4187e06280013e13316212b13213116313f06e801fb607ecc395081db818cab0c074f81d3206f882acb077881a32067996a4bb1dcc1e3424707abc1ba8073881c3a5e8751a60b042ac029d4cc10b85aa7740b9751804fa41ab306eb5dc404f907680036e5081004e04f44ac19e02e6064f1db41b7a078881da22e236b5f006df169bb6d8c2413f80ad004a82941ba0ba75309041d7f368004e04882074d1dfde94a065981d81d3a064c0013712c13812112812a0fb77e070e41dbb07db418b76ef21da019bb07cfde90979f06597723a9ac1064b032d8ca01074dc1881dad00b653104192c0ae070c0ab8361c86010f597ba32a041c26065a10062d02e41a7a4bb7294e4106d9c1963072fc180012c0fe13112912d0ff1200f50f706dd1ab41b6e341c2c33fa994e41076bc19ff06dc41e2d0ca93fa98c24176207506dd83881962063a01cac070901b620a07a32bc0a22b50a30a40a50a70a10a6004a43ec4b84803d03f03f419fd078ac1dad06dbc1b716aa281c2906daced82986081d01b750e10658418e7072ac1c2306d841fc291e88aec28428801210f0062b1b93b65d4e41975b63b0403b7254106ffc2f4193d003dc4943c81da43ac0ea73c97a652a07b698c24106d9800fa1260f30ef0f4)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x107c9819337f777b074e58f01df17b00c1d6b43f063c11a401a51b31b206107fdd0ec1b64063bc3078c819ea00a650305f8c1d3707c9001ac1a91a41a31b11b01a617717a06f060a982109040260c94143700732100418ea008621204018840c107fc01b3d69aac1be907ffee988424100a632504d0779c1d79070a5dd003260d017700c9321805e90fcf136a0e8106026993a752a0402a0c94106699d8818bf821a50b060a994681edb610905d855b3f9944241064db69f996c1a73b61b048f4017917017e17d164426062e81fe206cbdc07fa81bbb06efcb06884ec4342a7657680da84380419b0064d8ca81cfa20017706ef41de106ee401d4c94132994a653a0430065325041cf6077c01d640002e980c1a75b60b04e9c32e9ca0100df55d018f5065a449c19a7005b85c859c606f99106fa01bb0078e03079c0706bc8020c84816e306bddce5db8ef81daf063c41bb37a3066a4017013413e17113806bc8f07ef41fa406981db81a3207de1ee44c1efc1d720d9743805ec1d8403b65d41065981bbc06ec95a5d841d6a074981b2a7672ccf8013e16d42b061e0016816516916113b13a16d13616c079a81aec2c1fb907e801a7076706bd01b2a66c06ea81be206f81af96c1cd1da4fe652e94e81381be70fd9848043660860106af5dec3ae6120106ed818e877b076981d643ab3b5 0x1665060d82d4288260c8601071e1f920e994a81078f52a2536a0e81007d478c7e87a07e41a7d3a3079d4df81ef70a198282d06bf5fd01c370a0f01d69077941de307787b5884241069a01e70079b998c036d88c1329ced8ac11d2802b81c76071c81de6078e01c68068e01d7400dc942041c2900b532506132d4a8194cb53a0437210e0147e7b9007b07c46e87c01dbc06ad81dba070b90ac1c90b030da7438041e2d076fcab81c6f7ec474001dba079981db8068c01d6c065c01c221a298cb52a040066992a5fb06801de81a1065b868baebd96c1007ad907907e941f300a90609cc07dc837fc5c1a3ccb9ed6b05fcc1d39007907a06b07a46c86c0a07c070f06a01dea070f8b0a70a0d41ffc070981ab87e6071e18b8183107ced1b5e81eec1ea629d0e81066ffb69d0a415e1ea6fb5b04036e9d81075f01da00db7438069d2d4ac13b1d9eba7a0403ae5d411775b7006ec6bc7806fc6c068c6a869c1cc1c3317f077841c3500cb980041b41f2407d0a0ac1ff206ff01e3e00ba76504a06dbdeec1eb7060992a118819f30c97438041b84fc18b27fd071a01d62cbaea5b072ebb56c1066c81b4029d09410709c1db5076a497bd075cffa990a414a97abc97d52b041d6f0ba643805ea9ebd0c5942c12b03a5006c06d46c46a46d0282107fa01ab87af06dc81a01c2a06fc9f981b56b02e610e01) (cond (Nat.blt j 33) 0x1eb6fe5b07adbed6c11eb00eb655053c12b418a2077cc1df7065e13bffad4c6417ed7294e343d06cd81a644e46418a5061d81924060d41837a73b52b04be0023422d248a48808888e08e47fca3b63a007bf06f403b6e84107dd41e27072dc1e330fea938041c740a2a81be80a1ec1f304e05214f3069801a36065c510628d0e01973077d3fad442414a7061f01ded074a53b51b05f9d0060c8187f4c1870063f8187d4b9381b83f6a0e0142683a721a040081f77001f7432d008ac8bc7cc7f48c07dc3b8287c0a18c1f77071b41f750660699cd06f841aff060b41af3072fd9d41878481ebf4b40740e1241e2b1e9071cc1c77078c418210fdc9880437260e010689419d8a01a41de5077a4ff01b01b479003fb2d41dcfeb7a04e8c371d0e0100ec975071d394ac1007e089c7bc8a07c41f214f24e4068c41962da6eb5b05ad0fb81963077901dbe065c8da74a05f10fe01fa4e9c86813f83f9007fc7f08907d07d888c7b5a068ec1ca50720b20e20a1c0283706c9dff9c8c1c611c1cb36691a8079a467ee4b166a7eb4b2060805079841dff0608818240609c1dbb0dbc93801a2d0688c193e5f54b8392dcb8909b69f94ac1007ec8847ac01d88481064f41dc193b0782e3007fc7c81a37072842b46c8193c071c5bb80071f81a32077b81cac007e47f87f47901efb0a1a81c3b142981827 (cond (Nat.blt j 34) 0x400732772a32732662a2062074c01801c3407df15b41cf423c07a9028e752c0a2a81d018c3fa5d201748a01d53079dd2063c0b24bdc1e390c1913cc18e80682018ea22e3eb98b632a04e9002702a026306f741c310a3914a5b22600b984505e07de15a41cf023807a801a6a069b00365d10123f3f507db45f489bfb2d4e4194b532a06612d4ec1060b418e306dc089489807e5fad4a81069908e80268068277278273069541c2907db403e1d1010698160a2cc1e36078d01cae072b3fac842416c1e250788c1a6123706ef488403acc941a65eb3b0539418baa53cb1b041870062ec18a81f80097324047e402342712381220aa068f02c160af078b8026b06023326f270237341c210a2d13e4b0630621f606a9c1cff06cc41841f2f42e072b403b2e80100eba55045ac03fb2941078a92f8f909064061a87062d53c42984078901969d394ac1062dcfea7a040236231061801aa7dc7fe6b05d32d4a81780266164062b47e01920008a4994998306c9c1a7d14286d072b419e70aa163062d12dc18aceba5319041862062b47d818fe008e08d898c30678c1875073941a7b00ba653041947d87d419e4072d11b1cc4197f008f5223623226123422b2624c03faa5016a3071f81f7c079f81e3c078c0ef81ce03773a80618c1f241e52418720fe984804182a4ed6a6068cc19f10609d3bbfad94e41 0x48d418ec0c973280400a52a52af2ad2a32b42b52b00a2f060648c1d08429067c402d9414100b6301041e60217610a0402d84041079808e81e3406e071881faa57b074889a81eb20a2073e028c1a2206b992e81ea623f069f01a7e5344281e606542a07dc90ad48818f77c18ae063e418e6236261238009f4abcaa4ac0a802809cc9dc2841b41c6107e95a069e430b05ab067b01bc1fa957a074849a41eb1073cc3d018a1073ddd2e98a810a24b87c02a907e27b2a22ae27e2ad27127506d06b070fc1fa7578073fc99c1eaf068b41865073c41fc1f6d46c073acc0628025320f2061fde073d41c2f0613f50a0079ada901943b81e6547c001f4ab49f41b01a81c3e07e995dc1cfe26607ab828f153607e07db070c1e6a5803ae95c107a84027f26e07b27b07a2ab068070f028ef534141a81fa4575073f09901eac07c07e815069d01a2a061881aca48700eba67041a75069bc1a7707db49acbfd0846a41e612323a5ed4ca8100ba53304183a062941b7d063c08cc8c8027b27726a2a62a7064070e01fa057106606898183e22d0c97218041a2706fec1d3106aec68c1813dc18ee0620628c00752752a42a5064074c81881c3607df95bc1cf623e07a9828e952e076073b01dc19f607da81aba081e7a1a27d3d818ed0610628802a32a40a3dc1bc1993d418ea0700628418ec2303ed16f3a7))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x402ee2e12e72f22e92bc2f30e3381b7647c0e40b306f882d01f6e07ec9ebc1eac735074c01c2a18a9818bd063c9ce43b2612015c18b907f8c3250ca0100eca9404a913f91d45dc1d61074bc1eb907cb51b47a85c50dc1bf100ecba1041aa01b3063f818e9063ac3e4eb402e92ee2bb2bc0be2e02ed241b7147706ef41feb07db46841d63074ac2961130075b41d6f07af41d31074bc1d3f0778c1e6b061a81fb306a9dd46d82c11818fd103c15d5482086d82c117184cb82a055dc3e818b200ba8b94506db418ff328751a0418f80c02e32e82b52b62b72ac2ae073ec1d2b06190307d9c1d2906edc1fe5074947908e88e41de3064f11d48ed1b88f08f48f88fc98002b52e70b7081b6a470074e05e81d3a063fc9f89a80179074ec28c21280e806ea402b22b92a82e52b50b52ac2b32e42e00a4e02d82881c7607ee81bc1aaeea65109041fbd0a30698c187b0749c28eb189a036d9460107cea5ed94a814ba07e9c2866076dc18b3068cc19300b4074a45746e019fe43b27a994c2412e5ed94e81064a0b063d402af2bf0af2ad2a22b32ab2be2ba07c071c0292356807ed01a41fb85a907e068f818760a3982c12067ec4b93ac1aa640192d2c994325d520100c9742041a3edcfea9a041dd39508c1a7f1efc7dba6a05ac7b7194241fdba50907ae5d4e41431231063fa13194e810a3a818ff 0x403b2e8c14f64e10a2a5a9003f698c14a300fea6704296e6d3886d41a6c07ca81dba07ee93801e7007aa81ea8063ee0ca986c106ea419202b6072de62e94e811fb1f1064fc1da227e004a019418df338326613801a694b50a1d41f330a2a81ffd07df4196906dbc6101bbb1bf4e1f653219057cf6ebd96c100c9df125701f72060952c9de8bac1aead8eba7a053b81f7b00181d3213333322fc3220a5981c364d2e81a6407dc034bc4f506ed819a4481a6e3f100da76504061e32b70484be996d106988d4b94bf0a1b01f20076c01930112b81f2c07db81b3006c8850d2d8c079f86c06ca9cad86c128071632e0ff6972f8652b0286a07bf81dae064b83fb2120106bfc03fad94107ca01b2c06cd8d068f81f6a071b0192d4eb00da651041a6706488036d95c1069a0197c063bbb6d442414eda72b51b0769f94ec1c4da72a04040c99332044bbc6068dd4c9d86c14ad4b30a4e01c284ac07d892a86b01e72532610b0469421cc82013e1ba732190402cb9c82f13202e32ef2f02fb383c41ef00768018eb063a5d9c1f3ec4da82a041efb0639c1ce700875230429244a87a406bf81d6407d912941ce40c94308050dd84281438210a045eea0ad86c10062fa072ac018bac18b70052f17fa0040a09800c28290020a0a800e42e82f40e57360b43c1be30b506b9c207dac1b2707995ce91e41fe5) (cond (Nat.blt j 38) 0x41ef0068a5fd75e63b056b000fe22b00798ae000fc3a7004815a801e3570003ecf983e43f16ac03f0066e003e406dbc03b827000fb81c7100edb697acec100ed369798ec100fa41cec003cb13660a81003c038000f094da72a0403b50ed062cc00ec0748400ebc4db32a0400ea94ca72a0400e85eb0039d58403bb067d800e594a632a0400e3061ac00bf0a8002fa9cacc6c100ecc1a2500eac1de400dfc1df500e80c90037ffeba76904037d077cc017d077e0017c62e00dd3b69d4e4100dc819f500dc7b698c64100e881eef005d7b6cc424100de43f72a60100dd5f8c03750fda9480400a523400290cc000a3066b4033e064c80368063d80367067b403667fd00d942e803644ff001f036610e01001e8193d00dc419b800da41d8c4201001f01aa0004f4588033613600d880372a501004e403b2d8c100cf4036a5101001b403661101001ac196300cfc02a5d1c1001b8c9ccc0cbccf41a44c41acd841a01f7e0614e81bb069c92f8287e07cc01de00a5d0a0a2b41da67e60a598307f804079d829230648482230649caf41dbc065e47dcbd97f65b04b2a5201da91f8001b0cc41a0ccc4b8ca04bccf81a419c1992f01f7c071f8193f0c2d0ed0287c060bd3e028ab7c1a707a452406dd87dc006b32412d33006733232732d32c33a06606806912e0651c1da37e30a58d2ec287b07dec182e (cond (Nat.blt j 39) 0x4a3f900434186632d4e810045d11ab003066614cad86c1002122002493068e80083e80081ee80020a2b4008d0a7003281f00081b01caa002241fb5002384ec008283b00534640f1c1a02d9a803e01fb20fec948041bff0a60e20b40032c9a75b61b0401190a50056029401470a9004701e3f006701cb800554f80015e07db80103c4015306fc80108e800c1c6a00207acc06123493913c2e438c1e7c32c0bf07ac02c02e03c019403f6e5011039830819caec2fc3f83fde00f396143842dc1e7a0bd0ae0630e506ed1f101ea40a05f500e18a54d103802d81e790bc0ad0620e432907ab43b43650ca010e60a10b906ec83b82899b0f98187c3e52b807a8bae9946415f207d0020670020a98401501890bc076101802e01a3d079f830b10ea06eb8f87fae94e413e10053890c1c3e06f901f2007cf8df01e2c06f00d14c9c7a01bab22c0ae0030a1b800828ed002281e68005070f40101ea60040780040aa0040a70030a700306f0024000a0ec1ff931c0a4ec2f82b420760e0070ac1c273428e30b23a22c78000a0e8b0fd0af702f4306647facc86417120a4dc1feb079ec2e43bc1ff70a1ec28773c29c1a2c06fb43c16c018c1d41c42b01a9ae01e018019c1c97002ec3ec2b490a4e028386990b90a6f428600a0f82d01f01ec0369d001141b42f090bf0e00a1941e750a30a1e4d4c0369d441 0x40084))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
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
