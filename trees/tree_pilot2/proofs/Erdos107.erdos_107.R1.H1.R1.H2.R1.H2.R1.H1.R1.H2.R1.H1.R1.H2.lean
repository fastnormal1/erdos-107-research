import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,true)],[(292,true)],[(293,false),(598,false)],[(293,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013f085210804013d07521080401380942108040136084210804013407421080404003fb718100e00fedc40403003fb6d0100a00fed9404006400fba9404006200dba9404006000cba94040000006f0403fb6101001d003661d41001c803661c41001c002e61d41001b802e61cc1001b002a61d41001a802a61cc100900b98650401c02a6194100500a98630401402e5d9410040600098765040000000f05d0098763040000005f0402ea50810180098747040580261d141014009874304007800c654004007600b654004007400a654204007200a6540040070009654204006e009654004006c008654004006a0076540040000001f040261c941002b803994941002b003594941002a803194941002a002d949410029802d948c10029002d94841002880299494100280029948c1001f802594941001f0025948c1001e802594841001e00219484100b00b6425040240259094100800a542104018025508410040085421040085001ac000013c10065424040068006542104006600653260400640065324040062006532104006100a52120407c0294840101d00852120406c0214840101900752120405c01d484010150065210040400190840101100532130403c014c844100a004321104028019480c100900521040401c014840810000001fc10042102040000009f04000023c1 0x1008a869ea6190a410021e10089c69c78e61d90a4100786a61cca410068c6fea61d8641006f6a61d4641005fc6eea61d8241006e6a61d4241006dea61d024100993b59482410098be994824100983a9948241008fb29948241008f2e9948241008eaa5948241004d03fb72e01004c83fb72601004c03fb6e601004b83fb6a601005a03faea601005983f6ea601005903b6ea601005883b2ea60100580372ea601004883fb72201004803fb6e201003f83fb66201003f03fb71e01003e83fb6de01003e03fb65e01003d83fb61e01003d03fb71a01003c83fb6da01003c03fb61601003b83fb71201003b03fb6d201003a83fb65201004903aea52010048836ea52010048032ea5201003883fb61201003803fb5d201005e43f195201005dc37195201005d436d95201005cc32d95201005c43a995201005bc36995201005b432995201005ac2e995201005a43e5952010059c3659520100594325952010058c2e5952010058436195201004fc32195201004f42e195201004ec35d95201004e431d95201004dc2dd95201004d429d95201004cc1d950e01002c82ea50601004bc1d950601005dc26148601005d431d48601005cc21d48601005b82e908601005b032508601005a82e508601005a0261086010059831d08601005902dd086010058821d08601003e41d9502010058425484201) (cond (Nat.blt j 3) 0x12b6dcb97690402b5fec87690402b3edc87690402b1feb87690402afedb87690402adecb87690402abdcb87690402a90e2fea87690400c3a802a615c10030b90da85480402a30bc6fb6a1da4100a842ebb2a1da41009fc2e372a1da41009f42dbaea1da41009ec2d32ea1da41009e4ad7b661da41009dcacfb261da41009d4ac77261da41009ccabfae61da41009c4ab76e61da41009bcaaf2e61da41009b4aa42c3ea61da41009aca9c2bbaa61da41002123009a0a902af6a61da4100998a882a72a61da4100990a8029ea61d8e41009f8296a61d4e41009f028ea61d0e41008f89e8286a61d8a41009e01fea61d4a4100c97fb194a4100c8fb7194a4100c87fad94a4100bffb6d94a4100bf7b2d94a4100bef72d94a4100be7fa994a4100bdfb6994a4100bd7f2994a4100bcfb2994a4100bc772994a4100bbfee994a4100bb7ae994a4100baf2e994a4100ba7fa594a4100b9fb6594a4100b97b2594a4100b8f72594a4100b87ae594a4100aff2e594a4100413400313500213600ae87b12a9865290400889003c18c0381a40341b00306e802c6ec0286f80246fc0284b40244b80204bc01c4c00184c40144d00105a400c00000fc100a9c6f07e261d94a41007daa61d0a41008e3b7190a41008dbb6d90a41008d3b2d90a41008cbb6990a41008c3ae990a41008bbb2590a41008b3ae590a41 (cond (Nat.blt j 4) 0x40225974a32b04022e98a732a04022c98a632a04022a98a532a0404b065a532a0403ff879632a040222a54b21b0401ff543b21b0404a984b521a0404a783b521a0401fa133954a31b0403f31fa987a21b0401f8984a21b0401eb974a21b0401f212b954a21b0401e7973a21b0401e7963a21b040125953a21b0401e9543a21b0401ea98a621a04012185a621a04046f94a521a04046d84a521a04046b83a521a04046943a521a0401bc54a321a0401ba549621a040463849521a040461749521a04043f439521a04043d438521a040132537621a040130437621a040437437521a0401a9435321a040432652ba0b0401a7a54b20b0401a4541b20b0400bd851a60b04042a652a30b0403791a0987a20b040173974a20b0400b3953a20b040177543a20b040420652a20b040174541a20b0401730ab954a10b040166532760b040164432760b040162531760b040160321760b0400e4527630a0400e2417630a0400e0217630a0400e4437620a0400e2417620a0400e0317620a04013b432520b040139431520b040138415320a0403e1135435210a040131fecb76904012fedcb76904012efeca76904012cfdca76904012aedca769040128feba769040126fdba769040124edba769040122fcba769040120ecba7690400fedcba7690402bcedc97690402bafeb97690402b8edb9769040 0x4d9261ea52c1014ecd8a61e992c1014e4d8261e952c1015f4cfa62995281015eccc65e995281015e4cc21e995281015dd4c61e59528100aaf69bb0ec100aa7697a8ec100cbe953a8ec100a9769f98ec10149e61f68ec10099ed36a0e810148e61f28ec100986a1718ec1013fe61ed8ec1008f6a16d8ec100be6596a4ec1013e4c8261e98ec100bfa61698ec100bf261298ec100bbe5d298ec1013c4be261e94ec100bda61294ec100ba65d294ec100bca629d4e8100bc262994e810139e1e594e810098769bb0ac1015cb597b0ac1015c2997b0ac1015bb597acac1015b3197acac1015aa997acac1015a3597a8ac10159b197a8ac101592d97a8ac10158a997a8ac1008b769f98ac1008af69798ac1008a769b8cac10089f6978cac1014e35978cac1014da9978cac1014d197b28a81014cb19768ac1014c2d9768ac1014ba9972cac1014b25972cac1011ee61f28ac1014a2d9728ac10149a99728ac10149259728ac1006cea1718ac101482d970cac1012cd932e8a81013f19724ca81013ea996e8ac1013e2596e8ac10069ea16d8ac1013d2996d4ac1013ca996ccac1013c196e4ca810129152e4ca81010f499261e98ac10098a61698ac1008d65d698ac1008fa60e98ac1010d48f261e94ac1013888c659694ac1010c48e261e8cac1008da6168cac1008a65d68cac1012e88a65968cac1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1d97ec6b040634b97ec6b040633d87ec6b04063166d987ec6b04046dcb7eb6b04062cc97eb6b04062bd87eb6b040629c87eb6b040437dc8ea6b040436db8ea6b040434cb8ea6b04043edc7ea6b04043ddb7ea6b04043bcb7ea6b0405fad97ea6b0405f8c97ea6b0405f6b97ea6b0405f5d87ea6b0405f3c87ea6b0405f1b87ea6b0403ffdc8e96b04042adc7e96b0405ebd87e96b0403f8d8ecb6a0403f6d8eca6a040421d7eca6a0405e387eca6a0403f0d8eba6a0403eed8ec96a0405bd87ec96a0403ead8eb96a0403e9c8eb96a0403f3d7eb96a0405b587eb96a0405b35ef987dc6b0405b1c87db6b0403e0cb8da6b0403ebcb7da6b0405aac97da6b0405a9c87da6b0405a7b87da6b0405a55e1987da6b0405a3b87d96b0405a187dcb6a04057f87dca6a0403adc8dba6a0403b8c7dba6a04057987dba6a0403a8b8dc96a04057587dc96a0403b0c7db96a04057187db96a04056f5ab987cb6b04056cb97ca6b04056bb87ca6b0405695a5987ca6b04056787cba6a04056587cb96a04056357f987ba6b04057d987ca5b04057b987ba5b0405793a0987a65b0405bd2f3dae654a0402b7b9da84a0405b9b9d654a0405b7b8d654a0405b5c7d654a0405b3b7d654a0405b1bac654a0405afa8c654a0405adb7c654a0405aba7c654a0405a987c654a0405a7a7b654a0405a587b654a04053d (cond (Nat.blt j 7) 0x4321d060174b520a04df76d7a8ac1300483f6e1e010601284ff016915b938d6fd25f16215f95f35e34bb38a5201a31a517f0c875480432e1c6010cb8748053b4dc96b88d1ae3b6884241eba21090432dd02012f92e11f563500cb964042a982a8fea210904057b63a2281e60cb9848059edb951af72e98a410b9754804c8c04b65b64ae5e60fcb848043f2e1e0100b9842045d48853c004b257347016c153bc6f804b15720fecb78043fb2e20116b46d4ec0b87548046e804a9ecbfa9b0404a9dcfea9a0404a7ebfea9a0404a5dbfea9a0404a3cbfea9a0404a6ebfca9a0406ececfba9a04047ddcbea9b0404a0dceca9a04047edbeca9a0406e4dceba9a0406a6c9fed7a0406a4b9fed7a0406f798feb7a0406f598fea7a04046fdaecb7a0406f198ecb7a0406ef98dcb7a0406ed98dca7a0406eb98dba7a0406e998cba7a0404e9cb7fe6b0404e8ca7fe6b0404e6ba7fe6b0406a4d97fe6b0406a2c97fe6b0406a0b97fe6b04067f6bb987fe6b0404addc8fa6b040662cbfed6a040660cafed6a04063e4a7c8fed6a04063c4a6b8fed6a04063a67387fed6a0404a0d8fec6a0404a0b8fec6a04047eb8fdc6a04047ad8feb6a040479c8feb6a040477c8fdb6a040474d8fcb6a040472d8fea6a040471c8fea6a040470b8fea6a04063d87fea6a040479db7ec6b0404783f1da7ec6b040636 0x5f819d15a8a6724f834e2e52e9ca814cefddad4721a60b0555e52dc8681ed62109057cb7d62b06dd798ac10cb75480405ea56e62f0bd5620c98548059cd3c42e9d520148036e99c16225a85fe2b56eb2b92770b27e00acedba60907b6e98a410c9840804326106010fc98480403261101727edb9859041ed3f9d4a982c13af3ad418520a043f6e52014087370c9410805eaa12d4828112594a621a076d798ac1fe621090405fc5e65b46610aa687ec7e4984325d52016bb6e5d6415c32e60e010cb974805d101e01d0aac036e19415a756b00cb96605ab405f55bf5b45b60735fc060c9e56172c53bedb8759043f6e1201301d4c86011d4eaa5d0ca41781a4210c86011314235644612d94e810cb954806a594ca417a7013b56cc321d0e01749d9bea54329059db9ea5b04037b73a8c8424187b932a076e7a8ec1017916956b948c1894c1bed8a4036e98c12280fdb988047958cd9f41c32e769ac16a87b85fa56d7e4edb952907b6e50a41687903f6e0e0100b98320402a60d41101dc03f2e1012092603ac5337003f2d9012fb66b016e568d2e968175e07f60c8721804dad491bbd4c85843f6dd20100b974004b0fdb628043d9e903f21d2010fc8718053ee1ee552813a35ea550ca4100ea32504a0743218072e7a8ec112a4c84241332016b0a4f86e357e5207602310fdb54804321d0201)) (cond (Nat.blt j 9) 0x113513672f4a76a400ed865044e9f80f80ca806b467e6756a0db9ea6b05de818aa0f41316ba063c03f17fdfa97e49a83fae0e010feb848043d43d83a83803983957e53b81d94c6010fd1871ef0e284b953a04ef92b04d005ed6ae66d6fb6e913462a2ad12c5fa7e55f4061fdbadc84b8c36e612016a963f061a5dc8d8036e552010f900c87440448c3853a03210c601849653a0470c841080505d4c281a97410907a994c2410db9748048d405e24b4476b95ea2b0448c49f25b68ac11e8849621a07a9884241017819f9b85aed6c5bacb8d890cacba41e1dfc3f003f2a501105f36ebf9ac10ca754804c3406b75ad6bd2bf620327073672060c83dcd09b1c1c53016e18e5af0af97fcb91de9ad96b0c981d01c8d396b8f0f65a400a87470402ea11014402e9d0010600feb74804067462f6b15a70670f16e12b95fa2bf0f226b3ddd4c8432610e0106c72e73047a4bb6e94a4184a753a07236e9e81eba75290405ad62966e6ab5a10616b10eb6bb2b35f42b90ec26525dbcbec1a41a019d998182600eba630403b699c15a10feb94805efd5d8906f975b62b041c327fade814c36e952010dba84804746e016c1dec1d884201985b62b07b6d88641016996851a6e9798ac106584a621a051e729b4cac184a531a06e97b4ec1eba532907b4c84241076321804214c8601eda632904c9405f263773c (cond (Nat.blt j 10) 0x713654e811028c29505cc82810a6973ba2b0405384fa06e1ac012edba21904029480c14f7641f407236ed6621a172a065805b12d99bc183aeda32190698c84241c96da3b061258ca8101bf9ba0192576b2fd17c725064ec59d2c59a9ff4183532176f7716aa4792c4d1bb0ea41829c7d964a0440064324045ba592e8ec13406e16bb6fbba5432906a590ca41c7dba5a041d90c201edba2090559806f46be6b572d1726fb064c44f529d981fcc182b63a63c53116100c8742041a45ac1a88908e83fb1d2011cf9c1ad3945d05df1fae96813fc00ba535046ba32109043f806ee6b862d6af060c49ddcedca45d19a8bb45b1bd4192b1374a163a060958d0bc5cfc5f1d85dbc03fae5411a40606ded018e472667712e405b44e818c59448c7f905d482815290651c5c44f4fdc4a049c2063ec3eced458006eb6ac6b572416963773e76c0ff00532030713594e81c7d653a04a0c732080486ea1806e66b06a76b26ff1646ed0648c4bd1e58b18c92e4028c84c100d9842043cddc43e0a8554e187b953a04321cc601c4d873a04c5d482810c431080400ff0858d2d52bc4b44f406a76735be6a46ab7e833236800a543304d8c02a50dc16233e6d95ea2b046c7d954a05cc84a4412b0f2017ddae1a899b9bcc599bd5c95cadccdbec4d42a9b0feb988044f58ccad84d588dfb8a17063126010036e1c01 0x162c94a731a0406be0628021d4c60194a753a054c5882c1eda7529042f421cc4201c4da73a069cec86c101ad9dddd85d8c19257b46aa125008743205f8dfddbc9eb402e994c1353d8de0dd1b9c2c87cc78818227a06e16bb2a62f200752000418ab5b10d872080447002cc84c11a10660e3a53b21b051902c02c42c82cc06af77052306585ef5bb0dbc7b9af018a735ad93c5e9dfc403acc941474101834c96eb3b054cc018c84c117c06146a0a50ac0af0ae01db07a9ae018a36b20a2065ec5ee596e8ec107d01aa5da9dacd3af0639818ad7b73f76e67a100ba65504da079dad418a0281d904201103842fb236992813faa64b21b041a4f46f01a91d9483aa3f2064d9ec9b84d9078dac4187cba621090418e00629de86612c86c10e4edb210904bc96db2b051a8182606401d81ca06f9ab01d6e95042411b73ea019f5cf9de47b403fb2c417aa1e36b933c1bb6a9061d087706b700ea655051b519403fae9411f600eba520403ae8881feb2109046fc02e884c14fe52a3e20ad1af0b006c01cd99d5c81bd5e8ddc46f1ac8cd46d1cf4197317f6a2060d4186d67c0fec87804ce1e981928061e1dc9ea1ed8b881a003b6e4413230eb9848071f6e568155fdcf945fc2a06a85a0021d098127856e0a80a9a98432904ffce13f0c4321806994c8241ba65329071365ce813391e54ee8ac1)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x419b7064991981975060f018a22403ad8941ca6eb2b046d86f08941a366362e8281835d7acac1087c81e555944eb1fb1e613506206a01ff5cf1b98c062a068f29facac139a8515bb4e9d63eb2b04c94a732a059e41b0788073b7b47f9738162064f018664642773f076d062c0de18060d9cb07b06d018fa17d062d8ca018b4066bc18fe065bdbc02f4183400eb8240438402e084c10c982180546750a55b300eb3240403b6cdc11ba1b6cb6d32b049061e81b87d69d6d8ac11e0178ca7d62b0729f58ec194a721a040358c94167394a632a07b698c241001a2e5ac430feba63907fae98241feba5390569cc86982c16bf98c864198ba32a072eb98ec101df9c9dc89f8dba10b8984d8803fad9417ff6f51b506494182f3b917d0638c187d065e109c18631a91ab4af4ad1aa087321805856c56a1e75f82aa0c943180526a5fcba609046cc6f0029d48c1753a62b043d3f2e94a417c8d75e62b046fc5f06f54e98868100da84404036a500198ba53a04183c21b987c4d983a043e007707f26e81a853e060881836c4d753a07235d4e810f50c8320804c614828153e0c98318040060e832e952015b31b0943a62b045ac6c41fe94ed8ac14e1c4da53a0407aa3f52280619f72988241dca621907fae98a4162e5e2060bb23ae9e810c943080652994e811ae9d4ca415bc129085310807729cca41 (cond (Nat.blt j 13) 0x419b806688325c86012227e631af4a2a997ba32a04306ab8aba997a8ec12b80018b0606d07d61f194e81087320804210c4201eb97329046e8325cc601014a819a6749632a04938b0019a40c9743804a2fae5d0a41722143e870018a55250698fae5d4a41759632a049e432e5ce012c7c5d2588681739621a0421d042011021d0c601008743405be43c4053a749653a07a98c8241ea6532905bdc006091be021d0c201274535043210807a98c864101e8ce4403fb2d8100fdcb204c80b15412b4a211f84847e34c9b727a9ac17e40648d1fd6e7b72e8a410018fb4e90cf33701df4183b1c86f81e1144067c418fa4a6edcba6904193b2b80ad07d0b5feba52904077a15ee9ec91dc3f862ff00ee0fb03f721e0101ddc18350fdca9805bc46e9bccbec3f72620147246c7b5edcb629051f4184193301dcdfb1fe5dc018310feca9804187d061b4186b7630fec98804888af85e019720f2066ad1d039819bd2281bd22900c9842048a4021d04810b80fec8480419310b60639d1dc192d2aa4233ab1e7300255044122b06490026144c16b36adeda620907fad88241756c53d53cd8fc899061cc2810680043102045546b02ab729cc2416a2300214c4016a30751ec5b167d418320a040060887d81f47fda01d8def0182116a46c27f3a0060060f9cd07d01964061b8fe06f019221a5062f8cc018bc 0x12003b2e1015c03b72dc13b737d143721d20137336222336d26b52006185722a067d07c09b8300dc86504b98eb405281e266e271066e005373b337953306e001833062b818f106b889cc01d884010bd061c8df94b43f72d2010fdcb7804e81f06078183a060d10a5cada84183e081afd2fd3280710018ed062dcdfc1839064802a0892df194e81b4c653a042dcc82010b431080418ec22a0b87318040060a418e7062c418a80b40b7061a54982d5ec829c192a061b54b08c42e1fb83fb20a010fec838042e86c40326088100ca832042d949002a60dc1783f72e2014fe373063a0182d06bf819f846a60842416733919c28c3f71d201066921f258a8100c9742041ab4a96210907b7254a4110c54fd9091ac1d318868133fdc6ea2b0407b9061fc182053987c954a0418273273f23290fb821804ca8bc2e324ca81dc9ea3b0407f5062cc187d061e8d9418ba06bc036667ff067a828018354f20a60a106a9018e61782352c27fb53e2ea56c3252ed0018b2061f01873364062e41aef0b8721805991ff419e87f70fb8748042e1d0e0120fa90dd482810b8430805ff613298e8184c653a0403a98d412be2e42b90018a933b7f5065b94f0800b8744042e1d06012281bc0b8410804006295dc0aac1a76366069edcba390539d7fc196953706700dc96507b7258a41edc96390418b47f1401abc)) (cond (Nat.blt j 15) 0x10dcb84804372d5201060ebb2e98e41843b62b04d95d698ca8112e06ed46ae16d4c681cb5e63b040064a018b7062b17e81a2806e3f30700b98438041c0fe402e611012bf066d802ea1181069b43069fcc99bcfb69886410018aa065a018ac0629c1ab106abd6ccfe81a695f50688c1a2706bf81854139061bd300dca9404372a52010dca54804372a120159dac1875ca5e62b0403294941dbfec9a07b288424136e843a21b06e3729e810b9431807b29d4a413301e043d3602fd775ba6dc2b06e9b0cac12fdedc210907b294ca4100c321304bf8bfcc818900064d96841a375e3067ccf00fedc005fc104772bf9ac1edca42904ae4cc1af9af0029d49413bb3383302feb9fec7a05ff02e5042010dc98480418600fec94804032a500194c721a04cb8cc371f98ac1c75e62b04371d520100186a064a018e30f9060bc3d43e1f94ab83a0196b3c19e55b557300dca6507b7298241edca629041a263a3063d4c89ac0addfe81ab73ae0fdc848043f71520100ca8420439c3f72e601060e82e6152010b98408042e6106010fb984805a9a131482812bd423068c771798ac12ff00183c063842e8193d0e70ea062814fc99140e41bf081866068c43061896b5695acccc56ccdb0cd00060ec18f90e6061ed4e039ceacddd4d88640060e818f8062bc3881872064ac394187a5370e653d06ba41aeb (cond (Nat.blt j 16) 0x11bc0713be4e80cba838041c5d4ad82c100ba623041c5abcdf0190eacb27e7c8a826e337a4d4061e40eb753290402dd4d41061e3adcc82410019e5630477063801ae667206a901a300dcb838041c418abecba629041c9200ba8320402ea10813b583a621a05aac1c4ef4e849d150d98418047fd2d3b2dd4a4110029d4d41221732a60b04186d0262dd4e8184b753a04260c420109843180418660018f8065c418f5066d82bc28819f9063841a818ef3598c18eb382a145ef066a81b6a621468062c41881ab706afc1a71069cc1a751a706e7610d9754805073e06fb032e0860100b8421049067f8180184187aecba60904e98ebc1dc33b607f4b54a90fd9848040cb4e62b04c0dcb4180506d482817780984108040066ac2901dc19ee062d9f063903fb2e601637062ff73fae68107b1d7897d01aaa069a01860170dcbfe6b04de528ceb003ae9d41377001961066981aa31c02e148c14ae4723a9375cb5e62b04dd52060ec0063b418e2064f819a35bc063e41a38065dc1b37062e819e20679818ae5ee06a918c01a3e069881bf033f060d8cf821d442016bb2d88641303e6152010985108052a11b09060d859bb72d8641edcb63904db91e032ea1201a75b61b05d6d8ca81843a62b04ca44dedd798ec11b3001932065dd890182a0984308057850a018710cb8548041a76068d019e0 0x1067bc41274e3066a03e96bc4e978c88c7c41af30699c1c230d3805fc69c6a0197a56706d94d8c5cc6a4182184c621a052c85d5ce81ae000196e1fd0819ac66b1250f806ee83f87fd38488419a65ad5e11380019f0068ac4903dc1aea6bc6b867606ce81b3406cb12f5e687b01b6e06498700cb7650418e1527ecb742905688197f069d0372e0a010b500b7540041abc064d018ee0760754b40b53fb424063078feb6219050a82c01c733e10a8001967068958519c01b266b206cb81ae406eec3f83c47d8192c3f62018ec063912069c13b03dd8f81f87d02a5c234753b62b042acea818e10e00e184a532a0729798ec100e6325048f3f98c824105321080418b04230743e00019be067f819b96af06cb59a41aff3ef00b75250402dd08414ae3cb063dc1b3f6a906aec1bb20f50e800ba87504fbc2bc8f8600eba65048cbaebf9ac11e1065acfd802e9508126b06ab46fc29429944ed0690d9854804fecec80064e03bc38879c03b2e8414bc4f00e7001936067d18fc21d4c201181b3600fecb4041af367f06ac41ba80eb0be1e3063e418b5062e418b1069ec1a3d4b90e462b06b18784824884014c80413772756ea062b8250c82010ac0ad0dca838041dc1e9906288187e61fe100ad3f30019ee63906bbd9ec1aad0e70ba068c418f90a20649c19230650660e062764a062946d7b72d8241))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x419ba069ec1a3c071067dc9b019fb071b05d059d5894c01a21067d57f08f869c1b606bc071c0183406e67c6b806ba94b1891898c6c1916ecb96290491bf00a6213041bb0064b3b2e88641067908d5d0ee8ac12dd2e58e8123467da96321907fa8c86410fbcb6ea3b040066c419b4066f01a31069c81a05ad49c19ec263067c8195abd48d7f44f97cc5f88d41b37539067e1acd26cd6ad00b974204b067b59c81ae05fa0db7548041829064ed1d90b0900b75310419b5a975329041b6f0d875480402dd48c1673069801c200facb5ea2b072d7a8ec14effea320904183e063e87f80066a81a29068d1e1614fd067888e419e86da953e57cc4d17a45d08ac1b2d52f067b9aa480dcb738040372e5016a100b9732041c3cecb952904d1aa7fd069f463a04734783b5061861f254e8174b953a04183b1f82e9063c4013a12d522fdcba2905a8deec0068a4197e066a419fc066841a20067f81b6e544e13d019b9230066fd267c4f05ea1700cb72180418cfe819ba63f06ab4196512a5bf16a5f317a17c17d00fec84043fa1d2012311ff06c85fd41a75523067881c2f070f52f9385edc03a90941cb4ea2b052ad8b59f72e7a92c14ac1680dcb74804372d0e014a274b932a052a91951a8db4676306ba46b00372d9810843208076dba8ac146343b621a047a0000ecb650559d8dc3f61d201001a2e (cond (Nat.blt j 19) 0x100eb32705ca55c55f58dc9d8a901cca841add259468179cb01a71a65b21b041b2d3b3001a33068ac1bf8009742304ae444a41a906e0be069a1c9cae8784a8d94f28ac13ba67a06de81b7429556c5cb749321a04c27b5400689c1a2406abc1aa606b06fd02ec1a616e806cd8ad81a657242b7072d86f86c5606bb01a31074881bfc46722a1a666c672674073901cba0dc962804365c8601068071fc1ba600ec96504025d0841061f037255201ec62109041ca806dcb73fa9a81563c94ea2b07257a8ac152d0dc94180437250e01063b55c95ea3b0418ee26e0d8741804371d0601262749532a049b19a5d3298e81743ca2b04ed09b41b614e53a784dc93a05064c8281c93ea2b040067bc19f206ac01a6f2a10a6068c1bbd600dc984046ec2901a2b6b206c80a846a05ec1bb00636e2068f41b7240e2dbc372ffaac1fdcba0907f72e8641068998cd8e58ef72fa9ac11a30f7401b6275cb62a05886e82c106f90193c2664b926226700b6535058cae86c13a9d96ea3b04183d4c00679c1a642c1e89d81ec1a256e4277071d81a2b33106098d881ae806f801938067dc989880a4b5776263ba6321907facc86413a5336001aed0dcb988041a296e60019e206a809c41d81a206bf2721946b3068b81b675326bd53106e841c716bbecb9639072e7a9ac152722f420ec97529048e43725d2010019bd 0x5ab81a8f882e1b0694fa2e82eb2e92ea7c0069d0c8c4a01ab241dbd78c1d277e57710b80a423e0718433240b40b50992bc68ba0ba5e001a7b06bb81a731270b9621804c841ab039db57842cc186d3f526176b0b97218041d247e20b54eb2280b44ac0b9743806e7729a81065a07075cbf8c8424132e531a0772bf8ec100ea537065f28ca81562001b27069a4be03f41aa77662f95b0ec97539042a81b390fb5352e147e0608cab4d9919fb25cca410b97318040069941b23073e1ed82a43e1290bd03e41aa37622f55b527c27d069bc9f8ad90e02a01b366b2001aa8061ec1b653ec3eb001a632f21e20f7060a81a7b1fa073eae5b28ac107f07376195cba2a041aa53e906d88fa00068f41a68069801afe2ef0f4069f9cf4bc0290d06ab01be168ec92e81a7a72110adcc0f00b206700fd984041a632b052c1cae168b67fa9a81001a65068f4284bb03c41a7b73a2ed070abb25d0a410dc973805206a9d54b506b2250f8743804ab8abc9a9cd56a4466357d7325ba8ac1790e588681001a3f06ef12c43ac7b81b28069bdff819a437c739651a04aa01ec1cc19dcd41a7a2c1b373bd001a3d068d41ab206bcc1e4b903a41a737322e50dc9638041aec072b9306a801bb938e981ce300a6321052b418c7f41c201ea5212aa52225481c068df25798ec163257acec15a10f87548040398c8c153e)) (cond (Nat.blt j 21) 0x4ca0ca41e5e941e93078076ec196b06884fe4006acc1ab006aed4b459c1aed77406f88d881af17b036306ae43dc38c9f50326065986076881d09ed9632904b070d5e8de841c231620db874805a9803f6e1017ab061ec18755ff5f306d6277b37af00db966044b41c220ed06b8d8a1ac0006ab81ab006db01ab42cc841961071ec19270f233d16206bb1eaccf81d7b0b7141d8c82010753208041b41ab0ec96329043f5df0006aa81ab206ca41aac0ee31490ce44f81ae87a733a181af600965350403725901779a963209041bf813752c67c57fc65ea3b04006a9c1cfd070a029040ab195f54a8006ab01aa40698c1b2a06c841aa606aa8ccc4e01ae27a10e80b426e071c418fd193f8cd08ec8baa55042414bc0a22bb0aa77e7745f206bbfb25882410709cbe402e588c10e60be32e06fd860aa067c029c018c80c1578525001a7f32e13306af5df0cbc8d88a41d320c9621804196b2dfbc2ec1c6b0e20ae07d26829bac2c83841901bf3063dcbbcbc0bc43e1d06016a610bd020a6067b028c3cc013023322642e653ba2b05de8bf40069e81b220be12d00a984504ca04b41ab7776329074a8bb4bb9d064da50e886c13bd07d0679727a95281fea5209040069f41a75069dc1d287e632412906acddc82e42948fc20b21aa4ef32522c06ab4183c0a677406ae4efc18b406dd81aa53fc (cond (Nat.blt j 22) 0x1060841b3206d981c23001b2106df01b2906ea41ba606b801bab0a357b2f01b40a93b01b506cfdff8ec4ae0aac1bc1b41bad061c8186a073b01b6d065e149149526a667406ce4d009543505362e066d419ad758c1982a54c4241fea3109058c3e8c84241064d94b0ca01932071b8183c060e373ae5a8162366a2e573f1979432e4ca01071c3ae7e8ec1b65ea3b0773fada81000372e4416755ed18006bf41b7d2ac27f1a9199a01b2d734077076b0be59e818c1841ba107380186656fb7c954a04bf19891f83721c60173600edc870419a1632635064addf54bd78d7fd9c4372e1e01001af806eb81af006abc1b7506dbc1c9e7018610659cdfc6901b2e7ed3a006cf018390087544041da65692a60682def9926e281df4a9543190419ebba5431906a590c6410eb7f3c9eba5a0437190e010edec95329058a58b018fc0fa127b95ca2b0436e54e015f463e621001b6b06db81ae606e941b6506cecdd45e81b247e3376060dc1b327b706ff5f070dded4372592010b217806d060b93a13a4193c401d0c42010096431052aaa58c42415f20063215057cd6e52c41dac0dc9328050d1b00ec93505da803b21941ec3210906e53a8ec146687cb94a043070b9ffb6ffb1a815f40018ea063e83fb2da015e9001b7606cd92c419745e70764318051f4006ad4d905a41af37b2365072883e4361d0e01 0x1f63210906e9f58ec1621a75c62b06e7b29e81feca60907b2bd8ec146398ca32a04006dac1b660709df5ee6d7c2d3694e81b4d753a0418f25ed469a53c62b056a8b801ae1001be406d89b0708dc06fb4da01df8073981ce8073a81e22076fc1df406dff298842415a4621a30b04182406180183c3e4071c9aa8bcc58b67b29a817ad00feca507fb288641feca30905a889215e9b0f01a256b975ca2b065d728ec1071f81c6a078d81a387fcb8d974a04da82e10c601066f93a818e85714f962834e4ecb4d973a04e973ca2b053c53bcdc8006cd4e072f6e5b28ec1072e8ee04d81b717f807199df018a8074904b8e82e5328ac11dfd41c635625690db94180436e50e0106db95ca3b041a24068984f0e984e84ece9c1e347a413e3aa071f9889392136e4e8113fb93ca2b04006fb81bad6a00a036036806cd1dc57f818bf068841c714ee5355fd0b432180654f28ac1b4d953a0400c1d29002074a801be076e4317008006ea01bb112306ed4187a074901dbc32c001b2806cc01d6c06f986ecedc6f01b6606094ee16882a81dbf2061c025d500116b12613706316aec9520904bc01b72773072ac39019b70c58dffc5ad9b42e5d06016741674f806080cf8cf00075a01b240a63b31b806d8818213b410025d91c11b6009874104599e06db81ca70a216576f06ce9cec4c8bb0ae4ab0ebc4cc1c77))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x109832080450db843806e1318ac12ea2e183b721a040438721a04ba4250c420132d4f0b83c62b0436e0c601002d40372d941463edc6109053b93001c3b0b20b13bf079bc192d079ac7e57f14dc7c1fec1d313a60799418bb1f21ee001bb8071e41d38074d018e453600eda65041d790688cb90300edc6105fa0186c073a0006de42bc1c760ae0648c18e1075dc1d35533068859f01b61368062bdca136fd06eb41cb506dbc1d7f078b01ea900a852704018840c100fec65059fec6109059d8a4e562b43906cd59a3b6e98e41665821a60b052a8194c8436e0860126fdbae63b052aa12e8ca810d9821804be5d8ee328ca81dcae63b0400a1079f01e7eba5c61b0402e948c100ba527041cb1a21b60b049e40070941bff07c06e8c1f41c64079ddb94036949413a8078e01d28074a81dae06df3b72e5a4100cb967072e884241361cb621090402e94941701df4073f41cfb073e418eb062a57dc9d4036989c152b2f23616ea2f35b1074f9bbc19e806799b9998c1e74069d1ec01b2c06ca9d91ca01b280b9821804c83fb188641072f96ad8fccb40372d0814a02143019f900c6320051bbfb298e4106af6e3b29e8100a7212069d70cac100ba725058a0006fb81b7506a06b070cccd019bc069a929c0210c8c1b43c62b04bb019be36906bb0cb02e60c6015b662d4a0001c2f06806ab819ec462 0x1069fcf07095fb41d7bedca63905700dc94204e9419e15e532886812f30aa281d3266700db942041beb0610a4161328868184ba21a043b210e0137c0a562b6b7533626336741a81b80077dc372106010db8418061328ca810686273286b306952f331001c21b9da54a04fb0ee9b9c0073a01beb121120069c54ac1d002a084c13b600a72130419fb0bb074c41a716ec06ec4ee0cc9dbc1a6d074dc03661101327581e803b65d41d9eca7a05b8418d4a7fb294a410ab0d94108043650c60137c371dcae62b04afc032e88c107594ba21a042d855f906fd98c41bac075802902dc2ac021ec41d2d001bff06fe83cc1c760f4072ec1a01eee078062079c41d7a075d819680649818d5e1d881dbc76d6a2069981bf26a46e1327073e819a606e981bb44fb3ad0db85480418f307c07adc1e6e781d250dcb94804d9c1ebfb2e9a4107b671dbaec6b041b7a6ad06507d6ab6b46bb3a60aca75e62b05a8880cad9ecb7a05ea81d26001cb40ed066859f17ad3e01a3d06fac1cf3068ec1dbd2652fb94b753a076df98ac1dbeca7a04c0b341cd836610e0130734bd9ca8bb41a7d001c6a072bcdf99edab01be6073b81dac2b9330b85c62b05e8ddf4bacceedd718ac173223edb7ea2b04a84b721a04bc4c813bcbbc1b3c2f0001bb9074bc1a31076cc1a33065dd9cad4f18ac14ed5e098db53a06536d4e81) (cond (Nat.blt j 26) 0x44d16b80074e45c41c7b074885c81c3e6bf06fd8fd01bf272d06b91cfc1c2442b7e207c8001504041841a60b041bba06df82ea10e016f00eca84804e07db81bf806a9819f80da8218041d7306daea318ca81071a819a43f752e6210f85b706ec04954c1bec4901bac06b814c4016b0728019ab070fc1e3b3a74350ba8418041c68066b01d70dbeca8a041bf30656e918758029d048106ce81bb237952a20ddc1bac24a32d2c1ba830d001d2e167722ba7c62b041c7b066981c3a078d8029881812c1c257226e50dba43805b9436e90601401b3506cc40294808137337e781baa371524fec6309041ba5ba5c63b040294c4813240dba318041b7eba3c62b05068c8281004e81c64074881cbd07184369d520100eda7505599a981bbd3bb06aadc981beb3f27a907b9c1da30759c1d3f070dc19714215ee4233b5a6b940a041aa84f306cd81f363e30e45735a3094d019ec06af83c43e44cdb9c1a34066f81b7806ca01b240f03f006ab13f4006e8c1ba15300094104040135073f04d01aa73680759c1941841c1e954fc3c6e9718ac16b40cfd9bc6e7729e81074e40073e44c41cb43e8503b8aa9bd84077d8fe8c8c1c307f0074e0506fc81a0ea8180be41b36df98ec13353a585b732a041d41b4cf4db14eccec1ba833c001cf606fe44b94e428903e5441a2b0eb2a7075841aa16fc06f841a7d (cond (Nat.blt j 27) 0x1431edba619041c6313053e77484ba73a050c16e9cca986c10a794b732a0401b5075f01eb1066d4032d88c106be01eb207ad03bc186e0e4fecb61907fb2d8e41061d0ff90816a29cad86c1843a72b05c9c1dd4d4ec5ccad86c15b157d068c40072d06b81d751ad071e81fb40bb58bf5706bf01e34078c01a22067803f81e7e079d81b2077b3e10718119c19ae13707d8141230738d5779070b0fe54f0ea41f3a7663fc0788018703ab06788de4dd419f85a400b872005c86d82c1dcbe63b040369d0016f7071821b60b041dff070b41aa3068add5b65a2387067ae129c868184a732a04e80f8e0e9c86810cda8e9c1bfe732b60b0406fb18ed4ed01bfa001d6a1a3071bdbc01c23077d436a10e013ee543a41ae6068c2a32cca81321b60b05cbcd919f97ae635d4e810e70e15b6a83b62b0436a0c601001cfe36d07f3a506bb028dd8400ec062cc1937076cc0074881d61179072801ca317a0a72e907e800298844100a65150419aa079801aea3ab077f81daa0a80a4071b01dfa0e872d07c99ef41c32070d1fc419ec077f01fa000a6415041ef64a307ccc19f10ec1247620b20637326e478029d5101441bfa06fd9e3f85a340c531143070801d7c1019aeba7c63b050b5556e06f840071a1bd1bd41841b62001cf5076f41d79071c419ab43b3ef079850ac1ae356106cfc1b7106ee41a6f3fe 0x5cd87c4d84cdccd8d33b001de1076a81d7b073fc1de01f9076847e01d2e341b01ef7074b0dd0e067bc1a2507bd593ea06da51e01e7b411066947881d3a06dd4698f00ca325041871067813079b0036e1081060f01cb300dc84205be81e2c07be81dab071c15e9ba01ef80a0a01c386f40032104049e00210c901859532a0402590d4184b963a041aa707dd1c998ca842c172cedba10904798cc0cda132d8e8132b007b41d6f073cc1db4073e07b01801ee934ef81b3d46c079bc1eeb0748041419791b6074b8193b4ac0799c1b6926a1cdb06001d7d073c81db31ec075b81d721eb7c1ee830ef41b3c17900ca621041ee90788d1a81e6d073f83a1d5201073fc032994c1065d46c81d2a064f4ff06d419374a80798c1b6507bb41d7e0718d5b41d36061dccd41aa17e056e33d32ddc6ea3b05d718ca81001dad075a01cec1e6641ee218edc1b36465079a01ee4073e4d841922065804ec1cfb0749c03a994c100ca6510403fb29c1e6fca5a0400739c6fc7841ce80758c7801da8501ebf073d0aec18bd060981c7d060e81c3b07af41ee107fdc1ef800dc98004037261c1072d419a9065ec19419bf07bac1e2b075f01d2243efdc6219044ccb00da942042c41f3c0798c1a3106cac1b2d3f942f0fe98480421c842014a3072ec1cb900cb942041de0071e83a03d06772332070e01dec42e067))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x1068d2997b0ec12b2859632a041daf06598eccdd81ebe001de4076e41db5074e41dfa233076ec8c82981f3107598eb81a2107cbc1cd0901ba34b207ad4de41b81ea732d064bd51a407cd41f37077a01cad5b72c182a06084dc63a056dc18ab067e81e6806598ea9c07d983fa15201079dc1bad07cac0329894185eca2a0617728a8127006d8003b298011f607aa4e876dba8ec147a632ca1b04dfbb7284241681c6873f766001dab074bc1df022907c07c9c1d3c062881f250693fa06de52a019f1078fcb064f4e841e61065850f01eab37810dbf2e5d4a4176c37f062d0ee07cadd728ac1001da8077b48988941981e3e20193e43907907c88fdc1b763750a0e81f24074e51b003b72cc1062b403fb2d417f41e5d6c86c1feba21907b72c8641062be5d72cac136c001db0076841d251ff077981da51fe07207bf41d32061e01efb7cfc01b6f47e0679c1e3507a841e3758186407c8c1db4071e568c1d341ac5d5066ac7a01d60065cc196f4323771eb13a501a27129975ba2b0435a37f536f36a0eb974804eb53cc0077901d7e074881de31fc076907ec7e81bc40032100041d303c1ef9074b81860401a230689db078cc1ef73ec06dad1e81e7d4930669c7901d3c065bd0b81b771a8444061d019e3581e6f141cb7181e310a0bd1841c756ed0a0a4282736e569759531a049281f7d72f (cond (Nat.blt j 30) 0x419e0067b18889815ad2ac37260e0137f260fec952904a008532105cc09c41a7d20eecadccf42e54c6017b0839621a0594e886c1a65310905e9818b90b83108041ea6b83da2b04026d3ab07bb0bf57e4038c0739418635e923a0ec9748057981c28d96ea2b0418b7001d70078c49a4b268076b5b95da01cbe2f40a180254c8601060fc186100a653504ba56c81d75ba6320907e98c824107f9c1ef207bc019ae062fc18ab069c81a6e5f0ed96209041a2d4fe7ad079ec581de9e848f0eb372fe9ac137f077632ba0b0400c1d737e5002077954e40077c41e27077988fc2cc1f6407d881f3e072e81df5075cd79018a533a073f0193c07b07ad01ac1886c5806be018375e506d1c6b01cc33a43a1069a3b72e8641001df123d075901e25077801def077901d6923e0b107d881df3072e17896060d578c1f3a07e42f06ee81f3c075c41d41bae4bd07b8050628c1cfa07907ac81a41f60338064e81806bc6aa132d8a8100b621305c06da019e82253b03ab3b7068b04063901a660a1a1dd01e742b924df81ee606dc9ae419eefba32090418e1001dbc075801e21077ac1de0077b48e48e81d650ad07cf81def072d16f92060c56fc286677206bc81f38075b418b307cd81e90ac1baa4b9068881e7007af0ea41bb6079c8cd0ed4e808edca2190488c0328c841068a018e4fec321907298c8641 0x12bb07cfc1dfc068bd3b81c791e506ff41f6707d941b3566568f8c1a81981bcadc1b81a1084bf40076901de02ba07a841ecae41e3c00eca3204a881d7f00ea834041d3806094853e0a290a07bc0b06a881abe06ae01ae6061301b60077ec2a4d27607e8019315a06bf07cf9380494187cfea7529041db56ad00ea734041ebc065e1ce988681075d598c78c197136dcf28ac10ae52884b731a053813bdaf81d2b001d7c076e01ccac81e79078d0ac402a148c15370a1f5cb003b68cc12803b7254107b9c03726081069e01b3206ad01aae06af17984ca2b041e6a077c1ad01f8032989c107dd019255740a0ac1f3200a6212043e01da90eca548041eb0074a89a01d6a7f7061b86e1a82e1728ac1065ad8dc6cc19654ad4fd83ba21a042886812d5391acd2cc1d204b4001a01e29078e0a9c198a99c881d7d47806fdd0a985209041dc1f2a74d141f3006ef01be80ec9638046bc03fb2541064a81df5077bfee8842410688c1aab070ecae802a22a106306107c981df526a07cb81afc06d989ac1f785ef0778c19f662c53b7e110365d0e015fe974ca2b041cf636f6ee5fb071816063b00079981812c81ca15ff5ed3eb26b2707a70d97318040780372e00106992e1328ac15b426a071f40077f09e41e6127a6c1da0641d7046b06fa81ac1efe00985230661728ac12f95e207fe41f2407c881af2)) (cond (Nat.blt j 32) 0x400bc0ba06dd41ff1071f41fa5776063f19b50f4007fc108442ee33c060f8bbc1cf4419520a059d402f7077f82e0be02879060d01e3b06b881f30069b0ff41b7207fb8ffc1c2c07e88b801a66074a052e343eb97ca2b04bb8bacce4183b4292ed073c41cf30a4850a19d018ef42b002d81fec06af81e98b4021d0841001e7c2f32f207bc81ef406db81eee068f179c1afc43142f07dc81cfc002d0bcc1df92f20eca21804aec1caa76d4c1fb606e9818a1403ec2078d41c26078cc2ac1abc06be01a3a07ca8ca41c41f7c0a2c01c2860fa01afa066801e3f001eb82f02f10b20a2cc1f7707dd41b6506c8c3881981fb9065a8021d4981072e1d69886816fa071842e5d460109753180418ba5206fb075fd6981aed98ca53a044e48b9b8819ae67a1fc00cba53047dc394507cd41ef1279077a6d3294e815662a20b43208050e1886816ff27d2300029c2a01fb70769c1d7d0db9818041de61f594ba53a048ac8a01ad3c93a60ed8868100290b8428dcf8028c8481103728860106dcc1d636e8105002841daa2e00a073b415985072d00298c8c1581b71074fdb98329c860100a732104007d07b078f81e6d07a8caecaf1cdc394b1018f42a5064a10ec1c740c1db24ad070b019419170ad07d801dfd068901a302f34ef081ae4078a41e27065a819623b206fc81f6606cd9b070777001ea22ba (cond (Nat.blt j 33) 0x59d41b2607dd01873062881ab66a7061bfaebf0ec143f0c842413ae5f0cac1001eed079803e4ce81e7d06c901f720a59818720032105041f6b06d858072841832dcb32090583f8a65cb3b07b2becec12fe001efc078eccd03d03d41fe16bf4a1075ec1e7806bfc1f6d06aa4d43a56806ebc1a7d6280a3bd6ecc841ffd1144c182e87dca5a041cae0d87218040078e01ef93310f10f233207ef9af11f81e7506bf01f6a06a99594bf81ffa07ef01c662fa0fd974804ff50d828eb06eac1fbf0a2c81ea006cf45064c803fa8d41072a8fc0fb199cbec1c30141d6007d981865061b018745d9e43b2e6201fecba390400ee078cc1ef40ed32b32c0ec07ee5add1e41e7006bdc1f6506a85580be41ff5071850c82937072ddea01fb707eed1bc1bab072e5992e1f696c107d881861061c01b2e472467247200078c43acca43a8ca81a7306e957f81fb76b507ee428ac079b81af507d8c1a7f430070fc021d0d81541f60060fc18664d1470301d7040365cca010d8732804186c47406be06fdcba39051899c0c86e82c10649e5f2cca81dcbea3b0400e232106cae5f2e8e81071a9fefecc842413e1dcafb3b04007ab41eaf2fe078942fc1e6206ba41f37069cd0901b7907eb41a67281f35060d028a0060ec819194015080410085431057c01fa7070c41b23063d418ac0043203041ec2bdedc1b24 0x4e8c58ce90b07b9c1b6e575282962009852705aac29af062ec1d2306691bb41aeb061f01820062965ca3b04ebc29ac074b002a54dc1066f1ff01fe106f062d01b3106cd7597a8ec1ec9fa3b04fa41cbd87c932a041ff86711b707ccc287206ef01fba06ba0bdee318ca813b00ecb96804eac5e4eb0007a84207af81b6507ecc2856001e6207c8c1e6613907a8c4ec1ea037a37907d85fd428f700a9651041fff07ff41ffb06fc41bed06eac28212e90a1a4f0a1841c7b071dc02a188c1073a802188481065916a88ac1e291fd63007ab0a06ddc1ff13e4dc6e32b0485f8064fc377200ba63304c941dbd5e01fa07e9c1a31068ccac0ca01bbb064c08adcc08881dbf077fd8b41f7b06eb4007cec1e601353732285ec073e89064bcc8036a106015f7079c6a318868107de01dfc1ff0dba818041fa3a8b632a056ec036d36e07cd81ba10a0dc1ff3077c498818bc5e7001f3536d06fa803b18d415e584a632a0488418b95f0077c0012c12a36b7e642700e632204600fe6350403b18dc100fe967041aa51ac001ef91253660a5c8187e0c1c6a13242200fec3504007bdc1e6a36312412336407a9c1b2e07df02970061f01daa06ef81fee07fc01ff206ab01ab86ee418dd1a5c4b02c1eb306dc367ae9a811b28c84241321a20b0699728ec1feca20904c9c00fe33e0fd06ca01f7606ac918c1cb8)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x16fc068901a2200fa41d2cb96ca5b05dd14bc007bc41eee07dec1f703e63e81a907bccf9c03b724c11640a1cc1f3806dac283b0698c032a58410a1a81f2706cc07c0036e1c8106cd41f2866607597b728ca4106d99d069c81f3106fb0032e8cc15418fb0a685bc04d41f3607f8d1bc292c06f841bed067ac19e6069ac1bb12c36dd0e01572077904076310805cbe13658e81066e41da2073c86a0007e981ea73bf5373eab7c953a0436dcc601063941e2fb75c92b04025880c1fec92090403b807db01ea107da01f6907d841d94c2010a5d9b941fb8069894bc973443f3ee53900b97300499ea59442410c1ce887b653a04300ed01d8df81dea075d14e54e81822731078a8074b653a05ced9468172e7ff0789c007ae4eb85c4ebc5bc1a2c631181d6c178067f01ce25650a0b000a5f81f371873ae07dd85c05b819aa430060b00150c841066910c428f706ee019e707aec1e26068d81ebd0689dca81b7c06ddad9728ec107f8c282906bf5496dd728ec153c52374b621a041d67560067dc0081eb5064e0016a07cf01eaf079c45a0ea05a429b50a6cc182406385007bb01d332419e43c1d29066a81a018a26f320182606bdc600dc870041ba206ec9af01a3000cb933041ce528282106fbdaf8780287d06dbd4e41fbd53706bdedf18ca810db7218040165079b01f3707aa81f2616407c841f35 (cond (Nat.blt j 36) 0x41c3d0a3cc1d7d069ec286107b84196607cacce8283d161075e4183916016736d623101ea138187763c375fec620907b6d882416a037267d007a41c3a0a6958e0dc18c0720dad8b09001faf07bbc1fee1e807e42713917d075d41c3906a802bc28b500a96330429fc064904d03a0029c80c1081ee50c0073981c36071e0286e0a0a8ec81f227216a03bc0c7723001fea1e4073941c350a3ac1d75069cc1c770a680283907ae4193e07c8c9158ccdad8ad0e1d468100ba83004d91896e3295281001fe60a7d418fd071cc1c310a39c1d71069bc283507ad4193a07bfc55f7075b428a5079d4c61c828162f0ca8318059b019f61403fb06ff1ec9ea9fc81abe00fe828a1060fe52d94e810a1b0ca5ea001ba3f8621a8b653a04d89992e3194e817a566b001eff3f407ef4fd59dc1ea8069c819e309e801f370a1e81c286b90a2f81d68001efe3f33f51b607df41b01efb07ea0fd01ef91b407c80f172069c41aa36764028a14a10a1e429b307fd41d75075b41f660096321041f3707d841f3572147b7294a4106dd41b7306ddfb724ca4106b0a1981bfa1fd40190192a24293b06ff01a7a06f80806c00cb95304406ee4282706d84a6403aa4d81068a168003a58d01068ed1076c4f001fa11af1ad06499c99c9dcb81ae8077c0ef613254e8184d653a041db0072f81a380018c1eb307de41efa 0x107b8a9d3086c1379ca7532904ddc36e9d201062cc18b994a651a041a2c062e8019440c10a2dc18bb76c3e3a73c61b06d369ce81001f7022946a4690e10a3b01d30fec2109041828071ec2931062d828ef07cfc1c2506ca428b507e83b718ca41068981cae28286e3418b23c1eb60b943080418ab94da73a0418b2a73c21b0418b3001b22d8eca7a0419670a2dc00a0a51881db46752e80c0298808160ff4d981aff0a1e4007d981f690b746022107cb1007dd5b881a29076c81dae061a818ad6f606491c2e506bf81b203fca75c63b041ca55825d4c2011720ba7418042e9d0e0153a620a041eab078f59ddbcc19e3b9da74a05af82860066c05d8e89d06298afaa3194e81001f2007cf90d81fff1f843743807ee82c07e41c38073a8183f071a81ab10a48038028e6072b028bc0a2f803b7284107c9c1eb96fa6f9dcaec6b05bdc19a3179076906b01da8168067e81f6b00dcb6104183f17900cb653041881c590a1981c8e083d900c1ef40a1f8283a3e207cc9bf1ac01ce84c19e3060fc5a0186216916b3ec7335c007eec2a82ace1741610a3dc19310739c19e2007cc2a50c81fb40aa07fe4d8028680a2e01c640a3e970a1901c01da466536233e176fec63290458c1ca500a320304c1801d4c401061e4183ab75c63b0419bd07a9969ae1728ec1669edb732905a805e8007fc87b10ac1c7f)) (cond (Nat.blt j 38) 0x403b698c1002836067b0007e90036a108100286700a98470400a8852ec00a1e8cf800a0ec4ec01285a800283400763100400a0f00150c4c1009b403188481004854d0026800a210504007ec129c28300ff26807dcd298286e13036e06ef419f407c9ccc81a6272906bb01f630a5bc707a9c18f20759c250c86010983218042068b5980c91ca46f81dbd25cc0fb4ca4a062f028ab07cbccc828b707c8da801a3d6a200286b07dc0995290bc4dac1bba07ee419f107c90cbc1a3f132181ce66f33bf75b621a059f1ad01b3d83a751a0436b267f07be000a1a12803e09881f6d4a12ee079ac1c41ae607cf418eb06194c9446bd0c1d1a899941b3b07be7fb2d82412fc00286647f068dccd41efb0a2bc007e9c8fc3d8286547d7200699c1a26639722a83c62b041d27068b01ebd661061881a3573507beee77212810a2b828a232907c9800a1883c81fa107ff43cc8f3fa98ca41074b018a1361eda7329041fba073b41cf166a37c6a23b1074b41834063ac1a28079ece8418e4079e41eb900853120418be0d98318043fea6209041a3f077a8df4183b001ee507b9cdf018bd001f7d07de88cc1ff60ec4740a7c41fc1ce872d75bddbd81ca60a4f01d26073b028f60a3e818e1061f81e4de828a6cba7529052074e418322d0a75c21b05ae09663065d8dd59ecea81d260a398182d071068841bae (cond (Nat.blt j 39) 0x1016bc1ca3016bdbb405ae064e405ad073d805ac073ec05abdcbec2b0405a9dcaeb2b0405a7dcbea2b0401fd963ca2b04036506db4036406cac036306ba80362063ec0361063ec03602b800cfc1f7e00cf81f7f015ec1ffa015ec1ffb015ebfb254e41015e3fb2d8a41015d4192c015d3b72d4a41015cd1e405711a0015c4bf0056f061f4056f0a29000a1d028b10028fe0a488056bedcb3290405691a700286f0f10028f90a4c801be567137006f43b401bc0a1ac1af50028ec06cfc00a3d019fb0028e806ce400a3bfe950ca410028ed06cf400a3b32950ca410028ea068ac00a3a4282306dc8053a524014e0c840537edcb2090405361f8014d3b7288241014cc4a800a0e018f10028b7a9752090400a2dc292f00697298c824100bad4b039002ea52a7ba00ba419ba00ba01b7500b9ca9802e60a2e0182f00282a0fea9480400a0b5e9800a295fac00a3a41aba0028e83e80028e7069b400a3981aba0028e57310028e46780028e306dd4007f9cde8007f986a0007f94df400a2ac1a3000add7f002b61e400ad832d8860100ad03a988601005a42dcc86010059c18f600598a980165069f0016406b8801634e6005881ae2005841b2200287b131001ff212701398b8c04e42e1013912b4007fa42b4007f9803faa501001fe9761001fab00dca8604007f8c1a39001fe242c001fe1 0x419660a1a94c6c82c137a97cb53a0400a9d403299541201f2007ca0293b13a076f82a2c075a03df2994ca412bd1280a1ac2920065bc2abb0f8076ec2a29071fc1df1103a0032884c107eb81b363eb975b32b05cdc2980136076e82a28075903cc2a70065736cb9753904296a06ccc2a7906fd96ec2b0400a3f01e3f1250b0001924064941ce607007af96ec88401f612f0a4b02982b680a9c42a6d0798c1e3f077f41e7d062903f41deb1b40e81780eb1390748428c1f45c428e10abdc2a37430241eb10ba7e90e00760a7f41ca7078ac806698283b0c29f10a3a43a41867061a01e7f068f418a306f0094314041a32068d4283c06d068c000e9073fc1ec1e290a2f428c3a81bc1ba7071d41b6906da92992fd2aa129d468184a731a04029d0c0106dc2dd7086c10a0dc1a41a13e94b400608018ae0a0d028e247d0a7a92881ba20038c1cf90751310e50aaac4f42c42bf313a103a9ffc18ad07895069882810a0c8283a0a381eee0e9d06810a79c286b47f0788429f306606c0e07a507a841b387f17f20a0dc00bd744bc3801cf607a0e279061882810e50618c1877061079a41df50f30a794286906d8028b30a7c41901a82f9cede8c1ac29d4c201068a54ed88281525a8cb53a04c61882810e3008c8db80230370008bc1937016dc1c31016d81c3c016d01c3d016cc1c62016cfb27e9ac1))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x17b307c002ab306bb8f981e3b005e01dfc0a9a81da684d973a042c81b350b00098433044e84cc2ab033ab94ca3b0430ff0a8942af70a4f05901ae9082a6506d9189c1b736246280af765066ac0077d81e68065bc192e065c039c1aed005cc1df70a9941da11370a00c1b620a98cec81df5b84ca3b044c4196d065b8293f06ca0006d9ccc80060170077d02a62075f81da40a9f81b2e0aaa829710a899707cd9e1c6077c82a60072d81e2809dc043e3583f4007a0f213500b62030400abf429a2cb96209041b6507ba84f44e062c394c0668c29c287c069d004990a8844a819650659829380a4c81b2113a0659d307efda0fd01a0aa91160296b16a077b81d7e0a9e01b2817b402072c02a3a077b019640659590a1d03f0196607ef8017a3c4b02aa34170abe41f2f0a7fc5a41ded0a8ec1d77075f42a7706c9c8b81e21103e43e00372c9417680a5f42aac06d841ee6544e44d021c3848065fc28c2878069c001243a106d94294fe84065bc1b293a4002aa035407cd029fc166077a82a38075d048cfa53c21b041eb907aec4c467650cdfc1b630a33f8cb9732904196c06c98e84007adc2af3cb97429041eba0db973804197807eec2871069a4007ad02a7a1ce07c9829f6160077902a32075b81ac38c2a780aeb8298307ed81eb8065d819770a098287097cb54a041a676e807ee4076437807c (cond (Nat.blt j 42) 0x1067ac1e370a2ac2aa5281dbf071ddcf836dd020106dcc282e7f406af019eb0a39002780799c28c384b981de70ab841901e3d5c907dec1fa300dca2504588032c84c11791bb1222ea1741a91320b0a42c7b0abac2c250fa1b1078d42aa3076fc1b6f0b700dcb97072f6e4a81132079cc02e5484127f0f496cba5a04287106af81eb907c841f2317e07012697ca54a0419e37350a2f0282606ad001bc0b1d45cc6d43f02ae50affc3d068c1e6b1ab078bc2a7d076e45a01b690af982af30abbc1ebf76d3867b10d9741804f9028b40e811ea9216d06e8cf8c19b212f0a2d94c6882c13e697ca53a0401a7078ac2a79076d41e6306e941b760a9dd8bc19a307fec3804a5ca401a6078a82a780aba8c07ae82aee0af845b86c03dc2ae00afe83bc5f81e661a91ab15e9823363bf7283c01a5078a42a77076cc5a41eb90acd5d982aed12a1260a1cc1ffb0b874080419ba078984941a20b042a7363206dc8007ad82ae617a079886881e260a9d05e02b4a1770aae8eec19bc102bf01230b3066e41ffc0e813307fb1cac190062fb9ca54a044942876001eb307bf419b906a9c19b60a2bc016b07f0bf001b459469ce0789c3b81e3d17d078842a6f076ac4e81db10aaac1b3b0ab2b00aadc9881e3100a6203044881f6c0b10aedc2ae40ab801eb032c73e00ed96504fc41b7411decd8831680bc081f00 0x427ee5f41711b40a1004e81e710aafd2fc4e41dbf1aa0a10b90b51bc0121e31e4079d82bfd352f84e01bea077807941de44eb139079c02abe076f80372998107ec4ac1fc428c1f6f17a2298f086c11be0c2ab67ea0a7cc29a400eba62041bb406cc00386fc7801e7207eb879003721c8100dcba5045a41ea807fa01fe613512c36aa6cb53a046a02a403fe12213107cc03698c60107ccc6bc1f419eb7e30a3bd7a45990818c6c82c197cb63a040186dc6e05d46e4a942bf70ac802afc07bb81eac1bf136064cd2fc1f2c227079e81db81ac17a1e812c1340b807d805a4187816f1251230aab01d3207ae82dc1a350a3a830fe00a7432041aeb536063d41c370a5dc2a7f00296c07ca86a85e04c020a5d82a7e0b0070d96801bf806fe41ae35390fb07088007ca46a45dc4bc5d418f407cac192f064881abf06b8828e90fa06af40086cc6d01e660a3063e42bf300a801e6f0ab1bb0abd43a468c1def078fc2c2f2ee1e50aba42aad06de41de906c079946cc4904b1f0b29510b0cc29e807eacbd05804f06b85f8282f0a2ac90aa9deecab01e77079cc51c789f8523f500cb9700428e40f8066dae36592810aaa41de3071ec1bac0678428e544adedf294e81001a01e611af27c079ac29c394ba81deb0ab95b341fa71381b7078ec2aa90a7905fc78429a007b8e1f6592816e300282b0a28c6d52)) (cond (Nat.blt j 44) 0x107bd42ca71a6074dc1d3d17a1f2135064f428ad07bb4186e762067a41e3306fc42b33067a2d361ce8100b54a397409176175228079bc19a00f507b9c7c04e03a4182d07e8429e70d87318041c2123706fb81d72063067942b30b4da63a04050d2dfd00361d1010a8913fc1b6f0aaf48808881fe900eca52041bbe0f14ff0d84108045cc287b077fd4980186e80185c80187cc02428330080a0d801c2c6400707bb001829e60050a7ac0147fc0142af40051e00041b80030abcc0082beb00af1d1ee1ef1f307a8517080e507c9c2aad07f941fbd14380286d068b447f7485e81eb9a6cba5a0428bc07fe01ff616513c37a0b81e977fa53b20b04286f07da41f6d06bf41a2c0a49406990e2147ac7b01e7e07c901fe2082f4286a73b077801a2a161101e760ab901d3a07ab02aaa0a8a42c83dc2c01a2b2210191ea101f231600c1e750ab8c1d3907aac1e770ab947ac1e7d4e513f077941fb90aaa42c206038468c6882b01f777f30fea638042a85fc2982e005c7a07a41e7b081f2107efd60bf0678c19ec076ec286707dd42e868005879c7a01e7a0b0851082aa6002c20404f01e730ab8551e61e7079e53844ec1de10661e80779d3b81fbd081d350aafc1e716771ae0678429bc076e41ba507dcc19eb17e0a18c2e005079c7947981e780affcf4e013a077993b44ec407ed01ea606fb03 (cond (Nat.blt j 45) 0x429fa070d41da60ad902b3640036e1c414019f8229070846c819f9001881841a018db7d6060a0606fd18062c481ed07f881e2407f81db85f0c242b6e1b61770a2c88b84ac7c02ba21b5382b62082a3f0a8f42824076905c5dcc183e0add02a7307fb81eb0077f01d7c0180600626818419de0651c7b01fe155db45ecb1b522d07efc1827141bf35c5d84a82ba11b4342b6107985dc028b126f00c82120403b209410ec87480450ada81e7e07be06fc282a07a904fc7b4283607bf85804f81968079e81ced0a09800636960c9a07a4037189410adb107681761830ada07902aea0a4b02aee0adf85801ef8079f041bd070c5fcc006171850180f767175140361d0810ad9818203430b4807882ae80a4a8ff42aec0adf82b7c0ade84f8183607bd81e7a1624ac0ec9848041ef11ba16f1ad16e070b8183b070cc894f06ea41c2406eb82b396e06bf01e5d855a65170b1610678418a7077e8c7641720d8431805ff41be93451e50fc07efc282107ff421ab16c2234a30addc28231aa079f431380acdc7981e370a0bdd981ef707bc44e44dc1961079cc1ce607ffc070f55d885c019a513913e0719c2b7807be06a41d3a075804e0196007bc1d941e360acd82b28b4d653a06df594e81067a47e81bf21a3067a804163126477f906f949184f019bc73f16d0a28c30f607bdc19a213613b071902b75 0x100311c0dc87080400c297c0046c1f71004589feba2090400c1a02b4198df400819c28a70020b207be000c1804feb95290400da074ec00c9ec00c6ac0089e8074291f5818da0607828900adbc18a33740c1d7387b964a05df9ebc88c0742a4e6141057740db870806e32552810a5ac7a48901ee90a1bc009067b002201ea10020adc8045461607a07f12df65928107dc9e9c282622c0050a107b840149bc0146840181dc1bbc00607606eb80201f01eb600807400fa65504024c1ed0082c7bc01ce1e70061ee00706e1340071079801c1c02a780060b3880188ec0182bf600713500607dc80141f790040a8b400c6c40082c7100188194b1f007f941fe3244081f21400064741841a818c320a1ef07f887c1dc05f82a610a0984a03e41860))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v293 : CC8.value h 293 = h 1 2 5 := CC8.value_turn h 1 2 5
    have v598 : CC8.value h 598 = h 2 5 6 := CC8.value_turn h 2 5 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
