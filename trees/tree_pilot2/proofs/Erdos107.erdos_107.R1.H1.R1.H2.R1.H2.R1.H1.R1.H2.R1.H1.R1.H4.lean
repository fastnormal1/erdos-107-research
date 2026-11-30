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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,true)],[(292,true)],[(293,false),(598,false)],[(293,false)],[(602,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x106f009875704006d009875504018021d95c10040087655040000000f04021d94c100000017c100ba9420400610098745040700319510101a00c65400406002d9510101600b6542040500299508101200a6540040400259508100e0096540040300219508100a00865400402001d9510100600765420401001d9500100000013c10065432040000001f040261c9c1003b0032948c1003a803294841003a002e949410039802e948c10039002a549c10038802a548810038002a54801002f802a14881002f002a14801002e8029d4881002e0029d4801002d8029949c1002d002994881002c802994801001b403690941001ac029909c1001fc02d50941001f402550941001ec02550841001e402150941001dc01d50941002880294c901002800294c841001c40150c84101700ba5150405402a545c101300a95120404402a1448100f00a65120404002e9054100e00a641704006300954150401c0294c44101f00543140401c02e88541001a41980294854100334008e00194188029484c10018c025484c1001840254844101f0085211040740194844101e00a4212040700290840101a00742120406001d084010160064210040511005421204048f005421004034014c848100b005321004030010c84c100a004321104000000af04029480c100000027c10052103040000007f0401084081 0x1003c83fb61201005982ea61201003b83fb5d201005882ea5d201003a83fb59201004f82ea59201004f02ea55201005e43f995201005dc3f595201005d43b595201005cc37195201005c436d95201005bc32d95201005b436995201005ac32995201005a42e9952010059c3659520100594325952010058c2e5952010058436195201004fc32195201004f42e195201004ec35d95201004e431d95201004dc2dd95201004d429d95201001f83fb6ce01001f03fb64e01001e83fb60e01001e03fb5ce01003b02ea54e01004a41d950e01003a02ea58a01003982ea4ca01007e436d08601007dc32d08601007d436108601007cc32108601007c42e108601007bc35d08601007b431d08601007ac2dd08601007a421d086010079c31908601007942d9086010078c1d908601003ac1d950201006fc31084201006f42d084201006ec25084201006e421084201006dc1d084201006d41908420100800fedc60401803fb708100400fedb6040000006f0403fb6d01001d4036ea501001cc032ea501001c4032ea401001bc02ea6181001b402ea6101001ac02ea6081001a402ea5d810019c02ea5d010029c03261cc10029403261c410028c02e61cc10028402a61d41001fc02a61cc101b00ba9660402402a6194100700a9861040480321d84101000b8765040381cc0261d94100c0710098763040) (cond (Nat.blt j 3) 0x100ebaa614864100eb2a5d4864100ea8aea61d4864100ea3f994864100e9bb594864100e93b194864100e8bad94864100e832d94864100dfbe994864100df3a994864100deb2994864100de2e994864100ddaa594864100dd08ca6194864100dc88f61d948641008ba618c8641008e49faa61d8241009f2a61d4241008a2a6194241008cc9e261d94241009daa61d0241008bc9d261d90241009caa61cc241008ac9c261d8c241009baa61c824100ce7b694824100bdbfa88424100bd3b688424100bcbb288424100bc3ae88424100bbb2e8842410098261c8424100cbbb148424100cb0ca7e948424100ca8c9fa948424100ca0c976948424100c98c8f2948424100c90c86e948424100c8ba548424100c82a548424100bfa6148424100bf25d48424100bea9948424100be259484241005b83fb72e01005b03fb72a01005a83fb72601005a03fb6e601005983fb6a601006e83faea601006e03f6ea601006d83b6ea601006d0372ea601004f03fb72201004e83fb6e201004e03fb6a201004d83fb66201006a83aea6201006a032ea6201004c03fb71e01004b83fb6de01004b03fb69e010068032ea5e01004a03fb61e01004983fb71a01004903fb6da01005e032ea5a01004803fb5da01003f83fb69601005c832ea5601005c02ea61601003e03fb71201003d83fb6d201005a83aea5201 (cond (Nat.blt j 4) 0x72e61da4100e94fabea61da4100e8cfa3aa61da4100e84f9b6a61da4100dfcf932a61da4100dcbb65d964100dc3aa5d964100dbb2a5d964100ddfaa1d964100dd76a1d964100dcf2a1d964100dc4edbe61d964100dbced3a61d964100db4ecb661d964100dacec3261d964100da4ebae61d964100d9ceb2a61d924100d94eaaa61d8e4100ea2a61d4e4100cd2a6194e4100cfce9261d94e4100e8aa61d0e4100cece8261d90e4100ce4dfaa61d8a4100df3e61d0a4100deba61d0a4100de2a61d0a4100c92a6190a4100cbcdd261d90a4100dcaa61cca4100bfaa618ca4100dba61d0ca4100bea6190ca4100c94daaa61d864100da2a61d464100bd2a619464100bfcd9261d9464100fb7b729064100d82a61d064100be4cfa61d9064100ffbfa55064100ff2a615064100fe8ce261d5064100f8bfb28864100f83f728864100efbb728864100ef3fae8864100eebb6e8864100ee372e8864100caaa61c864100adaa618864100b84c9a61d8864100fd3fb14864100fcbfad4864100fc0fb7fa94864100fb8fafb694864100fb0fa7b294864100fa8f9f7294864100fa0f97ee94864100f98f8fae94864100f90f872e94864100f8bfa54864100f83b654864100efbf254864100ef3b254864100eeb2e54864100ee3ea54864100edbaa54864100ed32a54864100ecbaa14864100ec32a148641 0x404fc879754a0404f74fa879654a0404b685ba93a0404b464ba93a0404f4987a63b0404f2987a53b04047e986a53b0404ee874953b04047a864953b0404ea879653a0404a3768543a0405a6854ca2b0405a4a54c92b0405a2854c92b04047b876ba2b04057ea54b32b04047a64ba92a0404ba987a62b0404b8987a32b040576954a32b0404b4874962b04046d4b2876952b0404b0874952b04043c864952b0404674ac876932b0404aa874932b0404a8879652a0404a6879532a04043f768532a04057256fa52cb1b040570952ca1b04056e852ca1b04056c652ca1b04056a567a52c91b040568565a52c61b040566563a52c31b040564952ba1b040562852ba1b040560752ba1b04053e652ba1b04053c539a52b61b04053a537a52b31b040538852a91b040536952a61b040534752a61b040532952a31b04053052d52a631a04052e752961b04052f3f7768421a04052a521ba0b040525a52b10b040526523521a90b040524521521a60b0405224ff521a30b0404fd52a610a0404fe521930b0403ba864910b0404fa521760b0403b8edc97690403b6edb97690403b4dcb97690403bdfdc87690403bbedc87690403b9feb87690403b7edb87690403b5dcb87690403b3eda87690403b1eca87690403afeba87690403ad3f2ed987690403ab3f0dc987690403a93eedb987690403a73ec))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1015e32ffb5e81015db27fb5e81015d2e7fb5e81018aa63f71e81018a26372de810189a632e9e810178989262ea5e81016f588a61ff9ac1016ef61fe9ac10159b2ffb5a8101592e7fb5a810158b23fb5a8101582e3fb5a81016c761fb1ac10169325fadac1016b761fadac10168365fa9ac1015fb25fa9ac1015f2e5fa9ac10169761fa9ac10168f21fa9ac101686e1fa9ac1015fd79261fa9ac1015f6e1f71ac1015ed78261f71ac1015e721f6dac1015b325f69ac1015d721f69ac1015cee1f69ac1015c56da61f69ac1015be1f72da810158a5f729a81015ae1f729a81015a61f725a810159e1f6e5a81015956aa61f2dac1014e2e5f29ac101586e1f29ac1014fd69261f29ac1014f6e1f25ac1014c25f2e9a81014e61f2e9a81014de1f2e5a81014d61f2a5a81014cd5e261ee9ac1014d14c61eea5a81014bd5d261e9dac1015ca61fb16c1015c261fa96c1014a61dba96c1015b261f696c1014961db696c1015a261f296c1013d261b296c1013fe1db296c1013f61db256c10158261ee96c1013e61dae96c1013ea1eea5681013e1daea5681013ce1daa56c1014da61e996c10138a61a996c1013b54ca1da616c1014b72f595281014aee7595281014a6e35952810149f1f595281014969ed952810149a61e952c10148662995281013fe5e995281013f61e995281012e53fa1da552c1 (cond (Nat.blt j 7) 0x6df654a810731832e5520100cb96606e5768ec1259254ca8107006c06e012b5af17dc29cbfd9b32e7a96c1cbfea9a051ec03a8c941d95ea3b042e54ca0106606806a0cb643806df590e810e2d64ea2b04063d3e0392f8bc13b14c2e1f696c1125008752607b6990a4150e6a66f456f1b71ab0cba5480772e98241dcba619072ebf9ac10cb9848056c8a88ff81f8ac821c842012a5ca986c1d97e65b06d365ca81012c4b8d8812fd3ac3f2e62012ac62506f3b2062799103f2e12016868c3dc036995c1001b4aa5a902e5d520163d3723ee6a15bc3366315722b2cb8da5b042e1d520100b8544045cc4f4036995414bacb9da6b072df69ac1cb8da6b054fc3f2dce010fcb7480558c2e190e01b7da53a0402e1d00174b852a04be4bf56ec1d94ca01464a5321090765ba96c1074321806df659281a964329040000002f044e44fc3f2e1e0100da955072f6a6281017d32f6a1e81483f2dda01b76da5b04037127700da855057bdb959f402a615810ba8538042ea152012d2e5bf10f44c58f8b9fb6a086415a864ba82a04bd43f2d92010b76438072db696c12fa0b653280410c8420198532190404ac47e47246442a27c5a057e000003f04bb4abca9c2e9d92014720ba8748069db656c11ae36e0169373fb6e810168b2ffb6a81016832ffb6681017d3b3eea681017cb73aea681015eb2ffb6281 0x107d0ff006540004a2c48bfa550241123124db6e95b04a12912a12b015c11d95982f0256e1323a65a2015955bd1d42ec03fb2c0156a37c6b95a45bc46c0640f47213e63b623822c2200fb4b04325aa0feb768041808c44aca6a76a567f3f52bfb4d752a041804881d44e32df696c10f60065430072ffa62810f80fa0fb985432904487fa4c8641121d75e93b042dd4ca0101580dc9abc2ea1ca014615795a35254f75314ff7a677076e00da8250403aa15410ec0fea8780540cb75480540cb763804032dd9010cb7218053b9390ee2df6a5681b7ea95a04aa93989badf614a8100ea927076a7a8ac10cb64080432d8c20100e932506db695281b6da53a07617a4ec1543a92b04aa0190c86010af002d82dd70cb76480432dd8a013b42766664f8010a54841dd49cce55855ad5e5494cdc39dbf9bf17b5ab0ea4df4cfd8dcec5be832615201468069381f4032e61010f31ef06107e42507f0a00a15bf5e547f37fd86ea5b0429edf619281cbd864a0432dd0e015fd437652a06d3618a8100b432404fdad3618e81b4da53a041d8842013ab07f07632180400b932b6686ee6293a36ec0af00a9857059f4fe832e1d6010cb87480432e1ce0100cb8740432e1ca011a747d37b3711f94a12214a523b5250cb7408058bb25b696c10cb73080432dc82014b54a74bf074b64da2b040368c941730)) (cond (Nat.blt j 9) 0x175b0ef74ba53a066128cac1c8fdb6a046a1feda321905aa05b619768ec1001f418b95e25ec4f2781a5c911c021d04201edb741905b3ea0fdb848050e5bd45bdef1d917ad2dd39d78cfd4036e99c112a13d7af6782e22e02ae12b12ddcba6390402e5d0810c98438043f2612013a0843ba2b0612e94e81c9fdb7a07b6d8c641179532a61b04325d5201975b63b0421d4ca0100585eb81f50adb9d9f52e402dd91c1504d02d819d3db7e65b0420fb12e7a07ee6690fc4fd0ff01bb84f8036e984166323b52700b9842042ce12d94a810084324045b7b6d94e41984a53b044c7a94c8641016996c12d818403b6e9c1316a4eecffdaed0d5df82993b44d59c5e88f8d0b52b5ca03fae1e013048403b6e1c12737e012212406f2056e50af43100b8742042cc60a4db7ea6b0438ffa9886410168ced5de02815fd6f55acddb7ea5b04d1200fdb7480449598daa42803015f04b19a1de43e49b03ec3f5680ec8fd9ac90b1dd41f53916e84b44803e03f8491989af9aa15a31f61928107e01288581bc57b89883f6e1e01084aca2672651312c4b4013edbea98a04ef5cdbb6e196415ea129cbda97a0432e1920109ae1098bb01c92d0980053f56bdb8ea5b0432e14a0100f88fc93f91e0489fad7e08f88f018250fdb76807b6a48641dbea87a0425395655de8806b03fe2b606a0b76408044ac3f6d9201 (cond (Nat.blt j 10) 0x163800fa6550436e54a01db9fa6b05cacab599d39dfd9aa5b85cc436e192015f64ea16ddbfe98a047c83bfa5be96c17744f674b952a042e1d0e010feb748045b2dfa58a81a962109042e188601105bc310c86014f7c4d863a040321650b047a00218c901373007b05c02e1c86011bd217650a05c817980279243fae12010188dbb41b998559c02e995412e4309c18c99a0a88799c81eec3c42c94f98d99d32e7696c10670cb9728071f6e5a8136e5ba96c134ec00061ea12e54a8187b954a05cd40321d101018dc3a02a54d54f58b58fd8e42d06f5ec8afc182a6f934e3c2a095f93ff623edba60905b98ae86ac18c3fae6201409dc2ac995d0fdb7280402e5c88187b952a06a5c842410c872180400e00a042f0677b662562f5350a10ac1b5060898c4adc519bc54b58ddd9446039469a12dd4a811a33e66beedba6190407644b07627a71b27ff62e2b4edba769042e9d520100a975705badea93dc1ed4bc03ae98c100eda63041f4aac9a42843f6e6201515db9ea6b05d0ee8ac151ae9d2e58e811bc579a963219041b845323fa9a81db6ea5b053f00471076320804691ae03218ca0147317ca95320907a94c824186b953a076e7a96c1017b97e13f82a41a81d5cc11f1cb91a1c911f81a4fe003f6e1010fd864804e17c5f85fe70b00dba6305a848dc9e403a995415640fc874804321d0e01 0x713618a817fe56a0618d3b94d9fc95b018b52781eb7a6061845dc4e1791af1be819a975e244daa54c8641a6532190765fa96c10f0c4d953a071365ce815eda97321904321cca013f10a40a30e707d1321e61332371b877b01af9790e76a07f3620aa75fd9589b98c803b099018b10c8754805ca5fb713698a8153a1be7f277c4f0060f42985b5ac9bc08ed4c9de1dd88d078ca0ed849532a046132fea321906e57a8ec17c36e55201c4d652a042cd8b5db40602d81e989bae594e41849652a0400fe1fa0721ebb87ea5b056b8041f85aad2f5485ef54dc18a01a823706290ce4182c07b6b11621235af5b76a76fd1f3226061e1d84ea4ddc7d036e952011f50eadbafe6b043ac3b372e9da4146a985a63b04291197135d4a81438752a049900310c901c4da53a043ac3ba5d698ec1753a61b04325d4a010853108049cff98c4241d75e63b0404f27ae6a21330f45a05a867846a087907dc18697321e51e601a85ff92a53c5eb549c18702331a666d6616634b50608889c1ac4c99ddaa5ad5cb4b9cb8c2b8b6af0613192e54a81336ffaa6810feb64805cd18c003b6d9c11fe1bb6d83e11b6187d46906954853dd49ce9ddfcdbf1f659281d65ea3b047e87ec7f431cc86011fec7d643a04066e1fe73a1ef6787f54a04e87a44fe0619c8a85f5991a80ae98e9c9029585936261a61290eb0ec062)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x55f0fc8f9936765f81a777079200a965504fdcfd5ebc79c03b6ddc1205061b0bad6e932265e2e96432904af02ea19201da8e96b04062c72476c6f06e26fc065c4193b064e47b47b8ae47bc7c08887c5b807d56d96a918803aa4941060d47ff1b6952811fd01fe4193262972176921bb5afdbe53e654c84241065b41937064d4e1e91eac6da95a04ad07a803b6a4c1eda9309047ec7f003faa5417fa5ae47e1e0060b87db1b61528101be9dc0183e060f018345ac4760791f822d1ba2af1bc2b31be2b51bf2be1e001cdcaff1db696c157a062ddbe1d8019272aa1a1291b91d1bb98e0183c0fea988056a57f431d90e01b86ea5b042b002a4c84142e5ae2b7065683194ca01748532a071b6e1681b85ea3b040060c5fedb94031d9101064dcfd8006190accad47f8eeca809fc00e06f61a71685f45fc6fe72a76227c061dc1873061c59d15d15994a9f99ed93f8182257c06394aa07ec1d4182e060987e15e97a910667a233c3380b77240c874080448c490de401d900010e02cab41ac1b043818bf062f50e802550d41eb96409059a0e0b6709c41d01e19009ddec4187272573d00ed9650403b659c100edb6504bc313658e8100eb96304036e18010ea0af0ed02a5d0ca411e663f63977f2f90e50db97480406e75ed5ddcc2a0dac2cc9b418ba6e132712a32d6f56ef3297330667f75651e95bb (cond (Nat.blt j 13) 0x10ea11ce594a814bb08732180402b332800c9636042e8324c8601963ba2b04025cc9c11671731ab174172017d0a958b96e1e81a80ca01975063f41923063ecbd44ccaa51a0db32fae62812f60b82f9137060f44e09e8067c5b677e67e5f0062b1898c981860061c01973063f4192100875440588d7e52851ed1d50bc18b706284c84bd1eb41a6976b731a95432904bfea5944241122964ba2b04c805801d90c6012f60c864380468a950c42412f1c86da5b043e4580a81ce1946812b30c7310804dd03f8ad00067e018b700fecb60403fb2d017697a77bf32f06381ef5e95e8c192862b5eb67b3352d0c59c59bc1f50941c9ebc9b142fb07b0712fc4bf73f062b418a35fb0ae00c7642041ec1cc3fb1920120ca97fd88431d0c2011f3436210a050d944281862ba1b04029440c1dcba1090404b6736061e8196f4bc06d00feba5041a2e068b02c031d0c6010bf476c4da93a0428c1ac194c820106bc6eb85a064ca842c1d85ea3b07fae84241c4d852a053ac0063ad8f8fc9df1dd1f063cd891a896a16e0d39091089ef045803b6dd417a300db762040066b819e863b77b11cad0066803add92010eb76380578d6dd1bc186322d063e104c8b07900061d0bcd789b22e5eaf964329072faa1e8127aa3e5ac10018e172c76a73663c1e71a863412000fdcb604180bc418a277f063a0025d94c15ac 0x15ba5b806580193c064e1ab05fc682e94c86413a667d06384537cba6531905de91a05c05a88d19e90a01d4c4201d65eb3b04b018e418217213a9067d99d41965069e003699401062b93a018a6166267460c8dba7a07b6d946417018aa3a529cca811e5298ca81eda63190769bacec1076310807facc4241032d8c8641ed63219069d6d8ec1ca7d63b04329d520101a96e9cc8641327610a066169cec10853208040065ad891fb17c8dd018ae067857e9366c6a0064c1200edba104183d58b7b557d06494bbce981cc84201670319d832a10e01c9da84a04021d0c012e673d061dd2bf7298864112c943a62b050943250c201edb6109050dd84281003ae952011a30669c036708186d4237351f02be017d9ef9af8cd41a354b8069bc7f3b6988641843a62b04062f2e05e900ca981058b018e8662066ac32a152012e05f17b96b9361061ec19ae463064d818fd6e10736a7feba76905ad86c5b64d08bf0cbc19a1061a92c9280bf4bfc7d95c84c00068f0cfc1879066b01934064e818653ff3fb3f917a7e70fd1e81a21fc43dc7dba6a043d99b03c0ad43bdea83ae5d2010eb98480418e6a984329071365ca810c84308050dc84281437510a065cae86c1065edba109040063c16b8199aa99e9ab0d9c5915d9d89debfae98241c63da2b04183c43032177e00db98004fb4fac0194c9c17b81ed0e8)) (cond (Nat.blt j 15) 0x13f9064cc1a81a4a81aa418717713e84b9062851fd2d41b3606ce02e1b8c197f6f9069882e4de1b95bc419ee067d019b500a9543055a31f695281c8da54a076fa952810fec74804196a0c8431804f1a91aa34197d36f1e47611e51ad1a8fa53219046b46b95f8fb468313658a8126a26e532a10b044a658ae86c122dc7eb96a049c003fae54184b953a061ee54e811f400db8400436e1d201db8e96b0418b4063f8cec03e7068d0695f84c85d42c13e01a256a009b4f941a321a36b37a176566b063fd65488138c3ddcec9b19d4183d73d3b40a46af065adb941a2e0a53640678019a106a98ef801d4c80107532080402994dc16b217e063e018f63b443e36320196c626060a0182efeba3090430b965280469cec0e840a96530906596e8ec1217530a047e889c8f889403bb3b447b0618c3b419b6149985ec817c234632a10b04dba1ee58e810f2c4d952a04ea16e8d900477066c8de0036610813a60628818e64627a6c4d872a045e55cc6d45d80664060b019af23f849632a049805d325b68ec11b2063805d9e8803b1067f92cc1c8889cc41aee67b064ddac419fa322661060a5ca419a6065ac19f0062ed48d3c4db81fcdc09945f49a17cd78d79c5fc193b1a01a21a326d2701a51a41a726e1a83f91a901cc01cc5effae99641067b8006bad8f818267263ae063a019fb7018780710667f0 (cond (Nat.blt j 16) 0x1394f858c02e595c187c964a0654ae82c106785d3254a8101ca419e573f068e90fdad7723a9ac127723a96c1063065c44fbfae5964174c852a05cbdcac32e59201067b10cd0e01d10d8053774cba2a054c019ea0fdc878041871061f773ae62810cb952807ae7e96c10003b2e841474253f928bb72d964157f01be819b6430065a80371d941dc7ea6b07b7190a41069983f7152011773ae968146d6350fdc98807b72d86414f501ea04e9dfbfa990a412ae069a019313e4edcba69040063ac18bd062cc18a7061e41877061d5aac5a84b44b04ad095bbdad4390196f064fc19ab061f5c95df41a6e0e53763a40b20781370760753f44e54e1062b4d00a54350493fd18186a060c01abd10197a267c8d954a05ce55fc1b340096533049b4ed9780ed406a70e06eb0669dc841a6a0e13a00c186706ae9ac41879779421064ec1c81c4fc138418a9133741a366ff2ac1e1065f478b1f6552813b400ffcfe1bbc19331316e906cf83fc19a56ff069a019fa066c419af066a5bf4a9db47b06990026150010096435041a89d8012e7722a36ac061d1dd0fad2f018a44a206ce4ff019366e86f4067c419f7066e01abf1b21b358b1bd066b819ac066a019a63786fa2e33751ed76a00c8742076d3a8ec11b41af1c6d46d9698fd46a0a2732772c4ccc238349f0e3d02234524c18e6064c0db4012b76f67f 0x50c6e1328ac13662419be066f18997d32e988641edca61904032610010b98438045b5b8a531d4a8184ca53a05387b71d4e4136936c0018e8068e01a3c47b061d95aa13194a812b6edc65390508528d2f508cdd2d3294e81001922060a1dc81a2e4a806789cd9e8003b72d416cd066c5694bb5046807e301a2371e941e85a8cb818710638dff41a3742333226eedba329050433066a884c747f11bf16803f7212010b784c962a040062fc19ff7a14a332c00c874604fe43210ca014b436a36b0128019ba72e7700e4368066d0af95e89f0ca0cb00062ec1a2f7f5066a51fc19b9067a5cb432e94e0143b576ea5432904c952c0d9d1d9db4d9419b132926201d981a22063d821c401fec1dbae990a4143706aec072735dc419a35773200618cafc032e6081439062d01bc1a2a068a1dd88fc1fbb72596410c07242818f0760067f1dd9db81a714762e9395d15a0af01b5006690206007c65dd1da819aa177068a1d9818b246f2b50b0751c91d000668d5bd5b4ad3b72e8641062c01a263f074c962a0429400699d1c81abf06e7240fdca98055cfb729da410f72e273a067d9dc01ab97a40feca9805bf41a6a17600fdcb20772faa6c1792e43f71d2010f98548040329d00106089817c7b00637e02bd00eca630772fa9ac156653a065b1fdc9ea6b07727a96c1065d01836076520804dedcba09046))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x176ca85a05db2a5681edca90907b72a464176273006ad993214a81003f1ec82c82c0187a0af07900fdcb4043f72d2010fdcb78043f72e201065f03f72e6017a578c0ce881a233bb729824173c001aee4f906d99eac2a57ec2a8680dac183d06bd02c57ad7a43c02cc2d01a27063a457e94f20c193f06aadfdcc91974c953a054acab8006ec02e2df255281069d0006ba93d41b627a70a55f70a617c367068ac1a290b80bf0c1c2406a9ccac193b87c952a0407f174c652a051dc6ea5b0530137a0065a018687a20a0060d13c0192c061981aa206a81fb9d3a20d2fcd5ae2fb3d046e3fa9a815223b9068953a1efc006a81fb0cedc742905f951a41ae477f07d0608429002a1d1c14ec06ce41ae100ca6500419f5067cd8fd8f58ac19eb65aedca639040325d081683ee612011a56fe6ee7f71e814faedc631904e892c65d718ec13a4001920069d9f880321d001773064ec183b7750730609d38d2c985a12ee0fb874805d0f28ac174ca53a06e3f71a814f23a9067d52e1ebc077006e4be067e01b2b00c7647041a390720fdc64805ee82bc361cc89e8d957f0d8c18a6063e10cc1a684ef435b4c652a05348e952d004ba067d02b41b275bc06b1611771fa96c1360b8c754a0419e0068c0784c752a05ba407ea00ca840052d419ef0a806c896dc1984f1d94192d060b5fe5eb418f1069941a63 (cond (Nat.blt j 19) 0x52068a418ff6b5060fc186f06eb00372a5814d5f920719dae9ae03fb29e01072816cc372a1e010db76480402dd908147e5a8063cbb2a48641763eca865904036e1d014a60dca53804372952012be4bea54e93b05ef1697b6a44241532a91b05291688de2db729681476005a81bd6901b35067e81834063c0595a9995a3063998066a81b22061c169460fdca780403729581a76c95b0403725541013062fcb8c19a506bd41afb06cc15fc19f5063ada85457e0638418e567b0c18f972d72f2ed16f06c0feb4c762a0470018e3679131060a41801afb061a41af306be5257c060e41aaf068fda95a8d5fd2892d55dd3a91e372fa62c10690c18418818fa3cedc8e95b04b906295e0006bc01b7106481a060d81af806199a815d11d41c2f071a41a3c06ab01be506bd818bc0609b71fa56c1edc7659071f6a568106397a550ca410fc7648051895cb1ff69681b4ca92a07a54c8641dafe98a05a2bac7da85a05da3b7214e41b4c852a04006bf95b419e3062e59bc02ea1d8156b062b9ff04b41b63063c819fa63e0f166a120dcea98a0403aa554106ffd9c99c01c39edc92190432c81ca591b772fa1ec106edd280197a060d01ae60003f729010fdca58043f6952016e000371d4a01b4c752a0773aa1e8106ad9190197206ebc07ebdcae98b05fb83fc38d8f03c83b0031d944106f5c3f71da0106b 0x56b0036e59810fecb680436d90e01b64c52b040074bdf9ba8c84241c95ea3b040618a418a51a5070f81b79065b42841c34eca642905b901981a3400dca9404372a5601068d837254a01c9eba5a041a20068a81c2d068e9ad01be3070edac8365d5201c97ea5b043725ca014350d8721805ee325ba96c10dc964804b9c19f8061e01a60067d8361d520106c8edf729a8106ef4186600dca840418e30087421043f61d2010616bdc87ea5b045dbfec8a047e6e1f28ac14290fecb88055c004624b2b84da2b056d005bc7200601019fc06890032a554107181be4032a1541061001be6065d41c625b906e81d061c41ba65ee064c40369d54100dca7605bec18a906dac1b69062e57b8371d9201241b1135c07285bd1bc803aa5401c76ea5b04192e072e5b71d5e4ca8e95b076ffb1e81b7dca5a05e7db4e2070d92e02dd482014fb852910b0418578915e10600018740fec988056b41b7400ca95704193606499dc83fb2a2015e3061a40061c0d00dc984056a4d061841b7606cf418ab5e006ce41b3b068d4192b6e16ed061ac187b0669c3725460176dc95a05aedd00ca953041cab0d764080435d90e010dc87480496e16bf352ad2d1dbc18fd28b31047b2a10a413802a150014ec42152442c15b3eca91090504b35b13a745298057e0dca98804183506da81b31061fd6d01b2f06d916c818f5)) (cond (Nat.blt j 21) 0x53ac1b7c07b06bc01cad7240740b4071fc3b41c35070ecb063aae5f296c124fc19cbb28c86411819e84c02e61581063b95ca3b06e37296813ee749532a049c9491ca97ac1f00441f81b7566f063ac7ac1ca406efc19b30e7071e81a01d01ae9070d01c2e071e1bfc1beb064dc361d0e0172a0ac00ecb9104fa19a819c0372e5410740dc9848041be54e0063941aad5f1381b350660638c032595c100c96500437254e0106888fa18ac192206da01b64b8dc96a0763fb1a81268c65ea3b05bfcfc050715e14f5d8fcb6a07b2d94e41001c59881c23062f86f818ac068101bbe064a82a81bbc071e41c7706ec819a60ba071b5b6f206606da019c18ba43143646d5200dcb8480509ee1f296c1066809881a41a8006e06d958fc18bb1bb071d01baf0668c2dc1c6a601901ab9071d9bb5d6ef0636fb07d062e41aa15e500dca66041c670b5064a19601bfd069a81a64069d01a6e73e752bc1ce169e6d1c81a3a7df99fd8180185606ea018fc4d889890b0dc643805932e8a815fb00dcba5076e3a9ac10dcb988045465093ec0071b41ba8638062c0ff509cb3fedbfec6a041a2dc64ea2b040064635062c5006994f068ec6c41c6a06e9419790ad07180e6f1073070f81a6b6e506fd01c6c6e34d4551a567ed5d8341b7f063cc2b117bd297e57ed90e54ac196dca5a0403b25541068d2e7729681 (cond (Nat.blt j 22) 0x196cba5a041c2b79e9d17ad066bc1cf8162060067061073c19addbc3661520106999e00cba66041bb106da4506c9d3cc1abf4ec0a82746ab0a7663dcfea6a0773fada8106aded93a8ac101e9d9a8dbc1ae306b9419a926b276eb6fa5b04372192010dc84380723ae5a81c8eb64a0723ae9a8106ad4e8990ee8ac10c96438040133441b2c3dde03fb21e0100edc870419a0073b5dd14ed0f1df16072fce77067e06fa09ec1cbd06ce81c7bedca86904032ea181064a81b3006cf83fb2e60100edcb70548c3e17ec9943c90af73faa681067bc9cd18b61fa96c1b97ea5b048eb73fae2810cb9738041ba9065959b826a806abc1abb262261001b2806cd90bd0a8a8c361cca012a926000a072cf72990a417630e512400fedc00403b7294162b72f06bdd9bc1bb926c072b87d92aa992d4ac1068f0906ba1ac01ab0ba543290419e1641bff06ff5a80196b4342e12b65bad6c1c96eb5b0599003725981732064e81b6a0a806df086c00ae67f072d81cb4071801935063ec18f906fbc7ec1ae10678c18e90f60f70a5072a98941e0189cbc1b690a306106fec19670a74839c01d90c0124706476087cba5a047ba992ccac1ba64329041abf678feb321904ae18f41934c65eb3b041b7550006b881832e990a4173f002959d818f21f2072ac1be6066e83b81ca106f726601bf2064f89070732301bf0 0x46a82a01b31064cc27a559b0619cc819e05d5a8de9cb88288b900078bc02d4c9410ad069c46a0299c0fec868041da132d4e81073c8182528210c86012e5071c99a4c0dc743804000ba5420418f7067c41d3e2781637775ac0699429c1a6b1a20a0401e33064ad946e82c12c021908c10718c03219101c8ea54a041cea06d2be7fd87cb54a05f90c9d94681071a4371cca0174cb52a04bd31fa94e816e06bf32a06fd1d2594a8127f4006a51c1a3a17707584cb52a04a771087060cd5b8bf4bb058529128d9bcab929406f8073c5ffb21ba96c11ae06c9c6b418a96c02691346326a1068d81c72071c129c3e026f67f87fc6612e9062999b018e2001dfc071bd6981c716316a00cb9858041a3417106f066d802a61541060b55a16998e4b998f91f99a5db4313b2a806806747f2aa0cb97480428cbac07b57692ed0fec848048dc016c06a06dec1b6d06d9482e2676060a41d36074d01afb068e418e3070e41c6906ccdbecac41a2d0dc9548041bbc7a400eb655044ac28c4bdce418295621350dc97480402e8c8417ad06a8d1f01addf41fa5d294ec14666e732807107bc95eb3b04006cf9ac81bfc06dd0abc185ea944c19e8066c019a6060b81de3071913f41af8061c09f836ae6ac0beba3210905aa818a106684bd51cc1be534006dc81b3c4419ae071881af627c073bc1aec537060b01af2))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x11403b72c41fdcba6907fb2e9a411fd001971071b4189706cf5dfc1e305a4062a41cfd069ac1db8076a14d01ca7062edca819f106efd6e56e8197b6419af601b2b071a402e985c1edba63904197d00b63150418e800cba61041d3a076881cf3441ea200943240403b72d012690dcb94804372d520127c59994ba73a0652d8ca8194ba53a04193c732a61b057e47ac21cc820194b532a057eb72bf9ac152db75c63b07f98c824116c7a6cb5e63b041bbfd9ecb7a040077f01e30073a41a37076901ce3768093210805106ca0193c76a071c81c38355bd700ba61504fac1d72062941873063bd3f9bd1bd419bb06ea568f6ebb1ac15a306bd01964070c821d48201521065dc02610c815e60d98438043e610e010cb94380419b3066c5e841ba1071bc1aeb2b3edc610905deadcb186c193db72a0652dd4a815eb001c32060981af01260ecb9880772fe9ac1ecbfa6b046e00003210205cd81e3c077f81cb7068941cb5076d00194c941141820674101a20874ba2b0418e77376a40648d9bddb2e5681191ed8c40072bc1dfa076c002e989417fc6bf4e56e56700fc2a7077959fc7060d818b47f87f673467567a73a3e40e73303ba7be7ba06e981ba007927b2a82f5dcbfeab041a735ee6f87a984d962a041be80019f9063841a23731063f41d0c4201060d9a9aa550c641019e5684183066f019a5a 0x106a825972cec1073841877d8ec96a041c6400181f075841aaf077f01d3d074fc1ea807906107bb01e3e07a982c018ab075c8cd83c1db86adbfd5d10077b8029d50013a9a74ba2b05f81d9c186b070cc87e10076524041a3806aa03b98d5c99cae8cae86c10c20628c18a15cfb4eec2b4385e881aff3a36147a4642b84dc1c75060d4069b074f01aaa077dc1d3856622637322013006bf95a55c5913301a65ef41a350cb95380402e5954153b061fddf888c1a751fd072e44b4da0dfc05d6079d41d30079fd8078d429c18a21a2fdcb42904032e900114032951416f3079a01d3506a8c1d337a1062cc18b900cb87605c85bb81966062f019a206cc02849b07ac03721d01011401e79481e2f0a1061f1bc05f01e65074c81aa0077b41d3073b102897bc1af41466ec0818b6062e9bfce9c196472a0668000768903c1e78441e2e0a0061edd901e2c17b07991ce82841af3624074b5cf9590025d95c1068074c01a7e077aff72e9e415ec00ea7550772fa9ec16e70ba00fecb705ad0197e7b406bc26369528106ffddcb72fa96c1fdcba39042e01eb263c0749deac01d94981069c82e17fd8f5bc0df54d5c80533f1f2061ba596e86c13b73a50ab76c078532ba1b041c3e87cb53a05ff43fc053233d53037f0020749c0074908840078d01b61065d5e8c1c710665a8076b018bf72a72e067d41be3) (cond (Nat.blt j 26) 0x10ad6630e20b3154891c19901bb507cc0a068941cf30b0975a61b043883a82d48981a386aefdc6109042dc19ef289fc183f0b8071e7f98c86410bb0ba001df2069dc1c65063b41825069fc1c6706b9ddac1da106bb41d2d0768c1af1078f818220bc30026194c1241bbc064b88a020e04395be072e8187206ec81cf2201c6e06dc16e58f18f81a2063f002801eea07f5ab069841a750718c18eb00dc980041a700628818b8074b8036e4c81141c6b060e41b6d5b66394b763b4fa63c067f421d442010ba93b752a06dd7186c1068b82f400793743bf7a4067c40079dd0e194a814a10b70629407fa069d01c3c06cf01dbf06ed002a594c173a7b200874320418a20b4001cce06cddfdc1a71070e41b3906ae5cf41d7306afd5075c41d75064cc806b668071a4b00edcb304db44a1df418b806d801bae06088df169c19fe7bbfecb1090457f2083210805cd469c186a062981d22962cb1b060f658a81001ebc7f106acdcdc1d6b984a62b04439994028c85c100ba311041ef50d9fda840070dc6d4c9418b5001a1fb0a075a8d8fb72cc6410fd77206cd41b334297f77f57ae06a9470739c187d201c6b0019819dfa81aac730073f8807bec1d6806ad81d9042010758c1df4077c8ec01e681723ad36036c122062ac187f5eeeba621907ee99064106dfc5b0595fcdfc7f72cca417e317c4245777a9 (cond (Nat.blt j 27) 0x59d0193717c17d071fd0941c756e0060e41d7342c0768d0d81c77073e41c6707bb01e7a00da6450418f80738018be07a949b08d8fc41d3c0e37aa7f9072901c72076e1ee418e830ad81932064c3f72e82410e3069cc5c61f2d4a811667ad1c1d641723f017b1a1975ba3b065f2d4a810d97218051e194ee82c1060ae12594e81060ac5800069b11d2596e82c1060a1998182913b26613e13d062ec03721081073e800bf0e03f81b83fa002fc2f81de0076f81b2e079ec2814079b41e6b07bfc7acc2cee4d073a01ce0072e05ec18f8078a41b2a0b500cb9860402a195c17ab06a88866500ba8550419270648418ff00eba80043b21d2012a55ad6e4ecfea8a0773aea2813f006ded4f86be5d2842c1169002d82d4b077076dc1e641e23b0072bc1823075b50801dab00fdcb3045c42ac1db406c801ef500ba61107f72d8641063b01841b22076c01ba0066e2952c42c1ba54319046c818600604fe060c47a89d86ed1c9aa49f2993acec17f6a32cb1b05c00fea64044073d597b28e81002ac1b41dab076b4468e99307294585ed818e57f906bdc1b79060ec7949c4196b277063c5906f9c03fb29413b40eca548041a35067ad9001ef30a906a076a81af8079941da4071d87d02d40372e48106ddc1dbe06af418f30619c1e27071ad8c178049e62e95281064a818f600cba63041ea26614bf 0x41de6066e9fb1fb4036dd8010cb7618041b72069981d3a06ad802e4c94184cb92a06172e4e811f4069ad7a9f95f9210ed4ac106e83faa486411a7b8ea95a05d32e4a81d7eb84a041dee004984951c01c7f062a41cad072bf73ea628133e43600fa955056fc1ef2066b5ef01ab97bffea9309041b66067b9ef03214ca01061a40120063072c01ead6a9065b1f806c41caa6f5072a01b381b2077d01cb406db90e9dac2431062076897a800ff062072a41eac6f4061b41da7460072bdaa0196b26b55400dc870041d2206da81f7b6b7072a81d2c071e81eff07ab55064b01cf4067a0186706d806bc6c01cb243806cd81df206db01db6469060cc182d072999c01ab01e6286ee1b2e96811bd0f4ec8fa6b041d7c4370bdd8eba6a04bec9fa5b0403fb2541071e529d5992ad9c01860d8e964a052801dba0618a13254a8152b0ec84380400f6068858072959f819611a61a7072a50bc18632611670ef071bdfd82060fc183d060f01a3306ccd29d8941d751400f40f55c1c7e072919f419602600ed06cb01de8301a7e64cb52a045941c6d06eac6906941ca742d06d841e3c6e83fa075941822071ed49c6f05fc1db500d8644043427d8eb96a04183d42c2397f51b51b6001c78071e99f54f5a9036590e011b6643b52b0763ad9281003b03b41c760e5171064c81ef1101a76003b03ace071ec1e78))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x11f207abc1a2a0d973280421d0ca0197ba53a048907f0007edc5a45a0507dbc1a2e078f01a7e230069e82ac1cf206be01cf63cd90ef41dbe73d073d018a5065d81d3e064f01cf8061cc39019b42b4063c1289ce0036e5d810db7628041f84fc1cee6b80748072091e607fbc6fa54ee86c106a1401651640a7073b81af4073c8b3603b9076e9ce41f6b068a81e38069e88b01eb14a5073d0186f0e0066c0ac01f01aee13d061cc1cfe073c1122d1f00789b63a952810759c19bd87da54a041827078c07807a8016207ec05842901cf120186c00a2103041cee33cedca10904032e84c1073a01aee3b3076d1ccc2e819aa2aa465076c01fe7653ba1b041d41ae7136061b0197d0a106bbff728c24100cba33046e018a5079068c4182a0a30678419a3074062fc1e9dc8013b13a07d073901ce6073a01cea07b9db8c19a61eb061a4a99fe81cf01337a86c18be074d01eb706de819ba0678019b40721ac129060a41d3e06b91fec1f3f252956201f6107ca51d01a207f5078b879c1a700ec8648041a21b2d4a81077e8361886011e3216530a047fe54ee82c1843952b059881a2a061f0187e004cc4d01d81ce307b81af0197f1e4073a41f3e7f37a1509fc1d2d1a50738418b7066cc4881cbd12c06b06af41f380cb543804e0dc85480448419b70608018b97264380768dbe81fa20739402e54841 (cond (Nat.blt j 30) 0x1061bc5c01a2a060f0183d07206f901ab8076b01d35fa952810750799c1abf22763e1fd060e41bf5005f85fc3841d2e065062a41b2e074b0de8fcc3e819ea2ea0b606ca01d28177074a81fa54b8069901e7206ad099819c406a081efb06ef819f8069076881a0183f001fec17d17e0e0074b419018a806cb41d2b3793f20f9067a4ba42d52dc306906cbc18818c1fa40698c1e7106acc995a58e181d25077cdbbc1d277724a4077bc5d9e7c180706abc1d29062e819ab075cc197106495db57607f02881d3720906c9c1921068ec1e6b0e5067942d82f01df9227ec9fa6b048bcc0b60b752f0b8001fea17b17c0be074ac18818a606cac1d293773f00f70679cb9c2cd4321ba0b041fa1069801e6e06ac098972c02d4c8c106cade7c02e94c01074881dee76d47f077a85c5969b0fea548041aa90748c18b4066941d6d065ac18ff4b17674521f6074c401d948010d97528041aff066d42e41cfd0097533041ab20c95328041870061941e92a019f987ba54a042c418b9079807f02bc3b25d2015240ac0ad005c02cc1cfa074817061ec1b20073f8db0f943b019bc2bc169073f032d4ca0186cb53a0418b60c1eeb072e819e86ef075c83618ca01060b8016d16c0af073d81afc073e933683e107789d841cfc061dc3a019b82b8473076f81ffe0a41ed073e018a9065e81d620658018f0 0x1060841964a985319049a2df214e810db73280404d71e01bf07f981aa507acc1af506e8c1f7c6eb07bf0e941efe00cb973041ef7065841ca407eb4192e3b100edc85041d67075941b6d4e63f8068c50c8fdd2ff73fa6281078c8192a06fd80372e101075d5ec01e650798d3b138d3f01e3d00cb863058a41e36061ec1d2406fe1cc5cfc1921562062941c2e1c2d0c86010648c18a174b863a041dee0dcb74805fd6df254a810db721804030032e54c132443b952a0418770dcb438048bed3254a81428079b80372dc81dbe964a041dac00307b8000c1c7c00306e8c0081eb9006a43b01d39074dc1d33074c41b39070062d0e9533fe0748c1dff067a4495df83b419f514207de938d9943acf8c19a70699c1878006a06a43ac1d3206ce01d3606f3a43fd077f9df444b9078a81f21067a03b01b6c1774ba074e018b3124067d0bd019304af077e9dc41d30239074f81f7b00fa855042fc1b317f51a0441d3b06cf48e41e3d068bc192b3e1061d81a33068c429b73ea1e81061881e01a7206fa81db20a6219941e6e061808b81bfc224006946981ef80e8074d41b018b006cd41d333a13fa121067c4bc4192d074bc1dfb77a4ac077dddb82f41b2f236074ec1fb017e067943a41d3f07ad81d48074e4025948010096522041d18e48d41e390097627065f2e4a81067bc19eb06494032e5d81)) (cond (Nat.blt j 32) 0x41c7507f89cc41f7c074bc4066a41eaf220070941c21074ac1ab3071c418ef00ca95605498be81fff06a073a01863369536535061850ec032e14c107a941b5f073072841c61078e4180184186106690188aa418c190007a22322206f981f24071c81fbf72e07de41f6106507cec19a707bf01f3fdcfc98a056073dcf9c19403b720c1065b81f7d071801c30070b90903f41941cfc073c81aac06aa90aa9dba56c1062ecfd4fd81873065f47d4372d92012c500eda810403b2a041461061b80372a1813b4078c5199195746806ddd0c8006e1faa86ea5b0418a16b2065c81bb1071c4a065e81b63065ec1979b6ca85a050fcbf8fe3b2be62c10edb648076fb29e81007d41a07d01c3407bd81c64065c8187307bd0197a06cb81868070901f71072e373fa9e81061f0eb2a1ba56c10ba863805aa81ba9071a7b7244241065c41b3a061c81d343ed0b7632804faddb214e81435a85e93b050dc00601ec1ed07eece07bb01b20065c83064e81bf4426dcfea8a050981caf01e0621eb1ea07fc41bae07c9cec01f29341f23065b41cb007ee4193a3bd071e8c07b9ae5328ac100b9540041ee806bf01afa062c81ee206ab81fa56f407cfc026148c1072c4196b079c41be3069d53a4af41fe21f5341cab06098cb13e53e018243fe00cb851041e68400372d081541c630708c1dfb43b852a041d94c601 (cond (Nat.blt j 33) 0x522640819e807e9c1daa06ff8283b060901df807bf01dee07f9c1ca606c896bc19ac066b8ed44c4faccb55b45b800b80bb264077ac1ded077bc1df1066c41fe006ba45066e01aed079841df716147e0a1ab72fea6c1062a81b280dcb878041f35b86ca5b041b767b500d23f077b41af1077d428323f406afd0ac8bc1bed0c02dd91013f707ca81b72077c81aea4a94334aa00b0b523d07ee81de7077a41ab70798418fe00dc866041aee077c8282f063901dea3f10dc852804286606aed09c8ac1fb60739c1be9073841cab071fc1b210a2f01f2d0a1f828620b76218041fe30a2b41dee06dc81ef006b990bc18e34a64a5b6ca95a04371d8e0130f06cd01e640798018aa411494ebaa484241fea932906172a4e8106dd5bd018ef063b81cab0b72b307bf5d32a4a81002ac1fa607e908d029c8cc1bf707dc81d81f6c066d81a028a40a0f0f076f41be1076bc1de7077941be956507ba41e7907f90898026195c1077a81de82e400e985504283e0a0f028260a09019b512e46b0c854380418b7062e01abc06aebea484241541951d019b500a9425051e84b51e4f9c0371d88100dc764041c7c071c01e3807bfadb2a528100dcb60041e32061f036dd5201b7ca95a04372dda014300cb8548041af21221260a86e507bb818e053a071f0a90007d22622506fa41f6215a073ecfac1f2707c941eff 0x1070e82877061801e340a29c1c7c5a20a0e41f74078a01e2a060060c040ee061c0197f06ae10c01ea41a7d8eca6a049801dfd48027e0f40f6701a2207f841de4070e02875060f81e320a294283707dc81cec0a0d56071e96801f36078a01e2c5c1cbc2419e555e101ce006cf0182e87b964a057a0186d067941ab50679c1ea13ee064f836190e01009ec3cd26419ff0779418200e707ef81de1070d42872060ec1e2f071dd5f41f6908f0e90e67f30e5003c09e83c81f68078918067f8283307db81ce84418e500b8653041862071d55ecef5907ef01dbf070cc2870060e41e2d072dc19e00095325041de27fd078981b2800ca65504282e3d0b96ca5b041db600cb96704506ab418655f87ed0db74380419392f17f5066f036d8ca01b6ca53a0403c19f507ed01db7070ac2868060c41e250a0a81f6507bdc1dfb3f618182807abc1861d7eca6a0436e59201077b659328ac1009b43941df75762c19f1071a55bcd07ec01db30709c2864060b41e2107bcc1df506a8cfc80361d0810608c1eaa065af5fb25a813fb1720038182019ee072a019b1076d1fbc1df40a08c1f3e072e0cc8be01df806ba028210b98548040261944107f841fab076b81c220a0fc1828077f01df4079d81de4077c0eb4900db87005fadef019aa00b8644041e6adbec98a041f2b06498fac1838086b4fd9380fcc5b00)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x42823079a81e6e3c1fae144b818b000db9840436e6120166406df81e7806806be81afc7bf0db972804d9c187506807106bd41b402bc1342c1faa7c1f6007a0a1dc2d01a6007ffc1e22071d828b3061f01e70072e16f81cbc0a0941c6c071b81e6407998296e060bc3ae54a01060cc1fe8dbeca9a0449019c18fc061b72dfa96c1dbfca9a041f30ca6fa5b0418ac7b6061ed0881f3563d72306bd4fed19ffb28c241b75ca3b042067f1998e668069121120001c81a3807fdc1dfa071b828ab061d01e6807989d63733133a067f03d6df294e81002804a8ac9507cc81f36070068d81ff5077e01c6c0a2a4187207998286b07e981d2037a07fdc1f6a0a1b41e3a078f01e606fc0a0d41cfe073d01b7c06dd81b7006de81b2e0a4bc1e6e75c0629d7f4f882e5c86013fc0a1cea60842410db82180503f400cb86706e3194a81b8c952a041981830063c94a96d41eb006ee0e078a80328c941b64ca2b049202e590e01430965ca3b050b819ef46a067c3b1be96c1067c45d190f28ac10db84380763b1928153f07d9800610689c1baf07f981de9070f4287a0618c1e370a0f01f77078ad62641aa3fc067ac19ed3f43eb3f0003e81801a2607f941de8070f02879061881e360a0ec1f76078b018723b500db964053065f8fe019e93f2067ac02a00f8078b9e068901fe506d90a06da8b07f8c1de6 (cond (Nat.blt j 36) 0x10a0e01e3b073c41caf5f70a3b018b507aa428fc4c1f2b07bcc1ee7131167481eaf068c818ea06c858d87074c456600c23d7f95b95b41fe1373070a419ba4e1570061e5aa1a981a3c07e068f4913d00bd41e7e07a811068c41b2207ba82068f42c81fac118fc1ca607df9207bc81ea207e47d1b9076901ee606c801eae07ca81a780a0dc1e3a072b828eb062d01ea80a2b41fe8074b829c1b41a3f068ec1fe0068f01c28066fc186d3c19b9404f002f307a85007d06ccd107b941e7f068c01aff079f418e807ab41f6f06ef57ec02e1d10142c07ee01827002fcbc41e7f381ec1b31079ec18e607aacf07b8c9281fb7081f6d060997e50ac01680be2f00ae341eaa381ee2079f01a2d06bf01a7406eb81869066d52f01e36072a82e1d4a01074ac1ceb5f107c944ac28320a39818af07a8c2838079e465f856a061cda89a801a3607887c953a06d3254e810b87328044d0c85d82c100bac2e01e74079d870689c1af807b801a330a807a90807af01af6069b81ba80618c19af00dcb80041e77b8ca54a041fae063f41c7a07dc81ee60724711ad075e01b2807bf81d22422b7dc96a0418fe060068b81a2f066c84be58f28ac1b4d963a0402e4071d01e720a1c41f3a4e0539004e81e650a10699c1e29071f428bc00ba725041f6c071c81e6c0c036e9d01063fc1874062d81f39004d84e01f81a64 0x41aec7ef0d65328041d90ca01068c5107e805079a3aa4c864106fd41bf35b4070dd4fc19bd00cb760045d019ba16f078b0afd1b80372a141556c419e917b004d06f8d981ac03721d814fe06ba55066b599d6c1600db876044901e60b85ca3b054e72faa62810db854805db6e1681b76c95b041c6100d7642043fb2de0107dffb3ea6281d6ec85a0401b233b06206af85db4e93b0419bb261dcbfe9b050f83e01de8197cd68c036e1101078d4197f004906a8cdccd9c06ae97f81f3e172b6dc85a041c3706abea1724ec10c1e3206f815fd4a772bfa6c15a0066d41caf067ac800cc9800eca9105fe548c032a4d81b4ca93a06d328ca817b3fea3209047bdecc1c73b4d852a0400a1f0cac68cf0f95ccb110699988c032e58c10a1c41fa20a49403b725410f84f5062896d9abc806ab4bb819ee282872074941d65067cc1a703ff0759ea594c641ed9653904196607eadbad1c81af307cf6d3594a81b4d962a041873962a31b07fa8c424100c885e85d81cbe1650a0ec1aa5077a01ba206e9003729441526003b8630c84c8019e706a8419ef00dcb8505a953ac1aa32e4073ecec419e93f50608c1de3064f98a13484ed407cd4e951a81d7d07e8c00c92ba0020a2e80181d6c00707fd40181ff600507fdc0101ff800307fe400829ab005b4bd438c1ea1079fc2cc1a7907eb41f7f07df4283e)) (cond (Nat.blt j 38) 0x15fd06cc05d41a31141e2a078a17851e8dd86e95b04182b543910b041a76862c91b0478000ba0b43ae06cbc1a7506cc01a7700a85320694f24ac15ab5615f95a1007fc88ceac2cc2c42c02dc2d01d671ee0a3901b2e079c41df706cbc1c2507ebc1cbf0a7f179c2a850600a5e01ea935ab4187300eca96045a81e6e665069ac1d01a70067c81fa806bfc1b2816d0c1b2b00743240418ad071fc00b11760b4077d01cbc07a981870079b1d2194a81077fc1dfd46f0b74308050d01820436520a051d618b286c1952a10b07fb28424100e887e42a42a82982b4e8429f25bd501e77074f479028ba06c981b255a507edcc0a5b81e7f00ca95104032a48410679da84186713f0798d8e85803ec18f4241df70074321041d90c201568843910b050e084281d76ea5b046ac282eb82c91b05cf6e0a81001f028ce06be01c6f061ec03761ee1ea07b3771640a207eb01d321b90a2bc1af9078f01bf0494bc1d41db607ef01c22070817841a3256c56d067a81af43c68819e8dbec87a041e3d17c078e4bb11ec18c1dfdc76e95b0721ba56c100ecb75054bd0e83fb2d2010fdb438041de863606bc419a800dbc79c78c1e01d41d01ec4f4dc01d2b1b20a2a01af2078d41dbb06bcc1be92d4a01f730728c29e05ab00fdc93041e6406bcd5c81dae072a3b724ca41076dc1db500edc930429f30a5fc1839 (cond (Nat.blt j 39) 0x4293c52ccb96539043af5fae5a817b5308081c2f1a253513c06895a01bdbf2994e41136ebfca9a045bb63fada810a0f6d97a8ec1009844b94944c81c6707acc00f60f40f2078c01ab4077a8293334e0a7a418f90e8964a32b0419e20e617b5230b96208044bc1c28eca62090400ee4ec52507ac14981c62063d548019bf0029360e90ee0f10ea23d0e82090778c1fab0a7901e2b06abdfbc1bf307eec1b2e4ea0a0cc29e2066e81b33078c53f01aaa06d985e8282356d078855c4286b1b4477076fc292e4fe1e83c032e594100b76400402e5908106b84d74b953a065928c6c1063901b27077f82e428607a4d8fea6a053f82f53fc007c801efc06d882927008c48c8398ef88ccef43a43948d41d792200a3d81b6007a8dad42d029240a0d41afa0a6e01c93d40372e4412c1c2a071881be806ff8032a58c1061c41b3f0a185b94e801fad5390a3f81db7076d41e2706a95af52c419fa4ff079fc19ee067bc19ab066d019a4065abb728ca4100dcb660570a09c9ec54f016e565062e01ff706ce819ee063a1cf018bd06c801df7b65ca3b053e02838d7ecb6a053dbb2fea6c1002f41baf06f941fefb62ca1b06136d8a8100292322a2260bb0b71a00be0b83b2075b87d428eb06cd41e781a10a80a4d41dfe301dfa077f01ce606cd82a23077c81c2c5ee07ed81b95ac1912201ff8070f81c3c 0x100297a13212f13542906ddc28af079d46f8286700ed765041ad4fc1aed06bbc1ba95b4078981fee0a89c1e6e06bc81832070d81ffe73207e8001d948810a2c47d81f2d07984297006b06dc060a0f428251221230fcb4d872a041aef162160d8fea5a041ebf074c419ec3019340b721080419ef065c802dd490106da8e7a25e12e5004ac19429ff067dc1e6e5ae0828a23019000a5c84b47bc4944a82a6c27912906dbc1901e6d53806b981a36065078856a57068e028ab0a7f819f6068fdd5ed5ae06e886d8283f5ad0a0941e6706bac1ebd0a29c7c12cd4e82a20079fc1e3f06b881d9442014a606d9c03618881061f13ec192377c28036988411311a91a8071e96bc6bc35ac5e07a45a4071821ed94e815ad240125128124079881ae606da828a2079a0c8c1ec6e06c94cb286c17a1962ca1b06e1f14ec184b962a054f000a5a048c3ec4809bc3fc4841b65681e6352e06af01a2c6c1df757f341a2e4c29f4067b01b781ac0a0d41ffb0a1f47992a54c0287b0a1dd589df4406cfb294c8641063e9dcc6846814ed4cc69d4e81a2a779cb6ea5b0419e55a51a72fc07a8c6a0ed801200f80fd26c0fc0798170a7c419e90a1e14fdde8287406d89bf82aa3601df457c2819ed00a320704f077c41fb90a7c81e3906af5ff41c2107fa41b3c4f80a1854a81ab806dd06a02831078bd5fc2879))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x4193f01390cf3b72e5a410138ff729da41013801e7c01383f7299641012f5d8803340eb007901f27007901be4012e448004b9fdca6190404b6773012d7b7258641012cfb728c64100ca32e9cc641012c3f718c641012b81f3d012b7f718864100c8b2e58864100c801fa20129cda404a742401297b70c424100be41a6600be1ca402f71e4009b99b002f30709401a3637006899cc01a10708402f1233005f8186f005f41a38005f01aa3005ec1bb0005e97f8017906ec002ea733005e18f8017706fc002e70b983280401740f3005e81b7e005e42d884201005dc1b35005d8fec017506fa8046800edca304046613e00af55f802323e700add9f002ba07f0029b22300029b13e10029b2063d002b4069c40162120005847fc00a6b0026188c1004fc1b20004f802d0c841004f81a6b004f40210c841004f02ac013613e2aa13a13b078c01ff80750a8c41e7806bf0183c07180282806e8028bc079f81e2e078c81d82a2f5ba5695be06bdc1bb30699ca07bd81b32141a01a2b069a41a2d069a81b79079c04b028b2074573a65ec3b04307a1aa0a285d2d94a8116a5a5069c8197a004154d46004e84dc4d0606df028b4079e878c286c1c1c55941af306bd41baf078b01ff473807e9828b80720a190282c129241af7168074e81a66068a41b75d65ec3b0469803728cc100ca323054c7fb0c8641 (cond (Nat.blt j 42) 0x41ae3075d8b98293c1211ae13907680187412a5fc1261230a0d02f9a07006f076881d8372e0e01ec96219045bdca83892fc798282c83b952a041b37001cb428e902bab072b46a46a84d41d7c07d90292c0ad941fac0fc065c01d740a4f018700a2f81fa00aabc2b630afc44c460c2a01da66a006df41b7e072bc1b3b0758029a006184d963a045b01b2c0bf06cc018e4019a81d7884dca3a04032988c10a5f04074c000afb04b02b720acf82b600af2b7667075d403298841fec621904ba41d2d16a0a5e613694e81006806844b01d7300c9653041f3a0a4882b3b07e883c81966075a82aa5a96532904280ad02be2075cc4069675063d01d7b0a5d4037298c1074a1983fb194e41001f760a6f01f360a3f82b3707df83b8196207e07ce01b3366912a27f0a5b8292a6c1d6412c7e50749003ab072e8053762c014d95a80534060f003ab075bc0532060ec03a92bc00e941db600e9ee5b28ec100e959800232b4dc92a04023284db92a04022e070ec022d122008b95e4022b06fac022ab4d762a040228b4d952a0402261f5008941b7c008907e4022437533500891edc0223984ca2b0401ffb4c632a0401ff84b972a0401fd0fe007f12a401fb06bb001f9062f001fa0788401f90789001f8078a401f60688c01f5062a401f4067e801f4066e00362b92ca1b0401f4439210a0401f2063f401f1 0x40372a5c116607fb429e30a6ac2a41d2213c17222616517b17507a8ed3724e81b4da93a041aaf932ca1b041a2d124068bc0701d2d07a1670730a1bc1e230a6b41fb707ef47b07b5abddec513f13d07b841ebb00b6524042bf90a2a02a3e078d01e3212a77d13716d3b20e41c88c29be0a6c01ffe07db6dc95a044fca385f90302f6db6a16814028aa0a70187776ab074a41fb30a18c376dca5a05ce02841e300a6e9de433ae0167756a90749c1d01fb70ada0286b0a18c409db1bd8cfc19290a28c2d0007316012707ed82a38078b0499df0eb8cf9e9bfb254e4100b009621304283d49dc5a941d2307013d0690a1941df90a68c1fb31e21e30a6d4297d07407c073d3fb248641766d76ec5b044b36bb262810a6e82b3b76da85a04cc02b02b4287b00c9321042a300a7801e26c95432905db84c4287d170c953219041e42bb617b0ec1009073e9da01f7c0a6d99f019c4d0180283c077c0297a0abcc4f02a300a6009652707b2a59641a96ca5b043d42e1d0201063e02b3707df9d2548281dbeca8a0450a69b61bb16c106b006c42b6b0adb41cbc07ed01f6e07db02d018781240a4d01978075f0296413d244981c3306b9c1d7a0a580567407688be3fb299641302b322b43ffb148241076901d3ad96ec5b0438829a5066001cb80b0144893d4197e07da029301ad0ada41fb0120065d01c2f)) (cond (Nat.blt j 44) 0x46e43c029f20fb9528041cfd06ca84b82933b9fea6a040697550d44e068028e3178733078e41e7513d00dca650439058c1c2507df05a81f7806ce44803e86895dc1db006cf8021a0617818994dab87886bc5c11d01f7907dd41f3b0fb9548041b2716413f170076f83a02a6c078d839194a842c10a48c292d72f17f0a8fc1bb9533984a63b044a028fcfd632190429f106be019a87b2b75d63b04197e0040a2dc01171670044428f50050a6d001c68c02c5c80341fe700c07fa002c1fe900a0a088024282d0080a18001c2b2800b1a300a12000a0addc0282a6b0090a9b00201d630080a8900201ea70070a8d80182a370050a8e00105e800c5e80082b68007e42007e45c41a01d390acc81fe70a60a6acdd41fb71c4e0d0a1fc8078d4dd818201360e60a2cc28b1274181bfd06ca837af0a0b44e48feddb296c1109e09e401f61f716f066074dc290dccb1270b807f9429a907ed4513619ff8287d078cc4d039028b1101bfb32f0afa829ef16116577b23807bdc02a440c112c001901d351f41f507f8c29a707ecc31342447fc0a1ec1e311320e20a2bc206fe438c2b7e069f03e44945b4288dc41ff10e726726f27127207abc5d49dc29f30018c1d340acb42845b81e82876078a829b41f31f407f8829a607ec803725d811321c0372a5417f90a1e01e2e12f0bf0a2b01a760a1c81c6f0e0 (cond (Nat.blt j 45) 0x42a730a8edf98297707de45c04dc19f6078dc2a770050740dca9480400c1c9ee0009cfc00a307a06807d07f07c0741ac4c8852441ef816b13e069b01d7517a0a5c07d44982a2e1e206cc41e2c0a58029661c1bfc0ab982a2ab3d972a041eef0798c2e10c20106ebd0dd48281170a97430904181bb46ba5cb286c1001d01f41bc1b81d882c59429660aa881ef21741200a5a802a61141307f46944d46bc1b320db9438076ffa9a8106cbc28f3766087430805c9650e842c11660aafc69c5920f6e4a8101b07606d067741c8407bac5b43e46d4293313e0a58c2961075a06068fc6dc6d81d34669078dc1def1be5c29fd3a70fd8438046901bee13412100972130458000690c21671af0a3c86d5d881e6807a905cc1b6607ea0006d75b0691680f41730f21b007eb428eb071981bfc13407ad46d01b65001b1c681a01901a41886f841e11670f30f11af0a3a81c650f506cb01bfb13307cc02a7c07ad07a46e45a85c46c9da81d3706d9c1fa45a30ff070cc60a8f0ebc1feeb8c953a0436e0ca010137c7ac6ec28ed3451068dcf41e63079fc5b81c2d073b263294e810a8e06c81fe0328751a046ad5f8006206b1eb1b807b814f81b25001a840a8d421320c059a17e73823407ef01e3e070ac6a05881b3f01f06407af44ac4c829351650f106f841b7001e0670631700fb101ebc12a122131164 0x1003087e000c2bc73be0030e11a900339d1290023429ae0020ab9c00a50a20b46c20aa1b9076bc2c2107cc8186e1f20a4e8ee4030290295a0b50a1342cc2982b160aa9c2a630a8d41e7d079cee3729e811b7076b41da7069e87942bff07cc01f26061b07f41fbc5fd1eb069d42e50c201069c48dc1d38a53c62b041c7b141ff207cf81baa1e00063103041a67a75c63b0421cc42010698c7cc5e86ec007a15307d0a30a8f01e761b10afe4186607ee01da70ab882a36068dae9b70ec1068dc7940091079f000c7c80087c800a70790b007b341ef30b18060a5f41ca400ea625045dc03faa5015ba00eca22043fa612010b0a01eb30a48400a20701c1e029c2ac90a5202901f01eee075f5e9c2aae07ae02a36109d81c241730a5e81fa812e079d367b29a812be06d80361d02015a9001b41fc1f460a807bac1eb5))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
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
