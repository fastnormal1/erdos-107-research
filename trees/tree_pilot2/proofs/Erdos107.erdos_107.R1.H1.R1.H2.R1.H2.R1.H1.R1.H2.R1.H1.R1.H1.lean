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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true)],[(2475,true)],[(3567,true)],[(292,true)],[(293,true)],[(598,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004f44a435948601004ec49c31948601004e44942d948601004dc48c2994860100a0ac0098655040241d00201d40242a8025d95410070a80097653040142b40102b800c00000bc1004a43d41d9486010049032108601004882e108601004802dd08601003f821d08601003f031908601003e82d908601003e01d908601003d8288195086010029c2ea54201001f81950c2010028c2ea48201003c42f41948420100c00fedc60402803fb710100800fedc20401803fb6d8100400fedb4040000006f0403fb6581001c803aea401001c002ea6101001b802ea6081001b002ea5d0101400b987104006800ba9640403402e6184100d00b976304006700c876104006500b876504006300b876304006100b87610407c4009876504074000007c100987630405402ea558101300ba95404058021d9541014008765304048021d91410040096540040000004f040219500100600ba93404024021d8d4100000017c100ba92204010021d89c100000003c10087625040580259480101400653200403c0195040100d00653100403401d88481001800294848101e0095212040700214848101a0075212040604006521404058000027c10065212040400250848100e00742100403c014c858100d00532130402c014c8441006004321604010010c84c10000001fc10043211040000008f0401484181 0x43fb66201005883fae6201005803f6e6201004f83b6e6201004f03f2e6201004e8372e6201004fc3faa6201004f43f6a6201004ec3f2a6201004e43b2a6201004dc372a6201004d47bc3aea6201004cc7b436ea6201004c47ac32ea6201005d83fb71e01005d03fb6de01005c83fb69e01005c03fb61e01005b83fb71a01005b03fb6da01005a83fb69a01005a03fb61a01005983fb5da01005903fb6d601005883fb69601005803fb71201004f83fb6d201003d46bc2ea61201004e83fb5d201006ac2ea5d2010039c2ea1d201004d03fb59201006942ea59201003842ea19201006842ea55201002f42ea152010038c5f42ea60e01005ec2ea5ce01002dc2ea1ce01005dc2ea58e01002cc2ea18e01005cc2ea54e01005c42ea50e01002b42ea10e01005b42ea5ca01002a42ea1ca01005a42ea4ca01002942ea0ca01005942ea5c601002842ea1c601003b83fb58601001f42ea18601004f42ea54601004ec2ea50601004e42ea4c601004c01950c601004d42ea48601005b832988601005b02e988601005a82e588601005a0361886010059832188601005902e1886010058835d886010058031d88601004f82dd88601005c42e948601005bc32548601005b42e548601005ac2a548601005a4361486010059c32148601005942e1486010058c35d486010058431d48601004fc2dd48601) (cond (Nat.blt j 3) 0x402afeb954290402addb954290402abfa954290402a9ea954290402a7da954290402a5ca954290402a3ed854290402a1ec8542904027feb8542904027ddb8542904027bcb854290402792652eb9875429040133edba329040133dcba3290403202e5987632904023d2e398753290402e198743290402bc986432904022f9854329040125edba5190402f42b99876419040123fecba09040121fdcba090400ffedcba090400fbedba50904022d2ea2af98765090402e82ad98764090402e62ab98763090402a998743090400f1fdba2090400efedba2090400efdcba2090401fb2a1987520904027f987420904022bca54209040229e954209040227c954209040225a9542090402231e798542090402739874109040271987310904026c98631090400f59843109040221fec21090401ffedc21090401fdfea21090401fbeda21090401f9dca21090401f70adcba21090401f5fe921090401f3ed921090401f1ec921090401efeb921090401edfa921090401ebea921090401e9da921090401e7ca921090401e522f98721090401e3fe321090401e1ed321090401bfec321090401bdfa321090401bbea321090401b9ca321090401b7f9321090401b5e9321090401b3c9321090401b1a9321090401af0b398321090401ba0fedcb80401b80fedc880401b60fedb880401b40feda880401b2 (cond (Nat.blt j 4) 0x1011f905948281011f0c5948281009d3b72e9641009c3b6e9d64100dcbb72d964100dcbb729964100dc09abb6e9964100db89ab72e9964100dd3f725964100dcbb725964100dc3f6e5964100dbbb6e5964100db3b2e5964100dab72e5964100da3b6a5964100d9bb2a5964100d9fb721964100d97b6e1964100d8fb2e1964100d8772e1964100cffb6a1964100cf7b2a1964100cfbb71d964100cf3b6dd964100cebb2dd964100ce372dd964100cdbb69d964100cd0ed7fa5d964100cc8ecc187b65d964100cc0ec7b25d964100cb8ebfae5d964100cb0eb72e5d964100ca8eafea5d964100ca0ea7aa5d964100c98e9f2a5d964100c90f87721d964100c88effae1d964100c80ef76e1d964100bf8eef2e1d964100bf0ee7aa1d964100be8edf6a1d964100be0ed72a1d964100bd8eccde3e61d964100bd0ec4ddba61d96410021a600bc4eb8dcf661d964100bbceb0dc7261d9641006efb72e8e41006dfb6e94e41006df72e94e4100b9ce90da661d94e4100e88d9e61d90e41006c7fb2e8a41006bfb72e8a41006afb6e94a41006af72e94a410069fb6e90a410069f72e90a4100dd0ce661d90a4100b97fb150a4100b8fb7150a4100b87b6d50a4100afffa950a4100af7b6950a4100aeff2950a4100ae772950a4100adc5d72e950a4100ad7fa550a4100acfb6550a4100ac7b2550a41 0x655290ac1013aa5528cac1015d54ea1da54ac1014e21d254ac1014ce19254ac1014d21ce54ac100eea10e54ac1015ad4c21da50ac1015a54ba1da4cac1012994b21d64cac10149e1924cac1012d91ea1524cac10149a1e54ca81014861a54ca8101485da54ca8100ea21254ca81014e5da14ca810168a5a9486810168192948681015f9ce948681015f18e948681015e90e948681014b53ca1da4c6c1014ad3c21da486c1013ba1d2486c1013a6192486c1010f2152486c1013a21ce486c10138e18e486c100db210e486c10138a1e590681013821e58c681012fa1e54c681012f21e50c681014ad2ea1e588681014a5ce588681014f12da1e548681014e92c61a548681014e0cea12548681014d9d2548681014d192548681014c8d9a0e548681014c1ce548681014b98e548681014b10e5486810149d2921e508681014951fe1a508681012edda10c681014912e5da14868101489d21486810148192148681013f9ce148681013f18e148681013e90e148681013d52b5da108681013cdce108681013d10dd48681013c92f90d94868101082486e82c100ff8c86e82c100fd150aa42c100fe8c86a42c100fe1c86942c100fd8c86942c100fd2486882c1011dd0f21da482c1010de186482c100b82106482c100bc20c6482c1006990c9942c1003a90994c281003a10594c281012810d948281))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1a86c95b0405eeb76c95b0405eca76c95b0405ea6a7876c95b0405e586cb95a0405e676cb95a0405b4b6ca95a0405e276ca95a0405b0b6ca85a0405be76ca85a0405bc679876ba5b0405ba677876b95b0406705b487ba95a04066e5b386ba95a04066c5b476ba95a0405a85b276ba85a0405b066d876a95b040366c6d754a040364b6c754a04066287ba94a04066076ba94a040663628876954b040470dbaec3b0402b1d95ec3b04026fc4d973a04026db4d973a040639876c93b040637876ba3b04063085ba93a04062e74ba93a04062c64ba93a04062f876a53b04062d5f2876953b0405f0874953b0405eb864953b0406275ec876943b0405ea879643a0405e8879543a0405e3869543a0405ff768543a04026fd95ec2b0405fb876ea2b04026bd95ea2b04056ac54ea2b040568954ea2b040265d95e92b040564d54e92b040562c54e92b040560854e92b04023dd95e32b0403facbad92b04053ab54d92b040538a54d92b0405e3876ca2b0403f2ba5ca2b040532b54ca2b040530954ca2b04052e854ca2b04052ca54c92b04052a854c92b04052854cb92a0405b3876ba2b040524954ba2b040522854ba2b0405a876ba92a0405a685ba92a0405a475ba92a0405a284ba92a0405a04f854ba92a04057e43ba92a0404f4954a92b0404f2854a92b04057d876a52b0404ee954a52b0404ec 0x40722dcfa98a040720dbfa98a04042ddcbe98b04042bdcae98b04042edbec98a04042cdaec98a0406f6dcea98a0406f4dbea98a0406f2cbea98a0406f0cbda98a040735cbfed7a0403bd5bccbad97b0407a987dca6a0407a787db86a0407a587ca96a04077e7a387ba96a040729cbfed5a0405aedbaec5b0406bdd86ec5b0406be77b876ec5b0406aadc6ea5b0406b43e9d96ea5b0406b5d86ea5b0406b3c86ea5b0406b1b86ea5b0406b2d76ea5b0406b0c76ea5b0406ae76b876ea5b04067cdb6e95b04067acb6e95b0406a5d86e95b0406a3c86e95b0406a1a86e95b0406a2c76e95b0406a0a76e95b04066eb6eca5a04066cb6ec95a04067a76ec95a040664d6ea95a040666b6ea95a040660d6ec85a040662b6ea85a04066db86dc5b04066eb76dc5b04066c729876dc5b04066ac76db5b040665b86da5b040666c76da5b040664b76da5b0406626ff876da5b04052ecbad95b04062ecb6d95b040639b86d95b04063ac76d95b040638b76d95b040636a76d95b0406346f1876d95b040622b6dca5a04063076dc95a0405fcc6db95a0405fac6da95a0405fab6da95a04062876da95a0405f6b6dc85a0405f6a6dc85a04062276dc85a0405eec6db85a0405fe76db85a0405eac6da85a0405eab6da85a0405f5b86ca5b0405f6b76ca5b0405f46b1876ca5b0405efb86c95b0405ed) (cond (Nat.blt j 8) 0x432dd8e012ae5b9b6d543a0432d8c201013b5bd94f06848ac8bc79502fd2adb6152815b30cb64080404f577133000e932504285049bd1cb16819902d0c860106242d3694e815784f4a53e92b06d35d4e810cb7648072dfa96c10e577ed75e92b0404e156a66e0fcb878051891b8381ced1eda962905b9096e82211fd2d4b9d9933b536117306a325cbda87a07b6a4c6410fcb648042dd50e01eda8529048e1b955c4190c860163462e6fcda8e93b040532eda95290488857b5012d5af87cd49002dd84811680fcb6180403782f00b864180404b04bb00eda91058f18c929dbd9b80db772e54a415c3f2dda011eb528a95d92b076a548241a95d32b047d88d97845da9532906a57b4ec10653218057c0047e6a70b953280489c8a4014c80c107632080460743208054dcea9aa41d0c4201da8632904fa82e18c60101df41d90c6010b86438050c5482c1da86429041d8c42016ae327014851e17ed1c18f41f02e9d5201431144cf2df656c10ba761805cc0be69d764ac15ab011cdae8cc59d138bb654824100d9525046f56a002dd91010b7641804bd4edc2dd04201018b372ffaac101e8589baffb6a8101dfd8a32ffb6a81018936ffb2a8101187b2fe62c1010ff72fe62c1010f7b2be62c1010f773fa6281010efaffa6281010e76ffa6281010df2ffa6281010e36ff6628101c93b3ea6281 (cond (Nat.blt j 9) 0x106b0ab07fdb7e95b04036dd5414625792ee00e9535056b3b6e14a416bf07400cb854042c41e188007635686e56e776173b73372b6e953a0a800fecb0043fc1848bc59c32e1d20106f0610cb87380508c02a548c15791c32e1920100986410431fc7e97c1fc1ccea10e0f995bcb919e402a54d410683290696ba06c06b0a90705f8015816bc3bc3c0ab0bb19dc1f4fb07badf6a5a81245419b8053e5693fc6f1062b07a2e36a5a811f35a2fda52090403694941da5e32b043a9dae952810ba54380599d9bcf90ef832dcc6010cb74180472e0b7d964a050f440af0ba5328059ef697f8ec1014c890af2b42b60b00b2ed96329051ecf94053b530060bfb6590a41964a32b06df658e8100a32130658e886c10a5ed9532907b694ca412ab964a53b042c02b02b806a44f90670bf4ab72c0c1c81c4f952d432e1c601014957a96b81dda893dc1942f5dc9cb899c98d5d0b0cb7618042dd84201301982b8019440010eacb8d95b052c402dd50810b7541807fa5442417b3769da8e95b050ddca3b6a482413a6218c404fb72456a1b96e22397a23616784ed6c2cd9e8fc4dfd8c98eb21764ac12e2b85d92b04562e0e100cb8740432e1520100cb8560535751548ca5ad799c59adce5f013d55f9bf95906cdaf06a4186c77e2330add85e92b07697a4ac11da29bf990cb543804ad32dfa16c10ff 0x5e8805f04f84ae17f0e70bf5363743831d0c2010019bd0b95318042b5d990cc18722a53b1d95fe3b05ccc0064f418b65f647d4a54a94bb38196a00b9655055a002e58941b96e32b07ae54824172252f46d0c7410804031d9101c7d954a071f659281c7db94a049a82c652d4ca8113bdb5fe3b05c9c0064c5cf14d418381e30097643042e9d920100a762705f84f064edf941d5d8d681ced6a802ea1c015ab2f10feb848059f57b578d3b0029d484134b3390c872180509819a507632180658e94ac11c321d0e0100c87440544ba4780c843180432e5d20184b963a054cc0064bdee5cb4b996e402a54cc1525060a1ed002a589c100a952105cb15ee1ee9928134cc14b81d0c86010cb97380590e94ac14733330c87318040726575730525243f6e1a010fdb8780418f32bd2bb1b153b5fa5b80fdb74804bc0ff018a374b961a0659294ac10c87418061ee5928101cf1de8c6fc52909e7a47548c5fc073b57f57e17a52800edb8504a6fa73e14036615815eb5fb7a52e80e6061ec5f3aa590a41642971f6a5a81445474005d548dbd9ce88c5ff8efc50fdb76804ad8de8036a54c15f06b61772e35431d906013fe01cc9bc959c2d53fc03b6e94173d00edb75054a4517313b0bd77c5e01b91c3f6d86010fdb64804182c0be00b764204fd16ada94186b0af2b4017e14955841e032dd5201)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1fda9539042ec4a59c9f88dfd2cd2bc1c849c18ee2a70f000ea535044ededc066706c7e606d1202dad8ecc196609494588df49cd9e839800608d9c59981aca6b53b2065944e07804f4fa02c0186f0ff0e000fdba5043c9f8818261f41f577cfda9529044859e4de81b01b41b8fc13c0fa02e872f00ebc7db86a044a6a590ca41eb8632905dc079479cec7d963a04218c420113500e07a56606c01fe8182632f0f60ea7ba7fe2fb2f52ef00db8760418233720640650666bf28f80300c76460419360696765632c063a7fb2f23bc371f654e81061c1ee0182200c7642071b655281672009543505cccc59082811c31cc42015304e013b76b018f98cdff0c95ad86b5ec8a0043214054e831d90e0166c37d064b0b1818002a550c12df859cc32150e013bf26d0c763180436e18e014bb52b76413400da8bc836dd82012158d4b44c10cc06351a47f32fceb8532905ea17dcf00cb87605ffc187b1998d8d4dd01923170c6db84a06a550ca41eb8432904d8d3e436dd8601018b85f45802b9f361441d526b67b40c43218052c4d853a048fc36e19201648531a053e654e886c1d85ea2b05ca807f762777b00dcb81042d01d5e89ef0197a0ba060902e5d0db87180436e1ce010feb8780436e1d2014b53a12354ff3436e5920100fdb9507f6e54a411c5b854431d0c601377065ea9532907fa94ca41 0x5c8cdc8187b767fe943290420b05a953771fa0073b6ff166db7e94b04196c1f70b74318047bd50e486c17e401ae4bd0036dd801061f819344f3062b891ea23f070161287c1d8019682fb062d14d5f887947b07d818f0060a089c2b1cf8b001974060a4ac0186d16512600fdcb605e2d8d49d49c4192c3c3bc5069e018264fb063bbb6e54e41064dc2f418b33ec3e86f7064c461e72fc4f01f2ffa9e817fcea8f93b0406b26a72c580485a26d061a0187e2217381818be3e93e517efe953290418a70db7648048dccf44cc4e76faa1e81067064fcbc9cdc18ab0a352cc4d753a05ee07880060fc196a184ec3f1500db984057f49c49f58ac4b9ff818620b00909c4fca858947ac18a600197f0700b9643807ea590a411e812500183a67d1360f74098c9e44844a803b72d817f9060f418656b76a93e8065ddbadbd5ba4cd0ef8ee8d8b6e3a56c1064803fadda01064bd38003b6ddc11c78427ae063b93f45f85d85dc6f16cd8a418e400ef003b5d5411a41b643524193277672e4391a70043203071b550e811a60c6320805c8c006989fb8024c84c17e70b853180418b47b0d85e93b046e71b61528136547f00182b065bc49c3a03edfd4182f060dc811aa4ee81969009542505b8019ce94cc4036e1d0107806107f001828141a380707ea6390710641240e51dfa0182c065a86a19254ca813a8) (cond (Nat.blt j 13) 0x1061a405bf1770c74328041aef13d5b61354e40619c046b08c8d9d480c06ac2fe6a22680648c0067f9bf40150c84146830ea07d0ed019fb1b71f71b87af5ba4a82671b9fea9529052dd2c4aa8689cc0bdc1830060a02e569e1ae94e8108a809f87cc4ac06f92790bb0e66211ef0ba4a31eb00197113c13d067dc4f90b8c91eedcac5806d45dd7814e8716d874a52b045bd90a942c14a016f00c873404c5d082810c8310804013e13f5f81600019760b452b7a423c1ae2f17261ac4270019bf6f06fb00a985604186c062c018b806399cf9da148dfb14953f4e9ce84bb4badca10946a86acf84e7a20ea07a0b206589ca819ea1828484ef85ba43a0418217bf431a20b0614e886c1065310804006794ea018b1062ace89da4847a5e60bd00c7634042d82d400619418a9062c41eb1b614e81c7d853a053981cdfe5edddd42e402a484c100a5203058b95c02c403a1062a818a437b7620e70aa4737f00b60e6069e406e20678dbb5e9dcc4e8018a94fa76f37a076005432406552e8ec10f323a2280bf6ed0c76408045a83ec01950001069ca552882c1a95410906552886c17ac0f67e8853ba2b056c82f82e80066e9ae4196806388fecfdcdfc02550841727062e4193f22aeda942904dd4dbd3f403faa541fea93290418ee061f1c8886f06e2066c021fd06a8818d4ad0bc06b43f87212fa2018a5 (cond (Nat.blt j 14) 0x41a7f069f403fae9413211270b306e6003fae54100edb91050b4d1c57b84b512c3f5c7db96a05eb425b65ba1b106c8007677b64b31b336b6bd06cd06f41c098888d894891df25ae952814f01770019263fd0fd95380449c1d52c007ec76e76300754360418bf0648c6d0889dac19eb4781c8f588052bc23924fe8187512507e1654ae5e60c75318041c83f1d8601c7fd95a040062dd69019e33f63ea52222c0629407683616b3146bc7f5d9819e647300a9527047dc8ddfbd7e822b6062d568819e13f43e852022a0628c073b06ca08ca54ee8ac12a23f2061b4182b7671e51760760775e06a2175012ed2f401d90dc11a51b81f3068ad1b81856b1feddac1b251f51371a25fa5fc4aa2c19370eb9748065ee98e81973a52b047240062cdc8818b1064ac18fd063d41f1712d6aa066b4ce01a690654a01781792716ea58917a72646a7f776773d6661f11a64b417d5f65a20db8418041b201a90843218045f12da12e98e8184ba73a058ca942c117c1af5ab0c841080505cc82811a656d00192773772c0098541048d51dc1a601e622600db870057a018f1292b9fd47a893e2167066bd5c018a32a41290a5a95320904dcf13618e8116a54c42411b2060b03e9ed9058c82811615ac748531a04183c06c4eb01cbc010c4001644f84997ec1836060c01a849c48c072272d1f91374e627c 0x470b73108059edbac1928064bbb7214a41a74c92b06db2152810fdca78057ecefd3f401b6063c42dd8c601b6c843a0418770b63208040377484ddbb807e806b99fc01afb7254e414ec35db01a633be2a4060f47cea57a8ec152f0e8065320804cf0193106b842dd0ca01ea9320906df25528162951f90ec61ae8ca8127c01f80197c065e018c19f453f0627710fdc71805900c9742057441900254c90106406e9d3881941983254c60122f0fdc87804f0667603b24ee060c403aa55410bd7c18f65230c95438041b01ab51bf19af8cf02dd90e010c8643804cf12e3ae190a416612032e18e013a400cc59a4cd4489befa94c4241ea94329041864b7ca94a043218c6010fdcb78042ccdf89a807ae06ab1172513f6694f7067c80321c48106aa5e912a0cedca95904d3b322887c964a0432590e01087431805ab807a829ce43f71d20152629bf94a1d3254e8174c963a041a7b0668c0321d0812dd254ca8177a47e66406db43f72a2010b87418047a3b7294a413a91e801dfc193b4fe066cc3f72620106b8c1a2016e0b30fdc868056d0dd3aa54824100a952507b7254a417617f06e1062d8032a544100ca9530419740dca97805380584032e94c100edca5044d57f92a0af5d0e486c122d0b4310804dc2d31d8e810fdcb48040064a0192a76d065901936064b818ec063a9cec38803fb2d01))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41f0bfb72fa9ec1016ac1a6a5a35a7069c95c42c918c183306e9c1c363b13a2061d8ab4e98be8fe8fed5bcdc81bfd07f43b43d0dcb648043ed5e95d81c214ea4ac1b4c853a05d079e95410905cf4fe0006d945a418f727306995698006d9018660e90609429c2801aee1acedc9429055a82ac1f81a6b5a45a006aa41ae96a807d061f41b3f06d341ab52706fa1c3f71da0100cb7620422b62818f75c18006a5066e819b476c832a07723a4ec10018e500c75440771fa52c1dc7e95b0403a50d41e9543290419ac2ad0018bf115d10c01c2b2250d0a3b72dd64133272b6b9068065d0d818fd8e4d90cfc18ec001837062f402dd5101575069915c41a3c06ea82e42a0192df2a568100ca943041a6a250c6482c1064dfa50c4241301a6a00e954507723a52c100ca92304032a10c1dc8e95b054f1f63a00565cb5cadb32700b763604018c408163b761a040060a01bfa1f43ff0ab301b2cedc92090463f8536b6ca84a058ce10ea4ac1b7c854a06df210e814d26fc001bf41ee0fdca48043f72960107f00ca841057c81a372e56fc062cea1724ac10689807e406ce01939edca92905a95aa4f0ba7318069f210e8101fe5ee1a494d11060c41af35380689d4c01f134fe2627cfc1f801b340ba74380402e1d04106bac32dd0e011644c02dd0d0106b9c18e72fbedc8429045f0f8c3f72da01 0x10757640feca780548c19f0063ca5e92b06a17a4ac1b4c753a06d3294e815e907f3f24ab753e55df6ffb1e813660018e0064f9e5f306cf1bec195f4af061fc1bf343f4770f442f72b0f6fe93209041a2f2630689c1a58c01e01af7067a48b419d1a18b7ca85a041b6e75c832a069d7a4ac13773fa9e81001938062e985ed06cd9bd57c41ab0065e9f651c41ab8063f02992a4c007543204c062240372a1011f906bf98a41ba41d180371d06011aa74ca93a07fa4c4241fdca929041b4e74c832a050881a23001930062c97452841b2e6ed0fea878047c9a0dc75480403b720c100eca81041b3606a9019a472906789a9c83fd0650fec768048c7ea85a04193c854a93b042d9042013a90b44710fecb6804372dd201100306401c693e43b5062a4ee4371d9201cbea87a056b83fb2d2014d400187b2003fb7001471061841a7646506194037261010d7e81a772f6061b1ceb73faa28117b00187f0b12a3a95fe3b041afe3ed066eaa578cac1001874061f03fb26201060c83d84902d02b55e02e5fe11a81aef38d08cc018e927f0ae5bc0af3ea066fc1b6f0b16b66ba06bdd5d039418754620b332e001872061e818f80f50ac5770b8469060e41bad3f95b15ad06bd9ad47070e8fa5b9419ea1fe06791106ac819ae3254cf00ca8330773aa1e8156a17a4ec106c944b15f99ca9d7a4ec1) (cond (Nat.blt j 18) 0x160aa19b41c260684e355d214ca81c85e93b043884062701cd39e9d724ec13a90b75328041ac04fedcae93b041ddd728ca8106f8c006da1db403aa4cc106eb403fa4d41663069b02d00066b41beb064bd1f81a7f06d9c8069cc18fa06c95aa01b6b7e25418f4063b81c624ae0b40ae26f4b80dcb878046661065f0f806b02caa57b0ec166e281a69069b41c2176ca95c32b05c06ae869772bf8ec15fa86ca32a041ba0001921064a419a7478069e41b6100ea835041a6c0dc8328044ec18f206bf42b41ba34aa0dcb76805d85dc56e7b24c8241069bc02a4c8410ae2e1d324ec106c8c1d11065e403b20d415e5069881ae44600c1bb2065b7da85a04537f4b0002969d70cac175ca92a0591f2a3a4ec11c0063d01bb8063c403aea0010638018e6062e81c2e0a00a1072f419a13e720bfd0e10a56b97e18b818fd00dc87604833342c26b3a04a10755f5cbdc87a04a8c29d7f9434196f06be45dcafe9b04372a1e01061fbb2a14a4106bc9f940063b41efb254ca415f10fec878041cb5263534530ca8e95b043721920106eb4ca83a05db5920c8681a83e92b0419f8016badf7216813710b7531805298bfe95319054bc0063841b81a01a52e128018a8061f01bfc067070d41be106b9d7f01b67edc950904192a0b406dc0f52b06b909072a8196e4253f6063a8c84fe88e4db91bd78f72fa5ec1 (cond (Nat.blt j 19) 0x1481ab74f257a8ac14f70b513f7294a4106cd4032a58c15569cc001b396fc3e412a12406e8c19b52286786b00b30dc8748043721ce016fc7243ee119c81d819a952c864ba2b049f41aa40b2c8ea96a051b0cd53f93e93f00066c040608c18bf0dc8638053d3b2190a41061ed3e004fa4f44f8ec86329053d42b01a2600197b065cc4853a82a1bc8ee819e16bc071bc4803e803fb29010feca88054a019683ea06ed41b7f06dbc3a4182c6fa6f21f800c952507b25482413e2b8dc96a041aa40d3cd3b53c72a18ca414ee06dc419ff01fdc18b306df93a7aa190a41061c13b400fb2a54a41001970071992fc82f90609c18236e76b10dc8418043721c6013ad07188506bf018e9072941b7606da15bc182f4b236a0ba631806e3729a81eca6329040065881c28065a81c6063d2f36ab070f92e40254c9416e03a877806f941bed0097523043b439c3b818ff062bc6d478559c1be63a83bc062a4c19b8418631e000b87440418200b84318043725d20184c963a0418b100193b0e80e20e9063e8eb82e1d0e011b087ca64a0418b07b03ae0dc973805ce5906816be0b8731804006b8419260fecb880418e9062c42d4ec8acdd2e58e81060e06ac0064c8193a066e018f9071b52e41c82fc2e4380192506dd81b307ed6b37c5b92a41aaa06dc93069f8c071908b97b41842ac9170581f01aa23ef6ab 0x41832061884bdbc81b6537b06d8480f11320e0172c8ea93a043e83721520106ca5bf9fe80067a41cb2068e01b64070b01db66f1068901cf63402a5d54172a726722074981c6f52536447942c060b8183e4f16a406cf56e81bad5311a16f60c6a80372a04116d6f917b17c00182c06ce41b3d076cc183c06d8403721d010ea16bec8f93b076fb21e8106eb9aeea1724ec10eca87807b2be4ec1feca90905db28ca81063b80066f41a2c67b06e901db2070c01a36954a93b05fd0eb41b6d5b606cd41b2b067fc1822060997d81c3f0f7070e59f9218006de81daa223076a1b8c1be420998747b26906cd1bc41821060941c6207181afc6073a003fb2541065b82d003721c0100dcb70056c81b7f06dec3cd6d0ee5ae02d819bd1c82c1b27371dc9ea3b057c4d070d0006dd41da51fe06efd1d81b2f7fc070f5ae8984991bb01da395a532a04372552016bc1640ed0fecb78044f4706be85896c56b42c43b819b8dcbea9b057f97b832e5520195e532a0403a94dc195ba32a041afd001b6c6b50e613d23823b6e313bdc9fe3b055e839d7a21b24ca81ea5fe3b041c2b53e6aa0a80019fa2403b25541c95e32b041bb0137209181d76075d01aee32e531a04cf403b14dc1c95ea3b041aef06bcc2925728ca8106cf029000669419adfec9529044c7f7254a410dc96480437258e01129067bc1ba743b))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x177b069e01bec00cb95305d80b9cba1dd02941bf513a06ffdcd98e01cbd43d4300086421041af05bf0d764380439d90e016fb72d6b11f806b80c0db843806e3255281b84c92b06e32a5281b84ca2b041b6d06d97b72882410638650e886c13765bab8c943a04c61502810db8318040062f8192e06d9ee1724ac1001cb7070d4ad49dde0699c6f06d866261b53322b406dad28899c01d90d811b75bf006432105cb80372e101077066d43856c56ad6bfaa18ca415ac070bc1abd001cf2068c81c2206f986dc6c5cbc580f070c0ac8ad5cf41cb22b04e42722fd6568403259541069841882b8391d3d672a06f07406fa4d06edd8904901ae7068dc1976075076edb95290402e549412eb952ba0b04192d7a57a746d4790af863ba2b042bc2b58f803a9494106cba56e886810c9510807fa94424120325906010a4964ba2b0436e58e01001bf5068941bb9068d41ca5301c232a32a52a87307221331aa1a400edc87042855ccbbd0ec853290486fc0662632fe2a006cdd09d6b1de9df03d91891b819a40a40192e94681964a21b0432d90e010cb96480418fb963ba2b055c818a6064f00067f15ac8b0db568ddd41aa43a642046352a06e897b50841bea62db4d853a044ac18ea061e0fd0cb01afd004080503b255201001cb506d9c1c2f076e41dbf6f40689c417c12517640572a074a81c73227430 0x41a38b96c52b0436e5ce010db94380436e4c601065cae5314ac1087310804c6508281001c71064062901b2b062c1ec9fa9ef86c04840071c01db23f107a901dbc67f67d58037214810629018604fa0085432041e037210e01074841801c2f076ec1df8074bd2bc36e1860100db86205281ad0700c864104197d065ac1c7a060e46f55a0cd01ba806c9018a9141abe0dedfb61482410f9066a06a18c8707707c180071a01daa005420305a079f51f01d297be076d4371d8e014f10086321044064d1762e318420a058ac1dc1833b83ca2b041afb06289a7b06c000ca925041c3900feca5041e764704757b72c1c68076b81bbe3bd66d06eb8a629065fd2946a954319041b377ec0db8548041d7eb85ca2b05406ced5066a1932e4a81001c3b06c94e0d754380436150e01061e8186e76ed7ec85a041c6a001c3767229eb8036e1c81070f81b7c5fd00431030435d8c60153e0608dd9402a551c106198ee41872061a2a50c42417350d8541805df88c51d8384c614828116f063061001c2f00cba230418ff063f585f7717d45b5ff42f8186d77b011881d7b2f7301b7f70ea802a480c1063ed7d57cce8419ab7fb7c1ae4b8ca43a043b2e1a01069ebb2fea6c1061a1dd80763cb8642907fb294a410d86438041bfdd8ea96a072a590a410254a882c1ca9520907fb28824106fdc00b7ec96429040) (cond (Nat.blt j 23) 0x421cc86010770097321044edc520904c65482816ad07206e001cae4f14ac1073070001ce307895306dec18700788c03ea54c106bac2d41e3052b52d52a0ad067841cea5e03aca95ca2b07ea54824195fca2a041941c3d00fca900403fb29c1424dcea97a04a8c642206ec03d0b0f3081d7e4fe4f10e30628c2b9a8401a60fb081a6667c0689018a60b747f0b80019af0d8631807ea58ca410b5013fc19b63a1070d54881b6f061901df707643280444f87f11f506bf059859c5a8307b984a41c64066b7257e8ec1001b2066f56b0c1879001aff06dac1860077cc193e061e928fea54ca4166d001b7b1c1e69060c0182e060b01d7b075e4036e19014a65819374650db7548053b51b01ce106798197406bf41c2d00a93250418f5063cc1da6071d7eca5a049bc1ba506ed7ea85a058d41c68071801d30466001ca900dba87041df81c5060b4182906094036a1c8147f072c474e7061e8196e06da41c2700db8560418f30db5438040077a01b70071a029d50e01068d10981a3a06cf41832061c844ee06ad0fbc006b941df0077c9acdac41a96062e418750c1b347a34aa1f70db763805e06089350006bb81c64068dc01950c010ba6438041d3a060b4186d0095432041dbf1694e800a642105ef5fd5bac0329094100ca5270403294941068a01b7f00ca547054e81c6a3e6b9c543a050f01aa0 (cond (Nat.blt j 24) 0x5aa8decaf4036a1441543a92b041d3e2a84f000dca530436dd0e01b7ca54a04006fe03806980372150107095ad029c184ab8298192e5f70728dcd00068acbf4bdc1cee57406d8418a377923d06dd01ab9073f00372e18106bb08a01de707ce46001b6e20becbd43fb28a012fb1b900eca9105d8c1d22101a2722522757007cd8186777306cf7b7294e4123896a532a041ae7077880623b95ca2b042a8187d060fc98c0074fcbd01eae5650b84f962306890706eec02a5514106ef01935dcbfa9b04981d806c03fb2d601061941931077a12f41f94f819a706db818e9068dc02a50d410e3072e4388036e15016a706fd81e0006d84bbc18aa078f659328ac11b5132002c019fc6c1cf307a80372e5a010ecb9680420d1802e9bb8ba8006fd81bf82e9001cf706d8c1ce90ac067e17d41f418360ad0749c3a8c06ebd4a4193606dec18640cb953805dec1dbc5f7065f41cb06b142f154c8190c82015ac06d8c3b1d92012bb00ec876045c1c80af4006ef031d50e010672e22bc720dc7ea5b04371d86010aa066d018e0068e81baf064a8037215810dc5438040073b01b380a1067b54854b81dae079dc2fc187917d078b04a84ac3cc1977068dc19b54bc5b86a74eb3f4073b818af062cc2f9ac40061881a78072ec1bef06cfc1eff078ac1aa05a1061d16b56910de50e94ac106aa5abc18b5075 0x1068badffa568107e90ea9bfce841e2a0659cea433e9001be1078ac1f7243f063e01de7063d01dbf0cb0f5541966422066e893ee00b7634041bf006ac41cae5a13e7001bb4075c59841dbf078a41f7043d063c81e3b067e81ceb764061c81d7b063d9bb121c1e691363cee8bf1ec0ba54c54c01bef06f85bf026be07abd588ae81d7d7a6001c3c063d41df2073e14c036dc86010e33393a1094dc02a9b7ca32a07b72a424106afc0079ec1e2307da90dc18ec00b87510419b166106a8d6a80076dc1e2107da10d418ea078cc19f20be063b81deb076d41de30738403aa488100ec922053d47c4c94ce9db078430087521041e3e069fc1e640648d69819ff63d2b9373001dfd07d910c418ea3ae85ca92a04af0aec006e9819aa077ec1f6242f0639018e80769c1c393e106f841ea107a8c1cbd736061901d6d07de5acc3070f41db16bb45ac14e0bb81d71072fc1d6f523dcbea8b0550e22ab44e94006e901c2d077e41f6000e9525050b018e107be81cba066b5ba59b1ac82f02e150e01065b019019b2065901d77301cbb065e0900edb55076dfa16c1dbeca5a04193d6280bc070b8318c860152a0759f72fa56c12a32eb77173d00dca56076ffb168106e064ec007ab41d65633521060e803b72dc100ecb7205db0b98076d76f07588186f003e1aaddb01d61001d76070a0196d076801925))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x51981966071a418b8077841c3507bdc1ea107da0b074f41d39074bc1d37536076cc1dab074ac1d27067b019e61c984ccc23aa7e8011941965066cc3fa54e01079fc1a3e46122fdcfe95a0403b21541c8ea95a0419ad6b50e8075b97c1cf4006fdc1d293a5d8ec95a041ea407eb85ea2b045d43fae1a011a74a8072b8306bec0071e41bf307de01e6506600eb922041fb607eac1d2406ee5247853a4a607cb41e28077e01931064b4da9de41e2e078801e7643b068d55cc4856181dfaa85ec2b04437f92ec91a041cf600c9211040077d81e60074908c9637b076d9eb419018b7001eb3071ccc00e9755041e3e07ec0c078881fa5472077c81927064ac1e28077e81e70068bc3ed0067b4d901e2007d8019f3067e490728002150cc137a730006432205dedea773fa5e8107ecc1d61074ec1d3d0b7632804bacd841e28064ecba6a3b24e81074cc8acaecbf4b9cbe7213a4ec14232f2b7dc84a05df19ac006f841c6a073e1c9daa83e819ab0a3dbfe95a041db566906a674073e419c19b6001bbf078d01fa600a9425041df707de919c1de7063f01920077f41def079941a240f01419e2076fc1df507cd41cf5067a003aa5401673074c9c941c703a76a60f67019a707f067b403b69481066073d403b255c1379066cddf41b4007aec1e610085425051079b81aaf06ad41e74064cc3edd8601 0x58a11b8007c881c3b070f929c19a7072a81c7607ce01d2207ee01ee206a841fa76c1b01881abf5ea7e77a87396387387a3063dc01904001763073b41dff501ca714facfa81cab3e47f80658819600dcb61804dc8dfd1b818a54300dc861804b841b7206b93b2a48241341965632001efd070d81f7c06ae98ccf072ac1fab072941fa259f8818f2077edccdcfde8c18f4077f41f3307d8dfc83b2d8601065ed1a8ff50b0498d064f4af81ae12c02550cc162f5a606591697fb2a4a41ca9432906df615281b7da94a0763b29681734ca5432905506482c10ba5418040072d01eb2069bddc419bb6bf463077077d90f57dc025080c10749dcbc18f2001f6f06ab5898036e5d01071f41f7d141d236f1066e11801d17d10e81ab4078e4ac4196a064981ca5071bc1dbd001c2507dcc1aab2cc07ab81a6d5b676f774473065cc1c6200fe98405fa8c149b4187c00c9543072550ca41073fc1c61066d0183843c0700fe8738057bc1aaf435001c2207ba41c2507aa41a685b176a07db802ea1d8106a95eb41e2c46d065b41c70062fc1a6507eb8ec8ec41c727e3064a419272aa3333670f2101db2071e81963064c7b2a4ca41eca942904ccc1e38334066335001c213af071bc19263373ae7e006a89dac1f6a0eb76180403ae1d017e00feb6180559818775ec5f6070f819ab060dd0ccaa01aa9001bfa) (cond (Nat.blt j 28) 0x172262507086e5b28ac11eb1ec06cf85f47bc007ca819b71e637fb8ca54a040071fc1e3e231078c003b6a581066f8c066f02838076b41dab069b1d909f819b4064b8192c062d81e650798436590e01062dc187907be88e1a901b6d06cec1a331ff159e019e916007df0182166d0076434041fa9262326064d018b21610dc643804ba87ccde72e14824126706de898c0071e41e386a006cdc8adfac1e2c1a37e1067941ab1954a53b04af41a6a069d803a8c941077c14e81abd078e01efc07be819a376d854a0419382e567a2e03740a0d2e324ca810db821804006afc1d2a3f47bb077b0007d841c70073ec28c1ef94be06ae019be611076d41db10769c1db35ae078ac03aa6101078881b01da2075f81a65068ac1a2500fe874043f9d5201141d267b70a90a0f01de80ab75ea93a05db6a4e813ee0d75328041e3d1a0001cf407bc81ff8076c01fb97b11f10b50fb72180460edb76804036dd881061901e3917d0f5faa56810048c4ac000fdb73076dfa8ac13a307dd1bf0183d001c62073ac1f294ae066b81cb1064801e29073841d6107ba41a7c6b6071f41aa807eb81881ae65f106bb1fb9d818fdcfdea9d9018fe5f7cb7d85b041cf8078981ce6076f81eb400ba85605508506bb01e71066881cb9072f4183a077e4ba5390193e001d280679c018c400142f1ec7631ebb7da95a0404740a8 (cond (Nat.blt j 29) 0x13b507ab9eb418419e756f7a806dadda81bb306c9ca801a750643b95f8001e79079acacc26f17663e806ea0b06b73e36f001ea8501caf070ec1f6007fa08afb7290a411f20a2ec186c70032e98c1067f418f35f0575076801cfa00a96470403729541943a51b05e841b6476306cf1f0626660b93218041c6122c22d22e06eb40258c40122f070b06f46ec06e873d3bf06dfc03f72d01066e9cd0d940286062e41cf032e070bc1c2b2092ec07da019f5317f16d9b981b71061941ea657a0619c32e58e0106db1ed1ac89e8da09e4006bd5ae1ec818250019fa23b797e0206bd1addec41824001e7a189b418b5067e41a2707ee8183f6ab543a21b041b6a2c1c6e32900edcb3040372e1c100dcb77045f0c9cd843272001fe507f8d5a80079d01a2107ed099c1c2507084b8819eb64ba21a056adaec1b66079ec1b722b9177d8eb96a0403fb2d41feb9529040072c01d90c201060cc1fae079a01821067b41e3e078b01c2107c987c47c82062ac9278001fad078ac1c2007c947c07c432990e010076432041830067a81e6f078b5db80372dc81071f40372e08106698dd07bfb729424176606ca5ca16d01b7106b948f81a330b8310804dd96d40079981bfb1e70628c1c6d13d07ed018a12f61c1ffc535072e81d6a1631eb06c9d6c81b6506dd6e7290e81004320104d8c2e4c820187ca43a0418ad 0x13fa87a643a05c6548281066b0fa888cf001ff1074073edaa41a67076881a750ae062b42828073cc1f380a2e4ba47062bc18b1101ab36ab009643204fd95b96dc2b041f603f4078c99071bd8001c41d29069916c96c0ba0b8d2dc18fc07ce41e2f07ba45b7dc96a04007afc1a6207af56c01d7d069c08b828232fb0a9062a01cee07ccc1ea515cadcb1e801be206ab8efcb918aaa57b0ac12e52e0062f418a95b9078b01f36062adcb258f086c106ec2e3b25a816f5001ebf071d09801eb90c1a3e068d8192c074cc193028af447bd06aa8fbc506fa8626d06298007af81a3d07ac1200dcba5041eb7073a81d7b1c1f2d069a8ec01ffd062886079fc1c7223e141a34064a81d31064b8aec032a59417ba06a9e99314ac106f9bfb148241268062840075dc1a6607f061f81ff907aac33ac078f5c85c88a90fe01bb806a901ee176e2ba2b206281bb818a206ea00073e41fe407f841a37075d81a6522307fe0bc01eaa00eca9304ea81ce407c9c186a678073a818f45b007aedeeb2a58ca412b40096430041aa067807cbc3ee1ce013e30b8730805cac03ee610106ef4f83ee548241b95ec2b041c39077e9ce504281a94c21b040073b81cae07aad94c186000da97604036e9cc1068a81c3e2ba077f41f63060070890068e01feb061c1af01c418590a882c122d481b7b071fc4342072f418e7062)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1637003c81d4007d8c1833001f640a8001da4063d800a1ac2c400768c036e6181002868720001d3f00dc9760400a19002ea1c81001f3a0b500286100ba86204007cdd89800a0f84e000a0fcebc00a18c02e19541001dfc56100283f0087535040075ecabc0075bc03b648c100286e72100286d6b500286c1b300286b6aa00292d00632130400a1c0024840c100286e00321030400a1b000c840410028620ac0a0b81f20077a8c4b407b881cf71f106a8402a1d441edca75904032e9cc107ec59f81a7c075e5cb838c811d981aea0800a8081d6e3ac06cec1a690029dd8c1bfa7b05e0068e01c2c073c01cae07ecc9f81d41a7a43a32007c064e81b2e2ef3aa002981ebc072b41fb227d075c81d760af069c402e1d1c10769402e951c1077f01ca584b543a0598c1bc00a2075c81eb8072a42ac1faa079d81db006f9c1ae373f069b41da2077e81ca366206e002841a74601d20079d41daf5a00a1d01aa20a0d498018baea54329041be5241ca70a9081d27069ac1eb6077e01ca166006c001fc1a72581dad06a802a41e732003b728c100eca97053c14e8283111e998e16d8ac818e6068b8c9c372dce012f300b8732041aba001cf907cf81bed06db41bf9060a818b43fdb8ca96a041ab87b4001e01a6b076981a790a0b01cf707cf01f7207b98a073fc506fac1b6b06fdc1f740b871080418b1 0x5ff028cc0a69429a30a2f879818343741f0071f5f074b41cbb06ee428280708cb195c3217a4ac108193f6255a4060f0ed51b41c66001f01f6e5e50a2f01c7b1e453b5f6067a56d0207dd0a801c3b2b00719428ee065f56d41fb007ea028787ae002fd6c7ea95a041f800bd0a5f8cbcecbb3ea5e81ecafa9b0403faa4c10785fe1e95350a3981b4d074e5d72e4a81007a018ed36207e981828065d4006de03801b6a06dd9ad5ff43dc1e77079d4293106d881b28062a0306ed01bbc943a20b041ef806c070acd802dc798006206ba01ea32d4f1fec1e7506d80287d071801802f9acce90252816a068a11e0cfcef406c70709c1b35005ccbf401725b9005c56f801705e7005bd9a0016e472005b419f4005b019f5005ac19fa005a8c8c0169dc5ec3b040167dcbea3b0401655be0059372ba4ac1005881d63005859b801600759c013f075f0013e0769c013d077dc013c2aa004ed8b4013a0788001395f6004e19c40137676004d84900135078a40077a41e38004cfb728ca41004c7b714ca41001de4062ec012e07a90012d234004b04e4012b3ae004a8ae00129edc510904012707b9c0076ec1ef2001dbd56b001dbc63f001e610ec7548040078fd4c80078f8b980078f4193e001d730d97318040075c4365c8601001dba064a40076e57b40076e1b8c00f700edcb50400f500edca70400f3) (cond (Nat.blt j 33) 0x1001cb80a99c2a3f07fa41b828e5073a01b3e4b114287d001baf6bd07ab0296e0a480880bbc49803a509410a3dc1cb6066a080ec57606ec96942829078f029ae0bd0ebdb6e94b04b89f8c29240a180ba849819b70a8f81fea07f981fe27ff0a2c92b819b857e6220a1ea15324ec10c2e96bf6fb29e8156202dd724ec15760d753180418f33f20689129c00e30690e244b0a3e01ba70a3c07e01caf06684b9c1c4800ca920044069936e3a4ec17ed2b20a3f01c772e20a8e019af07f881fba0a2a832e0ca0106556c5b42b40f47bf7b73e6538002f8d1c1ba31f411ac41ea00a588286e07d06c8c282c0a6f028ee065cc28ec072ac197d06e9c28760650a0c02e80372d881b6da54a041b7106dd42881c73075c41978065c1fd01d3f072e48a02a3006fcc19ab2f10003aa48c1da9e92b041a3c06ca0282b0070b8182079e81bab0a4f03cc1dc183007ae01afd07aa01801a3b0a0981b3d0a0a828224e806cac1af90a3987b81ca5065dcaf419c1c33065d0196c7f0074ec1cb52350a8b0183a0669c0146078c01a86c8293d6aa060b86cc1b14a04a430f2074981cfc071f01c7a06fa819390678d4b002e1cd0106cdc6d81f5da9da000bd063e41c01b384a507ffc1a3843807ad42e550e010028af6e30a7d8007ee830a4e1a941b7906ddc3e41c6906400ca92204a8c007ee170b106e8c1bc1af5 (cond (Nat.blt j 34) 0x1853a91b06a0f086c14e307eef617b0ac100a0a0c41ea20a2a41e7c0a2fc4fc2a360a3842e1cca0157d07aa41ea706fc401d4c881075e0025cc4c12c2830ca953290419f756746c53f077d9cf6d3654e81b4da93a041c3ca93c21b041fb20030a69c0101daf00307acc0084d8070283d079c028b32c1f2106b06fc029a36f022916f070c01a8f9428bd2429bc10282f0a0941e761b05721b1122075b801d8c4811b2b95dc2b046c839c5f46d15bc6cc1dea0190a0e8807bf81a01bed6ed16c070b428b2079ec1e6d0a2c03075ac193e53c07ad36fb2a28106ed818a8001df33bf5c2838181efc06606fadbac5a81c2b0a2c01e797210a5f83ec282e56d0d8731804fac1bb406aa81b2406a901eb143b0b51a3064ec18203e5fdc5209041dfb3e83770140a0d4307be418c1be86e8167070a0297b079a028ab0a0b46946914b81ffd062901df006ec81aa83bc06ab01eaf1a01a107ae46881939a6c543a041d6553a3e807794048283306ee08a44b0407ef5a00da923041cfd06bcc1b6300d76120428e10028a00af06cd4283e06ed428fe072f489819af6e33c1bb95ac0a2a029ee0a48028300798c29b51c286206cdc312e066fc2a6407fc81fee073b69720ca814b507d0a2841b6224007ac029722f012b0a4981d6b075c403b61541068801c32a76d54b04283806685107da89988e01c23 0x10a4c02922070dc1be10a6884c429a0066a9cd01aaa06aac5d81bb706ed4189ad82aad0a38028be00dca76059f829c5a81a312840a9e428ff0a48c1bfa26553086c1c9541090549c1fff06aa41981dee001d7d077bc510282a00e9215054ec03b2448137d32832607ff00068818e81a2c37c74282b001eeb66c06dc4183cca85329042825521067f405a15e166a001ac1a47dc207ba01ea00a4d428f5076b01fa35a94c1c2c729001981e730a3c84070bc3e16a3b2a54e41feca959058fc18a25a70aae0006306513f0a2d429c1bfc079c028ef07ad82a28064b85841ea600eca95047c828e200dcb4204292f0a3a4036a1c015fc0769428ae0f20fa1264a90a8f828fe0a3c01c250a4f13e42970722069e01a791390fb6a46a1068803893e18c57ed4caa42c107ccc1ffb06cc019f3b4d863a041dbd076fc1a780a3b1f8218ea4ac101e75c504e028ae0a00a2f029f607abc2a210649c28f207f981d6f076b4021cc4c1076f801d0c48117f17d13577217b1270a0901ce51340073214041cec069c0876916a873a92b061cf64ac106de941c1ba60a59c28a50a28c2e01b3aeda9109044097c81bef5f12c1ff24ee067a80069f003b2a0c15ad0130a7b428a5120b64d92b043fad92014f806cb0256a5aa6330028b00c1aaf07fc13fa94f24ac107fac19f00679000a28028ae06eb6d36a0e81))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x41c7e1234bb4c2c41cbe353e823a877476e07a9800b50a2f01f2d0a3f9206e755ec1c7d1c8c1f0b8740805ef46d140a2f4b06a944852e57b53e02b270af072f019a40a4cc1f260a4e41bf406ef819fc073b099028632aa57086c107a8dd25442817e9749310a045e82baa4f146c1002c82bc1a17575071dc3f12d17a064f3079ec6bcf0a2e01aa0302b220aa072dc197f0730a2d81f270a3e01f210a4d0297a007310205c650c281079f5dac1bb7067d45b88f6a5314ec1749631a04c89ed018a2072d400ad1c2afd0631aa48a0a2cd5c01c720a10a2c41f220a3cc1efc0a4bc2975077b81d6a077d01d702250a6ddecc2dcc860122606ecd6171643952b041e6e0a4cdc64c828107ac6a4f14ac1b7da93a0400a30a2ac1efc07bd8296774c56a071b03c4286d0097213042e1c86011a200dca820428aa5ba0a3a829260a5b05e85e41d75062db2a54c241eda9539041d6b0799c29ac06efc19e7071d538bfb0c8241624077881de81f9007410205c65082810799aa530cac1009641204296f001e920a28028e20a3a828f80a8c81eeb0a8f4196307be429660a4801dbd1dead7fc4d0685a94317195c532a042b428691210a6941ba2001e01dc1e81dbb7a91324bd072101ca1738061b81bb71f9067b32590ca41067a0016d7620a1997e800ab9c1bc1970071f8007407bcc28fa17306ee42a70 (cond (Nat.blt j 37) 0x10a6f41f7006e881efc62907ecd4cc1f7d07d8829a5079810072d01eea0a6cc29bb26d0d87108041bfb0c19ea16e64a532a041ec00f0078c429ba07db46065e81b7f07be58989dd8072a41ba307cfc2972078dc707b9c2a6c087410805fcc1ebafec5329042e990601a64c53b0400e7078b029b507da1307be03bc1abd07bd02973007072ad2066fc1f740728c20a7e81e2b0639019741ec003951181f22072a819be07dcc1ca20618c2933068b03846ff2a4c8241076d46f6a5728ec10a2eea5714ec166906f0a2d01b65072dc03b14d41065a41b7a7ab0a79400e2301f330aacc29ee0638de881da1063f0b06cf420acfc283a7ef0a88829b40a5f81ca9067ec1a6a724063916b98e400e10aac818e2063ec29ed076801af806bdde84b07ab81af910e882af8098842ec39c1cea07d802967003801af606bdc1ead06be033b177d07abdddce842af7067d8a0aac418e1063e829ec076ac19f71646fe06cec1f3125e802aa3066a4297c0729dc899f42976063881c6b079858dc3e53941b25fea8529041c76002f82f019f4202aaf062fc18f80a7a81da9067d4589bf01b3907cbc7075f5df82aa10669c1ff2073954e860a5b01ca507ed02964063815d41c69748321a058d02d8c86010f54e106c86db2a0e81fea83290400b907ca83062eb6faa5e810a7901d7763d0b2063001e81bde57c5ef 0x4a0a1949c87b028a92fa00a6203048f41fad073bc372e120107fac1dea401e36060cc18a8061084310805cecc5d88281b7ca63a0436dcc601013073bc5e82b2107da422f3347956c803923c4bc4b110a1844c08819c40298c8411ea0a0f09a41ce706ef48e86ec1be107ee0287407f901e292403294dc10a4fc1aa9062881a6d067ecbbc182b07dd91902e58c6010097431041f2cb94c53b0436e5d2010db9418053d81e6f0ac681ef3419320a04ac129801849819fe874ba3b041a20067f801c491fec6d12b81ce316e0ace4187e066b8b9c296e079941e3b1b91a606f856d8032e1c817ef06ce818ac066d86915881a7f5b40030a7f00088a800c6bc00c29390020a4e800fa0fd065681cbe07cd86ac182c1671fc0a38d4074881d261c563b560068f5f9c192f07ecc19ea072d8187767e0a59c60749029c1b2007ba840668419a7067f32e18ca41078cc1b394a62a95ffd8ec96a0429a30a3003e83dd7072ec453d443074841afd07b9c1cff1640a3800254c981064ac19e66370748829a306107c983f41afe633001815072e42068e01fae072c58d8297c066941f750fc003cc3d0e073f1f501f3007bb81f660a5e41e38078f829e10db7418041f733019a0072bc1ba506ea49f41eff62c109fc9f819ee0a9c9fd1fe9d2e98e810ad9698f14ac10678400f10ef6c1e3424197d072b01ba6)) (cond (Nat.blt j 39) 0x56864a32b04287f005b05c01cc5b97a82b3d067d01bfb067f419a8078c41e3d075e4196f074c46e81ab006acc89c296c073c41cef265068f53fc18eb068887d1c94183c7790c372e1a012244b11ea062e5988016e16a07116c078edbe48a8a06fbcb63f062fc1bbd188c8356e418320a05cb4c005b05a85addb6e0e813035d906010a7c01ee7071ad5c0c56f0059d6801f2207ca01e7420006706b1681662a30adf4287a6c890b0acd42a6c067b019bf06fcc19f50668159828a0075c440659c1a61074a46c93dc19fa1ec6fd7710828fe1fd0a2e819276e957f079cc51c18b907c9c016716506a065fc1966074a01d7022700da951051e01ce5067e0297a068ec19f91b000864330418af073d0799b981be6b84ca3b058d418b506ecc406dbd5cc18e1072ec1c27064b829e4067a5d36e0e810764108055881f21226579001905845802b7a07b8819e70a3d559d585599936e0e81854ca3b0429e5071800744f81844ed10a1b02b730acbc1cfd864ba3b041f761a7387102b200679c19ea320079f87f81f7a00cb9700420758c6f01b3f06dcc1f29063956f46f52a40067b418a51bf1bc6f9073a0065a1376cd0a1a09d41fb1073cc1be9076e479c28a007fc0296c181a7a541e3b07e8c1838062b419818ac1dd85d0e54ac1211241f3a1c2a37962a50b0406965c4d18201cf61a10aca01f70 (cond (Nat.blt j 40) 0x41d6c0060a0bc01843b20060c7e001821730072ae0060a6e401429fa0040a88400c2a2e0020ad9c0502006ac1c2e070a01fbc0aacc2bbd3820affc29a107a8018706af0ab8599001aa1ab1ae0b1481fbb0aac97dfb6e10a416f6070b01ffa0a8bc28222a2282a67076c81db61f7069e82a371099218e94ac106a8c1bb107bb41ef3079c41ead0a9d818b206a961d298ec1006a46a869c2b0698e070a4607edc1db306bac8b02a64061dc19f82ae07eac1c2307ffc1d290dcb71805ec002e1c48100b8742041ee807b801dae064c018b206ea96a81f74061ed7fc1f25b294e816a10068c2a029c2a3f0aabc1863079881dac06b94192e23c5a807499ec5ac000a81a2201c230095323041a35075901d34066881ab706ae1efc89400a1075149dc1a6f28b00a5323041da60aea254e94ac100a953604017a0a1081fab0aa882bac06fdca882bee079bc19780aab98cc8d99fd9ec9a5c882968001f45e42816381d3c1e721ca01e68079982be00aa949c033602a4074d82827069c81da0069a82bed0ad97a532a041a740a7f82af80628001772281fd22d0aa9c1d340cb8728042e8c860100a5321041a22079a41eb966e62d0749c8b00372e541001e4f1c5074d4780406880ce41eb722b089ac1a63701d7b005c48d98a8296707c907f6572cca810028a1074b01d6e0a2e41a6007ca8017216e27c 0x10031021f606bc40143e0ab0014906bb40143d1bb7ca64a040119075c00102c600041ec0678c00c7b018ac003301ebe0032c1df30034859c00d1063c00082c3500f1e51c60eb3570e94801d0c501077b9cbc2b3f73007af82c3706ad0427e2aa06af81f2c07cb81eac0b84108042a6806e881dbdb4ca63a041934064e8193c00c0c1d650758dbbc1809a00081de800a1e04881c3941ab706c949d41d63075842aec06bd81bf607aac6b829be2b7069d0999bb4306fe01eeb1419a1072ec2976953ca2b0401be0e32063c6f41b2306ad49cc1d3f0aba81ea90a6f0ad4a801d210a8a81a720a7d01a73071f4187e07584991bac28f606df05fc193b06fd4010c4081064f429670a3c4187a00c1bc0e11840cd06c841ab3271074f42ae807a9c29ba061f01d3f2b3069c0989ba428f406de89f81cff0a8a01d2d0a7c81ee707ce4197d0a5e8296e853c92b041a646710022260040bf))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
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
        exists_eq_left, v293]
      cases h 1 2 5 <;> cases h 2 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v598]
      cases h 1 2 5 <;> cases h 2 5 6 <;> decide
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
