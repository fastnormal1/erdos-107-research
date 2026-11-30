import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,true)],[(839,false)],[(1144,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x407c03a6194101d13f00c98650406c02a6184101b00f97650406403a5d94101713700c9765040542e002e5d941002e40361d841002dc0321d941002d40321d8c1002cc0321d841002c402e1d8c1002bc02a1d941002b402a1d8c1002ac02a1d841002a4600987650400a7100261d8c100000007c100987550400fc00c96560400fa00c965404007b00b965604007900b96520400b100b76540400af00a76540400ad0097650040000008f0403b6d1010000000fc100a984204006400d874204006200c874204006000c87400407802e1d10101c00b87420406802e1d00101800a87420405802a1d00100b00c86420402402a1910100900c76400401c02dd900100500a76400400c5002740212008764504018021d9001004008754504000000cf04021d50010028c03258d8100400b9636040000006f0402e58d0100000003c100876350405801d94d8101400765340405402dd0c4101300a74310404401d90c81001b802d50c41001b001950d41001ac03258981001a4032589010040076526040000002f0401d949010000002fc10074323040780150c9c101c0054325040680150c8c10180054317040580150c541012009321204040018c850100e006321204030014c848100a005321004020010c8501006004321204010010c84010000001fc1003210204000000af04000027c1 0x1008e029d95201006b43fb6ce01003803f72ce01007e02e594e01008c031d94e01009c437258a01007c82e594a01008a82dd94a01008a029d94a01005f43b6d0a010078c2e1d0a01005e43b6d46010088029d94601005d43b6d0601006ec361d0601006e4321d0601006dc2e1d0601006d42a1d0601007d01d950601007c81d94c601006d82e588601007b81d948601006ac21d08601008a82e8c8601008a0324c8601008982e4c8601008902a4c8601008882e0c8601008802dcc8601007f829cc8601007f01d8c8601007e82d4c8601007e0294c8601007d8214c8601007d01d4c8601007c8310c8601007c02d0c8601007b8290c8601007b0210c8601006a831d94201006a02dd94201005942e1d0201006901d94c201006881d948201004fc21d04201006f82cc84201006f010c842010019403fb70c1003bc03fb6d010021000ec06000edcb50400ea00edcb00407003b7294101a00edca30400e400edba40405803b725c101400edc950404803b724c101000edc850400ba00edb860400b800edb8404006400dc98404006a00dc97004006800ca97304006800ba971040000005f0403b71941005dc03b25881005d403b25801005cc03725901005c403725801003c803ae5801005b4032a5981005ac032a58c1005a4032a5841003a802ea5981003a002ea58c10018403e61941) (cond (Nat.blt j 3) 0x100ce4adbe61d8241008e7b725424100ab7e6194241008d7b728c241008cfb724c241008c7b7288241008bfb7248241008b7b718824100ca4a9a61d88241009fe6194824100a8a61cc8241009ee618c82410088fb724424100887b7084241009ea61c84241009ce6188424100a9c3fb6ea0100a943fb6e201006dc3fb2e201006d83f72e201009fc3b6ea201006c43b2ea201006c0372ea201009f03faa6201009e8372a6201009d43fb6de01006a03f72de01009c43b6e9e0100690372e9e0100ce43f725a0100ae8680372e5a01009a43fb6d601005f03f72d601009943b6e9601005e0372e9601005d8372e16010098832a61601009802ea61601008ec3b6dd601008e43b6d9601005b0372d960100c8437259601008cc3fb6d201005943fb2d201005903f72d201008b43b6e9201004fc3b2e9201004f8372e92010089c3b6e1201004e8372e12010089832a61201008843b6dd201004d0372dd201009943b61d2010098c3721d201009843ee1d201008fc36e1d201008f432e1d201008ec36a1d201008e432a1d201008dc2ea1d201007b43b6d920100480372d9201008a03b61920100898372192010089032a19201008882ea1920100888369d9201008802e9d9201006f43b6d5201003c0372d5201006f02a615201005bc2e5d5201008902e595201008f031d95201008e82dd95201 0x100dc7fb72964100dbffb72564100db7b72a564100daffb71964100da7b721964100d9ffb728e4100d97fb724e4100d8fb72a4e4100d87b71d8e4100edfb65d8e41010ef6e1d8e41010e7aa1d8e41010dced3e61d8e41010d4ecba61d8e4100cd7fb710e4100ccfb7290e41011a4cc7b71d0e410129b2e950e4101293add50e410128bb5950e4101283b1950e41011fbe5950e41011f3a5950e41011eaa5950e4100c87fb728a4100bfffb724a4100bf7b72a4a4100beffb718a4100be7b7218a4100bdfb71d8a4100db7aa5d8a4100fc4dbbe61d8a4100fbcdb3a61d8a4100bbfb7294a4100bb7b7254a4100bafb7214a4100ba7b71d4a4100d8be61d4a4100b97b7194a4100ce7e6194a4100cdfa6194a4100affb728ca4100af7b724ca4100aefb71cca4100cd3e61cca4100adfb718ca4100cafe618ca4100ca7a618ca4100ebccb261d8ca4100caa61d4ca4100c8e6194ca4100f8f29d0ca4100dd7b190ca4100dcfa990ca4100dc7e590ca4100dbfa590ca4100fe3a550ca4100fdb1d50ca4100fd25d50ca4100fcbd950ca4100fc39950ca4100fba5950ca41009d7fb724641009cfb72a4641009c7b7254641009bfb7288641009b7b724864100b9ba61c8641009a7b718864100d94b8a61d8864100b8261d4864100ae66194864100987fb728241008fffb724241008f7b72a4241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10129f72794ac10168e1db28ac1016edd0f28ac1015fe1db24ac100b86e4f24ac1016d5d0f24ac1017c950f24ac1017c697258a81017be17258a81017b5d7258a81017ae93258a81017a6cf258a810179e8f258a81015ae1dae4ac10168dd0ee4ac10159e1daa4ac1015fdd0ea4ac1016f150ea4ac1015edd0e58ac1016e150e58ac1014f52ea1da54ac1012ce18e54ac1014e52da1da4cac1012d21d64cac1012b61964cac1016b150dd8ac1015a15ad0dd94a81014be1da886c101691d28c868101595d0e546c10129a1d6486c1011fe196486c10128a1ce486c1011ee18e486c1014edd0e486c1013b590e486c1015d1d64c8681015c9964c8681015c2124c8681015b9d24c8681015b1924c8681015a9524c8681014a14ad0dd94681014a50dd886810149d0dd486810158951cc86810158950d886c1014f9518c8681013961db282c10138e1db242c1013861daa42c1010de18a4c2c1012f50ea1da482c1010ce196482c1010c618e482c10129590e482c1013bd0c5d82c1013a905d94281013a0c5d942810139885d942810139d0dd88281013950dd482810138d0dd44281013850dc84281013f950d882c1013f10d48428100e8ffb72a64100e87fb721a4100dffb72a1a4100df7fb71da4100defb729da4100fc7faa5da41011d4ddfb721da41011cf2ea1da41011c4fbbfa61da41 0x1016ff71ba56c1018e261f996c1016ef73a5968101cc6eb25968101cbee325968101cb6df25968101cae9f25968101ca61f25968101b92eb1d968101aa2a2e5968101a9a1ee59681019f76ba1d281019eed761d2810179ee325d28101beeeb25928101be697259281019eaa2e59281019aa96dd928101bc953718e81019de1db24ec101abedd324ec101ab69d324ec101baad5324ec101ba295324ec101b9a15324ec101b91d5324ec101b8995324ec101b81d5318ec1019fdd32a4e8101af1532a4e8101696d325ce8101ae153298e8101ade1f258e8101ad6d7258e8101ace97258e8101ac617258e8101abdd7258e8101ab6d3258e8101aae93258e8101aa613258e8101a9d99dd3258e8101a95a9153258e8101a89531d8e8101985d3294e81018fdd3254e81018f5d3194e81018861dae8ec1017fe1dae4ec1019da952e4ec1019d2152e4ec1019c9952e4ec1019c1d52d8ec1019b952e9ce81019b152e98e81017ba92e58e81017b212e58e81017a999952e58e810199152e18e810198952dd8e810179e1daa4ec1018fa152a4ec1018f1d52a4ec1018e9952a4ec1018e215298ec1018d9d5298ec1018d152a1ce81017cdd2a58e81018c152a58e81018b952a18e81018b1529d8e81017add2994e81018a215258ec101899d5258ec10189195258ec1012af727a8ac1012a7727a4ac1) (cond (Nat.blt j 7) 0x46a690f18ac10096327059cfa588424100b9c2a1886010ba431804ef468e93218e81fe9632905086ebfa628101e9cfd4fec9ddfe58ac31d88601370004fc4bcfccae4066f7795ac0086545056ed78dcd13b52d4b0b54b3343fc3d6eb2196813a82b043607006e3f06660fdc758054f65948424113e0a752180429d502010b8754805952482c1875c92b051dc06657714ac00dcb82042ad78401d904814a800dcba2058fc3fae92010feba58043f439caa50a4f8d89ee9324ec1019f7b73faac1019efb73ea6c1019e7b73e62c101ac7b7f2628101c9373ea6281019cf72ba62c101c819c773aa628101aa6eb726281019b772ba5ec101ab6eb725e8101aaee3725e810199fb73e5ac10199771fa9ac101d8721fa9ac10198772ba5ac1018ff723a5ac1018f771fa5ac101acf65fa5ac101cdf61fa5ac101cd721fa5ac101ccee1fa5ac101cc6a1fa5ac101ea75fb25a8101cb6e1f71ac101caee1f69ac101ca6e1f65ac101c9ea1f65ac1017a1c961f72da8101c8e1f729a8101deee3725a8101de6df725a8101dddbf61f725a8101dd6ea325ac101dcee9f25ac101dc5bdee1f25ac101dbdbd6a1f25ac101bce1f2a5a8101bb9bc6a1ee5ac101bbe1eea5a81017bfb73e56c1019a261fe56c10199a61fd96c1017a7727a96c10179f71fa96c10179772ba56c10178f723a56c10178771fa56c1 0x11a76ed31d4e810c7531807aa588241294c5882c101c8d5a83805a96f01b02ea552010ca954805dd11914421d6a4ac1e965209042e1cc60130c5d482810b431080406fb2726b457e00dcb52055e51f479c1a55842dc5859dd6cc18dbcdb8dafc896d32a4e810a000a963507a58c82413ea43a07f0076210042e1c860187a952a049b4c873a061cea4ac1417320a042d5042013630a9875a93b061ea596816af41246d3194e8167446800ed43f7212010fdc858046ec50a300b87540551d886810b8541804000c8753045d061646a620966c84c653a050fc07763a85b6634781e1ed40329d0811bb1b53b542507b74a952a04ae85c21d724ec16b93fb00e965505a83a5484241e965329059907e2196a4ac14370b8654806e3f71a8101ae54801d84813f81e15c80372d08100cba81043e829119040a865480422e147d06f13901ab99e8780370ff1d7c04333ab2e1b4c863a059e006b27be5314f906f0f962f0704f70710fdca38043f7292010fdca58043f72a2010f77aa5ab0f17c413f0600f30fba7480402e9d10118dd5df9ec0721b318e400ee52a0fba5480402e951010ba541806ebf722813707797ab0fdc748043f719201518c855be2fc434bac763a06931d8e8162e168f1d8a8133b4b700da8fa8290e818e8a4781802e90d010ba4308058a8cc09c28f21ca81fe962090452d1c8cd00))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x405f85fe4ae0628c3ec4b8877863c7642aa72c1261270b7621806ddb24ec1736007621405ddd7cde805ac393aa58ca41678b7da96a04283b6a4ca410018a45f95e31bf6e90076422057c18d1ae1dc9dedee818f40064321041b4e8d4cd4b54943c93fd3c418ab060c9c8c1813061a199c3c45953ec032dcc4100c87360402e1cd8139aa04b1490c0bb67c67000ba836050cd26fd00ca83605a06500a932704032a4d4173aa4842410ca964805cb4c953a04e85c6af6a31f75330b7510805dea951090432a5d20137c36606e0650660018b957d5614b14bf6ad6a1b4c763a04188ef01b019005293714b54b11330ca9758059812a0cf005af1ab7ed083f5494dbc3e52b4042c0793707a64fa0bf4be063816b86a8183907f1f20a706527e0a00be0b84308052e4fd407615a80fe1a836c0fa4fe36e5fa0aa6a000dcb320418f3737076210804cb94d8025884c1ea9621906d0f18ac10da9648041b8183b6a48641e96521905a3aa01ce16e4032e54c157e0f417e3620f006966c4f4364062d1ced7c0280b00ba95304032a54c1ea95329042ea592016c2e54c601ea96529059d19a13e36a7996c1a97e65b0436a5d20132b0b628df4b4c072d5740ea1743380e633a0c2d40259494132b2ddfdf01cad5c83a05c8cd83913a0ce19f001d0c8415e30736af37920025950014e80096547041873 0x11d383fa59424187ca52a051f83ec000a965304182efe96529042f003fb254163e0fec84807fa994a411e60018f46ff5468418e06b3355ac4a5ea44b1dadad5c8c1b1e84e16f1750602c8cdf06906e63b14184fdc029484c11818401d8c40176d0e906487c953a054e0029df45c4722f065ddef41d8c42013f0963a21b042a96cc1d484201875ca2b0401418b12f012016c5de8372bfa6c112222955ebdd85f06452f6312f5648d4bde54e882c15d7b1637a7b6019cc7ed3ddbdc0060f18e9898889ce0c174084d85c102ae42253e0018e606377f6252212c5cdff474f10fdc6580456762b60b8753804025d4c412e27a07b063616665d91aa04f80254c9c113e0eb0018e10076540057fc7edcc45c98cd8e59c548cee46854ddabca84a9ceac5a53dd3f42f0183f06e00dc864055886890abaa4c82410e3416320a04065dd57ec7ddcb59b418e000754120422d3e1ba01a50994f80060bd9ad77732b97754bb7a75f91f572b62d12900dca750418a1061fc0325d0810eb00ca840048e8fc8ef018ad52e52c0e92720ec75d91db07da1f2a5681963ea2b043b4f29de9cb17f13ebfa8842412bf953a21b07fa94c2412bf1fd01988e76a2b076e77e5f01ec5fe6247a04b4062a44844d1cc84b04b4828973e1c0372a14167567f0b90e00aa0096521047f0032a4cc17291edea521090658e94ac1) (cond (Nat.blt j 11) 0x40061901970064f1cc55fcbbded43b8019509c10a94018be062d818b02a66f27603f21c8c867781fc0d8aaa1f996c1134603e9943f00183a06098db01c5be88a0ad96ebd94842410b7521804006190fbc3e43e818235253690606f901cd15e0b98e061f9cb8372152012eb3630b87528047d02e14c60114d941a9bd5bcc1c18e55e52ccfd551d882814641bd060c9089485d82c10b8521804006685fed1859ad8bc4cd2ac4ec0060d5cb0af8192d72007a5b807b00dcba40418751bb3018af00a9633049d9cc087ec1e00ab0b90696a6222fea632905c8c8bcb843fb216011ea3220b85408045a951d8c281547631a0658e882c106c63c0a63e8060990e002f35316fddcfea8a047ebfaa58a41001bc182d0da96580432a596010af06a4f41b41f47e072237e001932063f9bc41ad6a5bcc1e81b01cdd85cf46fc2a9efc1a00371d10121bd87d021b20ab0680c0063f1bc41a8182a12df2a5a81066213c04987c21ea58e816fd003c7faa5964142d00feca505f91ae8ca80735063d0032a1c0158bf8480226811fd90a839504b832c0bc01ff01892e5f6b537fa5946411644a84683261200002a59541183965ea2b043a01c59ac0063bdb89c060e1df9092a54842417bb32119ac5abcc4e71e1f254a814a41210018ea060d6596886c14600b8431804c8457793ff31edcbf40372d0016ac6aa 0x41a8da4d84ef42a1d52010ba75380419632ff2f77210018b0062c418fa00ecb6205a0630c193d2f700cb761049b15c9bd800658c3d14009863304e7e42019380dc8638049ec23b7061c59cc59c42650a232f06b2797a70018ab31f8911f400dcb4405d8c19d59c290000fea95055d49d5e8defd9b458faa7d96c12601ba063e81f869929800629877bd7e906590c3f77b73a9061850643b018aadc7fe6b057b80371d941567fe6532905cf07b0eb818684ae66823c2f8332dcaf98b05dcddf49c45881845ac1e3faa4ca410018a0188060e4a4c18e14337bb7b907d27b56300eca9105bca5baa5681737063a41b402a594411e6b4ca63a042d018614a900187b0c183414e00dcb740438019889d6d42f5ed5ecc1e09d41a04801a5bb40064c0330025d8cc15770647b15b3001828060991f15d019b07601d2f019fe060c1ff03e86065bc196d7f47640b8410806ddb28ec1073417620a059fe58a8c2c101bcc1821066ac0258c8c1060a8032e4d415733ad6b700cba31055a00061b818af24ad48ac0372e1017346b606285ad1cfbfb24ca410a273b5ab5293332ad427060948c47e4eec18354794770a17a10dc754805eb9e88c80dd18c021d4c601a97f65b044851987b7fa5886411654bd0843108040061982b018568523770620c03aa58817d4882a1bf94c86b88c8dc1d80182a1781201fe)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1268063910a8ab04d41ac19f77ea1640af6a2963e52b0418f75801d884817622bc0a7621804d841808a01b05fd0063949acf498dc8fad3618e811682b423c062f08fc63640dca848043fb2a20184a653a07b2994a41061f88e85123180063d9cecad419f20fa7f326a339bafed8a04983b6194a41061ec8dff94842415b727f96c10018f17aa23a062d8ff09f8285cd8ac01849800372a101dcfe98a04ce19f1fb08eccc8037569f94ddc19e67b9785c6df729a81a63c92b05fc5ef618f24ac137a2a422422526446a4740dca85804cb4ccdf9c0069c09c40258c941013066fdec84b01928063c56a866281418b40f80920c06334a52ad7b70018a85f0062f91066f5ec04a9b9820649818ef1018b20f65e0061c85a0a26d26c01ba54fcaaded403c19bb7ae1286246e45b45be0649018ed00fed9505ebd2737064bc59addb242c1b76c92b04187926d3f14650bc3454732220f50f17fd062cd3b7fa548241062e018a6a7c952a055b50ac2e9c86017a032200c731064a518c372952013e01c19b37a83661818b4062890a1df8d882e94c6011028048c28d4dd886810ba5218049811fc006080d981ddea007ed4e167b26f36532b7a727d0018b4062d4572a0648818fe1818f606588bf0727206977c6fe063a5bf1e983ade915e0bd96c17d8df11d0186e26242443a061f83729d2014e14bf0e9 0x5ddc019480c16b07a63200b12b006688196b67c176146b8187e061f05dc1cc62fa075060c8c2a206488a94842c4ee1c1ac006581e94bfc2c1ed419ad00ea9600419a0065a5006af15b1be15a837299201219e45cfb6594a4123f2a1061e85cee9f65ac11c36f14e90feca78041940065ec5c02a829cab823a3060dcdf4ba0a95ae400a5068bc2a4180187b29d4a410625eb0611f70019370a321588bc1df0bd9bd0fd01ab2061d87e029ca99eb019a4061b8f989a9bf81828068ccee81a4290f902e9d520137b0a76208050e9d8a812b80dca438054814882e908601064a5950842410019307752ef7e92797b307c068a1fec5d5ff41827062b4281e94196a065c4193a06afc1929063d50ec1a018b5546ccdd4c063a41a71069bd8e46d18c5acd5dc02a5d081b5d974a041eca882d508601eca76390440618ced568c9988f61524cac10b80fe985804ab80075065a819f1fe96539055a44f8ad82e1d46013c1824ca875390400649418fe7be26e063a90c1d25da8b90a36a069071067f5fc01d46a19062a818ee7a822c27416a0628819fb065982d4ac886a813b3f255fd877366f80096203042c42bc8d48f4af4ecc9958fc99818e526808db41a2006084f2782b229ac4006f067edfb85a01cdde0a2cc84a921a04c063d418a9009520304fa9c952a04f0018ff068acf7f00609019607b8) (cond (Nat.blt j 15) 0x430075321040068c81a3a7470eda54807b6be62c1edaf97b0418b300dba710418e44222838002a15041015894e8ff108080ee5360212e98e8184b521a0612e94a81ba6c90b05486982c10018677b10ed3a943d4f29fe5ac10ba75280612e9ce81edfca8a045d4032e11010ed8548050ce17718a8117301a7fd067d402a594810dca65804183d7b70bb066c803b658c13ad0f24ac17eb065f4196d3b9b8d965a05f980218c9412f03a3061cd0c4ced3f5b297d61cf24ac1b4d873a04e9c3fb612011a9cf24ac184da73a0418a6061e81a303b4da7e96b043fb6a201019942993f4bc402b32f24f85220b03bc3e2061d8006691de7fb648241b43d92b04196ff96210905887242c136d00c632506d3718e81003067a000819ef00196e066e019b00e0065e42ec1a67060e86d020ae6b00a90aa0e1064e82ac6802e80069e8196e0ba0699818391b3063accb02f818277f17b32b727532d3de8dd9d5cdbc50ecd062c418a53f55e318400e963504bebfa4c82415e31bc27d01f8019b84f24760b12704702680b2001aa66f97a35e11ba27b0019697ae32820fc02e5ef82d41a61060d06b8a56e6ec1e86b82b8066a85fc1ec183a4303f83224e40dca75804400ba876072e9d8a412f44f12bd01ad018720fba75807b29d8a412f106b06180eb00065881a6e0ae068e8182d1a70d59db941ab5 (cond (Nat.blt j 16) 0x418b500ca92304ee18e81a2806ab17980372d901281b7500dca64045c802a58d817e506dc418b9066f5e850d5dd7e58c82410c38df9a18f18ac1421064fc0481b694e257c0648130ad003a92f43715060156a1e700c932504f06be018ebb63c92b055f002e9d5813ad52300dca520418a806a802b42b85a16d03b13f9006580032e9c8100a9631057d819f6067e802e58c410639c1a3c0ac06d8050b84b90ae573063dc1a64061dc021504810a30ed8418048598cb242c1060b800be7b70619c5881b2c064c4fcc18e5062bc3fb69601b5dc64a042bcceed369ce813390ac009e83066952f40087541804215042015a00be4f00a80ba741804cd000b5062e818340a0067b019fc061e01a7007d07e13806b9418b6062a9ec81f0036e914106bb01979065c418bb0ae006210304186400cb42506d3218a8106080fe10802b2c87242c1a61c90b06d07242c1badc62a0418ec0a90ed4108052a613718e81badc63a052f4036104810d842180419a10d54108050065a0192400b52110402e9500156853e54ba21a0421d4860157c00db76104036e9841a21c90b05d7718a81432ed7f96b07b6be5ac100ca325054cc3b5d5201a7dca3a0558c3b69d601011d4187d7e71233bfedf965a06d7718a81b5dc63a04197e53dc62a043b54c601301abb5c18ac4281a722a1aa753a61b044a41e697718a81 0x100a6545042a50860100a96560402e9950100c9425042a550601a63b92b040325514106e068e81d19a97a8029504810a5410804b06b941907063b818ec4bc466161ba5c93b050eaea3256c1069892982a14c601853c92b06eb721681004cc1c22181a22060c1f991e9ee94994a01ac18f25b44ee067f9631090419ff3b0007631204b0609a1cf18ac1465065bc012f06ff8010c4081067f55c4182b00dc654041959816c01a6247e381aa3063a018e00eda4180539e93718e81a4dc73a0693724e81067d8187806b731c90b04e982a1cc6017fc0f543c065980063f4fb52e57fc006df84067d08c418e8063c018ee29c7ac060f0da01ae8068f057876345685f0183b86a0343a065e06a43ec95b606a9c19380650658819839d2d21f71968107a061cc1b0198006df00190c9c1067c48b8764d940258c8416818ea564badc65a04f9d4f5c0638ea4f24ac15ea0e81a2060d81a3206ad018ea065e818e4062d2df7196814a1b8dc65a04b067a03cd7b018049000639c19eb062fc1ab7381aa817f77f3c677b4f100ba75405d69506817a15e300754100518018819e4062bae1f596c1001a650f77ee06de81aa300ed961048179063841971062e463bd53363f481a291418fd0639c18bb062ada36bb7dca5a051e2e37296810e752f0b754180419be0e964dc9788187c3710fa0e4001a60))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1067b00361d50106b8c1b3000db853043615060100b8750059c819aa230538562a4b763a0419f5066dd3a401a94f6060e80372a5415f563a920a041926006901af41a6069d418a30600a227e4f34e10bf067bd7a5484d06ceccf01e82f989dae57cc1ab93019ad065dc196b064eed35d8e813fa0a85280a95e00b3069c10b50917997900371d40100dc850043fb5d6015d3dc5c44d7ea96a042060c818f23fe60ffc05e953926e066fcb90017f06ce803aa58c158032a49814ba3fb066f21cf28ac1017f09cde992b17909a52e019ba5341418264ae066800065a45e94076069a41b2d15e953852b4032ea441060815b02ea596010b0fa96329057e0017406b905d81b220a1061b500724b1066fd3c419eb26e0af061cc197d0659c192b42d3eb4f95b106984fd4cd905d8c2815ba112c9390df81aa837d4314e6863a92b05d9d1dffaa482412b7001ae0172301b89a82ac1afe07d0649d3d41a3d33206af4193700dcb72056a03fadd2017f100b875604fdd6b819603e45aa3ee065d81a3e67e622065c82a52f01ae3066b80372148100dc854059e93903fb616010a42676e52aa4e15ed5b9063b41a7f13b741a6f3ea00b7636058caa42c1a96320907fb2a42412b4001bbf064d81ab516700cb923041c35071941a3d068d519c1c330618c1af000ba974069d2e4ac17c1b2506ee802a5d181 0x4329952013750a92108051f594ea4ac165a920a0596a48681521920b041b3d7b906bcd4ea4828100a65210418bb87ca53a06d3294e8146b46d7f5001be8071cc7e41814940325c901072d4015040c17f0441b71065d818a61e1009320304984025c80c17e606306d8019aa066a2e3659281415320a04bb9505882c1541720b052a832195201bad964a053f55c9cf81a744f606053e062c1946482c1063b41a397a9417530a05691cc8380da994e482c106af54c6482c184c953a0437210601841920b041c23067fc8f41879001b7a067b15da595042410688c1a6f06da15cd59419ff070b001e5063881cb406ad01801ca20e530e941c632802d950c146306fc82dc1c02e55060111990b06df019a61d8c01b3506906607b325a96310907b698ca41065d93f90fc193e0b1562068810c81980070e878074ec06abc3e0032550c100dc954056c4193d38c001c37113a55d8efc19fc2c1b61064f0067f095ad5a419f93c19bb06cf9048006ca4186a062b019ac5f6430001b2806a941aa156f5694e5061a4196f001c33072a02b18e9394de41941c374455682c19f6332a4c424106ce8c009631304d0b763180419b5563006d41ca40a806a901b2f064d01864062985fdea18c6482c1641920b0419684bd3a00a86318040259514117dba8e96b050e019fb677567235001a7e066d14f818e6) (cond (Nat.blt j 20) 0x6ddb28ac1067cc006f8c1ced073bc9d49cc3fa5920142f06fb88f81a2706bfca9cab40219500106bd01a7a52a070b92bcd5e20a47f806190182e318a96b81cbd32ea75c93b041ba1065cc1bb1853920b04021948c1064ce9f214e81b4c853a042e9cc6014e0061a00074b41b6147c009521104b9d4be5468100fe9570402e706af41ab1063e418a90674fb4e306b06cf40073841bb526743406fbc1c2206ec81a2c0f767e0f806f848c419fa06bc89e803ae9d01067ed7a50855b5fa41aeb06bbc1caa069b53f4196306ae41aa54f506dd4188ba123f207531080594e486c1181d3f7ff7ef7bf0777e92a40619c361952012fe4702b29fa5ac1843921b057e03b2a1201071ec006eb48fc1b7e7e8068901ae82e106ee48a419f45e20728c1a664f63bc4b26b82b31c19202ad46206e814e484281067ae98f086c1b4da63a0435f35e12b12302b3eda6529040067b41ae526d072901aa54fc20ad13ccad4000e952205e9d8e54868100fe95505198ac8023506e8d588182406ebc7fc00c84001060ac19e13b110aa57ac1a7fba8d96b053b01824865c93b04182d06c8c4b01a1a84ef01fc18f30a17a3001c6c84a963a049f612a4c68107cba9c52b07fa4c424184a631a04031484c1ba6e93b06125486810ba65480418e9ca65329069b254e8106bddc008948915c959818b60619803298881 0x10e0581af506695bac1abb56b4e50bf7bb5c1c30075bc19b14a03c197506c9c1af34ee62b1d0e2dffa5a81b8fe96a050dc03edd1015650e80fb4308041fc1ba10e643c060e4c901dc1cad66700a865304c94c9c0074a0ab81c282780698d8c51a56d41aed53d06ef41a7306cdccc019ab068071b480a70a806dfc3910e81c00071f0ab41d2706fec1b36064f01bf8075a86b4197e069c84f5b904f83d16e5ec0e067b81c27277069898c01bea007640205924842812adfaa5a813f6060dc1a3d06cd4af51956c43982c81cee3a30b3068a42d8c06ac55852ec2d5ec4d0759419a737100fea2504e791d7faa54a4110ca8306b9c1894dc1c670ba9538041bb60a00a106de02f50cc1a40073f81d202a64612bf501b275f53250b763d061dd7073c01969361541bb50669c1be559865a4f90628402a32a55f25e0064d828c1afa0ba9208042954dde0c86508057c802a2125964a21b041a62468001bee071bc1cfa2a006fe89a8192f068d588d0ed69c1b250bc074f46802a01ce43790a9067fc2b02e1c8201069904bc1aa6536067812c0ba82a819707a27a47a600dc925041d392d39003fa494100fe521051468064f48068fd3a91f83fc1a3d5b906aed4ac1baba965329041b6c0c2066e9189e912ac03f6462060d51f53b402790fc5b606ae01afe06c882bd08d3a81874317620a06596882c1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1654a92b04ff98c58b4add7dc1b6906ce4dc57d5a95ef4ac4bd4ab80129067a8506bc99f01d2b06ca81c6f632074cc1b2667a06dd8f068901c3407083b2484241fc92109058881af20fed7480459999c0072e01c3707584ba41da61e90f2125067981c63069a01b01a2a065e1fb019ba2b33344fa0097213041aef069f41a7b57f5f366b5f5441da15e9297c818ab6bd6bf241ca34b538bb055ef6e556906c9c1d326373a3a7c865a04c819e829d8c2010a763180418b81325a153800b9048019e14257ad061b44c4bad4dc242331eadeecda44d59ec1b2f001c312e3069d97c01aea1d51cc4281069bc1869a73c21b04ac089d8d8ad81b3806cb01ce26662b42b500b803f1952486c1066f01aba427854921b04584ff41a7f5fb06bf4fc5aed794ffc3547210a052911a807357313f53f100ae57d81b24071d8196c53c54a921a05ffd7842e9502013ef001c26074c8ad8ae01c322a20659c1a6d63b06fd4d0f4075d46e03801cfc3b1069f45a1eec19f90ff5e406d8593974243035f3065a41b213256330fea8480402b6074c019f7070c0a801965069ad8e41bf32d731ef41a355730c1bf706eacc90cc803254901332001ca3074b81c222b40658c1a7906cf4cd85903ed781edd5067d41c2e27e069a58dc1bf124a4d0801cf8068cc18a94e1061841a6706cfcb9c3c01d711b40bc3ad0bd 0x61d764ec166b071c5e609c8196d57c3e451be44072a53c018bdf9652190594b246c16a7180076e5b4fa666668181df2071d01c64062e8cb598d6c018fe0a43108056c3e5948241652c90b05a8c37194e01001b2906e955c81da0076b81ba90c1c2f1d3cd2d292e54e81241b6a064d9ba8a5f20219724ac1b65c92b057be92d94e816e606d90006dfd85c0314c9416f287dc53a0570640a87218041b62064b9b8a197242c15e90093a4843a92b0612a54e81071d00254c9413006e44f0fa9652907ea594241071a818a4fa95209041c6f4a20649568803270ca653804df59ccdec0653c92b07e594ca410dc6548059a40a65c92b06997242c106fd018fcf95210905487242c15776bc87dc52a040075d0862e068d01a6a3ce901d61075bc1b6a235076801bf823406cd01b3e1371fa4277419a2066981a3273e072f99881c62070c07fc7f98c17ffea48424106ce50a90c802a4c9416b262206490032a44c15ff754a91b055f818b82fe2f22e52bd241b241f83ae2a709ab8337c2bc7be001b3d7e72aa2a9001cf46ac2b52b8001d6d207cc1c7806ea41af96a306d9c1b330096421047cc1b303771b622c071d6e372528163767d074e9ecc1b2b06dbd9fedf724e81b5dc93a041d2206ea41b7906fcc1bf9065dc197b0689caf81db76a9070dc1c250708e92e1ce812be1ff1685f306bf01af6) (cond (Nat.blt j 24) 0x41c390e406edd99cdec1cf7501be906fac1ea76b4559854a4f454998c858d3f1dfddeceb41c23434424105d50cd0c81b21779521a90b058f294a81001cfb06d81ae81bb40c2077dc1bf866f42701d8dcc4298e80700eadc8361ba56c13790a8652805ce81bf472487a653a0403b6a181da6e95b040076a01dff242e41deb077e41bf42bf078a81ca22be06ef81be006fa01de90b2073fc19e406bd3fb64ca4106af5adc2a94fc1c2f070b5aac189e07a841ceb072e42e1086016c0194c9c1071dc0194c801182940214c9415019ab4dcdc1dea06fac1be743b0ed97242c106b06ec1cc18e01c01af606fc9ad0007684026195c198521090403fb6141065e0d07e73a73c00f965507b63e56c1b7dc52a04cb151ec0eb7218043b69d2010d865080692e14e81eb7f96b069f614a81e86f95b059fd08ee9fa1ac1001b3e5a75284205d0841ba072200cc41a0300db41db306ea12e418c7c01bac6aa0019775a63ee3e1ca6f95b0612a54a8106d00da41bf20604b5065d0fac1a826b84c1ba81275f8181c7806706349c801bb4001bbb17967d068cc006fc01dad06e881c26078c96b018e2063792cc9dc197268ef1bf81bb2080099ec1973068c45dc0076fd4819b01dab076e41bb406ee01ba43ce66e3331235b6ed8f96b048116d819231c0076f53f99a81bec076a41b7c073841ba006ed81ba2 0x184a621a051b46db69b94ac1001d3d079a4fbd6a83f01d693b9078cd306b06e881c7a4224286f6071e048c1bf66a63ba074d81e350798c1c3e329079d01cec328070a01c2a070c01cba5f25a806007390d2c1c62070b91cc2e5be19f918da8d3fc1cfe1b613e9653209045d1e95dcd4e8f88bf8f847b8cd07b1cecbe918e94f24ac1b4da53a0454e5417520a059a7b69482413bb74a521a05290043584a521a053da5e92b0403e53e3071b83e41e39070d0bfc1e6a07388bf81c207227342681f66a153106b981b6e2f52e70753208059dd9905cc1c39078b9bfd1fc0077981d313e3078a41e271df0f7078dc1c322fd079a01ce006fa99e97995f14072e03c01d3d3ad06dd81c6e3f63ae073e01d2a067074881cb42064b60e41bc062f82f5a95deaebfb5a81bafe96a041c2c33fa54c241302a614e486c1070c85c9ea80078e01d2c3bc0788802e10c81641be40788c3c41e31070b0bdc1e62072e99d17815d8e072c98fc1aa63bab4d653a041cad5776e307194e9c1d2306fd40298c94143e1e043d069e9bd87881c30085e42959b81e29070b8bada95bd01bc0078d0ee81caf5756e1078801bf506fec3b81ab700dc86004037219c10a206fdd9b1b8449ee3fb5a814e7d65e92b07fa48424163c921a054ea4868153f2e3a95310906df2a5681001db3073f8ec02f41d2a37a06d8c1c3b3e3))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x418f8b73c92b04ffd8a90d41d2f77b06dfe0f298a81621a90b040075e50adb881ca02b86e777a071a81e2c3fe0fda748044f8fd41d71079c01e7e071e4d901eaf0749cd8dcc4029d500187ca65a05adddd52ac1d3747d4bc1ed736bfa5a81701800075d10990901b23070b5af58b9ddc4e8fc41d6d2a206ee44cc1da03f02627bd761079c1b8d384477500dc877052944fdb841e630713f213cd76e92b041bb54776ab43743d0108c1d7106ed9cc01c6e2ed0a85218044bc1d7c3ec1f0079b01aff070a5ae58a9dcc4d81e68079d81c7133c07a9c1cff33b071d41c614a6063e446e46e7ba7c95b06eb71d68172506185ca5c9c0075b4ff4ffc1c3e13307099ad8fa81d66079941e73071b8ce41ea4073f0ce08ed1e5beddd01acfbb617a4ac13ecb4d853a0419be079f5c914c1ab0ba41d2c001d6a3fc130079801801e01c236b33e70758c4a41d763e62528c1e62079c01c6b33607a841cf976fb4d973a04025cc9c106eb41c33070d41ce5075d81ca50728d0b4c00ec953041b6e06ae9ef8025940c119c86542c15e3065a019f06714a9073b1acd1ad3c1795d997981c365630d789eb9ad01e61071891c1ae51c479761b94ac16ee001d633f506ff1ab04881ab606599ac5d901d6f3bfb4d963a051ed7801ce91283bf074ec1b69621950b041c3c00dca80059b4f981a336af47446746f475 0x41e7f06de9dc01cf207be81d6c07c801d7207abc1ca2193ac99de901cb2155e41a286bc0cde41bba6e6652a90b05ae5ae8007ab41ca25b30fb0b71eda96520905dfc1d376b8072942d5add7c0076e6b407290dd5df83e40464079e86075dc1b7576b06dec1cef171076f90b85e01e2111ec4dd019ab4ff0ddb41b2ba75c92b041ca247c77847606fd8046207a984075d41e7806dcdda5ebc5d81dff00ca96404dc4207bc81d64066a13f10c81b78073b019bc16e076ed0ac1a205be6b40bd06fd08a11d07fc7d41be66b301fddabd2d419ff1335bd001eb8076b41eb743f17307a941eb3072b8de41ee4074f0de01c78071e81ea316c076e50a49ec1b3c33e0a30bb07199bd8aed0a999c1f3c07699ec001508501b4dc73a04189cf95a49e05fc1ae8654951b04187f76053506de5707295f850c0c07aa0187519d8c31646ab11af15b1ea41d6b33f3686f9dcfe96a041bc1d01c0036a63b7f3777071e4016c6a8b7ca65a055a00437164076c7b6484241079f01c7116a272067ddd5364ac120ad18c4ad41d36636065e9d52a4ac16b173ca92a05ae90e80321cc0177f06e8c61c0075fd0c41c38072981e3213e076acfec1c7a7b64254243771656e83fc075e01b2e2ad079dc1ea507280dac1eb6074b81c6c26d07a9c0369d0812ef1672b06311382bd065d5a99bb1dfed3720e8115ad819f0) (cond (Nat.blt j 28) 0x11e13bd6c1d3207bcc1ce87fa7e806ae01bfe073d81cb4075067c9d91ed1cd1ad81df4077802896803cc04aa1b9078a15f01e676827e706ff41cf572d069ddecd781ad578c1df301907588b07e886fc1ef107bfc1cfa3e507cc01da83ad3bb1b82e7281fa8077c81de0076f887b25bf069b178801d484c1069e41c390087325054ee1ca811ba072e4187d00ba536041da0081cae06fd94c80077d0187b73db4dca3a04fc419e4012901d3b077ad6cc1db707dec187707aac18a10619c4a41ce31257b900dc857041caa0a7001df04a2401d390065213041be807de01f68061d01d261ae077ed1ac6d54e819b2066d019e8067e81d2e072a01c3400dc544054ec1f207a7737badc54a040371d001061e41cff87e965a04187a06f991a002e90d811b343a752a041cba075d35fa596814b6c8d965a068f5d4a81b3d752a043fb68e01076ec187b4b40fb0da42180693214a81011cc1eb9072b81eb71a0077b50f469c1ea9541f2a076981d7c067b81baa06e901cfc77a241bbea965219044c81bbb2305be3a218223906eac5b9ee44cc4e00471066e14b019ec775076d84c41ba8073f01deb43b060a1fd93985919f81a72069d994a442c106fec4c69cb246c116e7b6073f118ecf69ca81461011b5ee81ba826b652a91b04046b46917f341d7e065f01ba2073c9ef1cd019e600965230403254941 0x107f881e2c077e2a58842410a756b854962b043c17d81cea067e81c325fb56e5fa013881e300700759c7bc1e3c4ac1f63f254707eb41a2b5760f6081a3b56b073a41c75779152b55dd7ec04e1078bc1bd41f53f1181a2857c062f01a2a57507eb07b81e3b4ab07c9c1cfa1d65f1062d01f617e84fa062f81ba806f801d200b7531805fd4182f781ce7071ceeb615281776bad965a053c52a55d4a081c25071bd3e41ae77ae001d62075b81aa053073007181ca0007afd2f01e2a3c7a41e364a607c881cf506ab7d965a0505eb079d81ee70c1bb8077b827e2062e1cf01ba2073e81f2507491fc0182a576073881c6e0b61f57727e84f4777061b81a641f7001ebd078a12e81ded3c1a01ee60098653047981e334a31ed2f506ed97e86074882073802d1dc03981a62775560060a1ba81cf876006798014bd01a79077b41dff2cd301987947b15841c2773f4b3081ce91ea4a606eb41cf77ed012dc1c680748818ac061a15b952a18a8156aa5c862a0419ea060912bc1cf4079e1ff128c781194007be81cef1e82f0069d429dac072483e40a14bb0779c1dfb073e418818ab5ec0054211041f2707488fb41f38076c0ed41e6e1e000ba873041869067dc032ea1016ae536738076a8197885a962a04018841414a94fa281cb606ff86edfd92a91d11d404ae4ac077f0ba830054216046e81e2957d)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x45078c818b0074c01874079ec1d38228079d5394187e072c17f41d3a060b819b83a5062d01b26062915f92d41e62071a81b3a3375b7062d81cba1818aeba6c95b046571533204a85e56b90edff91c11e10f0029d48c10b7ba5c92b056cc8144b01e3b326001e654f7078b93062b01d2c22b061c01e77074d08901e714e1061e81cac5f9074d8182a066d0e8418b006c8818a057a4b107198ccc18fa356cc1ef6062c81cb600ba8420418eb062a6e9b24ac1154b818f05b011d298868154a621a0448c1e365a7434127321427435060e91a40073841e604f207dace0629c1d27078a418f5216b818ad072c418e784ba53a04894fc0186a079c41d2e061e2d9324ac1074f47f41e6a4ba061cc1ca55f2074bc1823066b4de818a906bec18795734aa470070fc032e40c1062b002ea40c1575078d41d3f07b853a13a418354714724eaa5dc63a051cc3b694a0146e13e46a001cba078e53ac1eee4c7e01e654b51c186e0728018a05ed074a9ff81d200788819a8375062901af61ff3a606cd01de6062a2a4ee4ac157107f9c1de1078c41863079a81ce300cb93304197a4ae070e15d01a2a3250075427041aa976f066c57fd38938d3bc182fa73c62b052b52a439802a195010639c1ee7072853e404e51f2078fd2bc7e4c841d2a073062f04073818b4da018220749019f206389fb17e41a3e76c 0x53e818b3073941b79068067853d41c7f5bb078ac1863632075bc1d652643eb069c4db0282d079dc1e670789c19ed3ba063b418e906706ceda0dbac1fae06906bc5edc19f9060c41bb766752b537061dd4853d93c84bc1ac02a1d50107cc018ea063881cec001e7c52e079941a818e30758c98818a707ab81d6b23b07aa13e018b10738d8c01d6d0618419eb3b80639c1b39062dd6c53a16d41e75062d41c7d06db46528529061d61f718a8108f1af06ca87f418e8063901cec227500073ed4b08e41ea64f6068062bc1ce1063841d610798c19e95b3079cc4526061cc18a507ab01d2506dd419019bd4f1071ed49d4a217718e81078e01d7c07bf92b92c52b55075a06a994f18ac1060b909d2a00073e01e775294c19418a207aa41d6623607a8d3cc18ac072f818be62b075a0183c074f81e6006798ecc18e206cd018b206dc818418b023d3e4069a8d955f0807080187006db01bbc06ec10f4032d94c100cb62304032988c120b222163334079a42a1042014aa12e4ec15bf0738e9d718ec1062d94f0007dec1cf152222f079f13b1e062941cb706dac1dfd062dc1d3706d85ce81e3984b953a05ae81e68235420061e81ea1074f818a8481d6e641c701e1d6e4ec13fd078bc7f612d94e811ea077d088888c18be1edb6dc52a0613714e8184b621a050f40079a53ec1cea22f3b65c1a3c56e) (cond (Nat.blt j 32) 0x41dbb07d9418f727107af94b828018e7073e4406e9c18ab2783ff541aa7075fc18f9075e4c06afc282f061dd9d01b23064f59b08ec9888a13a7c653a05ed4bdc007ac01d315624c9bc1ebc52c07e063941cf70818a9071ac9d8ff41aa306aec18f7075dca06af59901da1063f419715fe181965061ac8881b21015841d302753fc07d06a89206ae81abc26e07aed4ac18e4073d81c7a2c41c1c78077b09808883061995ea1d6e4ac15735fc073ec18fb001d2e53f401aba26c07ae54a41ec18e2073d01cae2732403258801101c7523d223071dc7fc2822061c48d4d52f062dc1ebe075ec18e5229063cc1d733f9181b7d0fc06bf59982a10c6017afa8b654a04bc01cfb13c001d2a07aa54ecc0a0989bc1dc18f063d076b81f34062b0fd81a7c06ad18fdd4f24ac1075be10ee4ac126607acd48c18bc073b8186c077a81dbe064f17d58f81f38063d01cf8063b15c81934206fa9621905e8c1afb660014dc1d2626b3f2073069e0806ac01dba06ac89901eb1521062e81cec061a818b007adc1d740dc62080403194941234432071b01c685f163b07cd018f0073d018e856e064c0407bdbea5882410ba9748041a7e001d2153207a80306e0639d8d01d7123f07ab13f018b50739c998fb418ef063ac02ea48c106cf01a785ec001e7e073fd4c01faa07ea01b018a907ac018e5074a48f41eaa (cond (Nat.blt j 33) 0x1772001a41c24001b018aa001ac18af001a9e84007bf418bc016b95e00075f0394070025cc8c1002824062d805018df5a9781ef74c01d948416b87793473ef181de7066f4307c881d27070dc1c795725f3075b41d3d6a006bfc1b3d6a3b7d865a0418b2066c0db9a80193e06ce97f01fe2001935064cc1fe40778c1dbf00db746041f2707fb4036e114100e4968c1ef135521acc1f27062e018f2075a0ed10cc1afa0c1c7400d456881ef03141dac830778418b7063c41d673b343206be6dd724ec14ba00e25680a07bb96138141e6f0b9201f75066d49a92e4cf8287167806ce437248601075881ef906fa01cfa4af569074d0d9994a4c2c1062a41bef064d6e3255281079a17c86cd7a99d80297482d440075420041b60654932b05ce81e633e1066bd2cc0501dfe4e006cf8008d764002079b0008286f008380194c4c1007079a80201be700707dd8025d8d4100507ff00101ffd0040a1a80181e3f006079c80141fe300643230400c283b0020a0f00074d55989e90849cc1ee05300a2063a41aa7073ec18795c1ae106afc1de91818ad141dbd074941f67063e55fc20c8981deb301961071e41ab1559b1407c9c007acd5941d342794200a106a99606af84074901dbc07d9818f857e063e999c1db807cf818b666906b809c81ebf52f063a01cfa061e01a7e1232d423c001d335640c1d23 0x400c206c003158c000c1e71004281af0003070003781ac00c18947e1003079f801085c18a0005689ba7c93b040108061f800d37be00307c8800c1a0010235b00407a8c0101ac0105067fc0150700141da9004077980158006078b80193005064b80101f6e0040660040a0d00101e2c00307ad400d400348009d006521072e50bc1f6c077b419770637c1e27078941e71501c73066844063fff24c8241512bc19f8076f01926078c8197e456abf2a4ca41003072d81f69078901dea060079b81c70065f914fe42c701974076d81d78067b01924061905078c018633f2a4c8241001ebe06cd9aed83944c1da678607df81f3d070b01d3e07da56076d01d78075d9107ab818ea061a5a06de01ba406de9890186b85a964a0418616676bd065e41baf078b513b0001dd798006f063d405bd063e805be064bc05bd064c800727ae001c69db24ec1001bc19ee001b81a65001b41a7c00e06cac007006de8006f))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v839 : CC8.value h 839 = h 3 4 7 := CC8.value_turn h 3 4 7
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1692, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v839]
      cases h 3 4 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
