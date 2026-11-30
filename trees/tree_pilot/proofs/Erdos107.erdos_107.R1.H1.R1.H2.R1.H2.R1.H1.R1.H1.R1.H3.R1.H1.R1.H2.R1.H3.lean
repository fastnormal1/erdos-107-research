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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,true)],[(839,false)],[(1144,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d0a5321804013b0853218040139075321804013706532180401350c432180401330b432180401310a4321804012f0643218040122076540804012007653080400fe0765108040127043210804006600fedc50400840019818c03b72d410019003b72c0101f00edca504006000edba40406c03b725c101900edc950405c03b724c101500edc850405803b6e18101400edb840406003b2610101600dc984040000003f0402ea610100b00edb760402403b6dd0101300ba976040000005f0403b7194100000023c100edb640400be00ec9620400bc00ca963040442e80326194101100e97650403c2d80325d94100d06300b97650402c02a5d94100a00e8761040200321d84100600b87610401018c0261d94100000003c10600098763040780261d5c101c00987550404002e59581001c4035d9401001bc02dd9501001b402dd9401001ac029d95010019900098745040064380261d0c10000001bc100b96460407c021d510101d00875410404402e1cc4100234038000007c100987330402c021d8c4101600765360405001d94d0100800b743504018025d0c410042c021d0d410000002fc120021d0cc10160065435040540325890100000033c10087427040000002f0401d9448100a009321204020018c8481006005321204010014c84010000001fc1004321004000000af04000027c1 (cond (Nat.blt j 2) 0x72e4c8241008ec8be61cc8241007ae618c8241006c3b7284241008fc8a661d04241008cc89e61cc4241001972e4842410088e61c84241006fe618842410069c3fb6ea01006943fb6e2010068c3b6ea201004f0372ea201005cc3faa6201005c4372a6201005ec3fb6de01005e43b6e9e01004c8372e9e01005d43b6e1e01004b8372e1e01005c43fb6da01008b83fb25a01008b03f725a01006e45ac3b6e5a01006dc490372e5a010059c3fb6d601003fc3fb2d601003f8372e96010059c37261601004fc3b6dd601003e0372dd601005943725d601004e43b6d9601003c8372d9601007d03b259601007c837259601007882e9d9601004bc3fb6d201004b43b6e920100398372e9201004a43b6dd20100388372dd20100790372592010048c3b6d5201002f0372d5201005b42e595201006b839d95201006b035d95201006a831d95201006a02dd952010069829d95201002b8372dce01006882dd94a01003bc3b6dc601005f82dd94601003ac3b6d060100290372d0601004d42e590601005d81d950601001f8372cc601005c81d94c601005c01d948601005e42e8c8601005dc324c8601005d42e4c8601005cc2a4c8601005c42e0c8601005bc2a0c8601005b435cc8601005ac2dcc8601005a429cc86010059c2d8c860100594218c86010058c1d8c860100584314c8601004fc2d4c8601 0x100dcccf61d2482c100cb2106482c100ce61e4c828100af3fb72a64100aebfb71da4100ae3b721964100adbfb724e4100ad3b72a4e4100acbb7218e4100ac3b71d8e4100abbfb714e4100ab3b7254e41002dcaabfb710e4100c87b6a50e4100cc3fb5d0e4100cbbb29d0e4100cb32e9d0e4100ca8bbbb65d0e4100ca0bb3aa5d0e4100c98cb7fa1d0e4100c90cafb61d0e4100c88ca76e1d0e4100c80c9faa1d0e4100bf8c976a1d0e4100bf0c8f2a1d0e4100be8c86ea1d0e4100be0bfcba7e61d0e4100bd8bf4b9fa61d0e4100bd0becb97661d0e4100307c07642180400762a22e19876439040325ed95439040323ec95439040321db854390402ffdb754390402fd2b798754390402fbdb654390402f9f9654390402f7e9654390402f5a9654390402f326b9865439040230fedca2904022efedc92904022cedca92904022aedc8629040228edc7629040226edc8529040224fedc329040222edca329040220edc93290401feedc83290401fcedc63290402362759876329040273987532904022f9865329040185fc01468001068400c6880086a402792a026a987432904008aac027627d26798743190401eaedc92190401e8fedca090401e6fedc9090401e4edca9090401e2fedc3090401e0edc930904026826f23998743090401bcfedc2090401baedc92090401b8edc3209040071)) (cond (Nat.blt j 4) 0x5d2e18e810088e92dd8e81012cd52dd8e81011e9d2e94e81007f692e14e81011d9d2e14e81007e692dd4e81011c9d2d94e81011c11de1d2a4ec1007d2192a4ec10128dd52a4ec101285952a4ec1011fdd5298ec101199d2a18e81011ed52a18e81011e5529d8e8101181d2a14e81010f9d2994e81010f118d0b61d258ec1010e91850ae1d254ec1010e10fdd2194e8100eb3723a4ac100eab71ba4ac100986e4f70ac1010de1d364ac1004f619328ac1008f6e4f28ac1010c61d324ac1004ded9324ac1004d619324ac1008d6e4f24ac100ffe1cf24ac1004be5928cac100fbe1d658ac100eb8fb61da4cac100fae1d64cac100e9e1964cac100ff4f9e1d24cac10048ce8e1924cac100fe5d2194a81010969f0c86810108dd68c868100ef61d6486c100de6196486c100fbcee61d2486c100dd6192486c100f84ed61ce486c100dc618e486c100fd4ec61e4c868100fce164c868100fc5d64c868100fbd964c868100fb5924c868100fad524c868100fa58a4c868100ee5d218c68100eddd218868100eadce18868100ecdd214868100efcec5d20c868100ef5520c868100eed518c8681004ae487282c1004a6087242c10049d887242c100495487242c10048e4870c2c1006aee4f082c1003fe887082c1003f6487082c1003ed886a42c1003e6486842c100ddcd861d24c2c1001f590a4c2c1 (cond (Nat.blt j 5) 0x405e0bac765a04057ba7b965a0405b987ed94a0402e1b5d764a0405e6b7c964a0405e4b5c964a0402bbb7c764a0402b9a5c764a0405ad87c954a0405ab87b954a0405a987b654a0405a787a964a0405a587a954a04016196fb53a04057ac74e93b0404f176edb3a04013d3a5b95dc3b040574b74dc3b040572a74dc3b0402f6864dc3b04056eb74d93b0402f0b4dca3a0402eeb4dc93a04056874dc93a04057d54dc93a04056474da93a0402e6b4dc83a04056074dc83a0402e2b4da83a0402e0b4dc73a0402beb4da73a0402bcb4dc63a0402bab4da63a0402b8b4d863a04056954d863a0402b4b4d763a0402b2b4dc53a0402b0b4da53a0402aeb4d853a0402acb4d753a0402aab4d653a0402a9a4d653a040522b74ca3b040520527874ca3b040535b54ca3b0402a1ba4c93b0404f9b84c93b0404f7a84c93b0404f6b74c93b0404f4a74c93b0404f24f9874c93b040527b54c93b040525a54c93b040523854c93b040521754c93b0404ff654c93b0404e5a84c63b040268b4ca93a0404f954ca93a040264b4ca83a040262b4ca73a040260b4ca63a04023eb4c863a04023cb4c763a04023ba4c763a040238b4ca53a040236b4c853a040235a4c653a0404aea74b93b0404ac4b3874b93b0404aaa74b63b0404a84af874b53b0404a674ba93a0404a474ba83a040227a4b863a0404a0 0x43f71d201141bffa54c2410ea0ec74c852a06ebf71a8110b56a30043500ba83404856a24a5689852109046a3c852a04390026f431fe963290403a59541065e9521090402ea19015610ba65480699724ac1010a81d8fc3a58842412f3009992b90e0fe0cc80258c8c12e12ad0ba7408055c02ea1c601a7c864a06ebf72281361012a060fba748043ee9c2010fba7180449c69402a1c0812a84363ee3300108128cdac29c29d086014fa2a03ba3ec1a417a1a80fdc878043ee902010fba54804029500810b0bac865a07a595024106201793b73fa6c10178bb73ea6c100dcd783b73e62c100dc7b6be62c100dc773fa628100dbeebfa628101787b7f26281016b7b7ea628100da56d372ba62c1016ed6cb73b262810169d6c373aa6281016deeb726281016e7b7f25e81016abb73e5ac1019ab9ff25a810169b72ba5ac101693723a5ac10168b71fa5ac10198b63b25a81019835fb25a81018fadfb25a81018f29fb25a81015e373aa5a81016cae1f61ac1014cadf72da81018d2e3725a81018caa3725a81018c2df725a81018ba9f725a81018b169a1f725a81018aaea325ac1018a2e9f25ac1016821f2a5a81015fa1eea5a8101583b73e56c1014fb723a56c1014f371ba56c1014eb73a59681017eaeb259681017e2e3259681017daa3259681017d2df259681017ca9f259681017c21f259681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x57b402dd91010b7641804e97aa4c824100a932507aa48424137437a382dd8c601416320a052d8046566c4f12fd52b064603ec18d5954dc0372dc815a200dcb42043fb6620162627c0b6009632507aa58ca41ed96329052a49848f42ff236a5a813f012447e00dc865042b922f9e963209052a82dd042010ca875804010c4001e963109040194c4c116dd718ec1b7d965a05897a594ca41011842dd506010b7531805054c8281753862b040452256889b05e85b11f82e95060137b00b93b6a58e413ed2af17feda930904f83b6a4ca413afb7ca94a04c982dd0820101498a30d3fe0c29028028889802a1c48146f33900af0b3fc28920719530d0b43be0ec5ea06f018a9280aed48d3a40372e88162d0feda78043fb6a2010fdca38043f7292010fdca58043f729a010fdca78043f72a2013f00732c02ea1d013e10fdbafdc7a042a01c01dcbd91887c2e9f24ec11fdba8c93b04e5b65b04ac4620c03218d410bb5b9060011b95b10b110784b80ba54080429d88601546320a050cd1848bc02a846d2aa46a4f052c00ca761041896847c47bc79e9db24ec11f40095327040258c9c106c0610ba7418042e9d0a010ba4218056bcdc5294ccd1e429504201434a76c92b06a0f24ac15c032a1841a4c862a052a151d8868167f0ba7548059ae9d720ec10fba7c865a056c0fe10d16f8890a0a8 (cond (Nat.blt j 8) 0x406ed4ea5e45b80a35ec0736ac7ae50718da802a4c8c152d2b92bbb76ca3b06dd728ec16390794310740b207e4f107a0dc8758045f006e8085dd6cc1f860a852b4ef06901b9d391a91a996982fd6c81f57981b56c003b2a44128d8c45292e3067068007654004d981d10b1206f0f10790ba7648055cc39d9f405365a25ae5fa2661b817800c932507b24c824176963a73b2484241516320a04f802dd4420101af5c995f02d56a0032a4cc1cba932905f4fe6fa0b45f01b201ae8db52d54c19dded15ed2956941c15e59a4f9ceccec4eac4c818902a51f91af3ef4710a8641806df255281dba863904fb84998e12a03fb2a201475295fedf729a810dca75805bf7b2990a4175a641a042e1d46014b887a965a041d508601654932b04043c4ee10de806ac52256b0a45770625a507821e9844ef63b3a337d43b502dd886012761eab7ca96a053acddc06a9155a80372e0815670a007413700cba81055c9d2a2204812b84e82ea1d6012c06a53365706d5901f41c44d0307c57e5bc703c93a0a803f84e1a7e18ea4ac1212ecab400ca865806df2a1a814b25f0018fdd86ddb24ec1b75c93b057b4198f94006e20067c47732d4f2454ec1d01a01cd59d257b00dcb5204be01a46ea964290545f91bb1b96390b7421805cf0dc3aa594e41216fcc3bf0b541080404734e9b7da96a0436a59601 0x15310b7cae875a0729fa5ac10dca54804fc805635bc3f77665b97ee6bb9652109042dd486016b356f67b0fb0785ad3791a82252f53def506f53b50b54218041adbe83c58e82e04ac371d520107296541090428bfa4842410ff42b3f1d7a4ac15cf0fec7480720fa4ac1c63e92b04b9cbc7723e5ac13f473c862a05d31886815f601ce0fa56b96ac1b16846958bd7dc4c19bc1f83a5dc0d0b353f0aa31f81ec5a9c2dd8c2010ea00b7632043f802e18d816e61c2ea596010640e607500a9213057e87f995324ac17cb9c3fb19601c63ea2b0403e05a2ea96309054f5a5f51e12636cae4664072d3e03be06117a5ec125073765082a14d02f835ee0a65f80e36642224e457032832407215b0a45f41e02062b81d2251a0a0ec2cd3e26ae6740f730072c3bf3bd0601790bd06100a9631055d02817b02917d83859893f13e93e01d8497b2a4ca410fb5f356b2f72f50fec87805a2b40615305d7c3fa98ca413c7f42d2df721a814bea96320907b218ca41291802e18c6010e312e1b256c16a466a3b80eda9653290405302320e9548631a0437215201a6541090723a9968100eb55bd6848a9631090480bc182e90f803ab56d5e16690ad00b7634054a9ec8372196016a9c8ea96a0720fa8ac1963a21b07fa88424100e915982b42941a832a5960177a661654921b042e401a3dcfea8a07faa4ca41)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5bd85d83cd8a0fd08b1ad84d1cb85c839ddd8b5ea5ecdc7f96b04dbc50fd4a9081e5794f843d9927d60fc41fd3a407bd5ba6336f46b40f16261700e511cb095ea42e07b7742c18361740a63e643a13267c2643373fa5a8106e371180318c941018b51ad10fb4e35d8c6482c1ec9310905984cec062a5e84a20a62029c9ec62109048fc928b01ed56c91998a01f90c9d0fea87805c8d7943a17f42f059c3edd9201060b1ba85a8ef05b0881aa84a19c86adb98af97d8eb8923adcafe9b043fa59601badc87a041887ec5c803ee9d010b8621804b2374b70ba8658043baa1b24ac101ead0f17f87e1af97b97d01d8182407773c0b376213e009631304584efc7b89acced02c3fb296010feca7804e9ce84aec88c4069c73e92b043fb1d60118ea46f804ae4aa0b73108046cc371d0601fe9310906ebfb1e812f4017d90c57cd21e45e93f1784ccb691510ad52a18a8100a63210402e9d84163a0ba62180405ee22a5b22383a83aca83e92b04a6c077942a5ec0ad5e20647f206572a0a173012c0636706b01300623a20b43f63ae66412f00feca40403faa5411bb23830182c5922accae965a041b8ebc0329d40100a753704029cc8c1108896a97c88c03c618ea42c13a33a563a921a048c122fc5405e32f10dca878049ca3e92b072a3a5ac13f6391e003e95733ed0fa8758044ac03faa1c11f9 0x418757230ed741804ae9ad0ae0f904e437219201851c90b054f01d9042011fefa93209060cb242c14af75ca93a05f916e08d438c2ea14601a85c92b04062b7af16a4251af1ed6bf1f80018a872a4e000cb92305eb552e48681770772009865705de5fd5ebc0254c941b53c92b0614e486c10095213051adeb5be4021948c1865c92b06e1724ac147a762760b7c853a043f18fc04b44b2060857f99d04d5bb018c6ddce06e0994b810d03a90a9717e1a12b016d60e89b807e536be508a4bf9ac99a90d8b88ec89b8bd9990fe16e1113d7a20a86548048e030e152552b1bf22f787aae9b256c166c4ae012c52bdff99d01879671009865505af85d84c49a9ba1f2f26603f03818ef6b845222a73400e9525042bd2ccc841d69cf20ac173c852a069d724ac13ac0fba738048e401d4c801da7e95b05df598c3fb6920123e3be0ba653807597a4ac1bafed6a0404a27f16675ec6646b216a12523e6bc4cb998d0f902e10860106389aadabc7a1c9c69c8d0abd08c0218c9416ac1a5b76c92b047d8bac2e9c860100a7321042d4fd4032a48c116816b27a137a63c92b04dad9ed8ccffcaacdecf8418b85fb006542706df21968100652130429030a806107a47e062060a75c82b04fa47f804ee4ea4f00ba73180468c2e98c6011a6a73c92b06e9b24ac11aa12e753a62b051946a86a004707bf632) (cond (Nat.blt j 12) 0x5a06b6520095323042c2594c8241f9653290594f24ac127a1b31f34f90dc654804dc9e9818f436c1b5b8c654a041bfb594ca4177c770853c92b043847d439adf595281600214c48152b653a92b049b02ea0c6010ca654804da04f6a1324ac12be0ba841805060c828101a914e818a7241b98f818281e3608f43061908a18e1ba96d16f83721c6013ed01a881920062954d9a7ec53a6019a3060b1fd16374b65c92b04fbdddee1b24ac15a8239b7c921a0402dd04017fc061a0186a068062afb6594e410c86548042801d818200651bb064d1fb0bb06f91e91d88888f83edd0601265ed93209048edf178b7fe96a04cf4cec8a07cffa4c824113a17d00da93307217a4ec14f617125ce2ea365ac162a1724ec10eca87807fb2a4241ecaf96b058caa42c175ca63a0405224dbb8ca944260018eb76d521060dc18390657f10667b5b5c921a05ed949194e486c100b531005fc0196b7f40b86548041b53061d9ebc18d257173700db756057e1ba0bb0032e4c417f5fa96529052abfb64ca4173b739b86d93b06e1764ec100cb86506e32a5a81060842e1486011a85eab63c92b052fc3d140ba854804cf1cc129029d0420122af963209058cb242c12f775dc63a040062ddce4183c63945ef527a17a34e152486c10dc9218054fd4f4183339a9c02194d41064d418227e0554b96178307bc032dd581 0x14bbd86e95b0407767737a5008532504a9c18819f723e5e85607f24f2130076061996d04817e81a8fe86ec1dd980af8b801e2594c4241332071073001978770061b09a418019f523c7e626257a1af2e9061b8fe818640f433e0ef06290d9831f70fa0fe008654204fdc2f0076e36306188df8e881832fe96529046ecee41f1d9d6a5384db44a04a406f65aa063e5db1c067c48e01868061a88d419f50639018e20628038619724ec10f4008652505ed082ad3ec1f10ea27806484ea8de8ac8aa5ed89b2196a4ac12eeba7d96b04df09d4cb46d8e929d724ec15ab2600dca74804cf1d298868133aba6c82b0406ed763067b01877062e418bb4c19e85b922f06184187122c064b5fddeec3b5d520137275dc93a05d7720e81440372190176936d0da7548059fa92109069d6e4ec127a65ca92a05edded55959beeb721a8117932f0b9a65c93b04372992010cba45061e18c00320c9410028dd6ea0e816272f601af84066e488018622e5ba8c92b04187364a821a042b82b0aa40062f8182f5e31c4066e818a9061942996cc2ec7f569c2c49d018317a90a33612b67ada7dc86a0418e34fc0eda748040064d95b845e05e4060882c8182a0b37280b6061802bc18620b50668036dcc6010b60b700b7412046cc18366f64f40019337b556b72e07f063882b418390ae7fd7ff0af07e5bd56d0b906d)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1063cc63fb3a07c18a9060dd78d6d4fbc2f519d0842b6eb72168116c065d5fa16f9ee018018f05e6b65d92b054ea08681066b5ad0b65dc82a040764067881967068c9ee818ae13e3a8063b82a81a3f6305a8060e8594a8c19fc7b2068a019262a6314f96f8bf42e018323ea26900dc852040219500106a00d86550402190dc17b000dc866056f437194e01b6dc85a0419a40ed65480597724a813bf0750772bb6e50dca8680407af07f068d18955f4182d0628c187b061e4ae8f117c43c4c888eee36a5a813f8da92109042c02b807ac07c062a04d81908ccbacfb00066cdcd57adeac1ec1a30621579060acd94c236274067b5e8c19f9063dc9dd4cc187f12f0629418a7379a95210904df5900a965504decfdc03721c01102061d018722ac2b3205adaf0ac9300193452b5ab2eab8ca95a05ff89e1ae96c079405e572f0628d0bc9b819e777d067cc18f1075068a8cfc63e114186f00ba742055f96f80218c8c1ba8c95b04d8d5e005e172b064b9e91e841c41a2626d7f72735ab1e05f756f060854844fc1a207e9061fd0ac5889a819e3779067bc18ed33b00c952504187c2e3422524064dcad7b64842415e940e36a1b256c1127b7da86a0418b1370f9521090435b65b000ca85304442d2220048c18ae3fc569f214a8142b220863c92b0434287a23aa67406aa7dc52a040060e83fb61e01 (cond (Nat.blt j 15) 0x442a80ce8818e500cba860418685f4490b029418e62a300211c0711a4064bc00669c30ea069fcb998f02615f8187233d01ff019a632e098eda85706194df9a06b0a701e89fe18d83a01a7d66e5e6061d818782e43b3063c819262e106a84196e065b02b6e1724ec11a51391260a91624751222419ae065841e4cfc0364c9411c186e06188be14884b0b1631e626912d2622a510580ba18808d772be5ac1060844c617298a811006317f327ba96210904da5af0cf806f712c6bb36833d01de98b9fc03801a752bc6665be061c02944cae1b24ec1064e43e8186d46d0a117d069e019230658c19653aa0638c18e7063f4ae1fe4ff44d02cc4e4cb5c8d7e48b85126062ec4f0bfd1dc8e418b700ba741043434ed7f96b0490ac018a9fb04ec73636b633801dd419786297eb0bb069c19856e418692b73a6062fc18f92b456f00b754404cb419b4061882a4962c17812c1eca86c93b0519c19337f30065327048c46064f8193c0ff0b3470061916d02b429d486010d0b44dbe588424133d6b013400193b13675dc62a044d1af8cedab84c80062dc2f02f50a42f80622065bc2c81a672ae566325060e8fc98e16c0186006188df018c18e026d0777bc5bc068c8192e06b0600b33a35b800dba8104fcc2cd6b4183d09d0700019e87e0062f91a8183a0b0069958d96b81860062d0590eb80214c84116a 0x15819c4f0cc57b51d4ca8183d3bb00dc87405fe0ac1a5e2064a8988b6c18222fa0ed069cc03721c810f21ea4312ad1f814477775ca92a044991f11c003b61d01184800062d89fccc99a804a547b0fa673261ca8f96b048fbb7f29e810fc75dc92a041e418667360018e567b679060edf06ad84d44c8c9d78d1acc801833456e419212390ba75380528182dc3b07ee069a5ac18a002e1d581062dc18b91bb653b92b0418f23c1a3e00db861052d4588036dd841ed8f96b04183f463069203d05fcc9dda58fc9d0508391642372f27f072003aa14e0166d00eda870449007b9060c551f64ed1b027a17c019c019bd66e1272fc196b9a997f818ae062c1406aac4a877ee5b400ba74004dc818a743f2e50b86296634ad4b743d625fa96329045e0c81d898e09b4fbc196c00853230402e14d014e625f911c80062d59a59ac19b8060b8182b1226a15f9062a418ab2f75b33e63c1aa6125006532305fa06b0ebc18f2062e818a6066f41876a53b92b057d50e50b83ecbb8afc1a387bd060842c98bd88529c4d019e0060cc5bcb535067cc3a0546f7e10644e34ef6f562b00a75360480a7310806614c4241001825b8dc65a069f71968162574b852a0429d4c601538621a04fb9be9a740063ac18e94bdb7dc65a05ed919007a763d066a8b9818f9068fc3b41aa23b767307e5eb061f467f5069ac1969)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x4e949dc7753d92b043fb5d601d76e92b050f54dd886815310b53108049c018ea0019695f706cd7e965a06ebfb5e81001a2f6e26e0062881cc196e0a6060e95805e50f42f4db93065996c81a3b3e662a06bf41e4186063833e2f83e900fec95053851c8d99f337537061e44b44a97b4fdf63a596815e653c921a057bcbb4280c01af81a2b06091af0187e3c288183606be41d4f8cf9a9f65968142306584f854f58e419293b022306e065a54ec02dd4d8107253457a00fba54045c90d82d8df4d9c1a7136d23e00a965205a91d4ea4ac100da870042dd4c2013ed123006530304f9892a072c76273a621a0434b1062849c4e80ac4b8d6ef61ba4ac101acc187310193716a33f07706bb81a8183150372996012742362735b64a8da6e92b04afc06b0061c1ab818459ccf01997b819365f842b07406bac5a819c182e4a007233532626e061a03e5700b753404f94efc57a34030609c2abe58c424152e27812973a6a227001ab4591b8d8ec1c41ae8167781bd53390de84e757d51f4cc818650635eb064cc9ad44b306b25a9c36a14e0113e47e01fcdaa5aac18f5061ac1bc1ae6165701b4588cdd7cd1eccc1ffcf8082b70618d0981888c0032ea44108ad0acc8c4b901e406a7061a41b48091ddc12d32532600186806c064a0d1bc060903b5d4e0112b0699fb7ea5e8101a9418652c1a41ae013f 0x100b865404ce5df50dd505882c143f0b8541806df721681676001a747277250bd953c92b04cba7c95b041d819713f826b066a50a42d819af066c43a41b600bc1bc0628c02194c4116d2a337a0ec865804aa548c1a0183542a0689c02a5d4813f326f06bbdbb19e1bc9bc003fb214100a875204a8c3edd5201fe863290418b63e82bddae865a050ccfa18ac9913e54e98868106a01bec1a686f9062ec2fc1b360b24ac281b019673ee261065fcffcef42b019a71b23a70b16390668598c18b1061e4e4fb32e2a167b4e506027a067fc19252682128050fca758043b29d60100feca704be8de00062e1bdc1a64062dc2ec1b320ae068065ecfecee461ae3a363f0ad635065f4a32a677276064840150c80106588fa6d5324ac163b0c0062d019785fe53e19bb11a5db12f0c892340065d51e11bd1cc18f54773ea01bc9bc018ced019761a937e0a8630065e18e82d81b2d0a9061a915454e64a35685fe0d3f94f218a81001a3d6f00613b21a737c6380a662e065d8f4c34e4273065d0fd0284197c0b406cac29c18a6061d846707627683ba0a7631804ee94e53ad1acea58d403732ac062981d40068e9bb418b06eb062b5e07e3e23af1a4379065c56f403f72541fd9210905bd44dca389b819373be231065dc2bc18635694019ef0a15635a9451983981b260a2062857d51f0be585f13b53b64e7) (cond (Nat.blt j 19) 0x42c819e542346563106ae840a15353772f02ff0746b772f2fd0e20c3a418d1d83c4c808cd4dd3e4c889b8c8d52188681016f448818b92f10018a606aadcf9cf018fe0af1f53ea6a642012206de43d418f406789189b801b4bb85dc6a83bc19e80f464b8c18bc4ef0646826a44e55be2b34ba56a3677b07ec36836c1d766e1fc0018a506aa9cf5cec18fd12106de03d13b82b87d0fa5a94ffc18f306785185afc1b0bb45d86a43b819e7067a43cddcdbac197d4b81f72e2062ec03729c016b84a22c025884c1065944a8da4ae9985aef63aa5a81566439a93e92b047e9abc35b748c3621f75636691b4d85e92b05cb098df99680e46424073706a9018f7065842a019bb3f90fb06dc83b818ed43b6b90662e76350668d0a89f47b9db5b94f8c2fc1f002e14d81068e81a3473a862a076a3a5ac16304b50b512006481cf298a817f9001a7f732730064903d81b6d0e94e30a31e93be67a3f4063a019b64366b40612e216b17e0e3066f019be0e87686e0065c87b0c6b253e3b706c8418a6063a862f27bc0a86218050f55e50fc246646733e0ec072661016b83cc9062b0cf418e467e23a008541204f847d1bfda8edf2996810af538001a7a72b72d063b4790ee59d43c41b680e44be07e066c50c5ab54e4ec818a16333ef0638dabdc2bd1661790be066ddd8daec196d062ac7e01ebb6188241 0x4196906bd9e9c196c06eac1a41bf246834ece1d724ac13c5b12f4183c539067d11ec1ab8064fad71d8e815b51e01f34243b517e3b44b3060df60fa4ac17e600e93250418fd064850c41a294a9467066c41abb6ab72506c0f25b100ea933059f0d8803720d81061528a75dc3b05d6a18a814e706eb5da83a054844845b0196cb5ca63a060f298a8116e001aea741be6161066fc18f306db82e5486011bd066d11fc1ab246c5fab7dc95a04192b43b001ae7064f44f8a0819b243c47d063b1c4393b60018bd13d063dca0fe8658041b3a601aae06b89556400fed870403fb25c15bc2aa00dc922055f43f61d60106ee44fc18e875ed93a043f9d52010018b5064d003fa6101401bb906d9cde819ec7a206dbc720c06ca85061d8d53cedfe97a04037250015f60f30fe8758047b018e100192f201b260fe9758041b620679ddf41b6a0b942180403250941241bb2373066f419bf065dc18a1110f801d509816acb7dc94a0418bb063dd091f94042853a067a827aa7763f23eb636062e81abf0680a62382f501d8c1925066ec5069d41a7b1290638c1af906ae829403fb6541066c8de819704263e506982d72a4e8153746946e3ef2ff3b94fb6ab6a70e41ac3e8321062dd3a11e1d6a18e8147932446e7ec01d85cfc1aae0648449418bf06df07e07ed2f0fb5dddaa5bbc3dd9fc19e70f2067b419eb))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x1064d0193047d292d52ed9b19c01e9c91be01970066c00324c9c1070915e41abb060941861062ac0328c8c106ba90fd1fd1cd45d08281060a7fb1d8e41067c91d98902e14420100eca7504cf528a16a48681063dc3b2a1601001b247b5065dc4064ac19e34fc0688d2a91e5e07706b9dfedf9d18d0f2eb21d6817205b4090f02dd38c196c5675b25e247021bf0cd419e00e30e40018ef77f4330018fa06c8419777b2067813e41a204a74b9068e1b07406b901ae806ba81bfd178064c81bb647360ef86ad3a4d7f47f0061a1180196a4bc56539788f807b48808150a8dc87f54e5ae83e01cd3e97f02855106a46890c021352ab5352e106198006c8019ff4a647506b8c5fc197f55d7298a811a2001971605d43f8298efc2a018234bd0018f606bf419737ae065c045c5d11bd44e50619158419fc4a307006b801966296f8ef019bc4f506b881bb206fe4ee9fc10f054b54b81a7067a12cc1a3406b996c16f12ded7218e8175c862a043d50a819ac066e0cc53942ed1e12e94cd1e418202280f25aa3bc4f40fd22933222a6b20fe00197006be8196d066e53c81b41abf06ebc1bf646c44eddfb50e6e9724ec11704e10618019621a3067912bd300fed96041a2f06b8419293b84284b70e13b91c31f432a421066d56ac2e084aa53077b475225a75d92b051d53c16983e4894cb8899ab83e80 (cond (Nat.blt j 22) 0x57f007f3068fc19b50b506cad427528252c546e419735e546b06ee418eb73d47a065a50841aed0d78c9e53cccc818e9176308f819bf45e8c1a35570070f9ebcf2e023232327a061fc7bc7c07c57ec0068f819b44d41b8065c97911a81bb8063a9cf11e419684200b406ca81aec089d17889e13c8cc418e81752c19be766414a4c1b6279388c40068f5fc535e349ced1e019673de841a331b7765065c51a42cc1b29327066f5784a23c1a61035282c6d5d6e18e812772fc22f06398c17301fbc23251915bf2069019bb0618d00b11b552846e4fd2ff46d2c18e517200c9050618905e03dce11d419640b000d75440435d506010d741080549007ea0c19a23019b65bc2dcd11c419600ac06c8819e82fb2fc06bb97c8035d8d012fc1bf26a001a34296e019b45ba25cc91bc193e06b8861ae065a11802a81af8063b01b2006bd0187e154f029d506010dc541804c8cc909b5d801ae80689018bc5391693a91e0001a31066a9f9429c1afb18af837750689dc9cd94aaddcc1a231d6ddcbd1b0193b1be1ab065950f41afd2307bb62f77d2ac27256810ab4bd8bdd7b4be00068c065b615cb91ac193a00cb93305dcc1a251a90658d0edfe41aef061e46dc1d5042010b86418053900091b818bc0709cbd8006cb819a4064adefc1a23067e419ef067b40372d8814e3063e1495fc81bbf077078341be4 0x10669bfb24c241069b53b0196f0669c032a54c1064893b53cc1e93f81f01974062c8372a160100a9850040065f41b3b2c1981bbd066941c2a06ab419a706c84806ed01bac06ac59943b21d6012019ae00d76440435d9060167c0d8d01a7c068f1ae98c949d3e14c5feb2a4c8241012067b8dfc9320904187f52e06101006cd0306dd819ae1adb724e81013b12ad2c040767724af001b76065cc1bfc1c1aad06984585cf54b01bb11078018bd4aa071c92c81ae50d75218041c2a4f663c061a3fb24ca4100182406798a101aaa73813e5e0066f1cc18e12d018781c01d504c1067ec1c275c024c80c1066f1853b0070678c19a566913f24842416265fa2a10ed8758041975001a7806a81d52486c147c27e06aec1ba9661002070ec07fb1e1065ec2f41b2d757b51cc1be1063cdc06bd5d955e12888d819711c9f0f401ba717d00db7430418b000b75400419b126406aaed75d8e81b5d863a047b7fb618a411ed01fd419b71571bb065d579d1b41bbb063b5673f47c065ad08c1aef5727690b706cb41c6027706785794e309ec9813d4cd018eb178114b831b952342109facee47b018a15fd062c47d007f40698019b60b6070fc6e9655da021b84200c19745e646c06ee818ec73e47b065a90881b2c06bb842765e427a4f4333063a8d23f0678127a4068d95c49c4dad5eced01a7c7ae2e11eb1f2)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1069f01d4193a064d0192c1c1a6a069901a3e060901aac06ad0d6b4574060c01860060a864116b6141ba2072985cea1770ec1081aaf677060ad0d8e889067cc192706d8c006e801ca2a76b93b04be01b310ab0649c006ae81d81a32072dc1928068e81aa8255c0183c071067d076b406bf0182600dba9104b301a7700b932505ff81aae6ae060a81934069919a218f70ac12ad0ed865806a0f70ac1067ac182306cad9bdac41aa72ff7f9001c01a2c2019ee6b200d87520419bf06bac1c6006cb41b275a0474067a418ff4e8475068841a819210609c1a3306bc41aa166dca92109050ae1d6a4ac175da92a05aa3b6bf26c10eda8780400690689419af741b33078066e4717d0ed75180403b5d501067941ca50ed5418041ae26a8736066e818e206200c9323047b41be0639067b59edda4181500b87520418b8062c81ab46a272653c56056c561067d80063067fc183d5c1c819b306fa45067d4362f0678598d391a85e7a753f4b4062d508d0a7f24c424100183b06ea818419fd0c19f35f706f9d5070066c41ae1069a53fdd9d6899bd3ac18af09e953882a02a55dc4f95a818356396a74f75b97a30019ec599f8fac0070e01ba8067f81be553e4c1b819af0097541041c3e072841b64201b3606cc818a0061f8187852f0d742180435d886014fb7706e4065899a93e418ba069981a644b9 0x10730bb06bfc19fd068e5bf48281931541a6306206d068ac1ce7069b49b84070a81af106b9c19019f700db933041ab00713bc6f6402068d0196a0690f37a05b756b0019ff06e8d08d7b143ef7c1929002e01a6a068d9be851c192e7c19263eb06c99ad8606bc9bc8206e88b3e744f84006f0b7067ec1a356f9106064b51068fc1a41a276a3068c419675294740f06f30d6d03c418bf77dca8642904187e068c81941ae8658002d41a336f700ed870043064a9b06488f9c2913069e01ae60a2061e9e981ac1a8006ff02cc1a310646f1217d01b2f2c183d061e46562068adbf400b2068c018dbc01b726f400b8712043b61c60100eb873041c28001bf70ae067c019f406d81db0036e4c4106ddc1a2b79bac036e9d415ed068f81cb823f4c1b36181aa2062c018b63ae068d16fc1a7c00ed98404f841969063ee592886c14053a86e406b9002ea1c016f3061bd4e000a8067b81b72068e81cb423b072c0684f068981b7e060c80324c84106b841a2f6e13ce9619770ec128406ae074a1ca865390436a19201063d0ee96dc1d01c9a7760019e9073a01b73299bc1a67067fe4cb282c1865ca2b056d0ed4edc18f10019e60619819ba1ff2a4ca4106dedfca8a056c443b4063b800678c1bea5003b6a10106ab818620ed8648041a418eb5ae3b101207a068d81abe067e0b6b806c81af0c067a81cbb) (cond (Nat.blt j 26) 0x10610b406794032885c106cc81afc0030b700d97520401c1a29008068c001c1c645bd0070718d7e401c1c625e80085b6007068e57e00181afe00506bfc0101b2800306cec0081b72003c41a6f0a272f078064fc1c7742409efc0068c83c018ec068d81b34077064f81a6e732070d9d7c196606a0e6069e1ec1606fe0e06ea9c88f15706b9818f4063e8fc81ae0069b01993066b01b220095303041ca1070bc2425064fc1d41a90e4fb5cadca41b2973907b502981a2b062d41afd57e001bb8621541920b041aa377f3eb06c9dc9c00ec068c818e806ed81bf4073069a81f5ca81b7206ce81876061d01b2606c89c99ba818a23ea065801ae60763108044064ed0857f81aa106ee7254c424142db8dc95a0418a9003a018e406f63e42c06ee01881a706b43fc0ba86480419f2a194a41069893841af8062b32a4c424106700953130419c1bb206a7c007b0e3741a6b06a064c41a6107472106da5c941d41a3306cfc1b6d6af068f54f14d43dc3f01cb86f50ea7418044061b0186a06bf01af86fc6e0061e11fe18f28ac1ca86329041a3c4bb06bc818a606206306f7a606e0fa06ac040c0077068842fc1b23068f5c841c41a2f06cec1994e03e01a37068e590699c1b691818e33e106abd500c9203041b5906482c17a356e0f76f96f706bddc9c1a403b6a541073067e018a206ba95ac0 0x1003081c310034466220034019e500306b7be004241a97d4010833500306c817f000c193c0698000c1aaf00306b77c0040625f6005117ec0141afa62c0057019b4004138066ec00c1972002065dc054200193106070188192f7c3b41b2313506b841b2706bdc1879061d44b819a342163d63f068853994c6482c107088e069983981aa45fe06b998e0a630071c81bfe06f9001504041666067651920b059841ae83e757a0a8651804321946017383fe6255f04220dc841807fa54ca41da9532904fbb23a552817e4061a95b549d0810881aac3eb3e90019274c4a84ac38d2064955616281ab7061bc5068f42f41a7b5f562f061ac1aed065e58cc1afd067d47068ac032e544106a907f42e550601069c44f58e84ba7d95b0453fa6bf1818f8017071f8dbca84006bd019201261250be3cc353141af80096203041ab1061941ae7065cd8b47e01873069fd8bd2d81a370b7069d58dadf61968177e4a6ed86329041a77069e55a54c87c00342e8f49112206af81ca106df9d91fb9d81c80da82d038c1cf306ee9cb81a72633069f0182457b066c95d12fd7a0032484c1)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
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
