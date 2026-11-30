import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,false)],[(1110,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4032a6001002f002ea6101001d802ea5cc1002c403261d41002bc03261cc1002b403261c4100600edc670401003b7194100000017c100edc6304012a00fc96504012800fc96304012600ec96504012400ec96304012200dc96504012000dc9610400fe00ca9670400fc00ca9620400fa00ca9600400bd00ba9630400bb00ba9610402403b2194100700dc86504014032a19c100300ca8620405c3b0032618410150af00b98650404c02a618410130e600c9761040442a402e5d94100f00a97650403402a5d841002980361d8c1002900361d8410028802a1d8c10028002a1d841001f90009876504007c380261d8c100c0098757040280261d541008009875304007100b965404006f00b9652040000001f040261d141001a802e59181001a002e591010000000fc100a983204007e00c963704007c00c96330407c02e58d0101d00b96320404403194d4101100c64350403c02590d410018c02d50c410018402950cc101f00754350407401d50cc101b007543104064400654350405c000033c1006543304006100c96250407c032588c10000001bc100b9624040000000f04021d894100a0054327040200150c941006005432304044032584c10000002fc100543150403c018c848100d00632100402c010c850100900432120401c010c84010000002bc100c9603040000007f0400c84081 0x1004c83b6e1e01008e44c03b6e5a01004b83fb6d601004b03b6e9601004a83b6e160100484372e1601007ac36a61601007a42ea61601004883b6dd601004803b6d9601003f83fb6d201003f03b6e9201003cc372e9201003e03b6e1201006ec2ea61201003d03b6dd201003c83b6d5201003a4372d5201006cc2a615201005b42e5d5201003a83fb6ce01003a03b6e8e01003983b6e0e01006a42ea60e01003883b6dce01004ec2e614e01004fc2e5d4e01004f42e5d0e01004ec2e5d4a01007842e594a01002d83b6dc601006f42e594601004cc2e5d0601006e42e590601006dc2e58c601004b42e5c8601006cc2e588601007bc2e8c8601007b42e4c8601007ac2a4c8601007a42e0c86010079c2a0c8601007942dcc86010078c21cc860100784258c8601006fc218c8601006f41d8c8601006ec2d4c8601006e4294c8601006dc214c8601006d41d4c8601006cc310c8601006c42d0c8601006bc290c8601006b4210c8601006ac1d0c8601005ac2e594201005a42e58c2010059c2e588201005942e584201006842cc84201005fc28c84201005f420c84201005ec1cc84201005e418c84201005dc14c84201005d410c842010019403fb714100a00fedb40402018403b72d4101f00edca50407403b724c100000023c100edb840400e400da9820400e200ca9840400e000ca9820400be) (cond (Nat.blt j 3) 0x100dee6150ca4100de71d50ca4100dde9d50ca4100dd65d50ca4100dcccfbd950ca4100dc4cf39950ca4100dbcceb5950ca4100db4ce31950ca4100daccda9950ca41009affb728641009a7fb7186410099fb729864100dc0997b725864100cd8ba3261d864100db3f258c64100dabb258c64100c8fe994c64100ce66150c64100cdcc8b1950c641008dffb708641008d7b718864100cfbf258864100cf3b258864100c88ad261d88641008b7fb728241008affb718241008a7b729824100cc889fb7258241009f72a5d824100bdb2e1d824100bd32a1d824100bc8a93661d824100bc0a8b261d8241007efb719424100b8bb195024100b837195024100afba9950241007cffb70c241007c7b718c24100bb4ae39950c241007b7fb708241007afb7288241007a7b718824100bcbf258824100bc3b258824100ad89a261d8824100787b70c824100bab258c824100aeca99950c8241006effb704241006e7b7284241006dfb718424100b83b258424100a988e261d8424100af3258c424100ab49e1950c4241006b7b708424100adb25884241009f21d884241009c195084241005b03fb6ea01005a83fb6e201005a03b6ea201004fc372ea201008a43faa62010089c3f6a6201008943b6a62010088c3f2a6201008843b2a6201007fc372a6201007f43eea6201004d83fb6de01004d03b6e9e01 (cond (Nat.blt j 4) 0x76e1d8e41011fb2e1d8e41011f36a1d8e41011eb2a1d8e41011e10ab261d8e4100e8fb7294e4100e87b7290e4100dffb7210e410108b261d0e410118cdefb7190e4101187b6590e41010fd28bf2590e41010f5283b2590e41010ef2a590e41010e5190fda61d90e41011b7b2550e41011af2e150e41011a766150e410119f26150e410119729d50e410118f25d50e4101184fa261d50e41010fd0abf9950e41010f50a3b5950e41010ed09bf1950e41010e5093b1950e41010dd08be9950e41010d508369950e41010ccffb29950e410061fb0062620052650042b60033af0023b0010acfd90e325950e41010a4fd0e8661950e4100ca7fb728a4100c9ffb718a4100c97b7298a41010bbfb258a41010b0c87b7258a4100ddfb65d8a4100dd7f25d8a4100dcfb25d8a4100dc72a5d8a4100fab6e1d8a4100fa32e1d8a4100f9b2a1d8a4100f90ddb661d8a4100f88dd3261d8a4100bb7b7254a4100bafb7214a4100ba7b71d4a4100db3261d4a4100b97fb70ca4100b8fb728ca4100b87b724ca4100d93261cca4100af7b718ca4100f9bf258ca4100f93b258ca4100cb72618ca4100ea0cea61d8ca4100ce261d4ca4100cda61d0ca4100ddfb590ca4100dd7b190ca4100dccedb2590ca4100e9ff950ca4100e97b150ca4100e8f6d50ca4100e87a950ca4100dff2950ca4100df72550ca41 0x405e8963c21b0405e964c321a0405a2654a21b0405e51a765a321a0405e364a321a040538873961b040536872961b040534874921b0405bb532879321a0405b9859321a0405b7759321a0405b5849321a0405b3548321a0405a1543761b0405af547321a04057d568543621b0405ab566546321a0405a9579435321a04056c876ca0b0405a2962ca0b0405a0962c30b040163651c30b04057c964c20b040538654c20b040578963c20b040576963c10b040574962c10b040572961c10b04052e654a20b040561543760b04053f52a543620b040528541620b040523531620b040539524543610b040129516320a040520546210a0404fb536210a040531435210a040431fedca6904053a42ffedc96904042dedca96904046b42bfedc869040429edca86904046d427fedc769040425edca76904047b423edc9769040479eda9769040477fca9769040475eca97690404eefed87690404ecfec87690404ea3f7edc87690404e8eda87690404e6fca87690404e4eca87690404e2dca87690404e0cba87690404be470fe987690404bc46eed987690404ba46cfc987690404b846aec987690404b6468dc987690403e1edca8590403bffedca390403bdedca8390403bbfedc6390403b9edca6390404e2fec96390404e03b5edc963904042bfc97639040429ec97639040427ca976390404a0))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x616e5928100a8e96dd9281017c771398ec101b8a1db70ec101ad4aeed9370ec101ace19370ec101b9dd5370ec101b96d5364ec101ae21db28ec101b86d5328ec101afe55328ec101af5aa195328ec101aee15324ec101a8db9a59318ec101a857e619318ec101ad695318ec101ace55318ec101ac615318ec101abdd5318ec101ab6152d8ec1019f6a2e58e81019ee1ee58e81019e696e58e81019de16e58e81019d692e58e81019ce12e58e81019c5d2e58e81019bd9f552e58e81019c21daa4ec1019e6152a4ec1019ddd52a4ec1019d5d5298ec1019cd52a5ce81019c552a58e81019bd52a18e81017d21d658ec1017ca1d258ec1019a615258ec10199dd5258ec10159f71bb0ac1019c325ba8ac10158f72798ac10158772398ac1014ff71798ac1014f770f98ac1018ba1db70ac10089ed8f70ac1018aa1db28ac10198258f28ac1016e261f18ac1018bd50f18ac10188a1db0cac1018e25930cac1017ee9ee58a81017e61ee58a81017de16e58a81017d5d2e58a81017cd92e58a81017c68ee58a81017be0ee58a81017b5cee58a81017ad8ee58a81017a50ee58a81017aa1daa4ac1017cd50ea4ac1017c550e98ac1017921da8cac1015d21d658ac1015ca1d258ac1015c21ce58ac10179d50e58ac10179550e18ac10178d50dd8ac1017ba58b286c1017b2593086c1016a1953086c1 (cond (Nat.blt j 7) 0x101695ca5bfcfd4d84bcc1c42a5882010a96218059846854ac3ee95201bac975a046a500fba438043ee90a01a43c62b05aa19cbb588424100d632504766e74a963a06a1358ec10fba748043eea12010e22fc0a7521804a1f900ed538399484241521960b0428a93254a8100cb8f884f99891c07e8282eb25528100fc8cf18cbb658ca4113b63f4711fb0b50a87548040769edfa98a0406bbdcae98b0407656b9dcea98a040763bada98a0407e0dc9fe6b0406f9dc7fe6b0407a4a87fe6b040727d97fc6b040725a97fc6b04077e730987fc6b0406a9edcfa6b04077a87fed6a0407b06a5dc9ed6b0407ae6a3dc9ec6b0406f9d97ec6b0406f7a97ec6b040770d87ec6b04067bdcaea6b0407a4679dc9ea6b0406efd97ea6b0406eda97dc6b040766b87dc6b040764a87dc6b0407626f4987dc6b040760b87ca6b04073e6f0987ca6b04073973ca87b96b040667edcf65b040665dcae65b040663dc9e65b040661dc8e65b04063fdc7e65b0406e2987e65b04063bdce985a0406be987d65b04032bbad965a040329b8d965a040327a8d965a040325b7d965a040323a7d965a04032187d965a0406b0987c65b0402fd6f9a8b965a0402fb6f7a7b965a0402f96f587b965a0402f787a965a0406ea65fdb4a0406a4987c64b0406eda8b964a0406eba7b964a0406e987b964a0406e7a5b964a0406e5 0x6ebf726814b13fb6a367100ba95605bc13887a02902e950a016ff2b9679a97c65b042ea5d20106207c01ce91b11ac3fb69a0146373b0fdca88043f7296010fdca48043fb6a2015f10626250fba65805ea002ea54c107f0fdc938043f7256010617dda95d528cfb5b8f2e98ca4100a963605b3790fed988043f7216010ff5734b116300c9631046d86e06e81ec2a5502010a9542805990789b8087246ec84a963a04288df45842b02a1d4a01547620a05485d82c157e0a852180661718ac1010d15a44e51d57cdcd93c49fde0a600c9753041b0dd849021d4c6010fba838041e43f71d20100a9830072a10ca4111d0f18ac15745283202be08431080403e013c0a974380582bb525983c62b065d318ac16e90874218056c004296f500dcba2041803f7262013af6a546500fdc940550fdc97805785c91d94ee41cc81ad0726b10e187a964a061ea58e814bd26b67b28d0fd973806eb65d281973c62b04d564087430804bac03fe5ba73e34e999f01b06e0d88f43c6fd0fba40805a00a540204a4ba4b62646f2610ca41383f42a5d52014f200a843204021d5101d97e65b04a9421d0c601a8d974a0725d0ca4100fccfb83f65960137a6700605ae7321ac345d99d02a58c2013350fd984805ad9a819f92984c63b05352b0f50fdc658042a948b194842410794c3f65d601432c975329042a1d4e01)) (cond (Nat.blt j 9) 0x1437305a01b42d888c2a12a72b6616810e67a056006db4c853a0404f74fa53c1e60b95218056d458df8400b60f600ca9570429804f8060b84ac2993a82ea59601da9ec6b0407ec5b35af1280a20f15211bf3390750146a642042c283f69d2010fda7580402a1d08100a975204187609e816a831b85402af47f4670e9016a15fb6a3996c1060a7c854a041d46e0008b7e211100a00ca43504d7751b15a30003729c0100dca72040329d58100ca9770403725d011b146f12e6210ba430804007700ca544051b018aa01ead99c2e1eb43fb69e010760fdca38041d01cc3f729e0167607106f0800818217f10ee1770640b557925dad1ac07e34a80670b65a24e6432125772770724061e1db98c17f9ca17d94988c15063b1e81da9d982e9086011200f9279149f6a325d6810f40ba541804d8cbe69321ce813ec0767c898900021d50016ba142ea1d2011221b7709c41edce53d614e58ac1a4c853a0406b83f0a87d65b042ea15201087521806a1718ec1a75d62b05cbc2e9d5201753962b06ebf71e81a4c753a053ac0060a92c8025d88c10f056d53f2ed2e92b90e416f00ba436042e90c601a7c954a06a32552816ed5ff00a74360429cc42012f91c2ea1ce010ba843804032a1c41843c61b04ec43f72120100ee6ebf722810e73ae2b600c8732068f1d4a810fdc7380458c04714725a637e06e (cond (Nat.blt j 10) 0x100eda67046066a4183d0609c1825060842a45b8367d5a34ef4a107c74a962a04193433013a0761ba7e41b11bb07827c1b24b61bf1bc33a1e53b4015d5cc418b51700fdc948045b868c032a51c14fb16b7f10741e113700183e065992d9406272e062c9be85ac03f2e8416fb0064323058b98a97b868c037190c10629d6fc6f4ca43f29520123612516600dba81043f6a1e010fda838041b003eea1015a4a87c64b06a1f18ec10673b07e00fb843805dbc5c6e365d28113b6588241571431161167974c63b0406211766b37f93a783a962a05a983882e0c8201066b8d973a044f05840060ac18e36f10a16fd00dcb7205cd1c062a018390f3062f84e11995a818c2e8a5f83a63a2372da9e65b04329d5201b7c954a042ea5520100b74360769f996c1061e1eb83f69ce0173a962a0406e7060c04bd2b418f37a3eda9329043a5f91f89ef819ad32a4e810ca8748050c91a83d9301ff418b5062cc1cdb8da7273c1828618dd4f52a42b402618cc130032a15c10e50ef1a143342f47f46d4652eb7a30ca54080497b8b4d983a06d3294e81b4c873a060ca582c153a962a04dac1d4c8201547320a04b945d805e036e1f617501fc419dab43f825bf447b460bc4807f00666b635fecb251f1ee198018e277253062a6ac0fd6fa00dcb4205fa5ecdec5eb55a84c63b06d3254e810fda848040254c9c1 0x57619064ad5857ac7cc8b1b858943f85d418af73d5819fc6b343d4613f52e10b9541806e32552810bd7ff00ca54606a5f996c1200150844177a062bacf290a81b3c952a050aa58681ea95219053c032a552010019724220b6061910c05a90d9aa02e1086010b74218050b0684a962a04032a10011715200c8754804bccae432a1ce0123a0019274e717955d0e58ac10b87438040062c0196806599dd04981ac03f7290100edca10403b2a5c15291bb539065fc182f0b20097633057b0182a0e54ea6e6063d003aa59c106752376929ed42f418a5061bc1869ea62109043c02cad325ce810bd0bf2265c19270ac064f5396d329ce8118e82e325d6810c18334671b90b854180418fa37c7aa002905063e42ea5d6010018a3065d4182576100dcb8205eb02d1dd083f80a1973a62b06d361ce814b40a2b8ca97a0428070087535061f6a5681060dfaa54ca4100187b060a40298c941065b1ff01c4182606090cc06b02e1d52014ad875a63b06df2a4e81060c402dd4d01077953a62b06df6a568101fc40372a1411f84f24aa4f64e44bc16e3627fa0a87418041ed79c1f260f98ac13e60a8fe621090429cc8201417320a04029d8d010a541080769ff9ac142a0da7548043a9d6a18e817a20608ba614ca4100186672a0bc00eda97052f5c845c9dbc1ddb0638418700695717350fea6580418b8)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1176ca7e65b072bfb22815ac721960b04ae8adc2a1c86010ba5218052b721f98ac1bac875a040064e17910999e1fd82dc182a12f061885a818760742be334066d8032ea0413019eb5730818fb063d50ac2c04e84d89a418e30019ee5e2424299d8799cc91f92c84c84bc18e075a962a052ac288dcc6f50e1d4a8152a961a047aecf294a8107c064801e9fb00064c5995fbc2c01823128060ec58c186f06d1a706c3028cb066ec19a3066843aa596012f600dca950403faa54129ca99b96e96918b8ff0ad0ca832950a01b7ca54a06e329528100ca542045f9c3304200ca85480616a58e81063804d04c418e606f7e206c063d81a800649c1885f403fb68410787e40a5060c04e0197a53a060e01933234065c1d81c899996c8bb84fc18f2063c018a4067e018b400fea6507fa984241fea632905dec18a54818fd0639418e1062fc2d4f8610e582c1124b4ca63a040398c9413fefea93290402a4c94173636e2a6921a60b064ca982c10fdc418046da1324868100c9214042e104201004310005070c8281931a60b04fe40324c4010fdc318040061c018246be46a43a422843962b04f0ec00b8436043f7152010b84308042e10c601ea9f65b04187277e2740b83108043f720e0183c952a0654a986c14f683c521a041e4fa4006398197e5f813c7a40657b80bd060900372cc817a90a0 0x418c2a50c2015bbc97e65b0418f8003b885bb0658418371ae01bb9bc02ad6068a81a2c061d818780750770adeafec9a041d403f2a54106881a918d02d1ae1e56eb7262810dc9858042ea1960128473d4ab23c541901d4ab43a002e10d015b4064ebfa5882411a6001a66065901962576eca763907b2a18e410dca75805075a964a04fb021d5060101b808259e01a7500ba84206e372528115ee95b02e50c601ec9432904196a466eca843905cbc8064e4ae18ecb01ae81a3e0da9658040372a5c100a9654048cc192106b95e8d1c518402a15181065932a3996c176d4f94fd0dca8780418bc87a954a0725fd96c100b874406e3725e8100197b060e43e9aed89c6d024390b9064f53cc0065e9ab81a326264686ba22a1b3776067b15581d99e81ac1b57c1706a061b05c418b80b60635003f294c1cae985a0403fa95c1401aae7634ef4bf4f343a962a05cb85c029c5c818b20dca4380418fb063ffa5fd96c11674ea173cae974a04372a0e010dca738043816ff29f952c1482a1d0e012f287c954a053893803721ce010a7421804b9b723d96c10609614a586c1b3c852a0419370019685f44360dca548041a39063a5a9c18e51a05a57a1066e403fb290100eca630418599403fb2981060809c4186e176064f819280649819220f62ba23c0bc178ca5e62b043729d2010dca84804025cc9c1) (cond (Nat.blt j 14) 0x14f937a4e3067841b6077d06ad418e7338063a5ff5fe569d186eb71968106598eb40325d44137367d42b3291f432a3a206bd0c84cc07dee371d28132d060d018a05ea62c32e001b210690638c18e5063e41a6d6a372d0710dc983804372612010704fb2ac0fe066f5b6402610c41104d01f41834b7dc94a057942dd0c6017b22a47701d5f83bc193e1aa5429c073567d06c4f7062f41ac18bf2a80fa066e41afb0635d52f90ba8418040215048106995c941af10668419ad064a419f90678c19bd4f3b4dc93a04a800324c94175daea1f196c132eec921090419a71402594981060a8025484c1547621a04a8019341a02c1f4072d726062cd9cc18418c1aab068f439c19210678419751f6006210107b18842411a7b4da73a040318c9413a11aab4dc63a0489c187ca8dc75a06a3725e81754c61b04192b53b25d4a4136a276001b22066bca94480485eed7cd7b4187b061a56ac4dc19291352794818a7072067842e1d4e0156242a2a30018a7667541abd065b52b42ec18a9062f41892a402e15181066b2e37256817b706200ec95504c0a9431805e857b579c18795a9b8dc54a041874061c81862dcfe65a0568c1921281a81a6a1f152c127b57253a0b731080419b7b7dc93a045d324f98ac10019e06f406ae802a591016dc13e067b81b81fc1803fb262012b62ef06681eb045418977fc (cond (Nat.blt j 15) 0x41ae07b60698018ee166422776564067d018b0009760304ab819313a23f46b3061c42f0197f2a74d2c54ad6b41a21274301a6f068dc1a3322736d1ed2a91ee3ee0fea848044d65cf98ac12a91373f02fba75c62b04400ba85404be0bbd521c8681005a2a3a5d68106899598be8be6d31d4e81bafec7a071d798ac1001a6a06c881b2014be819281e9066a06997983d57896c979019a62fc1a817b2f1067c0623d101a38085210805d4a586c11361351373204640f72fc001afd009862305780bb616a58a8106df018ff1ad1af2fd438521a044c4cfc00698c1afb2f3064d48e8196d275096fd6ed6ac7ac8f48fd28419ed2fa5b9001b34067901a3c068981a205361ba2e412387a962a044942e1c860101dcc9f41aaf063ec18fd241b2f10288a2dbec9ec19f17e37e943142d3323e14693ae7ff52f0688eea371ac17222290fb874804077077276e182e02e418f8064b9ca1ae1f9029819ee6200a81790ab72e0feca8806df7256816f40b75418042ea1d601736001a3776b275063ccd9018f5525078441eaebfb26810fec958043fb25e01069ac18787a63a367e4ecbadc85a0419e9241a2d067dc19f5067ccea4cad3bceaceb0dac3ee9060146c6a646a36b00a54120463b432a52968cb2eb65d68132c103fb196016ccb214f18ac1065d80061ddcccffcfb4c80073b4627a63743a6001a2b 0x48844c0006ae01b70368634067d0f06cb18c0acc19ea1e806a8818a6062a819bc06cf01b2e20197623706ab18b8dbce1874b816c14197c1f800ea955042ea5ce01061d0206690707c0bb23e4a413b064b8fac00628d2c488ca001b6c62a062881b28066e18b03725520100c9851052c85981b3606ca002ea194136836162d067b4ab01a7b062945b1c872a7996c106afc197e0f34ac0f5c9ea65a043725ce01fea6209048b57ec7ee1f295281001aab069e4196922a067a479c18a74732e4069dc7a47b86f9ae47c0790196f1a8001aaa06d881b6017a06598edc197c2a1067a07983c41b018e406299fa90d90a4b8cce81941a287aa55bf8d301be1061d98984d58897c9890ae50b43fa90e0133b2fc3fa00ba43404a88a9019e2171064e8e068c84d02e8c4201c87e65b057f04e84f02069d1ad04f84f40064fc8dcc8729398ac15a4a4e982a043fb28e01a3c821a06086582c1001a7f06172b294cc1a27064eceb0ff802ea11c14b66f206dc01a2016e42a77e56c7be067f0addaf1bf018b8066a0ac01a78069881a3e068f08c15c8fd2d3260e811f52b122e13e2b31661613fa13c1623795b514bf889419b75ef56f3f7068dd2dc4fcc80fd43fb29201320bafec8a0721798ac1001a79064d4e9819a35713e93e82f7bafed8a058e361f98ac15ed1f8001a7606cb9872206da019f8))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x13b2158884cca9c21504201ca974390505d88281069f4006988ab974f41ab3ec062a8bdc0060d81f019f712aca8752904196a060a82dd486014f3b7da65a04fbb6bfb1a81eda96290419e601fb41a7706e8c1b7506fca87439057c82ea1c6010e6ca963290402a58d416af7f96bfca93209041d504201416320a0400609c1b819b5067a418e9062b43a41be0062ad1060dc906797b2a58a41ca96209072a5886410ba6f4006521105ad42e50c2010818a25340f11350f016b001bf90638cad81b7506d9c1841b65373427060fc3d99b4de41a2d279ca97529052f85d4ed818742e1001aef06fdc198900a962304182e067a018aa06388acc19ac26d06780b94780182a06beedf2996814e113000dc9840402dd5181061cc18fb6ad0ea5bf0dc8748061f299681271062cd9943725d601060b8006b9c1b7f062e42e418b506ff9e06cec19f906dac1b3d5c19a5266066e4af8ddc1ab1069958fc7dd98cb88dfc1a234019a10f30f2241af4066d44a938c74af32023e2252e11fb22f23063b235227974a62b065d698ac1066a51b41a311e20dc8438050dd4868184c952a047ec006b841b7937163d067f418af12606fe0197b639068fc18b5066ccae0197f3c5983725d201488bc8dc8c18b98d06d48a40061d41ba80b942180418ac00ca95304ea94c62b04bd42882ea50e01a84c62b0650f18ac1 (cond (Nat.blt j 18) 0x1001b75069fce9c1fc1b330ec0708437b12ee7a906dbc1be9069e41a332f4066bc18b506085ecd4f4eb81af30719d9acbb4ea4bb01af73ab4f23fd081ab12ef2f12f0735019b02c0bf0bd80062901f41b3106cdc1b6d0ea06fdc1be90e306ffc02e9d94106f989881a7c06982d3728e81201bbb066ac18b17fd7af4fd3aa066dc1aef07195994032a5cc13220b400ba63604fc4bb19b42ea54a0106bb99993af28f98ac13f80feca78044ca9d724ac11703f3001879061f01a3806ee01d01b2806cb01b2e06d901cae072c03841bbe069b81a7c06fb81be00ba068a01a7416d061072b01caaca62109072a58c6412ef070e98a98f98f18a189ad3698e8106ba42d5086013ed3e84712ae544e01ba11724baa93c62b0661318ac1984d62b06d36a4e810ba9318046910d003b6a441ec93109045fc010c40812f00b74108053b76a7f9ac100fda86043f61d201204807e803b7280177d2b63ff631ec97419046f4b80b861f72568106bc654f18ac184a953a0429bb6a54a414b036e0019731380c00618c2a41978060e148923fe067e0dc4006180347942c123069fc2e1d4a0113c3f51b543a3f6001861071bcda4edca6272ac4f113ba95c62b06a1718ac13280b852180655318ac116300183a06de01836501aee0a106df81a2e06eb81ba007a067a1806aa15583c0c3ac7e4061e01abc3d8806 0x176d437210a0429c842010ba743805bc0006195aac1b73073b818f972b5f5069cd0d4c894d1cb43dcca4006ee01c74063e018646aa06dc90edca97d01caa06ce8d57606e8bfb1882412a7563062dd5cc18b906cd4fc1fd419f106b84fa41aa96ff3eb3efb4d853a041bb006de81b783ec3625b63686aa6745330ed0b4530357c09b7dca5a0694f18ac1b4da53a0431725295eb52b4af13cd85e62b040063901c350709c48402e99581432276436da5e62b051ec00c1bb200fec9504182327d539062b49d9f84006eb09f01ab63be1230b606e981b7006da9a7e03ae244063b018385745383e506ca81c7e6a067e32333e3e006cb81b66a93e62b04cdd4ce1f2a56810e10065e50629c4801c2d5df841bb81ec0b306d9c1b6d06e8c1bff069ec1ab31ac0be381b271da9418e515db4193167d0e00b874080438001d50081067cdcbc03aa5941401a6a0018b72e216d061dc5b0006e903ec1c2849ef01bb31e70ae06d881bf806aa01bfa06988c8c1aae4069c2e4906c882e98860100a96250418be57632a0b875180402e1d50110192806cc818300b973800a9321043721d6015fa063f006736752f80b61a60638c00f307080a7b406eac6fc1be20a606ce81b7626c06a981cbe072f06a0197e1aa071b86ac1afe1bcc93ea2b04cb772bf9ac193ca62a04029884c12effea21090773fa9a81)) (cond (Nat.blt j 20) 0x41c633713ea133001bee07298d2be57a063b8192e06db11f81a2817a42706aa93ed5b56d8187a067a81aac36d365081bac07495d99da81aa832c06ca8ce95c4cd81838061886941c6206c80fa4bf84c84ac1ec4b51d95ac006fb4192d06dacaf55e4dfdbad6d4d90c061e41cbf06dbdabd098182b0689c1aa94fa06aacdb01af73ff735365421074cc1baf2ae4230a86ab2b156a47521a8dc941b792b236d071fc186136f060b8dca7a04288629391594ab0507299b91b891dd1ceebfb5e812e4d75e62b041ba2b4d753a051d402ad060f14e11951991bc5e40070f41c3b0763644726bf001be6068801872072e01b6806bc0fe0182433e2a72aa6a806499cb81d2c0a106d90ad95c8de16b8cf4536e0671a7754962b042070e41ae93626bb3653607a5001be40cdb018706a606491cb01d2a07f0608819fe06bb8fd952a58a811a216b00192206d816a8272a2c1bbc339001be1061b5acc1b7b073d819217335fd066f41bad3fa5a9581a7f36006accee01b7f066b5ce4eecbfc3070d41af33bc2f11251372f506ab41a7b00feca504ca4ca0bd4af5cd15a0cc03f43f83fcbe4006efc1ab13b63f8063fc1b7d7373b93bb06da41a7d33e2fd5fb501be34c18352af56b062fc1a7b4ec53e7fd061ac19bb067e41afd26a17d2a83be47143253026b26f168472d87e65b04606eb2cf61ca81 (cond (Nat.blt j 21) 0x106acadd328ec100a620306486882c1060edfac3f4067416f0b10b87418045bc2c401d50481068a818327be7fa06fd01aac0e0762d96ea2b06d3658e81001c330600a806bc4ec95c0eeca9d2ed5c989dfdc4bbfb298a4106bf8006bbce074f83087540804ee0183a5fe068f000a4065b45881c290679419ff068841a230709c1b21665637066f403b26101521204edeb258a986c1ed96219041afa06ad2df65928150029840c1162060c03b21d2010b743080419b800193907085406be41833060c42dd4c2010b95408047b019e7001c2406ff819f2067d019f6067e01bf206fe01b60071e01b28072a01c7a174441e41ae23a306d881d3377c77a0b92108045c4ff92e85c988cadcd3ab0b87308058a9dd12a04e93d41d4842014ed53f3f936cf6a4a81201aee4e5a92c61b072a5486410da974806cf654a8136bd9ec65a0401d0c081201820001c6d06cac1bf332906ddc19e75f5dca62190419f276616416d2ee28da0cadd001bf706f841bf10679419e906f941be906fac1b3b101ab537606cd57ad7949f1cbc1a6f52c21480588037260814bb4e906b914d019f0b3d972a047001bf4072b01a4b901ab052106ac8dcc1b32330068b819f0064d018325b25a057342d1a006f8129018f4fec6109052181bed06f85daddbecf25ca8137a5755e672a06198032984c108721080469e5ca986c1 0x40258c941075e41c29071c43f01bb16e37f97793f707184307194598416344031884c1001a773f456a56b0019b6072b55dc3e41b7606eb858c580e9c3b9d0d2f868b657b0ac143010a0019b15ea2aa0a8009532506d3654e810019af06f0748c1cf51ef073cc3d01ba91b20fe06cd46b418610779d206d6bb060dca9629046a905200680690618868c1d70770070e0b0729d5c440b753180418a120506a13cd96ec2b048180066b41b63060fc6801d6d073a419a71a706cc4183d1ae073bc2a03c01b6d06e949885e8a476ca95329058061f82e4c4201da6ec2b07fb0842410b43108044d6a4f086c1005d4556006ca00372a0817f5278006954c21b04ff81b25a96dc2b040065fc19a17c6883b81ce306c945f41831750076dc1d50860106dc81ec1b6018eac8db2a550a412343fa1bc068bc032550c116d070c01c2e00c8547054dc5b4192d00dca80040065e4197b0e8645f01cbd06bfc5dc182b5caca9210905fe81936074c4b805d01d41b3a060b0186a16d12c06f89cf0a070b01d0c420122e068df2a50ca41061a81a280fed65806df6a52810b95318050fbb58c4241a95d63b040071801af6060881b42d41b3243706da81c6d06cb81b2c17506b065f02854cc90c4070908fc1a3400b7544045cc0070f8197006b06cc10d4dec8988945c9af9fa019bc01cc4182100a632105da019ba))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41c6c13f06ef01bf422143a36e1611c1ca82ed0c1ad4806d6a54842412b01e70019fa067dc3b97067a11e9b9365798ac193ca52a0548299484241147f41afd001c6207891e7b6071f81df906df90b0183606ae01ab23f41fc6e02213f806bf082221000738c1bff0f03b306e851881bed6ff6b772b3687796c917b06bec5aa5d718ac1071b81b7c067895a91897b5af9881486982c15ebb4d973a052be5f294a81071f509e10e5cac184ca52a047e80781ca60ac06fe01d300e906de901421d50a015f80f87548051881b745e56746a833f066f01b325e4a97d65b055fc0074b02a1a301d3c074b88a01bbc070d81df849eb94fc1ca215690306cc2a37196816a706aa54e41c7b7ab001dbe0679438cea01d2a0a660a0d6881901c34077d8b7f4075f507a8071c01deb06dc07e41bf2074e81d2c22600c6525047e95e8ae87ed5ed4dc67a9071e40581c32077d0e7a6071b81826071f82901d280e112906e993cfb6a5824100fec65043f019b24aa1650ba9538058b85f06bc9e00071e81d3c074984fc1d240bd069f818283ff4ab0f74a8a9dc65a054981b27a7dc94a047d80076d41c2b077b40190c9c17ea075cc6071d81be812106da81b7e072d55fc343477e141c6606081e801de1071c01b66069f818241ef3f5b7d954a041a02c47c03d40066ed9e2e36a5e8106bbd5b80070981de8 0x1063a48a50e00074b81bfc509841a6a070e15810b81be413b074ec4e5885d068b098c6c468c1bfa16f076881c32070a00372d4810f242b06aadbddeac1b860729c1823060943e92a02e1502014a90f83351b6060da5ce886c106e8551cc4281631a20b04006ad0183406dfb72884241963a20b0658e886c1417630a0551d8c6810b54108040074844b81d2e12c5f406fb41bef405d81bf34f8070ac1b7f962a20b0658a8c2c14ef0b7621804187a06dd3fb28c241072eeddb28ec10e9072b81828001db3128074a04997b85c01be713c0769c1be9064dca075bc1bff070956ac1ce5071e41877078ec1cf5072e41d4bf83a01ded7f17f300ed965041c7c47523366e93ca72a0418b910c9d8b8ca1a074e1b8c1a09b52ac68765f98ac106cc01c74721a60b0401230748c4857a41be416b07080580037188416b500dca25055973ca2b040068841d66070901d680ff06ec01be40e2074072f01c70078c818381a4071c97073fc1be006ef089c1a707741bf188424106da403f299416beb7dc65a051dc2c42dd50a01061801ba81ec437281862226225001ced077d43e81cfa0f85e022200dca90041bba071a81e2c0610096425041941bbd4e2251cdef41ca5078801ba508183f7bf434072bc2b41abf06ae47fdb9c68cf801839001c68078a8191ef01ca4060f03dc1cf70f55bd1ff06ee01dbc) (cond (Nat.blt j 25) 0x10f400dc9d52486c106ac13940076ec1c6b0760699451e8508e0a077ac1dbd2b71bc071c41ea906ffc018841411ff063881e38060f0183e074901ce85ed4e14e3064981ba2ca97329059802988e8206ef46bdcddc958e00171436071b88808e088c3c819a4630001d63181c81db70719c1de7076e4acc5c10cc1c214e2071b41ba106abc19f97313e8062fc1cf5076804068fc1d3d074849a01cb14e0078d4183963e073957a834be23836c0736b71ffa85d62b048858b819a2001a74075841a7307006ffd3801aad062f41d3b06dfc5b8f981a3d072bd8f15edcbc19f7073cc1ae543100fdc63043432076d86c41db4b8dca5a04dddfa5fad6f54e8da08c81bc0074f81b41dea1b306ff12f41c2c070a8197a0dcc84b419e6271060a0192e329d681001a2c06b068e85a41d692711bf070a81e3e076c01c601bd06226f069e0906fc818fe07a901d908601144961d328ec187ca64a041ab7063965928cac1072c00074dc1a27076ac1c3b066101c25749a81a7306fd52d81c312c01d9048112e329928136c06385ecc1ab3001d2e062c01af806d989064f80074cc1c21649981a6f1b2062068c45801d602681b6076dc1da92a32fc0769c1c37071941c2d1c1be9063d53141ab17b17af073946301cf10be072b41829062bc19370dc854804183c0b85318041ba785ca63a048006c4187f (cond (Nat.blt j 26) 0x13e107c801d760054214054e04068bdea6ebfb668106f89c9615318ac13a300784ffc8a41cbe156f018daf5de3fb188641001db014c073b8197606cf82c019721bf227072f01ea2071881b36fec632905e8c300d985204fedf06eb81b32774065b94c44ec00799c1dad0feb858048073a8196e0097637041971079f41b3177f6a0ed97329040365d4810fed758041b360a8064b81c3a1241ff072d01bb0077135071804d2d35d8e813b2d76ec2b04006af46d1a077dd1e47f01c63071e41cb1079841bad06dac1a7f069f4187d07bbc1da107594fc59e8fccf0087542044e5f9215258ac1854932b050941eaf070e89065a2152486c1548621a05c932a18ca4100c921305ed2d3618e811290fed8780761bb0ac100d90a91eb01a6400d963505bf41cf3ed9320904a8c0075e41aad1ee078cc186f0688c1c351a6069c4f8c1b3d074dc1d3d075ccc077a51ad6dda981c730728c1a77069d4d88eaae3b25e811f8064c00258c9c1cba9329041c2c060ea1d2a4ec1060ec1d2713f0dca85804036a148106fd41ae10fed85804def63b25e81b5d874a053c41bf2a1cca415230078c1c68077c81de407788af81c7207d069b0cdd1068f01e3707398c1ee1ef6c8073b07b449c64e9069901864661273274074801a20068993ad8e8192626f27527706d0b9410805f9ed76a5281d93ec2b06a53086c1 0x41b7567543d001b2806c8819b6071d07fc2941e624e4473267072b81cfc320076210804bbc1b6b43b43d673071073140194c441748631a045ccacc1b7d415320a040066bc1c7d065c4ac05dcac41c5d2188681015cced02e2ebb26281072801b3c3f3001de906bf41cf37bb6bc23e1d59019ad3f865ea44a81b7506100b85440402e10c8107295ed41d211f407a078dd2e58941ca36f4079e418257b756f6b30b40669c39769fb1ac1009732304fc81c179018ad071ec0369d4813ed6c1b32752905b9af01968001de1587c01c7f741ea1074b41cff07b9cc241eb3201ba706aec1da142d3ac081b67180077881af606ac81de055c07a801c7e1ef073f81d2c07b98b20706ae90b0eac1eff07ca82a01d41e324b46206ef075d01a7c062981bc1b6ea770ec185a964a041976063d02e144201070fc19e7001dbe06bc9eb81c7c7ac101eae1eb071078b92c17f08cc1c7a6eb072e01ce8071800258c8c1341a018a306906a06b1a706c7a106e53e0bc06f571001eac1e9231071e81cb60739909c1b2e069e01aa0064e01d6e075e81c3e06d80c7ae7aa346981ade801b54f42ec1b3e570001aed4f806e1e8071dc1d69062c418a9639badc95a06eb66168106195eac1b3d001aec1e5076d8b48bc41df1068881cf406b5f6071d01ce2065e019741c18ae0629908c1bb606ca81b3a065d81934))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x14726af52100b8534041dad2326fa079cc1801e774f94e74b66ff5fa53a5f70689c00645a1067a8206ea81ef67c8cc2e41e764f8072901b74068993994e5bf800635a0067a41bb145e2320b8079d53dc1ce10738c1cf77f3241f210778c1bf706eec4dccec02dd4d81076b8306ed0246e6a6061896b048819a0072881c3606dc81a24067993914dc6bdbf01cb4001bf506dd41839065fd6ac007381fc08bc2d41e724f4277072f81d6007c995c87ed0850ddccc19e4060e21f7196814a246b0a46b86a8065dc1f2e072dc1bc1def068bf63b19681ca8521906cf614a81001cef0c1eff0778402dd0c8106fb86f84b804dfb5bb89c19576066fc1d2542a06b7bb429072e5fa42b88a01cb71818ef063a5dc47a19f519441f01760658c1df51a50968c19bb063cc1b7d3ec57c76a7bf3a4001b29065881df4072d889d1918074d01d24063b018303ef076d1d88183467d2ef7722653a3d85ec2b040077d900748831e57ea6eb072d089418ec67a4627790feba48041b6926c555c819bb426067078f41cb57e5074c42a9d94717c34684182d065e4006cb088c2a41e664e8391dc9ad4571066e81d20425066078f1fa1ba41cb47e400b8542041d2f072c41ce7077cc5bdddc18257ff32b0feba5804a060a01dd5d42072a83071c81b66067d90f8ae11819d81d01d86200220072bc1ded0779c1ba3 (cond (Nat.blt j 29) 0x1068841be107cb41dff7354fd078841931077ec1e7c1ac06cf44c81d77073e41cfb0759c1ab56650d29db91afd4d8187b62a604b5700b873005cd81a60075e17911e9de9385017d0261718ec1144a94570068f8006db41dd6d019fd541bbd07ca41ea5075cc3b19dcab81d6307dc87079b86c985329050b84a02e14c201442881aaf0c1e21068ec8b06f15b419f90698c78478a60f086c163e001b6906d981e3507306e073c5d891071ec3061ac1ba7066c5ee01aa92caa81e741a406cd43a19cd6c019f906ee41f25079a81d6f00c9855050a81fc1d70772071e01ea0075c81cac624065892fdb99a9cfb81a3a078889941cbe2603000715ae067dcf06edc1f23079fc2e150a0106b0e523f073b91f10b88f5ae5c954ac488b0c18706b46e9064982077f158819a8072a9ba81e26379073b15e80226621067cc1a351eb0038c1b96ac19f4301bb407c801cec23d47a6b752900b8532043fc8e9c890aca901e6e17e06cbc1e7b068073b41d3900b875004fdcb2419aa075a96d9db12cc356153e2235fe1b3067c1e068c86e11b06e65cf086c116e001e2c073a88e41ce84763f51c19a85b44b15ab071a8a848079ac5ec1b2c2376ff075a1da8506a06500ba846041e770be075a41a31068ac1cb50728d7eea1f18ac14b56bc3e4077e08ec8da5cb186c1002ec19968c19ec101bac07be01ce4235 0x1078fc1e6f078941d3562d00b7434042a508601d94e62b051dadf650e813bf001ba807bf01e7606ea84a5ad1ddc3842ea0c2010ba831804a841ee4566523074c97cceb85c63b041e2b4ab33eb85c62b041f7f20b9c1f68b8dc65a041eb01e006dc418fd0b954280418f6075e81dae062b9e858f41cb00672f1077f13d5e945078c80210c48100843020419ea069d01daa073e1eb02074a10a1de58f5de00078ec9f89e4194007bc81b7e22a07de41dea00c7623041b6b106a81db50769d4c5d82c106798207990006ded7edd91a8d09868c7a87d00076d94d5e981e261a9009d03e81eb75392bc075c42957881a2b06307a981beb1b607cdc1b673c1e61078ac1e2907894193b73f527281cbf19ce846ee6e956033b6340729c184cf01df3077b5d8aa0f18ac1076d2d36a0e817a31a677a476001e64075b8c07888366c0601c1cbc0a25bf068a01be827107481dc52baea318ec176c077ac006dd81e62781e7f281e3c073f9dbc3d5a802816f41a2606f9aea718ec1077949b81d6b077fd1911944072e403258841076f9ed01f3007889ce01b62075e81ca206ae01868985d62b042a8cd1ee1ce81ab3738001e3e06dc83c41f16e41a22681be207cb8607881cd81e7b06d804cd9f01cfa76b09cc42a41bae06199eddce01ab27e100ac85078dd90789c1f6a064dc79c9a83c01ead52f07b5b8)) (cond (Nat.blt j 31) 0x1079a81c3c001beb07adc4075d41c418e363606eac5a9bd41da97393bb0fba87804021d5041069a44804e81837069e40081b859c1d72079f01d2406288190cd41ca6063c81e78736066a0007acc1be5075c4b801b53ac18bf166328632076941fa907e8c184193f063079acabd7c01ef222206eccb072fc1d2b066b41821069d41abd06acc8f4a2437350669c28cab09c48a7b654ca41001eb1075bc1aee365d68107e8058caf58bc1dba063b8cc41bfc535975c63b043317620a042888e47bc0063adefdeb421cc420106ac007e906fb41de74b4001bbe075a0adc1913884f5ba0677d0f51cad52801823079b1e88006ef41ea92fe0759c18c1f7f641ee81f807595ed84f1b9c1a41e2d07de4ad93854941fb60789ce67c079ec1e2f63bb8dc93a040324c8c1066ac600eda95043fb65e017780f077100dc97204abd1e9ff6a1370ec107994006ed81ea206ed01d3e7af1356e007de8807580abdc4ba064b9307ebc7675079d01d3c298850078e8db41e28b8d953a04bd81f77441ee01f0077fd8cc1ba107dc4a1bbb8d943a05ae82062f9ec8c841e2c072f9495deded41dee6757be00ab01d7100ba87205c8002e1cd81065c44079851ecf94006ec01e7c06eb81fa9077e8bc41d3a581f72301ebb1eb2a94b4064a0d074e1ea44bdae81f74ba9c64b041f6b075b5df039866fd732065bc19f1 (cond (Nat.blt j 32) 0x4ed5abc187f420001881c333eb1c19ad75bf1cecfd0007c8018c1841c32070bc1959fc1ff0067881e3607fd8036e1441537b8dc75a042b02b819aa066b81eb6074d01cf6070e018b60af078e828680a0e42b4fa41c26b8ca65a041b2d077adf88c37e064cc507bdc1ee107af419f1066e41e2956777f064ec1f716f80ba972804fbd781cd92f585c18f6161f714a810ed874804069e070ad3d42826073941a29629063cfb63d96c10ed8438054c83076c58fe13714a8149cc1fc8fa4192e2667ae07da998006960738418ef07ba41ee5069ac1a350ed8738041e3487dc54a054f598ddd49bc193107d9c007de135c1fff00c7603041e2d064b55d819a7268061d08c01e7d063a5de4182600dba84050ec1f64201cbc068815ed6f418ea5737a8badc54a054a8e639a8dc54a05e8002e109010eda828052982e08420182a961a04006fe0e975c60b041ee207aa8861d4281f65210905487182c17bd0ba82180418be567a8dc52a07b6bf26c10eda848040141af200406bd400c1af800207ae4007af01bed075e81d7863b7e92e907606ec0506cc018f45260c1d20070b820748818f2060fded41a384e507ad81d727b7067d9ee0007aec1bea075e58e81d41baf1018f30a85418041d762e7524062a01a82e01a3c07ad01d6e0608ae1770ac17b5001eb807216b075d98dc60818f633906db818a6 0x50f58b81dfe52452873b7ef4f9068f96cc1be20a70eda838043b695201064da9771ca81075ec40029829c2a4283407ca01a387e647b07cf81941fb8079a01a3a6bf7eb45bb10d41a3c6e1281e3207ec81da0072b01ba6060fd5b50e4ff06421771ca81101d79071f5c87182c1a97c62b041ebd00192c0c1e280029018e36c18f343326f0028c985da62a049b7b6bf1ac1001f42808a9ad81d6f071cc1b6b06c8c1a65060d95910c1887282c185ca62a07e988424100fa9650418ef062ee17718a810ed85480400760718c1e4282407ea01e38068a888c1ef8067d01e68068a11ac1f2e54282a068994e41eee101e22071b01b64875ca2b0614f28ac146a222074d89b818ea430264001cc1c600718c1d81c828210688c1eeb07e941e350689c8801ef5067c41e65068951a01f2b48506c76b0c1d67071acc52442442f0fb2a14f8953c60b040070f81f2906a07ffc1ef3067bc1e6307bb4282553e261065bd0b76ff2a28106a806001c81fa107ff41ef1067b41e61068841f270a08c30758c8fc4b5424bfca96090443bf069f818a942a001c01f7f0a0841fe97f0401ffb07bbc19ff07c9428755ef4ec101c6500c6205044a81ef447f2a58a4114006a06c06d0a1c8192207fe01eec067f10fc1b7000eca80041f7b0679c1e3b07c861d718ac118dedfca8a0403b6a181ca9f65b07fb6a5a41)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x10a1ed00711cbbc69510ac275069e43078ec1b6733f06ea41b6f076e41e734b16210678c3903b6a1e01003a05075dc1f2106bedacc183b0ad6ed84dc62a041ff62b206977d076d8bd037299601079a50e419a13698a81003843901cb1075ac1979076d41cb9064dc28ac07bf41af76af0684bc060dc2a613298a816e80a906eb81ff20ba079b1de5ee11c400a0d42f8388286d068fd6d028b4078ddb945ed7a01d61579075a419770a1cc1e71066dc363208182d6ad06bc41af96ed07ae5c95bb01aef4be063dd88080a40a717d0a8076cc2e400bd0e117a5e7075801e70a7b854a0419b50a1ac1ea7068dc28710a2a01e31072d41b3d0a431080429d0c601074a43721069ac5e429d4c60107f06df03077c800b80bc5e2074ec1af3075841df54b006dec1cbb267edfc98a0617718e81061002d42dc2e41d428640a1a81f6e07cd81f34068c01ea207a80b07e941be8063f96f81fe8076e01ce606fb819aa062e81a620b36fc061b4f06890186fbadc75a051a18e5fc55f01e2914407ab66371d681061bc3b6612012a11800b30b50789a97658a812c1a65141961a5dc62a043b66160127ded9fc6b0400b0076841ca5281a794fc001c7e0ab0ad0af0a0e81f2e068f81f2c07d901ac02ea15817eb181fbb5e5068dc19a706184187b06de5f9dbc50e98a402e1cd01076a01cb607bb81863571 (cond (Nat.blt j 35) 0x5ce819af06fac1ea9073d41df10a2ac28b107bdc3a818a0003ec3fc2ec28aa0a2c019c6e18941d7e2af301faa2a706f901ef6762198901efa07ab81afaa3b852a05f0a3981de70096215041cf20631b80a40bf06ab029d0c20106ef41be506ec614b706c1078f000f60f70f9073a43e81da9076846cd8801d792a4ec8f65b041fa8081ea20a2a8183b118c019f2061ac1b2a0a3841de2073b83ccbf91003e01da906f8c1b314eb06ca43b21ce01003d8282507e946bc1d7d0a29c28a94be06ca4cb41b277ac721061a02bd6d82b42f42f81ae187dc64a041cea003c43c01ce50f41ad5fa075cc9f8287f069c579935f95fb0a18c300c875405cd95dc1b2a075d81e2c06ae01cfc06eb81ce666e6e1079f018a6073d8fa000ef0ee5f8075c418340a1f41a6f5e40a3901e676f527c5a90a28c908f206b400ee0f107fb81ff00a1f01a6e5e30a38c1e666f4075e019300c207ca81b246bc2bc0754e9061913ccf6f60a806ef02820079e9e9c2a800ed0f007fbc192f00fa967041d7e0a38c287a0a2801e60078901b6c08d901d3a4e1060b138819e85af06ee82981e780a2003b81f2306eb7e98c42412782796a1ca85329041bb70a3079d41fc00a1d81a685bd0a2f41e606ee0a1f01c840ad481e3c078801a7a27606da01baa360003981cb90ea5f0075a4182c0a1d41a675bc0a2f01e3f6ed5a1 0x11c293407cfc1b3f07fbc1eb776619d3718a81068e06c81b78065fc28ae067d01ebcba7dc6b0461c1f3707de4036e19810a2a93461ed7fa6b05ee0388286d351070a41ee7004ec4f0287e13d139074a828e85c1f2806ad81fba0a4bc1f3a0a4941b3a07fa81eb20779019f206ca01eee068d06b81b74065ec19f007ae04a8187406ab81fa406cf01f3eb7dc54a05d80371d5201ec7f65b041b6d56307cc41f730a3ac1e2b066b42f91c952109044c1d3714a81a4dc52a046070881ee0062dc3063e818fc40a43906381d2a54a8100287607ba04c44d46981b6c07cb028fd076f0db1cfc286400dba91054c19e99c83b690e0112d004b81de197ca65a05d3298a8152c0ec743805ce400a1bc4b828f606d85f905fc1b6507c941db53650e74300ed7438069d318ac1edfca7a040073dc4a84981968066f41ea553307c8428f27ff061b657298a8132306fd2eb725e8107ac4186e4b66af7be0a0dc007f8849448c49c28b206a91d8438c900db873041dff074b419b5066bd9981a770709c1bf1077dc1cfb07db41eaf0a3b818f607cfc70a3841b3d069c41ab9007532704292607ee81fa0062ed1ec1a7c4b507bb01b9a98473d0da9758041aab0a0cc183d57b081ab562a070e41c03f81e800ff07be01865062ed8a0012007fc01f41ee107ce61525cac107b0a807a001fbb1200819a9076cc28f6)) (cond (Nat.blt j 37) 0x5ae001ad5a5006b53b80075f83b659601001d7c6e4001d7b062940075f03b619601001d7a6b0006955e801a506d001d73061ec0074c0c98007cdc1c40075c002e5d4010028f200986430400a3c17d400a3c418e90029603ad00293f7fc001d26321001d6500654110400a4ec0190c4c1001d6153f001d200076402040074fc0194c041001d60171381d660a4881ac1f22069a019af068901eec6230828be4818b72450a3f01e3a5396a8066885acd001d3f170101ab106a07c841a7307db428fb065a8196106fb41c2b07b841e3906ea41c2307ff41c39078841eb183ba52a041ef8a52dc1b054d9a941af71680e4001d360a3805b4a0758828f806707ce01ae607fa81dfc07ab0293f07bf81abe07ed0f0a2e01a6407da828fe0a48018b807e981b6c06da81ba006e901f6e07fe82a0c820107d8c19aab7dc64a041ee03360ed06ae828b876f0a1a3b5ff1ac1078e41ee507bcc294b063a92f418b0a7dc65a043751add3698a817e20e80a1dc1eeb7fe3750059ddc5d0e98ac14250eda748044fc00a29458059028ef781f2f06af41fe1077ac19f9077cc293607bd41a3b07d846d4292c06cbc1b7b06d841f3b066881ff1067dc1eb907afc4c4187b2293718a8109db4f53f07bb13070b80074ac58058428a31620a3b5c07cb41abb07efc1de9067dc1b2d07bcc1ab307ea4292a06d841f63 (cond (Nat.blt j 38) 0x4032e144106ca81b360a2c05843c01b890a0e0282a071a81eb607ad02a2007db01f2006fe01cee072c01ac2a10c201728430a0419f207ee802a1910106cbc02a1d101531720b041e310a5f41fa9070cc4ad48dc06706edc2e94c6011a3a5dc63a0400bf0a6d84941fe406e80287e07ef01b2207fd81ba406ef8294307ed01d41c418c1cb007191d4f28ac10729c19e5067ac1ce90029b406ef048c1fba06c801a670a5d83981901abc07e903a8196f0bd07fd01ba20a6e819a90b90729819ea101f3e073a019e475a963a069d718ec11c6e8f1400a6c44801ff106dfc2d81ca30679c20e30610a6dc1fb706bf41a6406ae41fa16b80b70ba1c1e93957b418b207394f0678441800e20600a6d83fc1fb606bf01a6306ae01fa06b70b60a5c8398196b0bd0b90a6c01fa80e100eda74041a350ed7548076a58824175dc63a041ce0066f002201fa007ffb6be62c1007f46d001fc162007ec1a3a007d9bfc01f90ef007e3b7f25e81007d85d801f5165007d02ac01f113c007c1af401f1072f001f0073c401ef074b001ee074bc01edfed86390401ebfed76390401e9076f001e8feda9290401e6076ec01e5feda6290401e3fed96290401e1fed76290401bf077d801befed93290401bb2e7006ec1e6c006e81e7f006e7fb648641006dc1ea6006d81ebf006d41ee4006d01ef5001d7d066d801ae 0x106d8c28232bd622141c211b54e706dcd8c7282c15150a0802ec2f4296e07807fe81d819b31f8a85dc2b0614f70ac13fa074b98d838c1b680701a70196cca41b3f0a28c39c8c19841cc1f8296b07fdd21b006f942835075066ac1b6772e221072018241c200a3b028ea0a3a01bfc06fa01be606f90398283c0a0e0283406bd84b818b0090e81b3e32862607422f1f6066a82941b6672d07fd88801c4006f9c283b06fec806ffc29e106ff47078ac1ba9072a4296907e0b3b7dca6a041e320d8e52dc1fee0a762587da65a0588c8b01e7f06f013141bfc066bc1bf80bd06d881a7a06a066983ae9d201124baed98a041b340a50117754ec061f01b3d07fdd3acac41bf507bcc28e50100e30a0f0407df81cea071f060af0a3e828e007fb81fb606ef18b029d886010a0ac1bed125065f402e9d5810029bb0b30b20a0e41bbf073f440609cff0307cbc1e6f0709c1e61072fc2c41e870688c6901bf307fac2a41bb907995d53086c10a0a0187913e0680a5c018819a3067d08f01c00071ddc9028f507ec4030a073e828640a7f81bee0a0d829b806ef028740a99d8c7082c1fc63109041fae0a90a4e8406ed8282806b9938827215f23f7001e6906ff41843b61d6010028b70d84308041c7000d8744041bf900206b9000c1a400829be0029bf06ddc1b7506ec4282712e07ffc1fed07f941bad))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x107af02d049429fa0ef243c41be20ed75180545d8c281073b11981bbc101ba02af0a85108041bb385b641a041ce6001dc1ef10a7630804d07ba81c700e10a0c99a43f42a83f80258c84100c6323043a4282400ba8520473ec0709c1c296390eda758050f69d370ec10ba741804007eedec41ae0074fc1b350874108041ffecba762904f9819e674a931a069d770ec113a001a828b2641c30141cfa24306380361d520107a841c3d0a19c3a01bf57c1a3d0031c1ea8073e04997070b829f0070b16070a028f00828fa0a3d81c2a06fc83d02862071802882cc19b80a0901b7407a9029a422e07f079888f4a070f01cb80e2001c270a3bc2073dc4941f2907c9c90019819150a7b81c2a070b028fc0c1fea07d881cb20a4b829240bf07c9828226610ed07a081b7006da8cd01b720a0a81f86c4b908ec8811f81c28066ec28028740a0a05f06e85f81d3a07588417f0e60019418c1c211ee0a4b41f250a49428fb00c63050418ba069bc1ab506c8029e406ca8287407fc84e1ca419bd12912f13306aa01a68074e01d6000c6101044a438c0062060441c280a2a84801cf20d76218050c91202a6807c8c1f210c18b7069b01ab206bf41a6e06c9c283f07fbc1bed135068d419ba117604b02f838029710a107ff41c9d4f70ac1068b81d3263a0e706a901d04bc075f3829e70708c28a70a89c1b69 (cond (Nat.blt j 41) 0x10600731af062075002f4b06cc02a3f06e94286d1b3068e0193506dec28bd06ba81aec060841d81cb912a0a1ec29fb07ae41f336b21660f30eda65804598282e2e98f70ac1ba9dc2b041bb406ef03b06ac3b5d0ea4ac10a68c296b0a0fe12e98e8184ba53a06e9b70ac153a621a05d298868106a901a41dcedc00b50b3501b01f29072bc48028716a813c0e90a0941841884a81f2f0aa941cff0a90a5f428390a538d134963dc2b041caaa93dc2b044e01c69129062a74d93b04606ee01b782e7064c01c320a1f81b6e0c1936a5b874a04287b0eb76207ca41c6f0198419320a0b860a87318061cf70ac107bf829c39800ab0a0edd906841b6b78b071859cd8f8192f0a0ae9cf70ac10076312042e9cc601002a560fe06007bf42a7908807d075ac3180078e8b0e00a10029c2941b6d7a300c6203042a1d02010648c5919b41d63064a41bbd0a1bc2fdcd81efd0718c00a40a20c1cee0a5b028280740780a9d1b07be01c7e0ef0a1819dc4ac2e04b10443e41efe0a0d0283273b3fd17806d881c3a0eda858052070dd3669511b800a20a1641ef6071f03b4283e6751290b612a38f0f707bf01ee207a0ba1210fc07b075901cf4163341d8c42010875308064c7082c10a9c61d370ec1411a951d8c28108286b46007add4d44d91a01ceb06484eb01bb53f80a19c1eb90b7734001f01ef64c1ef0 0x10a4fc00f61b2464075a01de8075994c12070b01a6d0a2e84c800f5070841ee35af5b00759cf941bfb2ec12f002b41cf01610a2c9ba53070881c2007da85f44a818c1bf8081a282eb1e512e06fd8f89ee429be003d42b01f69073bc58028b16e817c129481c2126006206fc45e81bff07b842a7f0a1942842885a880829a707e9cf841a6a12f002ac1f7207a98021d0cc10a6ec4b4cfc287717e069a1f8aa1b70ac143f6e8465418320a0428f3a83dc2b05d2ea0e81002941f622c2a7806fe1b17306fc028b206fa01ce81390a2a9b845d44881bfa23906fa8907ae8283e0a3a028b006fd8029d51010a75418049881f6a079f829b40a5e84902870a4b853a045d218f70ac1a4b863a06e1b70ac13eb4350a7410804a84fa02b0007d0abe01d7a075d81fba3b20a1a84068ec3f848029a41612bb2a00a3d028a8853d92b041f631fb23937d1fd1a6077841da91fe165003881ec1f38072f84bc28a06b716b0f816c063142af61a007ee81d78075d01d2e074d82868009621304193906bb81b3413d0a68c1b7f0a98c1ba94028f30a1cc287106eef2ea486411b61a7073f01a3b26b1ad753a92b046c018871a206b941da5076f458469c00e00be0bf07707cd01cba12b0a1f1acc59c3d05a01b1ef01f3a301aeb57f060881b310a9801ba60a1c0286e4391b4068e4213f13a6c1da0074c81db01ab)) (cond (Nat.blt j 43) 0x10a789aec1ce0072f8293006fb83ae1d201ebfc98a043fadd2011019a56ee67e073d5d5298ac1065dc1dbc07580e8029a2088f98d858819ef2b6004ac2a696b32bc0a0ddbc01af6004b04a8182838297828b846a428e80a9a01f2652a0a79029c6ac1d6c070e0fe81c2e0f60a9b86b45ac5a86e9be028e2b7ed95a06a5770ac1954dc2b0419f2004a0498a0a5d018242bd1a50a3902a646ae5260a8e071be0acb41fe8075c81d6e0a2c0293206a844e41b2106aec7ce9ff19681d7fc65a047cc3e9d0e010fd74380419b11f00a99858819ed0a2e959001231210850a5bc6e45ec2a690a7ac29e90a79429e307f941d6d074cc292d0a4cc1a7d06efc1826065841c2f23f0a99428bf56d00488480456a1b95260a5b85e82a68073901c380abd029b4060941fe407f881fbc3ee075a0fc0313c0829e4075988f8bf41aa70a2f818727f52ee139004843fc6e03525070dd5a41ce30a6ccfb4213b1b6075a428e507f84dfd0a02b260aacc296d7fd0a2a53fc19370a8c49b44e40095a01ce20a6c82b25075886dd490292e0a3881d2e070d029be0628c28a8003f83fc2b05d00324c9c17fa0b5073e01f721690a2e9bc46944c9b0aaa01eea070a01c2a269245f45e01e4032480c146c1c2aaf075f423e907abc29af003e8545bc81c24841920b0428bd1357ea367a8dc64a0429aa641c20b041f7d (cond (Nat.blt j 44) 0x400c7fc0082b740019c7ed3082a2d0630a0941daf071a41bb6005912070a01f3e07ab02a3f0665ac073d029680a6c07e818605626ea066e471781a21f40a4d06074a029e60ad9c4074a81dae00754250419ae0a7cc1be5073bc5f029612fdb8da65a056005844fc2242ae10709c28ef2350630a6b4183d53f5a9066dc3e41bfd0aaf4293f1a1073b5a0a7c401600620a6b0183c53e0c5f8e070901f3a7d6a01cf00a591b9819b5b5da63a0429e10ad8828e706ce01d690a585cb070a8f01d7f060c9cac780013e13c182abe0709028ec23206ff018029aa060e94f0c070881f380a8e42a61069f5d5a6073b828f40a100eda8404dac1bf700da76104cc45f150adc029ee0a7b1b941cea073a01b220a4e99936a7f1ac106fdc1f232c19b1ebfda8a04f3001391371366c29a5060d54dc1bbd1c286b6168436a1d20106aa01a6a16d0a8dc1cba2270a9e829ae073d01d682e10a5a01bf42109029e607388293215fec19ae6f7073f81b21105dc4943b65d60142f06edfaff6628100ad41c2d063a40131070f01c34120173121004cc4c52555ec297f1e9060bc206fe45b429610a4b41d61072f429f10a7854c41ff3075f42a6306e905ad084ca00132130515e86d01cf6441ce20a5f8182e0a3806f41aa20aad01bf022640b9d4c06bc2a620a3b85a82a6e1bb3272ec6b80aac05c8b0ad9829e4 0x100308b1bb5400c1e3d00407629ec4010600b87120400c29fd0040a7d80101f6d005072f801511b15b30055c01019de9c00c19818f20020650619401ab0651ac0670600631ad06a06406106607de88c81cf81f30a5a8b0aa887c803b661011e51f4071a4361d460107d901f28fc921090428f300b8752048f429f022d0a5f81e30b7d864a047fff24c8241b76d93b05df82dd88201068a9ce01ce20789829701e006bd81fe2074e06f7f2a4ca4101c5956541a261a07dc08a08b45f42b22073907b47e48884076981da4078f81e280a7a85077e062e31c4a81b7d76a078a9db089c29e8200081f750156944d7486816602ab21ba22b0ac80788707db88985ec1ce21f722000c9321041da3076841e3b0789429e70ed8518041df475dc64a04afa1771928112406dddd901e247662210a78a5d30cac100f49417a1b4062f801d50501072945077f42e1c42010ed87180401d44081072e11981e341f600d28e4c5d8f0ac071fc29391b1222062e41ca10a4eddb46bc8802af53bf1ec072eee1b70ec1a86dc3b042e19060176b932ca0b047c0292f76876da93a041d241a62bd0041f30041ff0040ada00181ef80070ae8401c29b8007077f401829e80050a7a40102a2c))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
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
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
