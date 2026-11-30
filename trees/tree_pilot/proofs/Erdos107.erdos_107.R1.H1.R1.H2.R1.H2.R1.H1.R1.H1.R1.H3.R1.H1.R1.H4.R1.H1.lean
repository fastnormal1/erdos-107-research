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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,false)],[(1110,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100edb840400a900da9820400a700da9800400a500ca9840400a300ca9820400a100ca98004007f00ba98404006900ba97604006700ba9730400e800c98750400e600c98710400e400a987104006a00edc650400e500fc9650400e300ec9650400e100dc9610400e20bf00cb9620400e00bd00cb9600400bb00ca9670400b900ca9620400b700ca9600400b800ba9660400b600ba9630400c0372194100d0af00c98610400c0371d94100b0ab00c9761040242b002e5d941001c80361d941001c002a1d941001b81f80261d941001b01f00261d8c100000017c100edc5304007c00c965504007a00c96530400a30097650040000003f0402a61081001b80261d1c1001b00261d141001bc03259141001b4032590c1001b802e5910100700a764004006f009654004006d008654004006b06e007654404006906c00765420407c03258cc10018002e58d8101e00b963404010021d8dc100000003c100876350407c01d94d0100a00c54350402003150cc100600b54310401002550d410000002fc10085435040000001f040261c9c100400c962504000000af04032588c10000001bc100b96240401c01d9490100000033c10065426040000002f0401d9448101000c32100403801cc850100c007321204028014c8481008005321004018010c84810040043210040000007f0400c84081 0x1007d42e1d5201007cc2a1d5201008e42e99520100817300cb6570401c500c98510401c300c9751040186b80146bc010694026195c10021ae008b089c2e595201008a83a195201008a036195201008982e195201008902a1952010088889435d952010088088c2dd95201007f888429d95201003d83fb6ce01003d03b6e8e01003c83b6e0e0100394372e0e01003b83b6dce01005882e5d0e01007ac2e590e01003a03b6d4a010079c2e590a01007a87b41d950a01003883b6dc601007842e5906010079079c1d950601006f42e58c6010078c1d94c601005d01d90c601004b02e5c8601006d42e588601006ec1d948601005b01d908601007a02e4c8601007982a4c8601007902e0c8601007882dcc86010078029cc8601006f821cc8601006f0218c8601006e81d8c8601006e02d4c8601006d8214c8601006d01d4c8601006c8194c8601006c02d0c8601006b8290c8601006b0210c8601006a81d0c8601005bc2e590201005c85d41d950201005cc1d94c201004901d90c2010059c2e588201005b41d948201003f81d908201005a41d944201003e81d904201005d82cc84201005d028c84201005c820c84201005c01cc84201005b814c84201005b010c84201002c403fb704100e00fedb4040302b403b72d41002ac03b729c100800edba40401803b6e88100190032ea44100000023c1) (cond (Nat.blt j 3) 0x100883fb150241007f8babb7150241007f04f7f2550241007e84f72615024100b93b714c241004dff254c241004d7b254c241004e0cef2594c24100cd261d0c24100cdf2590c24100cb7f950c24100cafe950c24100ca44a72550c24100c9c4a66150c24100ac3fb70824100abbb728824100ca7f258824100aabb7148241003f7f2548241003efb2548241003ef26148241003f0bff25948241004f03d725508241004e83d661508241009f3b70c824100bca61cc824100bd7258c8241009dbfb704241009d3b7284241009cbb7144241003a8bb725944241004c038f2550424100ba7258c4241002ff254c4241002fe614c424100aef150c424100993b7084241008872e48424100af725884241002b72d484241002c725484241003dbd5084241003d395084241003cb15084241003c295084241006c43fb6ea01006bc3fb6e201006b43b6ea20100680372ea201008cc3faa6201008c43f6a6201008bc3b6a6201008b4372a6201008ac3eea6201005fc3fb6de01005f43b6e9e01005ec3b6e1e01005e43fb6da01005dc3b6e9a01009d85d43b6e5a01005cc3b6e1a01005c43b6e1601005bc3fb6d201005b43b6e9201005ac3b6e1201007cc36a61201007c42ea61201005943b6dd2010058c3b6d9201005843b6d5201007f43add5201007ec3a9d5201007e42e9d5201007dc3a1d5201 0x10119b2e1d8a41011911d3261d8a4100febfb714a4100fe3b7294a41011bb261d4a41009a8fd3b7194a41009b3b6594a41009a91b7f2594a41009a11afb2594a410099b2a594a4100f9726194a4100fa3fb710a41010fb261d0a4101187f2590a41010ffb2590a4100eef26190a4100efbfb70ca4100ef3b728ca41010cb261cca4100ee3b718ca41010cff258ca41010c7b258ca4100eb72618ca4100fe10a261d8ca41008a10af2594ca4100eb3b710ca410108a61d0ca41010972590ca4100e866190ca4100fe7f950ca4100fdfb550ca4100fd7f150ca4100fcfb150ca4100fc47af2d50ca4100fbfa950ca4100fb72950ca4100fac7af2550ca4100fa47ae6150ca4100dcbfb72864100dc3b72a464100dbbfb71464100db3b729464100780dabb719464100788f97b2594641007832a59464100ef3261d064100d8bfb70c64100d83b714c641006e0eef2594c64100ec7b550c64100ebfb150c64100eb46be6150c64100cdbfb70864100cd3b728864100eab261c864100cc3b718864100eaff258864100c9f2618864100690e9f2594864100e8261d0864100e8f2590864100783f9508641006fbf150864100c83fb72824100bfbfb71424100bf3b7294241005c0bebb7194241005cbb6594241005c0dcff2594241005b8dc7b2594241005b36a594241005ab2a59424100ba726194241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1017953ee1b0c868100e92596886c1015f550e886c1015fa1ce546c1013fe18a546c1015ea1d2486c1013ee192486c100f80dd6152486c1015d21ce486c1013d618e486c1015c21e548681016bd5ba1e4c8681016b53be1a4c8681016ae124c8681016a4ec9524c86810169d8e4c868101694eb9520c8681015c90dd9468100d89596597282c100cee54b282c100cf9586597082c100fd8cce153082c1014f658f082c100cce54f082c100cc6547082c100df1507082c100fb0ca6153042c1014ad50f042c1014c658b042c100c9e54b042c1013e21da882c100ca2596882c100db9506882c1013fd50e842c1014821d2482c1013fa1e484281014b10dd94281014a8c5d94281014a085d94281013cd0c5482c100cf9054c8281013bd0d484281011e3fb729a41012fbfb61da41012f11d3b721da41012ebb6a1da41012e3f2a1da41012db2ea1da41012d1393b661da41012c938bf261da41012c1383b261da410119bfb72964100ad5193fb72164100ad518bfb71d64100ae7b6a5d64100ad10fbfb719641010f3b729964100ad3fb65964100ac92d7fb25964100ac12cd0dbb725964100abbb6a5964100ab3f2a5964100aabb2a59641011d929b261d8e4101293261d4e4100a810abb7194e4100a89297f2594e4100a8128fb2594e4100fff26194e41011eb261d0e4101083fb728a41 0x1008aed3724e8101392ddb28ec1012d9ae659728ec101aca61f18ec101ac261f14ec101aba61f10ec1012f29dae4ec101a9e152e4ec1012e29dad4ec101aba9ee58e8101ab21ee58e8101aaa92e58e8101aa212e58e8101a99d2e58e81019b21daa4ec1019de152a4ec1019e21d258ec1019999da1da54ec1019d21d254ec1017d619254ec1017e372bb0ac1011f2ddbb0ac1017d371b94ac1011ea9db70ac1018e21db70ac100fe6e5770ac10119a59770ac100fd6e4f70ac1018f550f70ac1006c6cf724a81010f998659728ac1018fe59328ac1018f658f28ac1018cd50f28ac1010d98e659724ac1018ca61f14ac1018d659314ac1011c90ae55314ac1018c658f14ac101086d4f14ac10109654f14ac1018ae59310ac1018a658f10ac10109189e5970cac1018965930cac10189a8ee58a81018920ee58a8100ff259694ac100fea5968cac1017da1d258ac1017d21ce58ac1017897ca1da54ac1017c21d254ac1015c619254ac1017b21ce54ac1015b618e54ac1017a21ce50ac10179a1d24cac1017d10dd94a8100dd6e57706c100f89796597286c10178e58b286c100ee654b286c1016fe58b146c100ed654b146c1016da61f086c100ed96e6597086c1016de593086c100fe8eb6553086c100fe0e9e153086c1016c658f086c100e9e54f086c10169550f086c100e8e54b086c1) (cond (Nat.blt j 7) 0x10b863f864d52b042a10c2010f86438043f6592014b201780037195414703764a06a50f04e00a87438046bc7f42a1c86016b52e800cc6ebf7268101db7b7ea628100cb6eb72628101da6eb6a628100ca6e3725e8100c9ea3725e81016fbb5ff1ac1016f3b5fe9ac1016f2dffb1a81016eadff71a8101ac6a3b6da8101abdde21fb6da8101dda1fb69a81016cadfb65a81016ca9fb65a81016badfb61a81016ba9fb61a81016aadfaa1a81016aae9f71ac101bf6a5f71ac101d9ae1f71ac101d92a1f71ac101d89dca61f71ac101d82e1f69ac101cfa1f729a81015eadf6a5a81015e2df6a1a8101ce2e1f29ac101db9cdaa1ee5ac101cd21eea5a810158371bf96c1013cf6e7f16c10158365bf16c1014faa5bf16c101b8bb73e96c1014eaa5be96c1014d1afb71bb56c101af372bb16c1014c1aeb71bb16c1014cb65bb16c1014c2a5bb16c1014a9ad371ba96c1014b365ba96c1014a9cb725ba96c1014a2a5b716c101ab3b73d52c101c9f25bd52c101aa372b952c101a9b71b952c101c8725b952c1009b6df725281009ae1f725281012a6e771528101c86a359528101bca61f152c101bd65b29528101bdaa2e5928101bd29ee5928101bca1ee5928101bd69ed9528101bce1e995281013d29db70ec101aca1db70ec1011cee5770ec1013b2ddb64ec1008bedf724e81008b61f724e81 0x565d7c8031509411cfdc3ee1d201b8fdc6a059d94a50b5b90aadd90ddfb14842415ba0b8721804687a952a0407220b87438051f11d21ea55281da9ec5b0403b906c7a137b06b7772cc5e728eecf85bb90f41b41b83f6a1e010a400da86705abafdc6a07b698ca410a52d8dc2e98c6010ba963804bda6ec5b055f0f985b92b81d0c420100ec018dde0dc8189db80372a14100fdca4056f03fb69a010feda8804f07cbafdc8a05ea58b490e50ba8738042ea1d2010ba871805090ef0590a81c9dbb53d16a15e84c29bf716816aca64dc2b042ea592010fa6438050c803a362e5f154eadae1cfd60703e54214ef6f417f984c63b054b9acdb965cf14ac126b0ba9738059a6a5f152c101c9cdf903a66b373c443f724e015a1516c5d84e0fba838043eea12010fba878044d02d0037195c14b53bb3f74e56eaba9c63b06a1318ec11335236a06baa83c52b04981bcc2a5d0e01974c52b0421d08601571421650b0448a4f190a8101be4dc03f7262013776a43f30fdc97805cd8cc003f721010fd86380403f7250156f00dcba205680cc97a8dd1a94fc9ad560a607e06cba8dc6b043fb662010fd9848043ee9ce010fba748043ea18e015fb74a863a0402a1cc8100a874204eb5a983edd0e013bc16013e0fc663420c98432906df6552816bd3e84b03f653e00ed95507b5484241a8fdc4a061bf71681))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x12692310b842180532dfe261314ac1a84c52b05a982f81a007e06e21244637a25a94797a85e30631a31af57363b0ee3ff77c7204eb4e91e7061f5c9857e26670ac32a5f552c1130a87d54b06a1f14ec118385d943882d038c2d5ec41902fc2e406be43377856f7c5fd39478c18796fe432650b05de5bed0f818b17670ff4747a35be2b4062a9ce5cd53f9e9d7d8ca15f98e19a0fd9fa8037261810ea066403fb26201c97e54b0449c1d2a1f152c11f687a964a043fb2a20143263e426183721ce012ed7aa0b7320807f94842411fbc93e52b0406b21a94e30f44f377c5eb46972a87ca54a061f299281a52c51b0590e94ac101ab5bac3bd0b9db55d1191dcd6b93b9ddd7995b94f9fd1fa1ef8fc06f88825d3146c10a3066087431805cc421d04201b8da97a050c5942c107d0064101076bfb26813fdb8d973a07b65842410fda838042e0c420183a961a04077e3f56a05f90ac5fb0ab0a80a77bd7b33fd3e33b706700ca87705ca419d888194fa803b6a5413bd0fd9838042b1a3ba282fd0d05a91c01c1d8c7b81c6ebfb268157d722734983c52b069cf14ac106f2b94a376c0aa0fd9738041eae9f552c1d97e54b07b65d0a410a74218057a003e907c7b13ab07b7a76dc5f73bf1216673f3724471734183f7152011a453a1cd00fba84065d314ec10b60ba97480403e46b50777ac3a60767a2 0x45a0480592ebf6628101cc440b36ab6bd793bd2dd1d5fe1ea9fc85ed8dd7f43f83fc480da4b84f9c18267b47ec0e800b7434049e01fc1f87c92643c52b05dc13e48ddea9a8c0060b418f472e0b06a813b6aa6ba46c06a1bc1be0f95801d90d817e80e87b85630e94c1d1a52553b07607815ad52a43c41de1ea58e814f62340fb873805e996cc2eeea7f96c10039139dfc18bccf5f908954ed5b5fd018a100dca650477fd074210804cfc1cc2e1cc201077078007430207b2944241597e08b190a946c17680018211fe5344e077b5ba061a00372dc8111306f529229766c64e52b04496df719281100232b7ca54a05d882dd08601121002d9ed8182f22dfca8749042d14a111b267c1f001fe1d8151a90e46751a76731264376a5100150c8413384fa4f64b60ad0a8441f82e994e01061ac07f56f6486983859c86919c048d0d01e1a89ac9fbdebdeaed3718e8128183b00ec955056b12c91e87c1081db418e9ea52109042ac2a9df98f294a812eaa87c52b0718f94ac16dedcafe5b059dc372a120146a84a963a0407e5064ad3060811d90a002e1d1010a000feca604707a66c070060f9ab9b8880dd8d8e82842ea54a011bf0a61a100f7fa4aa4a8eda652905bc85fee3f69a8106201f91b998fc3c908c19da844a149d1f519c69deb1cf818ba5e77702bd062cdd8853a732506499ef9df9de93) (cond (Nat.blt j 11) 0x5eec183966c5705a84ba061d6d3618e811f2d86ec5b04dfbfb14824100186523c1b972473653433a33667a1f41794601c18fe7a214010c400109bad2e5fe969c06bced932090418322ed00187f06184cd9c814c07c05d50f046f67ff56036e33215bc9d88183b2f21c1913e9c89cc90600372894106038916f44189a23f35f7b001ce93e88d86cc187d060fccd1bf94b87b85cd0e80254c9c16f37fc53d32f009632705bb9cf818372ee00c9325040324c8c1793d1bf1cb018a700dba91040372a5410dca878050303fb69e01648d84ed600fda9505e99d2194e815781d2a8432e1b70ac1b74dc3b04d1004ed06190037249816be350802dd042013e77006a8fd9320905ff8ae40060b4186ba74dc3b069f65928100dc325059fdadcfa4f85f80183c56d47f01ba06e08805f47e0c4e26ea6fa064b82e9d06013f7748621a04032484c1ed9210905acae1b64ac100ba86605dcdd832a194a41a65dc2b048803b699201daec98a0406bd5930aa1a51ed093b437fe005e04c05d018780e801d895dd15018a10fec97804032a5c8100eca950403fb29016bf0a417f1ef16c4bb7e85376b71e76236e94e726f56b00ec655048c08c86c87d05cc2e2df615281174b7d964a043e763fb1681d9fec5a054f058deac3e0ed0652a060b5ab9a81ece19370ac11280a86438042e990e01163bafec6a044c40 0x1749a47b0aa41c41c18842e9d0e012b022d0bc57277a7aa066a0bc96061dcd7283ee3e676a28352ca7dc54a0590a20ee0ba44add2b500b30b4702d44060a060b70018637a806e77606d5fe2ae22b2f0214061d4f91a2661eb4b06340ba8548047a04917e58c42e5006247725a0609003b2894170021948c10eca878048c6a17b0ac10b10eb7438049f80061a02dd0c6015f80bb01fe18009652505cf82c1df9ce11b91d65ec2b0761bb0ac1b7d653a05ce1886810b7310804062287d954a061f659281317b89060f51980060c1ff09ec7e0af419737631c8cc6d8799b697ac3c979c19be061d029ddd5ce40254c941422420061ac2e48b7d963a06df654e810adb7dc54a04ef47fd7a5cec031484c11ff1c183f0c824a2c2c0c34e00182a7f655cf545e50ec5e1066e0186e5f92751f20a176f5bd5a92f56a32b7387806c06c96d50c418b806199ce7fb08424172a0b3b7d863a04183c3a51fa0a80fed54807657b0ac15e3473b7d643a047e7593b0ac100ed86506ebfb5a810fed87804298036a1c01a64d52b040369d941009a07941d19d8aa99e1599cc0981d89fac792ea3716c17e2577061f0182e6bd1418aa062901d88420173a852a058cc792cf618a8114701c9dc84182c0b63e707807c5b5007d05f8fc07e86f95c9ef4072923906d76b062a01864187945f47847e6ebfb62811bc52c)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4196c3331bf00e542504dd81a2c722062d49d5106496d3294e813bb066c509c1a760639bb5884241005210105ea41aaa0065315041a61063dd9801a36068e818e94a1e994a81a87d62b061ea58a812345e1b4da93a06a4f14ac17ef5b76f793ca62a05886942c100196300dcb8204ac6e1f14ec1973c62b0418e80018a17bc4a01b4061fc21fb2642ae26300193e067f4b15fac4fcdf51cc6846a45908a96dedf299281b7da94a056b6a5314ac17e4016c4183b0f9064d9ed5f9ca0668dbb59f57cd6f4cb4bf49f41926062d018eefec532904037260812a3fec51090403254cc12662242252264a33e74ed46f063c8192c062e98fc6944a0dfccf543ef36123d067d650f18ac123b0b9421806df650e81d94e52b040060c83c1699eb1ef818672e42bc2610a46680a3634541c09f07fcc0649c192146a3f800c9521049068f818f8062a9ce194a8107d0a6ed95209051dc1969f6552810750b30a30eb07d2e8ca862190618aa46c10b066876400ca9520654a842c101aad78d4ec18ec0b74308058b03bc0061b9e841949c47d01e41e18a44c189419fc2b92367b32425e115300186d0e400fec55058b44b988c19fa062c0adc8d1ec418ec061f81eddd4ff50f418a80f67c49f65b952c10f606194006090385ebc031948c172c3f25bc00ec525054bc1801d8c42010b64784b0694001824779 0x7b6a5424100b873405086542c1064e20ea50a810019301ba4a91b7063d869c0063ec18b4064b41824060c1a3623019694f426f4e807a0095425049bcd8c9f8d94b881a2b065e819dfbc1af006806aa0193e171060fc3c1ed4c0f23a727036b1c183b00ca95707294842410c192c1b6964a52b045dc076b06094ad2a5b152c1063cc04e137d46147947b0e70e9064c06c939418251f91fe0019691730064201042dd08201001bcf33927433b2b806094cdc197075f94192206b99e069f8193406b91fe43881ab6167060d4186520b8cb907fec5219040371484137b280258c9414727f2122007621204182d23dca96329048f4cf09840060d4196a5defc18fc06b818069e0192e24cd4ac8183f06af9fcc2f2d3654e812bc2bdb63d52b041a6d063f86b4fb419ccc49b1ff4cbc4fc0314c941478b4dc53a06d3658e8100edc5104dddcc41e46ad6a47ac6b08d765b94ac15018f35f4556060905d5cb17600065e8187c0638818f47eb06ae019627f52a80615b9139065d9fdd9060dc19bd2be72d37336933d77d6e75a71a92b61e9063c0b310cce841aa2068dc18f206380e2a0701934064c2e1314ec11b71c8c97b4d973a0765f94ac12a70669a61358ac1a84d52b04183a272bafed9a040062ec1875065cc183000dcb420418ec06ab8dac6840294c9417e2064e4ad5dd0d80ab40355094112f) (cond (Nat.blt j 15) 0x10ec6be3b62f1062c956e63beeda9529046a018a13b3063e44d01871060bc78c1a2206bdc02e1cc81503fadce013102be239288105895cd7942e10c6016c8d86235ca875290404b6da9ec2b045875a92b057317520a040574060f04ed54b2437621a040061d966b23a8063b8021d4d41066a9bdc1aeb2401d8c4811ee06ba0ea8c9dac86d818b4b4d653a045ac1e95bc4d8183f127865dc2b06e3fb5a810648002b0008743505ca419ae00e6aa3a43216ac061b8e801a6a4ba0b8062b81a62061e93f1da9fc1a995d17b97c0523e1ed0b873180401d8c0015fa963a20b041c885b15732aa2600019ed063b8390a4b6061d9fb01a3e4fa6be43e066be54e882c1064f818791ed43b76556f4f76a11696a537f2fc6a7061a4dec1a657f70b3062a61ce886c11ca9c3721d2015ad87ca53a054c6882c10ea0b431080658e886c106a0019e51e6476170066843c97997d07a83e86dc0064b02ac1861061c4193e060d41ac1a61068f4dcdd065e949419242a0069ed08d3e610e54ac1449e1024186c1403721c0122f12a4fb0bed8ec54a041965b7d843a040060d0f90183823177000a650305086942c15ea87ca42a049d400648d8c81868062501971064d4182c060e0da93f09dd3c092018300a22702250668c1c1fe01af907106ac419674b4289e0db0a9c4fc372a0e0134dcc6c36a7952c1 (cond (Nat.blt j 16) 0x106e887891e58b29068117fb2842415b9b3d962a051b05bffa948641066c8b94000a410304029440c1643a10b041a3a066ba592946c1016cc58818a301b80196b3418f60698ddb04c01bad330141a7837916206ddc6dcac12a01a3f228069941ab23ad7ac42ced96219041a3477106dcd5e418a31660b9210804ad019a9a92c51b04adc18ef6b700fd8aa10d1ed806bb065a80372a5c11c1a3d76612a77a320068cc1a37222065e5af0180c87b6a546412fd2ad0952108055d84f82ec025944c12aa06bec8edda6cf714a81068ac29829c187a0ab942c51b0400658c193e124062e818ea07a65bd8fb0fb8ca41b5bf8fd9a10be8032550c15f92f7461d2a4ec100196006c85ac44841dd66f33eb3260639c1a9becfcd7551062dcfa4192f53d16a1f92712f00b874180401d90481189061ec19aa737067a9ae4730dda9ec3b040258c8415f1fec320905058c82811c0243e81c018dbd0e22906380fb1bb0f90bfc18b03e2064a01ab81f2063c17c96b08173875a93b05506792196a4ac1730064f5c7858806a7132416310a05ab92e02e1042010dc984807b6a4ca415e70019310f20686dbb062211db90ef0bdc18b83e4221ea54e813bd33a0629cee44e8187706ce87a41a2806c9819e0066e1d840190c841728ed9532904b95c94197a3622e4061ac3fadd201344a4067d064b018c025948c1 0x43b61ce0100446c00472100372200272500196207906abd124dc57d818e057e0052100041aa0091b5dd58dc193d060b40066e5ca85e81dc1aad3c736f5f476c46437f2ea060d9b982e10c2010669c1d4842010b50b20ad06aa5ec01a7306f0aeeda921904b9212a54e81539210a04006ab41c41a7d06a841aa306a9c19283bb1746ec26c06aa4192a16c064e8ab819e300cb87105ced0ecfedb947e9fbdd951fd1ed1bc182916d069e17b45d9edded6e1f18ac1067ac21c84201972c51b06cf65ca813343b806adc1ab500dca8004ba6a0f18ac137e3a2133001aa5069069fc192216412e1f712c1b87c54b05e901b7d01be4192f066069f1e945a41be6369781ab13b217b067f01a6a2e936e7b933f4e1069e1f43b141a6e5e700a651305fa0192a6018ba7e25ba874a10b04bb49f001d0c0012f16a20019b4062069b85941be2069e1e84d95a36a6c8064ad0dc1aad3ae17706eb07b08f430649f2a58864106ea0d5d1c981670019b2060069b058c1be0069d9dfcd8d8368646509064a41aab3ac17506ea87a819f606991eccce41a7223b27600ca62204029884c17f3569456cd6bc9d89d49dc300ec54204182217601bbc19ae701a68b3da92a04f27113e06eec1a7177a33e4c1aa62be069b5eb8cd019243a7170068fc19f1396c0b90ba88d8d8c03b7284100feca506cf718a8142d))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10c1ae15b613c0ed874804d3ce4ef001a2906c06e06f7b05c8069fd7b81a650ff069f418b02dda819e61610dc8438043b610e01643ca2b06e371928133d84ca52a0613714a811d3a00068062a5b85d8c19754225310698800688419019c3dc1a750da952804e3671819a30629dd85afd487282c17263b287ca52a07e9484241713891821f714a81740066b019f6061149065f09e01b6a067b9306d90595dc018b216651c89c3ae221f698a815f29884241141a6ba96c52b040066a019ee74643e3bf14197806c88032a15c1062b4585bf4ea4c87f1484241492e21f694a814375400669019ee067cd864036ea581439065cc1ae606b881ae00608c940197513c0608430e85ff6251d8b48e8ee820705f5068991ecea0cd9fe4f4b5350d530019a226e4a44ac068a43a4006b9018211ce065cf2a548241ca95219041ab06fb7a906ab036a592017ec00197d481ae07fd0ca065bc1aba065b49a41b3b066fc45f9234091ed29c1a2006a5ef00197c0679819eb441abf0e162606aed7f9ff036a5520120196d1347f906ccc196b26706ce419bdfeda65904dfc3841a2147c73eedfca8a04987da64a061f695281ca6432907b6bf16c106881fac4c8018906ac41ab306adc186a7f876a7246f25a65ac06fac1aa55fe22b6a46245f65e632a067e51e8de4ae4cbcae818b400fa9550529d0961f715281 0x1069981a61069882b01d04f01b281f5065f41aba071f87d81c3606bb019e72e306ed41a3907e3d3d41b6a06884e5e15e50a706be9a848067a53dc6c06cc6c41abc1b257b465101c803f195410a24b274da52a04b0019f40a97b82e006dd89841c419e406ec81a3607b06ca74c52b041ab4edfca7a041a4874da62a040067c028c294371d0e0106c2bb06eb41a3106395dfdd06006ad18b55cd0f5d3294a8106100fa655054852add3714a810ed743804007f6201b17e0066f00067a41a38068cc1f81984b81afa1e7065bc1aac071c07a01c2806af81c6e26c066e4ad41ba7068ac1c182c19bb06e8468868c7889141aee5e33e1f698e8187da53a0698f14ac10720610019e5068bc1a3407a141887066dc6841aaa12a06aa05f85fc6801a7006df419bf066d4ac41ba30689c1b019f116c3a33ae369928136b84da62a0613694a81641b81aa375a0019e1068ac1a30072076783066cc5f41aa612606a905e85ec5f01af21bf0659c1c681e0070801ab61a87a54198c1aae066edf477067b4447306977d4f326515c067c4da16c4da81ae60ba84380459c0068b81c01d01c4e66107188f841aac066e5c12406bc06f4196506a881c661be06ff81ab4067aded5dbd7d4d06a917cc400ed984051c1de93d098ae36592814019ed3645ad241ae2145900068ac1b81c44841a7f6418b235db01c6123f) (cond (Nat.blt j 20) 0x1001c380fd4402618cc173f7b776373b73d0ea7418041b7d067b8900965310418330086533041836a95dc3b057c7b6bf26c1468a7b954a043b6a1e01068e2a1770ec14f32af001c7d06be41b332a96e2067a819f863a06c841afb066c9ed80101aa71f60050f05320047fb1620037fa00dca90040068e03b4c902d54067c81afb66a060b81a2a061894e95881aeb069a01a3211969ce0a06cf58c9d2e18e8110549ccc2071d81af22a20678c0068d83ac2cd2067c01af9668060b01a28322061815814e01ae900b871205cd41a651c1b3a74ba93a0402a4c9413b2a4c8241060e01a2c501aa7060f8567e061a8187a865dc3b05eac3b61920106d9dc98006b981a79068bc3902b0b067a41af2060d598418250688418392fb539068a5106a90183bedfc98a04a802c479c19fe06fb01a7000a652307fb694a41066800150844106bc018ad16c061e418a90ed854804187006b9c2e190e0185da92a05e821b695281ca92109049c4c722001a25069d01a700ba0a20a34bb067d4bc45a81b3606ba088c1cac072a819ab2242a8071901afa6a90ba863804e06f801bbe5260a752e0da96380436a58a0100ca657041a31067ed98c1861066dc6ec02e1d081b8da96a041e803f2a5415f80b86218042a41b2286da52a04186a0ed86380436190e010a2ca8642906a1b152c106af419b80019f7 0x1a43dc2b04020c800147a66ab8eda4a043ae0820162ca96dc2b041abdb8dc62a0419ba06e8d887142c1005d42a41d3f065d019a01618f70ac106ed01cfe66b062b42bc3b61c60107d06cd5efaa1b70ec11c1f9abc0072b05c42941ca80ed8628043841b2e0ac5ab5a90ed8618044803b61c2010098623041c81af006bb9ee9e881d27063c01c4ee01978a93dc2b05b8c1a81cf606ed01b7206eb1cec18fb063dc1d960ae853dc2b04d56a3260c1cfd067e01936069881be306fe4c86192a4ec1069bc1a9218007d169073a95dc2b042ea552014b80730eba87806a1770ac1ebafc9b04021948411f6074941bbf06dc5fc81a68068b81bed36573ba82a04021884c1a82dc1b040073a41b7f72e6b206ac81aa21001d90c0106ed83a9d0e01067a81a00073981b7c72b063de192e4ec106fa41ba706aa01a41a60a4b853a058e148681b85dc2b04006b13706106cf41ceb06798196006491f819d99980214c4c1068bc1bae0a43108041be306e941a200eda858041aa300b865506a0f706c1068c41a37dbfc98a041b3f214c01aa4069e81a74a4b653a06996e4ac1a74b93b0490ea6538043fa9d201eafdb6a04074ba83a0592ea0e811b606a97aff26281b65dc2b0403ae19010eb65380401235c18b6060f0b06182196a4ec106da0c0eda868069d6e4ec1341a634ff2bb75ba83a05dd2a0f70ac1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41c653ad521070c4706fbc1beb5af47c5245aea7dc64a0421cc420174a962a052076b1cea48681921c50b0401ef074f9de01c6d06ffcc06bd9435a90e3c01ed12206ea07b81a7b0fa66106c858b43b6a0e0100d8745061d370ec16ac3b6874dc2b054ec1c3a763843dc2b0419c1bbf61207094a06cb98f9aba9d54b076ea54241068a8192e009650305dbc18a7071901bf60ba72180650b142c106bac973a942a059e29f710a810eda7380401bf1e073162300db877043ae1ce012bc27006fd20ea58a8106af8bb94a840688019242be06b91087142c167187dc42a04006dd03b86e81cc9a81be81792c6814ccc34aebfda8a057b89b0006dc86e03b01c49a01be662b06bac6462765063fc5f891b2298b41ae306bf41be831e8d4f8f0fbb8eda6a0400ea1b60e262906ba43b6a1201073f41841bf3067801946c05981a018c182006a22f0709419a072e52600da953041b5e85ff4a981c3e16855206eaa1e990e81a96d54b050f258f70ac173e063e05deea7716c1da9fc5b07b67f16c162306bcc036e19c112e3b65a810ef86dc54a050a81ab606eec006bbc3ae10e010feb87806e371528106ac81bb752db64dc2b07aff69a810eb64380400b70b51a31a2064f12899c98d8c2aa06ba019e606ebd90f142c1344e213718a81473002d05fc680010c814106fde1e90c2811a10084302041936 0x41c715b20f087dc62a040262177263072ec1cb308743080419fb255853a5bd419a9005d4980985ec85ac5b5ad01b7407506bb89073bc1ceb073a419284637ba4c1a78072f4183683a652a0466f3ba6dc5b0445af6da89ad19c81c2d0b083ba62a04ea62dc1b0418ec06ca0017023c6ef6af06dbd09d6b48d82b419fd6b15b50ae0af07f2ee0ac6710a42ef008ec5bc8e81a7e068b8183a07f7f80aa070a41c3167e0ba5ab87dc64a04016d16b2392381631656ac06db19e01b469c1b0306aa1bb0388d8018f6069f019a0071957c8fc46c83906cdd3718a811b9008d9aa81b6a06db080969d9e9ab01bac141842a0c001db106fc01bec23623500764320418f206af01c01856f32ea54241069deea770ac1201ba867606ef0cc61d770ac1071a1783a952a041af006cd81c3f021cf70ac14b90087434041af7437320a04022b072800150c04106ab99a81c67281ac3b69d20173a962a05206ca81b2e070dc1ae8005420104010c8181743a92b043a1d0e01531638063a11d534e473a621a06e9b70ac1001ba7a75dc2b069cf70ac184ba73a041c6d0cedcee29d370ac106ca56dc07f2437520a041abb001bf706ec41bb03315643af00c952305eae1f714e811ff070d41c6773a952a05fb583b03b1007dc1bad1f666a06ca98d81b2c069b81a3a064faea7152c100c650305e8818b6062c91fd1) (cond (Nat.blt j 24) 0x100feba404283adbf16c1074dc4a81bb8072f58cc4a03a990e011a2001c612ab06bb81a7e067c82dc1834072ec2065b01bb20f06a57600f1001d304ac0619418a900aa41ab47fa00c2103041933074b92a8a8818630629c1a7b00a9e54b706c1064d41b7100a901c3f073e41a706ea070c01d17e8cd41b6406af1fe8d953d5fe01f81c67564181bf806fa06c029d082010bb0074321059f03aa1d20107425ac42a1cc60117c33a17216d009fca801a6b6634a613b46bbaed96a07fb654a41009f49f06c469c4a41cbb0799c1a7c06aa04b43a46a5bc01bb06bc070883a1d073d5b65cc070074323041a35061c588c1b3b06acc1aa10ea4ac107607207b07c437521a042e9cc601084310804cc402771ab06a8868438c68c1e61069d9755372a0ad7e86ea06ea81d2507395580e9c39c1b60009632304182306ddce9cc6ebdbafc9b043989ed2a01b7a0728ccd41c3111a9ba3f6da810fe87480402716b506f9dac41bf7b63dc2b045b212d94e810688c1cb6064d61d6d8ec1a75dc3b055ec1bf50656a174a621a0699770ec106a06fe4026b1770b7078d41a6a069d81bf40eb8748046d96de1d770ec1072bc19fc84a653a042071d8ca12e01c280b2005ec99c1b6c22d87d952a056d02e02e42b99ecbd0026506fec5e49901aa8066b01c4fe5fc8183a073cc1cb306499df94b81bba0ee6a8 (cond (Nat.blt j 25) 0x15df8029cc42012a8a7b943a05be81c3e001cf62f9072bcbe998c48418a73ec0639c1da4074d0182d070f5be4a9aa37192814d6801b3c073bc032540c106286086542c10749c2ea08601201bfda8dc42a05ea80079bc1ca92a506aad5f41d3407984bbc8804fc20fb0cf98aa00079b8bcc89c1aaa57c068e9395e981d215f257d06ec81aac064801cfb4a9066d802242f10c1d22061fc187b57c0609c1ce82b5070dd5e41cfe2a800c62130578c5c40073c88888c4031084c10648818a4062f15e41d793f6008884eea365528163e1f9001b23075a018b9738642a041961b655281001bf4c84210906a37152817ae0ba842805b9402e466b5645665650676a81a0001c7900fc955041a342a9073c402e12e2066b5c9c19818e7075881df90a05ee0a2066941b730f00659dcea5468100b80400dc524041b7006ba8031480c10638cafc1d3e00af41ca90758c1878075a41a700759c1d6b06fc1cc0036a1c8106ffc1d76077cc37084201060b02b57112f42a1cc201062be58b706c156a6b206e91100adcae01aa36fd06b8c1ea206adc1c63070073f81a6b5018ad6b14a3060c418294b562d4a4069c41d30401ba3874dc1b04d2b1069e04a9bb86f4789ea1cc018ae1ea3b65a81536535073981be1075801d3c4b80b7063cc3fa9ce01a3b862a07abf6e281b86d54b0400fea878043aa1ce01 0x106cb09fdd807c41ca4060b89b01afa00db9510418b3064b41dea3261b30ab5e01b65bf071ac1d7000cf81d3b5fd06bc81ee97a408196c44ff42fc0079e41a69073cccf4cf910658c19697a32630758802190c010086437041af534f910b858c03254941065b81aa25a6075a610e486c106fe41aab278201af155ad41827071f5ce53d42ea19201a86dc5b0434aa3718e8123a181be800cd8c6194281318520a0419b11f006f940074bcccccc878c1d375f106b99de14e4b901ca60af061a81be41ff066c18c7082c1067c61f718e810b100cbc1cbb069edbf41e7d5367290728c19a7064942d418671fc06fbc1ab73e90b0001d2b078f8cbc0210c8c15ec06b841eb8075b81ead0638c18bb06ae4193b00c863705f069d13fc1d3b09be81ab4079e82adb980074a0cb17a81abf07ad93881beb067bc1d3406b941d3226a101bbd831c20b04b133a8dc53a04aec406b85ca45071b5fdc0074946e579c1abc07acd2fc1be8067b01d3106b881d691b622c0a5008631204ae42ea0c60106af9c9829d0c601071a5fcc007484c941be45e306ae01d2b06ad82064c92ec19e8074b4706af9f0c1eb1175141bb6001d2032332406f8d7881ab7074a87073e852b031ea8d964a0590f086c107ab8187767d06ecd4c7082c101bfdfac1c630a84318041832067884001ab70096437041d25064b819e0)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x429c6bc007688e94e98800a874405dc1df836a1d2016621225aa06cdc2234335120070d41baf068841981a6177800e881cf606ee81c62074b81e6125f981aee06ca84a848e92e1ce8126e43b001da307dd4b88197606ee00072cdfcc1d6c0a8742805b84029d0901061941ca90789029c84201a3b872a041bab00ddc1d3037a37b078e5ef8ca41aa2072b9fb81cbe073b81d672b90b906bb01ab407cf41df707c941c34076ec1b26062b818b2076d41de7065a01b3c065c10b5dd01d6d10196400dc624041c2b6bc00c62030464a300de02065846bcdccad81ae9070c41df400ddcdd81e2f16e063981d630f46b9101de9075c528832b537213e0bbc64210904006f801c2a72f064c01dfb00dd0236f2b2060ac1c7b077e95d8192f06e9c036d0e900dc818e1072d41d3e06cf41b3f73d060fc9f69f61528106390193e08183852a06d901ab80e70e8063e8db01da12af071e0182800dc01cb3074f01e2a06f9c1b31ed8fc5b047fcda82e02c259370ac1071e41d7e00db0a84da4db5f801b387ac76c573069901af406ba018342777370ba7428041b2d0eba738046aeebb662814f21bd00da0da45dc1b8029d0d01201aef060bc1df206ca41c73071b41d78064cc6072adcad7a01b210ed964806eb6592811b90ba42180693654a8100183006bf29ed90e815e21bd77100d841aa806c981ce0 0x1fd97329049bc03b65d011ac36400f84bc41d780d5d81df007ec8407ed01be507db01e223019b70609d00ef1a0065bc1835073d41cf773b233ba9c52b047ac0075d4efcbbc1d76075e95d01dee07ec294f14ac107ec41be207da41dff2419b406090d0ec17d060c81cf27fe57700a87470419691e500a9655049dc02a549011e21e600eecbbcee81c26060b81cee7fa5731c1ae872c74a952a05ca9dcdff41da800ba832046a41e6107381dcc18700a96428040075b0ed8edcbac19641be7fc079941e27078961d294ec1063bc1d2b7f90cb83fb6a564107081c8c1a7672200ba0b98ecced0196100eda84047fcd919f0186637616f078b5a07191b00ec4ec9eadcd44c5df47078b81de00669c1fa407e881e60077f81bb5072d41cb707cf01daa5a0077c819a1101d25063a692e54e81a4b863a04193d0710f33760718488c18292207e72252a51670fe7f300eb8eacb8cebc1cb47ee7ae7720eba748041aa5075c0194ae01c211a5069bdea07a81935a7d952a04dcc88003ab72f09eaddbc1b23075b803aa3ab7767a4074d81cfe0c1e694497ee06b801b220778cbdc1df1075a41d2606cf96955cbfb594a41001d3f2bd3a9101df506381dd01afa2b31a0065801b2c061f94f41af0128074d08e4ce85841def06cf01daf27a08a911a5ee01d6b00ea01c3906ecc1a29066d401d8c08153d0ee) (cond (Nat.blt j 29) 0x41ba50e87318041ab606091bf8699d299468100c8cfb8fbc2060d0be5d1735e1077f419a606dc8e8018e6078bc1cae06cd818a2061881d22060b969dcfc789bec1864068809816a04b88bc0076901da32fd3ee3223ed060cc18615a21f507ec01dfc07f801fbe06fc5007de01e2e6019e3077881f394e018be1c2221720fb3a200c5211043f01e2911cf41830076ec2079d57bc19aa067b00076841da22fb3202fe2fc3ec3eb060fd6801dfa07ef0e07ef81bef07dd81e2c5842f6060c4881a0f91f3067841de007cdd2f8e805c03ec1e280cb07bdc187f3af4f3778070bc1df87a5777277edfc97a046d0db0007798fa4fa81da02fc57e077e01fbc06fb41f74078a81977733073f41829073fcf9018ab1b1070b59c47d81de04f2065cdd8c1e681f52274ea079c81aab1fc226001de5075f8be01d7f3e83e92fb57d077dc1fb92c1fbb06fb01f73078a53066f81976065d07c1cc8183c073f8182e3d71fd0f608f8c18aa1b0070b19c01dbf4f106d9818a07620799c1df91f4226073c13a41e7100bdc1d7e3e757c077d81fb8281fba06fac1f72078a12066f41faa738060ac1db6081e705ea066941bfb001af2075f0bd81d7d2fb2f92f73e73e657b077d41fb7241fb906fa81f710789d1066f06e81e231ee065c8d00fdc9004507bc4187900da96304ea13b1dc41c2806bb01df177e 0x106e942d41e3800207dd000c1d4008cd98f80423424338061a5706dac18b7081c7d06dd45841fe607a801eb207ab18981cbd067e41c3706a268238010881dbd337423581b6a062d8186832d0711a7068b17d41e314b3066e81ba609dd1c88cb0af01a2a065a01cb407a941e7306aa84c0ff40076dc1dbc42142233654186732c0701a65f4078c019b906e952c8032549c166c068a81b68062d01874074d0186007698ec818f8079844078f419202296ab073a81a2e5b70c1cb22ba2bb4ac1ef068c01e2706ed01e6706b986d1cb87e1d2a4868100ff8ccc183e076903fc307894c981bb2328079941ae42b91b272c107d8500ff4ff8cc910618cca01b06897c01e2c066d41ba13af063d41a2706d9418b1061c41d31060f41da3147c01ce5063f4899aa01caf068ad6d03fa4c7082c10788cc901bb03260798c1ae22b71b072aba9dc3b047cdd2a4c681001db43f932e3fa34183f32406817e5ec078a019b106df4eac18f14aa06d8418ad061b41d2f0cacf2ea54a41072a8186e772069e9aa41cc032c3f73f8060f4c881985f019fd281a6f2d7a81e26066bc1b7b3a9063bc1e38072dc9901b3f062ac186b074ac1837075f441ef1ab078f81bab077f81a273fe1a1086812c41ab71f8069d41ca900fdc7e29f714e810729c3d80067e81fbc74a953a05d2a58e81068881cbc077e401d4c401)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x54981e283dac18b8516b06cac1b2906fe4585a8803797c1891941801934076a8d6cdbcdc428330a0c41eef079fc183f2c19300a8421806e1370ac10c1da6065d819307a50fc06ef81a2c068d81a263a1075a019ba07590bcc1e71065c148c1ea3078959fc1d2c301bf66ad06ca029d0420100dd5181b711850f5736b0628018600609019e8064a01ba00788c3aa1920107ac01bb7060b41c212b84f4079b802a10c81074e83b690e010f606d9418b90f5ebfd98a043fae9e0100dbd5077c98077d41df043b58192a076801fb2009854304026190413cd8cd95ef57d04841aa42f5a86dc2b0480096527048f83f41d3c074e01b7e00c9321041e640b85218043f81bb8073d019aab85dc3b044c83b81e783e01b706f9d0e188681078e59bdeb81d2a0fea8d953a044b0038c2d0c0d950c5ed41a7c2ec064801e271cceccf41a7a664065d01976079c41ea1523643dc2b04ef04e018f5a84dc2b044b5ad9c849fc1b763f50638bb5bf16c1062a5e9ee3b59281ebafd9b04a9401851d0a81f24071d81b7c06d901b2207a9c1fb507a841ce4079ac1caa06ed81970079ed3f44067e0196007ad41e65075c0193e075b8182a3b70c5a1bfc1e2507885f97f190ca416fc3e0001ba6063801e39074c00076f450c5981b61079f81ca7065b41e7806fa41b7907fa81aff7aa0609c1df4075ac2c418f5 0x41c217818003b307c47f0753a93ab0ccbc036a18c13bc16606ffc03b107a07847d101a36070801a2606f904c01cce9cea5fc9bf01ff616563816632c3aa07b841c306b907bb41c68070d85846e50a46c06dcbc01c3e00ec01e41fab07747c078c4286a07a98283307c98307fb4032191c10713a53a7076981da21b3065881930072f8187a1a42e01a51a71a600eb81dc1d01e3047747a0750703a43a6079d0b0fa101f2407ad018349842109044c8a9437210a01065941cbb076ec6c003ab477071079e41d083b8072b81ef37c1b4e84e8c345fe44fc1a645fd1f1a86d95b040079dc1c01c86072b8ed81964076e019620f6081da0075e83f81a62001e7607fbc1bd1d01a81963141cad076dc19610f53b2324079b87c4019080c1078fc01d909813b3072a41e720064211041db607bdc6d47a01a2c46c071901afe5f7074f05186f80078941ad1c0193f076d41e6606630907bf81ef66ff0709c1beb068e4eb89dcc801bb718a078f01db3064f429d0c20106cd90d884281072941eea181afdb86dc5b041d381ba862dc1b04037f068065078881e2046b06611be81a3427206ec81fe2493061375377626133327134085210805d2194a8107280010e0c1935076ac2001883ec186607adc1ba600de818d198185c3703727a823d06f841a2f27d068a499ce901d6b0759cbd91841e74074b41d25) (cond (Nat.blt j 33) 0x41f73060181a62070805b0f8cf948e4021d0dc157b4b30074312041f254b122006ba003ea4b60b10b3743073c490ac3e03e2065f41c3d06fd41c31072cc8d818a007c99fe001d0c4012f506b9859003e80a0bd2cc2bc2c52d070aa3be0076422041f3107b8c1d76081f713f1063d8197a070e81cf2060d4187d16506d2f3134163001eae0af0c1f30075cc0195084107afc43611e6060cd2b01ac7d400a0ac2b42ac1ee00076424042581ffe076e83065d81aa0060c44f01a41e7b0028294ae541ffd07ce01ee8341df106784407af828a212e076e7250842417360094325041eec1b2068e4196f06fcc04ab0a109ca81c2c33b3e9012a829510698c1c2d07cd028073e833a081e6c72a56a3e50718c1eb807bc81efa076bc19ef67800ef42992a42901f334002590941076a41a61070ac1a3106fbc1ee21c1deb066ec1f8ec8ed01c45c4cddbc81ee6527075c419ff0c1ef8161101c611661e216c0ea84380400a13796e2065070e41b6b00ee52942881ecebcec423e33357fa060ac4077a01ebf301ef513e071c01c3e07198ec058c5907e818fe1f632037b00ee12901fc28430779c1ebe2c1e8eb8ec0196b06f8c1ef413d071bc1c3d07194ebc58858dc9018fd1f52ff00da86504de418291f800ed81fd2882870061f0286e241e0eb0eb8036ea1c1181eb1068d01bfa0eea3712c1061fdd (cond (Nat.blt j 34) 0x101e067077137079264001994f11e8013653501c0689c06c1a6a004cc1a7d004c81b20001c81b3d017a7b941a04006806de0006f06ed4006e941c20b04006c06ed8052e071d4052d072c0040c8c03c3b69c60101a0e8001ebe6bc001f23061c00682d8006226801c00952030407c030c80c10040fd42c0040798800c1eea00207ed404fb1910f94304fc07ac43d90064ec02ea1c0107980907dac18fa0ba8708041bb50d09909059818332370f207084c841efa4a95ec0aa7ec4a684a952a0400a1cc3d540f24825418f7061e867a107ce01f68147fc1f7423b003c93503d0a066f81afa06df82a1c420100741000400a1bc1eaa4f4403c446a8070ec207d906d9df41f34063cc7c0187606cbc00ee4032909c3c13cc1a38070c81b7600953150418f107da028e46ad072941c2b07c801f363fc06aa4ff81c753ff003381b760050eb06cbc0141f6f0060e906e9c024f1fd00829cdc01c1af000706da4018700c92030401d38c036608810084e5073c001d3901d7500606fb8037249010044be00dc826040092f8598044b081e0180007fe90064296009762704025cc841068c81cf6077f8207da41f2b0763ae00fb82dd2e82d4d081aa7068b470b014fe0da9ce41dfd0610698c1c21073d4f90f981ca5071ccf941f3273a7fc07506e8468c1c81cf100fb52e42d82d02bc43f7369077f01ea5 0x4008406a00409f004341a3500320c72a003141800081840081ff00036000828bb0024800c210525f062068fdc070bc1faa401cfd56507f81865307ee8c340141a0011c00430011900406bf000c1cb50027000a4901fbe07dc1e7c2932701af106bccc28b07e881fb218206bac307dc8007d8487018a3001a84ec18c4f47b4007b06022101f06807a23a))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
