import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,true)],[(18,false),(617,false)],[(18,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1160053210804013b13e043210804006f00fedb304006d06200edcb404006000edca404006900edba50400e600fcba40401c03fb65410056003b7250100500feb950400b17c03b6e541002bdd00edb930400ad00dba910403803b7210101700edb870405403b6e141002c8032ea181002c0032ea101002b8032ea08100000013c100edc740402803b6dd410029c032e9d0100294032e9c81001e403e61d410000001fc100edb6704007e00cba6404007c00cba620405403e6194101300e98650405002a5d941001dc0361d841001d40321d941001cc02e1d941001c402e1d841001bc02a1d941001b402a1d8c1001ac02a1d841001a5c0098765040081bc0066640261d8c100184032e948101200db9550404c0261d5c1011009875504058031d950101400a765404048025d9401010008765004044032e908100000023c100db945040000001f040261d1c100c00876470401001d951010000000bc10076542040000005f04032e8c8100000003c1008763704006600965240402c02e4c941014007632504014025d85c100300965110407dc009621504008a01c64025884c101a00862130406001948481016006421204054024c848101348018c848101100532100402c02588141005005320004020014840810062400c841010041c00c8408100000033c100000bf04000000af04000027c1 (cond (Nat.blt j 2) 0x1006a7b6d442410069fb6d04241005e83fb72a01005e03fb72201005d83b72a2010021650000000fc11fc0cba9880401700fedc7804016e0edca780401f60fcba7804016a0edc8780401f20cba8780401660fedc680401ee0cba8680401620fedc580401600edca580401e80fcba5804013c0edc8580401e40cba8580401380edc7580401e00cba7580401340edc6580401bc0cba6580401b70cb76580401b50ca765804012c0edca480401b40cba8480401280edc7480401b00cba7480401240edc5480401ac0cba5480401a70c765480401a50a765480400fc0fedc380400fa0edca380401a20fcba380400f60edc83804017e0cba8380400f20edc73804017a0cba7380401780cba6380400ec0edc5380401740cba53804016f0c7653804016d0b7653804016b0a7653804016c0cba43804016707654380401680cba6280401660cba528040161076540804013f076520804013d07651080401a60a731080401a408731080401a20a431080401a0084310804017e074310804017c054310804017d0c8210804017b0a7210804017908721080401770c521080401750a521080401730852108040171075210804016f0a4210804016d084210804016b0742108040169054210804016716a0c321080401651680b321080401631660a32108040161164083210804013f162073210804013d 0x402622b4edb5329040260dca532904023ef97532904023c323987532904023aed65329040238f965329040236e9653290402342e09865329040234fe943290402322f798743290402302ba986432904022efe5432904022cba5432904022af954329040228e9543290402269854329040224f654329040222e65432904022096543290402e026efedb9190400ef26cedba91904026aedb86190402ba268edb95190400e9eba9519040226fed94190402b4262edb94190400e2eda94190402e02b3987641904027698654190402afe9873190402ad98753190402ab987431904026e9864319040232edba2190402e11f2fed9219040142c402ea4cc10040af00ba92304008ac002ba27b229edb921904027cf98721904027ae9872190402efeba62190402ed2eafe962190402eb2e81e1ed962190402e92e61bbdc962190402e72e426ddb962190400888c02e42e107bba962190402e2ed862190402e0eb862190402beba862190402bc22af9862190402ba228e986219040089d002b726d26098762190401abed9521904023c98752190401ff98652190401a5ed9421904023698742190401f9986421904022f1bdedb950904022d1bbedb940904023b22e987640904022c987530904022a9875209040175ed942090401eb9864209040171fed91090401ff1adedb910904037b6a44241)) (cond (Nat.blt j 4) 0x614e50ac100dc9d4e50ac100dc194e50ac100dc150e18ac100da9ce194a8100da1ce190a8100da14e190a8100d91ce150a81007b0d9950dd8ac1010c0d910dd94a8100d814dd90a81011f318b646c1011ea98ae46c1011e218ae46c1011da98ad46c1011d298ad06c1011c8f8218a546c101098fe61da506c100ef2196506c100fd61ca506c1011a8ee218a506c101199ce88428100fbe1ce542c100fb61ce442c100ec218a442c1010f9ce084281010f14e084281010e90e084281006914dd88281006890dd88281010d14dc84281010c90dc84281010c10d4842810079cd93fb6ea64100d8bfb6e1a4100d83b6ea1a4100cfbfb6dda4100cf3b6e9da4100ef0cebb6e1da4100eebb6a1da4100ee0eaffa61da4100e98cd3fb6e5641006d4ccbb6ea564100cc3fb6e164100cbbb6e9964100cb3b6e1964100df0cabfb6e5241006acca3b6ea524100c9bb6e1924100e98de7e61d924100e90ddfa61d924100c83b6e9524100b83fb65524100db8bf3b6e5524100dbfe61d524100db7a61d524100bdbb6d9524100cbbe619524100cb3a619524100bc3b6e94a4100ac3fb654a4100bb3b6dd4a4100cffe61d4a4100ba3b6e90a4100aa3fb650a4100ce661d50a4100bf261950a41009a8b83b6e0ca41009a3b6a0ca41009a3729cca410099bb61cca4100990cb7e61cca4100988cafa61cca41 (cond (Nat.blt j 5) 0x402eaa54b92b0402e8854b92b0402e6754b92b0402e4476a83b92b0402e2476a73b92b0402e0474873b92b0402be5a1a63b92b0402bc57f863b92b0402ba470a53b92b0402b846e853b92b0402b646c753b92b0402b446a653b92b0402b246aa43b92b0402b0468743b92b0402ae466643b92b0402ac464543b92b04043aa3b872a040438a3b862a0402e4a5b762a0402e2434a3b762a0402e043853b762a040430a3b952a04043083b952a04042ca3b852a04042aa3b652a04042a83b652a04042a73b652a040424a3b942a04042483b942a04026d875a92b04026b865a92b040269874a92b040267754a92b040265654a92b0402633fa873a92b040261527863a92b04023f3f8853a92b04023d3f6753a92b04023b3f4653a92b0402393f4843a92b0402373f2743a92b0402353f0543a92b0403ec753a62b0403e873a862a0403e853a862a0403e843a862a04026c54a762a04026a3be83a762a0402683e053a762a0402663e043a762a0403b883a952a0403b873a952a0403b673a852a0403b283a652a0403b273a652a0403ae83a942a0403ae73a942a0404bb63a942a0403aa73a842a0403a683a642a0403a673a642a0403a653a642a0403a083a542a0403a073a542a040467874952b04037c465873952b04037e643952b040461875942b040424865942b04037443d873942b040374 0x5ab2a1ee5ac1019eb6e7f96c10189bb6fe56c1019e661fd96c10188b6eba56c1018836e3a56c1019ce61f996c1017f36fa59681016bb2e3656c100fe96b32f65968100fe32b65968100fdaeb65968100fd32365968100fcaa365968100fc31f65968100fba1f65968100fbaa325968100fb21f25968100fb2a2e5968100faa9ee5968100fa21ee5968100fa61ea59681018ce61f952c1018fa1db652c100efa97259281018ea1dae52c100ef29ee5928100eea96e5928100ee216e5928100ee61ea5928100ede16a5928100ed5d6a59281017fe1d6592c100efaeb9d8a81014b14eb2cf64ac1014b328f64ac10149b0f6e8a81014930f6a0a810148b0f69ca81014830f61ca81013fb0f698a81013f30f618a8100eb13eb0f5d8a81013e30f694a81013db0f614a81013d30f5d4a81013cb0f594a81013e21cf24ac1013e214f24ac1013d9d4f24ac1013d9d0f24ac1013d150f24ac1013b9cf2a0a81013a28f2dca81013a20f29ca81013928f21ca81013920f298a8101391cf298a81012fa8f218a8100da92f28f1d8a81012f20f294a81012e28f214a81012e9cf214a81012d28f1d4a81012d20f1d4a81012c28f194a81012c9cf194a8100bf2a16e4ac100bea9d6e4ac100be21d6e4ac100bda996e4ac100bd2196e4ac100bcaa12e4ac100bc29d2e4ac100bba1d2e4ac100bb2192e4ac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x11e363e07d00b8730069ee196812fb43d4fe34996996e52c13ec0ca6538072bf6da8100ecafdb8a047d832a1ce01013c13c52cd4e42994dce00fca7404ffc28c029d8c017225eb5b10a7620804a9d7810cc1832b6196810e22f643046800b9425041b418c3f6e8e0122a0706c7e0321d4e01875b94b04036e1c010fdb878043fb61e01069ed8620904880052a53453e481dd70fca748043f29d6011e326b2650fdba78043f1d0e0158e8c2f4aa4a0fca54805126a5bf1d8ad39f197652c10cdedf00a65320508006aa56a00fca64049803f194e01008d3a5950a415666403702764fd5276e03f03b23a20a05f72ae4b9c7d954a050a7a550864100a5430057e96c8edc01003f2dd415624f85226e55ae57426b1029cfd4aed0b57243f6dd6011ae1be5fd1d2e49013d94818d15e14c94907bc6e46c41843f294e010fca7380403f2dd010fcb75804285f1b96bf5a856e0fc753804ad109829d50e011a7c75d94b057d52c404f5dbafe9b040670edbf98b04066edbae98b04066cedbf96b04066adbae96b040668db8e96b040666db7e96b0406e6d87e96b0406e4b87e96b040635a8edc6a0404605f2cb8d96b04043eca8d96b04043c5eecb7d96b04043aca7d96b0404386b8c87d96b0404366b6a87d96b0406b487dba6a0404346b2a87c96b0406ad6b087cba6a0406ae87cb86a040430 (cond (Nat.blt j 8) 0x1c7dba5a071f6d96812b6ffa5a81380965421904dc19c58c7dba6a0723fa5a8127ceba65490402994c0133a66b652941b06e97a52c14fc18b9001d6e849d0d43ad353c4270f30ef73e66462000ba860057a4cf0bd8bb092ee4032d94e016bc2b23fada81fe9421906d97a52c1016d0485544d0f90c3a4036ea1414a03fc06300f2c3ddd990b53a58d9799788c86196a52c12e63f80c87308041803f21ce016375f13b63f82ea5200fdb838041f61d6e8ac11706a90c3983a97cc1a8ba994aa46c12b10d0e440129960c8653804ab723f6da814360036fa5bc0cb863804af803e90bb73053b4372ef0b86538058cd2804d003f563c5fe2e73eb5fa62c5f61252e54af0c87438061ea552815b200a8732042d91b8052b73c0685a00ed57e06e381e1b2692390f96680653e935df58e17e82a5952010a87548043a4026195c14720ca730805b9854319047f19dc7142e195201538369369ee55281a7b854a0528c3ec03e03ee0bc0b21fa594864133b014ed2c0df8dc852680ba00f0ed64ef41b08b58e03f6e920123c63b3c184d4f5202e0fc12b032e1d2010cb873804ce1d0e186c14b91c032a1d810ca7438044ec7e7a590864166f0002ea184123e520370cafe98a052ac32a1960100ca86404a4652c04e10fdba88042fcb429508f5e0fdba68042881b43f6dce01cafdb7a048a0329d4e01 0x49c80eba54290428dd842a007e60671b512363c1a963a6b80660feba5804cc8bf05e0b12a06c320428cadb75a043fadd6011630ca53080432950e016dc0ee4702e817617873b23e0db87580696e1d2815f7438170537420a055d696e1928162533a42407eb76e94b04062f706a83e05e1310be057b25282e8518c45f82894981a911821f256406b1605f9121017a18b9b2e74c6a43dd2525405ec029d89017210fa1760a8653804bd43fad96017ae524ca7d65b04c8c5d432dd4e017b50782fccadb87a0402e1cc8142cdbfe98a0458c3fadce015682fab7e865a06dfa5968132cfe86209054dc3fa1ce011322b8875e94b05c981b406a912c0e0183885884f036e1ce0100a2b600a873005a985dc39418215fc67a7ed4fb4af4bf4f36b27221691290bdcafed8a072bfae2810b327ded8654907ae19524157c6f622500b86320505b73fe0feb638043fae8e012f85380632fe06201d5fe67a6346263032d3cc02a194416a5616016ad5fcd8d7d05857f04007653005a8c2a594e010e14cbf556ee36d07d004f8cb93b18dc6886d15c4380321d52013353bd6320c8543807ae9d9241854a62b04788ef9bc4284067033b73e07c0feba88057ed7ac4e1d712617cc4b2e9fa5ac10feb838059c58ed8acca8c9019c2e001d4c0812f71ab2f36ea6e420ddc72af653940b04ea16bc2dc31d50a01)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x58e0dc504711a30cb8658045b47c140614cd8018dedd20f51204a0b85e94b04062d0633e86e336a36e351b86816803e8481ac5aec2b02a81f96a05c8530dd002a14c010ee078487816bc5ec36e196011683705432a18e015ab3c06296ad36a0fc57c0a80a63e46bf46a17c6b700ca756048ec18770ef405c02d58f403299501472087d0590fd06e003630fca83804032a1501cafe96a04ca04d1e8c06227363630feb87804ef1add1885d15d06c41c04f8b5ba071338472a85b94b051eb85309071f6e16814a9d6e52c13c35a057e13bba8e96b0407310086532071f6e1a81865b94b0405f456a0fe985804ec5ab10bc02a5494100986510402a5940122e2360fe9658048dc4c1af832a152010ca8538043fae9e01eba8649056850f57d031d50e01754a62b049a5dd849806711be66f07c3281ea0741386f91b8073064257cd5b07f88c061286263ba3bc6ff7390c6f0329d520143d19a0189d3c19b47f19bc6f1bac18429d90e01760e964319057ac8f09d1722443a07e005dc5d86dcef406204ec4f63b454a862a044e5be1db90ec8e43f806216670741e21301b006b70c801b1bc436a1ce010af0b56e47f23403b6e80100eba850403ae9cc107c00eda850403b69dc11a4060b84b8ed0688191bc5c17ebae965a055d508c5c45304bb2b61d681135520a5b862a05d91ce02ad7f35d7a52c1 0x41d90c201c7d864a059a80fe9521905adee9ba56c147501bd5bfddcc4f8be029d2c8ec81c418635e00656796c8f9162a1c2c4bc820ba7a51334680a512e73942865fedaec589289a73d1384347a7019e1bd1bf9dc83802d8326112d06977e43d4a56a35b7c7d865a040062fc03a9d8812220b15b27f700a5424044f5fa82d1ab8c9406a92d891f6730a13ac06b060f52b1bbc3ec2dcfa0ec8239e943a17b88b0f919f86f42ec7ece882fcf7f55f413c0a40e0019a8a6236ee508dc2812ac6f43fae9a011b100a8656042a150e010793a60b30f76d9bcea019c4e9bd48e081f8110a0db81ac01d50c017e807a17f3777ee137641a489c6b57a5aa86bcfb72bfada8113701a84eac0329d5011a80b30b20f76b54ba37a5e20b47eddb8f96b05ab02d8066163e6e52c8b9566907747a06d4a21b43a26ef06f27c27472d21ca4e801f070f10ad3be3a80b00c8ca9dae52c11a50774b76b24b30b10b02213770b47ea6aa019f48b89c999c329d8a010bbcafeb7a047f82fc32dd52014af0ac3730b07e65e512d0750b1003e02810c9dbc066227f06c07f76e73642306e3f175a864a05f8c4a9a8ee9ba52c1469018dcb63f06d3f26ed4781aa1246bd22a6e516f0ca87480432a1d6015bc5b016e17a085cc5689e819c06ba6e25b7dc8654905da4032a19810f917b17a018c57a8fb1b9c032ea041) (cond (Nat.blt j 12) 0x470feda78046869f6e168152b4230bb0eb01cfcab1cf5d9c1a4193c7b97b71bc2aa1a00f03c3ac5d4fe0f80ae09a8183b14f91bf4329952010610742a5eb652190428a9ed9528163d1ef01b9818f76b52c39c195fcc6f46fd9a1ce5ed4a99ecdd8d4a87b879044ee3f652000b9525042d0789996e1ba56c12bc0bb01b8c18f40627f01ba1bc6652039078457367b22a33f12631bd16e2b11627b43651ff13c13d27727900d87320479c78c035d8dc12bf1be954d63b0406bf7819317327ae27f0e510380ed418303ed23f1b90feba4804ff1fec5a4ab06d5fac681ccca81ad403a595411bd63d5211b01e51ba6f82ad53b387e4bdc7a406bc063b5b7e91b31b563e064b9cbdeac9f0389ea45f9ce490dee465fe4663ec12a7610ab0b36e0478eba8659049dc2bd3d42e86ecebc182a02e9fa56c11653af639060a86e53f47846dae9f952c12a863201cd1cb09e46a5e905b5f905e4f946b1df8032a1cc146c061edfdc6a46ec443a2fe50182d6361aa87b954a0599ca948192cc901cc5ca49d8699e845a9e8df85aac581ec5ded1a9fd469c91a912c87a654a050dcbed1eba651904182900fe95505fa3f950c641fe951090590a546c14aaba6e54b04077b6a31387734627ed7a972126e17e0bbda7e96b05ca1de0585ee018fb4b343573000da870041f87c82a1952014656ab154ec31d0c201 0x1542b91b04026195412baf95421904ce003e615411364735ab12517b6be62c13300eda738069f6d528100182c1b43bbd86e95b04008197d76c6a3062a89b50bc0764091989dc1837432260481a40763465276060d90c48fd0dc18ae3792316deb0be48a9fd81b818ee72e7b4060a0c94bec29418307ea0feda88053902b0ec0936a00ba755050ac1887a818a65371ef6eb128a7b942a044dc1d5082011f3c7da65a07697a52c1da6e94b04ed14b294ae46c11dde8042e3707ed262c8da75a043214c2015ba5b616ea72b91b0419e177600961010590a442c1537610a055b95f02e1af8022f427061f8da50d4884b2a77e67818be6fe77a7b27f82e31a00af2bb3a328015084c1061dc18713fc00c5424042c88e59bc56bb0b556bf96421905cf4b17ae3e5ac10eb875804057b5794bf5af13f008c5d864a04872176a4bd284f56b407ef5418b56f52b237a1660762263fe061d4d810b07e001d0c0817bc066c492310ca751805af001d484415736b10ab561734a7b864a042a190e012b3643910b0432e1d601762872b91b0406e43018ac6ec7727e64a532922b1a39654309054a8a9194e442c107c2351b373ed85e94b04394de03d614ae46c10e301afddd4fc018673fe1ea1c18a76e77e10b00ab22c1fd0b163a5205705742a022423273b3243e6a82b91b041860367652b91b076a3a5ac1)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1068f018ad4260e400ca7300519d5ff2a3656c100e85ce4a721062e138d7eee1be56c10da8638055a51bfb6bee2c1061fc1c0db01c4ad0006581dcc037248c166e6781419b56fc062c4da019af00cb87004536b375435865c92b0419671a05ec7818b5063a42a1d0e014eb783ccde5801be018ad364354a01a3210032e1dc136f367061f1fe8032e0c8172e6684f65ee35ecd188196d41fec0066d1bd418a800986530510d9f9998025950c17fe062b88dc401fe94897909cc1823209065a4182500dca84049cc401fe0d5205e2271062fc1a2a15bc018a77f133e1032a60861c9c8182301db0186e066d42e5cb568c1a20063d018b47ec557acfec07f6068914a372a19641065809a999d3f56fc1a2700a865305bb0187f67600ba95306a1ae56c1061c5ff4036ea001561521009521705e9729b656c11418667f27ea0ac060337064b08ec3c81e4f3f3108ad6fdf8150e442c100951030418a0062a88e17a5cac066226423701fd93ec18b26e3061d9bed8fd8945a4187e4b5f9543190435ba33a22600c873204186a00d81fcd3e0187d42cba6f95b041864edfba8a04cb83b61ce0123e87db54a0400a006480447700dba72041f769ba56c10e40b70b956f0b823c1bf0cebd58c2e802280618c980ea098de85bd8cd97902e42dca88cd0ca8183f4558b69b952c10019756b6061a71f6a1a81 (cond (Nat.blt j 15) 0x5ca8196d060b41a3873e17e201871766063e41bc187d12b066adad8df8aa818fd0619ced1ea8caccb030bc622063c418295f2ca6d94b04076418186f063dc1b4187b129066a5ad0df0aa1ea0ca4ca9eb81a3673c063ec18653b23260638d1f179018ef3721e5cafed6a041d504201d65e94b07fa504241001a0187673f063c818f6068c5cdddddaec18c18702018fa6f17231e537506598b707929f6e1a8145a069d999819b70639c369d4e017fe061a83f5dfc3b5d4e014a0064ed2007542405d6a10a8175db84a05001c061a5aa9dc018419f1738063bc23a04e2632418a968818018e31322e32eb2ee5ee3a66f0062e514a801b061a1eb50ddcdc18ee1018b806190032e8c01494b00372e0417eb36b0019f30a27647340639c18eb06899cb0e88bd83062fc0329cc814b7062f019321b87f46a96252bf2e900183a067c5cc801950d41068bc1fdd85a8c19dda5a061a019ea06390ad16ad5edbfdba41a693670f10db8548046d436e19201062e1cd51cc4dce66f5ab0ed001a686aa7667a45c186572e0638418e56e07781b43640054210049286c8183a069958d418b642f0ed76f2d2b51c5972e1281ca8d94b0610ae46c15b20019e834183a6b1c86d95b057e818f706989d81df8193f44183f728062ec18bf0764fa7380670cb8548076e3e56c10e41a9f2e1a810db8628046a41831 0x7b6be5ac1feda649058e05087543804021d51016ec08743080404a45be135066c405b700875130418bba85b91b0459c36a14e016ba00183206aed5841a23063a978c9f819a473f00dba700419a100a9752041a6b0688c18b0061f1eec18ae062985a0598fcc19e8375060a16c58f418b61a8009421705490de0025040c110fac58c8bf1f6a1681853910b04600182b06ac4e0096103054e418f200a9742041a75063856e978019fc062a4688cdc9c97982a184201060ac6a831d4c201536410a05f8402190441dca8419057fe10a442c1076420804422600c75440550d842c117a01cd06dc1979060e40771064901e818a84c187c1360bd066d9b84ea49061069bc552d5bb063982e16d44d019602310608426b117817917a7e3001a2f481e418a7135066d5b80ea0452c0b7133068a4bcd898187b7700648cad02f018ef0be060c45ec19335f0da8e95b042dd7ad1ee14a442c16660619c0066881a2c0bb15df40150c941068f9d91db0192338186d3ba32e061dc1d418f737a2f44f0065ac182d63e3220fe2f84fa065c4266c7aa2f70a70b7061940063d9dac192234186c3b9068f5d8ccb53bc196a060b18f4c850ec193a3790c4c019b0063a81d044790bf27217616962316a121d86e54b04076906480b061a8edc18e80720649036715b30ca8628051d8dd89bc9c400648802195141)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x143638384f016dc1a79065818e4bd01a7b064a019fa7b50780773c1a381be1dddc38187bb1950eda838043b6a1e0100eda84041818983b61d6013e906b46b46762b6ef065f019fe5630b36a106e250c4a002996c81a74064ed8d0bbc19f57b0073286e5dc937b600eda74042e8186b068c81c419f2069d4192246700dba8204ddc189f890a899dbb98f90faa1b652c16d6102e4a91864ea84d92b046c832a10e0172701ec819c19f742a642b91b05d76d9281001f41a419ea5a9065898c4193215ed5cefb6a14a412ac2f26802a194017b96a9064d04f1b8c196a063d86c13dc1a30061c06b58d4187b1fa089f01e1cac7c805a6064bdeb01e419f16763381690019e6067a1694192e6274c2063d018ec06a43956b3bb063f17dc05a4069a018f500dca8304f06799175ca82a0418819e306990192b6242bf060f1d8b1d764ac175b942a041a3d065b5e902a435fc5f24c4900361d4015d0edaed4c5407f559b5a001c9cf836a19601063d0fa86b94b0402ea194117f758642a05ad9d7698a813d40a3075430804021508416f15670da84380400619819ee066d819b8063f9706a84192e5fd06e7e96f9007542104994e53a5ea063ac04c19b0066d019b606bfd5cc18fc5f5064b17ec031d4c817431d4420106593176a0a8130e9802a1d48142b42300a873705aa818b500dc8560617698a81 0x11ff069fc18bf4ac1b30659419b906ae9a06ab59c8fb41811d9cc959bb69952416b73a1061f4187f42c6bd2ea3a73781b71b956b0018b006580c067cd74fe5f4066b59f0193b4a83b966a068f4dec197d6766703ac3744aa1b10658c1a211667e216e73a951a040259514106ad9606aa4fa4295c00a973005cea442811f0170061b819e7067e4de056b20da653804dec18770b35214260764108046bbb69906411b76bb00fd6996d06c106c941873064b9ce50428100c4f35e906ab4d06a81994f811fd3066899c419fc0618c19ee066a06064e019302251a647d00edba104eb4e80dc18f88a06f81a3108192516722613e0179c19a066f064b91eceb07c01a70066a91067e81aab723a65b91b054d819ef172170fe95409040064c074ee07739790197d66c06aa0193506181de84f9a8018e50cc00f965505a9c18331613a93a847f4776ff066b15cc00b6064b8c07577813c67e0638dda0183e153b0183c0d86548057dd2858f5784197a66906a94193243fed8f96b0436d952011671e44776a36fb13d16456f060bc19a83a54733a4016f81aa200ca875041a740701c1a7f065998fcbe8192e3f347947106698192412c061dc183977d77362162d00d952505d4ae46c16f77bf57b56b1390bb67d6a91e0101cd994197817f5734afcadb65a07e594864143700183463a63042f0730688c1a75) (cond (Nat.blt j 19) 0x5354bd1d904062b31f595281a8b654a049ec291ea80068b802150c813b50b9069d57f80121188d81ab6498b419a43f4061852a46e09d919c8d0c72f066d82fc19e66b5069809ddaec2a0b06484c88a800148d41ab5063d58b110668cfcc18604a81b7233067bcb076066d42f8192f06bc0c06685cb94a14936ba5968100c7522040321498157f069807b48b419e65736b322f2fe0a40018f9063a43f0734fbdca90f01c98a019b10ba064ac183a065fc3a81b3406bb0197906291288afdd99ad92d82b5cd8352452c2f9061f0bf41f438c3b5d4a010c4003e818e72cfb4197d72843a0628818384a02bd7646b40ab73473207022b1589819af0b8066fdab81a396a806e4a4ba8f96b0419cea7b7ee9e81965431904be04b01e000f662206b98700ca8700419763e872d060cc197806b065c819ee065c0187d47b2262b873f6af4af5a9225008521104021484c10ca8518056e948b236d968106547b001a790665fc06b801819e02bc1ab33f37d4994067ec5061e1ef1e890ccbc41b2c11095af88841911e80372d8c137f87cb65a0419e717e012d4e845f419e6003b10067dd2b99d01897e019b16a0066ec1967064fc8846d52b01aa13bd3b166e069845064dc3066959f0ed019ef3b65743a0c8fed6a043edee4ea5afc00c19330a93819f5654817d819af67e064f52a8eed9b01a3f37d6ea 0x106aec1ab911cb01a7100ca53204e8c1a6e527c5d872a049d89dc016d065cdf94196d7b706484cc13cc1a3c0fed7580579043ada5d864a041a6c0feda5805cb8af80541a385e906ed418bf062f48bd49dcb5ca4dbc1a6a06b80da5b942a0509804d4065c959cdbd5e41ba1062bd5ed5c7a614c241f98530905dd4029d4c0147646e069943b294e015213ad064e32bb61e817284e84f0068c72bfb5e815e1d7e965a0579819a1065bc329482016a73734fb064fcea04062d4d9401d90941d76e94b041be93fb01d6e19281cad864a0435d50e010ca430805fa00081a34003065811cc0081a30004d19802a819419b7427061d1db12f07ad926708197d065fcd3fc067b40064c01bb906463f066d909818734bb1ea2a8611e5e761122067a03c44841b6b6e106c8c19b01231264ed094ed58c4a8cc44940064bc18ff06ee04c82a018d095da98f819b5061c92e87a4a9d747806885d0679c3c1d8048448849419365b000ed86504c63b06c8419ae4eb0ca83080498c9941ae5064949891c0193f7019b1067d44941b796e4652910b0431d482010ff6ba2fc008530205dac8e4b0054203045b08c8d654a04a8832108201843910b058943800128063d4d23d06af418fd6346419ab3fb061a12c06fc8ec19f74dcd91a1d801f819ed6bc06be019a52397705a400eda6507b59486411c64e023857c236))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x4007e5e228ec15f97901bbf2d5b002e9d8c156906a895b59ec47f136300a75440529848979018604b20a74308041923001e81bbb5be18eb15a019ff061e8cf075660cb8538055e4cd0eb9acd7c4706c915b56ec1b6a0a87538043b614e017ef12d2a685db64a054d000755755bb5a76bf2c1a38569101bb6066b402ea18c15601f27be3a909589598d852e818f0001b32069e01a32067e0767106eec1873066d97cc18b96bb13806bc81afe3295c4e84a4a89653100699691af08068d5598706cc41a77068c419f706fe59c01bba061c9c81ae818b658606f8019b5062c81af152c3697f0666c86d94b04aac21e63270649418b73a601b901bb8063f97800150c081f96430905152c001a7263b067c938c182d2aa065c0efd49c006d1a01304ab57e6b600cb850041a2e53f57f3a76538508c02e1d4017be3bb155e0036e140100db75004406cf43fb616013ab33e3b90619df956e5cdce95efc1a7c2c1af20fd5bd289d9494017a4a5065bce8d2900179065060949b55e44a41bf237552b28206aa01a7a35cd40065d8dd018243fa67c26806bbc63b65263b90819af065f9fc1ef13f819300699cd1705f8706a400615255236bd00dba3204021909417b90619d3ec1a640feda38057d81d8067706ba96d5a9c9f17b41a62060fd6c5edc9b83d41b6e4fda5db64a048cc3b694e0101c522264 (cond (Nat.blt j 22) 0x1061f0021d09014f36eb002d82e01a7d77806b8deb8183447363406d8cb9c5b95dae9fe5ac106227e061002d81ab9068f4bfcacd7b81b7f2bd066fc187633e2be662002d87a42d57a5098fc57ec0329d4015e6071846b01b295b425d3a1071f832d4c2014236ff5a100dca85042a019287327aa7a206b5a65a4067b819ec060c01b53c01beb0eb865804ea15d54a41ba456b079069b8aacae419a5061cf1761d2810c54308040067802b82bd7a97c96b97d12dda3e021788fa8306089de0196406598f992e0032951015b35b957f5f54eb7a742b066d82a959c187106ac028419f00a2667002b02b57c181ab00dca87055fd6fcf9ce181ae05f13e03fc0666e33bb06cd820649d7cc18bb4f157d42956d56542006ab81fc193563f0a03e56650a37e947d002ad7b8506afdb881b355b86205be3e63bc5aa4c021d4d816f506206506df90d13431062a4036a14015fa06080adc4f95981ac006db978ca5eb4c02a14c815a606d941aab069e41a65068ac1a81c2d67c6a406ff819a006299c91cd1bd88bd5d818ea06bd71db652c114d8173ba0ce65ff41bbc233579864c92b04c06dd4af97f0e6f85cf562006dc18a3070a9cc418e75bf6a15e10679818e3063a403721d8106c854f0ce0de5306080af19d920019b30a15e74aa7f5f65431904d9854aa5a61265e853a0619036e1d201141927 0x41b0cd418b8437610a059d59bc18ad0087611041abd06cb57e1fa19eda8619040072b41a341419b2069f57a95b1d892accfc1bbf067fc1a731fe7ee0a76108041b2a061ec19bd1f90d0bc25bb43c46646566b0a7330008a01c355337ec33d06ef419fd06fa51fcfad6941c2f4625b80019bf6651ff32446306f990e96e40068c43c9707198f06bd41a7933b6a65e606eec321d46010c875280559a9d6e46c10076520041834155808068fc0190800106993fa50824163a0e400d8752042d000ea33306ecc19f306a9c1b96f16b8ea4b910edcf2976dd281c5db74a042cda100068987ec4069b96ed4f5ccccc01bb0067c01b3c070a1181efd0854981b6006bf019bd096b41bbc4723be578070890d56ac00c1ae942d67443732343b3225b200394cb81bae067b81ae85b736d2bf6710629cbb400688c9070e018e4101c230da7628041afe7bb06c7310658c193d06fc9687b6be5ec157c1690a64344330a56347363fc0038419ff1f51b906384f986070d41956cce8c18ad5273a0060e51d9cb4193b432065841be757f57b3b8060fdbdc429784eb836a1d6015ae2b57b02fa0a47340a30019dbe41b6a1753b50a20a3002f8447717236dd68106b99aa4b941b38061fc54f76ef002f06d1888806b9c1aa17b277c5f65ae5221c18bc37e060d050087541051d02150c2015f206b8da98b881b35)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x41ab3063a16918d81b2b7fc06e9c19f206af58a95f98895b5cf81bb906c9c19242f5094ed5c0ed8ed0bb0013573d67b062ad0dd4828113a0099c1cea11ff418a762500dca75041ca4071cc1c7106ccc182c0ba8658054ec19eb066b599440a50a412e06ab898c8e404c19ac2d8881ca206dad7983092b99e169d3c41a7f001a6e48a62107285795abc1961064fd2a01ba8066ac29d4c20106da41c235e8ed87549041b305216bb4ad062dc3066cc9c802590cc1238466067e0012c3865fd071f5784193d064ed7953fd2ac1a345ed06cb9afc197106ed819a70fc06d8034741236e50a76428041a6d069d41ba947f3e0004a88f4c117ec1c7b5bf064ec19395e34fd4a9068c97ac1bfe066943e81c290fd0db7538056e44895ef61ba52c10049c4984909066881b6556c27866c72e06ccc1ba90c19e2064990ad5bd0ec236b1ae4ea5e4008e418710c18275f306cc15cd894006ac04908e04881b631c19a056a66a2b6064c8af8f814f9cd81bad06c9c1aab36d2fe5f806fb41b6b061c02a194a010c8652805af93ed7c05b3597ad2c156f2656215f74f306cb0bf9ff418270608c19eb16d529410a05ac3fad04241062840068f03f81a3d0718c1cb5341a7b066e8898025c40c106ae81aa43665f106f980321d50134321c4201068912d0e723181fd7b56fcee8bd51b001d90c0176c4930e5 0x5bbdec41a61225070a9994fb08a40381c637c1ab76c190180ae98063e82a5d5201073c41a3937963f2fa7fb6a937c00dcb5305da81b7f33012a87cb54a04db0196706ce0f95df5aec03721441068f0883b63e56c163f369223063b4f98015e76a00b7858c02c600c95250402d9b0038900d9425040301c6032200d44036a1d0100c7b400c7bd00c11fd802c406084029fc002c196700a065c00241a2b008069a001c1c320076660060719801c1cb2007073c001c5a4cf801c1aec00606bbc0141af600406c8c00c1b680020708401621614818b53d1e43b29ce016a6768067e81be320506ecd5e8eb0e95c0c193656f067c87ca6e95b04013c13e27213f3c18b2311d9a9019f83e862c19d981be10d5e0ea8e8c18aa5ac63e06cbc192c5a03b74fb0709d8d1a77006f9c1bb1062e8182056a4fe0054307041b6033a6ed32932a1b9004f09c043418b0291d1a8819f63e662a76406efc1b2d0679018b24283a11e463c6320eb6548046f41b300718d7e4182116a06b88ce05941dc4004e04e89b8b062b884726a0067d0f918a0276206ef55d0e98dfc18a65a863063a5818b67b0067b0bf4bfc1b3d3376ea326004e84e49b4a062b4747167f067ccf8d89d5941ab6067d418eb06b8169d8b58e41b2e7ff06ea8436f0c84308041a2c00c874404013713626a1341c18aa111b99f019f03e0624562) (cond (Nat.blt j 26) 0x12c2a02cc1ca14ac2aca5cb64a04007c0c18c2cc1fc29897b4854c92b044d52a40141912b401418da9c0141c9da5d862a04010291fd00107b5fd40101c6b003071b00081c6d001f8bf429da06f34182b0ea87380420e67ea6b266a001f81ca40700a0641e01f02941a02841e482dce4fad0b09bda948b6a36d968144032d94814a067b1c1bb063c070f85b9088193d0a8720805ec9cae442816b706cf81ba6064f615318ac185cb64a041c6c277001dc7801ec1d41f81c81d81a043e472672872000a7526045a01c387a13fc06e99eb44c9acc2a14c20106e85df8006234bc418c906f1bd3cd9d5954bc1b72064a41b2016d00dc86305084192a073c452647226720a7520805cec1a21005420207e5908241001c81c4a06a068d3b5fe5ac1675320a7db65a059b019fc26d071849b00081cdea400819819320032e74aa002071bcc001ac1a59ac197906bac182b00206fbc006b801901ad27018c1a419c19232d6e41cfb201a3f146135065cd0f836b9669060d7e6148641001abe741a418902e106b7c19c6068f419215b710ce61f25528106d869f255281131065bd0a47073dc1a3f3205333ed063dde94fc1b8c7bc8cd9a40064068c82070b419ea7b466412c0116c19c18ddb41ba0063fc1aec3ee7a756d6e566723101d06ae41c650626818fc101cf45b237c66200dcb83042068bc18fd5bd 0x400830e46e8003142ac7b001470d0dc0102e422bd004241974005692ec0101caf00406f0a91b300449e8800d10699c0101bb500406f57100306e5a60020a23a7002b530b1442e5db818261a5065d03081ca74b242b76c001b39482c4e0a30b90ad2c2c81b42c018251a47bd06f896c02069ec5b9e7bb06ef9bbdfa50e03060cc182f14e9c19bd0110ab2c2d01cb70b80ac282c42b41b02bddb018241a3065c9ae09ec980aa0706ef5bb9fa10dc50075423041831874d92b042950c2013a3066e40)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v617 : CC8.value h 617 = h 2 6 9 := CC8.value_turn h 2 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v294]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v617]
      cases h 0 1 2 <;> cases h 2 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
