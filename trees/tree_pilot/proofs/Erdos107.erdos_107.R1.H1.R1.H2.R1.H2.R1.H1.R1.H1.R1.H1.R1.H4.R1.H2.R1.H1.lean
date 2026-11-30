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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,true)],[(18,true)],[(617,true)]]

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
  (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x400ae0fedc380400ac0edca380400bd0fcba380400bb0cba8380400b90cba7380400b70cba6380400b50cba5380400ee0a985380400b10cba4380400e707654380400ad0cba7280400b70db86280400e10a765280400a70cba3080400bd07651080400f90a531080400f80ca21080400f60c821080400f40a821080400f20c721080400f00a721080400ee08721080400ec0c521080400ea0a521080400e808521080400e607521080400e408421080400e207421080400e005421080400be0e10c321080400bc0bf0b321080400ba0bd0a321080400b80bb09321080400b60b908321080400b40b707321080400b20b505321080400b00b304321080400c03f72c4101a000004f0403b72d0101200fcba40401c03fae54101600fdb9504051100edb9504048f00edb9304040036ea44100b00edb870402403b6e14100000017c100cba8604068032a61010000001fc100edb77040000008f04036e59c101a00a876304009e017500261d94100364009c013400261d8c100900a9852040300261d5c10000000bc100a7654040000003f0402a610810040098745040000001f040261d0c100000003c100876450403402a58c0100b009763304028026188c100800976230401802594941004009642504010000033c100963250401c6006321204000000bf044003210204000000af04000027c1 (cond (Nat.blt j 2) 0x1007cfb6e9da41007f4787fb65da410030f800ba9730401f91f01ededb97690402291ebedb8769040227eda8769040225dca8769040223eba87690402211fefe987690401ff1fc1b1ed987690401e21bffedb9590401bdedba7590401bbedb87590401a9fed96590401ba1b7edb96590401b81b5fedb9490401b61b3edb9649040178dcb96490401eded876490401ebdc876490401e91e6f9876490401e71e4e987649040177ed975490401e0f9875490401bee9875490401a1edb654904016fed965490401a5f98654904016bed97529040169ed9742904012e177fedb32904012e175edba329040082e00086c800c1e802ea4cc1004a85c85bfb6e4ca41004b86a261d4ca41004b3f994ca41004b069261d0ca41004abf990ca41004a3f950ca410049bd950ca41004939950ca41005884ffb6e586410049372e586410059c4afb65d8641005dfb61d8641005d45cba61d8641004d7b6d946410048fb6594641004c7b6d90641003ffb6590641003f7b65c86410059ba61c8641005f44a7b6d88641004a849fb6e5824100497b6d902410048fb6d84241003c7b65842410039c3fb72a01003943fb72201003d83f2ea2010020ed004b83cc32ea6201002f83fb71e01002f03fb71601003b432ea1601003ac32e9d601003a43f2e92010039c32ea12010039432e9d201003ec29d95201 0x68ee1ca8100dbaa2e58a8100db29ee58a8100daa1ee58a8100da296e58a8100d9a92e58a8100d90ac28ee58a8100d88aca0ee58a8100d80ac9cee58a8100aaa8ee54a8100aa28edd4a8100aaa0edd4a8100a928ed94a8100a9a0ed94a8100a828ee50a8100a8a0ee50a81009f28ee10a81009fa0edd0a81009e28ed90a81009fa14e98ac1009f1d4e98ac1009f210e98ac1009e9d0e98ac10039e12a5ca81003949c20ea5ca81009c94ea1ca81009c90ea1ca8100bea1ea58a8100be216a58a8100bda12a58a8100bd09920ea58a8100bc8991cea58a8100bc09914ea58a8100bb89910ea58a81009890ea14a81008ea0e9d4a81008f90e9d4a81008da0e994a81008e14ea10a81008ca0e9d0a81008c20e950a81008c1ce950a8100af0aaa1d658ac100ae8aa21d258ac100ae215258ac100ad9d5258ac100ad0898a8a1ce58ac100ac889a14e58ac100ac0891d4e58ac100ab889210e58ac100ab0889d0e58ac100aa888150e58ac1009da1e594a81007da0e594a81009ca1e590a81007ca0e590a81008e87d950e18ac1007d10e1d4a81007c14e1d0a81008e07c150dd8ac1008f87b90dd94a81007a94dd90a810098a1d2586c1009821ca586c1008fa1ca546c1008f21ca506c1009c50e084281009bd4dc84281009b50dc84281009ad0d484281007e87dffb6e5a41003f87d7b6ea5a41)) (cond (Nat.blt j 4) 0x45287fc7cc7c42a1d4e0100b98300448c9ac3f6e0e010028478c02a1d1010a87438042a10c2011e2226cad974a04bcc03ee2b01b83203e83390be4202f63310f40fca438041eccf049c3f2e4e012e0186c053ad0fc87380610a586c11c03f2e10113707500fa0ccc2e003b659412fbdc874290721f592c13a6ed642190403f3edbf98b040231cbfd98a0403efdbae98b04027bdbafe6b0403eedb9fe6b0403f5d97fe6b040425d87fe6b040423a87b96b0403fe987f65b0403e1dbae65b0403e23bfdb9e65b0402e6ba9e65b0403abd97e65b0403f4987e65b04037ecb7d65b0401f5cad985a0401e7a8b975a0403b1dbae64b0403b23afdb9e64b0402b5da9e64b0403abdb7e64b040379d97e64b040377d96e54b04036ccb8d64b0401e3cad984a0401e1c5d984a0403bd876b94b0401b1a8b974a0401afa5b974a0401ad85b974a0401a985a974a0403b0875964b0403ae879654a040326c3dba2a040324c3db82a040322c3da82a0401ab320c3d982a0402fec3da72a04032483da72a0402fac3d972a0402f8c3d872a0403ae2f6c3d962a0402f4c3da52a0402f2c3d852a0402f0c3d752a0402eec3da42a0402ecc3d742a0402eac3d642a0402f0a83b62b0402f0a73b62b0402f0a53b62b0402ee853b62b0402eea43b62b0402ec843b62b04013ba8b972a0401392bea3b972a0402bc (cond (Nat.blt j 5) 0x122600994cf4e8d2941b8b842a029c6dcbd49cc02d949412f827600b6425043f6e160117c0ca8538043f6e120117e0ca843804d9cdfd2a83f6e9e010fdba88045c6a1ed96c1a87b64b04496a12d8ac1a8b654a043b6a16d8ac10770ca8308050b10a20e584281742961b05d4a586c13781ba1729ff9ac1cafdb7a07f99086410ed00329d0a010ca7528069d2d86c1a75b64b0421d04201087541805d7a9ee552810b1008a11e0198ea44b91c0d98dc0188e1c1b801d90c0122f10be45dc5a43f6e920132e06a1620700ca430804f2712a12671690089056c19c9d8a807a8d3b507abad974a042e4284c8c02223a312846a612c9b3ab70180c80029d0c013b21802ea0dc15c18c9c89d01e0aa82d89f07902a590e0137e2ff20eb01d42941f4c96eb65d6810a7543804884b85e010c87f0df44881b07d8fcd191206f47a4ac5432a1ce013393632ed16b13d0fdba5804ce8c88aa84c88e819c3b85f8035951410bb0cb8738049d32bf6e2810fca738043f294e01ca7d64b0729f596c10a7410804029d09013ba32bcad975a047d110e20a7541805506582c1e654109061ee552810740030fdba38044b06007a402a1cc813710ba8738048edf0a7642804a90013516d2792fb1f5729641a04ebc04352bb3640e942b32132b3f336833c32f384cc4943fc3dc9e4d0fca83804025d90c1261 0x1c5d974a04033600a9752050d0bd41f45c6169d0a8142e9f992c100eb81d184c4d8db8f894941cd088ce90ec781488fe002e988c14230682bd2bb0c87538041e0a1ee00a75300519083a3759642a0428c49529c1fd0f50c4a2640cc901b0ad12bcaa829ae97992c1003210c2010874308072365d2812b900e90fe93ec1a7236e9e8106934812b33f4301b54f708cc46383f87c43ac03a44a14350feba880402a60c012762baba7e65b04800df8fc8ca8b801b0021d490147442a1b547c0631c02ea58411243383b03e81ae4f03e61bc32a17206f0e71d1f47a83901d01e1ca5946810650874208044f8ee08988881b90a584281fe6521904fa04b01d5670ab9b6804b92a33eb3234e30ac750906a53acf843cc99c98c8f51890c10a91b8494c94f8ceaccdcccc3fc3fae8e010a96108042a590a010a287a964a042a5952010a96538061ea596811be3e068df3b594c6413773b51231492b11f32dd00b873704c0feb73804a8edd7992c13802ef3f817d4bf3b53bf0a97548044a829cac160ca543804ab4586952d8ac106046d000261d4017c9d118d222e008c5b0b03f82333fa3f22a71eb17d4c0210c08112022e13aa8b954a05d0e582c10cb7438051889ddd0ad86c1087543805cd75e64b072bfb5e8100ae8af08a8fc402673e816d4af3af0602e74a70702e30aa0cce4ae402ea0c01))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x14b31640e45354724ab4fd0a875280580a61b71b522b1712003aea14107eb87e65b04bcc029d490112f4b74efcbfe98a06eba5d281fe97219040322144a128c8a15a91802843fae920127123d42916b0fdcafed8a04db361f996c136122300fc82e11fc8915990f15a42dc1f01dceb85e8a0652f61020713a04038c1f53a50c09801e003f147e22356543b06546747a06f2ad0c874380403ef3f11c188bcd3b81e41d0ebc7b42d45dcead08d5982d11f088558d1b0bd47bd3c8f8402e994c10bf4a106e06d06f2e84a332c0770ea1a487a954a04c8d50a586c10c7543804bb71f6e968106200fa559cdb41cc1b8ea44d42bc5c51d87ed4f50cd93d1b0ccc2cc300a874304bb82e93ac1a0391a00f9d594dac1f8cb41c41b0e9c4ccd3315d1a82a5d4a010ac16e3fa4731f853a43043c0d1e51b519c198a9860075213050acc34e1e10e10bd5cb8c03e406e0693f84383704711f653842e372a87b62b041b83fae96014b923007842800f854fcd952f81e0c9c1ac198e844b4732b0a71693f546e1f353542b1844e44e228eec9fc2150c2010a9743805094cdc05651370ba00854260469c6cc6e50f803bc53a3604b907332206606137c1280a9753804c9428458cfbd0bcd9d1a07b54bd0950c50eb2365d6810c854380420b510800ee0c4bd4b9854a62b042a90e004af0054213042b403150901 (cond (Nat.blt j 8) 0x11f24ea5be0a3646b4c806c3b5948641011d1306037a5770a35212a60f92f25d6f042a4d87e64b05743716f3bd1e00a100fe655051e92804894c5198047137d2f11255e20f636152a0a01b65262e55662ed0fc4fe74ddcab42a1cc20147a0074302044d56989dca840261c8412e43bc3e03be4b61a34e0076078bae975a04df46e8dc4a94852c4610b96528069ee596810a75208045e89a35d7a52c14adfe94109054990428100df150d842c1d7e954a043cffa5442414a352c01690db81c469d3dc4a13bc9d0f447a8ad94dc32722b84aa236ffa628101180db13b49c81bc6984987a0ac94c46953d4ad14d494b20e53302bc52700a530204af43fae0e015a6295f91e07ab61f952c1537610a0471a90db8738061ee5968142ed96fe5b053e119c00fe1e04e582b961a04e948ec99c03f6e1411e2015dcd850d419059c3ed5d538899c03b658c14a80a8742804694d9c800fe965046e86e06f02dc8d0698c913bc6a0ab32bfa62810ca4208040329090146b427610a053ed2828ae58681016a1b17e36013217d4a04ab4b94383ccc002a1d5011780a8754804ce8dc02a150e012230feb858055c3617992c123d0c7fd380837f17a0c5430804ce07e004b22374790a54308042f0788584cb10f10dd8428100a5424051d13f614a586c100cb04c95bcbc0b8b72a5864136d00e88ca8cc8d98d163 0x11370ff4241754b62765bd167017fcfa55a8b941c1a5fb46d2ef23953153c2231ef222261572108b88bc8b5094fc424f142b4352301e53ef2af0b84230b44e33e1616f0ec41a54012f195fa5691613383303ae116c55e470e6336dae974a04bd404ba3e61ff56f5d7e11a88808f81ad59cbb1390f801b0bd8c13f33632e3303aa5a100dba32056b83ae1ce0157107a00da730043fb68e0142442842600feb8504cb43fb5ce01526fe8721904b9c1bb6ba1d6815713b64a62ea0680b9653804784abc1a53d41a94d904281017c4eeced56c98e47d1590784c53c2e162317500fdb630403fad9c12295214e146d4692263fb3e92ad5a222c1a91e9ca8d64b04780039951411e43a7ca8d65b048f87846b82dcf8180a20a42e014021d4d413ffcad875a043294c20100ec8021d4c011f25603a90a55a401798ec14c4ad88813e02cc6d87a54e41c18b8ea969c18d14b84641fd14fc8f815e488c6807829ee10a811bc2711ba1b8cafeb8a06e1f992c100eb01b0d43c2a00af452a9252d2b0107b453b6e654309048cc2b47817a4036e1c8100ea57ed4a8ab42b0cfca43d1e9701a4e8d6818a46bd3c4eb4f9c5e499cb1ba0aa1b5014a4a90943c0ab00a8724055b20a5906812aa06643627a64df89e15e46a85202a3f9904241fe65419041d504201016e0e8948caa17a818834322764680a51bb1a8)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x13313270b0467ed641090403660c810b1102c04d40528687dc2f16e539869d190066743142b6286b15b234cd57f028998ccdd9e47ac1e01e4a855e5b84a90884c8cbbcba42ccccd9bc3fb60e01729610a043a4036e0c8157287b964a04ebd2f7fa508641320d65e94b041d4acc9810d44d08bda8c8e47907f61f6e968158cc845b3235a72b61b044a8c9c8bf69f992c10cb0109c980ff6a1f592c1349013e53ed0941d9698cad9b46fc1b01b558c5b55b55bd5d9d6704a53bf1371be66517e1d5e88b94b52e52d483af4674354315ec196b85dc4a402a5cc010c873080503fd739610a04fe97e55997d4031d49011f117e12c2a9348d8ca44a883f7010813d183ba1794b44305284625a132666853e1681325753aa66b1b900dba82043fb6a2014ae56647e63e22700a8723041b86dc190194d3f72f126c5f41ed2b52b7067a7b942a04a908c44961e950a81da5e64b04c88700a875304fc61d6a52c100ba755057a81d508201a52b61b045c54e4013d00c8754050f43214c201013951a4712724eac5a93e50cd5c8bdd8e54bc48d5b14ec021d09010f513f0074213052f57a04b035e243da75b62b047c84a8fb04a406234e114e9c5991f4fe53d50bd5b8bcc8f54dc3f41b459721f596c1012fd18c33a516447b3f74f342d56c2f16335291330fd5663795607069524d4d4021d0cc13f24362ba 0x126426522b22c01af88b17d0ed4ecc2bcdb42c93c406e356811bd57cc32ad13422b3949929079d7e423b43b20ae36c0b14f001b8959c30076420044c8c5244a21e55f76f32ab22906c63b5f13766b82ac2ad0ac5a60af2d3b8da805f006b3730e03756b72290b60b76ef4696662119c42b00c8fd2b4025d90415265226ac7cf80184046d1919422ae4710694232736ed5ee3715b532b0ef27e16e2790158158854644666635ed0683706370bd3726b42260b30b45aa1b46b7179208955d1480206e5f306f1e142047e2bb23c306d43b8195e3f874db16c178c19001d3fd6cd3ac19d8d97b0dc5accd9c8c56b56860a5902812a70ca820804ea404e067153e0646335e936e6b05b217719488adca8cd2213c6e8516000875440549cda4a8c28c299394d8434fb4792a41bc57d5eea8b642a0405391be2e74255ec01794da9ab14a94b0180d4d8a42f8053746363643d63a5e47cd9c2d19d539cda5aac7f42a82ac0321c9010c8720804321d4a01623115a06e4ec10890817a579cb88ae036a1ce0107b00da83704f0e053e22e147019994c59628340190c9410c8153c17c46d5caa58681007d19b96ecd817b4cb93a83d82e590e0153b2f9010e16e5433c0a933e6a01f207f0a05a05204fe1c8f99ec4dca9649053ac6ec3c94cc3ae1ca01138672019ad2ed6d8d9d13390a633b67d1ef07c07d2a5) (cond (Nat.blt j 12) 0x10b662e0651b706f5bb0621246343b96fb26d0fa0fb5f15fd0cb9758047b47b87bce8a152586c127d2a1b9c541a0528a9cae46c10a83ad01b91691ad4406a53e1d8d488d2f0181be499c6c98bced1bd97b1d26c2fe5f8007532505a811dc01d50c0112c2a11b12620e101bf56855fd48d7d429d9d8463243f5e5758b0ec5bcd7a47cd8990e47e019d4ec8812e5bd89902b42b96cca1af0fc2650f20f34e54b54f92362282783334752a3da7e65b04ea0369d0e010a117b5ed01be94801916c075385f05280a46736293ae6f05e65fb588896e89b515263a2199f49bc9ab176a12814bd0c5d93852ec8c832a1520127326f67701294021d0c011764ec5e81806f54fb21890c52137d3a96eb7d4cc1fd9b911fd5b52685bd5ab0097613057a94897d49b8784db079032a106012630084211052daa0ad86c126c5e322a166542761b0431508201017f4e89b916e8e6e72351a03b23b0153e8036a0d010b90bc5d4ac1dd99891f55ad2605a35e34fb283b08d438838c021d08816714b20ca8428049a48e498438ccb4988c859a88ac99928ce948bc8c005f937e6e0514a01d198c61f25aa23d5b25e04f85b63ac2b729b8c8c45f16816e072360e92320bf0e00b70feda58042cc036e94813f22206ec47823623f6672631f34ac3a2087520804bf48dc89cfaccfc8f08f51fd4a58428166922a5b8260 0x400c252c1e600306e37f00306b3f20025e50022d598009edc00c1916a5b964a0400c22b000353d0030614cccc00da1ec0035240024ff16b01706140f35e24d913e077ac5ac6b7ca8d96b0729f65ac10a8652804bb4bcd495ab8201d6e196e52c15e36b036d0111d64f86c50ccf8ce4fb06886cc6c8db16e8df0bf3d950c24100f513d9933753206b7a40b96548046c17e46bcde4da401ca00a4302040199ec0199f801d9cc0213bcbd4021aa40212bc01d2c00192c4018400cba30040182900150dc0116e88fc01dbc80372ccc10065330055380045690035720025af018fcf91c989e04944bc4982e81c080a8720804c8d3e454e12fe4b50075202043fe652090404ba1024be2fb06c3204e20b64722e063b3be6223661bc3221bb324012e5ca54c44a98e8efdc849cc4804841ac32ff2b35b94e10b546f6663a52f362126436d4f31a52653a71a9cadb85a04f89bd869805ab72952f0660690b36a21286383bd6ff2710fe0ff5f51ff62162a7220732705bf1bb5900b963e63262c0ba46b4615f13441f9087c47c87cc3987d05c0a8ca9d7ed2a42bc2c0ed406ec6290b26a13d8f51a97c031f83094ae26c06872126f1ba6373bc6fe5f40e90725be0653265fe4ba4b40ca753805ab8a84ca129cb8802874ac26a0705bc08a852c9a847d4052d242bd9f8c63a4675ed6287276fe26c0b5))))

theorem ok : empty (outer blk 13 700 14 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 13 700 14 CC8.ok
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
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 2 6 9 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v617]
      cases h 0 1 2 <;> cases h 2 6 9 <;> decide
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
