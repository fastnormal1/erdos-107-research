import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,false)],[(837,true)],[(838,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001a4032e9d810019c032e9c810000001fc100edb6504006200cba6404007700db96704007500db9650405403e6194101300e98650404402e6184101100f97650400ea00d87650400e800c87610400e600b87650400e400b87610400e200a87630400e000a87610400be0af00987650400bc0ad009876304010032e958100000017c100cba520400a300a98520400a400987570400a200987550400ed00a76500400eb008765004007c00987470400a9008764704007200e654504007000d654504006e0096545040000008f04036e4d41001b002a60c81001b40261cd41001e8021d8dc1001e0021d8cc1001f403990d41001ec03590d41001e403590cc1001dc02d90d41001d402d90cc1001cc02590d41001c402590cc1001bc02590c41001b402190d41001ac02190cc1001a402190c41001b002950c81001a802550c81001a001d50d010019801d50c810019001d50c0100189d0065432040000003f0402a6088100000007c1009872704006c00765220404c0190c9c10110064323040500150c9810120054324040400150c88100000003c10087613040180190c5c1004006431504000000cf040190c4c1004005431404000000bf040150c48100e00932130403001cc844100a006321504020018c8441006004321504010010c84c10000002bc10043211040000002f0401d94081 0x432ea1601004b03b71d6010068032e9d601004a03b719601005f032e99601009b83b5d9601009b03f1d9601009a832dd9601009a0329d9601003f03b721201005c032ea1201005b832e9d201003d83b719201005a832e99201005a032ea0e010059832e9ce010059032e94e010058832e90e010088832d50e010088032950e01007f82e550e01007f032150e01007e82a150e01007e031d50e01007d82dd50e01007d029d50e01007c821d50e01004b832ea0a01004b032e9ca01004a832e98a01002c83b714a010049832e94a01007e031d94a01007d829d94a010048032e90a01006882a610a01003f032e8ca01006f03150ca01006e82950ca01006e02550ca01006d82150ca01006d01d50ca01003c032e98601003b832e90601006b83150c601006b02d50c601006a82950c601006a02550c601006982150c601006901d50c601006d01d948601006803150c201005f82150c201005f01d50c201006b01d948201005e0150c8201005d8150c420101c00fedc404006d00fedb304006b00fedb10400695803b72d0101400edca404006500edba50400a600fcba40400a400fcba20401cc00edc940400b700fdb950400b500fdb930400b36403b6e541002c4036ea44100000013c100edc840404803b6e1c101000edb8504007100cba8604006f00cba8404006d00cba820402003b6dd41) (cond (Nat.blt j 3) 0x403a6ba732190403a433a98732190403a2fe632190403a0ed6321904037ef96321904037ce96321904037a2a29863219040378ba532190403769853219040374a843219040372984321904037033cf64321904036e33ae64321904036c338d64321904036a33696432190402ae234fedb9090400ba232edba9090402aa230edb96090400b5eda9609040325ed87609040323da876090403212f2f9876090401eefed930904027e224edb93090400a9eda9309040220edb63090401e6ed96309040238f9863090402e498743090402f8ed643090402f6f9643090402f4e9643090402f222e986430904026adb93209040076ba93209040266fdb91090402641eaedb910904006feda91090401e6edb61090401aced961090401fef9861090402b92aa98761090401beedb31090401a4ed931090401f698631090402b896431090402a098721090401f098621090402e6fe321090402e4f9321090402e2e9321090402e098321090402bef6321090402bce6321090402ba96321090402b82a4643210904016f0fedca804016d0fedc8804016b0edca880401bf0fcba880400859002601bc0cba9880401640fedc780401620edca780401b60fcba7804013e0edc8780401b20cba87804013a0edc8680401ae0cba8680401360fedc580401340edca580401a80fcba580401300edc8580401a4 0x1011e7721d8e41011dd1a3e61d8e41011d519ba61d8e4100d8bb65d4e4100de3fb6d0e4100ddbb6e90e4100cf3fb650e4100fb0dcbb6e50e4100ca372e50e41007d7b6a50e4100db3b6e10e4100c8b72e10e4100da3b6dd0e4100cbbb65d0e41010bbe61d0e41010b3a61d0e4101183fb590e41010f8cfbb6d90e41010f3b6990e41010ebfa590e41010e0c83b6590e41010d8be372590e41010d0ebb6e590e41010cbb6190e41010c0db3e6190e41010b8daba6190e41010b1094fda61d90e41006c7b6a50a4100e88ca3fb6e4641006bbf6ea4641006b0c93b6ea464100babfb65864100de8c83b6e5864100adb72e586410068fb6a5864100bebb6e1864100fc7b61d864100fbf721d864100fb6ea1d864100facef3e61d864100fa4eeba61d864100da0bbbb6e5064100ad3fb64c64100d90babb6e4c641005bfb6a4c64100b9bb6d8c64100ab3b658c64100eeceb261d8c64100eaa61d4c64100afbb6d0c64100a93b650c6410058aea50c64100e8a61d0c64100edbf990c64100ed3b590c64100ecae990c64100ec3e590c64100ebba590c64100eb0ba26190c64100aabb6e8864100c88aa3b6e48641009bbb658864100df4dba61d8864100db261d4864100af26194864100da261d0864100ae26190864100ebbfa4c864100eb0983b64c864100ea8bc36e4c864100ea03f2ea4c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405e4532961b0405e2432961b040576875931b040574874931b0404e4864931b0405a6643931b04056e872931b0404be862931b04056a879631a0405b2532861b0405b0432861b0405ae328741a0405ac328541a0405aa532761b0405a8432761b040167527641a0405a4327541a0405a256e432621b0405715a0325431a040563876b90b040568643b90b04057a321b90b040578321a90b040576321960b04052a875930b04047a865930b040478864930b04053a643930b040522875910b040536643910b040470862910b040566321760b040125217640a04052e432610b040531215430a0402b242afedba990404a2428fedb9690402ae426edba969040424fedb869040422edba869040420fedb7690403feedba7690400ca9002ea5cc1010e11d0febb6e5da41013c7fb61da41013bcfdbb6e1da41013b4eb372e1da41013afb6a1da41013a772a1da410139d2e0edbb661da41013952d919b6e61da4101190fabfb6e564101188fa3fb6e5241009b8f9bb6ea524100f93fb6d524100f8bb6e95241010e8f83b6e5524100efbb6e1524100e93b65d524101293e61d52410128ba61d5241010c0edbfb6e4e41008f0ed3b6ea4e4100ecbfb6e0e4100ec3fb6d8e4100ebbb6e98e4100dd3fb658e4101090eabb6e58e4100d8372e58e41008b7b6a58e4100e93b6e18e41011efb61d8e41 0x1016d6a3b71281015fb2e3652c1015f32d7652c1015eb2e7592c1007cd5e32f661281007c71766128100ac7175d928100abe975d9281017ee172e9281017e5d72e9281019e2996e52c1019da196e52c1006dea2e5d281006d696e5d281006ce16e5d281009fe96dd9281006b616a5d281009ee169d9281019ba1d6592c1017f36e7f8ec101a83593f8ec1015fbb6fe4ec10199a61fd8ec1015eb6eba4ec1015e36e3a4ec1015db6d7a4ec1019d3593a4ec1019ca593a4ec1015c36eb98ec1017a15bb6e798ec100fcf6a798ec1019ab59398ec1019861db68ec10199b19364ec1005df17660e8101696132e8e81018e61dae4ec1018fa992e4ec1018f2192e4ec1005be96e60e81004fe96e5ce81004f612e5ce81018b61daa4ec1018ca192a4ec1018c192a58e81017e21d658ec1017da1d258ec1016914ab6e78cac1013c365f8cac1013bb65b8cac1013b36538cac1004d717660a810049ea2e5ca810048e16a5ca810179a1d258ac1017cd7921da4cac10178a1d64cac1014ca1964cac1016fa1d24cac1014ba1924cac1016ea1e58ca810179e1dae46c1017b190ee46c1017fa8cae46c1017f20cae46c1017e98cae46c10179190ea46c1017d94caa46c1017d10caa46c1017c8caa586810169a1d2586c1016921ce586c10168a1ca586c1017aa0ca586c1017a1cca586c1017998ca586c1) (cond (Nat.blt j 7) 0x5dad2b18d58bc583297652c17723ab00d943704dc909b2b659681469a75b94b059bc7a03f29d6015230a752180729f65ac1652931b057f405390bd57653b4450fc87580403f2e10100dcb8104b91aa0a019f91fd889cf0cdc29c03b6594137e42246a4d994cb3b58c42414549d8c6810a85218040478d87e64b04ee42a1d0e0123c00b8d5a91dd7ea96e1d2811247330b00fcb988072b61d6810a875280402e1d481064ed87439043f2dd6014b043c527430a041d42a14820136e859632a0696e592812fc018b16d12af29f596c16f6014a36ebfa6c1019fbb6fe62c100abf2ff66281019eb6eba62c1019e3b6fe5ec1019db6eba5ec101bbb6e7f9ac101ac365ff9ac101da761ff9ac101ba36e7f5ac101b9b6e7edac1019abb6fe5ac101b899a36e7b5ac101cff61fb5ac1019936eba5ac10198b6e3a5ac1019836dfa5ac101cdf61fa5ac1018a6a3b71a8101ccf21f6dac101cc6a1f6dac101cbf21f69ac1017b32e365ac1017ab2df65ac101ca721f65ac101c9e1f6e9a8101c96a1f25ac1019b5c8e1f2e9a8101c86a1ee5ac10189b6eb996c1019f98936e7996c10188b6e3996c1018836df996c1008c72b6616810088ea2e5d68101b9261fd92c1017e36eb992c1019c17db6e7992c1017d36e3992c1017cb6df992c1016e365f992c101ae261f992c1017b36d7992c1016cb657992c1 (cond (Nat.blt j 8) 0x125af079dfe90ccfec4e42b21d6e52c10e300fcb74042ac194029d4c810fcb878058c82ac9bc4cd3bdd6e18e81c76d93b053fc29d8ca0101ca97f9c80189b4ff060d19a06e492d78578d9d9d0dd982b90ad09438296d9068146218013112f0a80ba00fcb720403f2e1810b600fb8750406fa00a8752041f97dc3f294a014a96d0ca81488883f29460163e5b75b9a5b961a04a90eb82a1cca0127d2429d0ca0100743160729f6d2c1ca7d64b051d5ee3b59042416e107e007410204ac42a1c4201017a868488c01d0c4c10a8741804281af1d258c681338078074c87d63b041c8033e6e70fca538058b81f57913cd3c429859d0a696e50e8127a016ad6d1b90cdc3fc3bca4273e912ba75b64b04700a7522059d0021509014568021484201016996193a99c4400a875406a16d92c10e83e20034daf15f43f2a160106432e00cc5ce8c855ed10720715a16ba484ed37b667866850182f7ec5794e74e3dca4219052c1400a54260540a521080480097613049aca96a2e50e810a97438043f2a0e01126326cad975a041add4a586c100c9ca951b419d5dd4bcfd4b943aea2e58e810a83208041820ee58a816e00fed83804036e0c8100c841855e9aa95aca0fed648044ab297592c17a46360fca43805ee52d11fb2b65928116500d9633041983f29ce01a7b943a048e29ee58e813e700be185716a1 0x1ba8d96b061d6a52c167c00c436062f5d6a4ca8175a432a04e472054210805cf1ca80290844153c240299080100ba62505f9432d90a014a50c8642805d6190a81c8fdb6a0449c042b4b12ad165674012e990aa46c1e96421905ad45e005a937762d72226101c8dca5caf1765928175a964a0616a592815f367a6763b913d0a761080539806ba57f57b092d44c884b11bd2f56b6018ed5e818261b07f36b71e80fdb5380402e54c811bc00ba94304c8cc8402a50c810ca532805ac02a06dc3f6e960101fa8ec4f858adfb93062f58a55dd5d55cc18210e20e37ff1b71a91a76b4515392b42d4bfd50a586c13380e70b500a5424042d42c86ec2dc2e080a85428042e150a01ca8d65b0469832a0ca010fdb83804bc002e60c810069802a150c1854961b0533b20f81fe1203320ca732804056a7f6178a8b965a069ee596816a96af85b964a047e43fae16010f176a0eb011bdef17e57edbb1ba9b982e42c4ee418220fdba78043f6ea2010b8521203d818284614274bd1690ba728a5c874a040329d5015bb2a30bb00a76440429d90a010a742180590a4c6c101ebdfdc5d1ddd0f8fa04a90d07b8025d8cc15254bd0720ed72000ca854042f82f0e802f4398072e5f300fdba60440fda858043f6a1e0116477112442e06d6f36bb57406307000dfc2fd7e1899ca17a57d01a99c110631e1062)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x47d42882a1906014f24b673100964150432e1d601a7b964a051b47bc4d84a14a5b8ff98c82410610a41f8742961b071765d28100183b7260cb85180616a58681002c019390b67b57f17690b70fdba68043a83ac78296e58e8123a063c54a93c068c7061ef2a365ac100ba8610469032a1d6010653670f666f6ea1ae4ec11fc758632a057d405305247612b20a8064bc19dc1fc3cd1a006106217e065c419273018f1201d90820175b642a053f03f6d9601cafdb6a04188be98d210a4c2c13f965b842a05e4ea065016a419360a1064a829cbedf8819283635b96650054210041b8be0329486016a76a50fdb86804d2ba01d787bc18005247352a61f00fdb748043f6dd60107a0648c280bd1eec19210ca7648042e02e72bf6de810f7343c84a060660ba5b0562607a882ec874b93b043a02a1d0a01632910b05d0ae46c163e01a859ec39296e0ca810d8d99e0b98ab83f6e1e0100ca9d6e4ca81197fd8864c2c1013d53a4abc51650ad009642504195a672e96210904c9429d8860100aad38c329d42010ca7528044f419300639b2bfa62810ca865804032a19013ba3225f466a2ba4832990a017007ff4e847a5aea5b864a0432a192010b10a86328051bc4df2bf6e281134019c5aa18061f92e47843060edad1ae0fcc6b4182a5a900ba864042b45d91d00452dd0a5d80675a864a04321d4a01 0x404f90a975280419b5009753504025d0c415a000753270401d0c8c1060fc19af00975450401d509c157436a00b964004484021d490106d26207b0087522053dd3d432e14a0116e6ba5ea5604e2743960b05d0e586c176876600fed66052ec18764f7087210805cc6582c10641e612f7fa00dba80052f819a90feda8807236e9e811bd0da75280439c03b69d4123f58c4241fe631090729f58ec1d74e63b060a9cc6811b235d0a81020a58c681729631a0432084201c8d972a04000c87540439c3214860154032932177001cb8588491ed43f019a3060f418217ff7fd4f06418bb062d5a816c15f14989a15c8cb151231371383221ab1b1412e9d00b985004c859432a048a94f36d8c8241661064c880e706585b742a04606e1afa87b94b0421d0ca01a74b63b05584329d0a0107d012dc2d81f87a4dec5d45c806fe46433885b932a04000a85220432a14a011680b1003b4182e7a61f41f8582e1d4a01374073202dd0ca012ad064897a56527431a04eb81b296e1ca81011d92e8caa582810e50a9632805f84832a1d14a4cb8fe6b04e01bfdcbc391f84ae9f9dfa5df44a9bd8a555d12c92d82a002a584010a9432805ecd4aa586817e85234e7181c43f6e160112b00ba850043dc21d486012ec063fd1d0f81cd5d698ca8101bdc02ea58c13b17b62ff0b17b87be7e07fc065891e52c4946d267) (cond (Nat.blt j 12) 0x4032a59415885d8c281dca630905df0913e07d0ec14183b85a632a043ab217592c1c8d975a05e858cc900197d63a7684780ca8218054a84b63b043b48610c2810ad0019b1060ac891fc818f506884fc0f2e10be302e58c60132b763063a8ed41a7d849632a056886466217430a0610e582c17780a84318072a3592c10002a1d1011630a842180509d8c6810099c3148420146a4660609c2c51a02a08420100af02576064e005695418e40639818f4069cc1c8aec1e85e41ec3d16a41f041e9065a96ed4f4bf4bc589df941c42f2a1ed92c1c87d64b041878067a1dac1a282af53707e0ab00ce019790638418e3067c419ef62c62a5f03363327e4064b5ffdf88a983b614a0172d5ab1674232a285ca64a0418771c207b53476a4f82f62807e65a900ba93305caa4c68172a631a059c329b64ec101c9818b9063a58c6e42c1f9631090419e12ee85db64a0403b21ed06795790011ef003eea441003063d800818f70018e60639028807b77e70678f1761928100ba91305eb8bf9eb214aa46c1852b91b054a10c6817ea00db85004ac2a12e4ec10fed85807176a12812e9ed86109071761d2812c1862131db8f96b07176e1281b84e93b0610ae46c10ca8428043804cc4b831b71340a343a874b63b040caeb87a0436e1d60112267a0294ae46c152a861a04036e9481da8e96b043fb69601 0x5e076210804183e060f1998aa018616990a81a62b31b05af317698a8100187d0e606c801876065d41959b06a0fb818b52606be3e606a87a632a04197606a99a8c9948ac18736250679c6aa1ee58a8187a942a041afb0c87318041a293360ca721804321d460113e5fa12d12e0659c18a70ee0ab061e5206980021d09810087424043a80219088114183b46b4ad84b932a0431d8c60106bc48c4183d49d8f61fa4ec12530e31c0062801960065a12ff69f8cac1d87e32b071769d2810bfa74b92b0418a80e1769928134ed98c08a87f00da6e93b04f060d1d698868187a932a046fdef800af6b3061a01876874a93b046d1ef1da98a90f06f50864c2c14e34e9060ac31d886010764218052c71f6e9a81642930b06992e4ac1517420a07176992810c851080769b8cac185a621a040067bc2896d81abc064a418693f4060c01832064c4193306b801a3f2620600614e242e00763120419b63693630a97318059c81acbf503c32a5d6010ea0a8721804321c86010a9721804021c84815bb542b03edd258ca811c2e51f99918e372a50e410874218050429631a043daa2e50a8185a942a0418640040fb0610620618deb109019e82fe7f23200c85208051ecb0019bf5a606ab018200648c1a2f3fe75d658ca812312ee3cce419a60a963180418f7060dcf88f0608018ff06ab83a832a5ca01)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x1641930b04006dd41b3a2a13c18e706799d43772f082d9af5b850fcac41926004d818e606dd01b392a039c42c0679418fd066f59d05806d86f4025d0d410b03c19e638193e0638d9d419f43b177f06ba83b070649079002a1d40100da854050ec3b80369d4013ee1380fed758046903e869b175d0a81004bd095de5c850bdc9c19be067b8d80aa4197400ba961058e018303ea17d17a1a11b60da742806169d0a81da7e63b04032149011a01a501cb44a418b7669068ac19ba875a64b047b418ef066bc28c03b69941069b8193000ba7610419b56641301a6062d97a819e50076422047b5d0a4c6c1ed6421905ccdcddda4024c40c10b942a4f2061a03214ca01063c03a08aa16a58e810f9c5db74a076dfe5ac10018b472106cec1b2026707c6a3425066b81abe6bb27d263062ad8f419ff1e263716a16b062b419ac1bf063b09ddbd4ff43a018e40669019bc00a76400451280c8742805d0a8c6c10e1eda31090538406fc6ec062c418bf06b1fe7aa76067406a80b2b6061a8f0c76428041b90a64b31b0505b40bf0018ac6f9066981d01ab66b327523b0629419a467b1b73fd063909bdbb4fd561730628d8d419f71ba62f162163062b818bc06ccc1af8066d001d484411733c8f82f431c8420100742110401d084c100c742404321d0601007642604031d9101c74d93b071d36cec1 0x11f81e300dba7205284036ea08152a77a4b01753b93b37b872e46422f2373bb0fea858043fa9d601842961b049b44907e06daa1398ec1a74e63b046a48b0eeb2bfb5e81a5d742a047d807a4064d81bbe06e8cba81930068fcc0a5774111e968032270a60a4742a91b05a0639c0064d1e88192e29dc91e01a2f00da965055f41b3e73f2e33f4064adaf41a7f26216800a9642041bba06dfcb981ae3064d41963068ec182e0a50af0c74328048b82c82bc5902d4534256d0b406c8c18ed005e8193300ba765043c0196c6f54292eb2e12e8060bf23fb5a8153402e99086412e90ed001bb306de0afc19236b5069dc1925064f019fc068901a26068d0197e0f006e06f16023a7d6ba6310904fc21d298ec106ca001d0c4812251291600b13a013b0052102071758ca81c5d642a043ac2064f91dc4f01aa4761005b81a2d00631030419f406eae1690ca81101aa177c428062d88e06fd9db69398ec120aa42b61b040169067c01a2887b963a04ae963109058c6442c1009632304ae018abc5dba4a04aa42b91b048c5da42a046da4e93b05fdc01602818ee6a00698819f1648944ac19270679c2ec1b7e06d8caa818f0067fc1b7a0bf6e646887b964a04192e73743f1bd182c86f03d41de16a4ca810ad2fc2b37f4776ffa5a810628f176d9281642b91b040061a1e88be17801c8da03a17e149d04281) (cond (Nat.blt j 16) 0x16210ae1be063e5d9d5e58c64c2c16e02f9721930b04196713e0f55ef160517430a0458459058c5985940065f879c1b3b2a9771063a528d1cdad418a90aa5ab01fa81abd1c4f01bf72e36c1976066b41a6d069d41aa52650b85218045f3217652c106de4233c37843f76a460163007841ba2009642307653f8ec15ed064fc0455065b9c801a670669d4c81970065e41a6f069c491f126010313f06e85d99da9e893a0c9819af33a7b8193808f8398223f23d6e4063d807e30e916b0f7133063ac18ed5b10a213633501f893069b4196c6fe0699419a55301c7bc8fa5d0842411ce06afc196d065d81a6e069f01be7064cc32e18e01101b7b7b87b4964210907a59042410a377c4e24ba0e44a80639818e8320066a43807bcb808dc3c81f56b0cc04c4006ac01b2606f8c19676f90698019a052b3a610842411e900421030480659c1a66069a01bf556332f1a206ba90c818213b616e1419a6331062e4025d80c1421960b042208d0006ca08dddd858001b3069888cc1a7206fc52ec5b018b346f06eada8489a086582c157416ca8b932a0401b014193e6f0068fc1a61069bc1a7b1eb1fe1e94a8da87549048062d5e845e92dcf81485d82c1062b9cd11a8dbcab19f04b488696e4ca8156f006b0193a6ec068cc19734fe06fa81baf068dc1a3b068f41a6b2f6341a7700feda4047983fb69e01 (cond (Nat.blt j 17) 0x132f008c0183406fc5fb9ed8193c5be00963030419ad521630b04cb296e58a81a5b942a04cec6802a1886011a1d86e32b059a29761928100182c3e33e43f506e5f87b63e5063888d19900060adffc19b506c9c3fb61e0100db87204880bdc54774793e13f23365f5064c418bf33463b338001afb4019b2067ac1aab06abc1ab506b8c1c6206f8468d6c0df036a1d6012f543347e47f06ee07991a4c1803b6a14106c888af2bfb628123c22f00db85204fd852aea5d632a0418ff2aa001af51fe070f019ac281aaf06eed6a8bc05f41abd067941aa537647947a06ecc78473f3067c460b963280612e58e812e2066888a8fdc03f6e1415ff227d87f63b0418fe3f46f8001af01f906d981c370669c506aa81bb65a52eb17806ae019e006a80dc51d11d41bae1bc0a8432804fb419eb56a063e12d018db986e49adbd96e8fca9ee4ca81d87e63b048897e8fc46d8fd04d801f50668c19bc069f01ab473506a0667331ff0c19e44fd77b4b9174fb631090418807f76b7389505a41901a019ac066e81ab4070c41ab0069e81aa206a902a0d0f436d065f511a9c75d94b043fb1d601141933064c4d9c19735ed0aeba4e93b044fc31d8ca01c7eba6a045a578007f1066907b41a7e781c2b21a7f3333065f41a7c0621cd9df953b44b8e1632ca85a962a05ac00214c9010ec5fd0669019b2069c81aaa 0x4021d9001066d8fa9ad8183eeda843905acf1f6e96811ec4320c75218042f93a5d6a10a812fd0699e9ee10a811b3233773a74b93b05d98197e009c41dc1b7106be01b222733ced02df61bf8ec10698c19eea7b864a065938cac142b5606aa27a009b5e9d5a54eccc818637e50c026c7a606bdc1afd071f53e418642433a856853a33106189f936ffa6281001b6a070bc6060b8006ed019802618dc1067b01c290609819f27ee074067d81af306be41c7906ccca8c2fca843813d52e418600623454bb2cce0e99fd0e902070bc4060b00072941b2406bc819a7063fc900d943504d912d00061a446a3682e46ec6e4197100d85da02a819a2066802e190a01531001af536067ca5cb84a072b61968153c060f8df0036a0b35f706784006d80cc032e0ca016755f5066fc0641bfd7fa06bb41b270b30b44ad067981a019fd0ccb8032a1d01068e8dc0dc4572b32f5b90659cdcccb8006bac199706791f801ae506c949d49cd39c1bfb7f80b10b24ab501832067a01a2106b841af932a37819ec90872b6e1e81068e0db8329d46014aaa7db86a05c9daecdb81963fe93109058a85238001af44819bf373066ac1ae60617bb06b801b2027026e4e206fd9fcc2b02b5298f060b419e3067f01c7306bc81abc06ec48809a836e196010a8652804c4a73ed0c1973066d589f61ba4ec12340026210a54ae))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x4bec0063901a7953e06c0f75218043bb1f6e168175fed4a0403b650410fa85b942a07a5084241230001c24062f41aa006d810c5107106da03941a7a0b6071e81877741c81a3d0698d8b41cf706dd81b6406da819f9068ec928b2e23c029d5141181bf91ec1e20ea0c86328043f53071f831d086011a62be74a832a05d76a1281340069a81b600608c02ea54c106ce42f82bc1a3c06a281cf006dbc19f2068d01b3d071cc03a50d41da5e94b041b3f069c4186e50036a14012b81402a5d401070901a6706cfc19660690bd00dba85041a3b069d0890467f6a12283f01fc37d36d33c6661484241001a724236695ff068e41a6417a17b1c2f51e31f6e1a814fe67e3e02ac0793e837e2e40a8001bf40610a6062068b41a33071a82d41a6a06cc01a705fd068dc1a620739c1b6606ce81b68072e81ba93c842106674c4019e93ff068ac18c19ff50b8999f6a3a4ec166007751d6a0ca812a9069e85d819e5a7b832a045db5dba4ec10a76318053e369fa5ac11e31ee263480068e4a801fc18283640ae069a41b2906ccc187a066d365bf8ec10b9642804fe419fe421630b041a726a936543c6b32ab060b47a48cc8880062881b2d0aa068fc1ec1c3f060f2a16e52c106cc1adc02a19401069cc1a2a06089100dba81053068941b22069897b41a3406cb0fccf36c0b8632804a0cb8658041c60 0x45e0dbc02a10881126281b6ea4b873a04a52a431a04b8802f818e12406ea418f06a44ed06bac1aa62e3074d81cfb3d1881b7f06afd9a81bb700a874206e9d086413bc2c01d0c80106494187b5b14a51712746f93683a8072a0af98c45a7b843a043001bea2f3243fc1ba4063ad9fd3a01ae63e506a84af95b81c26074c41cf6290f41b7a06ae99941bb2321328109c851a7064f55bcee41a3f37b072a16bc5bce98ad8d98af03f361398ec1c5d842a040063a01876064f06c8fdcbf0adc187e00bbc1d2d0fb00a8746043ddba13a41ab506dd41bad26d0f36f2067b96a8be8ce8d842a1cc6010f8001be30f806df418e46784e106afd59c1a7a06ead3a8ec81ca1061c95a09ac006f88bac3dc1b7c0638d9dcef53815981d29073b82435069e41b7a06ea81beb2f40eb0ec53d66f47f063ec18715a73b326a3f233e6ef6b14e64e9003d81b7b0a21018e206967600eda87043aa1d60100b9c1b6e06ab9f2f50e4072a018a5069c43cc1a7506a801b78073e10fcf14384312d3f81257253e42e953a6ff3b93b7ca8d94b04ab08ac19f26743f5069902f02f40063a48ed2847bd4e5c3fb6fd3b72fa3b515ae419f17b92397e587b942a0499c0069e8b06aa81b6a43b6c1ec1b720ef06a903801ca40628419c1b70060cd206dd01cf4592e01c396fb10f81f9d81290688419ff0da8528042a190a01) (cond (Nat.blt j 21) 0x6a1ae52c12418fd4712630b06b700193c075c81d76074ec1bd2881bbf06bfc5915067a8c26b26f592c01cf7063d81ae606bc41be9428476073fc61ca064d884f45ac11ef1f984871f618a815a826506df9f8c02a1c88100193933506bb85841af606f981d6f075cc1d3806c47f06ef01afc4819e72418abdbaf98b041ae2490911c81cfbdca8439042a10820110021908c123b2a84ed5a5064bc18a92642684a9073c018ef06fc0197706a95c8dc943b11ac2a0580c9c39c92fa00c75260419be23e4663255a106ddc032f06bd81bb63529c1d6d074c81991e41bee33106f0fe4ed4a4642910b043e41a741f21f41f3001bbe06aec4e41d6b074c01911dcb06bd01bb44a5201bec2f85223ff0fd875804ff11a81cf30d3a819e04a132ed8fe96a043e83d80064b81ab820fe81afd06123d26106bc41be94e606a57e064b0192857c3b346108bcdfa0ef5ec82e41970019c5d862a07613a4ec17b50f2001c65ed87549057dc19233f747a3f506500cc0ba018b2001d6107499a46d12f06ea81aea67506eb81bb406f8818fb6af4f806bd9944c4fe584b018e72018a9065bc03658d415af069d81b6f842931b042bc29c842017ac0818ae5a82e400caf1761ca817a42e752a741a0402fc074e84a053c4953dca060d84892073fd346606e8c1ae366e06e9c1bbb27b7201b057f328069a01b695bc 0x41e93d01d39070ed123706b889889844236072981b7966c27e4a54251498059c1caa27a181aac06bc81d3f1a806cf41c2d06dbd7b85952c84b90904c10bcea8d94eb02b023370763ad17c0069c1b2933d758431a04cf51b0037906d801c200774f1074d8e0096313041c3723223c1630063105041aa7076a81b25070881d3606bac4c97943294c6011a206cdc1caf62c23323106af01aec067901b26676076d01d790ad4e00709c032a1d81ca7d94b042bd5bc5f4606f3a006898e984f04a1d2e18e81a5b863a049d292e18e8106ef81c79079d74e93b04ce4984006cd81c6f16a37d874d93b0612dd8e8147463d47626f00197006ccc1bf306a4e4076a81d6f0a34b617806be81bfd076982071b059c5a0d9d5850f85b16f97814a14e54a9cf019b200dac196f06cc81bf20694e3074a81929076a41d6e0a24b517706cb1af41af906c901bfc070a8b06bf98421907a6108641428631a07b6108641066b41abb266531d7612c106ab0dd8dd03f04c44d4da019fa5222705ba2bd5327384a033c1178dd6990a8132e5b71f7cafed6a05c80047900c7524056cc9c01ba9337001d7b06fc05b41b2206ca01be87d2e41d20063fc3941d7f075901e12ac1afa06ff9e067cd5072e4a3f03721c02a191010c1d484201777433069fd0c80528631a0614a4c6c142f066880064fc1c3d0cb8428041cff)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4f0dab21f6d92810768018ad065f4e94c325001afe38e90c324280064aceedaf94b041afc28e888322001b7806ed01abd00ba90305086a42c1070c818ab070d9086e42c10649802e90c41a43b90b04197437c2fca7b942a069f6d0a81f942109043b69d60100f964507b6be5ac1014063f42e50c601065c01c3f06d998881d79077c83210ca0100c8644041aae071841c71201bfd00ca5220443b7382e40321488129ca002e90d410018b4062d819280705bc4fe4a06b606df4b99e81ad3236e9a810dc8758040066bcc841d700d8431804036191012018af062c41923066c41aa5070c01c680779c99899c0290c80106ffe8c6e42c1101a56d4dc13dc8e51e419776af00ed865041b750ed875804af5a9dddc006cec1b36075ac1d350c18ec52406a801c33070d41c633aa43312806d953a8dbd885d4a8c6c143637b06dd90ac0070a41c31071841b6906cc06b81b630b90a04fa075841d3f06580499706be0b0759419e808b983891c91d10c4ecd3c8ea8190ea003a1071881b2f070b01b68070a01fd3e41d60071801d3e58a06bd44f17bc3fb29601076cc1c296ec0cb5318048e81ae5239072e019e506bd41d62378233070b86ac1b60064f448c1dbd076882d93a41c3026526426316a739115d138a9d7652c146e1f542d3b837f3a80603a6758432a04037c06d8c1c23076e81d7f0b34e6 0x41f019eb072f89b10881b2b078c82cd5dcbf00321d4010ec875804db92a81bfe195ddd6908681063d81bb606eb0f89efbfb698e41a4db32a0723b69281001a303cbb9bb90001bbe073e0298196f0740678c1cb206ee59d4192d077b01e6507507655e8c0329940106fec19a07f800dc94304192d4e73f8068b50a01cb4072d81bf206f90032a140177c3f5875c94b055f4037298413ed076fc19fa67685ca74a04e15d4aa46c156856906ae01c8fd818664e006ea81ae6061a98b9b9b2b6d8e8185ca32a04007c065dc1a25078ec1e2006fc00329d4811aba74b91b041bec2a111597e59086412e06e0c7db64a04006fac1db5065c81af4063888f801d0840133722106ddc03e58d417a8061a7db32a05e001cc196e063e81db9078c818818c27e60b02806f906706ec8006ea419f636806bb95063e92d0a064e836990a0132906f80206cadb3ad64eacdf0000ca852041bbc06badad5ac8db64a043b6a1601076a018b506694ea6a36d0a813a6001ba2067bc1b7d2e74745c1a81ae7072a8c062dc1c62065068081933065941e29075941bbe1b406f885e81c9ef51c92f4c8d1c41bba001ba1067b8d801a41ae634b991cc18f24ac0a964280419315819a55690658c1c78071e81e276674680d85218045b08941ba906e9d4b9bb8ecc0361d5017b93340a306ee85d91b870da4328044) (cond (Nat.blt j 25) 0x100cba8005df01d23070a85c94b041cfc066fc0372d4c1067b01d23101c3f070c4032e140106f43d1aa5247656ef85c642a053f0183a06ca00078d039839c3b819b70bc068ad87b9067a41cfe07480ab0037219c1c87d94b04715a90029d498147216d4e9728431a058c832e1ca01001dbaa5c642a04af0183206c800069acef42c01e2c0be0bf0e6066bc2d01a2341ec41b630aa191b5ae96dd4b0206e842c509c2bcfac690006d89cb3b63e5ac1a7db64a043801dff064b019fc42487db42a04f9c00e106cf81ced4e14f0065983b694a0106dec1929a5db64a05c9800698c2f819b9065941e24079f42b42b81b418310669c2b019fb06cec1cee073f9927c105078f0cec029909014e700a6320042a41cb406c0b74bc0ba001bf306fb82ec19644fe073adac08881a6a068d1d914997c0006fc830ba066d41961078801e790a90aa069060b4d0658d3f41cea2240e252d763070a96d41a337dcec02a1d0c124006fc018fd0b80668429819f5073a09d8ce419b3064fc1dfe079dc29c2a019c182b2c2e10c6017a2008432404193f4f95b706ccc1ce85b0077d0542357d06fe2a16e4ec14e543c0f8064809f0021084813ef2a506ed4181f9c282a36cca81068001bea079c42842c81939065ec1ce46a44a200c874404021d0cc100c87460419384f25a9077b419aa077d41fde0608b23699281 (cond (Nat.blt j 26) 0x4bcded8b08ec8a3bc569429001c6c13406af52e01ef307ae019bd5773a12a58e81068b92f01bb00f5843a90b041d64067ed8cc1c745f9120069bc1d622f0068ddecc85fd842a91b042941ca34a5062b81ca162c060f01d710ab0b90c7431805ddd090edcccd1e01cb64a9ba7f96b06136d8e811c3b610a01001c640689d2801c72062ac1db35fc120001c6307f071f41a2647f071b418a8071ec19b206ea01976070d819b02be52b42336f462070b298ee42c1ba6f93b04183c43eedfba8a050b44949001d79075bc49c19f00f50699029019b0068881ab0074dc1d3907ae41ee6079b41c43fc5a5fc8c077c41ded066e0d06a5478dec0a075c41c710718c6ed1b4e2c0329d0c12360ad4c82e46c366e12b78029d49016f97168c69cbb00124067b43c819ff06e841ee307aa15a81e01c7607e5ef0af065bd0a61ee4ca810709003e50d41060d7b63e52c187db32a043f400759c1d71079945843fc19a8067a03b41a3c0697ea077a4188da8b964a046e81d68071a1e9c6c91901d3007b070ea9d7252c1067e002e191010778819ad00dcb7304032e9c0122a1c1d2a241d240679ca06a8c1eb9079f81d76071a01c3a2c1e519c6d03dd4b9f8dbe61710ca8152600dc4350425e30a033f73f0b5001b74065881bf885cb32a04182900dcb31040074f01d660f4065f419bd0e2068c5e7bf076f97 0x1170068e44f81aad076803b41da207cbd32fa2c1ab7069acf77c76f40c06fb41db000b8435060c6e42c1067dc1cf27f74b506bdc1d7a57d074f01875067fc8b88edaf98b042ba976dd2815f65f4112e43ac1cac32a6b40a429de81ae557c5e05bd728631a041ca71eda7c852a040752831b05dcd6b97bc007c98a2f1081aae167067c01d73075dc6576074d5dd41ea5766075e41da7077fc1a7a068f93852d1d940166067bc1d72075d89155d41d3477406afc61ae21f8dde588c1ae7001d3b07c9082ef16506f8be610c24115ddc60058c19ec075bc1d731802a15141571074c1dc1d84021509c107c80bac1bbe07bcc19e627f843b90b0436e10a01001c7613e0679d6841a2763f068e52c819e506b9c1d6e075c183139c1a63077941cae072801c71061a58e5895ccd2a8a073801cac0728818ad0bf0ed0649418b14b000dca63048101c68083d43898995f81b764b4001c74068dd2c0380e8003728d41065001c72141d6a181ca8060cc4e81a355138c1de1071b41caa00a8433052b41ae207be01ebd6243786e837d85ca42a041b71ca4d93b040071b82076c84d81a31412fc1dbd071a41d68067fd8dc1c785fd4a24aa062cc1ca6066fd5e4406afd2e92edcd129d2b80071b41aba135068c0f4be076f01c680759c19fe636071dd7f128419be5780c1a3a06ec83dc4123069c92a41d65)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x106abc192900db86404c841b3c070c01f7207cdc1dbf077cc18aa00da54506976e12810f376db83a041979063141da26ed065ac1be500b6425059e9886e42c1067e41caf66206385db6cca81001df406cc46b01b2d7bf00dcb83041aa606480be41c2807da81f2f2f65c0369d181073983073f0a881d7a43f435065941bbf675276067d41cab74db32a0418bc001e741a806a8c18fd06ca5eed52f60098655041a81db975ca84a055063e41d70073f830659592a0ca8106ef93001b291819c6901c210076424057ea10ae42c165a842a041dbd076d614a4c2c1276070ad0e0e40006c905fc1a280620748c182807cf8ca41daf781a7a06ca01bfc076ac1db1076fdf23f5ae7ab77e4e6075b418a6068c1b681ae64526530e0061d946296275c6407fed76390402dd8cc10ed7528041a7d75db64a04f89ae10988f05063c00076a9d656a45e88e94382ec1a23076981d687a807ae01dba071c53c93d01ebe4eb0b72f3001da97185a81792394cd0ba07ce0c8d42d94e0069d01b22076941f34460277298e002e18c41069e420ba063b4efc8e4006bf15681da75d2f85dc1b200768d65a607594187e068a08dd12c2e0c62142b42f06fd01db707cd8c85224a06af01abe5a7069c81da926f0db8628069f2e1a810739c19a4072c41b3acadb86a072a364ec175ca64a058aa0c681063901d3b001de2 0x100a8640041b3834c2836a192012b3158e019632f07e70a407eb5ac41ec1af30f7071be18ee42c106de81f7509af14e034b7014e10dd7e84b80071b01a3a524073c12c0192217c001c07b81ab7071ac1fad07dc81e20063ec1ae5008754505cd4021d49c10a03350eda648046d5a885c019a45f506ff9ad81a36073981cec4ac063f85e001031ea069cd4a41aef0ad075b8187306b941eb463e63b7bf63d334758631a04007480407e8c1a82ac1d6c077e029c7a01ae3077d81ab92b8077e8af1ab10d81ebf63c22c63d2f50079c1ab01b506c901df37b60c1a7052606bb02a81df906200ca750058ddaa8007ac41e2d1e5069b9490bfc1fa40a836f06b801b6e071881df7078941b66064e9fe1b092b0b8caf41c41d3707484a077066b81e1e001e2c06da47901b657f7681abf064e41b6d071841df607890372146f07076cb83a04aec1cff066b01d81d3521c001e2a06d9cf1e206d8dfd5806af4193706d33007a982941d66070fc1fa107d981df40065420041bf6066801bf26ac0da5218041a2b073941cbd0738418f300dcb3306972cca81074a0c9c1d3ea76b93b041d3119d72e1281074b8ba4ad0add2caea3e4ec13fb7ee9e810ed76480401b8070d41df806ce5fac36e0ca0106a063a81ab2064b01e7b07dd81e8d86e13e4ec13fb7ee1e810749c1d2f2ad252ac006ce46d01b357e7) (cond (Nat.blt j 30) 0x123406af43dc1db8062f41b2f0669402e1d14157b6bb001e7a078f88c81abb57106cdc1b840c1d7c06c06b076981e3c06bfc5881e6200b8545045881d7f0f4076d418ba07fc0182b062b8186436406d91eb55e41b7e6b9001f223716ed062b4007a841e7722f06ae15b81b34341fee0f23b906ee01fb3078ec706da085c1d793866fa111d86dc032d9001401875076d80372d841003bc8b01bb507fac1fb00dbdd6f43aa10a014c1d750670ad076bc1b262ec67f062809c0591f8c0079c81e7c06ebd2079d01e3c22a06bcc7e01b671a7075984b87d01ab356906cbc8078d81d74241fe90ed3b400b8433041b6200dcb43041ca50e906dbc1902a81dac062c41b2306ab5ff044a54ff6f90d8642805abc7ad9b6172d0a816ad075d1e8959c18a752a1622e41f11ef001e77079b41fe40e83af225072883981aaa069c01841e31341d6fa5c864a041aad56306ca4037258c1a5c964a041fbd06bf4fa55a612d8ca814e706c881d2200dcb63046b01933a5cb64a04186136cca8107006186cb32a041c03a9486010d862180697b61281137001ee507ee02f0e8c1b3e06d8151c7e41aa253833307ed01d7d062881af407df53075ad241ae082ba318fc196a18036a1c011e21f50acfed86390403e60d41c7d864a043981b6267d53a53d4bb6e0073d801f4069f54cc1af906bbc1fb30b737e06ced0 (cond (Nat.blt j 31) 0x458c1e24064a50a81cfd07ab01eb207b801fbe426066b4f85b981dea4bacadb84a042a1cc2010640073101041921c6e42c1079c10aa1c681001abf07aa84f44e42a14ca0107aac307edc506698021d4c81001eb7277073d01817c17c41da2062f836d8ca01018289d41afe138077e418fe073c819f86bb06af12bc1af47f0017d76ffa5e81017cc18af017baa7fb5a81017c01bfa017bc1d33001b22060a0007ad0388007acc1b0007b8803b658c1001da06ab001d7f00ba945040075f5d98007cc0026191c1001d7a5e6001f2d009861304007cb5fe00079f87074d41fa247323e06b9c4841de20639c1ffd07f881e6a079c01ebf06bac187106bdc02ea18c16fa36507bd41ce6074b1c841f2f5b7076c41da73707b906eab2b61d2810ca43280692e58e81078b90aa1868172406ae01d607b4065b8007a801f24079888e01b2516806b841ff707ef01e64079a01ff357737206cf41d0a205a41da6241da207206f0716f7076b03723074f42060c81b37061accd01b6b073b4cd95b4182d4f9001f2307fd81fbb09c881cc1e6323706b815d81b3c248076841b8be01981ff26f60710700fa065371076ec18e006cc81cb40c1ae406706a67d066a0cd55b0182c53b135069074e08841883ac0072079888d81abf57506cec81c1da006d2f706507006f0f90641432e1920106b88206867b006 0x4ff0307ab1fe818230ca8738041ca007ff41af206ba818a97fa001881ef0077ec283e063c01d21007542604cc01ead075901ff0065f81eab0789c1d6807fd31f6596810669c1eae0c1c7d7fc06bbc1b2d0619dff61ee50e81062dc307acd19ccdc524075e341cb7075941ff1075841df7078914b5ff818f873a00db870041eb1079dd194cd5ce950a81d85e64b045076d01b6a0a532080431cc8201074d31f614e81001abc3d5cb1f614a81016541fba071a81ba806daa90ee46c1079e0026151c1301fe6067b1fc8282d07b841e7b077b01d341e27f498542190401d50901320074c032a10e010e617d92c1063b802c1b63074dd80db85380436e14a01cadb85a041d26079b41d4c82010639214a586c106ce01ea307191466e726009070f41a79074bc1cb507a063ed0003073800141ca10040a1b80141cb50040a0f000c283d0020a1c000a1ac1eec07af81eb80a0c0ab01d2906dd45bc1e300750768d8941fe606f4dddcd626063cc1882b9d72d9281077d41dfd23417c74db63a0450be7f2072f4fcc3b5d0a016b36b274a863a043beea3e5ac1001ee62a60748c1bd7fc7620063b4286507f801eb2702a01df0cadb64a041ae936d8e8107cf01ba90a0a0b76f4b9075ec1fe80670db864806186e42c106cac5941e26064adbd5085bcc4d81a83b690a0100283f0a090776b06354a801b29))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x14fd5e2119b95d420a2f5fa01833078995f428000ad0b10b36754f1eda6319058e41d3c06ca98d43bc00b10a3800150808111d0ee46c162e07885785d0a442c10060ad078c5ff549cc4281007432204a065841bb1873b91b043a00081ef8002a0d081f3506981fe82873074a80301dad076a42839068fc2835067b428a2066fc3b81eea067e6a1ee56c187a965a041ebc0e90a0f01db1073841bb906ccc1b2b079861ea50e81c87d95b04321cca0100c873404321d0e0106db0320c820106bfd506582c1327410a040081e69284001e62078d41fb306ebc207684282d068cc183a07ba0007a078d01cae06ba81e6f07c9c1f21068c849c1d260bb065b0007807907ff42f81ef807ad802ea114106094ea8286d00a843204286e00a85400418c021d51c1075ccce41cf907c8949c1937067ef1f6e9281079c4007306f079801ff7781e663c1a2b1320a0f81d79071dc1cf7073cc1ef8061e8cb03079c9ed1ed41b773230779610ee46c14306ac432001b41c41a29077d41d770a2881e360a0f01cf14ac0c75328041cec0c53108041e6207bd19f61d7652c14752f5073d8021d50c1070dcff41cfb071c41ff17bca75d64b05da13bdc9dac9a8b176a0e81ba8431904be831d48201852910b054a0c4281076e6a0ee46c1001e2a078c81ef207ac81eae075ac1d690759c1ff707fd419ab066a41920 0x5f841979074cc00710f60f30f70707a2077f828aa077e81dfc07ac01eb4772c8d965a05ae81d3d139075bc1dad06efcc136064c01a63064c5aee5d7992c1284e9d6e59281061ea0ea58a81c8db75a041ef20a09c4ac19b92f236e96817ed13fa58424106ffc1cc2df235d4e8106ed80064e20aa586811ddd400ec06507a941d33542761b041925064981bb412b077b81a32133077c01df8074a01b7a754961b041934061e02150420107c9cb068b9d941967060b1d9818f4767335d7992c1770c8d752a0400607c1de9068b44b81ded079fc286707cb01ee0773061b44ac1bfd077cc1d2306fec4d01b7506db418a207ed216a50e810feca880403214d015f000c8324041941ba9325410a05da4321d4e01741960b05cee0a9d0681064f329f992c10ca75380400bc07fb81e7a07adc1eeb07d9c3073c01bf012606cb048210ea46c106184cd41d670b3066b429cbe81a3f07ad004c2e81ee907d95d981f3f07e8c1fea7ab07081ccc1eb507ab41e767341c1860060f83f81bf00f5073e81de807fe43d168c1d6272f075819f5db5006881ad190b9432804182906cec0250c4c1431960b04c074ad9c56995e0ca584281a43b61b041e2b002c0d0b30b407f91e941bfa72d72e079c01e7907a9c1ee307cfdd801f3907df44ac282507abc287f0a1f41cb8075881b6a074d019e0066c01d28) (cond (Nat.blt j 35) 0x54891a5481de8196907798013b13f51807bec183d064e818ab06787b618c641066f95b0013c0b813b584fd9077ac28a82c02590441076b02981dbe215cc69be610c641075841fe40a0981e65075c419fb068bc1a210ec16677e1b900b8747041baa07cc436dd0e01ca8db6b044c8196943a861a042c058c193f327610a04038b137111f81de307bc41a29075aea36d928106e980132135060943455a8200b13434b881c68068a01eee076f1c8c013307ee01aaf06ac432d0ca0107c950ee586810719400c1f2f00707dd802029c192f0070a65370060a50a875380401028c18280030a2065940081ef500a080126068e82867075881c3a074901ef96ff0c1fab7b906a91dee10e586c106ac54e801241c1a38075805bc1c3807af81c7013e076a81a6a181f694b40ca8538041be10a1901d216fc07bd81e2f075ac1beb06ec41be3162065a03cc18b906ea41be506bec190314c8201328410a041c2fa84b61b041e76003fc1dc2068cc4e41da5069941c3307ae41c6b067cc1da707aec1d3b33d6e2068fc1faa541bad06f8c1964062d400fa0770fd0760a1c428300a0b81f6f07cd41f2d07be41ebc1757ef0a2d4286f07191ddc18c1eb6078901dfa0cb843805700cb852045074c01c30070e01b6a7381602018bccadb75a041be3008542604187f07cec193407be419b37ec07dcc329d0e01 (cond (Nat.blt j 36) 0x10a777d12c187001f0280285d12049a0786506116d5071bc1a3406bd41a691e60a4c41ea5071b428b306bbc1a324e0068e019352c28207ec7ee347061e419b1da7e64b041eb2077881962c5da73a040314c90177952a841a041c23127841960b0400f91a0481c81ec1d9754b501c670a2b41a2c071a4780292b079fc1ae94ba1c1caf068b81e3f0b600a7424052b4377500c5424052b819230708c1ef7003dcf06f078073507071982981c640a2a81a291bd0a4a01e7c06b992dc4072b01a2f064b296e10e8107fd81a2a52a761a052b019fc06ff01ef40050a73208041e41e66c5d873a0400c1f3200207da80301c09183bc1caa081c3e0688d9901ab87b7068d000ee076a41dbf06f8c1a337b600506ae801818001c1e68007079c40181e72005079cc0101e7400307c94008297701c5c1da728183d08016a065c41dee1c1d7e0c1db406ee01a280db874804065f16807fbd40769070688428e507cf45076881864066f06e50060e8196f065dc1d7ca73b91b041e6f0a0c10e9d8681067981922078c8f0a4845c01ee00db8638041a2301516471e401da00c1836065ac1973077a01feb067f46a01fe90a0b41f37063a018e777c07af1ea5389de41da8ed8731904c065a4013f0ba705844f93162385076c02a81de2315dc1fe70a0ac292b07598407cd41efc77008187607ad03c5df0286e 0x400c21e915a0030a2c00108073d801120770609400c3981a790040c1f3f0051e907aa00181d01830006241c620056084801121d4e9d0a8100348182900207ff80081d52069ec00c28220033c5066004138068069c00102bc1b69ee18e810030720b60699c00d1077f400828e6004c8188640190906c0b306f0630aa206c8a7fa1ae5e60709da9c1ffa7ee07cac18ec069981a720699001d0c84107fcdfc01ea20a1e5e437620a054ea18a81072f80142981a018a70040670a6065d00182b01a75006068073800181ded0060a76772a18641005077e80101f290031f90020a6f8007f0a26c48dd5d3542901814798071c01c721bd1e9068dc293406bd847eb67807ad81de6070e01c2a16b85b943a053a419af17e5b60a7b41c31064ddef81c2d06eb71765ce81068cd2dc2821))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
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
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 3 4 6 <;> decide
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
