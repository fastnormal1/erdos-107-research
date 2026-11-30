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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,false)],[(837,true)],[(838,true)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100b9861040440365d94100f00d976104013300b876304013100b876104012f00a876504012d00a876304012b00a87610401290b600987650401270b4009876304006a00cba520400b000987570400ae00987550400ac00987530400b500c76540400b300c76500400b100b76520400af00b76500400ad00a76540400ab00a76520400a900a76500400a700976500400a50087650040000007f0403b6d14100400db945040000008f04036e50c1001c00261d1c100384021d9141002fc021d90c100000017c100cba3204006200a983204006500987370400b6008763504006c007653604007900e643004007700b643004007500964320400730096430040071008643404006f008643204006d007643404006b007643204006900764300400a300a54340400a1008543404007f0075434040000003f0402a608810040098727040000001f040261c941001c8021d89c1001c0021d894100600765260401001d949010000000bc10076522040380190c90100c0064322040066005432604006400543220407c021d84c1004006431604000000cf040190c50101e00932110407001cc84c101a007321104060018c84c1016006321104050014c8541012005321304040014c844100e004321504030010c84c100a0043211040000000f04021d80c10000002fc1005430404000000af0400c841c1 (cond (Nat.blt j 2) 0x402740c754380402720b754380402700a7543804026e087543804026c22107654380401ac0cba8280401aa0cba7280401a80cba6280400ed0edc5280401a40cba5280401f50c765280401f30b765280401f10a7652804017c0cba3280401ed07653280401fa0c643280401f80b643280401f60a643280401f409643280401f208643280401f0076432804022a0c543280402280a543280402260954328040224085432804022207543280401620cba7180401e209643180401e007643180401fa0a543180401ad07652180401380cba7080401a90c765080401a707653080401b407643080401300cba2080401a107652080401ea054320804017d07651080401aa06431080401e4054310804006b00fedc40400f400fedb5040084003c419803b72d01003bc03b72c410018803b72901003e403f2e90100700fed9504015c00edc940400ea00fdb950400e80e300edb950400e60e100edb930400e400dba910400eb00cba960404003b72101002e403b6e1c1002dc03b6e141002d403b6e0c100384032ea181002fc032ea101002f4032ea08100000013c100edc740400aa00edb770400a800edb750400b400cba760400b200cba740400b000cba720400a000edb6504007e00edb630400a100db96704007f00db96504007d00db9630405c03e6194101500e98650404c03661841011 0x10058a59504241007f7b64c424100eb3f8c8424100eabf4c8424100ea3b4c8424100e9be4c8424100e93a4c8424100e8a60c8424100e825cc8424100dfbd8c8424100df258c8424100dea54c8424100de3d0c8424100ddb90c8424100dd250c84241007e03fb72a01007d83fb72201007d03b72a20100aac3f2ea2010021bd00bacaa032ea6201007b43fb71e01007ac3b729e0100a883f2e9e010079c3b721e01009f832ea1e010078c3fb71a01009e832ea1a01006fc3fb71601006f43b729601009d03f2e9601006e43b721601009c032ea1601006d43b71d601009b032e9d601006c43b719601009a032e9960100ae43b5d960100adc3f1d960100ad43b1d960100acc36dd960100ac432dd960100abc329d9601008e832ea1201005fc3b728e01005f43b720e01008d032ea0e01008c832e9ce01005dc3b718e01008b832e98e01008b032e94e01009f431d94e01009ec2dd94e01009e429d94e010089032e90e01009942a610e0100a8836d90e0100a8032d90e01009f836990e01009f032990e01009e836590e01009e02e590e01009d82a590e01009d036190e01009c832190e01009c02e190e01009b82a190e01009b035d90e01009a831d90e01009a02dd90e010099829d90e0100a8032950e01009f82e550e01009f02a550e01009e832150e01009e02e150e01009d82a150e01)) (cond (Nat.blt j 4) 0x1012f11a661d8c6410119e61d4c64100ec26194c64100fb7b6d0c64100ca7b650c641010fe61d0c64100c97fb64864100fa8f97b6e4864100c87b6588641012a90de61d88641010d661d4864100dfa6194864100be7b6508641010be61d0864100de261908641008da595086410128bfa4c864101280bbfb64c8641011f8bbfae4c8641011f0ecb6e4c8641011ebe60c8641011e2e9cc8641011d8ff661cc8641011d3f98c8641011cae98c8641011c3e58c8641011bba58c8641011b0cfa618c8641011a91921d8c8641011a2e94c86410119a614c8641011925d4c86410118a594c864101183f90c8641010fbf50c8641010f3b50c8641010ebad0c8641010e3e50c8641010dba50c8641010d3650c8641010cb250c8641010c2610c8641010ba5d0c864100d88cf7fb6e424100d80cefb6e58241009a772e1824100cf0cdfb6e502410099772e5024100ccfb6d90241009bfb659024100fe0e9661d9024100e8e61d50241006b3b5950241006abe5950241006a0ba2619502410098fb658c24100fb0de661d8c24100c87b6d0c241008f7b650c24100dce61d0c241008e7b6588241008dfb6508241008d7fb64424100be8bd7b6e44241001e7b6a4424100bc7b6d84241008b7b658424100ed8d8e61d8424100bafb6d042410089fb6504241008877250424100cee61d0424100a9261904241 (cond (Nat.blt j 5) 0x100aa7b6a5924101487b6e19241010bf72e19241013f7b6dd9241012f90e7b65d92410178bfa1d924101783b61d9241016fb721d9241016f36e1d9241016eaea1d9241016e1597e61d9241016d958fa61d9241013affb6d52410109ffb655241013b139fb6e5524101397b6e1524100fcf72e1524101387b6dd524100ff7b65d5241014cfe61d5241014c7a61d524100cebfb59524100ce12dfb6d9524100cd8fcfb659524100cd3b619524100ccb2a19524100cc11c3e619524100cb91bba6195241012c12affb6e4e41012a7fb6e0e410129fb6e9ce41012a9297b6e58e41015b3721d8e41015a93dfe61d8e41011ffb6dd4e41013cfe61d4e41011efb6d94e41011e7fb6d0e4100ed7fb650e41011e91d7b6e50e4100e8f72e50e410139fa61d4a41011d11bfb6e50a4100eafb6590a41014d138661d90a41011b91a7fb6e4641007b919fb6ea4641011a9197b6e5864100dcf72e5864101187fb6d064100df7fb650641011890f7b6e5064100daf72e5064100ddfb65d0641010dfb6d9064100d9772d9064100dc7b659064100daf7259064100fc3e619064100fbba6190641013d128661d90641011fe61d5064100aa3f995064100a9bb595064100a92e995064100a8be595064100a80f826195064100ceffb64c64101080fefb6e4c64100fe7b6d8c64100cd7b658c64100edbe618c641 0x40722832941b040720732941b0406fe632941b0406fc532941b0406f46a1876931b0405ea865931b04067d872931b0405e6862931b0406f2432921b0406f0329641a040675879431a0406ec532861b0406ea432861b0406e8328741a0406e6328641a0406e4328541a0406e2328631a0406e0532761b0406be532741b04066e6bc327651a0406ba327641a0406b8327541a0406b6532641b040675526431a0406af6b2325431a040462654b90b0406ae321b90b0406a6633876940b04057c865940b04057a863940b04062d872940b040576861940b0406a2321940b040627875910b040570865910b04056e864910b04042c654910b0405ff879430a0405fd879410a040674321760b040624327650a040670321640b04062f526430a04062d216430a04066a321540b040665215430a040666321410b0402fc575fedba99040578573fedb9690402f8571edba96904056ffedb86904056dedba86904056bfedb769040569edba7690400cbb802ea5cc1014a15a9597b6e5da41018b158fb6e1da41018a91c772e1da41018a372a1da41018996cd1efb661da41018916c55836e61da41014f94e7fb6e564100af94dfb6ea5641014d7fb6e1641014e14cffb6e524100ae14c7b6ea5241014bffb6e1241014b7fb6d9241014afb6e992410119ffb659241014b149fb6e59241010d772e59241))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x17f9c7d643a040223a8b973a040221a5b973a0404eaa9b953a0407f1a8b643a0407efa7b643a0407ed87b643a0407eb85b643a0407e975b643a0400608e9ed50e8101ffa1da90ec1007b616a5ce8101f861e990e8101efe16990e8101ef5d6990e8101e861d658ec101baa19658ec101fc1df61da50ec101dee1d650ec101b9219650ec101dde1e594e8101ebddd61e590e8101eb616590e8101eadd6590e8101f95dbe1e550e8101e9df81da190e8101e95d6190e81018c76538cac1018872d764ac1017ff2e74cac1017f72db4cac1006bf17660a8101eca1da90ac101ec1cf61da50ac101cee1d650ac101eb1ce61da4cac101cde1d64cac101a821964cac101cce1e50ca8101e91da10ca8101da54e95190ca8101e998cb246c101e90cb1cc681014d1952e46c101e828cae46c101dfa0cae46c101df1ccae46c101de98cae46c101de14cae46c101dd90cae46c101dd0cae5068101dc8cae1068101dc0cad9068101481952a46c101db20caa46c101da9ccaa46c101da18caa46c101d994caa46c101d910caa46c101d8a0ca906c101d80caa1068101cf8ca9d068101b8e1d2586c101b861ca586c101ce20ca586c101cd9cca586c101cd14ca586c101cb1ae61da506c101ade1d6506c101882196506c1017fa192506c101ac61ce506c1017ea18e506c101ab61ca506c1017da18a506c1 (cond (Nat.blt j 8) 0x1a87c96b04006294196087cba6a040064faa1ee5ac1001878db9fe5b040061d81871db9ed5b040061d0186fdb9e65b04077dcb8d95b04077bcb7d95b04032dcad985a040777cbd965a0400639b2b5d968100bfea2e5d681001866db9fe4b0406e0d65fe4b040060f7b6fe52c101af2597e52c100183e060e76e7b52c101d9b2e7b52c101dcf65bb52c101dc7657b52c1001831dbae94b040060bf6e3a52c100182ddb7e94b040060af6dba52c101d9f65ba52c1001827db5e94b0406a6d65e94b040060a01823db9e64b040730cb9e64b04073dd97e64b04072dcb8d94b04072bcb6d94b0400638a1db652c101c9f2d7652c1019db197652c101c8f2e7592c101c872e3592c10018b8876c94b04066e65cb84a04066c65ca84a040570a96b94b040062c21dae52c10199a996e52c101992196e52c10018aa876a94b040660865a94b040060ce1d6592c101eefb6fe4ec100182f987f63b040778986f43b0406f3d96ed3b0407b3db8e93b0406efd94e93b0407afdbae43b0407b27addb9e43b0407abdb7e43b0406e7d97e43b0407fd987e43b0406e3d96e43b0407a3db5e43b0406bfd95e43b040060bddff6f990e8100182dbae643a040060af5f990e8100182995e643a0406a7cb9d43b0406a5cb8d43b040237cad983a040235c5d983a04067fcbd963a04067dcbd653a0407fbc8d643a040 0x10875328040062f52883f2d96014a36f2061b5ad5add97b400a875605476f0b96528042e594e0112052200d964504db429d4ca0106c06b7c180187c203f294a01443f294201a5b962a0696e58e8163456c06917aa5b620a055f49849ad9d41d884201002a1d4a016a86aacad875a0547ea33f527641a056f01a729750ec1d87e43b040294c90167f0a521080403e90639876be060e5384ffc18c025d84c11661be383f294e013310b90a853280489003e5060f4ee51ac03b659410fcb98805aa8183300a8752069ee596813f76c4fc02a5cc810a97328043f29ce01330ca7d65b053cc00a87538053acffce060fc03f2e10100dcb8104073d6700ae67b5221ee271db652c1ca5d94b05aec193a7e300fcb7404294c4201e943109040372dc41d76e94b04186401dec18bf00d9435057ad4e4dac8a450051cfd001bd1e300d9635057a14d8da089829d4820101f85e94be97995e051e0c87d43b043f21d601011fcef49ec78c2a1cca010018bfedbf98b0403a1cbfd98a040062ef6eba62c10018b9edbf97b0407e7cbdb87a040062eb6e7f9ac10018b3edbf96b040062d818b1db9ed6b040062bf6e3b5ac10018addbae96b040062af6e3a5ac10018a9db7e96b0407b6cb7e96b040065bb61fa5ac101ecf2e365ac101ec72df65ac1001968c87d96b0400659aa1f65ac101eaf2f6e1a81001962)) (cond (Nat.blt j 10) 0x41d56ece0e23c1d29ed90a81a7b953a0573ab455f4047c065dc1b5cd01e418ec06e06f7f97ed0610ba763736061ac806995bd16b372190641379069ec010c40c1061d5ffd5e97f99d01c01d908201202f01ba9ee50a81a7b843a0596b91b50753108042f5788e011d4183006190199cb41c818e5067068064e02cdcf1cbdd88019504c17980668c2d01a802594d410fca728042d43f29c20100a87220520075324041d4c820120a9a9ee50e812eba7b865a059c85c04918ca502c16390b20a86328043f219601c86d43b040467065d8295cb94bd62a9ee502811ac1a6061ac1d5042010094101041a003f2d9016f96a90fc6528041d484201652b91b04043f07d7260679c9d69d6e52c1526010f41938060b1eb8026191c107a062b0196f441943f299601449c5f8148c2b06bf29b652c117a0fcb87804182e745dd8cd96e10e810146fe72c0629dbbe96d90681a7b641a043f2946010fca718049065881f1c010c81c1be53e99ba9dae52c1061a007eb6e83418a00fca878072a365ac17ab008654105b9c3a5c88196406c0a60fca758041cf29f65ac10734254a37b0062bc02e1d48100b8650053e51b43f2dd60131a0e24818a96dd8a81a5b763a0696d90a8127d2391655af07701090189b8818746bc0638d2a074200eaa87b65b043f2a0e010fca858050dc7eea2d94e810f8524260374 (cond (Nat.blt j 11) 0x1004c8c0ca5328048f696e10e810019fa061b8025d91c16f87b400a7434044ca7d43b0729f6d2c16e7068c80067cdeec19bb7b21b407206c061a42f5bc8289aa802e9ccc10757af290243b060ca8758041893b832e1d6010eccb8fe4b043f6dd6016bd2a300db0ca1a81b9a1d6e4ec11fd0fdb87804012e1c0067a418a9060fc1b95881c82cdba01e030ca75280470035b26e02641f80fdb86804032207e062e57a0fe00007532604d8996740018a2066a849d5ec03f6e9010fda878043f6e9a01060d41914e01a0b80e0b700da865042d432a1ca012432380766b61f22070ca653804f6a901b916f8789190fb8f6ae0ca72080418aea7b652a0699750ec157d0ca6528072bf6da81001e801d4848176f76d0ca7218041b0999af05460001b018340ca865804d613c32bf6e28167d0640c1d5dadda41a498dae69ee4ca8143c00abd94a506c1652931b056bd7c41969d6e4ec16a40631e0432910b043f6d96016f406f01de1f91ea83f6e9e0100a8732043a84ad1e419725394f952b23f5750a865280418a5060f5cf81aba5948641c7d965a040065f85b43f6ea20157a4b04782207bd06284d98db0321cca017ea87a943a046b99e007610a006598216901288183d07f7f30096541053d42fdda1dd818f173976e0730747fe072181a790699198d7f41a7f0bb625cad965a059a1f8c2a194e01 0x10618c6d59d8025d04c147f1d6acecc7c802a1cd014a04e60a832080432e5ce01327410a04aefb5904241017dc18e41781aa2e596816784e4186adcea16e58e81325001828297d06068fc3b0025d90415b32e15ab5a10e707b0cb9658045cb9fe4b046c5cd5d6e58e81320001a3a065a81964065816f56bcaf569d5f438d8bc1de1ee5968100b9750045e1d650ca8101ff5ffc1a282210bf3c1b240658025ad2b962b3793e3683d82904ec3d02c400689dff88802f8182f38193f5b21e4601937064e419a106c8c18270b80e27fc2c4e8192f64de095a2069bc186f0b700cb876049cf2ffa628100e943507fa50c241fe9431907fa4c82414b43b60a76218044dd3ec5d00069b41ab2bf6de811321211ac122001935067bc1867061944a95e18803f6dca013b700b8722040067e9fc47cc2c418a87ef6c8067b0329cca0117906185ba832a1ce011280a1062c94b402e1cc810fdb738047955c528d987fa590641cafe98a040068ac18a10f572a06cb019f37ea1ec0aa7fb7e800ca874044944881a60068f818fa062d01872062b002a1958163e57c4a21ae1371690fdba5804967d3613630a7632805ba84570066c03fb616017217658e8127e436628003f61d60113a00fdb84049561a5b863a0407bd0698c99c9e43fb61e01cadb87a0443396f77b9d86e94b048b85132b61968113767f138)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15390b87328049805887c01d904201060e48a41b334ef66d1ee53b1ed7f1069ac594187f13c0bb2271f023b1f80f3527640a04990eb09a5b832a05ebc329482011f91f6001abe062901fd9a57dc02ea58c12818e36ea1e95361e81ea316e891c1a660098653041aaa13f061e41b2662f6255fb00ba8660432e1960123f23d1340b3d96fe4b047f9ea079f61b90ec12310b500fc01b7b066dd0e82dd8ca010a45f90a3019801b3206cc1a819c08bcbb0788cb0781d91eb9ca9fd802a59481431066d019ae52f062e97a44b82b46a429d8820107c7f85761e41ef001cd8f418710e806f081b2d7ab2e9016a839c1c8186e3ea06ce0b069064ec727a0c2a1d0e012400e563a069cd6c025e86bc1bb06d27a52812f1b65a65e43e2062c405b32c02e614812096360649c19253f057c6a80ca8538044b128caa46bc43f13ab1b21b36b5525016c0f901b32187061a0321d0e010d6ac4a5a9578d28419243eb0ca8328055e04a84a5288e8805ad5a1061b82f8f841b2f0a9743805f064c418660686320640fdb8380402e60c810fdb858043f6e0a0112606180187300ba87005000ba943044eaa2e50e8187b943a0432a50e010a87318047f41b81b724f20ee6aa1e5063df729d8241dca72190772a5864153500a8726051c11b02a08420100a832004882b941a043f28ca01232b650e817eb0019f056e (cond (Nat.blt j 14) 0x106cf87ee14a506c1018e58b58cc1ae3686dd006b85906006abc18f1063f0192a2f16756bf06df81a323c9ec1c8acd1d51cc3a8cfc186376126107c5ad0609c1cd5f418ab0608c9d32a350ec13ee26dd85e43b042e58c6010b96328041c295ef7ad214e429c842010c72108069ee58a81c7d852a04192e528641a05d6a0ca811ef01ad08d06ff1761ca81067b03148420126c23f23523d2a0018ad89599c1b7006ead306e9c1972060b41c2d063949ccadc6a592e32c1aa9cbfed8a041ab2063881bf857a5e0732065ff72a582410ab4f74f9202dc2e1d7b2a3592c1372d87e64b053c72b61ca81067cc328842013e3a2b841a043fae8a01018881bf0062e8032e6101069fc19760a34f15fb06aac02ea1cc17b4176064dea2e1ce81063c02ad3c4fa4f9c314c8201415a8f4ea2640feba3804dec029d510156eba7e65b05cbc0069c97b81af706bd45e018b20b62370645f206142e06df01bc2e1d0e0106ce90009764304026190c1065b0196a433065c9785fddbb42e1cc6013c02e1cd010cb8738072e3f9ac10fdba38053801be256200ba831053868ee1ca810c1f81f0328c82014e13b7001f7f9904241841960b04cd8ea12903f6cca01001ae55178829913d9c0a168062917f8bc1bc9ee0853a0c98859018b5089a96e0df819677b462434c268016f57f418a30a52ef4d785039eddbc47 0x10629de94a94380a8ca917c4d070bc322e481a3c2bd2a62f12ae241867433069637097b41c02d8ac8006406d9c19ef0629828c1af20bf065b47e81cc1b24064d8b919d81b2607d302e1c8601070b5072122c068e8aeca84a8de8ca897bca90bbcab07061950c419d8d45903fadca0106cac1c2e06da4193206afdaf81b81d4ab01bc3fb28a0117b2a6068f83fae9601eba764905152a761a05356e063a006fb27b067a09f41c34069c0185ae418ab7b90690c1a97ad49d8c6817e44a80085d8c2816304a6062b80068b01929067b099772a1524106cec19e37786f62775e42ab07706b982cc9e0187a06ce566bedbfe98a0456296d09765bf8ec1060e018ec4ecd86e32b0418a90b86218058a806af066f9dcdbc49c96fc9c41c81ae10ae27373937d06ce81923064b8193c06ac0e7eb4bf27a7e334196827468afd827d00d8752055b95f83fb296010fed75805d9818ba2380ca762804400e9437041830fe931090538c1aa87b5035db90ec1ca7e43b044dc70a7320804191fd71761ce81001920066c899dcb4190842017be4b226d7b67666e42655b226407d27d75a962a041b601fd5b37ad4bb4730609c7c0fcc724c9904281062b9580328c018bc1881ab1066b81f898dd8c1865361063cc18fe068d81d56ac18290609418ad27d10fc4553f06e9c61d58c1c2f5f57b320928b064e09e8d)) (cond (Nat.blt j 16) 0x432084201001bfe0678c1c6100da943041a7d0098645044a003f6e141066e019e3067c5ea003619141ed86419047f7b61902410630b86528059c110098433042a50ca0186d943a046871f650e81c5d943a05900c5322043e40314c9016af00ca32604031cc9810b80e10e80effd8410905caa1068152a841a043b41aaf06ad41b292a5a5b943a04029480812f71f052400ca75404bf87a44a000f3066bc19bd063806b01ae70a8432805ce4cd7b610c241ed84319041ed8fc18715610c762080431d88601006420005a93fa5082410bac5d942a04053b073a14fd7d41af206c89a94015040012f10b0064d17a06001a3c4f553f5fd4f7007632604e0b86328041d8c82012419305e25e01c3063c93d81aad67e2ed0ac5e4c7d862a0400b8653804f00653130431d4c6010361bf92c10fb0628404ec4ea23d076310807b618c6411c406a8c54ec200061c56fc192523f619064124814c950428106a8031d4ca01008653504301fa9f831f619681069800061a81c431cc820123ec7d863a057f9cc88b000076322045f45cc9f800729415084201528008b87c8182500d942304182e072880350c90100d943704006116c0662777b1068980069ada0678d7d97d1fc12d05d40190c8015ab061a418f10647028b175d8e81001941b68067c19dc1b2707e1fb074064dcb941b250a406bcc196e723 (cond (Nat.blt j 17) 0x114014c804126ced65209041c4006dba9ed94e816ac06088c881c3f08006ce002e595017f0009654304006fc94a01a32a65b93b04af836994a0187a652a0729b50ec10c1b8ecc03b69941433200006532504dd5b061c41977068b721f596c1c8d652a06a1f596c12ec0c87218043fb6a2015aaa87b93b05e941b2a0a96528042a58ca01653941b0594e502c12f4217530a058c6502c106482a631a040063dc1b3006dd05b019fd068a01a303e05a75a17b97792e936b7eb33b48aa8e2bc008652204cdc32a14a013352a2cafed6a044065981860060a10f1b999c1999780192c2a406cc69ee54a8165486502c1144b8053b063c41b2a2f332fa85b94b041cbc06dd41b39065e81932067d11f91d032d94a01c7d652a044a9ca1506815e306684ab42c41fb1f594e81006532704006bcdcb0a073c801d508010a97428041c7706bf41b2126d7fc3264ae06cc71f6e1a81064bc19292bf4610018e63af57076833a7ba5767a82b806bfc02e9d9414a9071bc18317f966126a06c88aaa996d0ec1325065b032a1c2016e3001ba806badc90019509410a754280421d50a0106cc81af813406e8c19e50679cc8cdc729f6dac12333697b200fd9650403595141064e818604267ae33067c2e6063d09b5cf8db06e759790ec15654bb739641a041af73a36e83260f506b95ca59068182a731a072365ca81 0x47f81ae8060ac1bee221220072e1cc50a9d9c985a732a041aef5f0db6fd4b0419fd067856e6a2e4ca810ca82080432a08601829640a04861902816601e5001cec7e30608c7e1cfd0c42a5d4a014217b606aa01be50c852180421484201241aa057e001ce87e17bf0cb975804032e59417fd06cf832a5d60100ca96504187d541d6923c7af1ee46d070f41a7f06a841bbe063b7729906415e006afd7c83214ca01c8d975a0548365ff92c11f7066b49c55d5094006bdc8d5c99c9018e8a87b64b040072ec1cbd7b4581876381d62235062d9fd01be907780f06edc026184c16ff06c99e9c7991941b347a9069dc1ab05fb1e8074dc19bf009760304e00a8736050e036a1ce016aa076a84d5cb1dc9ab01972074b8972e53a00a875405085c9cfd82a54ca015f857400d9850052acabcaec3ac036e948106df43fb696010c9947ac7b06c76a3992c11aa0e71ab01df41aa6062ac6e09855fda9c0072c5ea09062a8186a0097633041d352287e706ef01db3742961b042a1d0a0167f5ed27d779069a50ec01d504c106398025d5081ca8d65b041caf06cfe152586c100406cd400c1a6c00ba95304077f06d90d00b975405ff1ea91d11c81c694320097543041ba806cc97a41a611ae00e65430403b551c1060a41b3e065cdea51b50ac03f95141062e0196e6f6320087320807236e9e81441e81bb7))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x7176dca81236002d82d429c1828267072d81afa061d19f01c373f30634623bc2d7eb657f92c1fe43209040074e81933476061c5e9c3082a928debd6ec0074dc2d01d39060c0193209cc11f418702657ac732341d11d5e98182406bd0998183807b240074d81d38060bc2cc1931731301cd1d1e949078cc186f06ec018250608c1af306bd59dc9941a3b47d3b70087324052d42e418363be0793251ea2e54e8113206fd84d03062d597f90872108044d44c84d000ac7ff06bc4186b06eb018210b6070b93841bf0c87d95b043954fbb59486410688c4980060a02b0192a075f9c982a5d4e0106da8186766f072ec980182b7fb071e03fb2a2012394b806bb01cf3064d98b0036ea00106fb839137270cb953804972414af8320c820100c8734072365ce813818a977f001d290a1068b01bdf89fd08cd2c81ae64b6541960b048fcae9df55957ecfb80320c9010ca753804498620006f8dfc08bd2b81ae2060f19901a283a40a62f30ea732804b00eda7704717623a00e65450579729f992c12f235cca8182a741a041bb90ff754960b05f8407e806ae92a81c4193606ee42bc007500753220419509cba4369cca01ca7e95b07b69d5241da7e65b056f0192e22e3b6001cf47ef7e106ac5fd4182d223063bd8e5d9504580c18ff3d7cc6e4214c820106bc5bb18800073d01cf27eb7ed38a7bf (cond (Nat.blt j 20) 0x106980888206dbcea488c6bc0065f549c60db8638040066e41c2e073dc1b6e06d869f218e81065e94903b69ce01864b91b069f6e1a810002ea184147653b06da0ac29f214e81068d898801018e753d2bb066a400c1d7b465002075f0e9000c1bf100206cf8af00075dc1d79061c01d3d069f01972064c818b0061912d42f83a81ca506fc41b3606cd01dfe079f018662f10eb50e065f9da90066803b09061e03ed9e0b079d1f99ee81a8bb1d4a586c11c01d504810854108047a69d6d92c1a85b64b048dc1bac76b83a752a041a81a00075c81869065ad2b847bf063064ac38c1df72ea062a41c7e079d4390d7630c8742804183c06cb93f9d52586c1066a41c2c122001b33075bc1866075b418a6071a419680b47b2060e81b2a064a03801df42e7071ec1e720e129d80388186e0ca84380402ea59c1074c52a401d90401065cc02e990c1069b9d06582c1065bc1b2739ab42a82a59e41b666672e00b9328610a04ca10428106ad6a12d86c1001d660bf060c49c13bc187d27234a6a90c1b6609ee419fb0710ad0aa0b55a12f727d001d650758c2f8183e060f0187c3096a807f0a000a9750041b6407a060bc9b81aff06ce1a8c1c3e271270074a12a5388394186306f0a637166307d073069bf6dbf92c17a047913f068c81a300873108058a4db17d4c65902813b13ad72b931a0485d90281 0x5288a67857c077002e5042017fa064992801bb6dca86490400a117206688db05067e818b046b060a07b01d37c8d963a057854a5042810ec070be0ea54a81001bb93731bb67206f8c0072c81bba331070e019354a40054102041d35070e41ab400a8632051dc1c307f1069cc19f34e566966b070b0195ce994a813f1269001d81eeb06ae41cc3069bc1e6323606ac41df406adc19fb781ca64af068bc2071c11d419ff06906aec1bb646c001cad076068b81df306ad81ab8079888d41ab00c87538041ee9069b5c29396ea190641da8641906192a46c1067e91d01937215064106ee06801b350c86538043214c20187a965a0594e442c1001b01b41ac1c7b067e01c69067c01eab07b981c630718568032e14e01381baa06dfd1812e81a6d06abc1d50820121098032a5901116ac6141bfa0b8642910b042db72a442417a1001ba53ae4b4069d86848e019f81a90019969e1e994e8106fd42cc40b20019f777bc7dba6a0419b2020e990a8177a0f7066c0ff3236e9a81067cc0066b2152e46c17610719b236d9681c8d965a054fc19f1001b776419e6070e419be5700cb752804a066cccc21d6e52c10087543041931875a94b04192c00db870041b7c17432100a85340402a18c0106fa83070b1288c06d9f217652c1066a8040025904c1066a819bc070c419b443211288f811bc1be3422)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41b70565070a800659418e50638418b54b15b33312e7c86d94b041ebc0e9c7db63a042901aff070d01c326e75ebcadb86a0400f057507cc01e28067c451018e10cb653805ce9ab032cc82010609400ed06f88c0739d7c94f41c22001d2426067f067acfe01b3d070b018b92722bf003ac1b2e07ae0aad01c1bae7f806ee95c01f2b073d450b206cc01be2062b84eb23650e81c8db63a0723594e8106ce41e2067b006e41db80e7301bb600d9545041cf263106ca55ac1ce65fd44025040c107ac8a941c2b06ff0f06d801ba600dc91305f941c7a6a71c50af0087534046f818b0f96410905906e42c15e60729c00e2073d818af3f61bb06c961f194e8100382dd50424106ed01cf33f3002e82f01bfa0be0768c1aff07aa49f01af7078e81afd07bf01b3307cc5700dcb85041c6b070841bf20cb84380432e18e0107000cb83204032e1c8106cc81a26064f019660789ca7e67e06a85d7b9fe0f801cb9068c032dd4e0100a853605d4ae46c1142e5d52e46c17b8073a61f2d96813e800dcb63041a685b6001bee07684037250c100ba9130402e15041854b90b041c6a17252c166c2674e406f921f2d4e81875c94b053f069021d442014397e5a75b91b041c3b001cbe0a706ba41e7326606b841e2406b9c1efb452c0cf421904201061d8d0aa065b82a594e01075806076b43067fea1ae52c1 0x41af1254dd6a05942d41aef06dec1ae5074e19bc28c192d53c06ec42ac183d0a6061c436d94e01075b41cb5079bd8f2992e46c106ba41c6d06f2620c83108050904071f6a0ee46c1a84b91b0508c59807b9874a91b054a90f00075a04c04c54e80259054106ad06441b74532610b0432a5960152b0096103041d3006fbc39e952e46c1061b01ce5004a4197b1fd12a12c07da81ba307e941f7f07af01eac1611755ad5ae00a9650041ca3063c0019484c1063e41ca606fcc1ab506ab4019040c1074a54dd90a81a76b91b041b26ba64219041be7069cc1cfe073c02f81c3b070e55d3729886411200ea4ab3f2666874a62b041c78537420a0614e98ac10b3003fc7d048018f406d881eec2bf064180250c5410f0062a418a7063bddcc1ec02a50c01068801cbf76640183007ad819a206fa81c3d070d01c3200ba413071f658e8107e2ee16a06cb018e6063a018bc061801874072b53e819e207c464001c387c1b3d07b9cae81a7506fa5606fac1bbd06d060e41cb26ed101aa7063ac1cba4b700a7643069db252c153c070e800f5076f83ddc4c1bba060981be607cdc1b6e342741c3d070b9e06dc81adae01b87c818e45975fc072f400f6070d0c069c41b3907b8cad9b481bb9069060d41cae6e90608c1be557b06cc41e7406cdc39803214d01164060c01ca72353e2181cbb081bea541cef) (cond (Nat.blt j 24) 0x1070bc5b81d6467d00a752404369d4a01066fc5ec36e1ca013eb77606489f5a0071c2a1b652c1009c45fc1e701a1076dc1fbf07fe80190854106007ad01d41be107a9db85985e068b4d069b41ff1381db2076c0196d07680189bac32dcca0167506f88b069f9a881a2887b653a049f01c2b57c73b641a047f019b83e50a7310804014c40c1f965109044069fc02ea18c1728651a05aacf001d6f57400b8643041a7d16d66d005d45cc1e64076ac1e3a06888037258c107699606edc1e7b6b5501ea806906ed58d52065859a801d95041075cc19f606fb01fb10e1074ddb00b6541041967068f419ad00dcb53061f6d4e81a7cb53a047b8029cc9813b619ba41bbb466095ac1a75761665165001e7400ca863043a0032e19c11c32e1ca010019ec07aa5980581cf036194e01565ed8f96b0438c3b61ca01728641a040162071dc19f106ef41c7b0760a2074a00163070e21d5042415fd075d00075dc4fc1e26581841ba232c56906bb01ae406b981d3f6760aa101ca1071d01aae061902b41d73a7cb65a069f2596810ad06bd1988013c22e075d04f419ad4de32956606ba41d3a0095413041ab606b801af406df81f7b302e14e96ac406ff81aaa52a065a01c7b071c83e84e03a01aea327540a057e54cc1f230f8832910b041ca1429432004dc4e41d70138136071d81f7806ebcf68c955881abd 0x41c290a0a01c3f0a0f41c63069b51066e474c1de2074d179c1a2563906bc41be37bd3286e107ff52d436e10e010f70db8628059ca106e42c15a2065a1ee01cb40788f2a3652c162a841a0401e20a42c19b3069c41a67798c81ee7083001bf2066b91adec80073f87806f87841df82c19fd0a213d072dc2820070ddc069bd8c01ee512707cd98cc91330648c1da20a0d54a0a441aad077f01c402d950c113300ba5410436d9060100ba6460402e994c1065f9ca9506816bf4aa220f965219058dcb801d21006e01c330f70f86bd075f80073d46dc1a664c1f2d62a4ff201df30819f4627068f12bc18e6079156c07edbe07f5ea83574006dc4cc1c310719419ad6bb0a000c72a941a057e01ca3006d01cf1079e8aa01941a384ab7ac165130067d82a82d44a81cf91767a6145c41cfb131065d128c7e0bf95320904f00f9655046006c46c018bf068fcc07c9988c29c1bf322507212d0729c9620068d41c2b07fc028252fb2af5e12b0060c418297a3071fc1bff0738d7b81a7d0f056d0da6538057cc03e5914100a864307b6be5ac1065b43b69ca0147b72a641a06a36d4e811ef18ac0007ae81d30067d41a2d00dba700579c19764ef060a29f6d4e81069cc01a7062d019c1f01be807fe81e70074cc1ce7072f81cba07da41ebb07ab81a2a062b1ba19a03b6a1e0106df418c6065d41a7f5e4))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x41b795c1d35737073d57dc2306075993b8cf819e1001d3b1fd1fe581d3417a06c81cd97d83d01f7b070f81e42fc3073c81df766d4ea1ef06de01cf4076e52841d3d170064f81db70ff06c074a841bdba64109041de80628c1d645b866b33c33833f528467061ad2007f01d39501d3217806bf9cd01db747f074ec1dc5b8193c076d42f43c83f4283b0a1c0a66b07c8054f36dfd17d06b44073a84a419bc4eb0c1a81d28dbaf95b046e9fb56dc6e01d625b66696784f30b8336638071ad195eb4cf002ec2ee1c8f81d610019a31400ee070e86903e41c7806dc87065b8406788c9d44281651940b04006994b9cba5acd7b41fbd87a953a041978074ed38c8e001f32e70a19c3a41c352c1d2916f06bd5cac5fc1beb0a0941db0729076c81b99951d81d320f40a0c81f645f10728c1bed068bd9f84071cc1b6d769532940b0419ee065d01c38068994e41d5ba4ca9ffa1ee54e81078b06f57f95a81af53b1065c50ec00789c7c01d2d076ac8074bc1d3b5ee06be9bb06bc28640e6070c81d2616c06bc9ca05f01be80a0881ca0068b19ec1bea077a59801f61076bc1ad9891cc2c41f6d070c139df91f88ce16b01ef03fe06bd06072fbfa5042416b5d85e94b0419bac7d853a054d0031cc9013244360789d7001d2a065b419633ab066d50d54c9ca9946813220789401e6078801902a82fc1f66 (cond (Nat.blt j 27) 0x5ce1142f074fc006ae0ce018099c998d074a0e3c6841941ba8067f818f607ff81d3206ed13a5ef019ba075f01da506313a304f58ec8b01de34332fe063e19527610a04321482010d7ade981db985a963a0419eb35851942b001fab06106e9018f206ec1395ee019b6075d81d24ca8d97b05ac1bf01dba0819e92d9d12066fd0a4026169d074884d029d8420106eb41d736b1076b29ee58e81c5d963a056912f0c9d84281001aad4c02e5c501073f0025c40c10c87108045cd706de819f0063a01ba64bb7ae075b198819e008919081a9c19b666b000258c4c100b931404ff4183ffe431090402ca234073d45b81fe400975370419b862a63c066e8d95106dd018e207fa81cfe3c49819a60c76108041b7f075c02879009310304024840c13f763606384321d4a015b5752941b05dbd898af81da206ace1698ca811eba63b41b04010bf0bb400c1e740020a19400fd0802262272fa1270e71802e5450100b9614041ce606dc84fc025440c10f7074e41d3700b9414041ebd0f4065e85f98801b2467173a2c02202212220e20f707df81c610718c1f19074dc20719419f106e941cf5739077e86b59c06d13b41d6852e008807fd8074d83843d81c6217c06c881cf67381ac147c41cf406de81df7734081c30067b92a47a401fe1ff2f10f507df01c3f07a17b06c843804073cc1df866e4eb1f0 0x402ea51c1001e385f200bdc03e6114100bd403a6114100bd003e5d14100bcc59802f200e96450402f077500f848a8007c99cfc007f8803b64cc1001fbc00dc93304007f8003ae4cc1001e2500ba9330402e700b96340402e400a96360400a0e402618dc100283700986330400a0dc025d8dc1002cc2ac00b36e500add0f002b7009743304006c9c02a5c881002b802d50901002b001d50901002a8fdc00aa438002a50d800a87600029c0214c901002940214c8010028dadc00a23270028401d4c801001fc0194c801001de01f5001af406900a881f8037407c009f0026104c1009f09b8007443f009e8025900c1001c41cc9e49e81be7076b41daf076e01de6074ec286d4e16a311d66e23f4f84663314ba064ac65c1c25077c81dee69c7bb0a2e91d588372a18641327640a041e7006a8402750702762774be0a2c53e41f680778c1bfa53552c4b7072f1a942d4c82012fa4f475a963a0418a85a2077b4036e1401597952bc1b330728d2c0006b909c49cc1b19074d1a6c1be04f5076fc1bc5986b5906442c100641010419e406f06ec9f981920068a0b292dd2e0018c40c106a943667068ec19f5501b2bc5d973a053b4026c26d06726e4f07e306ed4025908c14b446a072c99981dab067a21ee58e8187a963a043c02dcc4201076c0c061d55d41ea4077888d42e14ca016755e14a6001c27)) (cond (Nat.blt j 29) 0x41874c5da73a072bfb6281da7e96b05e9d4bc193a007dd48803ff63c007dcff99b003fa72100ff1c9c01f477200fe8193b00fe5c9403f8062cc03f63a900fd1ad003f3065d803f20668401ea965f43b0401e70689801e756300799976d0e8100791972d0e810078a196e4ec1007814cc03e8a8b963a0403e61a800f945e803e4061b003e36f0006e596e50e81006de19690ec100ef45d003bc17a00eec5a001b265a943a0401b065a843a0401ae0699001ad069a403b5a8b962a0403b285a962a0404a287a952a0401a6653b91b0401a4653a91b0403aa72a961a0403a852a961a04017e4b9005f52e403a3070c80474071c4017afed653904037f6eb00df81d23005dbe594c641005d01d6400de01df100de01df200de01dff00dd7e610424100dce610c424100dc661084241001be23bc00dc9fcc03704a1001bbf060b4036f5b60059c3f14ca010059436d4ca010058c32d4ca0100585b9401603fe004fc3f8013e7fb004f54c0013c7e7004edefc03615a7001baf0a9721804042f0a952180401355ba004d0294c8201004c8ef40131766004bd4b4007fec0372e1c1001ff900dcb8304007fd803b2dd41001ff500dcb7504007fcc0372d9c1001ff127a001ffa1b800ca4b84007fe0037254c1001ba000d985204007fa80372d0c1001ff600ed94304007fc09c4007fd403ae5141001e3a (cond (Nat.blt j 30) 0x4fc41e60d94fd3b0419610a4c81f6b0708418660719418af26507dbc02e4850106ce8043c061a828f2060fc0072807729410a0402a1c0810c87208061ea4ca8100e306a07e87a81f2d233234076e41f7f1eb33f281de5076b47b41bbf1ef329410a041afa070888b1c80186ddca7649043758410a041afa50186f0720e3007d87bd8e50428123900c87540489149d8c2817eb22106c85a932a041fb8003298ca010a63208041dae07dd0206bc01870634001dad07dcc6fc1f21333060b428b60a2c018ab062888841e2b064b41beb0a3f81f37007b47981dac07dc81f7d07eac1f200a9e41e7a079e01be6079d80258c8c1632910b041db60798849849448c4885882a600a8f1348183463862e0b7320804029d8d01ca7d93b04031d8d0100b76340419653317698e812018750619818a20ca75080418a607a95bac1c3b09590196f7bc0629150a0b96d0007da3697a52c150700da750041ab86677b900da8700403b61d01061fd6bc2829001fa82a875a943a041ab8201e7eda6e94b040079801b6a3eb075f0007de01e65c5d863a042a2e060901f69078e999c021d4d41064ec292977b67c00db8620462670a5dc19f8064d82825141fbb07e84a841b6406ac83fb69e01075dfb69906413e585da63a041e39001f3807dc41e34661064d829240db87580419f30a0901875061881e31 0x4297013976d1bd0b94328041aac3800788c1fe907fac1ff407ddc1e070ace4296e17e674006320204297313a0aad82aae0a9f81b7406d901ea007b901df60094323041c67065e4f81bbd0e01eb907a9429620c86208041e82827072eaa1ae4ac10a0e818782ed76a843a040441c88f88dc8b81f71277278077f5cc81fe307fb88bce8c60a99c1e29077c41a250708c2a504201072f81941b3e071989f81d34062c49e01e7846d676079a839c1c2cdca63190479818e00ca65080419818fb659410a057dc2d8007db06c0a061e02921081aa0001f6b061dc28fe0a4808c47a0dc01df707fa08a4df41ff0426095065bc1e75065dc296807abc1fa106dfc1c35065909ac2822063d400a3fc1e340a99c1df607ef08a01f6a37c0a8ac29370a3ac9e01cb0526410a041c33061b831d482012770a5941e74079c829d0ca01ca7d94b04b80282d636063c00210c4c107ff372a0c6416f00069c3a29ae50e8107ff4006222e2271be1e21fe07d8499c9a01ded07ecc1fbe1bc0607dcca442c1365176061d940a6cc29b10a4ac28b90a0c41ff700ca7660479c029d8c4175a632a049b918cc077d772a50641281fe1183981c320ba75b943a05dc4187c137768661c7db65a0418e7078d818ab00b8633058f83ae196010a5d000778dbe029671f607cdc9cc293007ed018630a3b028ea064eddb2e5281))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x41e67071841c732b22322a007ed72b65d68123d1a673d12a1650a4b40101f6b27117e074841ded241d6f07ffc28380799418e31280719c30a1f88060c83d5cd018651aa071ac29eb06ddc1dab73b065e5cf06954a9cc6811280a4ac00a0c048c1e6317b0aac41c6d0c29321c18e1126075b418e317c0ac903bc695db01a3f07cbc1f6926f073fc2828104941af50a49028624b5063d83b01862001d6c76b068f85ec2b2307cb81f6826e073f86063882827079889b01cb417a063802ab012512c071b0282f0ed1221a400a83220429300c02e9cc4112206bc829210a0fd2c818f30e9060fc00c1e3f269072c418bd075a5da01a3b0ac801f2b07d949ac1cfb07fe428320a9fc029cc901060adcb4183e0719029e40e8065d400759dd981a3907fe41e3d26707d8c9a41a610769419fb0a4e81caf07cb41f29066dc3d01af5778066e96f54a85d81d370eb0063203046881cf80a3ec283752e07df84a091275f11310a0ec5f4a5730fec8da75a04c5d90281065bc03b69d41636d75e43b058df235d4a8100223a008ec1f7d078a4ebc1ff173e0a6b44077bc1d7d067cc29620a4c83a04f439c1f2507c841ca7275066bc3b05f019b252226d0e317b0a0c14dd906810ff085310804007899cec29aa23707de8a80a8499c98040e4081dfa06da01c70272001e2573a0a6a430e326623f06ba41efd (cond (Nat.blt j 33) 0x1064892076b8286900a9410041aa700ed43304613006484287d076ba14a906c14e608be81bb9132129063c8006c07a801909a41cac063f81ca2076a8283c079a01bb607e991c9cbf236dd68163b2e2527310a04022500eb433050076982836079901bb2061cc19746f6282861079f02869067f93844ec207288192f062f4293d065c58e81935063b41ca012c72b062c803c1da50a0d428600798c5b41e7b007521305da8031d4901063d018ea063c998018e0065b84c4196d63a001e78079981bee066a41ca0301da20a0c81e6006eb81ca6061bc19707a1069d0286b064e96bddbc1bf0c5d862a04406fdc1f630819b806290196e065b03f419307bd001881da077f069c81e3e06fd81f62681e7623f0728818f406eb01ca410a0a0ec2869068d818f587a632a058a81da1152e861c0060201d7e0a0b81e3c06ea81e7407288186b065b1823d0728018f20c7632805df01a6f0a0e02866769076e4186b1f4859432a041f3e144801a32063c4286d6272ed075fb69b90ec14b6c5da62a0698ae46c1001921062bc18ff0f4011075dddd81a690a1801e3506e8c1e3b06f8c2aad077d468c507e941eb306c95aec1f392e00a5a81bed073941daf621729431a0401d884816fbc5d972a05d840075cc283c079a48076ac2071d432a21b500c063984132006076a41f6d2731a00748c1d710a084283a 0x41de87e706ae820a6ec1faa06dc01b6e0a20a1e06c01fe42ea57f075a0422667255a842b6d1b5064dc60a2ac19b35ef5ed001ea506fcc1ebd073ac182506b0710a10779df981ab90a1dc28a21af07f8cba49941dfd581d672c1faf07ea41b6d27c00a93220429ab06da94845ec24d2064d48919c019b10adad9a040a2a57b57ac007795f901ab7241fa706dac9e81fe1075941bc287507a8c1bf1062c819b30a2806b41ebb182b6c073843da1ee4ca81821940b0419240a2994ac19285e8062e028b85ea75a932a0419ad0c7521804197072d7fd008801a82aa507a0778028700a1c81ea4070b01fbc0abd99a81b05766621940b04025d49c1074e17cc196d5ea066a46a418f50a2bc58800670aa881dc1dbd0a1b428a6079eca841ea1070a41fb90abc42af323d070cd99c1a5c86502c1762217430a041a01d3507fb4196a00ba4330419a5063c44f828ab85a432a045007521005d71486815e300c875604006f07ec4adc1d2b079cd485902c1521760b04780c886ac1be1664001e7006ef81ea8072d9fc01de8076c8286271c881b1ec41aa444507dd01c2800c872405a982064e818e80a5a0197c665065801cff072acbe9bd4007106a076c1ebc1aa207a984079b84d029650a2842b321a0a50c68118be0bf81bbd136064c8698006f341e6c06ee81ea4072c9fb01de4077d01a09b41cb0)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x10a9e42a770cb8528041a3f7bc776328cad852a05f8403fae1410a0f1de1ef87ac29af17e233070801a21cae875a041a22078c402828a60a2a028b10a2fcae028b917b22f0ad98ae8183a0bd22506aa8cd81967063948e0b8c8c018e406ff86e0d9418f90a3ac19e11ae0a5ac37e3076a01db207fe9bc828660a5cf29f61ac1074f418b8002d86b0ad8196d22a1ae0a6c42b642b8223102971067fc19e20a190329d0e01062da9d2e46c1061e0010552a941a041ef8066e1eb428f50a0f8283a0e952a741a040089c0007fa41ee3077b4bbc1cbd0a2d828a80a1fc287d0770c7f0abd1b8cb41d7f06598193e52f22f2bb2ba2232272246f37ba1a71af1ae7b30a6a828e20a2f81ce97701a51710649019bb066e018b052a861a04cb41d6a001d41deb7ea06af4287b0a2d01ea906fdc1eaf070dc1ee1073bc18b8066e450a6f81fad1019f2073a430668dee01c3906b081a22063b819b8066d859c197a0609c00ac0c27b75f707ab81c36067c41dea7e906af040a6f41fac0a407b80aa41cec064f81ea806fd81cee06e0740a29428b316e06a80193f0a2ed9d41dec33b5250700720710020a307afcaa01ceb064f41de97e806aec30a6f01fab06dd41ae307ebc1ea706fd41ced06d0a290ba419f4063338064f81bf7170077ac1930524167001ebe2a7073a81c81ea606fd01cec060981a7a3e7 0x4a84fb033f23ee066ac7c06c42b32070fdfd89c81f2b4760a3d019b03ef26d7601f10a7d0006a52f43b7ff077e836e14a01001a08b4a9c282a0ae903ecbd898cbc428b8077981df00a0e0fe01d7c262066a02b781ed06eb828b406aa0187f5a31ae864b90b041c3b0a6a09b819fe4720a3c000660f42f422b06bf882a50a3d47a02ba22f52ef241f262af1d23f60a69c29a5077d82067f56e8187d064d51ec1c3a5e0278001943cc2ba10b9430804010c40412f3061ccbc428fa0a3b297250e8146d271069cc9a41f701a80628e1d2e46c106a8018b300180bb88941af800cb522054ae5068107bf86bc98c9f617258e8100c85220428f706af01ffe1ef7f1521065ac3078b01a7c52b841a041e6b22c060e40689e42b762e92e82352703bb3e1065e86fc192a070b89b0985f8d194ef428e3065fcef80329488172e0181fd2772e1066f01a332f82f3070b079a97258e810649828f80a3b819ee1bb0a5e03081e6706dbc1a7717d00297f075a819f006394056f07c9404d40a38c2b700e70afd88f42bec2b722f0a3a4b2ac1fe22432707dc0286a07de01db21e9061f0187e1019b87ed75a942a07176e0a810a3cc2a7a077b9dc9f8c1cfa7ea078e81a2b07598182f01022c208841daf3242a90a19c7ec28ad0a2e02a3a2bf0a3806888d86e08e8e0a6e86dc8cc1ae7cadb85a05eee14e506c1) (cond (Nat.blt j 37) 0x419f787c965a049c89881af353d2e501413407de829ed0aaf09bc1afe289ac1b260a584b301b2e4b800cb870042c303b807e9cc882aa043506307ec4b921d724ec1071d8021d49810a5906101b29062cc1a786ad0630a852080549d04281004b829200668def01c6ea73b91b057fc0304b0293f26306bf82ae207dc829e50aad099c1af600cb87704293800cb8520614ae46c10ed8528041b224ac0a6ac29e342a33e073b81ff8067fc1ae64362b885db63a043b69d60127d2a9a7db63a06a32d96810a3d81a307ba070063a01c400cbf0008bfc00721210aebcc84c8c40acb878c1bb11e60ab8c293027b0a3cc880884a9029341f7088e01a2d781b4192242306e0639400720710c7882b2d3201e527a2200a4cc1e28066c42aac0a4bc7fc9d45d82ae01fe0618c1e2e62632e0a7cc1bb00aeb84949b428f06e906bc83e96d8ba88f09887983f028a8077c028200fd82a941a059a9cc81a680fd001c02bac12308183b067742aaa1e407ff800fd2fd0a3f87809d07c42bab2fe2f82342ae4c292a06bbc860a0a7d8dec9f4233b6cffc1f2f0a6c029ae2b8077fcb0689978c18a64a45e9001b48ccbf06fc9ccab520a4a41aee1f50aea802a50c810a5d88809a1fd84065f03078f41aad00ba841041e7c23d7610698c29f53a71f2071809b89cc19b14770a3d4006b2302aa0a0b42ba72fa2f9 0x14f20a6a83b61d60106dba1f6d0e81068b402b1066ec1b2b06a8d54c01790758cae42cad2b0079d42b2107efcedd1ecad02ae60a8c82a300094211042a01e7206d8828222cc0b2a02d484201068e05e41afa073dc76280a8a81cf322f0c29a85f04fb072e429a6239066e01aa00a6810a5cb73a051074e81b2700032dd40175cb43a041cab32a00b6413041fa2005c05c4be41fb70a8a02a2c0a889dce9f2e1a815b94429a10a5d53dc0329d481440079c01b200a7fc1fb0005b4ab42ca1006421104ab5728788b841e6807ec82a2300c875204297c5e44ef072b4297a22d066b02bb80a8902af32a606ccc36dd0e01742b91b058b02ab646b0792a02214c1ed7e829fc069c8297200dca7604306be69721ce81064acba001660b8074c21cee46c1063e1294286da7db43a041b780058c296207ea429fc0abac9f81b2d0a7f81f293360adf01ff53775e5067d46875a93b05d6e10e81072f4296207a8d7c8021904c15f24e747875a843a04013d784f81fa40aaad1801b89d4bbcb88adc19ff26d0a5d53881c7e0a4fc506bf01ea227b0a0b829bf071b88852ecad429391c1af043106cd002e19041862b91b0429ef0086320041a6406390013a26727943c2712ea5b94b62af0a4d40214c4c1f985319052f81aea0db8658057a029ea069817f418e04be623004d81f7c0aa8d0e01989b4b9c32b0)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x1324452dcf3700a7d4032dd481081aa407122537a0a3ac1bf700788be4c85085d4ee46c10ab36533a33b6c306dfc1f252fe53b641a041bea332004c46f86fcbb0bf82cef0a3ccdbc036d95015e653a32e0a6f429b953b941a058f32b6d968107fb8cc4cc14e190681853a91b0614ee46c15a00a7a03883218ca01068e418b34ae4ad53a841a0401b62ed08cb81a7706994b8cbcc7e41b740049c27431b60a0d41c3f26d002d01eb606d982baf07e9028a4060d8182c0a0c001b312506cd850a6f06d41f792c2827c75d93b042bf10a79da075f0bc8ce92952ad2381d81ef6181f1ed16ccae028a60a2e85d01be60a0c31b6d0e810c631080401af121075e42be4a5cb43a05fd8d9428b606f8800ff070ec1a2e54bb440a99029ea070dc99419e1073e429f000eca740428b606acb2a3a52c10a6f81b400aa1aa07dc02e4c420107ff4b831db64ec1060aa18ee46c1069d1d6a18e81075b01de80a6e55b81fb8101b2607a0e3003dc3d86946902c61076841d6f2bc07a856f12c82b670a6d029a60a5dd7908073842a3c07dfc28ad0609d7f81aa206ee47271f6d0e810a6c431cc420106dd61cea46c1068d000f31a10f224ca51e81d6b2b8332079f42c310aff02a340a8b81cfd0863108042a372385f9a63b91b04626106ddc29ae0a5c41ce185a943a041f780a2981a7b36506eca17298e81 (cond (Nat.blt j 40) 0x11c29353f2071841f4506f9436dd4a010db732804f731b90b0403600b10c2931070f429f5144580318c9010b4c001781793af5203b82b4075cc2a3a2bf06bc41cb1066e85901bb80a7e41bff002075c829f2313008945dcf981def0a20ad3ad4fe33c07c842c722bd072bc2abc06db99f820b0c1a06ed81b7a4419b81200a7c43881b721627c2a2e008902abf3eb0ac077b8ceced4473e16100da7650429f500da861041bfa57706ecc29c2a0017217333800ca7330429fb06ca41a612e209dac29ec2ad06ba82a33007fc2a2e0b4cc29d4ec1de93361e16990a810a8ac806fc0706ac028c29001fd16f0a53a54f60779ccd01ef923f0a49429e93e43be070c4b07a06d076e40318c9810c621080480b1a0acc3941ca50e00aac82ab0674ed7f96b05262076506d9e171cca814c2a260a8881beb13606aac2d81fc1f95b82aa6118c149bb7eea281ba6f94b0402cfedaf98b043c001f4166076f81c2807175db43a041ecded3b0ccc1fb93e60b2068e41d6f0a7d18a860bd7f55f40abc028e70a29c6d41b6076db43a04c0a8ac29fb068982a35a76b93b047f3b7ee9e81ba8f94b0401601ee070881c7cb86f94b042c836a19601edfb87a07b6bee2c10ed752804287b75a862a041b350e3a5c732a0429029f0067a019fb007984e01db0c75e43b041ccdbcdf0306fe489c28ed007904d81b01dae 0x1071b594aa46c10a9c432194a016ed009c01ca442733f0aa94037298410abc90d81c2d362079060ba1f29968107706d942a6d1676ed85db43a04f88026c1be072810cc3d01e3632e6a300ba86504032a1c0107b90197133d0a9a419f3060faa36d0e81a85b43b055f8ef55db2369968100f3ee3bf0b2ad1e02a6b084c03dcdb02a610a8c8906cf001b72650a238b0708cfd4c0b5dc1b220a5e4e954e14e91dcef81e2f073cc1ae606bc81e81c4406cec1b3c5e10a9802a8ee420a0fc296d53b071e45006d8c062b170acfd2c06de186e42c1005886d02a2e0a898a06cbc026106ce018a80a60eda52804ed2976d0e81008f86c01e2837e1286273640a3c8296606ae41c72073a8d84cac1c03b594a01edfba6a04013b1ad42230296338d843125004e86b02c3507ff0fecb1240a588d86b943a0402373a10b1bd1a8ec42d6a07506bd41e340aaccde0dbc1f3407de81f7407ce81bea104fceb95ec2c3307fe8dee617d0ec106b901b220a7fc2c2606cb42a32061f94e01aee0acc8eac1a70004d04d81cc2f8dd8db41f320710b1d42a670a9aca3bc07d901ffe07de01f3806fa0036ea1010709c02ea0cc15770b0bc282407ed82828f98310904321d460175a831a07e58c42410b87528042a620a863180418f106bb81ce816b0a7d82a3706dec2810ec022d17f06a0b5077dcd9029613b5526)) (cond (Nat.blt j 42) 0x10db4328042863075ac1cf5071cc036e1d0137800db844042afe842b91b0402e10cc176b432a040210c8010649dd610ca8106ffc1bb0116c02ab5a75c94b059ec1c650aee81ae407d9429371d498c4281008a08a4adc2be60afa01d670aae1bb82bf06f606ce032a18a01062a81a3f658432a058a10c68163a0b097e50c4241528310a0400b0b81f029b100eb4320403fad141008802c362b3101e403a50c810a6b403fa5141007f06ac7f4ac03a0b941df53e343e3e24be4254bd07406606e861aa50e81250e02c7b071a01fee3e307b0a5e8037194c112a1f256c12680a9e9e9c193672a631a041b710adf00528631a046bc1dbb3fc07c8c2aa6070d81db5368076e41a2e5a65be060b9ca18c6810a9fc19a7a7c652a0401f31f42a712a37c43287db65a05aa4361cca010a9fc1b336ff0aa84fd46a616e50e81009f994b1126079a0ed50bc29ac0a6991941cb243536d0aacc50a9e42a7000dca66069f2d0e81071d2a1b252c107a272070b17c0197e1215f25f1009e89e47ac29a2072b90c51841c380a1d01e6407dd81e7654dd92b01b7020db4fcc2cbf3f44ad0abd429ae0b6b02dc1b37a41b90b04484ec01ba506e881a7a136382ae40aaa02a7a00dba82041e6c22c2569969c03b6a1011702cfb0487cb43a0490087326055e9dd002740a9cc1b266f3076d01b6b06dc41aef009c82aaa (cond (Nat.blt j 43) 0x10aafc1dbb0090a8e02c690b0841ffc76cb84a0610ee42c1009cc9c8193e0a3ed2f02c32076c42b220b0e9d8060a8d4196d068a84b90b0430b1942c21521840b05b8418f30abe97d4026f270065a82c2d0b0bc1dae0abfdcd52e42a600b0e4aa41a829d4860106df81957cc2af800bf09b82a3006f0a3d92dda0b69828f407b981ee24b30b0dc2c310b0b4287e076981d7e072b8ed02afb4a41c2b250abde972e1281063a76cb4b042bfb06c942978081841bf0072981fa60635002f9066a5c281fa506fbc1c6607aa697210a810a6e321364ec10099cbd89a1407b802c270a1e01a428f04b1075e02af5340372a0411210b0901da50abd9cb01ca7075fc2c200669428bb0a8a41b2906fc82b3806fee9db652c10ac9d7a8196000eda74042b2c76db84a05500b84370610ee46c176a842a05d6a10a810b19c1c3306f920c6e42c107de41b7a06da0ef81d795e10af901f3962a831a042960ca8d93b04023b23c2ea201eb40afe42bfb075e82aeb7210a1b01c7c0b08dca42bf1065e828b00a7f81b6b5418be16ea108641a84b93b04e079f94069c41c2d0b0e59b955d0c6e42c100b9832a10a01075ac80abeb1b6e128100b8d60a2f51f81973082d694f643c43d066064e82d280aff82bf40c1c286a50a1dc1cf70aaf81c751461c9064bcd5b9008d0b8950a2f11f419720b68120b6dc2bf3 0x1069f82a2ba42b91b0717690a81c5d742a0420b6dc2bb3071b06018a76d93b045f90882ba1da4e93b05d690ca8100e50e8b2bfb5e813a0d74e93b0402cae89982c790b285e9c2b771350b1cc1c650ac986060782b7fa6b832a0402c93653660b8ec2c7707398ca029e40aad02dbf07fc829ee4ab37c0af006310004df0de97bc2ba8752a91b05be42b77008182e360064212042e370b1cc1ce23240aa902dbb2ed0a0d92a4b802ab60753780add4de69dae0ec10ae900082cec008069f001c2b2c0060acb40142b350040acf800c2b610020b2d00082c691428ba073a802353372a9702af546e4e807c8429c3c82b230abfd2c10c420ace01ae906b801c600acc9acdad139d0801cf5008d4cd8aa0a9db0ac890c01f200a64b00abf82af63fb06fa4ffc2dc1cf40b600a98a9c2db007795db02b36008c8a94a9990abc836e0ca014bb0b1b82c640b0f82c3a065c01dbd0a4b41ced3eb2210acc9300b843104292a4e93c206f076d82b6700a8ca881de10acc828f706a076ec2a65581fe34028250c19a107afc2aebb84f93b041de6166102b69002a7150ae93a828b10a98c1fe1072bddb2a12810b3c9a0ad9c4e830aca41d95481b2807af9db6cca810ab9c1de3008a910aba828f24ff070a4329886011196a4ca8165a832a0429e97c00a8f0d07ee828ee0acfc3b699601a6b932a069b6cca81))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x41b0bf02cbb076078e8292e0679c2cb30b3f42d64069c82924241df006e83a53f8ec106e841ba006e882d2207cdc1a7b142967070d828350c1caf0aef01cfe07ce41c7f0acf4287d069cc2a188601001b81ba100a762404287a06aa41ab107fc01ab000bdc19cbd81a81a01b419e20b2b84077ac1b7b0b2d82929069b41b7d0b3f81a770b3e01b7e0b2f9f902bb4074ec036e9901078c01b7b081f360a0c01a2e06ee8b069c802f506806f0b2902ca0070c01ca90748c1feb0b1e019f767400bcc190bd019c2cb30a4981a6a0b2ec292e7e10aec41d38066fc2cf5185072c0206de01b7a06de41b7b0b3ec1f34069d02ca30b1fc1fea072a1fec1d220b1dc1e2e067d99cc00660640690b2b02cb20b2f14e81de3074871d7652c1071f460b1f43fb29a0168600bbc18018c184198036e19c10b2b829210699419ba3e00db6528047841a6a0c282806dd02a22076f970b843280402eb7018cbb02cab0b4d028f40a3f81a620b7cc2cb37b9066dc2ced2f81c1b7307ca01f2a00a8750041a660aeb01a68071fc2bbc06dcc306a90286d0abb41b703afca7e94b0402e8781f25066d02ca8335c5d932a07175d8a8107f841cfb0ac9c1b6d0b3b002e52e66573746cbc82ca70b2942cad7b30ae8c28f8074ab176e92810b7b019b00b1f82e68564560078cc1b69078c41cf3071c01db533527a301a23 (cond (Nat.blt j 46) 0x16fb06bbc00ae33b0ad33c0bae97f94d429a6076f01c7c4f0071f41c77066f42beb073cd7e81b7c06dcc00ad0b14c2b0b33b0b20ae3e92f0142cea5340a6941cf50feca78042eb85fc076e81c7a5fe0b3942d2d0bad82af40aed02af26be074b41e28078a81861067a9c079d0ab4b801c632ae066f329ba52c106dc01f2907c9c2be8073bc1c3c07bdc19bc078f41e330678419e24f406badca14c681002a42a0cd8d3ccdc2b82a82eb50b3914c029a1076d418670b3981cf1070bc1db76720b3882cae53d061a81cbe0a5d509ca9c1f610af99be02aef7fc479c7da86a076a3a52c10043e22c1c4018cc802a50d810040b0e8010cc002e50d810063bb07ee0014eec1fa50044fb0034f90020bbb0007c3290b3a028ce082cb40719019b907994032707d07932807f07b07c3b60b39c2cef7f50af94293a075b01e60341bea0afe41cbc00dba72051a42be846d0b3a3176e1281067c42cbb0b3bc60a9e02a74074f1514cc83ec3b402e10d41c6da84a043941f740f506ae94df6a3a4ec10adb403210750730b3ac19ed082a70074e110b3841f02a6406b070c419fc6a600c80c841d01c82ce0078e4646707b067b02cea07cfc1f61070c020a2842b2141a94cb419fb06a00bfc1cceb8c801bc50b2fc2ce77ed067ac2ce927f3e3c7db85a04e2a585b942a07653f8ec1072841f290acfc02fb 0x1ca8d95b055e0407f8c02e14d4108b882c330b1953881ba25230b0dc2ab444ba82dba079881c351c1ce0070d95d01c390b3ecc0a9f81aae0abd12c5680d36e0140e4577631073073d42db90aacc1c3406aa400680e10664cff818e40aca97a01d270b2c42b280afa8408b801b26576073d02ab2073d5100191f36f4819c1943983903800210c8412802a10d0106ef418e10ac9d7941d240b2b82b25078ed08c2abb0af9c2c604bd06df53f82c320b0b95d0807484b0b0f81e3d4bc47d2bba6b843a069ae10a810b3d0036e95010a6210804036dd4010aa981ae5075f02881b2152a631a04d8c2a7306a8c00b96cfd1c0b70b2bc2cab0748019f6360078d8d841cb406fd4cc41bb80ae88075b702d8fcc2f02e818b90abfd6f41cfc0b2982aad0abf56ec2bbf076e4406bf81ce91260b09830b2b801d90901073f81d37073f4add2b0ec01c2700d8c2d01e7b073dc1c250b0d006853f060d882cc18b60abf16e81cf90b28c18a10abe96e01db6079f81ce70d5a0ac82c23081e7a073d81c240b0cc00b20b2a81d38073ec1c39002cc1a784310708c2de1078d02da600eb86405ccc00b058e502bc2d42c42ebc0b3b54dd8817d829a8076f81cf8062bc1bed2030abe02bb80abd8406d078b002a1d141062c53b819bd073d019aa071982ce05c2c7e071e01ce847f0a8f419ad072f41e370ade419e6)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x10fa2418fd081d600b3a803360fd0ff3a80f921007e802c7b622068bd6b46e05081d20241ae40a1e02bfa0aca01b61074b19859a01a764e60aef81aec00e9d0d01f43dccd43e83f8f0b1e98841a2e5ac1b71002a1914153a4f60b5c42d290b2842c6700a8712041cfa0a0a41da82f55ab0a706af41a6a0a68c1bab06aa41ea70699c00fb0b7b01c3e00db852040083d01e22003c0cbc1e53d41efb0acbc03a032e0f50f1201cf807de01abc0a1c02b20077e82069b81b250aed82af806b90037f32d0f00ef1c1f77073dc1abb0abfc286f1549d4cd6b432720718f6ffa5a8106995be01b27001cccacdf43b90ac1c95e56ac507dd41cf506ae42afd0b8a0286d0b1c13b41bad063c55fc03f29501069c81c300b495bd8de01ae00b3941bee074d8ddcdd800700f00f237a37b3290ec4290b1b97d41a225a00d48d4bc1f734eb06ead7c57893c5c85d943a041a685a0070d16a18cd2d41f74077d02c3b075c01cf257c06ad81a700afb02d2306cccdd956818b9001c509c3a41c01bc3c03a83b94a82c3e063b42b330afcd0bc2b315f25f15ea1c1d3057e0b2e8a07fa4824ba42c3a181b322b163262dc5db83a0717610e81079bc2dbf06bb41e67ed84219041c390ab88b901ce4312d4f382af806bcc2ab406ac82c35dba4ec1001a50881b1706a0e90e50afb82b2c063a02b2e5ec074ac2cb55ed 0x54d9a9c28fa00c7535042ca27f73fc07ed57a001354710a70bc1373e40644720882210b2a41d690bbb42d2d075f82d25075ec2b3c071cc1fa4074f02b7c07ae12d42d3b5ea075ac1fee0a4072cdfd81fb2011c018818c2984d84e91c472200b2a01d680b4882d240b2f82ca40a19c4b81d236fe07fb57a41d20c7da65a052cc1cfe078d01e360bc0e4524368da8e96b059fc36a0ca010803bf3be0b7082b77074801bff0b1b8007ac93e81f7c07eb02c6d012744b91a9c0ad344c04d0ef02d51ac4c82cfe075d02ee60b48880c2cb80b1f82861073f420b0dc2b7506dd81d61241eab07abd9f418e44f743143000eecef0da13dc1cfd67c0b1ac1d6006ff02c2806fcc03bb12c6cda41fe3158081d331eb06bdd9dc2c2d066d003c4ac2c91a0ee84bda644c440b8881c7b00db872042ee20b4881a6b0b3e81d701028b50b0cc2b710abcc1b72074f4562f67266f875b92b050b01ca74fd42b078e81cf8068bc1fa64f400c1285cedd60af391944b04b82ee00b4801a69075c42cf8075b802190981142b2c073841d2e073d99d82c300adb81fe006dbc21884201d87e94b041ca342800da871041fa14264f54ef0048d23601270baec2cfb075b01fba06bb81c610b0902b320aca81b6b078b01b3766b0040a100ba7410401c1fcd90018500a87410401028d0e610aa46c100907f06f80007f) (cond (Nat.blt j 50) 0x10b5b5207d982cb7012d43a81dac0bbd8400ba76704017617b0f92f62f806e8522940bbf02cea0804240c1ffc075f02001d85d028d63b106cfc1cb20a3cc1b674e80b0e400fa07a075173601d03d85c85d52c10885dc5e5c0aef028fe0b1f12e02bba7a64e7076b42b3c06eec1ef20b3cdaec3829dae4ac1c5db43a07176d8e810b5901df2dbfe94a04287206ab91c82b6a52607ce91c769ba4ec1074b01a747e5005c85ccfec3d01d05b43b05c4ff150e916f4aa2ed2ef06de090db6508042e760b2f02ceaa7db65a054d4036dd94153b0aecc2c730aec54cc395df41bb207b9d1b3176a0a81082cb50b29c18e50a0b82d3d077ac18ff46c00fdd14a5062f2a0ae46c10749596084281002dca4a13f316b0730ec06c0e23f4382b362310b2e429e8082cb50ee13f52f53672f0aeb0380d84adc2ca3062e404a00b64a12439c1ccfcc58c1941ac5903ac5a0b3a116a2300b2e01825060cc2b310acd69d6d0ec10b216c076982c01d210b8e81ee2db8fe4b04036e15c17740a7e02ba806cd41fea06db40361d4010020ad98006c37a37b47a16406d0600d1ecfb5f0bbfc1d2d6ae06ca828710a2ec2f3952d0adb428730b3a14c82cec3e85fb7ff070fddd02c2307bbc019e33e00506300a86410400c3802b31002662004e019c2a91d11d41982ef00b4a01d7e2c8902cac101c770749c0321cc81 0x400c20b0387247a520a94245c1ba8003581df00031e406ce400c1906071ec01079471740060601e406ea401c7843a1fd00201851bc9fc020400eda87040219c80207896b402d9075e402c717f00a66d00a2003aa190100a13d3044641bc57f00b0c182500a0b490028900dba74040241e9180192500843f07806b98021300eba6104019200dba61040150e8c076c80142079f40142ce70050b4d8019400606907eb40190cc1a01d750054334fb0045e60030a0a400c4a02bbe0031270af9c01018c5f819ad00306207c840082ead005f90ac3b92e448c26316eb4fc5b3076c02ca5076bc04b8745f45fc2886844890a43e85ec3ec3b50a860bbed6c81daf65b932a042aa90af8c2ca30af842b777ad06f881ef70dfa958d5ad1f03d5208cc0193006cb91f41dfc0109c2dff))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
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
