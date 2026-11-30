import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,true)],[(1725,true)],[(1690,false),(873,false)],[(1690,false)],[(292,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003e0036a58c1003d8036a5841003d0032a58c1003c8032a5841003c002ea5941003b802ea58c100b00da86504024032a194101b00d9861040640326184101700b98610405438802a61841002ec036dd94100700da765040440365d94100f00b9761040342e002a5d841003e40361d941003dc0361d8c1003d40361d841003cc0321d941003c41cc0261d941003bc1c40261d8c1002bc0361d501002b40321d501002ac0321d481002a402a1d5010029c02a1d481002a8294021d9401001d803b6d14100400a9846040000003f0402a6110101c0098747040680261d141001b8036d9181001c402a591c1001bc02a59141001b402a590c1001c0021d5181001b8021d5101001b0021d5081001bc01d95101001b401d9508101900edb33040100261cd4100000007c100987330406802a58d4101800a9633040079008763504007700876330405c021d4d8101500875340406001d94d810160076532040000007f0403b6c9410000002bc100db6240401002a5894100000033c100a96230400620087623040000009f04021d49010040076522040000002f0401d9448101d00742120406c01d0840101900642140405c0190848101500642100404c0150850101100542120403c0150840100d00432160402c010c84c10090043211040000000f04021d80c1004004210404000000df0401084081 0x10a875480401200cb654804012b0edc8380401b60da98380401b40ca983804022f0e8753804022d0d8753804022b0c875380402290a875380400f00cb65380401a80a984380400ec0cb6438040221087543804022407654380401fd0c875280400e40cb63280401f908753280401fc07653280400eb0edc5180401760a985180401f10c875180401ef0a875180400b60cb64180401eb08754180400b20cb63180401e708753180400ae0cb62180401e3087521804013d08652180401e407652180402200db42180401fe0cb42180401fc0c942180401fa0a942180401f80c842180401f60c742180401f40a742180401f209742180401f008742180401ee09642180401ec08642180401ea07642180401e80d542180401e60c542180401e40a542180401e208542180401e007542180401be06542180401790c8750804006d0edc408040175087540804017308753080401710875208040174076520804016d08751080401ae0c421080401ac0a421080401aa09421080401a808421080401a607421080401a406421080401a205421080404c03fb7101004b803fb6d41003240098004a8d00edcb40402c03b7290100600edb90040100372e4c100000023c100dba95040000004f0403b72101002b0036a6101002a8032a61010039402e61d410038c02a61c41003dc0372d8c1003e803aa5941) (cond (Nat.blt j 3) 0x1ba652190400b6ba932190400b2ba632190403640b2fba96090402b70b0ba976090403a3325b987609040336fedb50904033c0aaba96509040332fedb409040330fedb3090403360a4ba963090403772f998763090400a0ba94309040328fedb20904032e07cba9620904007aba95209040078ba94209040074ba64209040074ba93209040070ba632090402fafedb10904032006eba9610904006aba65109040068ba631090402f2edb21090401e7dcb2109040064ba92109040060ba621090402f2a962109040263986210904033187621090401e70fedca80401e50fedc880401e30edca880401e10edc98804026c0fea98804026a0fda9880402680eda988040081a40186ac032e19410051fc0041a800cb765040147d40107f80106b400c79800879c023b3032ea6201006b03b729e01006a83fb71601006a03b729601006983b72160100000017c10cba8580401730cb985804022c0da985804022a0ca985804017b0edc75804016b0cb97580402a10ed875804027f0ec875804027d0dc875804027b0cb87580402790ea87580402770da87580402750ca87580401690edc6580401ed0ed86580401650fedc480401630edca480401610edc8480401ec0da98480401ea0ca984804013b0edc7480401390edc6480401e40a9854804023f0e8754804023d0d8754804023b0c87548040239 0x11e2a63b20b040474feda9690403bbfeda7690403e5fea97690403e3eda97690403e11bafba97690403bf1b8eba97690404abfed87690404a942bfb987690404641b2fba9659040462eda96490404601aefba96490403b31acba9764904047fdc8764904047dba8764904047b3fdb9876490401a4ba975490401a1feb96390404321a0fba96390403a5eb976390403a317cba9763904046fba8763904046d3efb987639040420fedb539040174ba97539040424172ba965390403fafedb43904016eba974390403fe16cba9643904043f3e198764390403faeda96290403f8eca96290403f6164fba96290403f4162eba9629040367160ba97629040433ba876290404313b3b9876290403e4fedb529040138ba975290403e8136ba965290403befedb429040132ba974290403e2130ba964290404233a5987642904012cba954290403b4fedb329040128ba9732904037db9873290403b6124ba963290403f73799876329040120ba953290400feba9432904037398743290400f8ba643290402ff0f8ba976190403a0fedb5190400f4ba9751904037cfedb4190400f0eba94190403a00eeba964190403e13639876419040374fedb31904037a0e8ba963190403bb33d987631904036efedb2190400e2ba97219040337b9872190403700beba962190403b133398762190400baba952190400b6)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x402f8a97b43b0405a82f6a96b43b04056b874963b0405e7569876943b040567879643a0405a0a96db2b0404bda86db2b0405bf876db2b04047284db92a04057387db62a04057185db62a04056f75db62a04056dc4db62a04056b84db62a04056974db62a04056754db62a04056aa96cb2b0405ab876cb2b0402a9874b92b0405642b2a96b72b0402b0a97b62b0402aea95b62b0402aca94b62b0402aaa93b62b04053a2a8a96b52b0402a6a94b52b0402a4a93b52b0405342a2a96b42b0402a0a95b42b04027ea93b42b04027aa63b42b04027aa97b32b0404ef987b32b040528276a96b32b040274a95b32b040272a94b32b04026ea64b32b04026387b432a040561876a92b0404e1874962b04046d864962b0404bd873962b0405394bb876932b0404b9879632a0404fc547652a0404fa437652a04023ca92b51b0404ec23aa96b41b040238a94b31b040236a92b31b040234a97b21b0404e4232a96b21b040230a95b21b04022ea94b21b04022aa64b21b04022aa93b21b040226a63b21b040226a92b21b0404fe64b421a0404fc93b421a040477874921b040425769621a0404f6859421a0404f4759421a0404f2739421a0404f0539421a0404e9768431a0404ec547421a0404ea537421a0404e8327421a04047e1eca96b30b04047c1eaa96b20b0404bd1bd876b20b0401e6a93b20b040 0x15b872087edc6a0406b66bbca9db6b0406b45f8ca8db6b0406b2620ca7db6b0406b062a4f25f6dac101ab98a2a5f6dac101ab1bd321f6dac101aa9bcaa1f6dac101aa1bc19ca61f6dac101aaf2a769ac101bb321f69ac1015d57f2a5f2dac1015cdba2a1f2dac10023be015c1b9599e61f2dac100fbaea7d96c1019faa5b6d6c100f8b236dd681019ff2361d681019cf276d9681019c6a76d968101586a32e568101582a32d968100efaa5ed96c101ac61db6d2c101593176e528101997276d92810198ea76d928101987236d9281018ff1f6d9281018f69f6d9281018ee5f6d9281018e61f6d9281018df176d9281018d6176d9281018cdd76d9281018daa5b2d2c1015cea1b2d2c101482a32d9281013fa1f2d9281013f2972d9281013ea172d9281013e1d72d928100ddaa5ed92c100dd2a56d92c101892a5becec100dc2ea7d8ec101882a5b6cec1014f6a1b6cec1015969db6cec1018f61db6cec1018ee1db64ec100d861b6e8e81013b2176e4e8100ce2176dce81017af276d8e81017a71f6d8e810179e5f6d8e81017961f6d8e810178e576d8e8101786176d8e81016fdd76d8e81016f7136d8e81012ba1f2d8e81012b1d72d8e81012aa932d8e81012a2132d8e8101299532d8e8100c92a5ed8ec1015e661ed8ec100c82a52d8ec100bfaa5ed4ec1016b8bf2a5ad4ec100beaa52d4ec1) (cond (Nat.blt j 7) 0x1043210807ad8c8641012802c4907637a4ea0d8c81b615258ac13fb002d51f82bc707432c5e8078320352982acea0cf0de0f813a12802e5591b881dc01d88401537621a04325c86010c85318048e9e06006106806906a3b0854963b0404b04af06c4a24780a94e247a0b352e53e56c6bc4b539200eb9650403ae9941dafeb6a043fae62010feb9780403fae901326b975309065d6ccac1b97542906e5d50e414765b8418816f1980de12c5da64a04eb6993acec171a011ac1f939d1b42994852a03ed6e41890a4f9cd8d7367a87b64b04a0c87418052417620a04047f4690a25672a74670784b107a4e34fd52d5bf6ab00b96470402e508c100b64270574223e033c40d80bd945d88281537620a0551d886815ab0c85108043214c201369859641a0616590e81eb6410907ad90ca41b64eb3b05d65042810c5410804200280eccb43706a4b3474c5da94a04e807f89883faea2013312f5076210807acc84241425076321804150c8601c96db2b04d9953258e81013914b85197807010b41812a41a83fb6a20142e0674e252c751a4ad8aa8bf935720ca975805d5258ac1759621a056ed5dfad8842410b800b6425040679edfa98a04043ceb9fb6b0406edda9fb6b04062aea8fb6b040632ea7fb6b04063ca97fb6b0406e5da9eb6b0406e3ca9eb6b040636d97eb6b040634a97eb6b040 0x14ff13038321502010770782c1ec2f93e03d43d12a0ef01e551d8c28116d8c84241321760b048c4325cca01004e01993ec4d16bc957b547321a04310c8601429221c4d973a07fad8c241120013d049d5c13d84bd6a8494fb8b883a93a9d52486c1004c53d04b5799f90f3fc41f0e64f212353c12556e5a85b85f266a0fed988054b81ce1524cac17b84ae4e6854921b050feb6429043e4a0b9c54db2b071765d2814be3f42f80e20ca971804025d04410b224a0a2643b21b06ea1d0a41759431a054a908ce00543240404e71205b97b7006542104fb801d508415795a95e34e30f40ac382e5d6590681759643a0431097733f74a72c04e20fb5765a64e00f14fd5e45ae1700a92c2d9d4e486c10877713f54a524000c543404f0c53108050c5882c101d5258ec1854a93b04fb91f9058c8281003b4ec0ef81bc325d0601003ad2d03953f92d83bd5a96a1be13c5d0aa43e3ae3723360630a04bc0e1305e0590325d0e0162138fa49521760b0432148601101c50dd88681243150c6015c00bf4f80e14a80a742a16d8ac10ca85480404ad0e65614ab0bc50284da53a0313b5f918cb5a4b30b83a54f56ef52d63107842734520a00c432404a1b4012a42e9207f32b612c42d8cdd7ccd9ce8d2ac3915bdda54fdbb428ca5fb0c854180432150e01547632a0419801950c41543762b041f402d90d41))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x71dbad2c17dad91d801aa13f5a80616b91361fb0b856b17c5b556d1a663166b7af07b4a73c585194fe5ad51d41f85d82811cced43c84bc3529704a61650c68112b006a035a67dadc7e55a45e96ccd13f3f76b347356b1a47ad62f0790b607c17407e4713b30f012d1c1872669859621a0481293cb251e801a65671782c4f42d1691d6b51f73f56b107a17456f6fb5691a27ad0fec758041d85c41ed1b9a916c11c1ea98b0ec03b44a929b1fa9928100fea6506d90c824113712e47f061b1bd598d4f7f9884241853962b048c5d973a048472d94e62b0545cc828137c0ff005f04c55e936ab12847906199bbc2a94fc5e188d8f41b4df4bac7135753962b0402d884c10c5321804ec5d943a07653acac1005d94e45c97f4d6e912b5746a512263737700a9425054b01e13e0183f47227e12546c759631a041bc289ab4194607543f316420a05d64c4281078c5d963a07176a4e8118d845005bd5b4667e1e06e207d06000964330419f17659281feb21090765bacac1003fd4b45997c5fad7fdff54ac4f15d44f969da8ddbd5a01a10d4d20e0ad7129c3e14d8842814264240ec56d1200ee436210a05d650c2810c3150c2010620f2463026150ca4106e0a44a90058d69866aa27e07152613f5ba7ad5241355151c84281546210a051fbfad886410f812c0f7c4d972a051e0013652113a5b5763 0x432a5d20112f7636ed67d22266d2f97e132a4e811b7c96db5b056854ee12594e813f42e13298e8100dca610525ee14d238a95db3b0594ec82c1009753105cf40549631a05524c4281631b20b0404303ec549630a040194c0c1749631a0432a55201734087410804025d4cc1415320a053b40407a54b95c0187c4ac1eb0fd5be17bfeda629045c599c325d52011f3476636061b21325ce81087320805380056b7a300dc96105eb0037299811ec625185e938713658e8184c963a05c8d8bc031500811e363e0f0547620a045f5284010da92d91f11989e3b7eea2815f500273a0078978169568c2cc6f86d1beda8d9a57b418631770f00797356f56f123316e1c01d50c410fe12ac54db3b051bffad90e414b6060ac6ac2d51b05d8f802fcda3facc824100db325043a15c0598ea801bc1b41715ba0736eb16857d1ae5e757f1b87e1062803b5324adc18a422d72f0ea67d0ad16d05431080428491c46e206f0af4069ffacc42411690b037d363009741304ee8187317012033a005b56d81bdb9c5915e46a978d5ec6d1ef4187c0e93c5533679061b519c025909c1516430a04ed44e001b55761a75e05781b17ba06c061e4399ca05a96cdb90584c859432a04abc1ea1658ca811f400b943506e4c8424136800b9433042f9c95edcc0a152f3350c7620807facc864100eb4350765bacec1) (cond (Nat.blt j 11) 0x42a14c60136e0ae018941e15f5bc48f41fc6bc9d9be400e406657c3ac53c624348d80261514100743230402610cc157f24183d060ec3258c6010ba06191ba1af89f450e7197f830be6b23b2873db2b0554c053cba873290534400bc5345ba06498b1af47253a5b40ba3ae6ae019d42ec51d4cd7ed00a33ea1ed8ec133e0b86ac019cca902e49e89c802150c813f25605f800b962504037258c12290655f45ae06600b92030402e484c16a6843920b0610e486c10db4308042950c2010b7209e58d898e172a528167226c11cc4325cc6010c8731805584cc48941d43ec0317620a05cc6482c152606500989a9c2a1d060123d6692e8a5c974a0402d90dc107206e002949c14f4fad4dc29c7e40372554100dc96504032595c100c9542040319508110007f3e55311f00863218041ecbb99e8026807d0098547056f14d0f1a61f03641ef7625ba5740c025d50016b54e9264558848b8023333054c973a0458d9a51102150420138596a325d6811ef5fd22a008bd5325c6816d952c86c13fc707b0d227257e89c0023423e07322c3b95255b3069fed96290403b661010ed984805988b921d36cec11e07355270063203045e1f21fa0884dc87859d17d17916b0c829325ce81236060dda9c2a1502010a85418044d551d8c68163a4a5cec86c1547310a04023206737b4e93ad4f9062cc6fc32a5ce01 0x42d802d480c10b7061bd7c4813326b3733a776172e6f13a93ad3222fe0874318042150c6010be0bc4212e11254cf0ca75480507f43f2a75b63b043b5d5201edfba7a0402fd009631205fb5f0076310042d4f6e82f50ca94080432a4c601536009430104a0609421d0c20100c87440401d0c8412f95f06ff2b40f80ae749653a04182f0854308054c5882c10054321065d50ca417e3060d5efc3ec3f17cc490000987410553802fd370063f9ee002a1d101643b20b0505f24402ea6e12fc1316710b30e45e946b5b94775e306571a221074320804196e064fc02e1cd41064d0193264025d504112f00984310402e10c41c95db4b072536cec15e800c96400402a5d141404bc31d0c6013199610ec82c121bd0cc02843ba1658c68114ae1aacbbaa17192c17a80a851080545d0c281009e61f2a528116e7a2000325d4013ae75ca94a04394ac05ada8de84b9802e73ea26fc7da94a05d7258e816e80018b96a90f9060d4021d0c8100b87450418f000874300419340785ae00986330402190c015f2064f818e10ec86c166b5eb0608c14c8420116c00dcb230431d0c201753cb2b071d36cac16bc00ae03b4ab98b41bc28169569d7aced5ecca1f70690be2418672a0601ac9819cc1f18acad81f418b77377270ed85480428428818f70a3145b550d886c10a4310804310c4201077012f14c5d82c1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x107019bdd7b4af07a4af4506e22632d0ca85180436150601a85b64b0403a06276f37b3064cd3ccaf4bbcaf8c6ff1f62f13cce51fc9bc9c001e67b27ee3a37fe061a018a40ca972804cf4680cf8cfc18b300854200419c51e26ee6201f32ae336321960b07d8c842410ca9328050b403a11e05e6170064b1ef9eb188aa1ed8ac10d8721805c86582c1217630a07fb6582416f354d963a047a4cb002d8c9419732109043fc321cca0101dc06d96f1fb0ccc433d14cb81924975b64b04076e1b45ba7ea3317a07e033012f1803ee594133aedfb98a04ca81920985b32b04b98c8c8e3ecc842411bf3fa012fb6410906125886810c841080401ab7a95bf061dd8dcda019737797e17f137f73133e7777b7843962b04aa432a10e012a52ad062f460c87438053e8b841868574c7d964a04ac3b67edac12ecfb64329040008743305d0e58ac1c8d874a0436a5d201060f8c327a84b62b049cbed88424100193f17d0097623051b97e97d1db85e800054323042066949e42c19e803327b116c47f1e026c6770018b4363331178065d5ae04ac210c82017e562f5ef0678c8fc2a10c6010c84318054f4a6b30a54632e8479723c8da94a0418f00b500ca97604595da5cda172992816e407347885c963a049209c0214c82014ee257d832594e015dfeee9d4ca4175da63a04920072632516c6ac2344a05e4 0x58fd2061bc19b342c6a300ba975041aed2c686e9d0ca410bd6f54a91b43c74a306090ffb2369d281063f840c2dc19c2e002a1094100fdd9b8192a6ea34182a6ba77e73c12e1b43310c03f623d66d064a5ba4c060a58fdae419ad07123b77d73b12d1a0330084310804023b3f406b99adcf22e33a00c97540432550e016790076430042d128063f37e600feda5058d4325d4e0114cc836150e012f63aa568100fb0032a5cc17fe3ed6ae06598e8420c8420172f33532d0f8c8da95a050dc84281061b5ca60f25ca8100f99995ac50ac1a32064bc18f3fb6520905ad96a8bf003e463b063ddadda9c2e5fdd9cc0325d4811fd00ca75604ca032950e010c02150d0136d4690a300efc899a899b87e4c958a03b614e01151ad0e4bd418f90bd2f80a8a54b62b0549bb7ee96810ed54380403ba06ab0021d4c41087321805acc5c98bc18eb67b37b07bfb642090428401d90c813242ed085310805a98c5d08281007e9ed43b610e013b47a76757e5060ec18b70608429403210d0100a8421053d4ed3fb690a41079066f0183e231439621a04bf20e5886810ed85180432a50e012fb0c831080617690e8100ba94506e90c42410019af3ae1ed064e5faceb1fd4ea819b57bb3f7062b54fc1981c85f403b6a1013695f25e6081881ac7a81b57b80066b47ad7c419af7b7064ddfccea018230618419b1) (cond (Nat.blt j 15) 0x17a67646e6066901ae16ec6e830ad90c01b3f062a8a065a12e1d650ca817232e9001a7846f2b64a10097643042590ca01742590c20157f742dc1b3e0700e20b53a342b26e3755419b3064fc19e7066fd7a5cd49c5ce594a81690ac19243b0435210a0418fdfb65219040061a4abc19fb062b41b3a06ac01aae77d73b6bd76d06cc0197b579064f41ab86e342000b962704019504c12ab06cd018af061fc193d069a52b53fed7649041a7c77673462e00b9421057ad79d7959b419c32a54601066c0192c0ed7518059bc02594401516420a05ae41933fed42090418692ed53013a085321807ed8c8241feda64906172a4e81519320a04182fa93d42b04027f46a0659c828d855ac93fb0a20ae065fc192b12244025d08c15b472023c749652a04019484c1064b0025d48c10d4e58868149641ef073c18ec3f3011909e4196131c8402590c810a707b0c964380558c2590c60106b89ed8fa4019480c176d62310c2d0c5482c113c2418e806383ed950a41009c89ec395888980d0da6438041a763498c592a576d2c17fe010e89bc193700b642305bd81c41934069cc58401d508c1637163315420a0421cc4201739641a05ce5886810bc3bc005410205d80325442015f55f3539410a0432a54e0100ff53674601830064c0f6f008cd1bb92a819740e00643aa01ff898cff1729afc8d8d88b3fe7f1 (cond (Nat.blt j 16) 0x419300a87438041a7f56d06ad5bbd5ac021d904106aa8b843b66160147726c0a85308054dd90681537410a0468402e44a676d4a5001a6832c4f706c801afe29ef9a5db2a706f801a60068e90b61250ca81008432407ed8c864100b321305c00a943506a132cec1849632a05ff418f1060ac19237f90671a93b84742ae0608e13258a81064b1384193c2bb47d76447c0018bd4bc4ee32346066d669066f480a606df0412606e8819eb601b325b6d2c14b576e062a19c13ac2a1c8601012e59a819ba1428c61c8112cc18a64e906ba819a40a872080545d082816621fc06399af804b6667066dc0325d101009420404025d00c1007420004325c820107b066f81afd6e206dfc19a80097521058e51bde6b9067f40068c8bd81ab84e14af06ba803ed914100b432005e9802d0c88143200dcb330403ed0d411741625118c250c8601074321804190c8601a94cb3b056bdcfc18b97332211720c9621804aa8e2ab0963218056ccfd40194c9c106f0caf51890b1ce09ccee04f401d9048100197876c0ca904edd25886812b50018a02e64b1065d81b0197a76c4233d1b64fb3b04f9458419ad0e8063c402590481096410804325906013a30ca94180401084001067987772131c96db3b04210c8601430759632a04e9c9f1a0659512ad00b654407ed94ca4101891889465082814002b80689018b6 0x10d9e53e99d51e8036a5c811ff3958c19419694ad2361ab015995c0e954f819f75e9065cd6ec19f5063956a41a91b4cd419775b53c4ec1bc1bef063f41be9061f7fb48424100dc213071cf486c100c973604324c42017321d4cc19a6065841926a43c21b056fd5ec02950d810a8543804294c42015b0853921b045dc056553b32a065b16a819ea062e95f9f4623363354f20615a81f300ed974054d98064f10f43e05f8006ce94e558cde01be2063c090622680bb063067a018b857c2fa751808327328065a96a0021d0d8112d1340e3060bdaadfe401d95001069b819b25819b023f4e933453f0bc062d0186e063f002594c0152813133042d721739651a04025d4441651b20b041a78014f0206eec18e96a52bc19101ad8186e00632130478002d8c88100fb63504053736c06b901aee065a01ae200dca96041afb00dca730436590e01c9d964a04acd27e00619818a82ea238060802ac49479036a5ce011e80da975804d2d0b8a1bf523064a47d85ad0a89f0329d4e01066ddd7659281a75b64b043b5d4e011fe00197d0c965480403ed95417e5fb521090419f000cf55b51d8192f33b0060c9431804481fe4790011d0e486c10097431043f5fd878404f833706484706ab4b980063c11cc6c824ff062f13a41fc2840069c4cd53d86c41be02b77ef0fe66f7bd00dcb43041afe065f81932))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x14e5389b838cae00210c841009742704187d5b05bc068c419fb065e56995ae0f2a4a812818ea6e4561063c15ac3bc1a64543962b04584ef818f30fb84c952a041c6106bc979821c84201009721305db818b43ac1721e3063c994ac42c1c9da65a041938edafb6b06a4b6c6c1065e005a23e906bdcbc8361d0e017ee1f06bc071f0ed92e0fc4cd5dd8b0019a15a00649c018840017700c96108041af30bc071c000c840811a932e3316ee00b72130418e1532060fc79c2ac6d51f43b25d20137e0a8430807fb258a41060d97f03fb2a201002b0a8569d0e4842810658c7b15c00065d819753bc4745343776f606191022a3c1aa8061a1bc0183e070981934062e81bf81e11724a017306af01a2407b579065fc82f2543921b04480ea002e995c1141ec18605aa069b81968ba52109041f25b694a81edafb5b0405a13b66ea060e14a4dd018f4062b818dd881941901abc01680ed4dc54b5bbc183d0689c0150c0812a74642aa1149c18f2062b1906c82c1943b20b045ac7845b1d81cf85b45b803b113b85c964a051a81aa4062a1d536cac100eb9f916b87f419a000eb41ae90659db9c183507a0c02e591410f55e4001ae63ab56c57670cb4186307506fd41923062a418eb27b0ee16807600cb6420419fa5ae066e81bd1c9a33900d962304ce4037189c1065e96e1100b654504af419f95bd 0x41a2f06ddd59cfb01a6f06fac037218411c1b60069e90d57fc1a6a06c3ff84ca92a05bd419677e70097321061324ca81064c46844ec1967137c9da63a041d019ec075066a81850cd524c8281071ed0a90b0ffc0067dd7d50f01ba8068a15814cc01d50d415b412f068ad6cc193100ba9770418fe060f17d54dee9d50a41532761b0419e6065801834184c1bb1bc1d52d8ec1068fd3818a6e9cc86411e1769ce81a85b63b04da50c80433060bfb63edac10683673f385da63a04fc43214ca01068e32369d681001bf05e75f942e481b3806cf01b3e06d881ba800dca9105781cc4de01827068cc19ee067a819b32b2a4c972a069532cac1a74cb2b057ccdec3b69d20106fcc1a635285a252a00a43240419f86ba3bcb97321904452b3bc4a7185063e41bfe974db3b045a04883b65d6010fd2a00179509019ec0f4061a09fd4843f005e442357c067ce5cacc6c1063d19d13fc3e89f43c83b65d201525972db1b04ed4196c547320a058cac42c1016d81b2f062ac8841b2706cc41caf072c45187bd1dc18fb27c116c01a230668d7981be70699ca8c2854861725d2810679019bf063e16e69321ca81016cc1cac0043206041b2b0629c7f51cc18f72781eb072b4010c418106c981b2c06790ed13f018f284c972a0419ff5b406ef41a3f4f327d016bd784fd81b2206c901b2606ca821d0ca01) (cond (Nat.blt j 20) 0x15fb2faba3210907b6becec196da32a04006ed500b07f70668c2012917cca08197c32877406a800068dc1c634a306ecce0ae7f50668490678c2f87074b8380816d0729832dd0e0100b7425041bb3064b41bb50bf060ac824a069cdac54ed79c46340689d9ab2a150a4106ba85c54dc84281018dc1c3e47e241bae0074324041d280ba07431080429dfb8197a08621080419bb0b606094026184c10d8610807fb618a41069a9aa14c9e80f941bac568071f4dac1928064881baa064917c08d14e94e48428106ddc047606ea01922064903072f4196e4be096210805eec4fc2bc5b8d94006ec01c3462d63f47406e98192006e801ba206ea01d283a4c94db2b04dac1aa307706606efc1a7f068fc1a712f75e2065c4f57733a3fc295d05a8e0093213043248420100c9624040325c901c9d862a040324c9010a049bac1fc1b6b460072f9524842811f24397b4a95db2b0418fd067e46b459c197316338284006e9988d1a8de81b9d068d81b7e06ed81a682ee5b9065a15b8cc41a76073d5fa0ba55a4b8429c019485c142543c22e624226667064c419f7b654319041b6e07e0da65480419b7001c2646606ec81a3206de95a94f41cfa3ef0098623041b7356613c0c5881a6d622070ac1aad069f56f84e4a5bd064ec3b618a01064a018665615e1462357ad513c4405fc62e46306dc44e95901cf7 0x41b651234e018ac0dd8cbd2bc18217f33721fd38329d0e01a74b62b04eb418fb6bf0c9652807d948424106dfc06a74ee06a06cd01ca82b9070b1a84491074da62a046b0875da62a04186a36b06df12a2d94842416e901ad41aa406a8c1993a818e406ad07074e41d36068a819e87fe13e63d46c4bc0d862080435d88201336066811ec2dca13b06ae81bb4065d0032591012713b7371066a46b1f5af5ba06eb43b5d0e0133f6a306aa4dd8bad7b4694d06ce0ff01b221a712d065b01b7a12e1a974da52a044bc0070801cb2072901c700606af069f9390fd00219490107f541a617b3065a49a06b44dd8d9ec5f9c1abf3311a437500c9652041a7036613506b892d035d8860106eb71936cac1ed7fb6b04196b00864210403259181267141b6917c0053211054d8c86813ab1b21a0065f4fc5d769928106cb00541c792630699c1af90751a3067e41a375e024606aec243b3a9065c46c05f96856b0af8cc8da59d81a7c001c784b8501d1ffa60c84241328008632605072e86da32a04e001a6e4b4404a0c89fe98c418ba32363b06ba83b41c2247016fb974329057a1894594c900258c9016fc001c3d071c41a6a4b123b00986430402a188c14a106b0649c1cb417375c964a056b81a7c00ba637043069fd2ad6568c7d864a041b6c0074ab7f1064f61f65928187da64a050ec196b4aa)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41a236390063212041aa8109c41c6c6e10678831e95755f82aa06d981b646eb064d01b364634eb0fe06180590ec406e66f80a952d0649c1b37071adb801d6d075ac1bb906dd41b7167e32f6ea6be06cd591c9c14853a9f84025cc8c106190dd019ae4ea4eb0c1aa63af00a6325045853ad3b006e36f54fe2b12e284c953a04afdbfed94c42410149db81bc91c8bc81b6f06ecc1c27075941bef07195ae819213401d884812ad62e2e210b8d388780e94af8af0306fb0ef4720aac1bb623f23076ec95db2b041a672ed2b20018767624252b601af1bb948c1c616b606ebcaa8afd1b81b676b406da41cbd2ee06dac1d61063f44e4194df93907883074a21f29928167b064e81a681bc2b72ba2b801ae8bb01bad074fc1be700974210422a506ec040c506dc8ae19e419cad81a662b501ae1ba93fc1be5061f57bced8a8ccad2f4806684183501adcba41d3c228975db2b041a3f0fd0ed973804decad0eccac8aa406b40774fb06d8dae01abe2e606d841a7500a6425042130341c81be001b913e41d41c376ac6b0063ccad8df12d45d06cd9d4de1bf5ca5cec83b006ecc1bbf06fb49060a5fe59c836a50e014c1b6a1a03b4128fed96590539099818256e5250e548681013d41c41b3d6b206ae01afd074d599819ad070cdab06c5aa08aa1f2592814ee165069b81bba23706fa1d5298ac1 0x14a65b406be01b7a549621a05c90653e52d3e55332ab0ed8418041afe53e5602ed06ae869a13698e8101c9dce95b9ce462b12a01db801da6370008743505af81a2511ca81b7506cc0032610815665603c1a200614a03240a8731805cd01af16fe6e35285276350628c1ab32a506fcc19ed53952953b52a5b206206fdc0074c01ba2118d01b706fd06cd9b899d019e66656ac009f019bb070d4ab0290c86016ba06999a6c1a3c14da8306dc1c941bb006e829321ce81518c41b6d06bd5be9c89afc06ff7310e256606b81c56053a7fa5264b14e46ceb949cfa4817c3e106a901af4973db2b04916152262f6f806dfc1aeb72e01bf5cbd58c381cc15909d96068e0182c5c1abe681a622a76b60768818ba0073212054dcc868166a0053210041bf126b290954edfd5485bf92fcea7fad8ca4152106c8cf8d886c82c100c9852045d01a7c66806bb1be43d0406f981b7872706b91bc53ed4aea4f6cac1549321a0406f46255e60ec975805ac93c3b27edac16e44e317b002d14e1be431cc8601241a2b281b3f00c874005bcc1b64073f01b6e7b6c7d963a05780df58c0ee18fcec089406ed0b05346a6064b81afe181a2863e06ab89dc9981c726e700753270444ee527068fc1b3b6246f0073e589431696ba85da62a05abd19c00ad06ce5bb8ed1ab418292f5466014c02b1a88192a06be8018c8401) (cond (Nat.blt j 24) 0x4cc1de4c9c1b3676301da01a3b071ec19bf2e47295f40767274adfec964905ce54e07c005ad7780c65ed632b40b04187806b80aac0114b40258c8016fb0094323041873016a1d85dcc1d68075a969caec19fa071d0181b077981dea341a7c0698019e20065313054a5be14a819d0b058caf036588601067a819e6070d828522e8fed9639041b6d6adfed8639041aba068d96fcab8ec818ec081c2c06ef9476d57106ca9cdc0075956f90a1b9447366fb6fc6fd6b6071dc1c25c8eb97a05ed83b214601113cca88007589681ce56ed0941c2e06d841b26769075a81c2447e5366fa6e06a47b417c00b6203041c71642b30b041abc4f82a1974db2b040072e1d9dcf55f0f501c2a2ae55bb8ac818642c1a2e2ab286073d9cbd39c1ba206cf41b22060ba9532cec17644f40c1b6326b067ec1a313f66bd2f80a54108047015e41cb5074ecc076d510709cabc8068acaa0372c06bfea172cec118aecaa9ba92b1a88ff54b9ae8057776206cc81d377306e9159841b6713eba7543904aa419e62a7381c242ac141a2846d46e06e9890769c1db22b92a806d89bb92a9a816e019f2731067901a2a060b84c9ae01b246640d86218053f905cc82812f106af8588072c73f5732c1c212a900b6321041a242a4060e850768c1db0536076b8ad41d7906fe81bac06ea81ba856506e91cedcbc1820065e019ba 0x44081c72001db37aa0054326051d58c9bd14ad2a15e9b8c1b766e07a3069e9da00076c51d002150501629060c01bba06ec5e85eac1baf467a5c874a05b802950c601001cbf072f41cbb060b4182b7fd06eb01c6977e00c8512041bb662501d89d8c1cb900c751205fe81c6601e801cbd5ba4b062e01ec5fa81bf406ed00325d001060a5190301d07888193a4a95230729001d50d810818277ed06ec405e25e1601e20064e02b020a324bdc1c70071069d1b583001861061c41baf01ead781e8419366cbd42062b0afcb069a0ac018fe5fb0d2001d7f7a05bf778064d52901ca5076e10d81df0077f568c5ec1ada2f406a850ed0e86b8abc1bb15fa1371f506db5de9684406bf428c27396240a67374bd0a776a569221001c6207181e9e1f2a4e8106d8ddc005bc77d5d0e10dcab17dc1c6a792ac7f12a41b6276f734333736519620a041ce1001d7c7735b97a577b5ba43f0b56e254bbc1c68401a41a6c4c70c9321804a0ae071cc18373bb7bd07a077dd5f5b832576cec10780c9521804b0c19772a7fed9649050c418a2432001d777a05b576e43a0b06bd181df35790094321041c6e7b80a92e91018a0069d90c3276992811e906d85db95d4272d5f807a72b4b107b73e53d1f5001cb8070d8cc9decca41b38765001d7376a77c5b14360ac6b9009732604294b94abc1a38063b02072d81c34))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x132a7712c1bb97e65e67a30703e3975db3b041b6857ec8ed97a043b42a4ea000659819e24e901f8189c1cb3073b4280e8d0b19b9dfc1a377e206aec1cf306ed55e8723d42d3b706db40077981de87f16267bf1dee41bf24ab12172e07f06344a073b01e2b76807ab41cb63303ba073a93e47882c8284cec196206ab8c953f0edc1cee06ed0676c3713a24a123c06b88369886013b50c95318040299084106da5ca90b8ee0fba5d7692c13b81273ba018841ae347d1f023706fcc5e4007789ee5f858801e5d2c407b4a506f841ba67e9077a81c6a0b67273b853ba5c973a04a90294c860142466006f98bb81a34479073a90840076fded9288196f09ec01bbe06e8df981c372eb6fc6f047c495dc0076f01dbe7b55fc4a10076427046dc29c1be76360cffdbb91e884773205b7547a8b85ed9be90a41ab94b385da94a040076edec97e5f911f801d9080106a903cdc803e4196a32d6e84af06a890916cddc109cec0192e06cf0eb81a7ab643109056d5ae4dec1ca337c37e3ac0729cecddc0c841c6906ce4e900076e01bb07af5f64d1ec1ca406c0a506aa01bc02e590c1071943070fc1c3d7be060cc1b7b072edea026e54ac069fd0856c1090eb5feceac1ba36bd0e907706ccc07ad070f9ef41b7a7a73bf065c91ccde56c01ca4069e00076d494786fa3b1d76cec17fc072c8196431bc5cd0a 0x100ba62706886c82c106ceccb4add2c4197d06bacad81d2f06bbd4cc1ead06eec1abb06e8c2e42f01daf071846072cc18673274ae328074a4bb41c6572b077fcfe469425fe6fb0cc881879072d4aa55e58c01c7f3242ae01fec1aec425732025ce886c1009731305edd7ec19f17233274644b83be7fc0708801ba06fe0182963e7f7073b0ec52141b7c5aa06cd8ca0ac92b0197806b98ac41d2a06ba94b81b7e0b40ed06bc02dca06c814b5be0c8d08cd8f7250ca410ab5b20c9cd6c18841beb7f85ff7b53b46f9519430a041d62001bf563b1b77f4065bc206de4d073acc94abd2a4197506b8cab81d2706b9d4ac1ea506ecc2c42d1098306afd7d8c88063a065d01ae2064a05c41be8001d39079dd3f001d0c0810054300041e3a548730a0401b106fbc18206357ee06dd4aa528c196f06af4aa01d210064203041ae0065a01ce23a73be3bf7a706dc96801a264ea156a50c6c82c13e05a6063dc1ca57ab009754305bd01cbe531960b04f98fb41ae1001bea7fb6301ac7e906590a911f8196a06ae0a8c1cfc06af0ee9e8c1b6e521b20b041cbf0d76438045c0be1dd0ee4b99dac9cd0cc1aaa06ac9cd4fe4006f9c299876a39f8024a9376378001dec7f762c35efc73e83b3072e01bf86670690a55d00074325054d81cf142d0721e70b70a6360072e42842e81abd4a61fa4391418a5101ab3) (cond (Nat.blt j 28) 0x12301b54a91a5065e86c1886d42c13fd06ea41869001831076cd9e07d01d24073801cbe072f018291b7190c24100cb646041d2e06bf83074f0fe41833070e5184806fc01b740ef5654f2643b52b041bb31a806bdc1c230619453f94a45e7075a5fb81ce72a5662061b48ac6ac6800674078b020ed079e418a4074575567563070890941bb2430101a3a00182c1ef673060d0507bc81bed17a07bd01b6106d8c1b710e906cac1ce332b477009643005089fb81a2a7624f513406be93b4aa01bb036207081ee0182d3ee0c183b06fe018254ae4a17eaa94db2b05ae05c81cfd074dc1a37079d90b55910880078e81cba33e5ab067881a3c001828070999bc183a1eb070a418c1eb9066a4ce4b8c1be706bdd2f4b881d3b06bed607acc1bad06d9cbb0b077a41822077dd6e97b41bf522e5fe060e08f81e39072e41c6124a1402dd91c1728743b21b05ecdcf4cf96a25d3486c133f33e2ba001c250769c183666b078b479c77fe06fc4183407295f0097627041eb406f889f44543721b041e740778d6d17e01830400372c9c13322bc4b6066881af02bb074d01af45380be0e12e22e40078c1c21667060c837fa06fb5b381ba53312bb4b5066841aef2ba074cc1af35370bd0e03f232c4f22d4d1a800072c0988999ca0cb9c80cd01876001bff06ff87841830665641979301ba35c1cf906bac1cf3 0x46bc1cbd4e30618213698a810f4079d9d7a9d281075ddee07ec03b5d5814794b7071ed53698a8185ca74a041daa008c4186e06280187e070ec1868061b019da070bc1bb312e7a51e45c3bc40689d0e25d298ac152d262060b018716fb060b41c77430076a189a17250e8106dc4022e077b8186b29e884ac1901bb0061ec1c380619418691e1503b169418175e2643cb2b041ce1501eac070ac1d770c1e6f061b96c818ef270071d1bc42c41c3f10186c462061753a62b04442c069c90bc3fc5d006af22b075bc1d75061e01c3506188186e128741854481bad07cb81a2307cc01b7d079dc1d310728c1c7d062e54a48914ac2bd4a81c3d0eda758041869060bc02a5d481341a6f6ea771fb59281352efb5884241943d62b0406a91226c1ba7061c81c2f060f018601b82c38c18685ce301ea4074fc02d0c84106ce81f2906ddbfb69d241a7d964a0403729dc1a75db4b048062c01c320b30ca7518041d690758d3fc183e060913f9fec1a654d6912c81c77943db2b07b3f6a281c7ed94a05af40060e1dbc3e0d444643db2b041e79074a81ce60739019842e9d36cac10758c067c1f807b8c1bba13e001db6060d07dd9ecd06de43d11981ce3060e01c3e76b0630749c1ce1072fc182c245181d3306c8c85321018bd075bdfd01ced2ab66807584ff81efc06da41bfb16f070a403b69d01281872)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x5bf50fc196b36e072ac1ce0333062ea1f698a810c0061dc19f1064f4321c8601072f418b70018ba2756f96a9073ac1f7e076a41deb07dc830097525050f14f01c3006ba14f41c2e065b00062c0186f2f3062a85ec1cb86710018b76f64018af2723e66a607bf41c2206cd818b106cb9df81ca42f277f32c065e21769928197da62a05dec3b614a017fb722538070ac007ad018ab072acc26e6f257707680e907b402d8c9017f926526a0c18ac068cc1b29071fd588bb49ae5f68ca8101bb8907ac5bbc18ba5741ea4243a1061b82066d50c41b3b10fb81db701bb418a700feb63050c41a671b406194fb46d41878062d8cbc0062b5bb19f0ef1c9d3e81c2206df85a801499c00c8414100307dd00081f7501b9c18a82630628018b216007906f941d41b01a8c07acc1eb1075ac1ce50738c1ce1061f01e69072a01e3f1c1db96610649d59958dc9ced41e0186a562068e43fa9d6013b6076a29fb65281a7ed64a05c9818da0e70e6a5c943a0725358ac106a881aa65e0178727068e00062888f5b846072f41e63078e41eab073071844e81cfb7e0365078c41ead00a9756042a550e0106ef5f8c1ca73af06b9d4e958819e1954b62b052f7b7ee5681008e1af01b81841f3d06ea81c3606ee81c3c135062941c62061cc186f073a14cc853b743a62b059dc1876478061881c69060e12941ab72f1 0x4d077cc1f6a5e807a8d0cc25ad0679d0eddc819b1071e41e01943a01a41ac007a2be07c781dbc078d16ac1b30327621a041803981ac0064acaf01e8a1c1fbd07f94cd01d2a073b860748c1832063f440819e45aa5a97e86fb071b0007973f2bb06d9494373f376e5b007dd41c7706aaffb698e4106a56c7790e35e10640665a306df8073d07bfc1dcae568c6e4025d80c17e476b5a67e30678000736ad065f50c0006494ad81d01c2807edc1eb06a50ed9628046d0cb4ea96f01cfc7c18f6095f81c714d68d689f85bd01c6501ce0ad01b78066b8c3ce01cdc1922070079c81bc1c4acc1fbc496c81ead6a20d96208046c4ca81eb20062101041fb607ed01caf64ca62a041ca20708920bf85d964a04e9032d0ca010d85218041cf4063bb23659281201d2287d962a056081c3b06dbdedd5d15e41c672400682aa72e5a907a9036a5ca013e7355dc60d96328041c64721930b055c3fb64c2410668000612a55765740018f30622a4079f8bf01be07af87d963a041827073e55c807818e77ca881800150c801075fc1faa076d41df707cb1ad41cf7501fa607e90018840c1071f82a40190c501071c48a8e11ea818230669c1933065941de907398d06380025d4d4156c732961b040063849f1c801c7a07dfc89cb07e841bee0a56b0073c81fa5076c0819886cc2c1070d430c963280510018e8) (cond (Nat.blt j 32) 0x1662064f01e21321650b041cbae632109057981a3f068a5d8d9b594c84241078801a30660a75e63b059810b403b69d816605ea06df819f05e20da93280400ba0bc2fe064ede881dfa5e1386079d818fb368569075c9d4c842410c95328041a260c18292ae5fd8ec10688c1a39075c57b800b62fa0b807d81df81f24085432806dcc8424106090282b061072a3fb6182415e1063cdac03b655201064b419f6954b73b041cff0a85328041972001930060802a1cca01068b8193f063b81cfc064a402f10af07df03061e41d3f074f41eeb0728cdc9ff41a2f548732a0402ef07995d0c1d6507ae8207fc97d818ef066cc197b074d169c1926001f34064cc2b1dc81d647225f74241ed26d1ee5b506bb0007ccc2a81d2b0a9064a9dc02acbb5dc5b07fd81e2107de17d8807fc81df70064310050881b2e1eb0096214049a818ac464077e401d904010096410041f6c078a5084183b4ad078d7fae50a415bd665063fc1cf2064d51b01ae687db32a0479c28000a3064d419360a42e6501fed07f9c1a1100dc96704522c066acf06396d93f4ec15bb063ed7aff4c84241520073b5e8b1934cac166466301d941f272e1063f81fcf301e3707fa81d28060dc19220d6ac7849281d317ed063e16bc1d26067a5afd0f5d258ca8106af81fbd06b001f25064901f5d8cafc1d26064801fe8060d44063f81fe0 (cond (Nat.blt j 33) 0x4506a11f801fb600da97604369d52010ae0a0941a81941915074d1ba019c1e7c06ab1af1af4d074b01a6e4d9880074b41d9306800207dd82b01ef4065e52ec1d2c071812063f419c18c1ab8002ac1a81ee907bcc1fa50760621019780075425041b7a063ec1dee0a0e01b81d38070f81c3c595492e41976733069b019b1644cc1da438b06bd82a148601001cc1a9d06306971f0a807ffc1ee207a901e36062067941da2066cc19af6b50717b80b90a0c81d34070e01abc4c1801e7807199681007ab16883069a97581b64a75b32b05fa062ab6b62c1af5001816801e340678c1da0066b41ea2076a11d504a26b575da32a04cb875d82a906d85f98037446c01fdc197401fd9ac807f53370019ad77e01fccdb40066f54d0036d0f300db04a98b8012936b061dc012836a06700da54858c2c101fac2b807ea26601fa499807e8071c007e7071e407e6073f00361074f4036066700cfc1d3d00cf83f18cc033d0fb33a00cf03e8194033b0f95fe00ce83e0186500ce43dd300ce03d970019747ae0019730618c00f26700019a33ac001d71625001fa40086546040075b4ca00075a802dd8dc1001f73009763304007dc459800e833d0038dd8000e6328069a81bf4b532109041e250038c19633260e4581fad661241de4065cc1d30064f42060cdd941832072d807a90e33250778c1972074bc1960 0x10020c1b91065e400d273600307db800d36028400d00614e900307c9c0101e390040680095213040101a3000406c00965260400db177005072e4020d1e1f68ca81007066061a401c1ee7007781d801c1cf5008078e80217075008079880202a4021b37d00807cbc0202880201ac0201dee00707ea40201afe00906ed402894af00a0a800a101aa400a0c1aa70090819c02513a60093d1a40202a00201f80201b002044e500707000606a0060a300606a007580181b6600506dc40101d6a0030a1cc0081e800b30a0a81eed241fb907df4a885070201e3d06d181fe11df8c40fc074fc1c6306b9c1ac1ea3071c56adb07addd7658a816e1491063a75b62b040181f7a06d))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690, v873]
      cases h 6 9 10 <;> cases h 3 6 9 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
