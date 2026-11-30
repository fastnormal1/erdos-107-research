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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,true)],[(1725,true)],[(1690,false),(873,false)],[(1690,false)],[(292,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002f803f2e801002fc0372e4c100000013c100edc8404018036a610100400ca984040000003f0402ea6001001b002e61d41001a802a61c41003940372d8c100398036a58c100390036a584100388032a58c100380032a5841002f802ea5941002f002ea58c100700da865040540366184101300b9861040442d002a61841002bc036dd94100f00d9761040340325d84100b00b9761040242a802a5d841003a80361d8c1003a00361d84100398400987650400e4000001f040261d8c1001dc0321d501001d40321d481001cc02a1d501001c402a1d481001bc0261d401001d402a594c1001e81ac021d940101200edb470404003b6d14100e00edb4304006b00a964504006900a96430407c021d518101d008754404006a0076542040000007f0403b6cd4100000017c100cba32040000008f04036e4d0101500db6340405802a58d4101400a963304028021d4d8100800875340405401d94c8100c00a9623040000009f04021d490100e007652204000000af04036d850100000033c100a961304006100876130401001d945010000000bc100765120407c02d0854101d00b42130406c025084c101900742110405c0190854101500642130404c0190844101100542130403c0150844100d00432170402c010c84810090043210040000000f04021d80c1004004210504000000df04010840c1 0x1004d432e616010059436a616010058c32a61601004e83b71d601004b432e5d601008883f61d601008803b61d601007f83f21d601007f03b21d601007e832e1d601007e03aa1d601007d836a1d601007d032a1d601006a03b619601004903b729201004883b7212010049c36a612010049432a61201003f03b71d201003e83b719201003e03b715201006b832e95201007803a1d5201006f8361d5201006f0321d5201006e82a1d52010038832d95201003a83fb70e01003a03b728e01003983b720e01003ac32a60e01002dc32e5ce01003803b714e01002cc32e54e01006a03a1d4e0100698361d4e0100690321d4e01006882a1d4e01006bc35d94e01002c83b710e010029832d90e01005e821d50e010069c1d950e01002a83b714a01005d03a1d4a01005c8361d4a01005c0321d4a01005b82a1d4a01001d832d94a01001cc32e50a01001c832d90a010059821d50a01005cc1d950a010058821d4ca01005bc1d94ca01004f8321d4601004f02a1d46010019032d90601004e021d50601005941d950601004d021d4c601005841d94c601004c021d48601004f41d948601004b0321d42010140cb64080401280875408040135076540804012408753080401220875208040120087510804012d07651080404003fb71010038c03fb6d41003240098002fca00edcb40402003b72901) (cond (Nat.blt j 3) 0x100eb448ee990864100eacd92a590864100ea7ed50864100e9e6150864100e965d50864100e8ed9508641003e6ea4c8641003d6e98c864100cdbb6a5824100cd03cfeea5824100cc83c7aea5824100abc3beea5d824100dc0abae61d824100bb7fb6d424100ca83a6ea59424100ba7fb6d024100396ea5d024100a92e61d024100c88386ea59024100d88a8261d90241002f6ea55024100af7fb6cc241002e6ea5cc24100be02deea58c24100ce09da61d8c241002ceea54c241002c6ea50c241002b6e990c24100bb82b6ea58824100cb89b261d882410029ee98c824100aa7fb6c424100b98296ea58424100c9899261d84241001fee994424100a87b6d04241001f6ea504241001e6e9904241001e6ea4c4241001d6e98c4241009dfb6c84241001c6e988424100be7ed08424100bdfad08424100bd6e908424100bcee508424100bc6dd08424100bbe5d08424100bb7d908424100baf9908424100ba6d908424100b9ed508424100b965508424100b8d95084241006983fb72a01006903fb72201006883b72a201006803b726201006943faa62010068c3f6a6201006843b6a620100206b00616d00cb865040146e00105a8032dd9410041b10031ba0031a70021a8005d489832ea6201005b03b729e01005a83fb71601005a03b729601005983b721601007f032ea1601007f436e61601 0x7eea59241011c88c7aea5924100fbfee5d924100fb48b6ea5d9241012baea1d9241012b0faae61d9241010a7fb6d524100896ea5d52410119088eea59524101188887eea58e4100efc7feea5d8e4101282ea1d8e41011f8ef2e61d8e4100feffb6d4e41007deea5d4e41010d87d6ea594e4100fd7fb6d0e41007c6ea5d0e4100ec2e61d0e41010b87b6ea590e4100de6ea190e41011b0eaa61d90e410079eea550e4100e94796ea5d8a410078eea5d4a4101088786ea594a41010806feea58ca4100ffbb6a5864100ff06efeea5864100fe86e7aea5864100ddc6deea5d8641010e2ea1d8641010d8dd2e61d864100ecffb6d4641006beea5d464100fb86b6ea59464100eb7fb6d0641006a6ea5d064100da2e61d064100f98696ea59064101098d9261d9064100686ea55064100e87fb6cc641005f6ea5cc64100ef05eeea58c64100ff0cea61d8c641005deea54c641005cee994c641005ceea50c641005bee990c64100dc7fb6c8641005b6ea5c864100cb2e61c864100ea85a6ea58864100fa8ca261d8864100596ea54864100586e994864100fa7fb50864100f9ffad0864100f94cffb6d0864100f8f7290864100f87ee50864100efc4deea50864100ef6e610864100eeee9d0864100ee765d0864100edee5d0864100ed6a5d0864100eccbb261d0864100ec7ed90864100ebfad908641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405a3c3db62a0404a683cb62a040361a97b42b0405a033fa96b42b04033da95b42b04033ba93b42b040337a63b42b040337a97b32b0404f6873962b0405b64f4876942b0404f2879642a040570a96db1b0404e5a76db1b0405ae876db1b0405b1942db1b040568a96cb1b04046752cb91a0405a62f9876b91b040562321a96b51b0402ffa94b51b0402fba64b51b0402fba93b51b0402f7a63b51b0402f7a92b51b04057d642b51b0405342f3a96b41b0405742e7876b41b0402efa95b41b0402eba65b41b0402e9a63b41b0402e9a92b41b0405282e7a96b31b0402e5a95b31b0402e1a65b31b0402e1a94b31b0402b5874b31b0402bba64b31b0402bba92b31b040561942b31b04053f742b31b04053d642b31b040474873961b040472872961b040537842961b040535742961b040533542961b04046a873941b04052f542931b04052d542761b0404eb52b427651a0404e9327651a040527427631a040525542631b040523421b50b0404ba279a96b40b0404b8277a96b10b0404fd421960b0404fb421760b0404b9437650a0404f7421650b0404f5421630b0404f3421530b0404aafeda9690403f5feda8690403fdfeda769040423eda9769040421261fba97690403ff23feba97690404e0fed87690404be3fcfb9876904047a239fba9659040478eda9649040476dca9649040474233 0x101af2a5bed2c1011e6ea7d92c1019e7b6fd52c101adaa5bad2c1011ceea7992c101acaa5b6d2c101bca1db6d2c101bc21db692c1019ce1f6e5281019c5d76e528101182176dd28101a8ea76d928101a87236d9281019ff1f6d9281019f61f6d9281019ef176d9281019e6176d9281019ddd76d928101aea1db2d2c1015de1f2e5281010b6972dd281015d2a32d9281015ca9f2d9281015c21f2d9281015ba972d9281015b2172d9281015a9d72d928101999096a5ae92c10199108ea5add2c101086a5ed92c10178261ed92c100ff6a56d92c100feea5ed52c1018e8fe6a5ad52c1019ea1daa52c1018daa5b6cec1019da1db6cec1018caa5b50ec1017df176e4e81017d5d76e4e81017cdd36e4e8100f8a176dce81018969f6d8e810188e1f6d8e8101887176d8e81017fe176d8e81017f5d76d8e81017ee136d8e81017e5d36d8e81017dd536d8e81013ea972d8e81013e2172d8e81013da932d8e81013d2132d8e81013c9d32d8e8100e8e1d2e4ec100eaea5ed8ec1017a8ea6a5ad4ec100e9ea52d4ec100e8e992d4ec100e8ea5ed0ec10158a61ed0ec101780dfea5ad0ec101880dce1dad0ec100deea56d0ec100dde996d0ec100db61d2d0ec1014da1d258ec1017d94d21da50ec1014ca1e594e81014c21e590e81016d551d94e81016a61f6d8a810169e176d8a8101695d76d8a81) (cond (Nat.blt j 7) 0x100c873404321cca01007430007ad90c241859643a051d8ec8c5d90281327640a04c9d906810c5310804320c8201053210807176a0e81a83b42b0538000724f506c53f4f70765ab6f006e5310f11d0fcddcbbc4b4aa4c0c974280432150a0118fa85b64b04ae060ca852804e4a5852961b04052b0eb4ef06856d4f10705a5066410ac315082010d288db853721109d842814405280e84ee06d5a24ec063350a08397d81955a97b862782504e2a87b64b043faea2014320b02ae1406e14e906256706c213ac1a95fd7ac1814950b4d94bacafd8009761304927c752961b04a3f90bb0e30ca942804031509012a90c521080404e3715841983fb6a2014e40635e4653b003f6a10133d2e32b7414c432a5d6010ca974805d6590a8126a3f00c87428042dc0668edfa98a040063dc9fb6b040731da9fb6b04067cea8fb6b0406aca97fb6b04072bda9eb6b0406a8d97eb6b0406a6a97eb6b04063176787edc6a040720723ca9db6b0406fe66eca8db6b0406fc676ca7db6b0406fa67c3725f6dac101be19eaa5f6dac101bd9cef21f6dac101bd1ce6a1f6dac101bc9cdd9d661f6dac1017d5cd6a1f2dac100247e017c9cc99c261f2dac101bbaa5bed6c1012aeea7d96c101baaa5b6d6c101b97276d968101b8ea76d968101b87236d968101286a5ee96c101b811fea5ae96c1011f6a5ed96c1 0x1527630a041d8c42010c54308041f46931765928107b32bd96eb3b04e0048969c499e818ed09cce42ccefd6943f17bd9cc01d50c41854963b04fad1842c0cf403ee0ba5a41236386a46e85be0e537176a528117d4a3325579759420a042a6d90c8641759432a0519002a50d410c150c420140843a00481157d0fc67d0fed988056d94ebfacc42413b653acec10b5c5d942a0403e26780b962c4b20a90b225d5258ec10c543280403150d010c5320804314c8601432610b0590c842415230ac0a901ec93c10b0ce9098c42810aa52d752931b0405a25a10a956b0e25f356d0ec5bf63966d5a70774c03ae594100eba650723fada81dafeb6a043fae5e010feb9880403fae90107b37446856c0b70a5b975329065d6d0ec1b9752190473af0c86428040321910147353700c8422071769928107a00c5426040759643a0490fe4000655390b25b753b0ba62763b0b0551ac407a07c7684b13ed3a536143b070753942b04d9801d9008120640d1c0062468494d82b56802bd6d14e02dd891cc4ea8d88cc001d908013c1b01e50ba8740906ea1d0e41141d90ca015483e6a87b43b054dd9068124046152f0a65795310b063172a44ded49d0c281859642a04321482010002d0c941eb43219053cd2014a82a5c8d7d90e94dd90a810c853280403ad914152507e5a30a807c56f5610c8730804321cc601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x41984b56892f949d9028107641080490fd404b8325cca011cb84af41ec5a0c85902c1759210a045880314c901c5da92a07176d0e813725bc0069896231a272362117866b7fc483f1d1244b5527641a054d801d909010ee0764308042d02958ebfad0c241b43210904c0762108044e13af17658a81005f97ec5e9fd1cb57e45c198ca0f4543f15c545d902810c851080401d90d010ac12e07d632076321804296164c868146ec5da93a0717658e812f0d96eb4b053ac01750a65f016763a5f21716be7eb0776ac0ea061f1381d4e58ac1853962b044bc3214c20146f532761b0431442e013dfeb62190401675343b05e20f7222017ac5a9adda9430c84201537210a070f65ca814b2005a81ec3f579c599b9df817944f01b1884190498184a0ba5c014c8481281c4190783fad90e41134c5d974a051c93b90a949d0428100743200549d0c68157b0bfb64310904db949cc4281016f04cdb0fd2d84286265f80b0185083941b16d01a86e0013843d750c9d86c11f20c974380400f05b812f6225f4141951f98004f01b43bd6dc4b9885e5f3061bc010c85410c5431805a859432a0541b00063103052d4cdd6ad59db0e4703c1d0073ec5b21295fc5b41336b47ad00643130549d8c681061a0321486010063215061658ca81004c483e63f80625ac1235f65ae12d6ae7a74d7a14b91a80190c0c1 0x47e190ca9538069d6d0ac1539621a0585cdc1d76d0a81621b40b057b806819251be4a1062b1ecce853c418a823fc96eb4b0498803b2a581caea97a0418320eda9780403298d81feda64904328c82011d880db835d8820163b00fb64507b6bed2c131d7690a81c5da43a0480fe13800d0c96218058cc0298c9c175da62a0717698e810f907c7360ca7538043b5d4e01060ebb7ee9e81ed7fb6b069d6d8ac1fb6210904009eec01e7060e99f99919883a478c6ec6e5dd9cc1b805e83e19491b8a9068d5904ac3063e9d64c86810f152706f32733f06d53b4bb071070019806dd746c1a11b96be2a24f65ba6621e176238351b4cf5fc17d752941b04063e1b76bc54a812b99806fdd8018b14fc0d4990c6810ae52332300bd96f98f06cd346817d4ac0f263e1bd7700d4d8180cd9d658868120a178006fc183263a1b36b8449f14f0d812a8a7b063c1bb060dc3fb1d6010e0675c76eb4b041a031d882010c763080431d886015e12fb716f45c88590c281018cc6a8a43f1746351b47211ac6b12755350fc16b77966f143895cc18401b7060a98c86adac09274534338614886a50f85cd8d06cdde0e7200fb4a24e800976430439c5a5ccc2e19b4e60f7c184ebce855c7fad04241759320a04c9904281759632a04b9c2a3fad0c6410b406431080401a716262a1a167462c1ab72c77006095999b125) (cond (Nat.blt j 11) 0x1403b61ce01a5c873a07b7eea2817382302730ca873804008543280431d0ca013263ba73623a27701cb5cac19b40669c182f060dc187500fba950403ee994163952b4f94b70e717f2367fb1c197f6eb6e7fb94109042bdfa0ac81ac32a5060126872fca5f64b04dc82950ca010a532180468007257f500ba94705ae0182e063060c0197c0065321040150c8011b30053213040150c9c1009432505edc9b9bac8f8888c08b4ed2a722a6bb009bc2941976222060a1d00953210419777ff065a5785ab5aa724f6cac100c943005edc57a900c7532054f290a812f300dca4105ae01c088dbb0aa0007e6a75bbc5da42a04ae81b9ad9ba8884a9803b97406f407b065ed9e002ea51416a75bd7fd53100a97460517fe532065b1fd00319484100c952304371486010ec5218040318c94100ec95404406588025904c15a31f66ab6a72bd2b32af2731611630e506b06ca75b64b041b00070527064ec7d018e26294b7199844062f982790c9653805a532640b05b13f066001b01b41966156a028cea8e17713e3240ad632b40b057fc006a06b064d87bd2c818bd065880290c9410658c025d48c14018b35a407f5a23a63a43aa285cc4e8014c81012ff2f30a806000b6325057e9435ad01b9fe9ef8014c400122e931b40b05aa87f432a546010ca931805464c8281a93d42b04006037b7bf7712286a51fc 0x114013387db43a061f690e81fb4321904484012f57e33a0777e2004b8183d0097535057f16d002e504c1427732941b045809b073ee3e07aa7be2e50737eaa87b63b0402f312924197966c47017063a08521080418ab0e085c962a05f6645f65ae46442213c105e89c40214c901632b41b04fa80062cc18352ec7692bc0e685ca92a054e4842814b30048418be7797780629041366e43fc52e5a8061b0a940372d0c11465ad72f72d46708d8c8c05b05985b405ac065bd6d90384b48ddba078c07767752e40fe06b062842d8025d49415b45b86418682a100b96470402e991c16b472a72813746207079077c2bd30a11eb803b66101062fed9649046063c1ed818fa003e032dc86582c11d3e0c89aa800f642587db42a042edaa00563a87b42b0431800f26ab62f6fb2fb2f10bd2780e37a52ff1885d902811000f0061943dc01d8848142a0c87218058adbdcbdcbb42e49d02fde861f690a8100ad83b0193e5a785c963a04ec003725941c96db4b0428c193567c6266220af07e42642442a0f085ca63a04187b060fc037298412af0b472c73427f0a485ca93a0429429800e5066e018601b248025d51416f7066c5bf57d5feccdcc95dc4bf4e0074325046d8031d0d010c732180509862a332e7620a8742806171d0e812a7085321805c8d313127a6ed0b80b70b9a75b94b0400bc7eb26112f2f7)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x41bc19290ff58ab8ca82981fc1a790648438dbdd5ac02d90d412680640616a0269ecfb98a050a6a536cec11ac1b827085a942a05a632b10b05dd13b13c95bb1fb652813250ec874db3b04017e1c18310648419cc89bcc33b987da64a05bb9d005f05060bc18ff0f5301c0194c801a696ad069bc18f70b9321064569481a3577152ffeda619059d90895d99e86c09a1bf9387da63a04aedcca582c1495f13a1db001787ef066d81825061063ec3c482a006c2fc069a41e01887069ac18f30b5496ac18351838039d8dd7c5ba5595cca586c12643b02b80e1432961b07d90c864187a943a04dd401737eb069901cdd00a54240418f56cbd8c5a5060bc3ac01d4c901279068f9a881a802150901066d1d6550a810098547041a61063a42acb00b9845058c97aaa1ee52c140bc542d4e559dd0e58ac176066a1a0238fb6321904150c8201060327610a04aa4032d16706e7b400eda8404193b32aed9fb6b0418246b62ff3b47e401ef059002e5d04106685fc1ae15d818202456b400fb96507b6bedac1171f699281064bc2b1aad7acb94013f985b64b04ad7b7ee62812e267e00974230401feb74321904ac4321d0e0101ec04e180a521080418ba5ee0669c02e5914162b5e357d3ab67947d17d66739edcbe018651a92a000a532404833e063f4481fc8726527cba43219049d427e72ba07c333265 0x1771074065fc210c8201549320a06132a4e8177200806a90019484c17201a772406b989b4988197e06480edc18343a70ca9548046c150e58ac12c0150c08172f943b10b0432a50e01007a41a2d06ae8196c1a10e90e207a0b236d06ad9cf9be8a3330832108048f08ec1977063e418f7063d4ec0ea9894182d063a418690ed853804dfd3f90e2176992813839002d884c17360a57286f0060caa576cac11a6539420a0438990ac42c1a92db1b05ed00065f4780ea819630a936406ab5bc5cd41ab10e00b907106acc193b0fd1390700bb2e834e88186143185ca64a042e5291cc1690a88037258c10f536607a6b92a20f800dcb3304bc96db3b041f21532cec185c942a047bc182707206a85bf5a85ca94a05eb0dc724b6c6c1523529060cdff56969d724ac137f0f8061ca1d32cec1eafdc8a04414700df86d01f4193712d0642bc0a83380b407e0ad067c8186b7418675c1821066a4b3ef725579409dcf07033e6af278439c94db3b0511e8195067d41872061b829d0ca0120db0cf92060c43fa9d6017a4a5c942a069fb65281520006b8dc83b6a16012bcecfda8a043e01d0c82011b428c2d3f1df80060886a8192d07332e069ddaec1a7d0649439ccbc1c95dc18002e5854153c4f46a477c42e00b9103046f49d41808732910b050f0ba007fe1a6060a4197225fcc197b3c1839060f419e4) (cond (Nat.blt j 15) 0x64cad06c1529310a0432a4ca01a93db1b040a95db1b05184025d4441651b40b0419fd0018e143326916e0750a032c57406b371069066e94ca586c122a7896bd009754305d52586c12cc0608c3c0c85502c1349325410a04b641b40b07ed90424106185fd436990a01684848b0042a062e09805941b01dd632306206056b06ad819ad065e401950841543210905a0669421c842014bc0ca97280432a5ce01729641a0439021cc8201432510b04922317fb6996410f700a965107ed9442411002343fe0da652804b060b16c1ca5946816fbc96db5b040230a94db1b049009741305ef421d04201641b50b04022b2ee7a05b000b642305dec36990e016f27660e9061daa576d2c1a9db54a04025d5041b54321904193e00890fb819e9063941a39062dc18a506495c06ae25d48424137e556d96a9cd1bf9bc92a90b8ad4995c89be0e9ddd07fc87f6752db1b0725b6c6c10ed75480432590e0185c964a060f258a812ea585a0b800061d07f0f9940678418af3775a36eb42723e6f13a07715af6f74a32ae6fb2311b47311216cd14f9018613b83b41be19cfcaf83250820164329d4201066a5d6990e810672bc2bd001929063c4c80b94aec1d02c01e001f7061bc3f0f066f018aa37257e6e64222396ec37b5885aa6f247e2a96f622c1af72c061e018bc28e7c02590c01b9432190421508201070 0x13f458ffc19f3067bc325d4e012d2951e43ed000b41030419e3069cc18b55c77394bd068fc1a31ba5410907ed504241063efb6bed6c10f8c6da54a060f190a8100325942011c019480417c18a70f30be001931069d928deb819e64e42dd98fa47c46e819e847b066e81aec067a860f153a061c8a06df002d504c100db414060f2d0a81068ccb0ef72d6c32594a0100ad03b1bedea50bcbd98ec699e8c006891b0eb3316fa0d6b96c92061529631a040064a4ac419f206b91cf9e9802e590c17374bb2f42ea3e000764140402d0c14100b41010420628000648d1a8ab019f1474063c51901b3d1b2334179432db1b04cd018de814b029c19e606791c89c8030096534056954cc517b275067ec9e89eca9885c04732a9067b91c418ee46152a0a506789bf832a5c60106d0618419e3006540305bf9bb9df01af9067990f41b380bf349c89d0784b06b076484067e14c9906c12380ca6538046f58c9dd00063eca906a85c431752742752a075da43a05000a8819e746a0639d0f8329d4a01a75b43b049ecd75db43a05d7698e8176d62d01485902c160b881a819ef57d009ec19e0463063810cc1b2c0b3069c129068c182e76a72267c11f521960b0562019eb57900975330405e3066f518018bd430068a419e5cb6c6c1729631a0403b65d010ed75280480ca9528048d4c067914b94818c6d02c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x13e836f22f1fd5f600a53260403e3852941b042a1482010ed85280579d6fc2f5ccad06c13b20a8732805bf400668d3d4cac7d858c206c91dc098c19707fa4f3220069c0cb8032a1c1a7b0b27b7069f401950c41007543405df418e1006543604285eb01b7906bc43b028019e607406ae01d41dcbd188989819740b55300ad7f606ef418fa6ae00b6103054a58428100197c4e23245a57777f91ef075060062dc18617f32002d508c11f86ac06ab89ec627c37907e532941b041a33060068d41a2b4ea06f777952b41b0419660764b900db5140418f30790ae00b510305aa81ab20b500bf95fda062c402d500c106aa9dd01aa806db41860062d8c104d509ddc82881ba8068b821cc86014e4739652a0419600e14b300be92e15c56062b402dd00c1060d81b69060f198018700c975280560669c01d4c841521740b050c5d8487677630bc065f46e9cec9130064ecb0a85318042a148601537621a05890ae402f2065a92c06f4e7e11e7060bc1b62060d418690732108044a828c8420120e065fd0ae5ced0ac176073c0b5065d9cd214e50ac1067b41933a3c972a06a325d681972b41b042a14c2013650129c484fccbb019fa067e01b7a4b14ab0ad064b819ea4a183c972a060f2a4a810097213059dc0064f52bd28cb95599cb1dc9ee8183c061f964ee1fd06ab41932066886dc35d90a012fe 0x54e148859832a502011b7739642a05ce5902811224c1ae412b3c1c260a21565c824183077c06fc45e0192c281b2806ba85b4019500417ab749653a040194c1410173790964328052804c04ec1ae9065ac1ab3134654b10b0404002150d41060a01be91700874308041ae1009743305e8802d5084166500753030402d4c94106b84053a30d289fc1c6d006420505adc2a1c8601535066c9494025900811a4521940b043e49f94b419ec00c9852052b94e190281006430505ddc8550c28106ad1fe84840101b7d0098643040081b7d37500d8d4841bb30602c1c3c3e14ad2b7061a898d9a8325d4601067c4ebc7063d4187f7e967d19391e9c19e10669e9725ce816240760732fb2f6066517320a04c982a144201859621a058dc19e3013ec2061e9a1529c18f67aa67626d10006dd54993e8cf0406eb01c350618d98cea5fdd6c594a6065a4ee88f09fc18f5155949d019a90da9758049c5ea019bc26b4fd0c97218049b59cc196310cad3809b819ed001b724f752333906ea4187c6a05ae7e6060b8025d91c13818434ba7a54f846837a47f06694894dcd8bdefcdf88a49c0dfc8c6a5fed2c1061a12f48c419ea066e08953e51e00066b9480cd93d13f0c7d3063bc8841b2f77b17926e068d419b5065ec8f818e906095ef41bb34fe06b23d0ed9858048a98c98c28cad06c10a85328043060) (cond (Nat.blt j 19) 0x100fac1a240688189999ae5fd92c1069f4ab805a70a75af3e9195ad6841a2e0fe5b10af06ef83c81ce70682c1b347323c1f4018c8081411b030f54fd069bc2d018732a4217430a04c001c7a751a419a96eb0028c1afc6f0067f82e81a000a23e40739018c01904041066e87ec7841b2806c916ac1bf6068a15ed5986a4406be81b1bb819fc00b64050419402d840410e6066d04d80068e0f801cbe00642010419ac440190c0410668c7d86f01b235a60688d5d819a9245e082e3067dc02d900c1fb643090419eb0064327045ec196e5370763208049e819a30032101041a2643d1b2529431a0459803b71711ef1b506bf15fc19fc57313756f5f86343671641653b213e064f80070b01b6106c8c1aef00543010419f4067c81ab01e8b65210904197b201c3f06c940194c941081964642e440b817601ef5eec0190c94108743280401e71ad06bd15dc19f4567072bc9281a41ca8101c2506bf087019ee067b1ef9ce50c28106aa478419750097531041b2c06bf892936a0064f94a5ee0b001a87906a81af1574067c55901c24166479009654504183e065b84e54858c2c10096522040072a0010c41c107280010c400106ff01af34c19e57b5501aa1581b2506bded94c4241b53210904a677064d5481ebc0259080101f5600603a256c0728155c1b2b0c96408052b0ac5ba8325d0201515a019e5 0x419682ed00dca63057b97c81a394e574da63a05d3298e81068a418210ca74280421d082010ed7428046f50b7fb65964106687ed8c42410b537900b6535069d2d8ec14fa06ca10a01b7af65420905fed7ec8fc00e82d7a43a50ad7d419a0064d002990d416ff7731c01d90881062a87b55dc7e45062c82bc3bc81f07e6064909b821b4068b000e60964208053b53d01b741e9425310a047d0192b0055e30e35ef42506ab8197a53a2fe76e1e90c96428042c41d0c42014a6071e41a2612c061e036a5ca011e91ad7bf267063f400bf069e16fd084c066b17851e41828069b81b6c0d96428055b8c9819b567f062a41a2d068ec1b6d061d49550edbddbbd19886839dd8e5e90ca81fb3210907fb690e4100fb635065f690a812b70ed97580405b70b63f9084066901820567066b8e4346f043f52947106d916e41a6606791e1b92b9016d82d42d834700668dffd5999dc1a3306d94186d13653300ca973041aa2073b8ce819d4ec05b43f6073d01cf60756140679419e3067b530a97548055dc2edfa96b41bea069d01a3a06fe04a82a150a01202a5d0a010a97438069725d2814fe7f806889ff81cec065f989019b4fed8609041a774af22a36300a54340518dd0c84241362002a82ad6aca56f5a5068c84896d41a6c069f04ac1a2032e0d4a050bb6f8254c43882b41a7436106690c85d02c1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4706de4192d070a48259d47a8a2c1e006714a77780648019a6074b018b816d2bf062e81b64069f0183a00641030419a12eb2818a153853f06fa41aa766806c9cba021504201754931b041bf106284029950010c96548041b730649c1c23fb5310906e94c424166d1e2edfa97a05d3694e8106e011f418fa7243e506cc0047c23c075a419ad062b436a5d201331075c836a5ce01079160062bc036a5c01070e019018ac06cd98c58d5df8181e34cf8187006199d258ca81066ec1965069b41937067ec3f81941b63c7da63a0431cc42011558cb32e2be06bdd8e045b7ba8731904bf0ef43b61d201011ccbeccb01876064e01a663bb7e206c98047206da4329d520100c7540058c81b3f06cd51a065b827e532610b041be01f2ba75319049bd1a4046d22d49dc81d3a065f8c8c1d64618958a5b5f2718bc1b3206bb8abc2150c20153906ee419c811884ca63a05b347dcefed9619040469633067b1fa83258ca01549632a04193027a237065a83b42ec0194c8c106edc046576a008742204361d0a01062803b610a0174d963a0613658e8140210c4201743961b06e9d0c641063f10e0043c761074a4196d2f22741d7d17e01a3f4eb209068c56dc182906df4a2cc071bd0e06066b4e3a6414a50dc1ba9061f4182b0d96548049b9062a001c7368025d8cc1060d0790021d09011fc010ddcf01d24 0x599c1de2063c018f40689819f8069101aee5a866e66d3265fe5b8070816fd4f25ca8100743130598419f457f5323af3b0013d81b6f0749dad01a0197f664063b41981cb50e100ca642041be200da64404ad001950881c65da4b04032995810ca542804029951413c196a063a81928066c90064801bb66a9062e832a10a013402d9514124be98f02895c8da65a0550dd86c1077881bb00c029d8dc106bb565d49419e7013a41fd20ab33b7ee9681edfb65a06952d8ec10b8013941bac062c019e4063f81b6e3275a406d9892a10e586c15aa06b9ca0a366a42c672a84b63b042d4006ceda813883894065ad8c018b94801d5088160193c062f019e000ba97504a801dad067c41c7f0ab063c41b69063d41a3166e66606e841fc1cf54bc00ed754043b550a0114be4c80be06c41b3f532573c8da64a0589c1a600c843080613698e81012e99e01a2b066e58a0b9c1bc010c81c12f854da63a0553658e8154da73a041dad06aa41ab9372ba732190509cc42810ed9748053ba5cf6c6c1019bc197406298325d5201065edab41c63068bc1aa91400af6794af0da6418049b81c6d07966a062fc5d140ad2e64c19ad0649ddfc192f218a4187b074fc1bf122e27267087ca64a041b2e07c2ef5a20620c1bfa062a83699520114bc49f019a727b0618c04ab75da64a06e9d50e412364a4012a06) (cond (Nat.blt j 23) 0x4006085fd44c803b69d01001c3972806e95be01cad070edcd5509842c137206cd0192e004f9bf1ca14f81cfd065c4196f6fa6f606fec1c250623fe3e478ca01df7077941da4064a5d2093221c1cab070d42bc192d7203710708c60e413d064ac484790ba44b04b44070e5cc44cdcb421307fd13212e539004e03fc1a6084c953a04012efb65319044b04d406f7067881a247366a7073b01930325001d6953813806ec5bd8196906ffdc3be077c41923065ac1bf5617874a63b04021d09812fa073d5bc01a41dbd00a763307fb698a410778c029d88c100a761304fc81bbb6ee0659c19273c031d514100c9756040329d5810c9542805f281bc1967066dc1a3b67c63b064a41a75069fdeac65ed06433b67dc8da95a041bf2103fc1e83be5ce986c184c973a04052a7eb06506d06301b9c4a54a578c2fb1769d28185c974a041c64070b81ba800c852204f73d5bb67006b3bd7e30640e546e0021eb0ab1245f23bb063c83a0ac17ad1bc3dce8406e200c974205fb819ac0e61e91225f02ae5e90f5014886feda639041da83e1064c81baa07381ae461ae075dc273a77406eb801be1206be007543304dec1a70fb643190418676335e42e23f70f05a12a92272e3065cc04fd064b81cbc0e80f31031d0c2011a93bd075c81ba975ca64a0404fa0fa6b8064ac1ba306c066f419750668c325d0601 0x528822b272b5eb76136806fb98a8af89ec01a826606be418f136c975db4b059f43b65ca01074dc1ceb36d76e36506fadcf8cd1c88b064fc006fe069498c1bfd5a506fc8e350077f47ece81d953988c9ca85b9db48cc01d0c9c100b743305d94d9c1be8068a81c2473f73b37c0ca7328045c1c90d9ccc0185e3ba3691fa00b9637048077ec1a7c00b63130402e4c4c1675074c0cb1498c42817bf7affed310904cf0193e529410a05be2a534c6c101ce9bf1ffcfe199cf884bc023657973f075b85c41ae806b901966079981aea226071f81c28064b018e413006aa81a7406db12810bdff8197c070b01e7012266643012e431060b9fa90841bfa6ba73b008d55e01be5075b41dee071bc895ce81c3d085c01ae1065bc1965079941a6506db4192b12f06aa47f81a7332442e7fd379079bc4850bc1861060cce981ce912a001bea23417706fbdd855dc1be4737071c1cfc1bbc72f2f033c733073901ded0cb74280401d909811634b316413e00b7435056ec029d0d41079a8cdc1aa45002e595c106bc403ed9541b954209041ae93a33d09c0258c80132111d80da481f50ee6eb429610a05536e064845a41b6100b310304056c068d419ed063ac02dd4c41060f0025cc441077d44c421cc420113b015a1ca0cb5ce4d88cddb9002d94541333262429510a041b392fb01597fb5d0e41100369d0c1))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41af14402ae0718d7c55078c47a41b62077981df4201e7400db734041e7006ebc1aeb07200b7303041c019e20a873080419e91fb0087631041a6c060b3fb618e41071ccafe14a4c6c100a9dec17a87881b3b0738c1e620fe543762b041ee0078a41dbe077b0186ec76db3b0419e31c295082011f46a6071b8acc1a2617e0d1f86e401d8c8011332bb066b405e50629a552d8ec1127edfb95a0405e207ae418ef066dd51d8ca81079f41bb806aa11e3fb6186410719c18a90629d9fc1ca50a43208043b6152017b5170061ddbe801bd07ab929d1b007a65bc77a1bc07f070a41db100dc96705dec190ed974829d0c2010bf00a754104606ad31936cec1060f4330b85ce81c657707f1070dc1b290bba5c642a058e92840077e8277076e071d42ddde9fc51c41c69009cc1c3406fe8182477d06c981cfa739001dc1c2174ebd02c2e5dd019671018390db310804010c4141141df63ea72d073dc1cf577a7ff06fdc2cdda805b121dc41da6078d01e3100b6431052068dc02d0c4c13a8081df33e76a5073d01cf27777f47fc06fd01970767202c07006b9db09b00325d4812b6070f1cbc1c3a6307657e6477070b01bf206bfa9725ca81774063d65cacc6c123f016a9dc09a06a899dda1da81d7f062b418af068d41877068c4182ffed9639041c303a206a912c0b065901c3c7e47b806be8196a6be 0x107aa81e4b8c27ee073e41c7b49ff81b37074bc1a3307ab807fb6350f8072881e2a793c4c841bb007aa4b881e606317f57b77b83fa3fb06ec8b8d0d8d062e92cc7f1ec40190c5c107c8c1b654ea07cac62482a82ba07afc1b21060941a2b068b41be306bf489088cff019ad063cc18e30e700b6315058c6d42c1932b50b04cb10a4c42813e20708cf8c00729d8bdfbdec41bac07499fc41cf44625f1067f864a7065e818ea063e01c22076810f52a14ca442c1001822a95db3b06d94c864127f075f0062a07c85fa9eb01ba707485fb01cef076d419f91e4065d41bfd4aa43843943a06eac0071f08a58a5fa5eac1ba60cb754804e84fb41eab06f9c1b23066ec2a5d4acc6c1067d81a241ee07ae10e81d22063e0fac19bc06aa0ef5fe01dba3f6651b30b040625079e5f9467ed071a9f85ef41b6400ca74405e9c032a510100a742304ac128018f51f106f841aa3542b30b04fec0220620079801d31073e4036a1c010a85408041eab079d819f306dede546210a041bf4065a81cac06cc01bf05421af47d2eb062d807ba07bcde547320a069325ce81b9732190407b62b50bb071941ded077edee1d0f60a9741804895de81ce20076412047b81def7ae07b941b670788c1cb9071d41c3b06ca418657be060fc2950c201078dc1cee0a8430804c00a9756041e6b1270c2a550a01067bc1af3) (cond (Nat.blt j 27) 0x1076f84d01cbe060c4a060a5fcd0ad2a50ddfd0182b074c01de02e7079981e94b4cf41e74701d245e00b70ba063d8032d918173d0cb4308048912901af6077f91a0ff4b9d2841ba06e27b915fa9a901c64066e81c624e74e8752910b043062a4bed4914987f02062fc0073b9e8c182f1419227ae013a1cbd3b14900077f01dae529430a04182c0f1073ac06697bb6fe066d13a41c3c00182e06098c989a01832668304ac1cb5078f41c5490cd01e6b4c1cfb0739c1cad062dc9e018304e407aa0607ced2815854c8014840810054106041cf526d77b0054300041bb000d9745041f31068a4ded6941b7506cfdae139818e97ae1666f97274fc6f24e44b2070dd2d419b5001829060841e20263663072a0182b076e81f23076a01ea31c1ce2062c92fc18aa273126072c01e3806c4ff32f07998e073d80194844106dcc54a60639e9532cec14763786b57ab7244f90819ac070d13847a9bd9688ccd38ddd4006098cb1eedec899ccca5d36cec177300bed8f81da36a0079f81bfd06ce47067c41a217b057f330067e5afc00608cbe98f44801caa078c81993e4ca41e60201a42847076a85b8029d50c100ca75405fdc1ca00608c1e7b076809a19f5be818e006fe81b36067ba152586c17ac0a5410804cb1906cc2c1061dc06377fd07b0630fa072901e2c0604f3323078ebb63edac1073a41bb1 0x14773ee06fa01daa061d41db4077b12883654321905dd54f14f41dad47a4e947b0639c1cab47e073fc89d5c802b1061edac4f853a8edcfacb06fa13c418a4c9da65a041cfdfb65219055bc0061b0db1ab818782ae60d9cbc41c71541876073cc1866074e41c2907c891cc9d41ed1d01831394076941870076bc7fc1de7588a50dd84281381da84a12fe0087434052fc1f7547f77e06f84f9d1d10078f4a071ff2536c6c1181b780065103048a41e3d4aa0097513054cf2576c6c14e183c952a0402a6061c1034186e073ac183e301d7d061a01da7074c41c2107be90d88428106ed81a7c109d12f92a60f250a814a413700a8cd28186b073a0183b241d7a061941da420ea41b70078e10c9946c13a44bb06894ef006a133f2c8061a41ce6060e47078b0bb41d76076e81d2c06ff01ef507cfc1c7806d9019f8067c01b6e241824466467071d002595001075ed3e594ec42c14b2743910b0419a706eccbbc025d484176f078b919594ac42c13a2001a7006fe01b3e7fd001eba075cc1ef2069bc1c7106d8550d842c1074802a150e0106fcc00c1f6808006250182e019d4ccc4e01ce2079a81ea007e671060d41de238182d7f74ad42f141ef8070d01b700e6068a01afc7f046e0789908908c01508081062d418a5529641a0650acc2c16dfb83dc1a2b00183b073a0183732f078b49c59c41ce9)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x106fe4707f85dcdda9495d8109432a14e01077b018adc8da75a0432150e010c985da74a05488186e630061d8183832d0018a56e70629c1d34071072c9dc16bc19601ea061d569c186d56b075e8006291b981c01cb11c1e33975a64b044e41d723ee062941d32071c150dd82c162f7b209db58c1d9c193d5a51e75a4001d3c6e30628418a3074c01af82ed075b81ba6224a97430906e9d0c241546ec6e81cb6077f818331bc00b80187e6e006a067062a01d25061e01d6b070ec1f34066076dc8c418a2077844062801b6306ddc18b9074b41e3107dc52901bed3f94f9767ba5321904cc25d294ec11a6060b15f81ab522e00187b2bd067064062941d22061d418c8b81d68070e01f314a2401cb2060e01f6e4a13f8081c6e281ae632e001e78061e8af1af019818c18a40748418744a106222d3c1cb1060dc1f6d4a0211992881e6732806aad3bc1ca3330078b4fdc1bf1061e0183f06aa4aa8dd4bfc1c7f0759c1c3707cc0a8c1daf061cb7190c24106c076c8187d076f092c32d0ca0132b00b4303049f1d0e982c133e071dc010c41013250ab479074909f3fb69824101ad41f6b072a0ec002b4061f9ad1e6c187c073e4186c681dab061d81db5401be506e8534ed3ee4b8068dd2901b7d0018712b36b375a061ec1cf8061ad1e59078f8bfc6072a01aa24e6071e8c9c1f3e478224060b81f64 0x4de41a6000b6421041c65c95db4b042841c3c6e907ad8025484c107fec1cf1062854e58428183c752a041c0197722a5642272ef075c579007232018e507ba01db607690d581901e705af7e6064f81964065d02a1d0e01063a81d67062f818ba062902061f56b52892bd4e5ac819236fd00c85c842ac1f41c341390085434041ff50064315041c30073d01bbe27a7f127b085320805dc5bddbe2e9d506416f800bf018ba06389bf067a53c2981e01c2d078fd7903076bd88c25a87bf065dd780ccc1dab061dc1bbb2b366407bcc187307bf41db900bedbec1e703c1e2a77942c76e061f4f8418b307bc01dfa2b2341ae400be9be81e6f3845e2078a4d0a4076070ac19357bd643b10b05ddd0a81cec76c872db1b04187a2818b0077dc06f72f7062d4a601e640a1073070a055ad061e89f58d018af07bb01df6074f10b0c907c41d78062e48114c4192a85d974a05d0ec42c15bc073a10991fd0a40062c8bd01f81c01c255aa541e616311c1877062b01d394293211ee075d418b60709c4b01d73324326077cd0dc842810ddec1cea06ee9f941d7a0a5320805d9802f176f4227650c1d78070800062d9bc0bc01ef35f71312a707eb01ab9778a3c872a0508000759cbb818ac6ee3c1e3b07806a06ffc1cb907afc8bcbe01c7906c9c18ae2818b6075e4b074eceb4fdc1b23007521106e9d48641) (cond (Nat.blt j 31) 0x4fe0e881d220a007ab1438182c6b2060b4c067074c880818f706ac81da4062e8192707a900076d8cf9cf83a01fc1eab4cd3f73a107484182b6b1060b0b066074c4e8d7f402d90cc106f91aa13dd9e81c01d2852224eb9aa4507fb81eee07a801e7e52187ca94a057801c7f074957f00250c801729431a041da74ec7be5334ed4e84eb001ef600dcb130418b37fc752cb1b041aa2074801de4c7da94a04073520f8c1f24073f97e55f41de8076d81aa4063dc2a41e78074a818b001cd19c419a70668c1971077841db3079c4196d063b8031d488106aa19fc1df2062b82d81d2806fc96b029c1d2606fe01aa267b077980063c07065073079fc2f018b4063a81db1075dd19ccfc206685a94406f076e41cbf01cc418f7063bc1c819018b3063a41d7646633e076c0fdc1f26077810e82ec6004320404fa4dcc1cf35ac375617b01d233fc33798543090439da89084cfee5d0c2417b1007432205ec5da1ec89f0032c063d818ea72c0b60a8070f4282159ed51063b81e2d295951954c15bc31a03eb076ec1db9060071de0f1d0a81065908b935e7073f8cc92d4032a063d1ca8de8f063b01e2b2158c1a610c1c670b40a6070ed4b95b5ea01ac1e771a477d08b854a92d81cfd72448196b0018e7063ccca5ca4e063ac1e2a1d589e9c2cc2941c3a77c078e818f1075b818e146306a079d937b2524 (cond (Nat.blt j 32) 0x4c9d0428156c00846a4d1a5231eb06065a8eb01df1065d01ebd062d08801e390ab073ec1fec07aad1e938c18e7537420a041826073f17a999c1d7e3b2c76db1b054d018204be4bb0050659c183200e077fdab803919031d90e0100c4620076432040291842590c20100843f0d96438040190f41aaa00543c42700443b0096432040081eb200490200de4193f064ddde419630f5072a9b5b14b71840c183c0a10638d2a81d6c081f72064c56f01e78076f98d52b52b9194e81fb548d2c1fd00378778143060ec18e2fb643290590a1a19c18a16bc4843cc1ca8075881e22063e5fac1937064941de4063f58dd6c56c803760d80a19c18f4063cd9bd89c6e96b84803c81ca70679c19e5066cc1df5079f4192e00c8532041e20063ddfa5ff018bf01dd161b80fe081df33c19e30759c1f00373077b019317730fd00432060418d45aa0788402ea5dc10a1899a9888192b064a41e3a077f018f37ff070d01baa064c41d3a0094305041dbd00a97450402a5d1c15b60097402041ba2062ec1dee0074301072369d281063801d2c0c84328041d3f7a506cd6e9cc824127c84da73a06ea10c2413266af001924766064b01930366215f81df51aa63063f0f0077941de100dca960419b41ba37507ce8ea986210d74328050c0dac0365d1c17f14ed06ad37250c2410a72108069f250a8101cfc1efc0e9 0x10020d800306300228009e00415738a64279307499a60d24f7120031163428a207de41f65542b10b053144595d4756a697fcf754b4a0018980a28004e70a106d0790ac0af0665e1001828068ac007f06a9804e40756804e34a8013881994e590a81001bc1b7d012fdc5e8002998fc00a5641b10b0400a05e601e5b901f071c000a0075ac007cf5432190407f7077a800665bc00195edc00645b901d3e2001d16e803f162a001a17ac00675e201d4ac066b1978d2419b87ee06c074839642a054985a949c1d6206dc94a327699281072d5ab3276d5281078e18ac1dbe543b10b058a41f23080153547420a04015080010033e65aa00307dd800828750031c1a57800081ee30020668c00c1eef00207cc00091f019418e600197b351e818c191ef53ec193f065f41e2a0818f8074c81d2e5b567d01430855f3bc4797018def0197a064f8197c078a41cad4e5064982fdaddaa5ad5ff8567867c3e35b4076ec029904c13ffb6906417f597da43a04041e6c1976072a5ea15ddaa4c06abdfcc008f67c003073e400d1cdc063e401185eb003078f80081eb5002065a4030196e5d1b819767b04123b046d581e2f077d4197807b852942bc18b800c9754044063cc03261401078d51e81e2f072859a81970073fdbd418e9063e02f418f5))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
