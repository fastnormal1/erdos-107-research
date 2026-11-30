import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,true)],[(310,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e81d90c601004e02d50c601004d82950c601004d02550c601004c82150c6010039c1d94860101c00fedb50406803b6e9410039003b2e54100388032ea441002a403aa61010029c036a608100294036a60010028c032a60810028402ea6101002d8032e5dc1002d0032e5d410028002e61c41001f802a61c4100000027c100edb650403c03b2d94100d00dcb610402c032e984100d00ec9650402c037259410029803ae58c100290036e5941002881f4032e59410032c008e001f81e4032e58c1001f002ea59c1001e802ea588100500ba862040540326184101307400b98610404c0325d84101107000b97610403c02a5d94100d00a97630402c02a5d841001ac03e1d841001a402a1d8c10019c02a1d84100194b0098765040063240261d8c10000000fc100a9852040100261d5c100000007c1009875304044032e514101400b964504068025d5141018009754304058025d504100300a65450404800000bc10076542040000008f04032e4d4100400b9635040000006f0402e58cc100000003c100876330401001d50cc10000003bc10075427040440258c80101200b4320040400250c80100e00543200402801d8c4810080076310040180194c4c100d00642130401c000043c10063215040105004321504008800500000ff04010c840100000033c1004210304000000bf0400c841c1 0x1cb64219040272ca64219040070edca609040179edba609040228177edb9609040226221ecb96090401e51ffcb97609040225cb8760904016fedba4090401fe1f9cb96409040060edca309040169edba30904073b718c24100597b6d8c241007d07bf2e58c241007d46ee61d8c241014edc43090401e9cb9430904016bcb643090401e5cb952090402271e3cb932090401e1cb951090401bfcb94109040161cb64109040227fec3109040225000005f07b70c42410088b6e8c4241008832e8c4241007f86cb2e4c4241007e7b1084241007df2d084241007d7a9084241007cf29084241007c725084241007bf1d084241007b799084241007af19084241007a6990842410078ff8c8424100787f0c84241006ffb0c84241006f72cc84241004fc3faa6201004f43f6a6201004ec3b6a6201004e43b2a6201004dc372a6201004d43aea6201004cc36ea6201004c432a61601004bc2ea61601004b43aa60a01004ac32a60a01004a42a614a010049c2a610a01004e41d94ca01005f02e50ca01005e82150ca01005d83718c601005d02e98c601005c83658c601005c02a58c601005b82a18c601005b029d8c601005c02e50c601005b82a50c601005b02e10c601005a82dd0c601005a029d0c6010059825d0c6010059021d0c601005883190c601005802990c601004f82590c601004f02190c601) (cond (Nat.blt j 3) 0x100aafb6e9924100af7fb25924100aec5f3b725924100cd8a97b6e5924100cd0cbff2e5924100cc8cb7b2e5924100af49ffb6e1924100bbcca72e5d924100bb7aa5d924100baf2a5d924100cafb61d924100ca72e1d924100c9eea1d924100c94baf261d9241009bfb6e5524100be7f2e5524100bdfb2e5524100c8bb25d524100c80bcf2e5d524100bfbaa5d524100bf32a5d524100ba7fb1952410032af00986530402e52ee2e9cb96549040130fedca39040239fedb63904012cedca639040235edba639040267fec9639040265126edc96390402e0feb96390402be22dedb96390402bc2b7fcb96390402ba2b5ecb9639040265227edb8639040267225edb76390402752afcb97639040273ea976390402b3cb876390402b1ba876390402af275d9876390400eefedc4390401f7fedb4390400eaedca4390401f3edba4390401f1edb94390401efedb7439040279cb97439040265c9874390400beedc64390401e7edb64390401f5ecb643904027426fcb9643904027523b987643904026bcb95439040276cb75439040274ca75439040272ba75439040270231987543904023d1e5cb6543904026423fecb961904022323dcb97619040263cb876190400a2edca419040237cb9721904023a235cb9621904027c07cedc421904027a231cb94219040278fe64219040276ec642190402741af 0x101295d658ca81012990ca1e50ca81012921650ca8101289d650ca81010fae570c6c100f82d970c6c1010eae530c6c100ef2d930c6c1010dae4b0c6c1011f590b0c6c1011cae318c681011e650a8c6c1011dd90a8c6c1011b14a98c681011a91cd0a98c681011ba1e90c681010cdd524c6c100fca1ca4c6c1011add0a4c6c1004e1ca594681010f8fb21e58c681010f21658c681010e9d658c681010e20a58c681010d9ca58c681010d14a58c681010c90ed0a58c681010d8efa1e50c681010d1ca50c68100eea1e588681010a94a18c681010a10c50a18c68101098fcd51d8c6810109149d8c681010890ad09d8c6810023fb0022a40023f300ff5098ee55098c6c1010854990c68101089086182c100f9150dd82c100ff9085d82c100f8151d8c28100fe90858c2c100ed0c8ffb6e5a4100ec8eb7fb2e5a4100ec0eac7d3b72e5a41007cbb72a5a4100befb6ea5a4100cecbe7fb6dda41007b3b729da4100bd7b6e9da4100d947a3b725da4100d8cbc7b6e5da4100d84deff2e5da4100cfcde7b2e5da4100cf7b6a5da4100ceff2a5da4100ce7b2a5da4100cdf2ea5da4100ddffb61da4100dd46dbb721da4100dccaffb6e1da4100dc7b2e1da4100dbfb6a1da4100db72ea1da4100daccc7b261da4100da4cbcd872e61da41006a3fb72924100ac7fb6e924100693fb7192410068bb7299241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1016821fb29a81014f2a5f71ac1015f2a1f71ac1015e958261f71ac1014daa5f6dac1015daa1f6dac1015d21f729a81014c15aae5f29ac1015c2e1f29ac10159ae7299681009f21ea59681015aa1dbb12c1012d36e7992c1012cb6e3992c1012c36df992c10158a1db712c1015969d7712c10158dd76d9281014e54d2e5b2d2c1014cae5f292c1014d54c2e5b292c1014bae57292c1012fae1b252c1014aae5f192c1013da61f192c10149ae57192c1014c6dd7192c1014be5d7192c1014a21dae92c1014ae9d6d92c1014a5d6ea52810149dd6e99281014821daa52c10148e5d6992c101485d6a59281013fd3821d6592c1011936ebb0ec10118b6dbb0ec1013c6e5bb0ec1013ca1db70ec1013b53a2e5b28ec10139ae5f18ec101392e5318ec10139d38ae5b10ec101382e5710ec10139a1dae8ec1013a5d52e8ec10139dd5298ec10129a1d258ec10138dd5258ec1012f128a1da50ec1012dd2cae5b10ac1012c2e5710ac1012bae5f0cac1012c52b2e5b0cac1012aae7194a81012a2e7190a8101396eb18ca810138d292e718ca8101386e318ca8101389282e710ca810128e5ae90a81012eea2d8ca81012f25ed0ca81012de5e98ca81012e19690ca81011f118a1da50ac1011821d650ac1011e10fa1da4cac1010f21d64cac1006910ea1e594a81012a50e21e58ca810129e1658ca81 0x13e11c8b0823e53824a2ced402d8857b17b93c52fc1dc1d403fb29010fecba804b2e02e23f83320eb4e54e966b53f00dca6504dbcac42e9cc6013bc00a96330489ae1f192c12375310db821804029d0c41b8ca42a04eac057b33a33c13506b4bd2f20e30db87180436e1d6012211373a80f9009f4b9c9a9760bdc2a94c04d821d4ca01244131ea9753907fa990e414af017a49e4b8d350dad3d0c4b01c9ed5a83f7262012a4449f12f46ed52a61c2e5d4a01b8c975a048f42e148601009d0af8e3cd993bc74ab00fdca4049d4c2771b40fdcb88042ea5ca01b8ca97a048942e1c8601016f89b8ae0824d813a4727253327c2c8dc2e5d0a015ef2e71262a1eda9549042ea5d6010ba9528046bc88421d48601016e09a0ac96d803f72d010fdb98804ce002618cc14e20097633048b4af93dc7c43f72ea010fdba78043f6ea2012a70fa8718042a1d0a01a8fdc6a044c4dd139ee9f192c1014ebb6ff2ac1014e36ebb26c100a8b6bae6281016a54d36faa62810169f2faa6281016976baa6281014bb6fb29e8101583727f9ac1016ef6e7f9ac1014a3b6ff1ac1016df6e7f1ac1016e21ffb1a810148b6ebb1ac1016c54836e7b1ac1015813fb6dfb1ac1015bb65fb1ac1015b2e5fb1ac1015aaa5fb1ac1016ab61fb1ac1016a2a1fb1ac10168d3cb6e7a9ac1016855f32e7a9ac10168b61fa9ac1) (cond (Nat.blt j 7) 0x1411c47b83b42a003e1d50100a8754044b8a482b1384de4ca439c50e90be0a81d0957816b82c0cdc1f83cc1fc912c0a9721807193f8ec1c97e32b054f40274759642a053a8ca002038c2e028bb25d0e410f3dbfec9a043ac032a4205a526f0e0a8b975a07b2ea5a410dcba8804032667637006a00dcb8404372e16010dcb878043fb2e20100b9852058851b4fdcdfcccc4c0025d84c10bd2b92ad2635b300ba971041bdb88ba02ea50a010dc871804372e9e010b97318042bc03b2e941332537314bc03fa99410a01ae0a32e00631a5d298ec1ecba63907fa98c2410ba642804bbc02f43261a900b975204372dd6010625333705a557f57987ba64a072df992c13ba1888dc7800732b80a33a900ea94506a5f98ec156a5f992c10765792b3593ad3cca19a63f990c241ea643090772bf9ac187ca64a04006b3a197c642a06a5f8cac1193c82e003f98d4100fe403190d41357a9c00ca63204d0dc97580402990c4134fa65f290a8100c9de50eecd84390a995d0e2f530bfcbf562f75224fedbfecaa041dc3f6e06013ad2e92341fe06506f00ec63504a87aa5d0e41a97c64b0421484201ec643090539c85d0c281a97c32b042e5c8601018a56ac518700ba973049e0e8d3d9d1f4019c516275f25f44f94f34ed2b80ca73180455a800b8754042e1d4a010db9758049ccdf981ef00bac3b85373 (cond (Nat.blt j 8) 0x51c4e802a5d4a01010842c875254b34393e93e577a3a066e00fecb4041802a5cc6010a97428053c03fae6201b97ec3b053908cc6dc3f54c0a0fc5e30fe2af0a100fecec41d020ae0b00b14a72f400df8fe9b801cc021509010aa06f4eb2681670610a52108042d48420155ce528d1fd6995d44983f6e5e0100db9840550db974804b944b616590a813320762108044e54a13f8a5e934e3ee75a962a0436a1d601168cb87439044898b948c03b21941dbfec6a076bfb2281a7db64a043f69d601011c4036ea5410e36b4eca96390405bd472ea58e4185a964a0403e33795f42ba2bc087210805ba96f436e6160132c37ba5b972a04b0dcba58043f6e9601a8b972a041b01a42a0842010fecb5804ee4c92d7260a8101afd2ac1a9d8418402a5d5011240e34f646016d2d7a4abcac4d90dc802a614011210dba85805d06582c110372616013b26310e33b012c0a87218051f47b02d42d000ec67013b47e0cea83943842a1d06013ad01ad9ad0026180c13375b2009760304ce8a952807f439c2e1d0a010f52360af843960b041e179c6bc05f85f65f43ef3eb3e11e06bd2039038d2ec03b251412792fb075210804753a208e0bf803fe6700a82803e195016a51d7d17c97c0faddbfb12813bc00c964504ee43fb26201535648ccf902f0bd4be7b250c241216430a0400a85218043e14860107f0e1 0x53dc7c9f99db44bde8402a18cc1cba7639042e9d4a010c2e02a594a012e842156d01e814b06e9ec07b54881a9ef17e14a81ccc9d9c42ea4ca012be4f900a943104afd4e8a2e7064087520804684361d4a010b52f92ed729641a058817857f4029904c13a5641a30b069930c6c10db942804998de15e54a5042812a33804255610606bc1232b000242201dcc1b427b41e04fb4f91227948caf0698006a06c3e91ac7771020214a4c6c13635f97ac00fb0ffd1a468c19cfa06cde841a4f986a546ff5a94f547d22e4b367a3b03b62f46b22b80b95328042a1d46010b8751804321d460100b95220436e54a016b86b253343b4370dcb52804372e0a010dc8528072d7992c100b982204e9c86d7edd0e582c10064303044a44f44a037190a0167e85ca64a047944a16a2a1ed92c11af62ca95c63b04fc869403ed4e332e668543a01d81f0e881ec5f439c3980505d960e7303ac59481d9fca94021d4901104fc1d10c50ac5f0d0d2f5998b80e81aa85ed03ef5211ab6f30e10dc97280528002a20a87528050b907436e5ca012cdf0a06952906c63a010c14891819f4ed9c47032510042f0e43c457752143f521640b059eda32346e0db87280400e10fecb7804916b2d9d09e84d43e1d4a014201bb0db85280450db752804036e5d014af2b267c12e17192c1127013f49888550c2811250030b44b5)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x129ef18e14a92f8af4abdd8cda48e899003fb19414179c3a088ce9003fa98414ee76d7690f5fa64309043bc2ec78c183185ba64a05ce5cccbdc029948810bd2fa72c1a50eeba5c64b0436e94a014ad62f338943a60b0404f10a506879180183d0610a106918182976400b974404365d0a016312a84795633a60656c8650c281fec630904da80060a13b02811bc18d942f0f8224701910e42a90ec1f0019509c16fc06189784c98bf83a198d63d6f56dffb190e4166400c643304ce0a8836d90a016888c2dc3a1d4a010d97318058d803b29141009753104ac4025d0c412ac0feda8805c972990c241da9ec6b0469836a54a01272a95b63b05ad404bd07143e47343f4200e91f53b46ec72a7267244f52fed96ec4b042b0e42737d33d12a482a54c601219530a053f05ab2ea552416b04e35ff0ba65280594e902c1001a8eb48658c2810c1e8b19c88dd8ad07012d14b01a0183c62653c3334623485d8c281417630a04036e608134e983a1c8601201b835a60ad075fec430905bf0ab800627e6219540a04365d06010db921804990d893fc07b05221fd5fe56453c3375320fed988047a5efc4521630b044009542704195757d5ff0a401eb13f9a5381f952e076333214f81d4bd5ee15e17f90b0025948810d9652804de418b65bb0ec10e20a87208058a0f8ce954590c281729510a0407a5435 0x49f068890ed85280586780a9642807f2a58e412bb73717cedfcbaa05cb8cc2a5b70ec16e6467527641a043a44f03ae5ca015aa014b430e65f14b801e9de8d380d844ad0bc8edfcb8a0405b05381c187c061e9aa9780eddad82c42a10a401d948010b442c067fed9639056c97c803b661010db6528043b61ca0163333a1307a00f8001838060d94c83993a0014840c12a42a376247442847e4ae4a8732476544f43bc9a5ac4d4ed12a2de99e904b8db0d901f14dd4cdcf1c90194813057f12147c17f0d87218054883b6146010ddf1de0dc15c54cc6fdc9b2ea5924101a9ff190c24185db64a04ae005662e74f67770ea951804a91a8dc82a56d92c100ec97fc325d4a017b100182b060a54942e51c890e34740b507527747c2784a24a0301f41f850d7ecec03655060122f1599984ae3e13a107a5c05230609c18290b74a62764a027547a292a57d4dc83c91c070e1a65210904bf71948424107a07107912d0f94700b17767740fe33c67b2226790616e05ed65ad9ec65a05ce4b2ed0726700d9532804ac9eda9ec4b05bd418018400608c18210b14b326f47427047a47c72e7bf63b52d4e14af2e02b276636c23d267105517ac3b089c321d4a013a7075153c93c1dc5db43e50183d02f43807a038c773f7392fd00ca6330438cc81cc90c06ac3d08252d58dcd80a002b92c01c419dcac1866) (cond (Nat.blt j 12) 0x46a81a5aa50d8300cba7505cf44d50dcff47b1e9cfd58c1bf1085384fddcd85804f92dc584056516226a23f6abba8543904369d4a010854108076bb2de8172f0ea627edfcb7a04ed43b5d4a01016a14b18804f14f9a985dc18a8132063c818f46300db982805c8d9f402550801062f82a550a011350b600a965404183163637b2b667c4fffeca639045f20a5506813296681e767ca8b742a044988c55846f5de00134418898a1fcc70d9c8fbc4accff63b25e810b63be3ba504f4057e5f45f6132158983b9fcdb0f63fd7eb7e95245b65bc0fa0d86528043e91c85b4361c820106d13ad86ec4b043e52f03b5c843ed1f83f0057a5f25306220ea7ef5c3c8a1ba1303f90630fed858043fb61e011d9a84a9f953f96c0dfc3d03f91b4ae05a1bb803710d4113500a9635046d52ddbf91e53a43d91ec025d44c10fe0f60875108058d83cea1ed96c176a2231af00f844406c40062cdc817e5d4a4c6c14ed27b6220048d7ddf92176e528185d964a043adbcd1d1ed9f80763b0d6ec025d4881204a8c94e9c28c05213ba13a0f57be7e03e45f313b165a8db97a043d858c36a14a011a6a85b64b049e87e068d7a0ebc3dc3d4cf5ac99c03d8dec3e449800fb7b07ff761771928146f07d0f22ff1360d97528056cc05645ec1a40fa1703bd3e35ee062a0d7bd5e06205be5ea7372d8e18d8ecc021d4981 0x4192b0a85108043faa1601108bcdf76bb26281472985c31b05e880606bdbb51a8da53d99f4ef2a3b25e81131439016065d9c95a85a8c193d72f468367fea963904ad88a216a58a817290dca85804984c00ecba00403fae90167a182d8dcc036a148122407b87a964a0763ae5e810d874280405ef1fb32800feda40490eda858059a429088cd945060b3abf2e2811fe017ac5fd9cc7dcc90192f7215e700cba8704d887ec3aa1d6011fb2fcb87e64b0418274f5eafeb8a05db59b50e8d987f43b69d601002060f00063a818e817857a0ad38cdccd9fd52ed4c55854ec88d4bcb060e41837060d495f45a837962a060b50ccc9002e5c8810fa2ed52a0dcb728056e0ffc6e86f468a0add4681226a8b952a049c03b4400a972204c94029d48015780ec0018e31ccc14e825a12fd5ed06098e818b50a1ea0be80063896f05c03060bc60a54b31fb52732f53952912c17a1ac6243f762a5f43b31bb078060a43cdaa0dd403b299413a61337ac7aa5a707d3365ab7b20018e05ba57016e10cb54dd4e5fbc28c19246b84650b42e41b92fa0761b35b057e3b15766a000db9800531315221fe649a56a5ec15e44f9181acd7d9eca7a0405b753916b0a0063ec18f966163f7661f716d0676001950c416b46a80741601a51f53c5d0036e54810097520041a54a59068100d975505af13b4036e5d81068)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x11380d86218054903f83ec182601ba83b6a1e010eda718043fb69e0100a871205cb1cb9796a1b712c15240a8621804183386db42a0403f24d410ed865807b7f26281011ca9f6e56817764f74f95bd719520a042a1c4201007e428818ae671675065dc18b26a93b31ff27600a875205a5650687bc07f0ddc9c803b93cc181fb1d65886812e226c69b56e001fc18af062b59e0deda8818ab672065d1dc819b50db932805fc14b99cd1a29db712c174029d89010a7621804498af5a2670a72108069761ca81579017c41e030629018a84a467d2eb12ecba9439050dd4ecea000761ed5bd6396b16a7065b41923063cc18b872b4a83a72e22e153477176f339065f4197b6e36e16bd6bb2617e826527200dca950403b2a5415763705850f047a2c1a44062e03aa5960100eba9104ee81b49c418c7f43dc1982f419405b86344a376a065e1af9af0980db48f1300ba877051d83b0195e066c1cfdc6c02a5888100ea9670403b698c100ea6420418ef85da62a04190eb43c08fc2d9d3f57c05b106a62d1e16ff47c37b5286b523936606584196f7bc56c2b523600a542405ad819702b57623cc4819ce902a1d4201759210a0480da991f467b0a5db92a054d00a5db64a061f6d92810feda58043b61d6010ec006ddce48d4cd818625302397a9476016e0ac88f40786d5bcd1c0dbd3f1a8caa401484081 0x53f489c7f406e512267b2790620617b70096422049d019f43242f23e4061dc1a353ef7d800852120436a0860115dd1985aa08caa5eccac16b13711a3208e4032d9041060e87dd1e47c8365c86017a73e101af83ed9d1b68fa5949dc18f4bdcbf9ec018ad0f20eda828047f19e463836590a012ea3bc0d852180436ab4ac36b7a9a8b642a04063c06599dad8e19d436dd0a0100cb74504186a7bb068c13097532804ae4ae13b5df94c401d50c41064a86a4edcce95f15a1dcc187a97db42a0403f18d410ed975807b67f1ac1003b58d1f9823b02b85a91690af01d858b8193c061b98fd39818f02b2b74c63b051e5ff006ad0ea26173f62c2ed4a047a0658003b718417784e3859742a04025d08813aa32b23a068caa36e5681060ad390025505810095210047f55915806ed8dc06a60e323a3b17386252e609de019b3064dcadcca818caa4c9d2f5db95fcad06f56cc18e5067a9ef1184182c4254f90e12bc0018f2063b9af5ad4ec00065b9bc81b018ed063ac19b66b46b26ae7b4274067dc506a0dba87804300c9431055fd7d4bc002350be0bd6f7063a9ac419b37b1067d018419e06af0dc932805bb836e5c6016ab4ac6b1063b1b8c18ea6d5b829d486012f6007521204183006198bad5e802e50c417f4526430a04be9320036a1c0107e0da86580436a1c601cba864906a1accac15eb) (cond (Nat.blt j 16) 0x12e10637b5064f9b9dafc8129199f1281ab1bc50cccc02a82a53889909b0036ea0813ba3ad6253e23bf110fc196f009743305fbc180cd2e3190a815e96ba23e00af4599f7b1064e9b8daec412500dba52052f48c17fc18660a50a4379a5b872a04cc002ba068b0ae5af058dc7ae064ddb8028dba90b13511e5a942892ec8f48b97f41864068cc347e3373745afdaecb8a059c0196443847f37636732e36601ae8584284281a06799fc9ba1bf8a0cec9c8173666296d90a81001a286b813f2b661ea819336bc067b01fc1f819e47f000ba64304029908812aa6d90a816e342530d47267e3224b423666e060f4ebcdaaeb190a81ba9c64b051dc834193c3fd00a921204b80d2682c8c002af6b11386f545e8c192c6b54b022366a00dba9104182c4fbda9e64b0402a508810dba4280493a736285a942a0423f60019fb2a92c183377d4686746b93fb2f806499abc1c802a5d4810dba758041bd2a08a91b419322b76a32275aeba4c63b0436e8860121a430a0406a512c15ddd8f9acc1b0df5bac036a15013300da52180696e50a8101bada844a09fc1a019c8eccacfd9df5ac59a8199f385069a018217f7068e82ac1a2a11aeea5ed92c137a1ac1fc0602624a320fa8967a5af1fe00cb63104027c77a6670647ba2eb0d3fdec07fc192b2290f7009eca0643f27796660637b91a70cba836a5d601 (cond (Nat.blt j 17) 0x1060a5f95ced5b9698183f2e50f32e7064b819ba2ae52a066910f51bff2990e41060e13c65ee90a812ed0b752e001a3b70ca1f0c031d91c1064b81aa73764bd2a50ef73d56a2aa067d86e54b019642eb73f4ee001a3920b258ac6112f0025d09010608dcd4afcb9c025c8481006b01a3778c8c1a750c8256f92f4fdd2ec19b45a646e47a06581fdd4c874e24ac2bd97a642a051c80068d06a81a357153216060ec6428049d065bb4ba3f44b87360a920cc8031d90c100764220419af062e075a1469475064ed4b403fb294142a065d98c90a018a546d46b43527856a065c00546941a305d02fc4c032590c15b64b53ef4b37310ba875805d8019eb0648dbd81927062e818b86e56b50da9428047279095f10c11c01930528566426065f0197262e424062851a49d119c02d8842e9d0a01066912b69d318ec172653900ca97504bc4adc19345be061ec9d1d0e982c100a062cdaf819fb4f64f44f20ec97580429d1a4196b97ba64a0419e8b7ca64a07f298c24126d4b64f42b30050dbe801019b4006068d0018192c005064b40101930003066f400819ff001a38068d9cc9ba05bcb982bc2b81a018707ba6f66e44e74a54a40658da850e09a5ac5aadbb0cd4d12e2712c73e03b362b3e83e529ca119436e10a01065d072f57f506633a151948618c281218430a0498ee1318ec101cb5b8c1a3316a 0x1003083955d400c62a10030700e62b9003381a49e40148794f4015322600506000db8520400dea1294015c652dc011b0692fb004396975a31b0400907200057c0328c4c1003251975c31b04037c6de281841ab01c2d8180b0b3413181970065b803728d41a96ec3b058e419b92bc00ca9670418372a6063f55812ac9b47db63aa5e8100345c8800d64ed00254fb800c2b1c2c18725b773f063e04d829000818f50020aa68fb000818af002068a400c55fc0035499c01424f200549aac01828818790070a1060d8025ed4f84024193200806588024233b00907f23c00807e4e2007363060c401989c014183500406bb800c1aef0060766a90050756a200472c3b00041e43ff0031e31a70021e24a500ce1e901b81bd344612034aec1870068cd5ed6cc186c394dd4fd5cc193b0679c0190c1c14693a700a640307f29902412e1feba409053ed288c2f80e2539001a6706e77f06a1bc383064e01af2327064f87061c5ebc19ec3ab092dd7804061853b4ca1a800069981b41a56bc1935061c01ab034032591c1064d81af03256ee063d4c98ff0183f6f2660001a819c6e002a590c17a5061b419e85bc87ba65a04183c665006d97a108939c032c0f44a32af52d01ddccac1884181a26)))))

theorem ok : empty (outer blk 18 700 19 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 18 700 19 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v310 : CC8.value h 310 = h 1 3 6 := CC8.value_turn h 1 3 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111, v308]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 1 3 4 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v310]
      cases h 1 3 6 <;> decide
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
