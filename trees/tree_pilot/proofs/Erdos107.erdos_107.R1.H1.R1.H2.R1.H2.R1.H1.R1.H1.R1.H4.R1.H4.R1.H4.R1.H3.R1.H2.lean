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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,true)],[(310,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4032ea501002cc036a6101002c4032a6081002bc032a6001002b402ea610100298032e5dc100290032e5cc1002a803261c41002a002e61c4100400edc67040000005f0403b718c100000027c100edb650403403f2d94100b00ecb6504024032e984100b00fc9650402403b2594100700ec961040581a8032e59410032c009001206600cb9630404002ea59c100e00ba9620401402ea188101600c986104050800b98610401402e9d88101200c97610404000001bc100b97610403402a5d84100c00d8763040280361d84100800a87630401802a1d841004440261d94100000003c1380261d8c100400cb957040000008f04032e554100400a9856040000003f0402a6148100000007c100987430402c02dd514100900a75450401c025d514100500875410400980000003bc1000002f0401d9508101f00e64350407403590d4101b00c64350406403190c4101700b64350405402990d4101300964350404402190d4100f00764350403401950dc101800743240405801d0c8810140074320040480150c801001800318c4c1013780190c4810025c041b00643100401c01d8854100b00742130402001cc85410064c018c844100418010c854100244000000cf0400003fc10043210040240298414100700a610104014019041c1007007310304014000043c1006310304000000bf0400c841c1 (cond (Nat.blt j 2) 0x1002239009bc6e479a61d84241009c7fb0c4241009bc583b70c4241009b46e32e4c4241009af2dcc4241009a729cc42410099f25cc424100996a5cc42410098c6da61cc4241009848fbf98c4241008fc8f3b58c4241008f48ebf18c4241008ec8e3b18c4241008e48db718c42410041b400b6535040086fc0234231136cb6310904023222ffa6310904023022dea6310904022e22bca6310904022c229ba63109040086e00229226160b9631090401069002194d410021b50089088459e618c42410021b4008847f859e1d8c4241007c399084241007bb19084241007af98c84241005a43faa62010059c3f6a6201005943b6a62010058c3b2a620100584372a6201004fc36ea6201004f436a61601004ec2ea61601004e436a61201004dc32a61201004d42ea61201004cc2a614a01004c42a610a01006b03690ca01006a82e10ca01006a029d0ca01006982150ca01006a43710c6010069c2e90c601006943650c6010068c2e50c601006842a50c601005fc3610c601005f42e10c601005ec2a10c601005e435d0c601005dc2dd0c601005d429d0c601005cc25d0c601005c421d0c601005bc2d50c601005b42950c601005ac2550c601005a42150c6010019803fb71410019c03fb6d410019403b6e9410018003b724c10018403b6e5c101f00edb950400b400ecb950400b200dcb910400b0 0x7b6ea5a41009dbb6ea1a4100ad89d3fb6dda41009bfb729da41009c3b6e9da4100afffb25da4100af49a7b725da4100aec9abb6e5da4100ae4afff2e5da4100adcaf7b2e5da4100ad7faa5da4100acfb6a5da4100ac7f2a5da4100abfb2a5da4100ab72ea5da4100ab3fb21da4100aa88d7b721da4100aa08dbb6e1da4100a9bf2e1da4100a93b2e1da4100a8bfaa1da4100a83f6a1da41009fbb6a1da41009f3b2a1da41009eb2ea1da41009e0a97fa61da41009d8a8fb661da41009d0a87b261da41009c89fc9df2e61da41007fbb6ea1641007f3b6ea1241007ebb6e9d241007e3b6e1524100a872e9d5241007c7b7250e41007bfb7210e41007c3b6dd0e41009972e5d0e41009dfa9d50e41009d3f9950e41009cbb1950e41008f72e5c864100b87b250864100afc8e72e50864100af7aa50864100aef2dd0864100ae7a9d0864100adf29d0864100ad725d0864100acc8d661d0864100ac7f990864100abfe990864100ab729908641006affb728241006a7b7298241006abb6e98241006ebfb258241006e068fb72582410079c693b6e58241007947e7b2e5824100788683b6dd8241007bc7d72e5d8241007baea1d8241009a3fb190241009cf2dcc8241007b72e5c4241009f3fb184241009e8683b2d84241009e3fa984241009dbb2984241009d372984241009c86b47872e584241)) (cond (Nat.blt j 4) 0x1436754a63b0402ad87a963a0402ab75a963a0402a984a963a0402a774a963a0402a554a963a0402a854a863a0402a954a763a04027f3fa874963b04027d854963b04027b422754963b0403ecb9ca32a0403eab9c732a0400aca8b542a04046885b432a04046675b432a04046475a432a04026c859642a04026a759642a040269859632a04043c859432a04043a759432a04043c642ca1b0403bc987c61b040438b42c61b040436a42c61b040434942c61b040432842c61b040430742b61b04042e42ba31a04042d75b431a04042a942a61b040428742a61b04042642a871a0401be42442a961a04042242a931a04042042a731a0403ff52a431a0403fc842971b0401b4852961b0401b23f8842961b0401b03f6742961b0401ae3f3732961b0403f2429731a0403f0429531a0403ef859431a0403ed759431a0403eb529431a0403e8428731a0403e7528431a04008ebc01a03e3371542761b0403e2527431a0403ee3eb631ca0b0403ec931a60b0403ea731a60b0403b8321a60b0403e631a960a0403e431a860a040335871960b0403e0831960b0403be731960b0403ad421960b0403aa321960b040337543760b0403b6531760b0403a5421760b0403a2321760b0402a4fedba690402b427ffedc9690402e32a0fedb9690402e12f5fecb9690402bf2f3279edcb969040277edca969040278 (cond (Nat.blt j 5) 0x10138f6fb25681012fb73aa5681012ff6faa5681012f76fa61681012ef6fb19681008faa372d681014bae729d681014b2e725d6810028eeb21d68100286e321d681012bf6d7b12c1012b76eb992c1012af6e7992c1014832e7992c10129f6e3992c1012976df992c10148a61f992c1012876d7992c1011ff6faa12810088a9f72d281008821f72d28101491d76e928101489d76e528101481d76dd281013f9d765d28100da69f6d928100d9e1f6d928100dc21f6592810138ae57292c101382e5f192c10139a61f192c1012f2e57192c1013badd7192c100ce6a1ed92c100cdea56d92c100cd6a16d92c101399d6ea5281008ea96e6128100cea1ea5928100ce216a5928100316d08753280403344bc4b0875964b0404fbd64ec3b04042adcae63b040428dc9e63b040429db9e63b04047ecb9e63b040425db8e63b040420dc7e63b040421db7e63b04047e987e63b0403fddb4e63b0404e7c64e63b0404e5a64e63b0402f087db63a0402ee75db63a0402ec84db63a0402ea74db63a0402e854db63a040464b94ca3b040462b97c63b040468987c63b04043eb95c63b04043cb94c63b04046e754c63b0402baa97b63b0402b8a87b63b0402b6a95b63b0402b4a75b63b0402b2a94b63b0402b0a84b63b0402aea74b63b0402aca54b63b0402aa854b63b0402a843a754b63b0401ae54b983a040 0x127485c974a042a1d0a012f400dc0fb19d0c9803f72d010fdb988042cd2ec03194d4167a0fdcba8043f6e96010fdba88044cee97192c1ba8c65b04eb15d42a150a010fdc8580615318ec1016ffb6ff2ac1016f76ebb26c100ef3b7ee628100eeb6bee6281016df6eba62c1016d76fb2a281016cf6fb2628100ecb6bae6281018ad6bf6faa6281018a72faa628100cc2eb72e281016a76eba5ec10169f6fb29e81016976fb25e810168f6faa5e8100c9aa372de81016c7b27f9ac1016bf727f9ac1016fb6e7f9ac1016f17c32e7f9ac10169f723f9ac1016c76e3f9ac10169371ff9ac1016cf6dff9ac101786a1ff9ac1015b7b6ff1ac1016bbae7f1ac1016afadff1ac1016e2e5ff1ac101597b6fe9ac1015d7b27e9ac1016916e32e7e9ac10168ae7fb1a81016be1ffb1a81014ef6ebb1ac1015ad4db727b1ac1015e94df6e7b1ac1015c54d76e3b1ac1015d54cf6dfb1ac10168b65fb1ac101682e5fb1ac1015faa5fb1ac1015f761fb1ac1015eee1fb1ac1015e569a61fb1ac1014dd48b727a9ac10159948f6e7a9ac1015915e32e7a9ac1014ed3ff6e3a9ac1014fd3f76dfa9ac1015b325fa9ac1015aaa5f71ac1015a6a1f71ac10159d5d261f71ac101596a1f6dac10158e1f729a810158159ae5f29ac1014fee1f29ac1013af6eb996c1013a76e7996c1014fb2e7996c1013976fb29681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x10119c8d0fac8d8e841f18893187211941e41f41901f84c14e0194a1645636fe0a006c790bdb746d86d1c069117d9614bb1b848c97b8e8cfb47882e14860106185a642a04c892955c91c4d5c02eb2e35a53ec0118c8c0f9c8c90ad90785fe3c03f7290100edca10403b2a5c143e07200fdba1041d5c076128530743f6dd60154d38b8cd8d794de86e42a1486016ea5281aea3f9ac16c894f936a7f9ac157cb7da94a04bc4bdd1e959d19ad7250a812c056053f0a863280402a191015675b921190700ee50d4dbc8914f01a97c01ac1b17d90c41b8c44ff4037260412868561d44284d0e0ef81f56dc2a190a012b44615e2b5c874a06d72612812b61ae33636d53eb5c842a042d48420101498ec90b87f4da0a3f600c87540432150a010c8752805580181798fa41841884a149cf6294f80fdcb5804032a14c1854a63b047cc0372a1015b63af3ad46d72a52812e54c04251f23a91f433f53a69780f8c3f72de0169b0ed4f5b75c63b04189163a0ba8758059b8fd8ec83f6a160100ba756042e950a01096d0aa09f893a7013d8e88ff87b535b93bc5150e74ef6af0fdb638057ed3a83f72e201b85c64b06a17192c11e50fdb858043f72a2013a03e237e0ba9758042e1d4a0185ca94a04ad2a5358ec100ddccb4789220c5e23f53ebbafdc8a0554002a1d4010fba75804fb8fd83f7262015783a3 (cond (Nat.blt j 8) 0x100db754055bd195b62a356e949472282263280fecba8044942a54c601ba9c65b072a7996c1628dbfecaa04042337228036e550106047e5907d70fec958041b725f98ec106bdbfec5a044807e839cf54a973a04f4a600ac8ac01c138cff580f854280403e1d5011a45b236a4c3725d601974c63b04bf03f402a1d5010085422045b05a85b83d2e771d6810fa8428051c53a8b974a0655318ec10f4badc95a042e8cde95318ec143f0feca58043811e003ef0624631feb8ca75a04c37b6550e4158037255816153298e815b72bf9ac157b009f1bfd0ccfa5c008542405f0ec2ff0dcb75804cd801d50c416715264601a712f4620097603047d9d5a75764e1a8b975a042e550a010fecb8804372ea201954a63b072df98ec1cbae65b04298c8e95398ec1ecba969042b25d298ec10b9742804fe0214842011c03b2d541cbea95a0715398ec14380dc54280773fa968100ff4372d4a010dcb548054adcc68154b973a054f003f84742610aa0710790ab17113d5705650725c2a58bc181350400eca93043c03918fa5d698ec107a0a41109803f53ab0a662c750441d9246f0a3425118982e150a012f9b8c975a0403f246e23d202b5a340372a14100ca8520428589cc351a80326148107d3ff0a10a213453c6fc07007106e07e07300dca9104dc50d01d82e1d0a010744a92ee3a510c9a17250a81474 0x15337ec85a974a044f52536ba8c64b0437210a016efb84e63b0721398ec10db8428076ffb22810159dfd32d7992c10796a706022f36b1a212d725d2814f94958f6ffb26811a717e0158dd22c3686a47bd7f046a153ac46f0974e63b04efc6e42e9d0a0100cbcca4af44fc6a4032e16f0dba7580436ea1601ba7c64b054d1b945c0f8404754bf0e853b64ea8f8802e615810dcb858059e930b122262a0a1073537186f189255398ec13c43a53b700dba5404372e96010b50677819803224b95357a546f0e20dc9858046dd7fce5b00aa3a50a80a93b913600a542406eb2616810655200ae0ea4aa0a521080450cb5428042cf2fa616810b45290b5dcfe95a0404b1ecb54390552e1ce810b45f40b6014a9190ec446eb5260e7bad985a044ac05284ac4623af0db985805ba148c0372e981cad985a0438832950a01010f58a0bc948d29ceb05842d1200b875405db93b0036e60010fed988041c818466330ea97580403fb29014e06e96390fec988048897e403fa99413715e70685c29840a84b600ba8ba11fd0d42a01c1a6c6f97b0e901b5c75c98db095f715db80372d5010a40fecb5805307f4b30690db97480429135e317d0690bb6335805fc2e64312e44f75971ba5e83340fec75804dfc1a1700ec9710403aa5dc15286ff00ea967057bd4ac4c402a1950173e0a3363b54c63b0436d50a01)) (cond (Nat.blt j 10) 0x11f5a84c63b051d06c43fb2a2015a04ff5ba6005303e6062902c82a01de617992c123f060b583b30790776e716f1fc061887d41d53ecdd436d4ca0112c5eb419c56acbc9bc6d7298e816a61844fb4e9b5ca74a05685cb8372a16015b40a50018b6102e5cca0153e00ef8187c4740790771fa0a836852b7701c298780077b1a607b5b8b87c63b041f036e14a01528731a076ffb1e810db5218071d398ec1b5c742a0405e63b500db98404036ea54106c06d06e2f74f37716763ff0710db9428052d86f969402ea5c810ba974804036e5d014e706f01b856fc518720aa038c7d9eb03db2a3b1ac101afd6f4eb01ddc4e2061a81e01b83fae62010ef6f9680325900100ec6410403b190c100ec94504a8403fb190127a2782a80fec978047b436e5d6010f87528042f57f36ffb1a814720f8742804d8ee5398ec14360fd875805ce763f99281a7db94a05cb48ba5e64b043fae9e010feba88056d72ea10e410fda7580436a10a011ef00dd89c8f27e643fae960100ba85006ea7b1ac136f00dc9b81d00985450529c182f743ec3fb2de01482d03fb1920133d1bc1a6ba9c64b059c03fadd6011b86fb39294025d0dc17c02ea14c136700dba84072ea582410db87580436e146014e6b87c64b06169cc681723ba7c63b06dd398ec100dba740436dd0a0101ff8c00fecb4043a45d83fae16010a26ac (cond (Nat.blt j 11) 0x11018d1897fc1915a81941f96dc19c1a5d6e50a811ea772faa5e817fc1f5017e07b9ec44e07cd0fc05f74626f106480fa9fb98b44ec19c3dd7855e80372e1010dc875804372e1e0143300ba877049fc94ba0da74280430cb74280551e92311f8017c13c4a819f3b2dd0e4100dcb7604ba4371d0a012690a2dafec7a0404365eb063d0ef9fd1fc1fbb21f992c124d0da87580491b9dafec8a054d42f153e70179d0c10c8d89cfc18f03ba7f85884e87ea286dc02e1d40100b975007b2e152416681ef00fdb840480b027a3e4a87b94b04f0a87518054b806ba063a4ecdedc3816a958ccedce1fa46f07d09c18998a8990527700fdba404ff88ecaeb2df992c11b685b742a047907f405bc4276e633743f85ba64a0402e984c10638ceb5ec50bcaadab002ea14814205bd85ba94a0549c02a50d416802e508815722af3d4ae4c6811f4cb4e63b0421d486014e2016c86ed7a1ab018bb7bf7e385b974a0696e5d2810f40f726627fcb8e64b0403b2e141cbae63b072eb992c100ecba505ea1dfb29398ec10bd194addb5dad6b95b13fd3d437290a010dcb4280772bfa6c1cbe984a057f001ae76c0b6984e63b072eba62c1151eaa1398ec15a6dcfea8a05d5b9017f018a90b707c1750b607b1d48418099418330ba842805d07c3b82216ec148c86f888cdc0dd97949b0dd1dd9e8aa5398ec177b47f 0x4dbc032d95c1064f87cc3fb196012240dc952804fa1ee9b9df9418c19a05ee17e4898cba01d838dafcf4b4671215ba1f299281061bc8e418236aa2f21bb2a50e414ac87ba94a042ea50a0116d721370b7dc94a04a9c04b25f65a20b5019989bcf8479dfd5ef8197967c061bc66b01aa0ac0b60af0639faa5d0e41009743306a5318ec12300dca97804026a27500b87440578c183d0fc0d9f88b5fdc063f268065c829c3a868c8b213298e81b8ca64a0418280099529d8f1ad99c9e8cceccfd1ec82e817b440372e08117f0ab5be18cf0d9848c598406190a522b74c63b04ad81a76bf2de810128d4e51cc183d070078dafcb8a057904ad3b849804a16b0badc98a045f81dc1ccac448866ed114d91c02a1d4a015ec27456d85b942a053a805b5060ecb8bb25d0e411405b387dc94a040325d1412bea8dc97a04062c23547777332b6a60dc9848056b05d08c0372d4601259d002e1448100b8522044b16cd69d4fccbd2fded4af85d296e10a81a5b942a06e37252816bd0018ee46f624060bc1831060d4192d0a5063d48a46a1bf8026180c174800cb85504bc41d19b01d5d7ff1f21350650609548e96e1d2812351685a407510a0dba31807b2ea1a415e3017f81c9be01e95fdf8588b6ebfa6c15bf6735680780760119d7f019253ef7f337747f77447163272616006206c063187cbb2e98241)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10639818e40b600eb63205ffc03fad9413b60686c18312a400ea63204186d237061958246e8ff4ef418230678c226536e36c6ba3754fd7301613220a26373311384fb13a07706284052000b875204bcc18f31eb72e0cabc4abb2e952414fa36913e07f72532e013f5ac9cb07ec6d8fe5ffcce48b40372e8011f800dba76042c16c418b5668a7dc94a04b99d9d7a178959818380aa1fb00addab93dceb4ec5bd08064b418ed6e46f87fb1f20fe63118372e9e012a356e4ec0dca758041dceb45d01d418b507b33ca74c63b04c9c19710bada7fe6b0406a91ed00cba8504a8c3c13bc0064c9c8d3c819361682361a327c6e715fd003b219413eb3e53e33f33390fb9748045bd8a05c169818aa4b008c805dd3a85f804ef4e36f83300bc1780bd01bfdba419b03251a9327062b0e90ebb6ebf9ac10690db9848046b18898906d46c2e1318ec11e0061fc6c004ea063a818e20618818382fa62012115af4fb83d44908c9fb09d048c19ac321061f2a1f192c13227db9004e8b5ca64a0419af7f43f93f71a027142b0019284e619880183400ca96705fd047e73e13bb3b917e87ba63a043e1cca01013819dc4cd7e82ea5ce01009753104bee5d718ec1a95c63b044e82ea54a013104b30bb28989ca82061ed917d37d2a62f66b8009e92f12c8dc15c88061d05d4a3782b00018f96702794bb7b737507c (cond (Nat.blt j 14) 0x1dae984a0418f6009067e1cb0a2a30638c1c036e9d2016ae066c1b7ff739428061e1e84bf4197a00ca9730418716fe17a23926e26a105ec9c6eb25d28123177d0dba428059eda85bb81aa901af5c9d5c8193427162a273063b1398ad0acd7d8cbccb1bbdbc54ae0c6811b857d1b622a00272300193706c00272f067ac19e3066d819b43e83e27794c072256d77e06668998800ba74204186e061b11a91a119918a176dd2812240a04af4736a1061e803f2994122d0eb84280612e98e813ba430063e19d8eb74a0406fb5667d323f26e064a99f819fb068e01a285321372eb0e200ba7460418ed0c6d87066a4ee5bf99fdfb0a7280ba732805adddbcb3be063d8dd17c17b05edaa80060b1c4019b126b0648c192f007642005cc4e062a0036e140185da74a053c01b1ef406f453f07f00a973204ec9bdc02e9cd0100fec9505f95bfdacd9990ea58281766b8c974a069325ce816393b3063ac3b290a011663685e442d325ce817380db4308053a006ea067de16e9d28122d066881920723062a018a466a985c64b048feca76904032a5c41061edbd1c88ebce8c7e87ac3fb616010666700638028f63b19281d8ec94a0436a50a017ea627003b29d201b8ca74a0403fb29411f26f63ab0198002a5d08177e77c62d00ca9750403aa5d41068d41871061a5ea9f9919d0cc8fc05242e2060b47ec18ea 0x419ff736066c52ac186a4ad064cc03f2a5414382bb7ef1b37119988050ed8758056950ec197f4af67b6066fd001d9fd5de578818e64be2ef67c066983e5be81aa806af818b000ec4350418e3067d418e70ec36e6395b71929c18c3b69d6010615a2520065f186785fc008742604361d0a010ed872805bdd0d4be52a407ef5be4b82e94fa2f04be1818c3fb6a201a5db94a0514f6060adbd04f90859c9ca4ec5aa9a93653b0ec1063ee97650a812bb016e52d49c93852cf697b12c100da850042a12f4361cca016281a3066c10db6a7b12c14b747b0658cbbf6bfae281b94ec3b05bac8f0fe08dd9a4193501ba81a743e92422ec10183f01f8819b97785f77ac2bc859731a049a80068c0185d916bccd9ce0606ad190a806269b9c3ae5d2012e8447c0197e73f4a82721ca8c18aa7765f98ec11b3a5d974a04aa117b51790a873280515f301c6e2068fd40ec9758041abf061fc32e3060d928dc90b00fec650418a401ee1cf19069a4ef910608819af77076e06189e882f0ac9ae4036e148126026f6e60bc5f2064e819361f5a8db94a040361d10114a8002ea14410eda85807b7f2ea810724a7074060f99ec0493063b9ae1dd49949909d40441a2073457f326728241e1229adcae402ea5c4135cbc9886909cc9e8036e94812f57a60feda580419301696a4daec98a049984c63b0692e5ce81)) (cond (Nat.blt j 16) 0x406620688019f82fd87dba4a04407dedfcb8a04063f76f725262017d83b1e736d7eca4a0400ee063cc193e00cba7504cc46dc19bd01e91e943b019a8060bdf4c1b300a97328042a5d0a010da53280419ef2f700b7424054d0bd44f002e5d0c11a700ba72304193600ba74304a94029d08012efba5c63b04e92169d0a81062f42f8cdaec97a05d0e582c17adba4c63b07fb250e4124efdeb48690c281bac942a0436e8860100193e773065d9ff4da01aa576012154bb02cc19ee3accba760904dd5adda95ec3b6a582415036e94a013b87a40649d4a9cc6812e10018340b576e7b85214fb73b0dc9748041a24061d56f83fb5d60100db744040372d181066941af9063add4f9339521275063fd39c1b22061a84d1cd4196d00eda74040369d50147d0da542804a98700973250418b41023a67f03692bf065fc05ee00ba8550419bf67700bb418aa12dcec10e80669c2c40068894c8ca13d819640d973280599436a5d201da9ec6b05a8c19b95ef2e86c05f206bc0192d0a44ee2ab4ec6a82419a800a6405041ab900d7644075fb1928106c8418fe531d7eca6a049affb2842416b76bf01ff57b01f9e8418ee4e62f76a4066b93a0a941ab006b9818b82818ec063c10b461155160ba852804b807a02f1acc1f9384b913c4c52f87ba64a04186b017a50a819b506e2bea5dc64a04b0179d0a018e7 (cond (Nat.blt j 17) 0x42c83c76bb196810018bc5a51e07e13b606adc1ae5763179301a6d17c0e417d130068ec4c5c94cd406aa062ec183f6a85a43b55a636306db03b190a015a73c1a6f17724f8df84da465790629819283a22a4060d851b24346ff67d0dcfc895c953b94e49b41b24128feda7690406a706acc1ae1069941a61a7dc64a059d83949cc4b00067ccde1d6a101a91680cf41ab006d98306988cfe1f7192810640bf015f023bc7ba5a006ab84580062c8183606d8c1aad1c1a6785dc64a055e86d5ed8ead5f96a81869668068f1d3718e814c3b81803b610a010ed85180613718e817bc068c1ba03e03f509c3f19c03ec006cd1f993917c4ef55d41aa77353bc54dc63a04bdc3b550a010618bb7f2d681001b30062a1f88407c5711ac7ad4e05ed3b906a8d6cc1b393a9d9ec64a041a206e219eb8ec15e16e03ec19a54f6320243dc186b068f019e454ba63a055ac006cb5efd2f57a8ed81aa006cd8036e94010ac00cba55041a343b3015ad5bccc42c802e5d1c15762ed16172a85db94a0419f3001b307a60ef3a8068d1ad0ef0032d2c7a4900182166c06aa99a83f83f4c8cc94fdc19ba06ac0197d378066e0196e064a4192346ea718ec16c032d84c133e0667686f46f0fcba96907fb2a5a41068b8a72176e92810f57731819376fd1e30a8d8ecb7a044ddfdfb7f2de8174db93a043b5d0a01 0x1544d9ae5cf6165d0a81060d13940060e818a4064811e8b6e316e181ab106ec41b7871aecfac18272f50668818b6061e0fe93081aa316b73b060cdef5288006cb018a3063fc680a7859c19ea06eb0fa8506ac018262f4062d4fe4ca84f5cd018b7066ac295fb0372dd2016e50608c02610cc173833b131060a05c419be062a42b6136dce8106e005f1ba018fb061fc1b6b060d51d466be06dcd73e66858c19e64707a2008543305d9dda5189dfc1a633f43e83e2065d818b01ff470110ad29818680818721383ea6fb33000021d08814b03b006388017863a634063c46ac0177060c1b94187a6e3063d91c1513e067841b7c06aad4d11a41aa377f76773343946d46a065e818ae062b1cac984186c061a8d30666a371d68163c72e6f24250608937a43330a8210805cbc186e219430a05e8036e48601001875060add891944903b6a0a01061f1dfea2dd0a813ff0619c1b640674710db9528041954a5cc68154db73a0419ad001b736ba6b816c061bc18eb16b060951941aa07745294620628436e60a0106af4187c42d065b818603b57370be06ac49132066d403994d41da8e65b076bb2d681daec95a04fd90b9dd42a550a010da821805c9e0a54c681001b6a6af06199ff13e81b7306af56ad7b5d7718e811cf882c367b196810e10d95428041a6467a76460ea90e44069d13f5cb2a36e5681))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4da818f5439006fc18e21be06999cb52e01a5c841901aef07d1a6068a41beb2481772361836a18e012f906ea5bf01aea7a81021fd1ac0a5063d4bc1198186401cac1876063806f46f01ec19e84244b60676ff1c4141bed06ed01e1bdc87f97772ae06094be1bed09c1881aed72306184ed5e941abb1a81a40689c1be918183f0da5218041ae80e51fd2a61b43c01bb729062f86e92d05daecb8a04bd5be1091f06ba9c80183e3b27a206ae06941ae60646fc0da8528050801dc6801a2306f97697992c1170063b418b732c1f7060f8384bfca8801b7723061c1c9418ba421701ae76fd06f9d2c0185be41bae0726f122e77b07517e068841be306788590906b8c1abf6ef6f56b92a77fb061c93e843e03fe00b985005f99fc9ce1dc0ea0a9c19b1062d418a51a9425a5db42a040722064cc18b71b406ae9ab818383bb22436f6ac5a04a7066bdaa01ab42b1843960b041aad4220f60628885d0c281b7c942a0436dc8601006bc18b23c1bf34a865bc45f0fe5406afdbd4183306d176067e41bbf7b32b2063e0f995896b419202793bda5b742a05f72c0fda52804b066a018e232133d46e0ee061e8a91c8472f43f40ee1324ec10018613fa061f08610c281b8c932a0436e086010018aa33b4ea52c215430a04372e0a01460adcc6810018a6060f01922201ab306ecd1f0d6e506de9e6bd3fc363 (cond (Nat.blt j 20) 0x14b206fd43b254a0152a6168c1824060a83807a41a6c5e400dba750419f654ba93a04b00a76030418be0638018f652036e0b27757b33ea01da819211fe062dd34ae4ad06fc93d402550cc17b755357e00a5433044f82e878c1a6600b543305df4036e900152200dcb56053f93b418211bf4ba7e94ec2e37fb06dc41a65a54d63b05fd819f70648d9e9dd83fb69201069c9fad398806abd7bcae06063b835b44e912c4f80649948552e9ce81068e00062b8b576351adfed5b43b2616014377aa065ad52a1ce81004a4025d0881064d0ab001f0062a48b7fb29824154ca73a0499802a580c1062b91953dd2fd3b818bc06390ea93b41922007b018a5095b52d5fb9ef11f5a99aa19b88a52cc1a674e37e06b4001bf2062907ac30a91b2068d42896881bfb67f5a60e806a9c1afb47a47f7f347b0a6bac975a052c418fb6a6007a418ec0628429c6c01a3306fd4372e8a0143206d06be124448092019e3063f4cf296e5ce81062d0506bb5a3f512800da52404b764061a2b731a04368842010078dcc418e606d06fcc55683214b642d06806bcdca42846a81a2d06fbcab5af41aef0db752805be8fac187d3c01e106390196072f081ac1bf10d598bfd2d01981af107f1a8068ac1bed2ca42b37c43a3e83750618cfa8606bb542ab0078018e3064fc206506bc01a90a81f869c1a2a06fb0186617d334 0x4cac252d0790aa063d42ad4ec2a402397a5064f1e9c3dc8801aa33f67af3d6d8d8c63aa202d09008e0193b2377a624e06db08c0b064fc196906ea94e01a2f0700f61ff06a881a63060f0be05e4c89d2e98e8174ba93a04021d09011e47ef0dcb7280549c4f6e9b186c1068a0192e063c9ddc9c818a513333d7a93a472b931a042b421c84201008c01933181b642280c1937263066a57e01be606fec193f46f065841ba25300ee1f7069e81b3643e060d14bcbc0aa42dd8b18a0ed84dee32a528137b4760018e622e0640ec1f5069e01c3a101b3c72c12a06d882e94ca01065070f51bb2ea1524112f43a161064dc7fc0777064b88ac18e40615ac0630e91f2069d41ba3069dd3fc18337fb060a544fe2f518193c6674eb06a9019281fe091a14a818315b45e8064c8580077606fe48a818e3064b41816ac3a01ba2069d93060c85064ed3a819271fd1f1069d01b7c3f57a06f452166606a8d4901a214ff4fe7fa4fd2f4060a0188325d0a01270221064817993ed4a84f819303e80659899c88c0372a58126c26e0658db99ba14b52e13dd532a4e814b6067e818e652f37601dc8182e4fa1ec4e7081aa306a85ad9a892b80064a1dc418be4f97f54f82ef210cdb5a60e306df41a7139d4578802a15001081ae01390659c7dc49419230088c192676f062f0f4f5612cc3f53ddfcd3d8bb46431)) (cond (Nat.blt j 22) 0x418a3127009e0197b06e06eb15349e46061f01904d88fc1ae207291da81b6e30763a070b01c3b0669d2dc1bb406fc01ae4974d63b054e0cdc03725d81670060c0cdceb52901b3074ca63a04cfc1aa8069a15a018e7743a60b0419337007e1273065d84c48e81abd071fd021d941b691c02a50dc1072881a01ba663406cc8ab98f91e41bae06fa81abe07282617592c100dc98604dfc1ca6069ec1b7c06de81b763281f54797a676a00ca613041a644b64018e154192e060a4cc163605c1b295620ae7e1064a95c019320beb7ca32a042fc07bb098bc1bbb5eb24b009b019eb06206e802882904a88cc1ab6069dc1c7c7c18f223b0ec9748041b6d0dba848041bbe06784b9819af22700eb9820403b2600106784fa018aa00feb95041b31062f518418b1263baec84a040265065a1b06de41f589c999ea41d14e1498cbd8fd1cc02647b2681b7827723c066f5762c06fe97881c2f065cd28c308186034026312122a06ab41c6f071cc1b6f06da4ba528c6065a8026206b8c197306ed03071e04808a41aac071b802a5910148a73b0c0260071c1606dc9de83f889c1aaa071b01b3a7340f242b2fd008fd506dcc8dd21a210006585eb08f9e88be14c5196df2a5281627164008f1ea8193f7f606da01d03e888c1aa60699c1c6c3a93e262c4631e1465281a314a3062ba50e982c1063ea1ee50a81 (cond (Nat.blt j 23) 0x1060b836a5d6010da952804ea40064741b3f06506906a06d060ddc0600622c1bf706e5bf06ffc1d2d1b727606fe5eec036d94010fed65804183926ca85d64b049e8183226487da94a0437f956706fe49b01cfd06d91ddd2c819773836dd46010018018c1877cba94390403728d4106dfddc5c9c1b6094ba63a040060b4182f4018df796d41bf506f941bed0748c0361d48100d875404361d4a0122c065e48f88ec36148601268721063e49801b790609c2c92e418a34b285a942a05bc01a79d7eb94a04006cc018262ba50f00ba64605d6e98e8106eb81b35d9eca6a07fb290e4100eca3505fa418671673720074418221e36e623e7e4003064dc01c1a3152b006068c0cd0019ff92dc024f23b00b070b80281c3300a6f40096f50086f6007070c401dcc8020a9c1ae100706b8801c196200606bc80141af300406bd000c1cb3002073a0027f7ed13d06aa8606bf01afa06be1cbdbfdbedaf5aec181298183973143c7a70639c406eac1ba387db94a075fb252812271eb1ac001afe27c27b0c1af76f807206ec01af972c74183617c6fe0b400a9630045fc1b3727c4a906bd1ae4187f36522a1a42ba17d6b5060a4027a072a81c01bac7b406eb84e09841ae45cf63c27b070b81b3a070f419a94b920bcc307257a0aa0f900ca9770419ae72906ccc4ad0d9fac1a6c060cc6064ad5e8193c126 0x100308d37f003242e8ae000d33d10770031818a4004402ec52e400624036a14810040b5088940101c6900568b980159372005064e80141aee0050af7b80050ad7a30070a34f90074dc0ab22b0066dafc015a2ba004075b801193e9003601ab9002066b4007b0a8066fc1d4a0a43095ae36d7760749c727211b8c192c85d974a041c353642e87792f800da87605bc8007b0a51c1ba707a24284636a07490426f0b9071cc1ae4074896c6a36dd681073b4ad369fb1ac1001d44077066e41f8c80182c00db756056bd69debc1b7c0d9742805d88bfc7e01bf000207b76b00207557c001dc1bc1aec06ed4a902001b5ae81bb61c19a0089d41a3d06ec0ba0006707007106e801865066c81d81e01b5cac18a3070c5cb46065fcae9cc5af43b618e01072fc600ed754047b418a7070ac2b41c6706ae07a018a306fe6a36dd28177cedafc9b0549cb88010307172606288a8c8801cb9ed7fc6b0400818f600183d06d062065060fc1cc1b81d335e506ff41c25101ae2723781bab060853e89e89ec9f1ac49d01bad060ec39aea7f1ac1edfba8a040060e81801b6206806306d07006c5e206ff1ef85070801c2206fe81d3018183e381c46e89e49c47060e0a809a8828473206ea81a31)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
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
