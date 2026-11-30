import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,true)],[(18,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003c403b2e901003bc0372e801004e803b6e581004e003b6e50100000013c100edc8204013300edb860400e400cba840400e500ca9840400e300ba9800400be00cba740400bc00cba720400ac00d98750400aa00c98750400a800c98710400a600b98710400a400a98710400fd00edb640400b400db9650400b200db9630400b000db9610400ae00cb9650400ac00cb9630400aa00cb9610400a800ba96704054032618410130a400b98610404c0325d94101100c97610403c1f802e5d84100d00a976504006f00c876304006d00c876104006b00a876304006900a8761040067780261d94100195c009876304006b00a985604006900a985404006700a9852040500261d5c10120098755040400261d4c10018802e5954100194031d95010018c029d950101900a98460405c02a610810040098745040000001f040261d0c101300b96470404402e590c10040087647040000000f04021d914100f0076542040000005f04032e8c810000000fc100a983204000000af0402e588c10040076526040000002f0401d949010018001d0c94101e00643250405401d0c541014009421104048021084c101000742130403801d0844100c0064213040280190844100800542130401801508441008005321004018000027c1004321004000000cf0400002fc10032102040000007f0400001bc1 0x401600edc8580402720edb8580402230cba8580402240ea98580402220ca985804026a0edb7580401fb0cba7580402660edb6580402640edba480401f50fcba480402600edb94804023e0edb8480401ef0cba84804023a0edb7480401eb0cba7480402360edb6480401ea0a985480401f00c765480401ee0a7654804022e0fedb380400f80edca3804022a0edba380401bb0fcba380401b90ecba380402240edb9380400ee0edc8380402200edb8380401b10cba8380401b20ea98380401b00ca98380400e40edc7380401f60edb7380401a70cba7380401a50cba5380401a60a985380401ee0edb43804017f0cba4380401a00a984380401a607654380401e60edb62804017a0a984280401a007654280401730cba7180401710cba51804017a0765418040178076540804016e0a9830804017407651080401af0a931080401ad0a831080401ab08731080401a907631080401a70a531080401a508531080401a40a921080401a20a821080401a00a7210804017e087210804017c096210804017a07621080401780a521080401760952108040174085210804017207521080401701710b3210804016e16f0a3210804016c16d093210804016a16b08321080401681690732108040166167063210804016416505321080404803fb71010059003fb6d010058803b6e9810058003b6e901) (cond (Nat.blt j 3) 0x10039772d88641003ef6e98864100cfbee58864100cf36e588641003daea58864100b9ee618864100cacc8a61d8864100cd2e594864100dcbfb50864100dc3f6d0864100db82c772d0864100db36e90864100dabb650864100da37250864100d9b6e50864100d90382ea50864100d8b6e10864100d82ea10864100cfb6610864100cf2e610864100ceb6dd0864100ce365d0864100cdae5d0864100cd0b8261d0864100ccbf990864100cc3f590864100cbbb590864100cb3ed90864100cab6d90864100ca028ee990864100c98b9ae590864100c93f550864100c8bb550864100c837150864100bfbed50864100bf36d50864100beae550864100be26150864100bdbd950864100bd35950864100bcad950864100ac13dcb96090402a327ab987609040278d987509040276b987409040064ba952090402772d8424100a936e58424100ba43fb6ea01009e83fb2ea01009e06c43b72ea0100b8c3fb6e60100b843fb6e201006ac3b72a20100af43b6ea201009b83f2ea201009b03b2ea2010068c3b72620100ad43b6e6201009a43faa62010099c3b6a6201009943b2a62010021bf009888fc32ea620100aa83fb6de0100aa03b6e9e01008e43f2e9e01008dc3b2e9e0100a883b6e5e0100a803b6e1e01008c432ea1e01009f03fb6da01009e83b6e9601008ac3f2e9601009d83b6e5601 0x1011cc7db72e59641008b76ea59641010ef7261d241010e76e61d241007bbf72d9241011a7f6e592410119c7ab72e59241008876ea5924100fd36e5d9241010db6e1d9241010d2ea1d9241010c90a7661d9241010c109ee61d9241006f372e55241007cf6ea55241006e372e15241006db72dd524100ff7661d524100feee61d5241006c372d95241010af6e59524100796ea59524100edae6195241010946a372e58a41006ff6ea58a4100ecb6e5d8a4100fd36e1d8a4100fcaea1d8a4100fc0f9f661d8a4100fb8f96e61d8a4100f8ee61d4a41005e372d90a4100bac6bf6ea4ca4100baf72a0ca4100ba76ea0ca4100b9f6e60ca4100b9f6e5cca4100b94ed7661cca4100b8cecee61cca4100227f00b88ee4ec261d8ca4100b8ae614ca4100b82e5d4ca4100af8eaa61d4ca4100af3b594ca4100aeb6d94ca4100ae0ee2e594ca41004e7f72d864100ed3f6e5864100ec84d772e58641005b36ea5864100cff6e5d864100e876e1d864100dfeea1d864100df4dd3661d864100decdcae61d86410049f72d9464100e8b6e59464100cbee61946410048772d9064100df36e59064100dbcd9a61d9064100de2e595064100ddb6e58c64100ecee5d0c64100ec4cfa61d0c64100ebff590c64100eb7b590c64100eaf6d90c6410049b6ea4864100492ea5c864100ccb661c864100cc2e61c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015c61d658ac1011fd5be1ce58ac10128614e58ac1011fdd4e58ac10178e10e58ac101785d0e58ac1016fd50e58ac1015b158e1da50ac1015861d650ac1011bd4fe1ce50ac1011ae0e5d4a81014ee1e594a810119e0e594a810119dce594a810118e0e5d0a81014ce1e590a81010fe0e590a81010fdce590a81010ee0e550a81010edce550a810168d50e18ac1016850e1d4a81010e54e1d0a81010dd4e190a81015ed50dd8ac1014e15e50dd94a81010c54dd90a8100acb2d7586c1015b590b546c1015ae90ad86c1015a650ad86c10159e10ad46c1013c61ca586c10158e10a586c101585d0a586c1014fd50a586c1014f50a594681014ed509d86c1013f94e10dd94681013f14dd09d94681014d10dd90681014cd09d50681014d14e884281014c9ce484281014c14e484281014b94e084281014b14dc842810139ffb2e5a41013949a3f72e5a41009fff6ea5a41010fbfb2e1a410118bfb2dda4101180983f72dda41011b3fb65da41011abfb25da41011a3f6e5da41011988e372e5da4101193faa5da410118b72a5da41011809af6ea5da410128bfb61da4101283f6e1da41011f88b372e1da41011f3f2a1da41011ebb2a1da41011e372a1da41011db6ea1da41011d11afb661da41011c91a7b261da41011c119f7261da41011b91976e61da41007ebf72d9641011d7f6e59641 0x1016ce8f254a81016d60f254a81016be8f214a81016b68f1d4a81016ae8f194a81016a68f250a81016ae0f250a81016968f210a810168e8f1d0a8101696a0ee4ac1019d661ed8ac1015fd18ea4ed8ac1015fea0ed8ac1015f660ed8ac1015f69ced8ac1015ee5ced8ac1015f694ed8ac1015ee54ed8ac1015e614ed8ac1015ddd4ed8ac101aee90ed8ac101ae650ed8ac101ade10ed8ac101ad5d0ed8ac101acd50ed8ac101596a0ed4ac10158e60ed4ac1018ce61ed0ac1014f5086a4ed0ac1014f6a0ed0ac1014ee60ed0ac1014ee9ced0ac1014e65ced0ac1014c68ee60a81014be8ee5ca81014b68ee1ca81014ae8ee54a81014a68ee14a810149e8edd4a810149e4edd4a810148e8ed94a81014868ee50a810148e0ee50a81013f68ee10a81013ee8edd0a81013ee4edd0a81013ee0edd0a81017fe5ad90a81013ce8ed90a81013ce4ed90a81013ce0ed90a81013be4ed50a81013be0ed50a81013cdd4e98ac1018ddd0e98ac1017921da90ac10139e0ea5ca81013ad4ea1ca81018bd0ea1ca81013860ea58a8101385cea58a810138d4ea58a81012ee0ea54a81012edcea54a81012de0e9d4a81018850e9d4a81012ce0e994a81012c60ea50a81012c5cea50a81012cd4ea10a81017dd0ea10a81012a60e9d0a81012b54e9d0a810129dce990a810128e0e950a810128dce950a81) (cond (Nat.blt j 7) 0x407ea87ca96a0407f3b96fd5b040574dcbf65b0407efb96ed5b04072087edc5a040060cb23b6d681001830a8edb5a040060ba63b6d68100182ca7edb5a040060aa1fb6d68101eb661f6d6c10158b2e7596c1015e6ea7596c1014fb2e3596c1014f32df596c101e8e61f596c1014e32db596c101eb61f2e9681015b6a5ed96c101dee61ed96c101fd21fb6d28101dde61f6d2c1014b32d75d2c1014ab2e7592c101586ea7592c10149b2e3592c1014932df592c101dae61f592c1014832d7592c1013fb2df552c101d9661f552c101ddee5b552c101d8661f2d2c101cfe61f152c101dae172e9281014aea5ed92c101ce661ed92c101cde61ed52c101496a6dd528101cf21daa52c101cc61d6592c101cbe1e595281018dee8f58ac1018dee4f58ac1018df20f58ac1018d6e0f58ac1018d69cf58ac1018ce5cf58ac1018d694f58ac1018ce54f58ac1018c614f58ac101dd650f58ac101dcdd0f58ac101dc550f58ac10188e60f54ac1017eecf660a81017e6cf61ca81017decf614a81017d6cf590a8101be57e60f2e8a81017ce8f2e4a81017d60f2e4a81017ce0f2a4a81017b68f2e0a81017ae8f260a81017a68f2dca81017ae0f2dca81017968f25ca810179e0f25ca81017868f21ca81016fe8f2d8a81016f68f258a81016fe0f258a81016e68f218a81016de8f1d8a81016d68f2d4a81 (cond (Nat.blt j 8) 0x107b2b12d23d5b03fb66201bad984a04bacf957e8b86e9f592c116400a7426043f2e1e017a8b87d64b07b65c86410a8742804f86e365d281010fc18ee7a100a84240402a1c901ba8d64b04dd97bc0061b198118c3f2e6201529009761305eed8e81ad19d1cc182c6386664396bf5ae6f927f6a9660829641a060a59468153a5342bb2ab5eaba5d64b044e0029509810a8741805e8018e7ed6521904ebc3f6ea3596c127c0a87548050a4edc3f2e16010a8542806e17592c10018f4caedb9a040063c999eebb6e6810018f0caedb8a0407baa9edc7a040063b2a7b6de810018eac8edb7a040063a2a3b6de8100187fcb9fe6b040061f7ae7f5ac100187bdb9fd6b040061e72e7f5ac1018ceea7f5ac1001826b97fd6b0400609365fedac1001866d87fb6b040061bf2e7b5ac1018a6ea7b5ac101fa32e3b5ac101fb32dfb5ac101fe325fb5ac101fdae5fb5ac101fd2a5fb5ac1001836c87ed6b040060d2e1fb5ac1001832a87ed6b040060c01827987ed6b04076c060ba1fb71a8100187ec9edb6a040061f2a7b6da8100187ac8edb6a040061e2a3b6da81001876c7edb6a040061d29fb6da81001872060821fb6da8101ffa1fb29a8101ff21fb25a8101edb25f6dac101ed2a5f6dac101fdb21f6dac101fd2a1f6dac101fc9fa661f6dac101eb2a5f2dac101fbaa1f2dac101fb1f8e61f2dac1 0x539d39432a1ce01061f72bfb66810fca73805b9d3a81eb2ffb66812d49418650feb98805cb029d90a0142f3fb517913edad06a4b1a9ffb5a81cbfed6a043e9d4201a7cb65a05688b53116d7e7280215fc929f994c005766b84b96be4e1725062a9b801c819d500d9647059ad7ad8bca3e606725c0cb983805c3f34f7b87d54b056ed3c90981d9042012ae1f596c100ed655055e3b55042410a9653805ef549c056d06385abd2c1bf018a106978c5e3007643005e6627692290674e94bd0b10097643041c0fa8fa07b0ff81dc03660c812290a8753807b59042410fed83807b61d5241d87e65b041d504201fe654190406a44a56aa4ad6ac73f225064e97a85624095d108c18ee7c1c9e84193833d4210080cb98480432e10e013a601a814cda99cec88419365e637f00a873005dd1b0656ec061c59392811c92a1a9cdc0db802a1088177b7756eeb6616810697e237e06a7ea1c032e61010cb87380432e14e01570641b8a3e93a10690cb974806e5f596c1068301acffc07321f8419fd59d1901e8fd214a586c16261f3115d87e64b0432e1ca0130006295cb87c9c6e00619403b659416724732d19530a8743804fc8f82eb65d2817ff99486417f65f996c10a9754804fd018216e5d281d85e64b0432e14a01cbfed8a04066e4717eb66a6686707296ef6ab67640abd6f91a4183c5384a3435)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100d64300460a96428049b91c158802a5cc0126f06094a006542306e9f596c106a01da8800dba95054d418f8063f90dc1877fed621904036588c14395675652353e50af00d543305fd02bc182a00dba85041dbfb5952410178dcb1c998c98062f9dc430ac42587a963a05690009dc418f6282f82cdc916cd67ef2dca9cb169c38c186f6b866a4613bf56101dc018f5242f42c9577c064edec0196b7234f67ee3b85b22818bb72972b7620cb874805694186d6683bd4274235335f453f0a20a94374a143f31ad818690f60e260392e365d681061c92890903c0fd07981bc2f4f8818bfed952190432dd0a010cb753806df655281b75d64b051fca00d774064cdea019636fb4ee7e63b05aa00a983004187f0feba88042c9bfc18bb5a04fc67d00d9855041863658f8ecd4a57a94d44b50b50d5ab07ecd008742604d060f81868db97219043941f8f1e11bb477975d64b04ed821d082010875428076e548641d9542090432e55201002a018746f54f845bbd3c18062c57a55d93c9006e0cb9858059c850af07e0076420059dd0f01d44a9a86617592c1008542604183c0ba1b60bb0bc0be47201ba95f535a306c4ed4eb2018a424a6f0571060d58c028cb061bd3ccc7375fa1f31ed1da899f83fb596011263832e5d601a7cb64a04fa83e9d0e0170a537064a9dfc29d50a016b301b915dcd57d066 0x401d0c081065f819a470bc41ddf9819fe69d9ae5f592c10699dbdd2e950d842c12c92730653355632800aa0747e35c1a656f54ae065edd9c294bc1eeea1ed92c10ec0668182ed4ab76a2eb762067b1cf002a5d44100a752204029d490100a754404398a00a95260418ee28c352c818ea7a7fed610905496e4b586c13f216687b954a045fc9a76e7d96c1063001fca9dcc818670618c1dc582e9f58ac100a8751042f829d50e010a742080418e500ba85407d9508241542610b05298bd01d9deeeb6552810e84f9ed9f65b044a32fb6628101ed58d81d1e0659418818c036e9841065a81a22063061cdb00d96530452b600d964304036990c100db64104198ac51acfe42c01869060cc19c063006e064fd859971d067f5e061b819650bdfed641905e6e20607d2851fc18e56818fb060c5ecddf8ed4ec43b6a0e01a87d65b04f942a1cc2010ad0d6a88c94a5906813bb001a1af5e8419ab0f60f20b80cb9738043c92a53fc2e96945943b29ce0126e4b506c1fed41090549904281739520a0429d48201b95d42b069f2e568100ba8ba0182a0feca380721f596c1ecfdb8a043b21ce01019772602b4186d27dfed5409055b09a02a11e805c192822f27300db65304036d9541720501861017d9406497fb58c64100db6330419e100b643004183100ed64505a94036d08c1371064981f8036508c1) (cond (Nat.blt j 12) 0x4183506452442c0711a713a0ecb75804187f1bf6f05bb061dc7e47a42fd0a4ebc2a14c201537610a056dc1dedcb586c1003dc19e8067b9ea81a680e1060c02901ab27b47b00f27622ff06c4fb2ffb5946410f516a064b8cebfb544241629627fed9659045f82b85fc6e018e21c5060941b02ac4dd6b32bb66281b92d51b04df0df82d818be0b8c87d64b042e003361b100ba8300539c0063a018344b062400182f0ed0b7060981e81aa87384f17ae32f0e87a600dba9104a06398183217300a8732052b4cc4ad402ea0d4187a954a07fb6a5a416bf5ac066953d95c05cc31d50e014e71ab1b80638caecce42b80321cc81c7eda5a042ac3fb1ce010038c19b4066e81c8c9c2b5ff01c01a7e72e4e5064ed39c2f8cacd7a432577c7a06ac06891be01a323e938f0639418bf0653297f46c4983aa1ce0164a16d1a6062c0780b00b9830051cc1f01d5082015262ea36e57592c106284284e9dad1684afc5bd0f4eb50a58428172d4b586c127f27b0fea738046d3abf72281c85d64b0401632bd6ae43953d002e0289fc4195dc41a730b37237792fa066a419af0672fc6ed00db62304ef4029d0c01062e19fc029d4c01062c57312e5dc8bedf98d0f806c06898a0608c6cc1c329f596c1061d8709e854f01d9aa400b30b954380402550c812790cb9438041a8ce9cc55a1ce5082813983400ae6e3 0x45a42e11b81e0488182709ac1ab94c94b819b0064f81b59d07a4006a907996bd78c5e47a0193ddba874904016b068f019b91660b556f0750087544041ae7169069841abb064b818be061ed1d11b019ac06b0fe0608c4ec035909c138d3b500b87300419602431e3068067009764105a9c0061bc598192a3b21d9d00372e1c13af061d802ea1cc16ac559899801906d819b01d41211f032e1750ac1066e41812e4cc4fdc19256675da6c21b35a57124b165601a898d1ca5906814af00580192a061e402e60c416ab47f064cdf1b1066ac8e4021d4c811b90fb48193c1998840648019b43f26dac92d0013d0648539c02d90801062c1198197e061b50f8192a062e11a8193a2419f2062a018754a66a84a2985b42b051ec3b65ce01686b0192e064b019b0066986d43dc8d1734e4b063e2e8328063f19d8fc8fbadcb506c123b23f0a97538043faa0e01dc9754907abf72681004d01865063e198802e60c81575673671fed96490511ad0c87538059e6a1ed0ac11a2065f03b4947ea8cb97a065cb506c10eca83804032a0c81c8ed97a07b3f6ea810fec8380406e4db9754904025d4c0153c0cb95380549d90681b95d62b041977014a94dd9068113f665001a37120066b819f1065b83ec1a818314220b57b306391289490a0087546041a6e069c0036d90c1324a87d64b06a17592c133613f177)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x4187324a060c4b0feca880729fb52c1ca9ed6b04329d4e010ca9758056fc0063e018f71b65ba7955c1a7b066c0193c0648018fc0e9064888f5057858bb8036e99417693f91e16f75bd5f7061c93061b0035908c1060a491c291e68bea1f2d9281060d3b2ff5ac15a40aa0feca78072a7b52c143e0ca953805fb19a40063c019a8063d0d20384fc835765707625b22351ba6f05f03018652be7665818f82e63c18fa5b0181a261078a1f2e568101bf0dd97d0187f005c839bb3eea2810e70018eb5ab0688418ef0668d5adbacfad12e30feba7805cf16b08bc6d17a86060fcac82ecfb0700a9732048063cc4061e831d50a015eec7eb95a05bd46e55b405a8065f82e818ea30db8b0bc0be5b20018e55a72c18ed2bf22e00ba97504192800a9752056a418e7065ed58d9942d0f94ae42dc02ea5dc1063b21fb592813a100d6545049883a1d4e01875a94b055b8d99ff42d21f2e52815a91620b60b51610b8c7ed65a040179060b028d0007542304606798e2c772c7bf065c818fe53a57852c76f26906808753080419730a700a9530058b01962539610a04ff43cee8b586c1005cc1a64069a85bc5b81b2e0678d3edc8568c1ae7062b1fd0017207c060941ae3067815d85b483b8064e8537a2330a300a8743055ac193f1ec065b48d55e47f2eb65d6810fcfed9749040062c05b84168068fc19bc 0x10659cdbc3bc7fc1ab31ba3ad064f9dc59ed99d99419f9067dc1a712ff369eafdb9a043e03b7f6d906417273b10e306795cfd2ec3bc3b80065907f01ab0106dc193b43c0638c18bf7b487c964a04ea4dc4ec49f019386293a30ec9758040065847e41aad064f01938439064c029cd9588ce06e8558d6fc187840192e206661062f818bc062ea1f2992813a2ca9db6b07b2bedac10eca97804006aa01937a96db4b04b061c019380f0007e0187142a5fc6c3c003fb21014b90fe873804d98fc018b31e8638061ac90018fe1f507b07d33b0f75f906ba1372300db94505c809908b17e9006494800a85340402a1cd015365b2a85b64b0478c186a061a018ae0619aa1f2d2c1632063ff72a59241064b839920e7c96ed4b052c002418fe6fb23d281ae0075333103268165062abfb2d924162e37a72a0e00e301be488d7c41a2f201abe06cf17cc3a88a5fe058198418a8062899680063cdbe08897c086f63438803fb20813290be00fca850528803fb29810b133100a8754049843b57b9a908907d80063b9bcc7f57ad7a49bc9c08d43b2e620100dcb9705bbc1ab606b3290e507a381b34dba7549047066c8781ba36ea152412a572723c0e85e963767f1ff061f818783231f13c8a003b2d8c13c03fad9410fec988042d81873c97e64b051dc01bc6b4069b87064061bddc96d15f09f5bf97f81879) (cond (Nat.blt j 16) 0x404600f756023417e2b300a875306a1ed96c1266065fc006bc59c43d4ecc6a06a8a66f06b941bae00963250419a54647e44a8b98521904422f365068fc32a58e0108f881bb106898394193f008d44064d1a8c1a757e7001b7f0097623054b549d4d548cefd08d69f6d948641064c418bf67e069ca5972d2c1001b79066999a0026188c10eb3c8a84cd9acc2a13a500eba9504406bd81aee065ec3b65d601065f9eb51edadc18fe063f0facf94ed4dd7b3f662810aa52433a224008fc39cb12f667663226209f4e841b2a06ec01b3276d2777a31b46656b5063d82b01920063f0dc418b4ecfb98a045476a87ed4b061ea592810a600eca860428c076827d075caeb98a04581bdc9a47f53c4006dbc3801ba706ccc182d77837006ce5af0ac41a20064fc03b2e1015b76adec8fd6b050e818ed00193e06db01aa30bd063a0707306176106cc01b2e77572736d061e8ab819fd064f16dd68c50702b063d6ab56513b43b063b3b27f5ac10ec9858054639dc97219044e5bc000b93690659819f906ca86a6a1ed8ac1060e41a7c0ef002dcdd43981a7d065a1ded1a5139a94aa8de43e4b1403fb2901126caea83a04032a0c0100196d0b33750f522506ae4782a1f6d2c10658d19020fe3b8766061bc352e762067f03d80065ac1962223323120067f418a056f001b25061b7fb25924152b0ec9838040 (cond (Nat.blt j 17) 0x450fe983804e00fec940403b260c100d1b95a307e6e50eb0ec4a547b16916387ed65a04906bb10b90f0a9db881b3812b726093e98983a402bf06ed8dcc19e63fb00cb832044c819f700cb98004bc41839db95419043fd6a1bd8ff018371948641076615d4193087cb65a049dc18049cce89d19a01a418e3120278a87c65b049e09c002b8066ac197f0668d3f13b13d019ef0fb00c98320419f0dc9651904e06bb8197b1e24e67306f8004f419bc3f30726b71206b906c8d08419683fb00ec986041b7f0c87308047b87c0032dcd8106606e9c1ba57e0366322301abe069c03b5952014f500db65704197b1c9d329fb5ac10ca74280424660762f1101a7e066fd9b9f9002ad06a6af06c943e1ac4c065c94aee9f552c11ba066f4bbea1ed52c100aa818af06b884c8193d56a5a4c96ed5b071fb59281065b46d12e1c89ba802a77b52f706df0cec1b7a066b8f8ccc8fbc1aff0608db84189800d65230403594941652d41b07f5948641065dbfb5486416e82403b29d0126500cba30054e15c032e12604e2c75ed4b0418aa23c23d009f81b7164980ba8ac95a3257b52c1063c88e803590841b97d42b058948d418a423a2390092bb0f5ca7ed5b06e9fb56c10caec6b8180af4e8b2bfae281031fad9681221ea5968106694a842f1f90dfbfad886410e50ef57f01fa0680ad44ba87549042c019a2 0x10f73a54e8067dc0181a6c070983c01bc1adcd41bab17e7371bb0c20a35770a4067f82a41b2306991bcc1869003901a250689cca83941a630038c1c62070901b3d777062b5dac3b03901b21069885c018a13291ac6f70af071e0d96e9ff5ac1ec7fd6b0468c69407321b606df03ac1a81992060e8032e61813b847506fa03b61ce0145cb81ba406fb418e6524062915a19c98c003aea14106f841981bb70ed96280419a1fdb6219041a665254795eb06bd721f6d2c12ef47c0e900fd96504906cccda018a7965db4b069f2196810c8652804289a43a102c4aeb6a7edac1ecfda8a040364237ecafd8b04aec0067d019e8563d96fb5b040068984ec1a34068d92b58841962001ba07201a44683403ae61810eb8738042dc19cb845b82bcc5922834f2536067bc19e553ec96db5b040068c44d41beb00db9550419e287cb54a07b2fd96c1ecbfd5b0419e5066de1ed95281523fecb65905cd058019af001b75068cc03b2e4010af06df1bd05e10f1d2b71760ad1640a50ec963804b1dbc41b6706bedcd447290c1a2812c06f888c42a9612413e00b96410419a5730001af9dc9654905c982a5bb81b646f00629939018640ee0a7fb6521904cb0dc8a811c7727edac1070cd1c91908a48bc8c003390608d3854941b7f0ed9838051c92b819b306bd01862fdb6549051dfb3f6e6810e1005b50c511bd))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x12be0a22e0001cb9401a350075421041d2906fc419ec06ae81a7e22a2385795bd069b0db41a7606cfd3ec3a9d020156606bb01cf1009762704025d4901072f41a6d97b854a04036e1541069948913a01c3200ed986041c01af3069a21f655281073fc19bf52a06ac4ef4ae4ac11e0afccd7abf66281a7c954a069f21528100fd95507727ed6c1531068e0aeccf321f552c1007ec1be17771be130072d1dd41beb381c6c065a018a74ab066e108d6dc1b3b6791636e7063b4ac9bb427fb06998653b07a2f3001a7b4aa06ce81cb30659d089b981a79062c96d00372e541061f41833071b0ec830ef13e185b3725486417b66e2062f80b8ed65a04700ecb8604cd000719d1e84e69fb25681a8ec95a04abd18babf2e281062ec032da7ed65a04ab4ab00071ec48dda01bbe76a06ed04907b82881f81a8187206b6803b2e5013f000fecb5052b01bff0ed8628056069f112c1b6f7a9062fddf4332a1b787c965a04a904f04bc19f97a4009dce901a7a10243f3272fc061fcc8d68ce8803b31c2f8e8403f619413217c0071cc1a7706da818ba009865307fae55241fdb95490448cc84bd8ebb6e1d52410b837b12558073d1c9e0c069c81ba70f607507174186534f91e071e87841a28195f41a2c068a8eb327b59681a8ed65a042a150e017642b687c954a04ad8bf0bec0069b41c7906199d2fb2fa 0x400c1d65002075980079301a3606c902066ac00782c1d6f068bd5e81b213c1a3506c8d8901a39064d81b3607280198c0fa8738050b0ca0bfc1ca84e33a40919019b0060fc6a41aaa06a981aa44fd1e95733b053d1aa6ad3ad00fa01bf4241a3306c841968075b41a2d57806bfcd071f81960065e10a41c60a7c965a0419b6067d81a3a0a865380519aa3b65a81a8ec96a054ea58b506c10bb3a00fea8fec6a04e9b197b52c16b3001d7b070c1da0196e7f0074d01af9069840641aa00c1c2f007642405fb97f81a61001aff5c1a7e641be906b075881a28068981a2a06888edc1af656d56b06bb8192906bd01aec060cf7258864134e8d5b92db72bee6c12212af09bfc8fc3014d94e82c83d404b306bc81939166065a419a8070c43a194e01068ade9b7299524100eca64054d03b194e011e0e8fdc6a07a3f29a81c65db4b072bf6e681068a0006bc8ec0a069c5e067ec1ae9063f01826301bbc064c0ea81af60719819fd2384fa074d53d85d83f21ce0127f4a913e13c00ca96404197d066f432994e010c86538050b148323aa5a810a3b62d41b0469cd9f23fa9a81a65ed4b040540259090116b0758419f3001ae74c1d2a068e0522e074b48f01bf5067c019f2067a8dfc1afd06af81c33069c95f57841ae2069e81a70069b81b613714fd114b54ccaf41ab4da9fb5b072a76d6c153536a) (cond (Nat.blt j 21) 0x1069f0e84036d894112e5e643157c254c06a0cb41c2a27932e77c7745766f86f000db42104036d4841069cc1aa927e0ca97380499819fa061dc9f01af0a75b64b049072a86c46a8186c1ed97b654a058a4a2f5950c241060f83e432a552016fb06cb800644f406d9c19bc071f81a735bc06cf56f81b65356a8498021d0901071e4a06de41b6c2733215b9168076bdfb5f9f72a5964123e1fb06198186e22d06ba65d6d92c10075426041ca21e5622a9cb65a0421d50e01087520805fb41835dc95209043b25520101a06cf419b2071d01b70076a41a71069a56d01b3b069256c8406ad4321d0a010e87428056d01a53f09a0006ce819af071c41da60699865af06cc01d325b106ce01981d26069b81d2c00a97420432a5d201413e49943b29d201139ca7db6b043d40074cd206cd419aa071b01da1069856b01b3306107484aa81f819bc067f41b6843f33b4ef4e24b1072ec1db5062b0025d084106ab0186f4f5068f81a22069e8c261725d281143c84d4ef9ad95803fb2120100c9840041aa3433071b81a6ba8c965a042d93bd3b418a3001b7e56c00a8654042a1952014ec06ba40241d2a0754e6076b01ca906cfd2e41aa40ed974807f65c864106ca8197f071841d76068d96841b28581cf60ec9748041a33066c10cc1caf4ea27e06da8212b0e857a5761b13b700ecc3fb216016aa534 0x41a3106a901b7c06fbc1d702a0276065dc197f00fdb65046f002a5d1010a97408042a5d0a010a97438041bfa6760a943080401d900014b57b47aa437610a07f6d9024106cc41c2e071e3f6d84241985b64b04beff6dc8641282070e5cadcbc196106594d8c9c819a300197aca8d65b055ac58018e7001b7d06ed82a91b81ba506eb41be0070f80372e4c10098740041b2306a941afd066063814e01c5c072f81c705e06ddd92774071981c64073a15b0d998801976070d100ea8428043aa14e0133a263341819a0426b064f84b1ca3fb2d8641972b61b04006585db41ca7074d81979339064dc19a9068faa32dd68193b641a05d4ad86c1fdc6419042a5d4a01975c64b04181e87d950c241a8cb54a057ec0070d85cc197412033023f065c0006e941e41e118c1baf06bd14a50f41b7431d941b7c767070dd4f4cdc1967070957c418b1071e40214c081073e1da8ca41c60985b62b041cb717a541cad47306fbc02e5d041067b81cb0069841c2a5aa56643b14343f09bd0ca0da4ef8da0fa51a11cd1a8fd10c52c8ff4043f07466562d3f37b733c010f81c6497d654a05ae4da12c59a41c756f136914043c5625a663462ca87ed5b0419b5068fbb5bf56c1071981c7206bf4d9999adcb546c16ed001b7a06e43806e901ae95d6d13f81d69301ca4069ac21d0c20155406dc019e50729d0c41b7d)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x13bc6bb32862577f0c9754804ef01936c8eb65a0432150e01001b81e63063fc1e780be062841d2f06c999c41bf86256330e3061ec6e56ecac0c9c3c87f004e03eb4bf0a7534073e01970073b01ba33ec06191bb02a1dd00070842f01d2d4b9071a41bf8071b419eb66f1e306c91ac41e61073d41cb17f17f307f6b7101d3509fdc750ea419a93ab003d01bf766e6b06b6075d02ec1d2c067a87887dc1b232070738a63595281000210c0817c02a10cc107894006fedddc1bf206ae92cc1c637c806ee81935001bfa0ee067881bf1078074b92c81be97ba58e89ed81d247bc072a8194021d0c81681cbb5fb5b95b70900c7d59dc7d004b60ec76a30d3bf4e006d8d0d13a53a10fc04b506fb81ab6071fdaeda8c18391c196106194215082016be427610a05ded0c4fdc006fd01bbb4b2066f01beb072074a01bfe075fc19b07627b6069801d2206acd2b01be3071f1fa98071980372ddc1199fca06ee07bd7bc7b92b10bd9c5cacfd5de5abc192906184193da8b754a0662dd528100a8426041cb8073d8192eb82d61b041c3d001c6098cb75a06632dd281db75219041cad063d4006fd01d75066981be1068d81aa9071c819706760ecb84805ffdef771d48641072aa631d5281063dc1931170060d6a3b2d6816ae001be547d06ed1e941bbc7a7071dd5f4ddde841cef071d41c317b7072ad0 0x44841d72070f41ab20b106da51b9ad13fc63676640c9742804325d0e0153b065d81bbf0ab0d8074d032d9520107b88af0006ab90440071853fc3f01d6d06d91abc1c364694fa1f7070e0306b901aad0ac4f93f623a070f83c803b2610112f6aa07ad54dd32ed601bbb1018b82fb3e866838f001e321311334fd0fa075acaec1c36078e01cfb072dc1c7f065b4196b3019675f706ee81eb40a95438041b3f0c1b614666ac85cb64a053d8ba44b48d801304fa070cc196807ac41b3d06ae8021d4c01071941de6067dc1afa071c41825060a418270a95308041c7c00cb852043b2e1601071c819b23fe06e8c24ba1287a647406a008c019bd0ec953806572dd281003bc1d60070f81dbf1ea067b81820071b801275a6065956dc19a55e707ac9ba4ab00008754304196132a1ba004901c275b4065f81af55e107a9c1b3107b076f43c17a01a7c52706ab90b41da40fd072999e19c03e41ba90ed9858043d18841ab20ff0ec853804ab40070b41e220e8074e41b30078101c24069e53941d795e76356790d280ed4efcf819cc65e51e3279072fc1c6d3e2064b4f8c1ba86310741db8c90c87548049064f00078801c2b06fe03981d3706cb99e538c1d77070981d8025d91c1070841a765e4079a81926064a81e7f201c680708c3aa5d20100feba4059a81b25066f09d06f81ba3070941bc02d95141) (cond (Nat.blt j 25) 0x41af252907180c060c41c68060cc1d236294234c3bc1da5060b41d7b074841cf941af41a33073c4b0969c19bd0619c1b6a06cc81ce315c9c19fd32a068ec29019f93fb3f967907006da01c40071c059058d4b94a01c3f2c18300719c1832074898a1088f068c81cf0483b81da4060b01d7a074802ec1cf80780b1074c99c98c01a2206f3f80d2b10ddf89bf018a60a042b0075433053847e01e5bac0071b85894b01d81d30077881c65241830265073d94981c3d060b81d20626420341a30073b8182a075e01cfe0b90af62e67006d070076e9385389006bc41d620eb0ec076881cb6060f81cba061801c41b2d4344a2125066e01e41e818b00ee7e05343f4154d844fd4e9001c6d161073d48060ac1d650e1062dcf071903ad4941c3c060b4182f073fd894ffcc068bc1ced7f906bc01d610ea076841db94e0072d4183d072e4183f070060a41d77077849901b2c2fe3f567563106f901b01b53849d508db9c50b14330064103041d021504201074b41d54c41b76dd5064147e121001c69527521070e04060a41c60060ac1cfb6213fb201a2b073a4b073c41825075cc1a01a5ee5ad439c1d7d072d41c284a5066950c0026109817ba072001c674ff070d81827070f81829073e57fcfe41a290739dacc1caf060dc1d3b072cc183906a0608c1d7106c982c81c7111ef42ac2e01c26014908 (cond (Nat.blt j 26) 0x1075895881aa41c193a0ca5438041d7966e015f002ea1c41063ac193707be81d3f075dd4feeb61d68166b069d032950a01caed85a040074fc28818e7069d401ab75c5c1a2807ccc1be107c9c1f2f62a0c197c00b9852056b42a5ab41bb6074f428018e5069cc006cdc6a9a1a96d507c841a2607cc41bbf066818a068c8070845065e018401d50dc15eb061075c4490026151416bc28506ea425fe068e12e81d3a018498ad9a81a63069854dceb82981a3918006ccd51a55c1a2207cb41bbb065f17a01bab85a974a04dfc1a670728005068d540a48f068801f2b06ee47065d01efb065e98885f4036e5dc106fe81efe07c98427f07017e079d0288cf08fe172dd28100ecb75041d333a8062e41a3d00b6aa337171079941fd7dccb59f00150071c0eb1a85aa57d9aaccc002445a03360798da80cd41c6f009079f002618cc1009069c40241c6d00dcb6704020500da9670401c1a6e00606c841b70005072811cc0101c6637b003078bc0081e30001c7c0718d4d04dc39c1de8071dc500dcb63041e2a07585af5ba42f01cc1c70066b5aac1b0025949410a96548041b40071e05a85b14d81dec13322d076914c01c670e3071bda06bec1d7a4c183a060e01d2826f2002195001008754004021d51c10bc56d985b74b0402d9094100b64270418680b35e567463252b4e452f5213e83f43eb001c71 0x17be0f1066b2172e5281070f0007f07e1f05ba48d06ae1999acc1da83325f592c121efd2f119c1e275b40c87438059b42941bad7b8068f819361ac5ea078913ed4d845e05e26be6bc1690ed3e84ff073a41da400dba7504183f07795190029c8441001e87ac1d0036984c11a807880c1c1ab26606ad076892dd3f81df8669753a61b0418e3074e41d374e44bc0739018673e3075d4f06adc00cb743804193700cb976041a3606e9400741e50705af0761c2e1d0e0106ab18e9a9c1d7c47c0f8076c8026150414ef4b06620b97438044bc025d0d01067a41ba4069f4036e5d4106a892981c37072ed295a3ba192c41aac4b2069915b94a01834529006fc1b6c1be07006e06a5a907707607ce98841a3b5c1f6207d981bfa06fd019fb066d419b1681ee20749c2b94116901be2074bd3cc18e1074f460769c02a14c815d7881da4098d13c01d6c439075c01a74534001b01b6a1bc1bd5a706e601d41f3807d801a3907d901bf207406fe019f9066cc1d2507b802b125a25ff06f8002a1d401074b13c018be074e834ad0ca85380539d363f67e541b7e069dda8d2b52855a548c1a3f060bd49000690655a44ee066a9fe818b25bc074801b79069d9e901a26068b2a2e5d281341a63201aa100db871041a7c15fa018fe073da96e5d28124029508810a542080480f24e25630779d3f4182f0f3001efd)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1071e998019e93a7ca9d64b041d374ef43b4f0c9eb64a0418ed002076c0022922b0bc0b606d081a650698c1fb00718019fb62d06fa81ae7069ec1a8022a0b30b90bb06c75aa5300eda6505cf5ce46904a024f64f84235a8074a01d2472b7f56419e3071d002280b90b706a6d1738127060a04f1a9dcf0600db64704407a8c1ae906bdc1c6c06bd41de10749819a900a84230419aa079817fc1c3b078f13066c0025c84c1072b01ca6070b03d50f939d0d4187d437008888902bc2d42cc1984e1a8cd7380ea8438045f967330b906da42ec1db1073f81b773fd071d01e3d072a97f01c38078e4916a16d0ac107988363c429423068b81a2642106ca8e9ea32d96814e24bf001ee34a906fcc00ae1ff0b006148872f67e73317a073e8fe41ca606dcc1e39070d05a85b94b042d81c61070fc032e5141a85cb4b04ff52e92f405e50a80a1073d81f67064a419a50689c1c3e5b7a96cb4b041c3900dca9204fa90992ecfd818a5007d87e029d7882a01e2668361d0e016760af0ae0ad46f5e0078bd6f14ac6071e95d56c91e52985076bc036e1dc10c1da447b00ba83104006b901dae07d80197e068801b20007cc2881f828d49c2ac2a92ac1829067fd2856ec1aff076b4197d007c828428028d1a943c1aba668159c42a52fdad41daa3845312df8835fa4ae0679185e43ec5e6076b01ced6e0 0x43a43c898c3d01d3e065a4192f1f81fa501fe8071e01c7207c99ac41a37068c50f1eecf072d19a01ea33ac63c079e419ed577628401f6007ebc1d73091c14951cddb418ef37f4750639ce941c6c0699c8bd1dcfa01a39068d44b4f807dd1d87f08981a3b1fe6632f6661063e402620ed603983c03c43cc1d3d064b93181ce30ec8638041f3a07f981c76071c01f246af068d41a2f43a7b9341cb266607a858e81e77074e86067acc8c1fad2e85222fd735075a9edc032a58c1207fc19e43f706990fe50acf941a3224ef48883b1d4e01223067bdd72d9281348848068d8023d0e84c3b03b81d38064a4e07f881c72071b01f206ab068c41a2b4367b5241cae662079f58d81e73074d83b2d920106798bf8192207ea01d6c318ae5068107ee062e24fcfeb9219041d637b0dca9619047e019bd068f58ccef9984ed87edd4a586c1067a019ec6361f10eb9548047e81a2f002e88d8384c6200bc0e50e7074c4193c064887ac7b4707eec1c6b071941ef96a4068a81a2442f7ae0ca8438041ca663a079d4df98b81e6b066fd5a57e802a18d0107cc41fa0075911853d9191cf818e0370466062e0dd81c3d068e11a0ee41a260fe3b14674a11edba7521904b987d87dc18e9068af6e548241632017ec3803882f02dc1d2c063f402d9090107ed41c3f0719419fe4297a8074a55917d4bcae7b59281) (cond (Nat.blt j 30) 0x41b7c06ce819b6a8b975a05ca594681069b81955c419bc5fc060b94d81ab276a068670a8b954a048f81a73001bc4959901c04ac1e283019ee07ffc1caf069a83801ef2497e58fea1758ac107ae41cfc075d01a676a60718032a0c201072cc1e7e6e66b2069b01906a0556da8d654a046069dd9fea365d6810b706cb06e06c41ab206bb05fc1aa6c8ed95a0568418b353b003fc9d18f8490495ab81aee839651a048ec1a7b56a5b25335f7062b4012363c078804067981ff70729c1a64637073d41eea297c41d6d17863b3ef6ea52c5f600cb97405cfc18ab663665531234069a47daa36552815e5003f89b49bc1943e83fc9b84818e41dfd073d8927c0c8b48dc1ea967407a941eaf0706a9069ec1c64061a41b77528536069bc219dfd4bd8d018a9062d57cc1e3f6e7638009b83f49b01909b43e43fc3d18e1aa01cf50086422059c81ead069e41c62534069b418674741c8ac1ea36fd7e506ced4a72dbb52c146b077e1999b901cab479063b8035508c1775079858d00094a14a54ad4b006330f82682690fa075901977064d47f87fc1ca8101cf000db645054d401d9088127462222f07a85ddc1c7c06d003dd8c03c49983d5c07584193257a5c1feb071ec1c7562b068d01f2943f6b4070b5ef81a3a481cb766b07a98477607906a90facf8c59c0321d50106aec32150a010039c3b9962d 0x57e00250c0815e80749c1aec065e81b32c9d754a0425d50e01752d61b057e5884016906aa9cc1bf55d001681656a10ad141e65069068ac283c073b01aa507ce5167c063ac0321cc01079d81d39581cf107fd81c7506dc86067b81ffd063881af2c75d64b04667e22a36a07986a325d681065b81f400a90a0f01ef3008542404016067b13f0a62b1078fc18c1a250a0d8b67606db419e9c97d62b046dc1bae074cc187a067d81b245a50618819ec0778002ea5c41071b81d705e33ca07cc41cea07c9c19d8b9ca41e019ed067bc18650619d9f518c1b3919cb898c3a47f1dfd8bedf59528106bf9aa836ab542960b0406765e567f5ec952d61b057cc00a06740a09419ac0a0b41e2806bd8326e1ff529610a041e355f10649d5f006376e5064b9dc18d8012d1372a707d1381c03b2a041173078d18067e8282b072ec1ce17247ba7b67b07637367251a10a0a41ae4069f06b41b240075422049f82830123073f0407191e9c1af10ecb7480419be00cb87104013113312d4274a96f967c7ae6fa064910d0fa81d3f63016c4bb004c84b0a844c01dc1e2f4c19f50a0981cb6069bc1d7c00cba8105ab50d01c6709e89ec1bb82cc1a7406af81b01cf16a507b81094ff4685c06bd9d004c01d19a41e2d4419f30a0901cb4069bc3941a6d6ac07bdd75fe075e81d226641ea1f58ac107af81eb4141c3d)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1074065e99917bdfb16c03e82881af42bf2b50680ea752807abf71e81003bc1ea70ab069b4287e074d01df407d0b9754804eb41b3400689b84bdc6a01ea50a9069ac1d7a382bc1efd731097b01b710a57a706bfc1bf36360ae5b3006845e869cd07a902a01a6a0a1ec1d2b76406ba83b210e0106b8c1f6d0ad674077c01e251432a18e017215b25b307d00dca80042a82fc1ff06735b5223481badfeca76905be81ae45252ab2b506ba89dc1e18f4017c0e60e76bb7c6881e7f0a306994287607499cfc1ae572b075d01d2c077b07072d1da40261d44106bc08265638079f18065918e4286d00952110432e506010cb951806e75d52815f806d881afc00badd8969c1ae176a005d5ad05ecba81e7807c068f8286f073fc2881ef0077941a81901d6d6af51ce01dc1abe5bf201db709d89d856981ae0769005d02fd717a72306ba5bc41cac62812a527610a041af022a2201ff06cf8025d5081222063bdb9c2a10c2010a9420805b8c1d30439520a057fc016e6ad0b9741ec1ee9079c41d41a370759828686a8341c16e1cc418c1f65073f81dbe06cc43238101e6fc8d654a0419a4005c05c8b859d81fee43e73977173806cc4007f842d45ac2d85c45b8e6aa72e06cb9ce9de1a9418f20cb930805be41f61073d01cfa234079ac197706684806aff2365d68106dd01ab23b65281063ec18ff5a3 0x401e51d307b883981aa80a2e41d690ec078bc1e641a4061a018ac06ff03aa0c201075893b81f69141c3106fbc1835069ac9dc2e01a330748098c4c52c2a2d9528108bd41b2a2ed0b806390007f101bff07af43073c01bed643e819eb06ef43a5006195794282c07afc38c1aa507984ba9763a9ff5ac107c076c401241ba1e007d081bf90e73818635e353307af43841aa30a2d01d6406bfcaa818a7078a9da54d819418375684281702ae069cd2b09c51dc1e01b2f006c81f06f4cb86fcd06507e983981ebc0e006a8828b30758c1afc77f0eda738041f35078a01e3d69ce97ac2d8390282a07e9d1a4021cc08106f981822070a01ce9060b9e8dcd1ac01b2206bf9ce59468106cc5ce5842810ca7438054f3f6d9464147027aa7d654a069d2d86c12bf4a3087410804ba021d50601f654109041afb66e7230190ba302157817841f7c5e406eb001b21b006f3210f76eb2c1bff07abc2cc1a750769018eb0699c1b755f6073801bbd243a81a61062e41a390a299b998d41d3606bbd86b2074f1ef9e807f1f8428a40688dac01b6d079fc1eb70a872080419a0729610a057c999c01af1a506c6e8201bfc07ab02c01a720768418e8069901b725f3072f41bba1839c1a3e062d818b0068e81baa0a28db8c037188c1074c81f750b567c077e01e2da87c62b059f01bea07cc81ea806cc8b8019b6) (cond (Nat.blt j 34) 0x4193b06be41aff06ca41bfd074c0976d076e84e1dbc1b6733276375cb94a07b3f6de810ec75280401fc35316159f8dd95fb81aef26607c941c3b007d4da931f948c0b81fb5541418fe7a4189075fd5c5fa45f43a1d0e01070dc1c391760a180187947407c8c1df006bb41af306be5d8c5941d2a767771075c1d4e586c176806d80cac25a142412b12a018a55dc19bf579007c42d1e8024ae0c03651f64028b906e8c1b6907dfdf901c65075e81c3506bbc1eff007bc60b21f51f33cd9070cb9728044fc1d6a76b7ba56a4e80065213041d7706cc01e01b3806cd1dbc5d41c3216f061c81efc077a41aec0748c1bb273e098915c819ba57400283857a3fd22b472123d6542090448dcf4033f0a3801f752fd007a4933e1341ef187b42b0791de01ce40098731041cad56473706b841ef7070b5da82a1d02017ec7bb237db97409041b790b77be4e04a30ba061965f2d968156757300406fec00c1fb40029428e400cd84b079478479c2906f01ee40e806aa828bb075c41d6b06c901b5b9d524307fbdfcdf99ed48c5fd9ee428b906dd01b2c0b24bb467094f41b02d5eb8186047e56356f004ac794798cd478c28c27e551ecc1ee30e706aa428ba075a9ed01b2b32e1b3076b01d702307f506c8c1b1b981baf07490ef81b21069d41b737f20a2e01bf1060dc1a6d078982c93b818ed33047d4ec (cond (Nat.blt j 35) 0x10cf06307c00329c07a002181a5ee800833a800307406ef001465588401547e20052decc0144b9a1a90053bf1f2005067071a00141a41b3b0040a462600406706cec014900407ca400c1f380020a190064d401946b1a3130677a05c1e0490284186177806de01b6a070985fc7d42fc1bf2070b02150c2012be06df4c947fdbf41faf972d61b04029484410f662a07da41a25001d1d45e3b238c2c18ddf01f41faa07dd81f321e7067a802a5d00106cc41c211e47adc8eda7a05af59c9be01a226270022600fd7ad002481b3e004078065840148f41df70050a2b018630087746ffb594a41007301b62007072075a00181c41c3400576f2326a800506623577e0057c0141b4196e005441b2b00406806c9000c28eb0033c1e2100307cdc00c19cc1a9002066071ac037a245c0a2c70c195d902ea1ce01679060a5fe09d0183976107cf41bf306dbc1b6566e73b7b6064cc1b2f7ee07d95bbdfe41c2f00207ca800818819a70047601dcec00c1801da600406d8800c1fab0020a1cd3d80097a400a1c5b1fe48dc05982f820a0d41d2f072f01c2c061c81bbc4f407c881e6f079841aaa06aa01c6073852906081fbc9ac183006f801bae7ad36b4b8527007e9136f688802f5ea55d818772ce281daa07690192306cf457e6777342941b6506d845addf0688719d841d76070fc5f0187f47a077c01f29 0x40083281f80))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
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
