import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,true)],[(3038,true)],[(1948,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003dc03b72941001d0032ea4410000002fc100edb840400f700da9820400f500da9800400f300ca9820400f100ca9800400ef00ba9840400e600edc730400f000ec9750400790ee00cb9700400ec00ca9770400ea00ca9720400e800ca97004007100ba97604006f00ba9730400ab00db8750400a900db8710401c032a1dc10029402ea1c810028c02ea1c01001d02e003261c41002a803b71941002a003b718c101900fc9650405c03b25841002d9500cb9620400b44c032e580101100ca9670403c032a5801002b802ea5981002b002ea58c1002a802ea584100f00ba8670403402ea188100d00db761040501e80325d94101207800c9763040401f802e5d94100e00a976504035b00b87650402d900b87630402402a1d8c100700a876104009b004140261d94100000003c1000001f040261d8c100e00ba9530403002e6140101f00c9755040740325d4c100600b9750040000009f0402e1d5c101b7802e595010197002e5948101700a965004054026194c100000017c100edc450404c02e5918101100b9644040000003f0402a60c8100400c973504000000cf040325ccc100700b963404000000af0402594d810000001bc100b962404048030c854101000932130403801cc84c100c006321304028018c8441008004321504018010c84c10040043211040000008f0400c840c1 (cond (Nat.blt j 2) 0x40274ca32109040272c932109040270f63210904026ee63210904026cc63210904026aa6321090402680ae6532109040266f432109040264e432109040262c432109040260a43210904023e64321090401240fedba80401220fedb880401200edba880400f50dcba880401f40fda9880401f20eda9880401f00dca9880400f60fedb580400f40edba580400f20edb8580400e60ecb8580400e50dcb8580401e40ba98580400ea0edb758040085a801b10e70edb6580401e70ed96580401e51e80fb96580401e31e60db96580401e10da96580401bf0ba96580400bb0fedb480400b90edba480400b70edb8480400ac0dcb8480401ab0da98480401a90ba98480401a70a985480401350b975480401ad1b00b965480401a10ba98380400a70edb73804012d0b975380401a51a80b965380401290b974380401a40b964380401650b954380401730ba98280400790edb72804016f0a985280400fd0b975280401751780b965280401690a984280400f70b974280401720b964280401330b954280400f10b9732804016c0b9632804012d0b953280400eb0b975180401631660b965180400e70b974180401620b964180401600b963180400e10b9721804012f0a985080400bd0b975080401351380b965080401360b963080400b70b972080400f50b9520804008400a0fb00edcb50402003b72c01 0x100daf25d0864100afb2d90864100bbb25908641006fb19508641006f29950864100df3fb0c864100de8ccfb70c864100de3f24c864100dd8abb2e4c864100dd32a4c864100dcb260c864100dc3b1cc864100db899b2dcc864100db329cc864100da8cbf25cc864100da3f98c864100d9bb58c864100d93f18c864100d8b718c864100d83e98c864100cfb698c864100cf3298c864100ce8a9b258c864100ce3254c864100cd85f3d94c864100cd05eb994c864100cc85e3594c864100cc05db194c864100cbbf90c864100cb3290c864100caa5d0c864100ca3d90c864100c9b990c864100c93190c864100c8a990c864100c804f9950c864100adffb72824100ad7fb71824100acfb7298241003e7fb5d8241009d4aeff25d8241009cf2a5d8241009c8a836e1d8241009c09fb2e1d824100690a9fb719424100a97fb71024100a8fb7190241008d3f25902410099899e61d90241009f7fb70c241009efb718c241008b3f258c241008ab2590c241009d7b718824100483194c8241003fa994c8241003d1950c8241009b7fb704241009afb7184241008c08c661d842410099fb7104241009c725d04241007db2590424100987b70c4241007cb258c4241003abd94c42410099f25c84241007b325884241002f195084241009f3f8c84241009ebb4c84241009e3f0c84241009dbb0c84241)) (cond (Nat.blt j 4) 0x10108a58b042c1012d0c86982c1012c8c85d82c1012c0c85902c100c914858c2c100bc94c9842c10118ffb729a4100fd9187fb71da41010ffb729da410108ffb65da410108519d0efb725da4100fffb6a5da4100ff7f2a5da4100fefb2a5da4100febfb61da4100fe0e990c7b721da4100fd9093f6e1da4100fd3b2a1da4100fcb2ea1da4100fc0fc7b661da4100fb8fbff261da4100fb0fb7b261da410108ffb72924101087fb71924100f950aff25d924100f8f2a5d924100f88fc36e1d924100fe7fb728e4100fdffb718e4100fd7b7298e4100ee4ffff25d8e4100edf2a5d8e4100ed8f936e1d8e4100fe7f25d4e4100fdfb25d4e4100fa7fb710e4100fcfb25d0e4100f97b7190e4100ddbf2590e4100dd3b2590e4100faf25d50e4100ef7fb728a4100eeffb718a4100e80ebb6e1d8a4100edffb710a4100da3f2590a4100bcb2dd50a4100ec7fb72864100ebffb71864100eb7b729864100dc4edff25d864100dbf6a5d864100db72a5d864100db0deb6e1d864100da8de32e1d864100da32a1d864100d98d9f261d864100df7fb71064100defb719064100cb3f259064100cabb259064100cf0cf661d9064100dcffb70c64100df7f25cc64100dbfb718c64100c83f258c64100ddf25d4c64100bf32590c64100d9fb718864100cb0cb661d8864100dbf25d48641007fb29948641 (cond (Nat.blt j 5) 0x1016be5d30cac1014d25930cac1010919530cac1016a65f10ca81014ba5b10ca81015815ba1daccac1016ad5b21ee58a81016a616e58a810169dd6e58a810169692e58a810168e12e58a81016850ee58a81014ca1daa4ac1014c21da8cac1014b94be1da4cac1014b21db706c100eb2d93706c1014a12da1db286c1013ca593286c1013c258f286c1013ba58b286c1015965d7186c10158e5d3186c1015865cf186c1014fe5cb186c10139258b186c1015d9ccb186c1015d14cb186c1013c92821db106c1012f2593106c1012ea58f106c101192dcb106c1014be5cb106c1012d258b106c1015998cb106c1013911ca1db0c6c10149e5d70c6c1012b25930c6c10148e5cb0c6c1012a258b0c6c100ec194b0c6c1014e24cb0c6c1014d9ccb0c6c1013e65f108681013fe12e58681013f54c0cae58681014b9cca986c1014b14ca986c1014a90ca986c1014a0ca1d468101498ca1d0681014914c9d86c1014890c9d86c1014814c9d06c1013f8c9d90681013f0d894c9906c100ce15098c6c1013e0cf94c9886c100db14990c681013d0c990c681011c90821db282c1010f2593282c1010ea58f282c1012c65cf182c1012be5cb182c1013a0c87182c1010ca58f102c1010c2587102c101388c87102c1010b25930c2c1010aa58b0c2c1010a25870c2c10109a593042c10109258f042c1 0x101b8f25fd92c1014e997f6d28101acf72b992c101ac771f992c101aef25f992c101a8ae1f712c1019a2ddb712c1019c21db712c1019ba1db692c1009aed7725281009ced7721281009c657721281019997d21db292c1019cae1f192c10198e61f192c101a965d7192c101a8e5f299281018b296e5d281018aa16e5d28101a96a2e5928101a8d9921ee5928101a8616e59281019afb73d8ec1019d725fd8ec10199fb73d0ec1017e325bd0ec10198f71bb4ec10198771fb0ec1018ff72b98ec1018f771f98ec10199f25f98ec1018e771f90ec10198f25f90ec1018d771b90ec1018a2e1f70ec1017baddb70ec1017da1db70ec1011f2e5370ec1011d2d9370ec1011cadb710e81017b95f21db28ec1018c65d728ec1016da59328ec101582dd724ec1017d2e1f18ec10179661f18ec10189e5d718ec1018965d318ec1016fe61f10ec1016f15aa1db10ec1017fe5d710ec1017f65f298e810168a5b290e81017e65f190e81016c97821dae8ec1016c16fa1dae4ec1016b96f21dad0ec1017e56ea1ee58e81017de16e58e81017d692e58e81017ce12e58e81017c5d2e58e81017bd52e58e81016821daa4ec10178f25f8cac1015a259328ac1016a2e1f18ac1016f65d718ac1016ee5d318ac1015d148a1db10ac101682e1f0cac1015c661f0cac1015b93f21db0cac1016c65d70cac1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x14d6cdd5318ec134037736d51af83f7256010ae3ac42200dcb800421084201085210805509d86c1527641a042a550a01426954c63b06a3190e81b85c64b042150ca01e64320904b850c9842c195c743a054bc3a5d4b186c10fdc75804067c36633c0fdc328043f7262010fdc858043f72120157e00dcba2055fc1e4ddcfb539db89466a5f285c320a061530cac1205ccc2b9327610a04c90fd1490c0f4ba8c64b0610b186c10a87438058a8ac661318ec10a843280401e0381c0db8de8031d8c014ed3f900c73230510763108042a1cca0105421080548c5b509d8c68100c4313042a1d0a01076431804394dec00a43ba1ba5e92a200a8754042a14ca011b40a872180661718ec1985c32b04300a85220407cda52f4fa485d8c281527631a042948420100be6ebf7268100c86ebf7228100bd6eb72628101c8ae3729e8101c82e36a5e8101afb71ff9ac101bb9bf2e1ff9ac1015b7b5ff1ac101c8fb73e9ac1015a7b5fe9ac101b95caf25fe9ac101b921fb69a8101b86a5f71ac101b81bbae1f71ac101af9bb2e1f65ac101af21f729a8101ae9ba2e1f29ac101c95ae2a1ee5ac101bbfb73d96c101be725fd96c101baf72b996c101ba771f996c101bcf25f996c100aaee372568100aceeb72168101bca9f65968101bae5f29968101bb9bc6a2e5968101bb1bbdac21ee5968101ae7b73d92c1 (cond (Nat.blt j 8) 0x42997a48dcddc3a421d50a010ea1b046400fb45b42880325d4410b373d22ca84c63b0421d4ca016245383700a113c4aa0fdc748046ac6a421d50e0156a08432080421d0ca013bc2285b60a9742805d0b186c101c8cfb4f8d9a9c7e700fdc94042a98a02b18a8491089a4ea4003718dc11e94018374b538900a9850059ec3f661601060854c62b0615318ec13ed0b50b408d851f403e63bc6fc6220a63ec0a30a56240fe47217c0aa0ac33c0543208042b42a261358ec15aa6b30a900ee59811bc98d9f8cddaf99d927bd0a072a985c62b042e42dc2e14ca010853208044d15581aaa1318ac101bd0ed0ef98ed7f03d8c4bc00dc635040318c881060a12988f19bc6e8b7750fdc838041e1c88032a0dc10fdc948057d41e54fcdfd6f4e856ec031cc8810a50fba3280559469cef403259041bac643a041bcc85a964a057b9d06900ecdba4ea58c003eea5017ac06f6f97315ee0725f00ea3e83f443e781b88fa9d70cac1ba9c32b059ad98c3ee9d6013236aa06a3b500fba84043eea02010fba838043eea12010fba858043eea0a01a8c320a06a130cac1a85c32b0402a608010fb852804a53a4ba4661a0547632a041bc1fd5cd1ba7c31b041f56d8029c84010764328043ee886013ebbac642a052421630b042150860100decdc586e20b35211e6318ca8110d81690d8a631cca8152716d30d 0x10ef07f4be230005a19a5dd0b9c046c7791e26aa1a46220730744ae52e1380b063c56a77b5a20f81aa4a20608df8dbbcc7ef4a86b4eca9639041803fb2a20106113a0eb4b6a87c64b0421d0c6010c3fb262014ad4b16fa0637380e5144d9db84d458804666a40f21a417e5fc7fd19289ab9ba51f02a9591dd5b7439f2a590e417386b96f47ae7bc4a75271316356c4f66170c6c10d806116a13fa97c32b05da804626a00ee1a017a5f87f90ba6308051f4595aa5b9128d48c4b42958c5dc17ac92859d073e517630a069d70c6c10b8510806e369d681010c90f19e85d03e5e8c0372a14100fdca4059f9b13a1386ff6f16e96bd6ae560117c0e7690feda7807b6a58e41010b42ea0ca010f377b16e5e012d0fd0085326040210c9810ba8438043a97c65b05c0109c3b9dd92f5bf1bb1b90e95cb01c41caa5718ec10b6006958fcfd5c726265a97c63b04a0068da85ac1af1bc9e91dc9dd059518d1bd78d3bc1c47edcf03e54aea5b10ec15fc984c32b0448c0310c8c1982c31b042a82ea08601474a8c642a0441223f162572e2aa5f4cac12b20ba975804017a13c7ab4660b10b23a2ed64219043fcca75d64b042e9d4a0101cd8fd99f5cb45d82f5d9d8f03818f84e10d91881bdde5408752080421d486010a87528042a5d4a010065201050856dc1c5d156c52f5f006530104f9039821d4c201)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x45ac5b1ec85bc35737870b8542804023143716b0e87a62f100187d2304e61c18211f225efc19285a44f0566060cd812d12f130131063c03f2a1718ac1a85c63b045945984d459deb45a8256e4341680e50bd2ee01ff87bd58e63190e8126e5de85dc45ad0a98a10b1ec43dc5b85b48d99f1016f01fad2d4187822b4e10fec9580510fec93805fe1fe8e00c963305eadbc04f8b91bb85c87a98e019286e24786bc6b847a0a40bf7ad7a917f660ba9c63b04f2e700c9731052da57190e81ba9c64b05de5d84a88495ba02a50ca01521760b0616a4ca8133250c42410b85218042150c601b8dc75a044c004a67bc1fc06b6e21666e41be4bc4e813263c5bc568443a9690cb1b3dfb52c803fb25010fec94806ebfb2681244913bc3b9dd871723310fe974804417d46c67e1780a5975e32b0529dcd03e03fea17192c112501ed47d5aec4fdaf46dd3853dcb16d12c5690fd0e10a87548043d129007b347d1f36bb1292316b913d4bf0874218045b4480fe92882943cc8d03ddd9c4a85e006b91b32775b106000643230579003190d012c07a51ee46e35ed00372a5417f0060c1ad46bd8b41f81fd2e54e458c2ed99dcdc6fe3b049c96b12b13b9ac85e107f74bc7617291720f4281d8842011231631723b185a962a0458c372a16010a54774bd0feca580450064321056ee97190a81dc6fe4b040 0x106113a3637f8358f5cdc8dc8d4500fb85406e1718ac10a51b9ec75219040060fc18ec7675b57838dd341982901e0182225ccc7dc3b98e48c4187626153f77300dcb52043ed4ca010fb542806d771ce81b5dc74a058b3b1d086417fa7f42fd56d2a50b667566db5c643a042d001560bb73f5375ad76b2f77f847b5bb064d5f8803990d412a27bf476782e50ca012abc94e63b040063813cc9cd3f41e1ced6a520b7444a8ccdec1ce47fc18bc063b83726160106b7f51a823a532674854963b042b8372152010ba854804cc4688b0b85408044e216a58e810600085436043ee15201547610a0418ad0ab1fe2fb29842416234ef2e9c85e63b05ce9fa43fb212014e343b84ca73a040062c9cb55ec40a90dfa81a9e7e80b423b069c95e63b047d97f806314612377a80018af26272a2240676dfc4193a5b6676060cc18314f865818e0087544043e9df998c3d82e8c843f03e0c8d8bc3f42ea5d20123206813d16012c0f61770fb8428043e6e371d2814b40fb6ae01ff539c8f53060b13cd400ca95705c905c8184be1c886987f93f15c9cc0182f4ec23a0640a87538046c90e50fc6e95ec6f09e46a5dd86ad0ec6b46b1ed040054326044802d50ca011b11a62711a86a90295318ec10fb0fba548048b80062893acc060987dce7e4064b56a53d55ac677676e733984c62b043f46d45ac2ea14a01) (cond (Nat.blt j 12) 0x12e91a8060c01c4ad419265bf0087546045061d47e83ac187122106212200c9545049a86b0186cfec7439040325d041015e0193b065aded8b90c1a3060ac18630f2061cc03254d4106b2af13c6dc2232b56236fd7fc0678dad5ab5a9d984f94dac032588c106c26b1b70e73c02a195012e9061b039c196653b23807622373b2f500ca6130654b186c122b4bd4e995ca73a0489d590891ee818671632210ba9548047f9d064aa12a58a81b4d952a0479765798ec13c056d2e317a7ab2a5063d818fa1f91c03a58cc100ec6330418643b93a10085322044d86ac18357fd1f30dd7190e811fd1fe7a32201f772f22200a815f9bd97f94c07e07d80064a959caf5b7a527f12c2cc063c15f56a47cd9df9bfb4e8138183f6620b56fc303b079d6c8032590c11f9060e080fed978043fb66201062980372600100dca80043f2ebfb66810e422f1e50e21be52a73e7f3163975d32b04053e06484ad0186b49df09d818e712300fdc630403fb19c166c060d42affb18c6415710e11bc006431304799698bb83cc7b95f08985f9ca9bc003b18dc16353bf7be20bc7b65d4e413e446e16113b0875108052d5484019440410b421080421c842016fab4d972a050c405747e5b8d975a046bc031d5141ed97439046d1d0b0c6c17ff014b418f02a30f276b2655b91b90a807c060c81826065ed7dc18839c187a 0x4021d508106094bfd7f49a18ccdfc18b227337b1f80a3062e99cddb41823060c4186cbad975a04c0639ed765d2811231c4d0fdc3ac1839065f952a58e810ba5428049c9521cca816f05a8b4d973a042b402d0c901002cdff4bdc19686217750a5417630a0551d8c6810b541080405bb0af7f92f3065917f499c18253f37710a11ff2a72b76b97ab46146916023f0a85d3d58016e818f0330065f5b1fa1e70ae7f82f217f07e07f06585fd89e99989981824068b14c058018791293ec3f06ac062fc18b3062941a286ec6a4438441d8db818ad2ab5e0061ec91b87f43c29f65f992c11c3f4327077f4b74b3594a1d06815000b532080421cc8201b5d973a05b880065d96cdfc48fcbac4e448818b8068859f50c4f9418ac061f8a06f061d1fb42801a250a71780770780629bf990864163e528061c4bc1ff02f0196b1aea97c64b05fe58d4cbd3fe5ca986c185ca43a04c0dc852804a852a61b04006a063bcba85d64b05ffc8881b00063801f9fa0b885bc1b81bdae819316bc7e626a5e07f400dc643040371914173663e00d6437055bc1d9042015202360730b5210805dbc187c2724b35abb5d972a0765f98ec10610639a61758ec1a85d43b05fd47e018805a01657be2b85b622c2ec506ac3e8186b108d1cb98d97b04c949d902814f92206e9062c8dde571cca8100bcc19607bb443dc18e8)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x1122061b0d987cc3c83cc19b52ba36c3686ba7b4061a818b317d464466325064cc1927063e418e10ed330069f1d81cf8af44ec3b019ed1366f8ed9621905fcc19fe137a85d63b052a81a6f0b9067943fb6a2011626230c7f468018731a37a93fd5ef85ca32a0400f60f50b921080549ad36a4a810f5a92c61b04290186e063f57e15c21729ce8100193a37a6245fa06180b90186233c63a6b07aa2b0781aca959c070fed95804384037254810659419630e10e200dca9006617192c11a113b061d03849dd898b90ba0243213f2e72ed0638c4f48f018ef5e63b02e32ee7e62e500cdd985cd498c9f5bf4ba003745fe0655c183c2aa33663427f66a3b222f603c878c19a76600f0063bc37b47340e41a927c2ed2ec2f97fa0649765f8cac10019325fc066fc18c183a2a833463227d6683b022d543b818ed6240b8068c03f81f48f03c0784380384ce8cd98f9aa1e8818660f5060e05ac18f572cd94e63b041e418f25e13c4e08dc4e4ba4af8e9ed76612817e0ed961090429a50b186c1943c61b05d0a986c1b5d942a06d729d28107018bae14a586c12f513785a763a043f179019ab060e82ea50a01a94c63b0405e5062e03d14a10c6812b500d8c19b05e313c1c182b325679060a418722270f333b061843c819a628b0ba5408049ec3e5520842810b77b1b4d982a0660b186c1017a0cf819ab (cond (Nat.blt j 15) 0x42150c2011fa6e7523773a96dc3b043b6a5e010c7fcc832a58864153400f9cd63b061d4187127400fc63507b6bf0ec137b75da32a043b5d520100f888069a8306ab1eb09e51e32a5d4e416a3062cc03e0101abc0658d2f00210c9012f6061e41877276975a63b0400c18f2063c0e94dfd8d5fc418af23600263601994eec18ea0628cbc5bc4df52061d5ea57956e5cbc19204e31323448ca258c4182b53d5630c4cd0a1d4681130001979064c0ee598d006284bbce84dec762f060a43c16bd6fdbe5bbd6dc18fe3fb2727bb31de4fdc9d11ede9cb12122e365d2810b8432804187d32117d66777f7eb0dc8428042ea10a0184ca53a0493a4067dc18a617522d00ecc187b6e9296c418f87a1143ef65f996c13745b86f23f426b7b400875340418e00a70b4320805da01e80065bcebc1926639061dcdc46006532105db8b916d1bb8fb1b916b018f33f02677b0269470064a5df01a383a0061d0be05d18f96e1c89dd9df81868065ec19796600f8a97d65b045b819f00f82ad27984a963a06a371d2812e22652686217fb00196a3aa634128061c8db019bd061c0bd19d818b92610b5068e1117916013d15fa83e89e151d8c2812ff5b17310608c6d818e66394bf2a623600b7524057f02dc842010fd56b0ff0fa0ef0f20f01ec00e9819f363023d0b1342e150e010075431044dc5cc4d418bf26e 0x41b2e7e87e6626cba9219054b527a35ab0763208043b699601ba6dc3b049ba4cb042c184ba62a0418a4a62dc1b04006a841e90d019b722d6f83f6067f01984067064b003258d410f74a156d7bb4bf33b005421204ea8afc18e2140077401a7406cb5ddd18c019084017220a96218055bc0064dc1aae07434036ea44106cac180ea402590941566732009762705ecc18b5edafc9b0418aa964dc3b06ea770ec10ba721804192c75a932a07b67f0ec10eda758069f64ca81001a6f068064bca064fcaa031fb7ea6e63e4063e82063d1bb1b80ca95331591c00069b819c21fa6e53e3063e5fa49064f9bfdb8dae52d50f4ca5433052746f0019819af0668c1af80818f206091ca99e18c1680fa0193556c337062e19c13a819a10019ae06bdc19a21ca94192c060b5808193256b336062d49ec00640631819632a47325fc0668c182c06aa818fe06895a9818fc3e072a6fe6e227927b27a138065fcdd96aa15258ac1954c62b043b6152013f185dc73a04b9007c192606bdd8067e019f61ba0ba9738042ea5c60106af1ebd7940329cdc16fa1419a5065e53b01aee0064310043aceca9641904018c80c143f2222364ff4b5060e418a93b532a064994fc0068fd83f24419ef06bc07ac02a58d41ca9630905ad1df8ec959019b80648c18e80ed8758050841d90860136aca96429040190c0c143843a)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x5d53186c152a371d681508f29771ce81172635012a03b95a18a8cfda8818746362fd474a8dc53a0404a677447433d061c80066b83adc95cc41aee06c801e41aa806ba01f3fb69da4173800da97006d369ca812314a80a64702340679c7f08d9a80db00066a839cf0a0075064cc2078062b53cdbc41a22003981b7e3818686ae0096435053acb881935561064c53bc1b75064855d4196907e06a8863ae4ed85a974a04197a065d83b6a1601062bd0fdbb418a3067f9addacea370ca81218730a04bf8047a0bf0e006ba4193433153a066dc19ef07906af41b7600543240573ac66eb71d6810ba53280697718e81061f0031d80c16af274a5dc32a04b00197c067a81ae04730b906af01aee064f41a7e07206ad81ab20670e6067d8ca89b0185cdc03298dc1434ba7dc6b041a390a378680e80a812063fc19215e3153f41a8de5d2a4ca81066b4873ea75dc3b041983b69d20100197606ae91b42cc19f0266731069c01a6c06106ac018ab7f500c6303056a1691b82eb719681067d8be02e9486013640ba754804dc5cc418056d51d886816ac08541080505d882810018e7621c30b0552a58a81a5dc62a043b695201001aad0a60678c8e5c91088197310192a7cddd6b035b484a932a049d586257a700196706aac29019e1237722420065c402ea108184a632a04a0649819280699c1ae006bc50 0x10e8065c93c12f0947285b632a043066b419b15655a387dc32a041926730013bc1b6f069e01b3c1352c891fbd2c419e7065c401908441069ec03259141c94210904019484414e90a852180616e50a810bf065a52cd1a41b6f06ac43ed8a61650ca817ba57687dc42a041925421c30b0404e506f8d74af3732ab2f2081aea067941aad066f58b55fdfb43dd0f42d419750f846120012a06cc5606f881aeb0b40f746025fc129819bc183065987141bba0096322042c404e212806ba441dfb929019f5512b0bbc1bbe43a3f9124096f8fa818aa0049d6cd5ac186d060a58d5a9cbdc0065c030049447eb4a1067c82bc3c910b462b5292404be06cf84918c92a0bad2f02d01960064f81dd0f8a87d932a054ad7dc18650659c2d42e419e2004892f01b2b06ca42b03bce4a60da875805d8c03b6a1412e72a04b820032584c16b76ab4385fb191ec19ec066c5aa56c4ac80318c5c106ea17c94894982a1086010a84108042a150601621201b81937012d03e81b2306c843e4647e27a00c761305ac418b97b37777c7a0ab17dd6a50a9c8d8fd0ac2908420100c75350552a1ca815fa07006784865a003d43d02b81ab206ab81af206eac1979741ba5061dd694f4273e600421020489160f05ae1755aa12317d0678c19e17e64707ba7ae7726385b6225a72c61b04906d0eda848045067c419e96aa) (cond (Nat.blt j 19) 0x59e98893841aed014ec1dc6801baa1a1066fcfb80190c801067c2590842415a53f45fb06ad31d084241421760b05d771d2810e2065a01960064f01a3200ed7540568c3b550a0147354dc63a04006dfd4c85e14070c8cac19ae7f64f406be85916f95910f460c19765ea060a927f43bf06890de01a3d75a962a044a04b8053006c176066d0f8c1aad43e141972764064d01a2206cac5869d7192c10da9648044ac494052d0691d3bc1af513f5b94a606aa019a320606aa95e7190842410a87418069f7192814f40ba74280419f30b9014a0190010840c14e906bbc4e56cd2801aa2065f429d8c6012019fe66c065a83fa9f658a8115c523067bc2d42e9d06010fea74dc3b0485d0c28101d52106694ed129c8550c281069d5ff0006dfc1aa806db13fdb1650f523406684197f7ff06fdd2553841aae06ab0eb01ae70ed4c4c419af519cc93819e90af0f9218fdfc54c50a802590c415b67f67e0067c0d901a2b068a6ea7712c10f475a942a043e69f650a81a7dc42a07fb650e415019fe064dc3c404f806d941b7813e0ee065e01bec22d7f8065e81bf006a9c39819a866c0a762180460678429c2e9cca010f0066c0eb419b2066e019b656c56a5e27ae067a01af1375a75c43b041a200ec0f2a7dc43a069f70ca81064a5ccc006dc81a7b06cfd3c84e089dfc92d01aba124067a81974201be8 0x1065b729d486414bf065901af15f400da752054ec507107254da63a0538de93190c824106bb09f401e806c941b31638063e998818f20619019602d5a14e3b6bf1ac1ca63109043b5d4a0175da63a0400b957d53f069d59d59cc3a1cca0127206bfc1b60069b05e44bd4e81a6e53c065801b77601c24301bbfa96dc4b041ae65e9210c81b20ca7531906a5770ec1085310804acb2550864142a754a63b041a0de7190c42410019bc064faa77196810ba953804057175a963a05d2a58e8142608cbd0a10a8197101dd329d5064175a964a04c95042810678c00c1c3e2e100873240400a456806ed46b81a220623ff241a2c068a01ab36302ae06780182252a06980606bad98019fe7ba4e706691de819a25660a7643805dac196b068c41ae8068e43dcf901c836a5d60100a9752069f718e8113b1610158c1bb006f8c6a419440689c1aae2a97fd525068edaa419fd3fa0688d8ac1ab8067fd6ddac58dc1a250718c025d8dc1064a819be5b862e063e829d8ca014e77f9078068cd4fc1b3c3e0068ac1b41a6c0f113806c13e06e065dde85df41bd3984ec006eb41f1580698188606b8cce4182452206ca01a38145c9a98f572065f91ac3d41eded11b8fb41dc1abd0a76428054f57dc18377a1068a41821217640a043b81a3013806ce4e901969d710ac1069a04e84d001a2081abf065c8182e778))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x41b6d06ba92bced402365242b817a2b9017c04b08d85adac18c879c21d4c6014a24a80eda428041a6c531c60b0550b186c1067b96e293714e81badc54a042e90ca01002848b97a1af94fd6c81ab2497e81c6144af81b6b5aa17806b803cdb810f9480b165a7d963a042901ab7066958cb042c15a6ed9fc6b041a3373b0c193d46f177a7dc65a051ec19b6003fd6941abb071bc1b3806c811a43b65d60100ba756053ed3e81c24964dc1b04aa01b2b62e2a74ff7e0781b2997dc64a0400772240fa6b41d6801ab66b64344f65355a806aa085f02b406cfc1b61062141c310da9638044ec6d01bf2063b44e01927fc63209041af92a1542731b04eaca8c18fd2a206c998a53e9eec19b506c916fc00730f62205ba00feda505abc021cc88157a06ac1ac10b93c14bd6881aa2070c45a0361cca012ad06ce01b3a06fe8d46e06bf001d4c9810688019fe06689ef01c3e5b20668003729941065ec1901aa7ea9f65b041baf1e142d0ea9748041b3006bf97fc192fca64219042a85065c15a12503b5d0a0175da64a05d3698e8146846a066c405aea74c63b0403190d414675ee067e119400e71f106fb95b41aa36a306cb8a06c801ae84314e51419af062d41823632ca0b05c91c999d1d7718e814e206bd17dc196b5630750760774e87a9a643209041af15ec0038c7b41a7956d06e8818bb4241b4 (cond (Nat.blt j 22) 0x11e985a973a042e950e010729c9e94be97719281437620a043b694e01062b54ea58a81018fc1cac17b2a5072a01cba069853e019f7067cc1ba266f0618d00708c1b31070e819f52a9d7712c106cb9cd03d41ba7a97dc4b0473a3066f41ab5065f57fc7b41b350ba753804c734537642a05498c9d90281327410a0418a1a74dc1b041aa6018dc9f41ca40f027c067bc9801c7a06e801ca0072c81bfb06ca41c32067b43b69ce01068e13bc1ba16a2068d19e01b7b14196217e7be7e27ba1a6060c86fd2aea371ce811b985a972a055b018361be52a961a046ac18401e21290ba743804027610183006de4306c88222706cec523d32a06dec1a2e018cc1971068a41b7a009d0193806299ea99c81b79068b80273064f5e9c89019370da9738041afe065800071e81c781672717210e206eb81bac3210745a2073b97d41af54a0064068c41937063bc18e55e3061864cb182c11781727b27b03706f8fa63209041be40873108050a1cc6816f1273061fc1af9070892929cb182c10da9728042ea5ca010719d0aa58681278501bb806d8001d4c04153b491073f01822067f00250c8c1432c60b0401d0c44106da2a3710e8197dc43a05885c2e2ed9f64b042e94c201a5d943a0421f1002c83b69ca0112517c0ba730806169cca81ba7dc4b054b54a9d06810eda52804012e23763e4ad53123c6b4660 0x106fbc02f7070c05f97b7b7f25681005a07acbd4294191a06e9de9c1be27ab0084322054917981c31175068b9bf17b55a1e073dc1d29068b01d6a43a0699801d0c881009743505ea81a6006fbdaf01cb306df2a5370ec100a9740048f4b23a66a00ba7460552a5ce810e02680c2ec02950881068a48f43908fd7801af97fd063f41af52310e223200bacbb1a981a3a06fa41cad068fa9365ce816693658e8106489ccb042c106bc5fe4384025d4d4197dc65a054e01a73001cef073b4b94b986f01c6406dc81b70007320305006acc1aa5066adccb182c1062d87b07994ed5371ce81a9dc73a04f0b4402bc1e81cbf0790ba932804036a5cc14f3063e01bbf06edc18785b300953200459a57550a8100ed9540400738caec18f61b22bc1c1a2a06ee41c7d063f98e019a21be060894cc94390ae2e02a1371ce810ed84280610a586c106eb01baa0dc9848041cb5064981c09a429402b7072f86b4ad801d0c801068901bb3071dc18f8072dc600dba83041cb46311b6065ec6ddfed4b01b6eb71d2810a10a6a4dc73a0400d8d8036ea141066859e4186b5bb001cea070a99a81cb92b00688819fe06eb59e8186e6c1b3a070b81a6c523b75dc4b056cc1c7006fe01d61066fc025d8cc1072c41c730738ca0076430041a3f0619c1a651b506ae419a1cba761905ef01978065c969d1f82981ab426f)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x46d8d8c7075981d7806f9dfcc6d01a3b062cc1c6e074901ca0062e403194d41062d018ac072ac1df4062d81b32076d518818ae066d819226be2ac2b25b306fd0a99ef1fd018622a7071c579d8d0c99042814ebfed41090419b673672e00da4130419b1752a41b041bea066d83d46cc1d3b2ef1262f50e61b5064d888d994033c6f707590cf40371d101068d0031d04c106cac031d00c16f26be4ba0a874080418f573f6724397eb066b41beb6b5008b8ce0197207585bc83a01aa6070d41cf97224c1c2306fa01bbc7ec6f06bc4b84ff2d98802a1d101218a8031d8541068b01a28061991fc1c2506cfa615086417eb00c7103042a150e010a843080550dc42c1002a150a0114306b8418e9731068841be300891cd1bd81a6806f802b9f8199c0069fdb0a5432805b72c00cacca81a79070a01cec065b41ae7854b73b0615370ec10a43208041bba00ed85405a8c6b81ae7065064007f0c98c942d81a780718c1d469c1c41a60070074a41d3b06b06fcc1bb87bc72e57a5ff7e0488f42d0606ec81ae4064e04ddccb282c13818c92cf00dc756059e837150a010b554ca63a0401f7321069bc1bfe00dba71041a720ae072d41a7054da73a0425f21c1bf60ae2342b000bf801d5080175b542a0468dd7550a810f51a137d66b383e8193947fedfca5a0401ef068d57b14b01bf0007b81a365eb6ae 0x167c432c10b04906efa1ea50e81a73dc1b0459c051c076e8aa5906bb4a8477f933477f00853240616990a8185a943a0699370ec1c943209059cc038f2202a376750eb5977906e941aef06abdc061ed7a15f59c8192d062ac18ad4be67f064ac192f07488506b9dffc1a3f064a48a41a296a1070e57d41cbc075896b5cc439e9cb0c2c1071c41c300ed972804cf0bd7fb658e4116d5ee73e0131fc2c9fc1de07633a9401aab06bac1877579064a418a967b064ac18a74ba0649c0318c4c1065a97d4192006e801cbf7b0642c31b041e4215082017a24766be73e426310a041cb4076e81c296e52ef2f5060bdfcc1861427dba3109041a200fc752a31b041c2f0689c4e84e41da0feda939045a8ce44a88cc19a2234427610a0400dce8db00101c310030748000dcdd7b800dbe00101cac3a800437a067e00101aeb00406be800c1d7e52a002076c07bc0066bcdd01d7c37526b077dc1ce8072f818251e641e00dc934041b6c06ad81a7600dc7340403710d012e100c6306040318c44100c93130418e7063b418f500c7313056a40310c0c100dc6340403190dc126d0b93108041ca567b0fe6bc46afa6310905bb5dbdfb41bed36f087430804197a7e406fd15fc3fc36a5d201075903fcdd84c84c01c3e13163a0019a036600dc9440419f172100c9433042076f01c694aa06be00071901d6a6fd) (cond (Nat.blt j 26) 0x418686e3071fc43209041a21f650e8107093b67f12c1962dc1b041cb9002881fdecc284bbc1e81ecfe41b5f95e06cbc183f141ca5181c7d77d72e874dc3b05ca61f710e8163f7af7303786eb06106c8daf216d90e81061064a01bfe001f8fd42841e41dc9a035e506ae41a71064b4192f0619418f507491b9dcd4007507d077ecba81e499c1e81d8591a06cb8b881a0183a00763240578cdd1efc36e5062063ce16d90a813e5060f01cb96b72b006506300991eac1da6077a1506c9433733a82c899488021d4901001c01df607b3ef0732bd00ca947053b818818347ba1c1cb5627ca96319057b5bf5cb5ac819b3fc43109041b7c00fc64507b6bf12c173a75da43a048940069071077bc1cab3e830ad9c060b8da5ed0dd8a3796c1a7a6ad001a01c01dee2bd073e1e841caa3e70732c1b21398d0ad5b060b4da1ecc637525a6ac06bcc1a7964de02e990a011a937d369ca7543905ca98c6810543108041bf9001ac1b8f881dbd072a42e98ca013b2feda639041c6a001981801a01ca20633bf06b4c182523932936d27d75a943a05888dd5bf8dbc1ae6001de4073b9ddc189f06506406678acc1c792300693bd7a90097640041af240182223632626e2a112c00ba852041da006bd4019508416272a833b00da76707fb69ce4127f135270071897f0ea41c7f27619aa9be149d0c68106fb41ae3 0x100308aa1c9c00c2d819340031887730032819a600307580010a8d8800142cc18b1004062b801018f50040b8065e80110ac1ab700342a06ba00090a41b21002a42a82c5f882bc2c02d10a01f0186e2a2501cb4076f4b074fc182e060c17f19f5c848119d43e828c1abe0647e0074dc1cac768372070f9c06cc0bb4ad4ee4efcb80ae909d8c281427310a041a2a073070b800a60ae0b17bf4250ac2fb0a920182b079061ad1072c41dba27f0679db9c1c3b641b2d5ec073f0ac9ea41b2f3b6072a5094c428136e087420804dd729d0864136e36f00bdc9d0015084c16f200854240400a727107894bd02982801fcff81c81864281caa317b8dfdfa8bb01b382c1ca27b67a272f2062ef063f8d)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1948 : CC8.value h 1948 = h 7 9 12 := CC8.value_turn h 7 9 12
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1948]
      cases h 7 9 12 <;> decide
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
