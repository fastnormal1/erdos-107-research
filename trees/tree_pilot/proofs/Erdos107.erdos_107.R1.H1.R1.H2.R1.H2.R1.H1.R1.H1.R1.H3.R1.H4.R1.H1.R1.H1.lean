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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,false),(3038,false)],[(291,false)],[(1931,false)],[(1385,true)],[(3038,true)],[(1948,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10bf0b9753804012512a0b965380400790edb4380400b90b974380401240b964380400ee0b954380400a00dc97280400b10b975280400f70fc0b965280400fa0b964280400690edb32804078372cca010029c2e5cca01003c82e58ca01002f02e54ca01003a43b82e594601003b02e5906010000000fc10a982180400e70b962180400e00e50b965080400e30b964080400e10b963080400bf0b962080400bd0b961080407803fb714100a7003b72d4101a00edca50406003b7254101600edc9304000000bf0403b6e10100e00ca97304030032a5c4101d00ba9730406c02ea5c4100188032e1c410018002ea1c81001a0000033c100c9875040000005f0403b71941001f002ea58c1001e802ea584101100cb8610403c02ea188100f00db76104034032dd84100b00ba7670404c1b802e5d94101100a97650403c02a5d841001ac400b8765040069000009f0402e1d8c10019802a1d8c10019002a1d8410024c0061100261d94101f000001f040261d8c100500b985004048032594010105402e5950100e4c02e5948100c00a96520402802a5940100800986530402c02e5910100c008764304000000af040259518100400b9634040000006f0402e5890100000003c1008762304038030c84c100c006321504028014c8541008005321304018010c84c10040043211040000008f0400c840c1 (cond (Nat.blt j 2) 0x401e4fedc9090401e2fedc6090401e0edca6090401beedc960904023c1f5db876090401bafedc4090401b8edc64090402361f998764090401b4fedc3090401b2edc63090401b0edc6209040122e6532090400f665432090401aafedc1090401a8edc61090400bacb931090400ee65431090400ec654210904022ffc3210904022ddc3210904022bcb32109040229fa32109040227ca32109040225f932109040223c93210904022197321090401fff6321090401fde6321090401fbc6321090401f9a6321090401f796321090401f50ba65321090401f3f4321090401f1c4321090401efa4321090401ed94321090401eb64321090401280fedba80401260fedb880401240edba880400f90dcba880400e70fea9880400e50fda9880400e30eda9880400e10dca9880400f80fedb780400f60edba780400eb0dcba780400f20fedb580400f00edb8580400b50ba98580400fb0dc97580400849801660e90edb6580400c3fc00849001620bc0dcb65804016d0ed965804016b0dc965804016916e0fb965804016716c0db965804016516a0cb96580401630da96580401610ca965804013f0ba96580401240ca86580400b10fedb480400af0edb8480400740ba98480400a20dcb7480400b80dc97480400e90b9754804012f1340b965480400a30edb8380400680ba98380400ae0dc9738040 0x1009e94990c281009a94d908281008f9518c828100bcbfb72a64100bc3fb729e4100bbbfb729a4100bb3fb725a4100babb72a5a41007c0ba3fb721a41007bcb9bfb71da4100b93b729da4100c93b6a5da4100d80b83b721da4100cfbb6a1da4100cf3f2a1da4100cebb2a1da4100ae3fb72564100adbfb72924100ad3fb72524100acbfb71924100ac3b7259241006cffb5d924100ab3fb728e4100aabfb724e4100aa3fb718e4100a9bb7258e4100a93b7254e4100a8bfb710e4100a83b71d0e41009fbfb728a41009f3fb724a41009ebb7258a410078b29950a41009dbfb728641009d3fb724641009cbfb718641009c3b725864100bb8a9f6e1d8641009b3fb71064100ba8ab661d90641009a3fb70c6410099bfb70864100993b724864100b88a9661d88641006abd9508641006a31950864100bac8f3b70c864100ba7fa4c864100b9c5a3ee4c864100b97f98c864100b8fb58c864100b87f18c864100aff718c864100af7e98c864100aef298c864100ae7e58c864100adf258c864100ad65d4c864100acc5e3d94c864100ac45db994c864100abc5d3194c864100ab72d0c864100aafe90c864100aa7290c864100a9fe50c864100a97250c864100a8e5d0c864100a87d90c8641009ff990c8641009f7190c8641009ee990c8641009e6590c8641009dc4c9950c86410079bfb728241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012ba1daa4ec1012b11be1da50ec1012aa1db70ac1012a21db28ac10129a1db24ac1012921db0cac100ffee325ca8100ff6a325ca8100feed725ca8100fe61725ca8100fded325ca81011e10c61daccac1011cd0be1ee58a81011c616e58a81011be12e58a81011b552e58a810109e1ed90a81011b10be1da50ac1011a90b61da4cac100beae53706c1011d50cb286c1011921db246c100bb2d93246c100baad8f246c100ba2d8b246c1011ae8cb246c1011a58cb246c10119d0cb246c1011968cb186c10118e0cb186c1011854cb186c1010fd0cb186c1010f58cb106c100cb994b0c6c100e9e0b25c68100f861cee46c1010d60cae46c1010850cccae586810108a1daa46c1010bdccaa46c1010b54caa46c1010ae4ca986c1010a5cca986c10109d4ca986c101094caa586810108e0ca586c101085cca586c100ffd4ca586c100ff50ca586c100fecca1d068100fe54c9d86c100fdd0c9d86c100fd4c9d9068100fccae14c9906c100ab15098c6c100fbcad14c98c6c100efa1db282c100af994b282c100fa4c87282c100ee21db242c100982d8f242c100f8cc87242c100f84c87182c100efcc87102c1009e19530c2c100eecc86582c100ee4c85d82c1009f14c9902c100aa1485902c100eccc85902c1009b15098c2c1009a95058c2c100a814858c2c100999509842c1009b94c9842c1 0x519fb5ff1ac101583b73e9ac10118fb5fe9ac1014f3b73e5ac1010ffb5fe5ac101187b1fe5ac1014db727a9ac1016d15b6e1f71ac1016c95aee1f69ac1016c21f729a81016b959ee1f29ac1016b1596e1f25ac10169d6aaa1ee5ac1014a3b73d96c1015fbb7e596810149372b996c10148b727996c10148371f996c1013eeeb25d681013e6e325d681013dea325d681015c2eb259681015badf259681015b29f259681015a95bea2e59681015a15b69ee59681015995ad49e1ee59681013b3b73e92c1013abb73e52c1013a3b73d92c10139b727992c10139371f992c10158a1db712c100f9adb725281014fa1db292c1014f21db252c1012dad7261281012d6eb25d281012cee325d281012c6a325d281012bed725d281012b61725d281014b939e1dae52c1014a6a2e592810149d38e1ee592810149616e592810149a1daa52c101293b73e8ec10128bb73e4ec101283b73d8ec1011fbb73d0ec1011f371fa4ec1011eb72b98ec1011e372798ec1011db71f98ec1013d21db70ec100e92e5370ec100ddad9370ec1010ce1f72ce8100dcadb710e81013aa1db24ec100dcad9324ec10139a1db10ec101186eb25ce81010fee325ce81010f6a325ce81010ee1725ce81010e6d325ce81010de9325ce81010d61325ce81012d91be1dae4ec1012c51b61ee58e81012be16e58e81012b612e58e81) (cond (Nat.blt j 6) 0x13b65a73760e63aa5ba47236a1705733741e60b6ba7fe6b042e9cca010ba7528057a73c61b0421cc42011d4b8d975a04f0fb8528043ee15201162854c92b0545a171d0a8137012c4908005b30bb0a70790e33695ab43d33f16556837537f4310097545041b8f06d440214c901493a74c63b0421d0c60107107285c943a0449005ad0a10730bd33913f56236f37900e6435045c84883f71d2010fdc75806ebf71e81b8c943a040325d00100c9750042e9d5201273754962b0421d0ca010542108069d324ec1742961b042e9d0a01015f81c81902b8cd1594ff0ab91b2086582c11610ba8218054015ec3a51fc1bc1842acc9d4c028d6d4cc5588e8c03590d4133c5744261a23663f847c00dcba2043ee8ca011702620a873280421cc82010a80ba8328043eea0a010fba848043eea1601a84c62b042cea1758ec1a85d64b06a1718ac14c21d4ca01536753961b04c90214c4201a8c954a04327a438a8c932a044b405680b670e0782f44fd2fe3343e608421080421484201752961b06a31d4a81542961b0421d50a01754963b042150c601431960b07990c424175c943a042cc053c400372e08106b3273e9227075a8c953a040574edcfa9b0405abb8fdc7a04056dedfc97a04056edcae97b0405a5b8dca7a040567badc97a0405655a1b8dc97a04057fb8ca97a0405e457db87fe6b040 0x1568599a4ec99614e84a83f0598fb1089588ec04b0c5ad7c032a088100ca85205ab0eb0e9a0aa5868185a963a0455280e60b8532805d6a58e81b8ca75a04062e1220f413e3f02743fa06a06e72a961a06e329ca81019898aca52f1330ff0f113b3f76274bf53d2d8f8e9cc2b335a00ca83704ac0300dba810530af018a05d84c03f03b84e0ed17f92b0ef98812c8fa98892d08c0fd18f42d02ace988903f6a0a010fda848043f6a16012ef0b5167a85c63b042dea17192c10ae0e80b75ec0b83bb0b90ba0bc018e58885c14984a83d83a04c8fb97f92d94d00372dc8163437d0fdc83804aa03f720a01383f7216010fdc848058dcecd791094894efc98d8857fc3fb69e010feda88043f728e010fdca78043f72a20127e07ebafdc8a058e828d9bc7ccb842882f02ae9d758ec107949107b10ff1857b65d4e412351370ba85280405f362a00c9822041d43982e0488ea07e8ef87b8af01f42dd6ecea83e97b929aa0f186c137d1a35a60661b5167a8c943a04af81b831b60640ba0fb83180405ee0e20b40fe3ba2b80f63a45e647846c82c731a06131cca81731960b042ea10a01172a84c63b05d0e586c108431080405e60ba0ac0f63a822c0872108056b8df43b4ec57851e4ded6b17a4886a0b186c1a8c732a07b65c86410b821080402e0c90108f986914016fc2cc2943bce859d82e484201))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1c85e64b0721398ec1144895a021d50e010b85438065d6992c11ed01ab05c86e86806f11899cd2f001d0c8c11c2e10ca0123001aa56b45bc6ddad85e5495ae17945f46e50fd9c0adc9fe6b052b89b12e10d08e98f54996e82a1aed0914a17800372d4813b93b75a75d9b04951973a60b065d298ec10dc85480401d0c0c122d854963b042d50c20101a816905d05986c10d999c6993f96c8281accff1a986b86a803f721010a10a30a207e06a00fdca40403f698c100fda87040372a1414f700fa8640419819dbc8fc9900eca910568c5bc03fa994147e23c0cea0885c932a04067662500e6535045a44ec6950858a83a868c5f51859c54a4a4372bb72c0b80b146d972a61b040325c8012ad0fdc728042c88e07a86b86019c46fc4dc5fc59468509d8e12853c559c4965d698ec162b1b0521760b042e148601019b44cc5ec5d45845f50e59a5484032984c143a2fe0a082c741a060b1d4681971a60b065ce986c10073103065d2986c1975a61b049a41fd7e07c57a150dd86c133808543280406621361281724242a8201f873b4138ea9721904a842006b830f45ed47aa97e65b04063e13212416e3f462542c330ea97539045f429cd13523b46314063c13012216c42828f018ec6a44bc4845acfc58892ed4c4db54a43bd880329cca01a97e63b0769f98ec112e3aa1c922e369d681018d86915 0x4372a0a01dcafe9b0406f51e91bb2254a12a75733e5328410a05d06582c101bc97d87986e08891f9a9d2a1ae41cc1ad3e059c9a07e92f9bb96981843fb20e010bd37912217d01bc17d07906d88811f1a95299adc1c41a53d85949987f87e12f1bb1690294a892c8cd98883c1c8d1b18a01a99a586ff6fd6fb67966d62c1e03b856c281a04b01f4cc8cb8ca99544c1a59b5c2c46009732704ebcbcf23aa4e817510c96a10ca9438042a0f3406ec1b21fa1e01fc4a26b34fc4ba3e006806327201bad7f43adbf919dbe99a17bc6fc6c47ed2dc18d99131f91f36e757f0a04ad33112707832d51559285ac93ed2e433cbbc23bf06706227101ba97b86c07e07c86f87e92d9b995f81fdbe42ea4ca0135ab8ead1fddf82e4c82015fa0e86fb4646240606200624aa32e12407532634e3c2a57c8c884a19c4ec03720ca016f41b75636f847367c6ae0680604ed13c23d2790097430045919e42e9d0e0100a943407d90c824107eea7f64b0421d04201c8ea73a06506982c13a0b25068101af48ad7bc2f5bc10e5bb17e57846c468c7b52a555f55c7ac795ae55c41c91fcc8c3e41a8bec2d484201852961b0437214a0163763300dcb4204bec2d084201842961b0437210a012f00f66e31a653246c67d5cf4bc27a46266b12b6a3a64c61b0499caf4dfc1b83f64c6982c182c931a043fb20a01) (cond (Nat.blt j 10) 0x119d4c401db8af19c89888d09f94e9490dd982d0d90e07e0a807e87e53e9c8dcd43bc39d5d078cb90cc97b19c07d9a983a07a0be0bd0bc83fb1d2016c39152a58e8184a963a04688f0dca848053b08bc3fb292011fdc75e63b0440ba4218047a4c932a051d8076523922b2755314fb36d0098730050b10b87b89d87c20ea586815e13cc485e50a0c428101d859948d489c9c53dcda47ac9cdca03882e959c780290842011a931cca811cc94a84371d52011ad01bb1cf59848c488c9b54a508d3ccd9474271e726f7b376306e2330e57240be0b65630e96b60a573f2ff2754b5b4ca32a057123548732a05cea586810ba8548050a1cc6810fe0a101b99cdca958ec7f41a08b48ac99d3b5bf82e02c14f438d48cfbd6d59a44ddda92cd8e46fd4956dd9bc2c5ac01fd758cdd1a5dd002d0c98107f42a961a053429009743504af8ae8ae02d50ca010aa0ba4208042e90ca0154a973a04cd10ea5828133100dc844041e437290a0100ca422043710c201428751a0552620fec4280713a5ce81fe975190432950a010a9754805509d82c101c8d40ba973805cfd8987d87a08c93b96882a5cca014333b92fb00b8326045803b98886a0be0f982e8c82011f50a04ab2b16b44b53276310ff73247b008743005917c0a87438042a5d0e01688b82ea10e0184a961a0491941a6c8e973a04bd7a5fd92c1 0x42c92c84f81ed15aa06c2a226926a66622107e2221fe13f4ae3f02722fa0a54b057477d7af1691615ee23d6ea1462c400fdba1049b47b40260c9c11bf01f94e6e92b92ab2f55b10af4af13b57b07b13c6630781fe1ff1fb4569c1a49fc99899d5c5de9eb05984f97ac8eb2a3992c10feca2804635b96ebfb5e81218d74e63b0485e3bad742a04371d0a0137f0c401ef9b88ac8a90bb95d0f996a82a12a09a0bc1e944fc4dd790e89b80998e2760ba2108049aa8b1cc681bafec7a04e871d398ec1b8dc74a040060cdee1af0ab09f8ba15b9dfc4e44c56f96902892884b81ae5d398ec1635743960b05d2a58e81009743104ef08f8b98182a378009860305ad48ed8cd38d9fc86a58281bac932a043ee886012d085d82c1421960b05086182c10ca7428048b878d492ebfa5e810610dca21807a53d8ec1218430a072ba50a81776288a807357a62f467c23a6aa27a26c2b66244b6532338640261d00153b3ad57106f46f22f2b77fb73a76c1260fe5ab1fa2fb0b627b00ca943044c0af8da159821d086010a9421805d0a582c174c932a04026109c14c88980feca8804f84a962a042e108201b8ca74a06e3255281b8c754a053c729f98ec1009542704372a160185a732a05486582c185a964a04498215082012b2754932b0407706742642362a052637853c690e87e8a89aa03a869ed72a1281)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x5795fd86c06a18d4a90e94f850dd39dab5cc4addd9c6a44c821d0c2012ac1321336a24fc06290d8068092a7bac943a044ccb284b84bc4d05c89b44e47ecae43ac8f8d0eca82804010c4041feca769044e07f14a1d068117c2360b701edc182837672c2fc2ee3385b47bd5be7ef1a91a162e27d37e1b43ba4305f44e06a673a228060ed691d806884e4bf82943c83953c93c0ac8acc187e33a2b438025d0d012a57276b71654f5179b5c943a049fc2ea50e0123600b53260449418611692640e275a964a054aa586811f00b83108044ac4c08dc4b0ce55e54a1cc6811290ca520804329d4a01165c8e975a05d4a582c101ea9fecda5bfcbbcb84cad6c508d79c395394a9418717e217c1746211a733512c2f100ca95304ef8032a4cc15bb6771c1838060d95ac02e9d9410ba9748042ea5d60112e0ba953804b954953849d4aa49de9d724ec127527027327101fccd85bdcb9cae4c8d6fc2f52f45a56a4fec2c12ec9f4c949fc9f9ee85d05b17e59c4299d70900ba844042ea1020122827f0a20ad5715732b62700b200feca6042a0a902d82c83faa12011e00b7008540204ed2a3a5d681754960b042bc9a0295201fad46ef2bf2b12fb5b70b54b516107e5a15cfcc9d418617b216c1645f15ad06f0a12a516226c071563101b83d403b29d411b8448aae31d0a8101fa1bb0af0ab8be15f945b4 0x513fa3f63f413e1e7125126244f04fc42bf542761b04eb42e950a0100186d3bb062e8d84cccdf57e4ffd8e5bad10a87548045a0df8a8c4d058e16a58681751960b050a14428101fdc18683b676c33c061b0cb8de17f8182f1e91e166e5f4063d98d9a53c2b65398ec1200365d0010fed7480589d2aca858c48e418b2061ade00fec95047c0df91b1ef46b0b8c6b402d0c9014a552d3254e81462fe9721904cbd4b54ad02f52eb12713d24dcc4a481cbf4bf0006180eb9d90cd0c98dc17b018ee62e494d02e50ca015f5060987806e1994fc519d8858adee02ec4b002610dc15285262e82e9062d0dc0ba8e5b620021d5001009754404bec49216a58a812f62f7101a89c8ba43c83dcc80690bbed35d4a8122bd75e63b04ad41e00060e1f9dcf1898a52c32c2fe3685ee7ff1b91b163e1e43725fa6240bc0ee2f21af2f60bf00183773b32b2fd3675ed43f62324491484b8418ad1d6bcda578cfa42cc28d8954ac01d50dc152814680adc9b4ae03b022250e42261f43762f60018357393292fb3655eb43d6211224ff2bf36726e7fc1b61ae63b76d2622e4528431a041cc5e41d2d75d0a810018323262f83625e843a2bc3645f42ec2b10b60f82af0e90fa3740018317353252f73615e70c1f57cd1dc9b57f4895ea85e429ad329ca812b117900182f37d7333232f533f5fb4f5061f085bb7e4) (cond (Nat.blt j 14) 0x44f0026149c10854218042d50860132c137b5ca74a044ccdd803f50629dea4cbdeacdecdb4edd8f4186e2282206ad46b7251d6dc3dc7fcdf42bc6fc18e40f60f877d33b2784af7275b93313b9063f58cc183c7a70a043906b060a8c8c329d520116e753960b043901f09d08614c28106c061cee35d52813261fa0eca848044e000628418303ef7a53753673b1637061a08887e9a9c8b4eed194ebcea59b4187d7352366634e77fa1e92bd4818f00638018be0aa1c19663201ea0042102053b1eb4c932a053842d504201754f88ad5aad32a4e810a83315ef754961b04db0be02a40061ec182a3e93018b87f877f36f3613ab631061887f07d1a8489ced4ea4e8d99c187772f2306ab7ad27b062b97dc794798533a1ed7fe3396ef0ba954804484032a54410a01f084ca53a04db94f08a4cb00061dc80639818b60a0062d1decdaccf4e9d88c182c62d060f87e07c19f4bb0fb50ece94186437f663061cdcac78d0a59949087acb98db4be03d17a4be41ccd9d594bdcbd40061d87062cdec9de8da8cf0e998e12f0ac9888182b62c060f47dc7bd9f0bacfb0e90df9988187272a22b6a64287a8276062a57c9991eb87c018233b60a15680b854280418a02222654b31ba1bb1bc0b8520804b9d082172a5281005320206a50c82411ed2ef0018707743643363a062663c7722f863e7a81ea062564 0x16bb15a6ff258c241fc96439050858c2c1062f4006aa74dc3b05e900324c0c1421c30b05c864c2c1a7dc42a04b0119419018687ed3ab7f77f57f17ef0a96438069f190e8175a943a052c99f88062ef25bd0ec134ca7dc43a05dd0031900c15fd217640a069f70ca810ba721804069ef58969f718e811c518060183400c9635069f724e81062c03b69d601620edafc9b07f259024101267766d365a7c943a04d89f880401926064edfa5faced6e9f25ac1632004065840190b83b61d6010057f8004060e000c18630020638c0062e873a03ae3ea62a0034270dc8758040118ac00d8b000818b30018b4064bdee0de9cd0ea0f9018ba73266a660122061ed2f0186946623522d6ba4780ad07151ea9799791e81ed08b0187933e20cc8ea8f982f07b018f11203831261280a97428044a0ba83f8e845a44b018a233613e2a21612a32713f33730018b27b63a63783e263e4640619d27b23306687305e2061e48cc8adae11d88a8ea02e87a818ef0fe4ba7325e433c3e4062e02ac1bc187777e19ea019607ea22c0b942180423f12a12a0179177250cca13337f33413c0018b0060fcff9ed0e90dd8f8199818772312296b623c3ea408a0e982ddcc18f11884b8a0075427049842a5486010618deb8cb1cb16f91c82d879818eb0fa4b65e03383e0062d029c1ac187377ae97f63b05f9489c0261d401)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x100cb9330485d8c28185b932a0560618ce537013a82fc3a43913992b861c8061c90c01bc186642696421090616d90a810dcb1c895b93ea1f250e81077061dc04e60bb0e50b9061b90b01ac18624aa422566060e16f13882a1d4a019752109042a1486015bd062f93c725884241c9421090401d8848185b942a04a154ee1f70ca81759432a059ec18697f187dc43a0400ae0ba7f552b07406194796c432a05c9800b30b80ac56153d5337256fd7f376b4e5062d01c65930cac10720764218042a1c860106f87dc42a0404b40a9060f01a2f192c11e02a14ca010a85428042a1506010f856d754931b0418367f8115a004af0ae0a97818373f550182b0619c1fce993068a06fc2e10884062a92a69f258e816f23bc060d14c951d8ca81002ad2b018af062cc18343f23c21d502013b932ea75c63b045a5bc018242860eda74807fb6a4e4107475a932a05a0875218059d80a74c32b05d2a4ca817f3ba9dc3b0400a0a7dc65a069d770ec163f7b900780fc1fe019c007a062d11f41f018253e3009753505fe01b0dcc1834060d8a066f8b061fc18a30dc732805f9cfb0df25d0842413ae0680639418751c1826060916a75c43b053a72ea50241feda94906ea7712c1721940b04181ea5a633640062ad1d01cdf80f9402195041066d4021d5181061d41d90ca013a12e100c7431045b8e8b29d50e41 0x1edaf96b04012e539063851fc2f818b50a657f063129430064f021f8121004b44d44c04ad4e04dc193f063811f82f418b40be00ca7370418ad0a457d061063c418ef00ba8520590ed852804193012585ba74a050ac19fb064dc18ae402ce15370ec11018a16f100fc9350418660fe53e0bd0ee0e224188a064ac2b41902b03f43a69f64ca81303d80064ac197b079081e83014bc4884b81932064d818b747557753b0b80b977b0bb0b70f40fa0f3014b84b419292c1931062d91d0306189de83c003190cc10b50f00bd0f20e90f10b70f8014b04ac1927401b01977064bc19330b70e80a94328042ef2590c2410be688550c2810f506488293fb650e41203cc2fa9f650a81217430a043ac00fa52512407256b06480032590c1760065bce0f4062f819eb0649c192b00dc63404183d7b557300c6303042e81ac18ac6f20bc07d0e7a75c32b041969f10ca81cba943905dad59c2bc1a42cc2e03ac2e83a800f30fd0f1063e40325914185ba32a06eb724e81061d616a4ca81ba9c43b041e1d95ead49429018a16a50a810626004f70ea0ec0f6061fd0f41f018734f34bb0654d0cd6cd40097525055d8187c50186885b632a04196874c069b216d0ca8100cb43105cfd3fc28dd1818ee87dc93a05b061b01862061808964dc3b04036e4c41063a7b67f0ec10018ef0e30e10ed7f87326a86a6) (cond (Nat.blt j 18) 0x11a27f1631062ddd8debc19335f3103065bc1881a6a2a9f25928106633a1201b50fb2b05a84e017c006946806a825f1067f1fbd8bd49419317a97a71b8066c03fc41b4160005fc6a56a869d7c019fb52419fb1e9819afa96fa3b07ea58c241063f1de04f448c6c5d728ca81754a32b04bec01a41785a57a757f5e97e9062bc196756318032a58c123e2344f51818f02b40019a417d1a25a37bd5b57e70b74fd062b4a544cd05971323f306af419aa066a002ea4cc177e757754a93b053c818ed2b10c3729d201015fc5f8192573974a632a043f298f242c1063d5db418d7a43e14c5d770ca810ed754804057a179065eded0032e50c14f3064852fc19290648c4fa9640906a5bd0ec1761067c00175065f4197b00ba94305dc44d0a005b819751695741737b80a8854b93b05fb4032e44c1854b91b04032a1c01534064a9ea96893a8187a0c94328043fc02590dc1fa964390418f306a9c1972769203729d6012616e99281ba6c93b05d698ca810e40054210041802809293e8b0159c4f05844e85981aa1065b1d8c37299601063b92b03ac18e20b35ac07013643d4ce061c1f81ea9e81da04d1c829d3246c14775771340b8063d43d699324ec187da64a042128207062ed6bc0161007421005c079f9643090590f242c14f10dc642804053d13c0639528c7f29f24ca81120062d049c03e58d41 0x1061918906a05884964ca3b045801839065b419670ac964a32b045c019fd175007a97d47c87d15066ec19bd7419f01be065bc19e5065ed8e58ecc947f8cdc21d5060152236916e0ac489065a01b81836066d81d4b74a962a0419fa00c962506ea70cac1170cba930904192a0096303064870c2c17bc74a921a04efc01eb00fa635058d55ec1c01c401e94819e500c963304182ffca963906a5b0cac1edfca7a041a6a06c06b75dc62a0418ff621c30b0401e22c19be1ac064cc19317771620b2063ac19ea56106694706906a82a5b28ec11c1938209001af01be1b45e11b61e02419bc1aa064ec19b148193d16706a80c0ab07b064dea5b10ec1ca9630904196b060adebd7ac4e85bf2a590e41068bd8905cc79cc813b02f8192e064b2a5b70ec10ac0eda978054ebb6bf0ec106175da32a04006ba06e06cc19af1ae1ac281935064fc18e3060cc182b7fd7f37bb35dbddcd8f57ad7069e0425607306898d9cff44b451a94b00c78848c29a99324ac10741a60760782c5f401b61b1064f418e176d2d57b9069d8032a5d014c1c01a233fa08699fe8ae93a834e8006d06bc6a9fe58e56c55e43cc3a0384006b8c19aa1ae1b11b300421030418bd7692b72a7741c90b0460ea400329d9c17eb5e376b7f5009763704192c4a717f065805801b41bc36990a011740801ad0720735fa0649801ac1a7)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x106be4e4c1b2b34be4f06a8da8819ee4ac5ae3030e22ca065a06dc0325804137a008b48bd8e88e5206acc19bc06789681bd86a18d88a819fc06bdd106ca4bdc18242da801aa1067b12a96b15a06c57e0e060f01ab5309ce55318ec1a7dc95a0419b607300eda7407f2a5824133fb6a5a417f70da93280406332322c1aac066c5a8419b5066ed5e5d7718e810b7064f9fb80224226631230241aaa066cc19b95776ed17f62d221067cc1aee201b202ee7fbca96409059d81a77067892816894f869c1aaba95c63b042ea54a015ec00ca9610419ab67b00c960505f99fb8dacfd869f2a7d8ec10b00660b1018a87fc8a489019b209b985e18987e95c12b42fc39019fa064d0182c7e017d7ee521001abb071067e4306c9189d6b41afa00dcba6043882f4062706f068887c019a1066bd5b419ef067b419ca065cd5e03067a42f052b7068b861a27f77ef64193f00964030571af0a61e50fe066d83f46d802241ff06d06880192d0619c183d318d65b290e811b9066c81a751b43802221f60650641b8066bc186f069d18bc1986cc0221068a41a277fe0b717c12adba930904186d421930b046add6a50a81001a7b1f05fe1fd7819819f91e7065e06179006521104015084817ec13b854932b0658f282c11a906488ca819bc07b708007b07e01b706419bf061067d07881973067a44f403250c41 0x56ad8a81c81e42b1d7724e817fc06cd658f106c10fc0763108041ae1931c40b04785caa4c681001d01908420167a069b87006420205bf41b617c02a92ae2b32a71b8085320805dbc1979076320805dd1ce9cb019aa063f81964004320205af47e81d90820101abc1afe2ae1b300875340421d4c2015f32c1837065cc1931ca9641904025904c1281d90c60106ac72ea506410708b259086410628055e57f673a942a06ea7706c1942c10b0419e9001af306b95a90a8d7a80194c841065a402590d41006543105294182bfc96419057f83b5d4e01c964109041864325410a06593042c1754dc1b0419bf009b49e72a590a410bc0064320048a01af16a40b9063900509db2a508641778232a588641962c41b041a7b063d87fc026d268419cc9c09c81a6e1771700698c197b063ac18e3062d418ab964ca1b05ce01f1a88032990017fb0764108041d8842011ff5b5941ca0b0658b286c17757675ba752941b0421d482010dc752804aadd7290e81fa432090403e991416695f775dc43a043b5d4a0101c06af4200988182d20196b0618430e1964ca0b041a3d009819848f88d9906ae819e5067a569c606185d7298e813b5096c81aa76a6067c92c00069808e48f840659dfbc182306ad8183b00cba9105606adc19bc068b8bed6e2a5fd8ec1008c48ed8f1406ad41826066f819e406add68819fe) (cond (Nat.blt j 22) 0x12a5376006540105bc82cc1ae600ba842041a7184a632a04a60900c94bf83a0c84ca82e41aed06c988bc1afb1bc96ca74a05bb81ae406b886fc1b01f019f20772428c02590941fc96429042c09c41c7f0742108059cc9b81c6106cb81b2a5aa071d819b900c943704bc819ec066b8a94c1a97ea2a4482e24cb042c184ba62a041a68a62dc1b0402f52fc0bf32106bf41af20b006b906cdb981abc06ae81901d019ea06f0651b76e022606d0630076424042cd518b81693250c82412b00d7b9fe01820962c31b05df419a5001b6d6fe2fd0718802a55141070e402a5914106bfcac0ba03b699601c964319041b210065421059a87f5caa50681225930c6c1065f49d890ba642806e9b70ec172a631a045d3258c424105431080402f072a641a0428699370ec1941c30b041a2800b9cb882a8bb05f9ac41aa51ea064a402a590410767e47e65ba639101b6556f066b86061127202a02edd7698e81060affb699241065b01aaa1402e32e817a6ad06a841aa31ed00ca947041ba5209cc1aeffca964905c06e128a96dc4b0448549d90681066e7f10c82411290a0edafc4b05d7690e8100b80aecaa819f50658c192d1dda4488806ba091e92802b32bf2b52ba07d06aec1b81aa21716a4069e81a780dca7380510dca728046ec18fa1e206ab818fe7266ea068067c81960064a9ed9ee0032504c1765 0x42e9d4e010b9068f419f70e27a10b10f60f80ea3fd06df01b7832036187a943a04cfd9b8466b335a73dc1b050cb042c106ad8037006db01bae732960b05cca442c1327410a0458c03244041a74dc1b041ab001dacda8cec1b2306c943e41b2d06d989a019a76630dac42f41a39063d4bb03b03803b69ce0106db4cd8036806d909b43dc1b2b0a2101a3d06985f070989981b39068c4ca0bc42db710c82410a52f300fc645041b6e6f30a21231ac0a60a500ce41bb536033b12376636506d843d01b287245c2fc1b9c263066881b360ed383bc1b696ac06efccbc606a8019f8067b0183000c9313043dc19c183d060fd8cdaca9cb0c6c1752931b0418a50f927f72733363b2eb2e400c430304e064e0cb8bd8076133433606cf03bc1b236ff482e83a81b317bb1c8181af973d72527d0a8742804a921d370ec17bb77f2ef2367bd527430a049dc2a148201001bab73c32f33533b3310f906cdc3a81afe6fa342d4395ed801d8c9010076420041bb30620054320059fc3801b3c06d80f06ca4036ea1416bc2b706ffd9b072e8009643104bade7b5a94dc3b04c889bc18366a36240cae190eda72804062c2ff527431a04ba8032533177a73e00a943504197d2752b962900c8c3b5cc01bb632f3260729c1ed9f19842dc0190c901209e019a506cc82b81c7e06784bec19f5066ddea557f32a30e1))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1069fd776f2284fb6bf1ac174da63a0407e0070bced85f4efc1bbb13e06a98187e54572c1819b47418246f006ec01aa80657a43b006c06ab81bf306f8d2f9bd1bcdafc96109041a3b3ab36033700ed01ba0061f08fc94bc001c2c3b317a3ba3bc06ee04ec1aa3061ed2008432405ca0210c8201066bd87ff6eb06a95e84196906fb81ae3066ed4cb282c1961ca0b04a6ec6a4252b5a95da5d3298e81fa631090403b5072941aa077c06a901d29ca9610905ba019336a04736a100ca955072a7d96c1ca53109047b43b5d0a0174dc53a05d3694e81063afb6bd96c1068a81b6ea9dc65a0403a97ac3ab06df01a7445dc0df180dc753804806fc81ba606ac41aad06aad6bc1bf475ca64a069d7192c1439066a41c7806daea57192c146606498032584c1fca9619041a221e175dc64a0449c07a406dd01b7f07a7c80087522042073e01a6b3883dd9cdcc006de4ddc4fce84187c27f00cb647041a7106f90a941a790618c3b9a8c183d201a6700db94104198ab04c84b41a22060882f4fed9fc4b041ae306de258b706c1004e9df4df0dc81b782a1601a7506db5ba857797610612b90a87538050cdd4a442c11300698c5c0f2e906afe16e50e8106280013606fa0db0de01b7412706cedcdc1a83c80219484107391f6e527c4c1a7006e06da01c3f06cc0da0389ab0010c81c13729d4864112b 0x40258c541963c31b044cff258c64106ef0fd0025840c106aa4fbdcc76ea442413a4753a91b04de57742a91b05400fd1ffc6f0ff81bfa071e0fa01f01c7e441aab0076320041c2107094186406fba5d5086414ad975431904dac0215090153c00a875405fd9d9cfa9bc5bc83ae9d6010b7767eba9319042d1a961c10b0418b7069f4f8c1b3b527631a0438cf84290491ca909cc428100fa46c5fd0fcc1c4183a664071cc6060e01c6506f901bef0709c1cf5073941ce34af307727063b887611647626ec141bb6101c6d22c22d236068e819e07653a622f1b0070754dc3b0590b0c2c106cb003e606f841bec075881ab7062b5d8ca00f946b4fb5fc0fbc1be006d071bc0190844100962150418e873b73c1a51a4060c81c21721087420804b73373406fa01af5069941a2f067b4197f754ca3b046b5cf4197873c425310a0658f286c15108c1c637781003e855106eac1af100f95fa0f9dce41a7853d181c6372e06ee1cbdce1cc10842068b9dd86e9206ea86a419e801f9cf90f994f0572d6c1ba70c1ba906bbc19e7632ca0b0469c6d41aa626c77601f94f90307181cac1be000ca967046d81aa606a81dc0326a0fa001c327e33b91a03b63e20600609c1bb306ef81bf616106ac41aab06aa41a018a17a73b361bcc92019b772f1c1ba57a1072801aa5184072c8f6f606585bdd285b981aa1) (cond (Nat.blt j 26) 0x17b0065801c3f1f81f006af01c26010e018632204604620a17a90e0062a41caa070cc1c3e06da41b6506d8c1b3f1d99c51018690691b1060fdec064330c1d3207b0678dec53c47e9cec2e82ec1a63070972a7d92c127d1fe0be1fd06af819a00018611fe436460071d01b3b0be0629c1b670a8543804183c43062e0729c1f802150d011ad432610b040150c8410637aa070e00190c8c106c881b3c7a2070b01c3f6bf7347aa0b607e06ae10a29f719281426010bc183a42d4390b7062801ce2070a81c35071b5aa92006410104215042010054211049072c108056dc3a83a65780f378183306af41bef427062c551d8c68106d4c1aae06fe06070f41c394e642212376a427610a05d0a442c1066813001833432070b8b141cac3fc073842b41aaf0717790b0061dcea5e911e81a2d066fc1a257f706a009631304f06606fa90881aaa76006fd0ecb2a58c641070e01c34dba931904ff0ea113ae1ab12c06dd00060bd0950910b10b81c2a072f42a41aab0ac061d59fc1b5dd41bff076801af500631030418ec063a9e81dd81d075a3753ca1b04186f06a94ff41bef73b6b0ca753190429c99cac87edd4f706c1632c10b041b6e0018293fe3ff0a6061bd9e419ddbc1bf90709160c1aef0639ddedab02a10ca01736061a8fe000609d0981c2a070b8195db4290186b070881ca025de11b819b37eb 0x137072a001b481c79053701e6001a818b806f063f050ec060a41a640ee3004b6069062dc1afd061a403298cc11e3f963109043063e5d72592810e8060943a800748818b3067f9642190511ba1e10608dd5324ec101b6018818c1992bd28d2949b419da0b3460067985071a928067a7062a91fe9cf246c146d7a706e941aeb062cc3718ca01064c0fccee9ea1fed8c7242c10b8001cfb5c189285547f4ab067882bc8a818a8061c0fe9fa04ccfc41ba2062c00073e818ab47e45351e4a04aa061268550ec19e1468072c01aa7061a698b246c12287f033f33575a643a041b7fba6c94b0403e59141062ac2e98ca0185ba62a041839260a63c91b05fc49802bc05572f87b5f964319045c00071dd754031d91c1643c91b05d0b246c116c7b27b0008e87061f51cd17e97ae17a3f14e4061841c371713341720024819ac00623822d009471067880311cc18ab00b071e4c8002d1c418fb00b470064f80281c7600cb923040251b4197d008071ccc840241da500946f7ea00846e069c401d1b41aa800646c06ac40151ac1abe00446a06b9400d1a41b74002468069fc022543b061a10f919c1c6318f7b47790ad06590192606cb90c441fafc96219045a4406bb41da1071b81c6a063850cc6d8eec5b52b8182b06ffc4ecf984f212a4ca8117216216306ea8590012b065a418fd06bec022143a46308b)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1201aa00043103051a49a5fd418f706d4eb7f26e91ae3b7002ad3e53b53dc18fa0ac0b00b123ea58ca41073f81af5062dc1a2d06ef418ab87dc63a0418ac4342af2b4062f1d53246c12e64e7060f468c1aa1063c6993246c1641c90b048dc9e5ce990a81060c40075881e53a53a0ac01f418f34f00a60a50a407b271060e46370fa9621907ea58c641067b419eb060f4183e069f43f018622a875ca94a04186677ea50c6413a3266001e53842901d028818ee07d2ab0780a54ed0f1073cc1aea062b01941c9f065d08063a818b242a060a81a340c183b1b20f9527310a059061061fc18000714e10a24eb0764bf00b6320041d603f742400cb6310419f8642c91b041b2f427631a0481a9013992e81b41f41c4a912f01ec1cec06b8c18a5781ca13b22030f2060d018e1698ca8137d012e01ac1c12e8a892f41cc1ec1f139060e84b57bc582a81cea06b8418a3701a419f30623f137d060c8ec5fccde94a570650916418776004e34b90818760623b17f86250f0012d81de1771928187dc64a05889fc43b5fcdfd40074bc1bc1981d12cd2f49f41d81c92fc1dc18e04b0071e910a5073941abc061f8df570640739c02ea44c123d06094021d49012757b67ac753c91b0418b722033e0be1d0185061c49e44443008754404182d0f00f2001bc1c4b1371ea740062e81b92bc1a661e7060acdc4a 0x1465078161061f4f069c82806c0187074dca3a0400ef5310e4074c43a8bec3b54d14d94f43983943d14cc1b01a720708818f03c0214c981743b615201854b92b04186c842b91b043b610a0184dc63a04197e060074f41b34063d82bc2d0036e98413fe060064cc18fb0eda85804187200a8734041abd0a83208041a6085b643a04f964320906a371928112a014b82fc3854bd48c2dd4a0bb43982f9499e069901bf4063899008732605ff57074d01b2b074d81c418e5061f0fecf20187b1124cf914a72c91b041ab284ba72a051ed3f41929003894ac2f42ecba5488192c0be07a8c89801d0c901061dd94c1d3206d06fbc18bd062fc1a3f46784b752a04b9818ee06488be41ce4074ec187006481d2e94e81069e400be0b70b95274fb064a02e96401d2d06c901d2f06a06fb018ba062f01a3c1c40680d190b9018ec2f71a44f872c1b4070b81922060e0ea5d3718e81128177014902d42dcb8d3f94942f148c2d02e1406fa818b83f2068e8500c6435041905061c8d074a81b21074b019c18bb063b4824ee8a67a06aa55a51cc3b550a010648153718e814f37730709c1aa93786f1014813d42c42ccafd3e94841d63064882a82e42c02e1006f9818b4068d8fba17718e81061b89074981afd074a018ca062dca8401d90c812770dc643805c8d719d4aa46c1752c91b048e4ec83b1d4e01) (cond (Nat.blt j 30) 0x14fc2e53018a0077c02a8477723ca74c61b0405a41395a6077a018419a713d075a560c1939063b47f48cc1c7106cc419a1065b4ba4a06bd4c9c1dee06391eafe59042410b032a004d41de6655e019a55a213713c13b7c320c9429dea42f450658c2063ac7ec8c41b2f0af065fc2c42c0b9cca42c818e2004d04c84ddc5a11367c4e9712c13b00dc6540460c291dc402590c010a406c9818f828bc0ce53d50f8af818792350ae016804c94129066855f94c41de806ee41b7d0769bea590641a96fa4b041b292bb071c418e5336337019065f95f04c15ec4b1657d12f44bf47072901c7a06c91e881de30dc743805dac3aaa5fd92c1ec7f64b04fc0280cc81aff2e913e0c1b770768032a5d6013018e8004ad4074ed0b8fd9ff0056d444995d44a5312a065e15dc4b8c066f819bc1be062a1fa1d3258e8154c963a059a837150a010708d6e41daa6ea0628ea5fd96c175c963a04196d062e41b670c1b6f00ca91304fcc5cc0122141d760ca974807ea5842410628800ccac18bb00332a062e40103cd00040f20084326040114f81a2500353e068980081a21001d02014e03ed4e83e0c883c54f43b03ad5903d03d81c2906d069e418f9063dc1d6c075a81b829c1b610648c2f1624384194a066acb061d88073fc1cfd430535ba6c91b042f6eb718e8185a642a0616e9ce8142e06ad616990e81 0x400c216306ce400c19b423900306b521003065d800819ad0025a0002180079816b4400dcba4041bab34032e9cc13c05a85aa13d066066ac3065c59071d418f1016a44e018969c4f0195d13218193c07098406cb9848be0d840371d501)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
