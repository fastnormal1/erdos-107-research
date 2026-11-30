import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,true)],[(1129,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10fa00c98710400f800a98710401003b7194100000017c100edc6304012d00fc96504012b00ec96504012900ec96304012700dc96504012500dc9610400f012300cb96204012100ca9670400ff00ca9620400ea00ba9660400e800ba9630400e600ba9610401c0372194100500ca86204058036618410140f100c98610404802a618410130ed00c9761040442e002e5d94100f00a97610400b700d87610400b500b87630400b300a87630400b100a876104009f002b82880261d9410027800ab07f009876304007800a985204007b00987570400790098755040077009875304007e00b96540402c02e5d001001c40261d1c1001bc0261d141001b40261d0c100500ba64604007807200b964404007607000b964204007400986430400720097643040070009654504007b00c963304006600b963404007a00b543404007800a543404007600a543204007400854340400720085432040070008543004006e007543404006c007543204006a00754300400680065430040000003f0402a608810040098727040000001f040261c94101b00c962504064032588c100400b9624040000006f0402e5888100000003c1008762304000000cf040259098100c00c9613040340150c48100e007321004030014c848100a004321004000000af04032580c10000002fc10054302040000007f0400c84081 (cond (Nat.blt j 2) 0x10875438040206f0029700654270402029c019501c10061e500b6545040107a400c698021951410099400000bc107654380400f40edb7280400e30dcb7280401710b9752804016f0b974280400c1cc0190c841008a08882e590a01008988802e5906010059c2e5cc601007f02e58c601006a42e50c601008b82d50c601008b02950c601008a82150c601008a01d50c601004e42e5c8601007b82e588601005ec2e5086010088c2e8c8601008842e4c8601007fc2a4c8601007f42e0c8601007ec2a0c8601007e42dcc8601007dc29cc8601007d421cc8601007cc2d4c8601007c4294c8601007bc214c8601007b41d4c8601007ac7a0150c8601006d86c02e590201004f42e50c201007882d50c201007802950c201006f82150c201006f01d50c201006902e588201004c42e508201006802e584201006d0150c4201006d42cc84201006cc28c84201006c420c84201006bc1cc84201006b414c84201001dc03fb7141001d403fb70c1001cc03fb704101400fedb40404803fb6c8101006d00edcb504006b00edca50403003b6e8810019c03b725c10019403b725410018c03b724c1001b4032ea44100000023c100edb8404012900da98204012700da98004012500ca98404012300ca98204012100ca9800400ff00ba98404007400ba97604012000d98730400fe00c98750400fc00c9873040 0x7b7284241009d7b718424100e87f2584241005b7b1904241003cb190c4241003c2990c4241009afb7084241009d72e48424100dd725884241004a719484241004f7d9084241004ef99084241004e759084241004df19084241004d6990842410049995084241007e83fb6ea01007e03fb6e201007d83b6ea20100bf83faa620100bf03f6a620100be83b6a620100be03f2a620100bd83b2a620100bd0372a6201007a03fb6de01007983b6e9e01007903b6e1e01006cc372e1e01007803fb6d601006f83b6e9601006f03b6e1601006ac372e160100b8836a6160100b8032a6160100af82ea61601006c83b6dd601006c03b6e920100ae02ea61201009d46b03b6d920100ba03fa5920100b983f65920100b903b65920100b88af03ee5920100b80ae83ae5920100af8ae036e5920100af036a5920100ae82ea592010089c2ea19201005e03fb6ce01005d83b6e8e01005d03b6e0e010058c372e0e01005c03b6dce01005b83b6d4e01009d82a614e01007ac2e5d4e01005a03b6d0e01009c02a610e01007942e5d0e01002269009fc9e42e590e0100ab43b550e0100aac37150e0100aa43ed50e0100a9c3ad50e0100a9436950e0100a8c32950e0100a842e950e01009fd10b9543804027d0d8543804027b0c854380402790b854380402770a854380402750b754380402730a75438040271)) (cond (Nat.blt j 4) 0x1229ea65329040227ca653290402ed3a3edc43290402ebfea43290402e9cba43290402e7fe943290402e5ec943290402e3ea943290402e1ca943290402bfc9843290402bdcb743290402bbc9743290402b9a9743290402b743f98743290402b51eefe643290402b31eced643290402b11eafc643290402af1e8ec643290402ad1e6fa643290402ab1e4ea643290402a91e2da643290402a71e0ca6432904033bfedca19040339fedc619040337edca619040463335edc96190403a7ed976190403a5ca9761904042dcb8761904042bca876190404293fdc9876190401bcca95419040327fedc219040325edca219040323edc92190403f3c9872190402ffedc621904042bfc96219040429ec9621904036ac9862190403f53e998762190401effe642190401a6c9542190402f1fedca090402effedc6090402ededca6090403f92ebedc960904032b2e9edc760904033bed97609040339fc97609040337ca976090403bfcb876090403bdca876090403bb3afd9876090403b93adc98760904017f2b9edc650904017dfea65090402b5fedc4090401ff2b3edc64090401fdfea6409040131ec65309040130ec643090402abfedc2090402a9edca209040379c9872090402a5edc62090403b1fc962090403afec962090402f0c98620904037b36f987620904013ffa65209040279fedc109040277 (cond (Nat.blt j 5) 0x14b7fedca690405e34b5fedc9690404b3edca9690404ef4b1fedc8690404afedca8690404ef4adfedc7690404abedca7690404fdfed97690404fbfec97690404f94a5edc97690404f7eda97690404f5fca97690404f3eca976904057bfed876904057947bedc8769040577fda8769040575eda8769040573eca8769040571cba876904056f563fe9876904056d561ed9876904056b53ffc9876904056953dec9876904056753bdc98769040467fedc549040465edca5490402f6fed95490402f4461edc95490402f2eda954904043dedc854904043bedc754904052bc987549040529c987539040435fedca29040433fedc629040431edca62904053dfec962904053b42dedc962904046942bedc862904046b429edc762904047bed97629040479fc97629040477ec97629040475ca976290404fded876290404fbcb876290404f9da876290404f7ca876290404f54e9d9876290404f34e7c9876290403f3edc94290403f1edc84290403efedc74290404bfc9874290403ebedc542904027ced9542904027aec95429040278ea95429040276ca954290404b3c9873290402b73bfedc63290402b5cba63290402b3ed963290402b14e7ec963290402af4e5dc963290402adca963290402ab4b14a598763290404a39875329040231fe6532904022fed6532904022dfc6532904022bec65329040 0x406eb876dc2b04047e954dc2b040533943dc2b04053146a643dc2b04052f743d62b040637976ca2b0406bf876ca2b040472954ca2b0404b56eb963ca2b04043d653ca2b040523943ca2b04052143a643ca2b0406a7987c62b040466954c62b0404a96bf963c62b0404f9a43c62b0404f7943c62b0404f5843c62b0404f3743c62b0406a5876b92b0406a087b962a04067e85b962a04067ca4b962a04067a54b962a040678a3b962a04067683b962a04067473b962a04067253b962a0406704bf43b962a0405fd73b942a04066f876a92b040422954a62b0404b7943a62b0404b5743a62b0404b343a872a0404b143a962a0404af43a862a040635875962b040633874962b040631873962b0404a7843962b0404a5743962b040637876dc1b0403ba643dc1b0405a9976ca1b040661962ca1b04063f962c91b040621987c21b0403b0643c21b040639962c21b04062472b961a0403aa643a21b0405f7873961b0405f5872961b0403b4542961b0405fd5f1876921b0405ef873921b04056f976ca0b040627962ca0b0403f1642ca0b040623961ca0b040376643c20b0405ff962c20b0405fd961c20b040370643c10b0405f9962c10b0405e454b960a0405e5876a90b040378954a60b040366643a10b0403bb642a10b04042b64a210a040360431620b04033e436210a0404b9fedca99040))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5ffdfce61f71ac101ff6e1f65ac101fee1f729a8101fe6e1f29ac101fd1fdea1ee5ac101bdf72b996c101bd7723996c101f9661f716c1016eeeb659681016e6e3659681016dea3659681016d6df659681016d2df61968101ee661f196c1016bdf82a2e59681016b5efa9ee59681016adef21ee59681016a61ea5968101af7b73d92c1015bb257d92c1015b3657b12c1015ab257a92c101ad7723a52c101acf72b992c101ac7727992c101abf723992c101ab771f992c101df661f992c101aa7717992c1014eb657992c1014e3257992c1014daa57992c101dce61f712c1014caa57592c1014c257721281014ba5771928101deaeb65928101de2a365928101ddadf65928101dd29f65928101dca1f65928101dc2d765928101dba9765928101db21765928101ae6df61928101aded761928101cde61f192c1013daa57192c1013d25729928101d81ceaa2e5928101cf9ce29ee5928101cf1cda1ee5928101ce9cd296e5928101ce1cca16e5928101cd9cc1d6e5928101cd21ea5928101cca16a5928101cc1d6a5928101cb9bfe1d6592c101cf2df550e8101bee61f18ec101ce2df150e8101cda9f150e8101bfaa2e58e8101bf21ee58e8101bea96e58e8101be1d6e58e8101bb61d658ec1017e771bb0ac1015851e990fb0ac101c8f25ba8ac1017cf72798ac1017c771398ac1013a593b18a81 (cond (Nat.blt j 8) 0x10a74218056a11138a5c942a04077a6264300fba8780478dbfc485a81fb403eea5017f83b80a96208054fccfd3e56b5b5bf53a962a043ee94e011a9490853962b06152582c1854962b04c0a5421804a1b10a75408043e83ee9ce01a73c62b069f214e8173f6f537d579421960b06df720e8112783c942a04076957f35d95238f510dc5f43ccd8c3c536746706f91a90a8753804b10ea0cc1d4e58ac1bac975a040363bad985a045e03f725e014325d4ca41c98541904fbad975a042950420153b07301cf95d00372e8817390feba58043fae9e010e566617bbac875a04cb03f72160116d0feba480509802950d816e70feba88042f98f5bd0cc1cf83fb662010fdc98804ea82813ba617192c113b5f70a874380614f18ac1437620a053e00061a3b7ea628101de772ba62c1001864777dcea98a0400618aeb2a62810018a1dc9fe6b0407b3dc7fe6b040061b6e1ff9ac101f8765ff1ac101efea5ff1ac1001867e87fc6b040061941839987fc6b040765edcfa6b040061c7b27e9ac100186fdc9fa6b040060f61ffb5a8100186b73ddc9ed6b040061a5cef727b1ac101eb765fb1ac101eaea5fb1ac1001833d87ec6b040060c6e1fb1ac100182f0608e61fb1ac100183d72fdc9ea6b04076f72ddc7ea6b04077fd97ea6b04077dc97ea6b04077ba97dc6b0400608ee1f71ac1001821a87dc6b040 0x419675ed573073141fc1f4ffc3d02a1cc601437621a04c5d882817ec00192b7750703b101ab018695245ba0a9062802a97a0ae8b89baa61318ac11819290a85428041edec0699d4f18ac10740fdc758041b5fb0662893c742a046ec02220740e80726be3f42280ea0a87428042a1086017ec421760b0407f67f80fdca88043f729e010fdca58043fb6a2010feda780589c2d58a4fbc19403f725010fdc958042b42f19dc3f6612010fd98580519539544f14c1d47ec5d42a10c2016f3c985429042e72615024100dc643056a44c43f43f65d2010fd97580538c2e1d0e01466192141dc90754218045bf261082415f40767b673a842a0402221c1ec1941f07c9ed819d7c8077900642010429d88201075420806e9f71ac1a75d64b05f0199dbd198c03b659414be00d65450418818393b3123a87d65b04f415c9199b96a1718ec1465d7192c176872a67c1bb6588241ed9621904d914dd8868108531080406e0ea58a815787a0953c62b049a43f654e012c5d16e807ad63958182d5e3071060854bcfb4dd42f558574b157530e9ea1f196c10fba828043eea0e010fba85805adaa0f18ac1a85d64b06a325d681776754962b04215086015b064582a3250a81018b9e88f896e0198da8b06088aa03ee90e01bac974a04ac90d94881bcab07063d5dd1cd1cc1d6a58e811ed0fba758042e9486011ad)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x418793b5002c9bb02cc2d1b077060801bd9817d0b06e1735be744d49060e84cce4a007113f4b62e63b0bac853a0403214c810e0060883f714e01a3c542a068f214a81265852961b05ab01d48420101f89df4026151c13ad06516a4655b55ff0a9a85c64b0502b20a90aa2ee3c59019e1725d28100ba856042ea14e010ba852804194ea849614a582c1a87c64b06171d0e81061a42e9482010c21d0860167f12822f0f9029d318ac14ef0ba743806ebf71e8101ec80258c9412bf07a07b0fdca38050f8813300c875205876807027920ddcb24a060fc8a539d9dc1d00137061c91a11d96881930064b803261401bac985a040325d40172d12f76406c439a5d984a04032a1c41a5c874a04dd113702721294f18ac1a5c843a0418362204be66e06b002e94c2010ba53180402e94d01537421a05eee8f21ca81a3c742a04e947ed4dc84281666010f449cb6b501c9c18bc062b06903f7192011a1bafdc8a0419c48c1a803190cc153d0ba875805ba93faa3fb1a81469a85dc4b043ea14e017e50be011c03f6ebf726814a7061a9b8daaf2a588641a96dc2b043ec1d88420162e5e636a1760ba8718040060a9ad83fb69a01537618fc3b42c83ee99201062a12e002a58d817a948182f0f30fdc9380580e40f35b647c172061ac186f5e05ba4b43f852a22e1ac26a0fdc848043b5cc81c1bac6 0x11611ad0018fd7331e100fcba1058d210a586c10cce43f29d60116e1a1128063b8ad1c980631465068a429d50a01062b0a885fc6a84944d8ac818ea724004a07904ac03f661011e412c5fe22e0fd8738043f61d6015a0528063984c1c900060ed3c5cc54cfb6a58a411231b01bf7a677a12656a0e413f13e2c327a7f91e01286ac12e1323300fda758040060e0916817832c27e0f016d7fd13ec97542905ed40063b818367241b2063c03fb696010fc0fdca48043e83e5cc83e038c19c19f87f32740ba843804032a1041154a83f06dc2f1589df82f42fb2a5882410064211042f5ba83a059654f086c15713c006399fb49989b819f0061e1fadbf06a818603b02458c467a6343a0a54c62b043ddf892b6ebf7168117f56616032c7f1139061b9e3f201fdc193722fbafdc6a048b06bc6b802e995816c4a1ef95b695358ac1062cbb58842410099970fdc828043f720e010fdc878042064bc2948946a1bad5062b559c0060d0988192367466e62857a2e40c5d04d52883b02b04b02ea54e010019ec7a42db91bb25d0842411421d50a0123c12b1a30ba8728058dc9c45aa1f250a8101de480fe2418f417106500c9822058d09ca086582c1a8c742a042ea0860101dd018a0061f8214842013bb1c3d9eea9d7192c10f70ba7538045a5d5e34bd752961b060f1d4a81011e8998191ad02ea1ce01) (cond (Nat.blt j 12) 0x43fa9960100eda67059f02984b1589f800372dc817af5418a416456d0fda858043f6a0e012cec4ece16a58e811e5061e43fa9d6010a3064941963063dc03b69dc1eda760905df45ef5d7992c10a9742806e35d4e81d97e64b0489ee365d68100196b062bc18780ff069b418ebeda9329054d1e88f7ba060067b019ea2802e9d9410ba9758059c05522b5ca93a06e32a5e81063d02e1d4e011ff004b97c85c45c02e46b82e818f61fe0018627a1571068a4e8cbbc39c1a75061b11cc5fadf2a56810780cbc13f05bb6a7b1ac10ec669003f6a1e010b9da8e64b051b1da8193000193d0628419fd062dc3c5dec1c1dcc885dd40372e0817f428197700cba8104036ea0415343682e2066e803b6a1410618018c19ad6bb67153d6a70097603057123568345067f8ea918818ec1e30fda538042c88ae617992c1762064882e2cf214a810b600193452676a1f87ec00dcb32047b07e818300c58439a97261281462008954e4373d13b2f30c874280400648c18fb1bab3c872a043294c2014770f400192c4fe7621f077c00dcb52044d169c836b1e41f2060a152a58a810b5421806d7661281b5c874a050dc9433b5c843a054dd08281062cc3986c000087542044fc19e91b20019224ea6a4428060a5ce079871a20fca43806eb6612811a14321ef42c104a469610a582c132f1a200a875004cf019e4 0x15220e85aab5ca94a05b8ea5398ac1ea942090617250e81fe62109042e14c2010fb853804b9c2948903953d40063b418ebb8ca65a06e329d681766754a62b04c2620019e4063f5600edca10403b2a5c1068d003aa59c16ed00a654505788ab57b1881be19d019be00fdba605fdc2901827069061dc2b41aa53ff4314e9063a01973b7ca65a05cf8f0a5b7da85a04b06380a107e59941f2df6a5681576602cc36a1ce01062e13a43e0196363d4210018f3065c1f99086982c100e654504dc80290c94132fb8ca43a043ec193a83ca42a040066d0fd018bd4be7fc78186c0a20669819a01364e20c4b8436207356e0019b3062f1fedd061ac284fbc2c15b41c8df5efc197f135b3c952a07aa548641008f403f72901dafdc8a043062d432a14e010aa5bd2a10787b9065e44bc1e44b800638c02a19501da8e65b076a3f9ac16670019a8062f9f91fc127be7e60bb396d9698f4116ac0b606c3453e8062c479029419c18af108c01a8488036a15414b5eda542904192e0628cfb038d8a003313e506adc780ccc1954fdab46c44c000669018e8060e81a3e063f84e1f89ef01a418b117157a0fda84804e3d984a962a04ef8f80f1f308421080418a61fe0b1064cc19256251fdda7ec6b06e3654e81b8c975a07b18842411ef5651af00197c062c818e0060c81a367b27b800eda9705ee56a402a59401)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x41a3137b00fea6505be8ec8193706e80b068a003fb6901061cc48018f3129fea9219048b3ca92a04193e5f3074477001a38061c03f418a00e2068d818740b107a0aa00feda0041d42f41d98d41aa906a9d8e41ddcfcc91d8c8859dd7fc19fb7ff074065911bd4063b41af15f55f9597064d18fd214193e064f01c802e1d5010b9474975a64b043aee36a5e81001a3367306ddc2e48420177c063a84817e819feb3c972a041a2106895da519da054210804a62217500fdc8404bdc032a0c817a14f24ac127e0e30640650fd853806176a5281ea9421904b84f99e88ca0398b907c436a5d601ea97219040067cc19fb3c3e83e55c41aa71ee0628de2b400193f66606681cc819fa98842410c0068901ae42f17a60ed66473c060e8ba0183c0e9068fc3a97f90c8eb07bc1aa40f1064ac3e400688c1ae3066e4193043b7a50ec663060ec3a0186b0ad061cc3e418b91f006af5785794032e9c4100ba7560418fe68a20182d22b2b63bd0074325041962009432506a5f992c132e3250e81066ac19a12b41625ef14321d0e01753942b050d42d01a7b0019fa5e263a061a83c019760f267424b897b0321d4e010f30c02a70ef061d01a780019f7060fc28418670ed5234311bb0b74218041a765b00c85318041871b7ca94a04a85ba019a2b5c943a040065b90a0196c00ca852045de15318ac142c (cond (Nat.blt j 15) 0x10e55297b146b3bbfa6210904fb1ee818e6173063f8690cac699392d72992810bf0b8521804182cfea9429056ae50a982c100a942504dfc2dc2b6486982c1068d8cd437214e016b21798ac1315420a043fb20e010b83108060f248681001aa106d8419ba37b7a30ea3f7065f10ec182316a6e1062e459818e912b063c45dd8ef72bfa6c15a617767cb5ca43a06df290e81372068b01a2606c916b01b380ca8738058fd0ad2dc19aa4bb0b8066892e43c54e1d0a812a674a962a045ced729d28100cc4189d00feca605e4003f72881301aa1069fdadd9eced4ea4e675067c5c060cc182d0fb7790ad0940b4074072001a762ced1ad819f0072062b84ec18be120092d82cc197f36c0b913533e7f65740bd2b2001a75298f4032a5d81062a8ce0db10c1ca81b76067d0e91ad019ee1b6c93d62b04e943dcec41bc18ab138066801b82b0da52a49bccec0321504185ca64a04f4357f15711ef0b800c9430042943f710e010b85318053a94f10868100ce40372a54106a880069a81a36068e81a3e00feda604f064844dc1a65069cde85aa59d4e9c1a3153b0b83bfa9842410feb83805da5c9508cef6cf250a810658420a324000eca9104ce8cb04065a41b6172a52815250a986c102e3aa568152a952a61b046cc0068f8bd803fae841069958ed9841ab167d0688418256818f306bdd7fd7ec196a 0x40318c94144e201aaf66d7718e815f24fa8ac193ca62a04182a00a62130773fa9a81fea210904006be819e9064c86fd1b019623a70741802990cc10609403aa594143c064d03725d6017e33b14ad1b3b7dc95a054d819ff001a2e13612f0a5067e8006bd01a70069b82a8192c1b906591cc0e06212a1ecc94e62b06d7725281001a6b3029c1b280fec988040372a5c106c8003726181065981d81926064f81920063e92a12dae3725681067c84069ec02e14d81379069c01981f3217992c1061ac1a04cc4dc006ba9df81bec069a87801beeb5dc93a05dc93e62b0772bf9ac10fd001ae606e063f0ea818fe1ab064b85c019361bc061a1df1c99ab8fe0f801be8069805a9fa03f01a664a206606bec19603be1c19224b0a93e62b0469140ca9528045f819ed067a56069c9491937126ca85e64b0773faa281702803c617250a810b8001ba0067e41ae0069d818f81a5720068e81a0fb13060381aec06bf4193a3ba7e247c1293fe7ec7f806aa018621a9064a05a819301b60794018ea2ea3750ba7428043842ea50a01ea7f64b043aedf250e810e0ea9f64b041a690698c1a3f3b13685e9372543721ce015c3720c601c8ea75a0721f996c1c8ea97a040214c481753a61b0419e10a0065e80064b4d896c419b8b8ca95a04006ac419b0060cc1a2d009542705486582c15cf064a5bbc1a293a9)) (cond (Nat.blt j 17) 0x10dca73804fe037294e0167a4300ba542804029509014274250a5210804fd8ba8b82cf614a8123400c752204400da852041a6d2ee3ba07cbafec8a0404ecca8e65b04af4ee803fb29014f00fea738041a6ea75e64b071d7992c100ba75406ebfb1e81001a3b06d91ce81b2006ec01924061d01cbb06c984b46f08cea1318ac1068e0fe0afcfaa10e586c1069849c1388006ce438419f1227441b2d06c94906eb4187177947743306bf418657ff060edfdc19214f34f54afb3ca42a043cc1a330c8bd0aa58681128001b36068d41b2206ca8196e1fb067b88901bb66f0066e019b23e31049c8f2cf210a814f30af061061ac3d002a551410f20a3068e403e20a1068e0032988c116c001b31069e490b90668489c18c39c19e306da018830628c826a6e36bf12206bb41879b54ca2b04006cbc18419e106f85bc41b600620669c3941b230659c7d019773bc582a5dac186506907d060c44813dda063068e01a3456f85ca74a043b1d0a986c10ec069bf25f992c15ae3725e811311e700187c0daf1d981ae607e001b29065847b819791ff0646c2fc1b3a066ec19a106d81c688071a568418f500a962307b248424176315adc44c1ec2841c2b853921b042d4c420100183066a34a065800069cc1a7149fd4006999d0b806ce537b6070901aa206dc9406ccd5065e819b40aa065c81a7c1a6 (cond (Nat.blt j 18) 0x106ae01bad6e9335070d458c1a23065d4196f0668d7942a8c8d0b4706b807ccd8215298ac12c6ac2064c92d12e03949d81ae35fa0019f10688418329f992c1b7dca5a06e3729e8106afc9c97d800e9b8dca5a052b8bc018b66c3fb29e0110ca10a0bf8000ca97305dfdde41c03fb2a201067b139818b8061d16e8cd4be01ab50e4b8dc65a050841977001bae06df19f81b7206e801ba2136067911c819e635ad10e41854309d5ea14daeb72628106ad01bf0064fc18ef7af77f350b50fd0e43ee8c201678badc84a054d6eb72168100a5302042908420106acd7a11851894dd842814680c1bf006584196f065fc18ab842c61b04eb40066ed3c6eb719681470065892e0006dccfd02ea58a0106dd1ac01b762fc3f9530bafec9a041aae7a30dc984804372616016af42c2b53271fe5bb1ff06a902cc5a959c1d418f7ec975490403b25d414790698fb1d4ca4120006dec18c1b6b3ec2c1b6f426401b6d6a906da448c19b143f066cc1bef062cddfdd8d1d41935061f4180a5afca5e64b049a69725d2814250feca38049f9d0a586c1a3c842a04cf14d14d82f432f05243210fb06a8cbf96d16c8fc41a7b430b8dc75a04bad764076e40df321f992c1001b72068a81b3e0fa46c061d098018aa066a1a06d88f8c372a0e0159af6cf150a81534b3dc52a041b63060b41b7776d73706d85cea58a81 0x43f83e819ec2c19287b0660b5dc64a04aec1d230fb46d753921b041868128001b654150688ccd8183d0e50698c1a33068d41a65069b41c73066dc03658941ed9210904c7fd0f906f198ecfa041dd0e486c13f80dc9748041863018c8e8fb2a58a41068001aff432121061f0006b84e8d0c3b25d0a410ea011ecc9003eea1015a00e80fb875804006fc01d32066e019a4066a837ee2019f6068992d01a601210fec978041c280619d7dd5d41afc43a06ad50f4fbcdd12f41a6b4ac06f2d19c1ae47e95fd2e84be0639d381090006fb86067d01d30068912c81bf40fed978052e43f81c200618d4e41c360669c19a1061ec19b5063c57d55cd8c41afa975d64b041ab243a3ec985d64b051941a67bafed9a05189f90f9d2e4fa4fa01bb4001a391c1d2b060a42064dc45354b5001d6706ec8ef5de8186006e901ba20f90f7ec943190400ae068b019fc068d8ee41938433069e819979158803ee950106ae80074981a2c06e981aed776566064c90c54c12c0006bf01bb506edc2ac1a29070f418f3224067ec1a2b06e9dbc56071bc1c650718c8068fccf51c0dad227c47d1d4ad4b42e1cc20127e3f10075302058841aeab7da65a06df719681065f76bfb1a8127e067f0006bc50071bc1c3f27506ec41c3d067d42941a2306e841c6900ba865041a384693642c9d51d8cc82ea5d2016ed36c2fb))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41b6e1700af0679d4fce846dc19674a14e96214fa4eb001b7d481c2812c06aa81a7a069f01aac06ad01cb85ac081cb406198196c0b80e6501982982d81d6806db41b6906fc9a913c4c80fb13f9a801ce42fd0b3001a7b5ab441bbd07b06acc3fb25601173067d040fec6480418d9a4b942e1d0a016fa46a33800d06ee41dd6ad4ad506b9403b659c13a016f069d96984981aa4072e0196e06ab81966069b83fb19601579571069943fa616011d9f021d4860122606d811c4ccd9b5d974a041f5db01a784757664bf66a0c2e5d6a58a810b94bc001a6e07390be2ea371ac14664245a1001b6a06e06998193e103f81a7c069b81d6833347247106cf41b3b063816fae36a5681081cb72f537536906cc8dd800b366e0b44bc001b7b06db01ac3ec1a79072b41963069a41a6b069ec1aa3061cc1a3936c0665d5ed4164062ac29d886014760c1cf86725b806ea01b3b46e00c654505dc56cd19c18bb068cd1f41b382765b94257c1ae50b1001cf0074a0584025d89c1061c972109042e1c8601067cc1a33062942dd8860100fec94041b3800b875204b99a478241932566b7fec6a06e3fb1a810fe98480403edd50100b86460418fd06be82e10c601b5da64a05d8c1981a2506984fdc1ab76610a34a600462a074981b7243d0fe431720b04006da01a3856806898ce41860075801a68069c01c70 (cond (Nat.blt j 21) 0x402ea1d81281a2f061d569c1831b5c974a0419ae2e27be2f56684e7103075c9bb1bf93a1e07181584281f53987a942a05f433703e45a40075a8032a5041372589d11d98a87c94b05b887f43e52074ab29398ac185a942a041d7a0ba4218054e8006fa01c81af4072a818a240df5ed0ee85b01aea438076981c24071a01841a6ca93c62b041bfd0bb22b06bad91b26e300ec94504197426d46f06e9ca07489d0ba9438041c2fa94c62b046e2d76a4e8106fec0324c9411b706aabb10842411772b3dcfe64a06a7710a810ba92180402f86b36b56802e1d1010dca858042e108601068912800071d41877063070e52068f42b44f47f41aab53906af41d790708d052012a142e1d4a0133023f52e06de5ac020e80f63fc521001d33067d4183b56d33c52e065d5485d82c106dbd8b93d8da53e0da949c0071c41c27075d41bff4fc1262fb074ddac57fc1b7c0dca878057e86067c95a8197262c157e01b7736d4fe525217540a049c42e9c86011b3a7c942a041bf5121120001be63e63b84f477a076a41bf40c006dd05d81d98cc1a77001c6a2f46b0075b81bf8067b1590ee8196c2a03bc62662e4e8b7dc53a053fb14f98ac1360bafec5a04e8c1b64001b7a12e06ab03068819c14070a81a2e07e1ee069f81aae073c81ce8073982ace981ae23ae0ba9528041b624f24b73ed0b42fe4ff3216a5 0x569520c1afe4fc33b2f3070d0029d0c011e64c79c1a736ad5a60692f32342ff2f56c1d71071fc1c75071bc9d9589e4791a117a1af015722063c82f81cb40ad06ae01c6a12827806ca01b60071b041720fc7b408fa1ea95fc8901bf5007fad771d2811fc5ea324001ced06c946d521380bb072c42a81ab56ff47b47d06c8c49418ef3b2069e5ed4d00ba872059e01bf9071981b32274062d17984f0c88a009874005ff5fed1f108402ea5d01075a8da41d467b857a5676fe726074472562063894e1086811ad0feca58052ab1d398ac1a5c743a0403bd00b854605580d9c00738c1af95a706becea01b333b9009754505736557d3ba06f9c1bbf2eb001ce15a5062ec4d53a56c1f942a1c86010698818a84ea7f20dca43805c86582c153fa4c972a059001cbc0738818ba062f82a83d06909901af25a006c90d981b2c3b20687aa3b5381cf7062d9ba99904c01d3c06f8c1a3e062916d818604419be7ee6784f77e867e31bf1be8de033b15610dc875805bac5a14f80072e81c700f2073d41d3a21a960a0429c6841aef57d06ca4ebc1ae356e2bbbac942a04b9aeb250e810fba218041c64070d2ebfa628156f560a3c942a07a5fd92c116813ccae975a0400719c1bbc4ed06363b98421090559418cac81907d45901c384ee001caf06fcc1be806bfc5ddbb5dca4a041f1df01c284620e62363a4)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x176a3ee33d4f6383b2616010feb75806df725281b7ec64a04b857e9fb803fb19415ba363072ece3c0079b8183e4ba5159ee3b25e81001c2f5a723e7e4001d29071bc7077ac4c41d6e063ecc06efc1de306fd41e6b0728c03190941072901b783fe4ad85a974a057d56d80372a00100dc98204ff54d17c43b018ef667b5da94a04c80294182606da8aac18e6001d2312b075a018f5181bb9076f41bef7e7079941c7d071fc9073f41b733f9070a92ac02ea150157a06ffccacfe8b23155f91f881aa66625fe438071c0bf8ce10c5d82c10608caa018e306d9c2ac28879c28591381fdd94e62b06d7650e81001cfe06cd17881b6e063e1cb1a985c949c1c257b652006fa1f8003215141185d0fd41bfa54a872a04006cc41b6b1e306d844cc3a41cbf071d42e01d6406ad41ae343d282e88b03fb2520112c7b4074f41d337227ba063b05071d92a0fc95dc1ee5d318ac1b5dc84a051f41e01be47ba1787a006f895c2ea35d2c14f9520001cf6070e86f81b3c0b306ac1c804b8522706aa04a01aaa67c0708d5841c360a50a95218041bbb6fd0b40e3072e41abd4a906cad6e41b2d06c853fc1c374fd95c742a06a5f192c1063b5acceb01d7317356b72f3a006fe01ca517f4f7001cf2070d81c2b072a03801cb60af06ae92984a86e81b285b606ca8edc1b623e8063d17069f9c91cf84f5ee81c7e 0x17ba079c819e007bb072b20d5d002a5d1c106e85403b6a50a41a94dc2b056ac1b7e00dca820418bb526001d7a06f89dc89cc2810901bea076ad9981a2cd96ea2b0545e5079ec9d9c064a42e4c4201b7ca64a0418b7066cc1bbda96c21b06a4f086c10a30f736d271753961b04055ecc1bbb066cc195dac1e6306ea41be3074f41ce100c9433041826068f1cf98f96e41a24069d81cbe154fdeb2a1f592c126a5a04a006e0699c1bb706cd419ad631a20b0653298e8101df07882a10c601069940066b01df8077b81dec47b1b142557b539975c21b06a3725e81001d6906f06e850b81b7f06ec41e79467072fc1c725a5078bc9d15ff66150a417f600c9856046ed8cf65bb0ac15b22418f600ca213041d4c4201062aa14f086c147d26f4eb77f1aa0778c197f4ab06ea419ed0179ddc8db5dd1de10072f81a01baa074981cbc43f061cbfb18824106ca4031884c17a077800b754105aac5fec210904fe8cf98a9fd05194894801ba22f12c3073b32614ca415e806ee41dbd001ba4367b7dc64a05fc403b2894106df9a998981cb6d94ec2b05de56f9da41ba9b5d843a05a068badf6a52811207717755245ba765bafed8a054ff613b0ac1001d3e06da81ba4106a17854841ce276e583f41a2a440071e41d3d072bd906dac1b7b06e8c1d2f301e75072b4a7692c3fae16011d0bdd90183e73a772) (cond (Nat.blt j 25) 0x403728941ba9dc2b041c38781a3e1f9238001be1066841f3a068cc1a3500c921305d0f086c10ab1f6122743a21b041ef22ea2e95763680e82e1068ebf29d8a41070bc0077b01d340c1bf25253f7068b01f2e0f2070912c41c3c072e189c3e1d0e01101a3b7332e16f906e941bb3060fc1aef636065ec2b81cb11c86395eb2e724a6b7077f88859941c67663222001dea076881a2a07cb03c01c224af070c91d01c3a00b8742041eb506b8c1a397312bf00874340421d0c601078c01ba106ebc1b35060ec1aeb632628065dd6f02a81cad08742080421cc4201973c21b058c9790b82d765ce81ed9742905ab81df51f863c070f98e87e40073b8206f60007ad81d287fa00a962504ae1fc51ec1abf07ac439419fd070bc02dd0c8100b7436042dd0c6010b743080402e50d81341be04f33e5068eb6a1d0a4100ec9840579c3b21d6014e6874ca2b04706ff13bb2a484241ca974290419643ac0b7310805c1b60648cabed761ce81134874dc2b05d06ecc0dca21090419eb063d4501fa0a9c19ee2c1960076fc1bee5a1063a3b69886412e006fcc037298c10f206e8a1f299281064d40076a81e697e4072dc2c01bf243406fe802dd91017a106b206076e82999d57d95f8193bb76ca2b041d62943a21b072a50c641feca219041be9012cf6a5886415b2578067d407b40b87518050f402a1d0c1 0x41da807eac1ca452a071b0021d0cc1065946f06a1dec19fb06fec4ac0078c81da8061c81a301439818605ff22f072881da2060c01ae4078b81da6061a04841dfc07ec41fa9138528071a8186c87a963a041ac6e81dbd76b081df50658c3c46984a419f9001a7067c326141b2cb8d974a040077901c7e075f8182c6fa06b801d7a52707690186e077e01fad13407190193e06c981a6e67a0e92a20f15fb06e0685001d0c8c1087d0406ca41ead0e45d4001a72ed97329058a81d75001df407ea41c3007aa02e988601072f41d77071e41d79069a4ce018bd12f0699c1e25075f4183f0f8075fc186900dc976047bc4ec1b2406c983fb63b25e810a7482f0ff41afd071b41a6306fadd3298e810b70018657b107cdd980007d984a81c3c071d01cbc401df027fb18864106dc5dbddadbbcfb99c01d28060941821381dbf73bb3d872a04263d00193b06ddd0dc842816f1ca87219043079ec1c65962a10b041bf4001a3d3b35f01a7060e40077f01d64122070d13841c6c4f25355f1066b8fb41a72069b01a6e076f01db8076d8bb5ba06958adfead761d281b5da84a042e10c20106aac1a67843a21b0612a58e810fed858041c9494fb01c3a06bb00077d55070adae419ef07ab41d220fb068cc1f35070b52e81c6506feca5f307cf81a6d0699418f1068dc394f803721d201073e418a0101bf6))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x106ecc1a7500dc981041928061e1fd802a1c9015bb67773e21ca05c81933075d99e66171d2c1078e82a08420172ab3dc62a06cf660a8162c982c61b04b901c62001e69381c7f72d079c4927d7352c1e7c16506fe41abf7b507ab81eb20708c1bfd068ec1b6d061c5fbc1839075d9ad0507ac18d802a1d501670737521075bd9989fc1bb6064a8192016b074c99cb26108641078ed9b94ea1ca812bd6f2001e6d7311617b106fe5fac1bff061b41e7600dca9004186e06bc84149061078a01c2c0c1ce05ac985c63b05ad41df5001e62079a83fb6560100dc95205cb1eb04f01bf47e606fe8186815d078901c28063e81c76724068e89d003725c81075b1aa81d2516507aa84cc1b6106bb41f3f079e01bef079c81ebf2766b76b66b55e44ec6b807dddaf01df1078bd9a598e631d0a81a8dc75a05ff40078f01c72720071d01fb3078981db007eec3079901e6272812a13806ac9ea01bf606ba81c24dc6210905ca4187f63a072dd8e01ebb272068d49a40077c01caa076a81838076c0187a078901c72068e0d0ee237061a189c207a0741e338b00807aec1f2d0ba4318041a362c3210c6010729c1da7530076b41877078841fb6076941dab07eb84f41e31077ec1db1101c419630f607a9c03fb25417603340f606c98ea418f47ee064d86a45f21f2a52813b5001e34077e08c41dfe07ecc1da4 (cond (Nat.blt j 28) 0x1b5d983a04ecbb658424167d5a907bec18be063e819e01a4078d96ac5e41bb24e6983c62b04186d323b5dc83a041c30069d8186a765223763743961b05ad9df361398ac15ae066e05dc29d0820172e062ec0076e81f2a07fb1a1b0073c9cd59085f81ef5064a0bb0f076cc18ea001feb07ca5cd18541f79061072fc1cf106eac1b67061bce063a41db20cbf4ed188dbec19b7b7d953a041e30001ea70639c1db2060c419b107db41ba907acc1f27078841cf757d073bc1c2906efc18631c032e94417fc237152f04076b4182e5f262072e07f8c19b4bafed5a057d41e2d5f70639dc8f55398ac17396e0001c250638c1f697327311c0074e81e74079b989019b03356235fc73433b060a85b41da9140060f41bb90708c1ead07c841d39075f9cb55e152a58281101e72079b188819ae6215fa339062b85ac02a15001d85e64b040079f5ae41bff1a3079dc1ce55273fd73222f1ed22e6fb077d418ab5ef07ee17b40079f01f3c20183e066a14069e81cb2760074d19a432a1d6017340a875280402a1d4812ed76d73306fec1bb10698418350dca75804cb5ccd585bdd8e98e458d8f361f992c108899cb1bedbf40079898f41d419e0001e7517b072adce41c42ea1d2010ca874805d89cb0b9c19a572d079f41a3b72e781d70069bcbedd9cca00076e01da200c6525045a89069bc1ca7074a41c23 0x1072c41f3d33d070ac2847bc6a5ff4182507c901f697a2076841ebd07ad5e8ddd2cf658a817a911dd1aa48d06ccd8bfa5842417ff072001f82ac7b01d2e064981df1077bc1870061a003b658c1141be7064ec6e403fa59410608003b190810688c6981eb5320067c58f402a1cc8122e774001e29074a41921077a8186307fc41e429879c18a7081b212e672e72d17c2fe3ec2e75fa069c46905e45f81de85fb061a5a63b12f068c40077e41e78078074a01920077a41862727077ac186a07fc01e7407af0186c0feb878041fa5207941cf507a8c1e39067a41ca717f1a007cccc84abc1971181f3f101867333077996f1dfc1cef075410805d006410104e001df5074901de5141ea007290bf8ab01e3617d1e2636764067a81eae079905fc1cec063f9be16cf553b0ac1076e17001de9078d01de307bd44075b98d01db7067a01eac5fc072f01cea0e86f65b7074801b645fb076fd3fee3b69681579001eb8077a01de70701be074815881a01ffa065d01e32141ef300ba956041d6b6a4631076d018f7064a419e5077801e6b07aa41e3f2f9063f41f221ab06ee4187d061ed026f7293e2070e5fd418734b353c942a0654e98ac176a5746f1069bd7c4bfc007ad01df807fd81e2e079e019703b406c06ac81e46e81d245aa073a81f342c1ea8079a01e62006210104192573507eded7658e81)) (cond (Nat.blt j 30) 0x5191198032a50c107aa00372a50146e068b41c7f46606a9d9b0ac4bcc007bf81e62077f41e37078841e230b607598193e0789c18a0765241e786600fa341c221ae72d6b2065c01eb2062b01f7e062a81afc074d978d0c50a403255141181d2f074b41d29c942109050a0bb018e243f33eda9e64b04037188c12e676c064901cc1d6007a8818b4071e81a2856206a891861f290a812ab2ed001d60064e01e214232ae0b0061e9cfc3079c98e83d0706ff06a1c9c18a607af07f81d307341e6066986e0037188415b71252e3074f41ba1001ef6078f850ae06bd02ec7f01d2e5bb074f81b36429101936062901dff33307dd8fbea5884241061dd082df72168162d76017c1af7301ac3f11b76f442062e06cc18f01d3a06df800f0133002a87e01d28076a9b35afc2adeac1df9141b3236606da8407b981ebe6e773f0f00719818f4061baea365ac10fc53a862a0418286b10ef6b7070f0007494a6bc081b2f36306d9c29c2d07d41d37073d466ed7be063dc1b6f068bd3e86c818e71aa0090a7077d41d9aed70a61f4074901eb2072d86b81f6206088d886143060983e46e61765d281770067fc18fd7bc772067e400748876b9541eb0072d01f603601031f21ac07cf01f2707db02941df30a406ba81d3cbad875a041de85e25e35e40f1067dc6a80071f01cfa6f4063c9bc80073fc46b6481ead (cond (Nat.blt j 31) 0x1074bf697992c1063cacf694a814f0a52c61b04ffcdf80079dc4bc1883ac1d7b065cc1e3c062d5de81c371e376279b9c19a507b9c18e107ecc1ef723943e18257867b5f37a51f3001e7a741a3c35ad01efe065c83a88e01dea071d8193cca95219041d0031904c127fb1042410638c0079c99241f20068f03981b2c461475075d8196e078dd0e41f2a068883fadce010a1cdc062ec1faf00ba626042e884201068d5ab41ef76bf065f41ebf1272310778c1d7187ca95a041c72066f2dfb196811fd070ac18efb3d952a053aa54b286c1070f41cfd17d06acc007c981e6a078fc2f81d6e065981e2f062a1db516ba065e01eba5418b407e9818b207a801b245b06681588c1d38074d81d325672f6063b15a4da0d090e50c5de01fd9b81eae064c01a34075b11b418e0072995b81aae38ae0be8007c941ebb401965118881d2f5018b307e941a2f00a87550418b007fa88a81efe075b16b81ca606cc3727d92c17b17b82b55254662f7468119c01eab141a3157146a7f9001f22079981e360ba075a81962078ac18a4769341e7c6644418b007e919881dff6b6065d01eb607fa01d3a5e7141f76072901860241be809eddcf8fc18f81abc36c001f21079941eb707890c6b5065cc1eb522707bec47fb06efc18790708c18bd074e5798183f070b50b41e264018af07e8418ad065841d695ab523 0x4fb44a85f85062ac007dc81e3812a078a81f42adee41c7607cd81da8060d82841b6c0a0a89e01daa637077b98adffdbe93b1fb1e841b3cb3da92a045b3d972a041caa0629018b23ea264230071f3fb184241071c51eea4b186c162243d076d01e3a069c01b30461025cb286c1972a61b072a5c8641076c01d60072801af64fa01ca9681fd1fd81fe907794007da01e7707d901cc1f38068e94881f3407cf10079d419a007cb04809b81da062d078801a3200b8756051edaec1ca5062bc18a143d074841d2f23b7b27b9071a41e2d0b9530804192c3e07c1d3e952c61b040301e7106f07ca03f09a81d7c7e0097e51e01878067f8890007d8c1b81d790609c1c81b3d079a1ba95b01e60001dfa06d07cb81ec1f360854208054c82d5082010a54208041975065cc609c815d9fa9fb01fbf076ec007cf81f24076b91b650b186c1141e6a075d58882071ec18a5433073dc1d357a83b70788c0076b03d01b3a6351019d7e1ddcb941a6e0b8420804c899841c750ac3b5002065069065b01974069997d81fba636076d95c5f9c0064076841979135079881a65501d0842010918c6072c9dec007cdc1e7b079ac1881a6149ae41f231330660ef075fc19770798018b977e070ec79dd9818e507ee59dc1e346eb066a41eeb07bec8f41f31077bd8941fab071bc1875060c41cff07bfc1c6306ff41c39))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x41f600b506af16ac207257507abd016206ea12f41de0061b82e41ba40a1881dfa076e9ed043ac074f028ae42c07ce018377325242a447d074d05077b0007ea41f3f07157407ab8abc94b306dbcf16106e9d2f02d01f6d076fc186d0b806e8c2861077e41d71277145f56a81abb973c62b05eca9d084241074e41d2d4291e507cd4183472f5212a147a074c7f29d8241077a0007e941f3b2caac54af06dac2c01f69075b49cc1db707fc09e41ca7074fc1b55c01ee513d06e8d2e02d0283d077d59ec1e717e097ca64a0419be066b0282442663d2b2077a8193e07490029d80c15eb3325ed4f852585ca42a041f304fc060bc007b941ea01c1a44e41b7f4b42e70ac7350a28c1f2107d942c0a9c1db9077c4615c941ab3111dc8e15b18f5ef1ec01ea6060ec19bb06ab41f2f0a08428a54b94b0fec9329048fc1db2076c01dac0a51f63a24e3075a0298c88bf81de6064e81d2093ca42a0579c0079f42a4025d51c106abc1940261d40172009907aa4a881db406d89f9c1d36076b018e47f97b706aa08ec006307aa02981db307dbc2060d58dc18e3471074d5f98007de82941f6e4c1db0060f82a41b74721481e7f5d92a00a2f95a41e3207d9acf724a81fec9219044c01b7612e4ab078f9289cfc707fe01fa487a962a0419b300eca95045d5bf83b2a1601060894e084281072d0fd803661481 (cond (Nat.blt j 34) 0x13251ab33253f001fbe2e407ee11062e03a41f385f4063f16e81fa20a0c81da606e981d600a607bac1df4062883b41bb8077d9a8c1e2e6b4067c092fc76c0a2b01af0742960b065d298ac106bb19ddbc94f109ddb1db4bcc283c63b3672f8b54c62b041838061ac19f1067dc19ef763060cd4e108281bafed7a041c75d398ac107d9ad75d0e81001fb60a1d81f6c067a092bc07ec018b0072e01972074e19fc1b7e07e07b8c1dec061e83941bb0077b99ec1e266ac7e0061ad6e17916e81f6407ce94edcf850b753633683a942a042835465067c41830060cdd52582c1726218540a04007da0287207ec852b807eb018ac072d0196e074d01867077e98f0032e1c4106e8c19e367a7bb07885a9d6cd6fc1f3f53652b4f107bcc1de96760648c18ef072f41b7907907af82cd9b01d3157d974a60b041ef0633521740b05490007eb81ef20b907dc9d881de4061c82f41ba816606eb0ad01de6673077f93854381eee4b806dd02074e819e00648018f6067e8cf41ff9075a01d7607ce8a889f07072c1ee01ef06626631ec07acd48c1f3c533736528067a8282e6672bc077d01968074b8d5f600accd4b706dcd30750b80bc57807ac850c1e797e80a1ec19e706ae4282d26c666076fc1dbd2bb281df300dca650402b12d2d41b71441a02d81f6f163077ec1abd089e5a8c9acdc818bf001faa 0x41d790bf07c901e2d062ec4981bf10a2bc1eaf6e5068d49061a0a0ba830804186d06ee1298677e00853020616a58a81061bdda1d4e582c176a769b3d752a05a6a3001ff10789c1903f0f07f8418621200a2a41ea96bf07ef4606ae421c84201074a1caa58681b3ca72a041bb047e4b307f8818794a3068801ae406ed818b206fa002e14cc157277447707ba91d4007fb0a07ee01fe02f207f99f063981cee06ed01d240b407be41a240f70fb078f1b881ea46ba1d6ddaa17b01ef10aa07ba42911f5ecc19b006cd91f9afc1bbe18182706bf91d0d85dc80329488100b5424055902d484201061d94aa58681079902868001fe7079fc2bda8da073fc50f207eed6c81ef4067fc3d802ea1c415e607e1717ad06281ad01bae07ec96d818f6073a81924073c81fae068809da1f6992810a195fd3b698424167d07a001fe30a28c1f7958ba41fbd062f41ce5065fc1d656ac0ab0ee0f2078cdae465ae37067f37253809fb4187807c94e9179548c19fd5f10a18c1f71078fc187d061c19f14f579818b9001fe20aa156b42819f8ba01fbc5418bc0ed07cf17e019205be0739018f2073981cfa07ea818f407406ea81eef0f117a1a7078c9ae01f3e3206ba2e30a2c01af406bc9ff419fc06bb89c828640a189e99fc428b6078f95d4cf8186fda4e62b041f6f6bc2e3b5da43a04197e06b8290f186c1)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x7f2a58241001f7e069dc1b717210074212041aa4079d01f6d4344a6001981941f3206a06cec1f2b56d07fd418fd46b06dd428a000ba726041f7e0dc97280428a25bb0a0c44dc1b3307bfc1efd5370eb873805bf11fc2e1c8201061e81a7f06da401d0c081007520204025c80c106da01f657be00742020419bf56634036d0dc100d64330470ed872807b7f26281ed8fa6b07b63f1ac1fc95329041d3e074e9df15801a3e06fa81e7a015681f6f53e066d43074e41ae906ecd1075ec1e272a54b706c13ee068807079c80611076bc1939952c60b041d3a3ec53c068e81be6079d8045607dad4e819b107fec1f6d0b722e92c210a041d7406ad0b1654f70ac1775067ec1e6d081da906f8c1ba3670067fc1dff064d404c1e72065f01d3c068068d81d32edafc6b040301f665350ed952806dfb65681fc95219043fadca01ebfc98a0402c1c2eed9fc6b04186a0fc074a7fb5842410be87dc64a04037184c100606edc0141bba00406ef400c1ff200207fcc007fe81f3307ac81e326e86bf32007fd04a428b212507ef83881f2706d0a1b81d3206f881938064b018f4077881fe2074982b01cfc63b066d980a5e41fee07f981af05ea5b54f63c196c06b88032984c1282bc30a1ec28794e46b16b24642a6a75c94b05db8007fdd5122301abf201fe307f9cbf41ff106a063c41cf906efc1d2f 0x40371d50100282400d86540400a08802e195010029a800c764004007f98186b001fe516a001fe4009754204007f88025d5001001ffa00f654504007fe12bc007eb403190d41002f803724981002f003724901002f00371c9010029764a800297500976230400a5c801d909810028676b20028662a4002865007432104007fd40190c441001ff37e400293800c76030400a5a1dc400a0fc031900c100283d1e9002992b029b22a00818bf42d1f84a1002941f270aa07ec0286b5ad0a0d41f370a4e55e4036dd84107cf81ef606ae01ff6106076a01be207a801eb2ed7fc6b041de7063c018fe32e754dc2b05900286f0062100041b700c007f941faa07cc461a97b6063e8308ca8187d0028c1bf07b4077e01ee2001fc28829bd072d5307cbc28b87f14547f0754ca2b054072cbf2a58a4107afc007c07f07e941f2c0a2d41932063d1fb8e063d5fb41eaa07a88f068a01c2e07af81aa2434111401df60a7c5087182c15e975dc42a050f0007907c00dca70041e7e3803b69d013b2a7d92c1feda9690419260da94280400710a4bc1cc1d82837009761304e5784760a0801f220a2ac29e10076210041bb106edc1bb50096215041fa806df819267e20dc75380493ae0a7901de91c99c18a607de019b30639c1ebf06a8418e8079f41e7b75ca64a05d77192817be06ffc3b5d4e0107abbb7f29e81) (cond (Nat.blt j 38) 0x106ff8290283a0029a50f14b07a607fc41984d41a656650ae0018ae7bd47f7a5007cd29001f24e7007c57ec01f5edafc9b0401f3edfda8a0401f1edfca8a0401ef1b2007b81ab9007a18e801ecedfc97a0401e5badc97a0401e36b7007891dc01e61b5007946f001e41a90078c4f001e206b8c01e1ed7fa6b0401bfedaf65b0401bdedfca5a0401bbedfc95a0401b9edf985a0401b7edfc65a0401b06e2006bdae001af623006beeb71d681006b4db401af06ce001a9b8dc94a0401a7a8dc94a0401a54750069aeb71d28100692e371d2810068aa371d281006829771d281005fa1771d281005f29371ca81005ea1371ca81005e15371ca81005e41d26005e01d27005dc4800176feda769040174074c40171074c80172074ec0171075c0017007684016ffeda92904016d07680016cfed9629040168fec5429040168079cc0167079d00166feda619040164fed961904016207a840161fed921904013f07ad0013efeda90904013c07acc013bfed960904013907ba8013807bcc013707c900136fed910904012f5af004b98d8012e471004b4cdc012c6a3004b02f8012a0dc84380401270dc98280400a0c82e54c6010028300b95218040076e41d8c4201001fab00eba9104007eac036ea4410048003fb61c1003e8fc800f83f2003dcadc00fa00fdc630400a0848f000f400dc8520400f3 0x11241ba072f84141a310062103041d2f0a8b401250fc0f4076d01ce81b808541080551d88681754ca1b041d7313206bcc00ae9c3e44c019bd31707206f23f2a5864107d84287d7e70e7004ac2a7712e0a9c419be0a7a028b20a3a829fe1e81b3071a028a40a2898a81941c7600875330429ab06368293a0eb853806152586c13764450eb0e3854ca2b05cf81a6e4c1f3c0a19019b407800fa9650419b2141ac3b614a010029340a9a819b7066d029381270a78428e30a1d57801c394c19771c2069ac192c061806dc3a819833800a4cc2a69066d819b31380a3882838103ea177192813003b6a1010630bd1bb1e71bd06b8400a0d42902ba41b577d06b81e81dba17710a811b92418400a7ec6b001c841010b7210804010840011ab0074203041cf900b74240428e44ea0780bf069d800a4b029790a7945f41f29072e41d630768c3c82a710bb0e90f4067c9c1ff0a1a41ca90ed8538042a7c0709215370ac107cc41901a3d007542406176992811750a0bc1846d029f106684283f0eda878041cf206fb21ea54a812f11ec1f60029720a1a04ac28f90a2c04c81b7a201f22072c81d3c7c2d038ae3729a81072841ee3b8da65a05c0a0e81be8067bb6a7f1ac1065847b6e3b6568133a1b90749829ea0a0a01a34a54dc2b041ce5ebfda5a0428ed001a04dd99c2d9b953c61b041efe064f01c20)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x106bcb2988424154da62a040072c829e60a8c81df2163076a01dec1620a5dc1f780a0b029260aabc036a58c106edc1c3f069942d0192a066e41b2b2650679c1eb29d50a410eb8758041aec06edc287f0a4ac7c400a5ec1cc1bfa001d231250a2cc2ae707df479c4f01f730a09c2aa8067d429ff0a4841ca3068f028e16818a4060801bb50afa42bbe077b41de713e13d0768c40c1b01c6f06f06d0b00af0a2b41bb3070ec1a610750649819b5ebfda8a041ec9801cac0a5d41aa82650a1f0d802a3e075800081ca10c292d0a09428bf06ecc2aa6067cc7944e81a3a0a7f41d211230a2c42ae507ccc1f710aae428e70a3fc2942902801802bc1b6d06a841cc2b41c710618c196307a1e10a1ec1cab2200a8f42974074fdab0292b001ca0062842be6077a84ec02e14c810a4ac1cff1210a2bc2ae307de41f6f0aadc28e50a3f443061e50a2a44ac1ad99c1a02d5042010a106ca000aa8819ef0a7e428fb0aaa04f1200a961304607db01cfc0aad03f81fc28828ac0650ab801f76081c7c068061f44a02be20a2981de60c4dc0073ec3f428ab207853c04ac2a250a5a8b077941fa9136a96dc1b058c028b0071d81bf00ed87480429700738dd53706c1247ec1a3506bf000aec048829f30adbc68ca0a599acc2a6f0a3f428ad0ed8438041c7206fb00361d1011360a5b040a2953ab2a584241 (cond (Nat.blt j 41) 0x42dc4fc2b01d7c173007073b4186a0a4cda06e947e41c46bc2a691f51f300c9745040325d5410c28fb072fc19fd06c9ff254c64116f0ed0a80b30029bc073a4292917316b1630a27bf06bbc1fbd0a39650b286c10f80aa901dac6f40a5c800a98c2a250a6d820af8429be064070f42fc28fd002a244c1a81afb065a4306bfc28b00828f617916007888cb56c0297c016f428390a5ed6bc00a5881a110a9b9306be41967382a760a5d029af073b980a6cc7c06f429ab0ba0a5a88c060a3d01bfe07be96f0283806bf029f06c1ab806cac3169fc62109041bf30fe0a3b4297e0ef6c0079e019e8a97c62b043d82a230a5f09138177721c60b0400a6a86f42b3d172169161139077edd4f286c1074c86e81af60a5ed887282c11829e906ac41b2454ca62a04591fe403b1d4010eb0ec00ed7560553718a810a5d005aa2ff068c028b40030a39c5a85841df9076e47f4720296d974ca1b0405ad07eec188296b140602a300a4c81fa4074d04d828e400ca9770510a8f429f10a688297e077f4287b1b116e06bb02b310e10e2401cbd0087541046141db01f80a9910dd8428108741080560a59b2a5d0641064c800a0c8297d2c1cb80618c1be00a4d02a38077c85a0297900d8754041cf707df46ac2b2b0bc074b44bc28bd0abc41fa70a4ac60a2dc2e5d76992811f822f00ed7540428a506b8c2966 0x1001d2058296a1a90b0c01b7b0ab886e82c671029340a2a02be05fc0ba9728058c1b842b280a6841fa50aa841d3f06ae81a780a3dc9dc1ba216687dc42a04182f3c9ec48c04c2bf50748429610a59c296d1a317b075ec1c3d0c41b71a61312620b0b41ff50a9941dfb06de2e3299281060f47902a7e281d3c6751e006bd1581aac01a11a94429650aaf41b760788c1abe079ec1d750aaac6fc1d290100afc81cfe0a4f85e01c3a1a0075e06c429640a5f060b0a0fd09b6487282c123d7e2081d39106f41b22075cc8e0e2cc00021d4c815a2074941e750a8ec0075d01d7a074d81d341ba0a5894bd6a818ef0021fe2c2bed073e42939173070d45ec1d73075e4293f06dc01df50a9dc1afe074d41d33077bc6e429615395a90a3d418ee005e81d78282bec073e02936102938172070d06886ac293e0a59029760aea86dc6e01e34075b030fc0b207fb14e01afd6a3233187241dfc077c81b6f1bc0aad81aec060d59b613298a81005e06d41d6a1a9078c82ba81b6075d880afa81cf60a4d2e37192810a4d45bc1c3117f0a4ec29610a5cc3b61d6012be06be59fc8be1cf28ac10b87318043077d81dec06da42ab007d06b99684dc62a0599800a8d01ab823f0aa901ab900296d0abd01a611b1073709073bc1a3e0a4bc306c9019720828ff1697e507f8c3fc2a42b43cc2e005e607a9029a40ef)) (cond (Nat.blt j 43) 0x107ef42a71325575247d47aca079942aef001b02c2e074e82978401c6c0a6e1a0a5a81fbc0a9c02b3f5204b106cfcc0b190ab0a76a0ba973804407ddc4e81981da31f31e9a96c20b054cdca42aec731960b0460661405829660a6d082a806bcc1a02c2a074d82974301c6806cec9c42b3b4ad4fc07ee02a6c06bf819c2aea065ca87329044d818a1cf70ac187dc63a047b58c7082c10029af4429610c1aee0630b0941d310a5bc70718c1b3626cca97329041f660a99018400610b08c1d2f0a5b4507185a8846a406cd0f0a4fc2b730a5d4297b0acd02a73078a41ba8078ac1a2f063a9cfc2981ee5070fc29390c1b41bfb13b13384da62a042e4075ef42e04b80782c20074b0296a081c3e6b706cc4c0a4f029720a6a89b01ae906e8c1e280aba9cf01b200a28002c293b742bff074ac29690a5c428af1e11b026c0b0dc1ba20aba42aa90b0947081aff0a8ddad988c4d419ae06d80019c0a5c06bc2c3606e842ae80a5d81e241e028293a0aff81d2a0a5a02a70675674076d05b83ae10e0167e082d05f81a82a6b069739078957a049400acb429741ad0b0d01e22068a1a0aff01d280a59880a4e02a6e673672076c85b19f5ee05b840a6986a039c4a4361d0e011a207af41e230da97480400a68c50a4d41fa75c296b1aa0b0c41b7c0aa8c1d3f0a5b41dfb082a6b063e99c05b59bc1daf (cond (Nat.blt j 44) 0x12e81b7a8dc42a040c97f64b07f25d0a410a5901ae8002aeb0b18c1d6f0a6b42b2d2a9077f41b631ba6e4004206075c82aea0b1881d746e207eb01d6e0a6b02b2c0b1e8293e1f32ae072801ca206b981b730eda85804aa41b3516a642b210a4841f01b36006082aea0b1981d7606c8c2ae80b1802b2a07999af81a6c0041e40052380042390030acf80082bb1002b6b0a79029ac0780660a5d81fe870d143076881da006bf41cc29ae081abb5f61672b82eb06ef41e3c0ac90193b0a4e81be52bf061cc01029e30650a5d41fe7081da1072301dc29ab0a0d42b7d0c5a17cc1faf0ac8c193a0a4fc01c19029740760a6a829e20ab881bbb57006c84acc1b2306957a060a400829e10630a5cc1fe5075fc1d7d0700a6ac5c41d310090740b0d81d620a6818071d029e00620a5c81fe40a9e02ba60a0f029a80ad9ccb0da0283216e0a5b04d0206c80306ee42ae0075f81d7c06be42f97f41c760e1009b87ec7c50079ac2af50070600a5c02ba40a0e8d99632a0a0c05b0296a074985b41c829a60a6f81afe57a06edc2afe0a4e82aa6064d56bedfb652816a9076b401428280700b0c81d3e0a5f14071c1e0a5b829bc0ad8c9d89d0ac0306bd41f7c13f06b328578107b81b41e6800743120400a6e89c95a0287c0a3d9c0a5b01fbe06e0a6881d66075e02ae806107ae018215720024429b96c296b 0x11a7781cbe06d846bc1fec0aed41daa0a7a01cbc126073802b682e50a1c0282006dc4806dc8297a101d68bad974a046d81c73ebfd98a041c371400617c60aefc6901e77249f82b230b1ec1dad6c1cbb0ad942b210b1dc1da50a78c2b250b2841db106cf86b12a01cbd6ed0eba4380693658a81baed98a046c406dd0abf42c730768429bf0ac842c7d076b4227a0abfc2c77076a42bbb1a05c1cb706ce86a01fe5737072e42b3717d06db01a6e0a4ed4d81e75002afc0b1c81da00a6f82b200b1f01dac0ad802872389801fe4075d0606ce41c3b2bd07fe01b690c89c381cd81b6a0a86218042b350a4e41b6a01868c23e0acf844a10a1c01d72070e41f6a17d0abe82c70075f829bc0b2b01e22078b81e706ab1e90eda43805b9693718a811f12340bf0155d80abe42c710768c923b07d9c5e910a1b41d6f07da428f90b0ac8f02af70b1b41d7b0a6e41d7d0acec1cbb401cb107cec3aea1601079b0fc08c88843f690e01ebafc9b058cc30aa982a3006db81e281e31e752d6e0069e87b50e1c86810ba025d3182c1636218740a04296a2ea06ac86e4400b3cd0a1942aef0b1941d730a6c42af10b1a41d7b6e9075d429b30abcc2c6f075fc2cb423f0accc9e4026149c1070b05e41b2b075e028ec1c2ab8079b890b2069d05f81ca6066f48a82cb706ab81ab0182a2a0d9985c41aec202968))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x106ee41d42af10050a2d01d360aad41de40a8881d220aca02cf00b3b89a41cf6badc64a042bb10a7dc9074dc9a42ab8181ded0f00719830a5f4282507cf4798d07fd7f24842417af2a1002b2506fe41ba92c1be607cec1db30a5d47900074c82ab10778029fe073f82bf82b7073c93342cec0b3a829b0320187b41dac075f829fc0a7d01dbe076e81d340b2c02afc070bc2ab5077a81c6310306adc3b4ac878c1cae0a088282a0e87438041ba7001da4078a01be306e9802ec27726e00c6203041f36181bf407ff89e86fc18a11a500bec1d2d0aab01dbb0a7e41ced073e403b66101245076e02caa0abd81c3406ee86fc29ee074b82aaf077901c3d0e70ce901bbf06e882974078901f3427412487082c1061f85dc68802f60780a6801e220a53108041bef00a074a029f2106ec02a14c81663001b882ab074982aa5070a43ae94e01076c430b0947807843b661601070ac1c29070b05ec29ac170005072842be90748c2aa2073bc1d7d081c2b4b226f1b4070a05e80070a553658a811e80a9a800adf0b075b06ec00670650adac2b2b0aca42b270b29c2ca10b1f41db7076d41dad076cc1dab0a7ac29e9302be52a41aa0738c1cbf0eda758041801ce006d8c6c52b4306ec41ff606fec1da6075c03ae9d6011b82000620640ac902c7a076a029e60aca02ca4076d092a10ac982c7e076c02be2 (cond (Nat.blt j 47) 0x100a4302041e200eba308042a3dba3dc2b0400b0a828e50aedc1f695ea2ba0a4d65cb706c1141d82aa20028ed0b0d41d6f0abb81dfd0a8ec29a1074bc2bb5074ecaec8888801a02aa10a8c41dfb101d710ae942af207d9c1e272b812a962dc1b041de2101cb55e70050aecc1d6d0abb01dfb0a8e41d39302a7f0a8dc2a2f07ad41df9075bc2d270ae8c2af02a007ddc1e25074b4293b0a4d68ee1ca810c1cb3072d57941f660a4c0ad47f61cb706c1126001dea3e21fb1250180a39c80a8cc1df5082b33001d345c28e61c2a2a075a82aeb078801c790a8c81df40b3982be4075a02ae724ca4c9cac0031c80c1742a1c820110aca152486c1071fcce420a78c4c492c03232ac681d640ab8c2b360b3f81f3827707db06c18716070a9efc28242b10028e107eec1ca9079cc1811a44bd5001d2e077a07d48e41abb381de20a2c8a981ca906fbdd0f182c100f0a2f81d600aafc1d2c0b2f8b0a6f85f04b06102bf94ef072981e70071a1d4666f926c00ed85405ea82aa854d972a0407c1d3d0aaf01d292a91f0071901c620a7fc1c651b4074fc29bf1a90ab808b8a841df532c33f53c7641ac0a85218040741d3b0aae81de90a89c1d2726900db87304207ec829ac10a987b4a9c1c3f0a7f07841d3c077c82abd0099c7a93a01e69071855361ca81079a82aa11fd001faf0a4dca8c1c3e070fc29b9 0x48f03cc00c2ce20030a9840082abc001dad0acb0b0aa94980a075c4708292b073cc80aa0abf8b843009075c05078e022670b70a90a5003c42b490aa8c87ed23e0a08c8d8287b075dc1dab0788ca0a553a762a054cdb981c660a7c029760b3a01cbb5aa0075323042b028ad077ec1bfe06ec81c2006ffc2beb005075b060aa802d280abf42c41d7c0b3263003b42a43bc4075ac50a9fc8e81fff23207c941caa0b0182c820a4949881d7b077fc2afc003102a7e360a5dc64a04187a0abe800ea0ec0a6082a7c23707ff08bc1da40ac8c1d700a6d8adc1cea078902d3e0ab801ceb0729c1cec07b8032712a10abe400e80eb0a50768c2b22075bc30b0e8c981ff90759cac41aa10a6d4b9cad81ce90788c2d3d07acc2abf073a81ca673c073ac1ebf0eda53804ca89e49fc1902ab40abac1eea0afa14c45c41caa2a7002ced642d782fb543bc4242988420107eaae9b70ac10aed42a69078ac00e60a04828fc07f075f82afd078b02a6a0a6c01d3e582be40afa01ca107b981f24062a41e82ab00feba3804ed83ae9ce0122f077a01cb1070e028c1d7e0a4d9ae029d84201073cff65842410abf41cb3078c888403428f707a075e42af80789c2a650a6ac1d39442d702f30e70aefc2be307594cf0b0a1f692e1ce8100b8732042aaf0c1f6f1cb801cbe28286f0778c1de70aaa68edd0a81002bab)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x43c01884d82cbc079997381b41cf11c2a6c082b73070cc1ea4076c03c44c01e6007a881bf70b0982b6b6c1de40ac8801350610b0dc2cbb74dfc1ea5077cc2c270adb89a01de7078ec2b2506dedceea0a81843910b050e084281334a82d91b04013071b0b2d9837a141ea0077b82bb6263078d81b76843921b050e188681325a86d92b04059812c54d0b2c82b69070a4c079e81da63740e7126078d81e7806fb42bfc0aec01c3a743c20b069db70ac132a0134849d51290e30b2bd1281e6d3232f226c1402e94c8106fe82afa078d8206cbc1ce506cc01be0079d02b3d076d82af40aa901f2a079a81de40c2c280ad941fbe079d81c6206eb82b7a073c83f4cb404504c49c2cad3c80b5dc29a7182b0193206efc1e730acf01db50aa8c1de300ba870042b6307cc81e74072901bac0048c2fd11252682ee073802d750a7fc29a5102a94ea48681070d01e6a0aaa019e7076885bc28f0501c21079b81f30873a92b041c6e178070c41c320aff40381c2707f901f2e0afd01bff079c802ca0bb344841cbcba7d96b042ca60acf41bfd079b81d7a0bb0fa00da876069f719281079a81bbf0afb82ba20accc1dac067e42aea0c1fe0070b029fe07bd01eae070b82a322fe53a961a041f7b07eac6cc00a6882a32073f42bfc62d07eba0ee9ca812fca72dc1b040143dc2cef0b3acbf41bf60a0a41d73 0x10c1ebd078ac1df7072e4a803b660a010aab02aa60a02f53680b7d50981bec16006fb8012516816b077201b2106dc81d260a2320181eaf070f41c6807ad54944070a41cf800c7425041eb6070885914e1c86810778c7c0d9401221681650ae94506bf81b6f0748c1fcbf4307ab03f02aa80aa982aa2c742109041ecbc02bb93633323ee29084e8c18ac2c4dc2bb7073ed3a401661200720b1a02c660699c1fa40739c1bf03c1eb0078901de02b70ae8c2a3033733107385d0b186c10acec19fa071e41bfd2ed005905801c03f81b85881b4f2b73303610a4d81b6b3ed14c98a9c036e9cc10a1ccd9c1d2006fec1eaf0ade01cf00c2c650b18c1fa1073901f6506fb419230acbc1ce8b8da75a042b7f07ac0006d0fb1610a1c4d941cfe06fe41ead0add82a7b071ec1e230aeccb904dc2abd366077f41d2b0adf81be707abc00fa16006c07a90b32c073ec3d0cf4fa41b672b30a4c82976334324077a5d974a041cccecca87081eaf077f41df5072ac9c8dacfe42a7906efcba01be1133004f81a02b7b07ab0413807aa81ceb3f80a9e0b9e97710a81073c5ff02bad0ba7528041cb72aa004ec19c4f01c3807a942b7800dba8004aacbfc1cb512f12906bfc49dce401351390f30650b0ec2c39068e81f77072e818f306f8c18f90eda838041cbd07a88aa42b75067b41cb306fc2a365d68101f060) (cond (Nat.blt j 51) 0x40082a7d0030bb0bc074980082ecbfc009206b800081ef70020afac01ad0b94890b716734b3c1e69079ac2b290eba878043075b0bb4ddc19393fe0a5f86c8bfc1f3ebaed95a0400b430b0b6081c260b7dc2aea0ab90ff0fe8ccc19373233a62bd0b8cd1901c2a17e070b000b53451cb075841c330b2ac286b07f9dce150a8107febf658864137dbafd95a041f3800407bac0182b8ca80142b41e2f0040ae070e40110940142ba90040aeb000c2c200020b1ac017917c0a8642b3606cc8f0b7b8d9c1df83440c1eec078e82c6e2af0a0f81fe80e737d00c910304282b069201be1005dc28c2902985e82342dec365073b9706cc02b340aedc1c7707ba01df413517407b982c6a0aebc283c069d43941df237b0ad98282a07f07d070ec01760a30a51750a217958c0b7acd901df5126073b41b2f0aabcffc50aed81c761ec07b9c1ee3077cd8c84d01c3717307b942c690aff4ff4337936f17f0a0969db086c10ac07b072a02bc1c3907c22e0a098007c9e9d370ac1072901c37005c85d428480aaacfec2de7360481b2b07b941e330afec1ce12a83f9141bbba8dc64a045e8abaa1370ac106bf4021508c10aea4017116e07c381b27078bca901ee10afdc40aa9c2de333c077b43b6612010b78018818c3faa1b70ac136f005ac4a05a85b81e8b06c901fa4074a41b757e00a500ca54104c88cd08 0x400830aeb400c5c13073a800c5201d3000337f))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1129 : CC8.value h 1129 = h 4 6 9 := CC8.value_turn h 4 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1129]
      cases h 4 6 9 <;> decide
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
