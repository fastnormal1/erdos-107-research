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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,true)],[(1129,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100a87610401200f500987650400c1a400c1a80081ac00829800fa0ef00987630400ea00a98520400eb00987570400e900987550400ec00c96550400ea00c96530400eb00b96560400e900b96540400e700b96520400ff00b76540400fd00a76520400fb00976500400f900876500400af00edc430407c03f2514101d00ec9450406c0372504101900ca9420405c0326104101500c97410400a700987470404c03f1914101100ec6450403c0371914100d00cb6470402c032991c100900ca6420400be00d96450400bc00d96430400ba07a00c96450400b807800c96430400b600a96450400b400a96430400b200a96410400b000976470400740087647040072008764504007000876430400a800965410400a3007654604006400c963304006500b96340400660087637040064008763504006200876330400770076536040075007653404007300765320401802d50d01004008543404000000bf0401d50d0100000017c100edc25040000003f0402a6088100000007c1009872504010032589410000002bc100c9623040000006f0402e5890100000003c100876250405801d948810170096427040540259094101300964230403801d9448100f00964130404001cc848100e007321004030014c850100a0053212040000002f0401d9408100000033c10096403040000007f0400c84081 0x1004b82e5cc601008d82e58c601009b81d94c601008842150c601004982e5c8601008b82e588601009981d948601009a82e4c8601009a02e0c8601009982a0c8601009902dcc86010098829cc86010098021cc8601008f82d8c8601008f0218c8601008e81d8c8601008e02d4c8601008d8294c8601008d0214c8601008c81d4c8601008c0194c8601008b86f4150c86010089829d94201008901d94c201007a02e588201008801d948201007902e584201007f01d944201006bc150c4201007f82cc84201007f028c84201007e820c84201007e01cc84201007d818c84201007d014c842010069003fb714100b00fedb404008400817f00edcb50401803b72c0100400edba4040000008f0403b6e101005e4036a6101005dc036a6081005d4036a6001005cc032a6081005c4032a6001005bc02ea6101001b802ea5cc1005b803261d41005b003261cc1005a803261c410058803b718c100a00cba6604016900fc96504016700ec96504016816500cb96204008380016516200cb96004016000ca96704013e00ca96204013c00ca96004013d00ba96604013b00ba96304013900ba9610401c03b2194100500ca8620400c032a180101512e00c98610404c4bc02e6194101100a9861040544ac02e5d94101300a976104012a00d876504012800b876504012600b876304012400a8765040122) (cond (Nat.blt j 3) 0x40361edc42090402f1fc942090402efec94209040222cb942090403a4364c9642090401782e9c943209040335fedc109040333edca109040263986510904032fedc41090402bfec94109040376336c964109040334c9631090402b9c943109040325edc21090401eacb9210904032cc9621090401e8cb421090402afc94210904023297421090401a20fedba80401a00fedb8804017e0edba880401750dcba880402f40fea9880402f20fda9880402f00eda9880402ee0fca9880402ec0eca9880402ea0dca9880402e80fba98804016c0fedb7804016a0edba780401610dcba780401660edb87804013d0dcb8780401620edba680402e51600edb96804013e0fedb5804013c0edba5804013a0edb8580401310dcb8580402b00ca98580402ae0ba98580401320edb7580401300edb6580402ed0ed76580402eb0eb76580402e90ea76580402e70ba76580401260fedb380401240edba380401220edb8380400f80ecb8380402780ba98380400fc0edb7380400fa0edb6380401730b9753804027b0b965380402b30b765380402b10a765380400f00edb4380402620b854380402600a8543804023e0b7543804023c0a7543804023a0875438040107bc031950410021fd008d4a801d950e01009902e594a01009f02dd94a01002ec3b6dc601008f82e594601009d82dd94601009d029d94601 (cond (Nat.blt j 4) 0x725950a41008e0e8661950a41011b7fb70ca41011c7661cca41011bf261cca410119fb718ca41011c3f258ca41011bbb258ca4100dcf2618ca41011c119661d8ca410118e61d4ca4100c972d94ca41011932594ca4100da66194ca41009dbfb10ca41009d10cfb710ca41009cbf290ca41009c37290ca41009bbb650ca41009b0ef7f250ca41009a8eefb250ca41009a0bbb2e50ca410099b2a50ca41009932a10ca4100988cdf2610ca4100980cdb25d0ca41008f91a10a32590ca4100feffb72864100fe7fb71064100fdfb729064100ea7fb19064100e9cfcfb7190641010f3b6590641010e8febb2590641010e32a59064100ff0fc661d9064100fbe61d50641006c0fcb2595064100fc32594c64100bd66194c64100f87fb70864100effb718864100fa3f258864100f9bb258864100baf2618864100fa0ef661d8864100f832594864100ecfb710864100d8ff250864100d87b2508641009d32e50864100fd8edb2590864100ea7fb72824100ee0eb7261d824100e97fb71024100e8fb729024100cd7fb19024100cccdffb719024100fa3b659024100f98e9bf259024100f90e93b259024100f8b2a59024100a9f2619024100e90de661d90241004e8df32595024100dd7261cc24100de32594c241009f66194c24100da7b710c24100d9ffb70824100d97b728824100d8fb7188241 0x405e5217650a0405ac57bedc87690405aacba87690405a857ded987690405a657bfc987690405a4579ec98769040571fedca490404a356ffedc8490404a256dfedc7490404a2eda97490404fd569fedc649040567edca6490405b0fed96490405ae56efec96490405ac56c561edc96490405aaeda96490405a8fca96490405a6eca9649040437539edc864904046fed9764904046dfc9764904046bec97649040469ca97649040560db8764904053ecb8764904053cda8764904053aca8764904053852dd98764904053652bc9876490402e9523fedc549040521edca5490402e7fed95490402e5fda95490402e3eda95490402e1dba95490402bfcba95490404fbc9875490402bcfec65490402ba4f1edc65490402b8eda65490402b6ed965490402b44f6fc965490402b24f4ec965490402b0da965490402aeca965490402acdb865490402aacb865490402a8da865490402a6ca865490402a43edd9865490402a23ebc9865490404e8ca876390404e64bbc9876390404b9c9875390404b1fedca290404e04b5c9876290404b3c9875290404abfedc4290404a9edca4290404adc987429040439fec64290404374a3edc64290404eced964290404ea4aafc964290404e84a8ec964290404e6ca964290403abc9864290404a847d987642904023dfc95429040479987542904023a47c))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101b91ae61da50ec101ade1d650ec10178619650ec100ac5d6190e8101af21db70ac100fcee5370ac101bca59370ac10139a10f70ac10058e17724a8100585d7724a81004fecf724a8101aba1db28ac101b99a9a59328ac101a9258f28ac1015d618f28ac1012d989e50f28ac1019fa59724ac1019de61f10ac101a821db10ac1019e259710ac1015a619710ac1019d258f10ac10159618f10ac1019ce1ee58a81019c68ee58a81019be0ee58a810128250e90ac10198e1ce58ac1019861ce54ac1019a98fe1da50ac1018f61d650ac10159e19650ac1018e61ce50ac10158e18e50ac100de6e4b706c1018e258b286c1016f650b286c1018d258b106c1018b661f086c1018c2597086c101486197086c1019b18b2593086c1018aa58f086c1016be50f086c10189a58b086c101992592906c1014a618e506c1017ee1d6486c101496196486c10148e192486c1017d61ce486c1013fe18e486c1017c61e548681017be1e508681018d5960c8681018cd4d8c8681018b97ba593282c1015ce50b282c1017aa597102c1012ee197102c10179a58b102c1012de197082c10188978a593082c10178258f082c10159650f082c10158e507082c1016ea597042c1017e16e2593042c1014f650f042c1016d258b042c1014e650b042c1017c2592902c1017ba592882c10169e1e484281017a992484281 (cond (Nat.blt j 7) 0x101fea1f6a5a8101fe2e1f29ac101fd9fae61f29ac101fc5fd2a1ee5ac101fca1eea5a8101f9661f716c1009f6e3725681009eea3725681009e6df72568101ef661f196c101f8ea6e5968101f86a2e5968101efe9ee5968101ef61ee5968101d8771bf92c101fdb65bf92c1013cf6e7f12c101fcb65bf12c101fc2a5bf12c101e8fb73e92c101fb365bb12c101faaa5bb12c101eba1dbb12c10158f657b12c101586a57b12c101583597b12c1014fa997b12c101efb65ba92c101ef1df325ba92c101eeaa5b712c101dfa1db712c1014cd2d6e57712c1014c6a57712c1014c2d97712c1014ba997712c1014b2597712c1014aa197712c1014a2197692c101dba1db652c101492997652c101489976a528101cf661f292c101d9a1db292c1013f1cfa597292c1013e98be197292c101d821dae92c101cfa1dae52c1013d2996e52c1013ca196e52c101ce21daa52c1013ba196a52c101cd21da992c101cca1da952c1006fedf724e81006f6d7724e8100bfedf590e8100bf69f590e8100beed7590e8101bee61f18ec101be661f10ec101c8a1db10ec101bea59710ec1017ae19710ec101be6a2e58e8101bde9ee58e8101bd61ee58e8101bce96e58e8101bc616e58e8100b969ed90e8100b8e96d90e8100b8616d90e8100afe1e990e8100af616990e8100aedd6990e8101aee1d658ec1 0x100fdca4056e4e8c1d90c2010feda58043fb69a010feda8805207bbafdc8a05dd02e990e0100a654104b0b00ba8718042ea1ce010ba8758049dd0d46acfadbd14d5ae95e697f71281a6fdc4a044b44de94f70ac10fa5308043e994e010ba9658054ac03365ec50f89aacdc9c9c67fc3f43a64300690e01a2354d98e9a95ac65cf10ac106a0ba97380589b2a5d524101bd0cc903be6a736e7250fdc978055e525ad72837b383eea1e010fba828043eea0e010fba858041f4186f00a985005fc93b8fa8df109a63194a81985c63b05d0b46a552a7ea0f10ac10a9753805af65d710ac1521640b0421d4860101b98c911a03f7262013af67842333f0b764380429d90e013a956900dcba2055f8ba12072ba7dc6b06dff71a81ba8dc6b043fb662010fba758043ee9ca010fba738042a190e010a8653805d6a18e8100a87220402a1cc813bc6710fb75380478cfac1d9086013fab7d965a05aa02c7b108424100caded52c4eb4cfc1d9082010784ee0a87538046f54dd90a810a8721805a9885d9028100ba6ebf7268100182aedfa98a0402e5badc98a0402e3b8dc97a040739d97ec6b040060c361fb1ac101a9aa3b6da8101a929fb6da8101a88182a87edb6a040060a21fb69a8100182687ed96a04006092e1f71ac1001822a87dc6b04006081fd661f71ac101ffae1f65ac101ff2a1f65ac1)) (cond (Nat.blt j 9) 0x1062d1eedecc032a1dc13ad3fb00c432504031908c1a75c42b043c4389cdcc199c804677303a93f77ae7b4062855f54a51e52d43b53a43b889ce8d6edca829dbc8c5d9028119ab14dd9068108531080661710ec1a85c43b059b02a8601eb8187b3f14730e85b546172a4af2217240a142513f6b93a30fec95804032594416be521076410805790390de95d1e8c2802b01fc2b8ff2ebfb26810ac952c41b0428dd960ea54a8100eb8e07e0ac7ab7a143a3ea37406772306862006634e90de03f66160110187346b3fd4a70e01371f90a45ad6b16fc7280790e20fd973804297b65d524100ea9db13b97c82ad737207a7a73700a877d0630645fc0623ac4366ff3e65f46280f82001d94c014370fb87580403eea101342fc2e190e01701c15c91b89f92b82d5d842f42dd7a82e1c8601461ea50a8100e8d39c284efc2882981cde80da5dd9c757d4e9403b6a54142e6f742a00fdc9405bf82e1d4e013ec87a965a051bcfcd29c1d5086010fd9638042e194e01274b8fdc6a043ee1ce0156c47287a653a043edcc20172f3eab7da63a042a16ed8ea50a81da9ec4b04037406477133a07276734e5e630dd8ff003f721010fd865804ff9b9c3f6a1e010a300da86705fbafdc6a04f87b698ca410a6342e994e010ba6318042ea58e0154f5a34e73f907531080403694ad67265d98cbc19dcf00372a141 (cond (Nat.blt j 10) 0x59e818214b846c3fe06b06c6a007617e0627ad7220b1062b11f08682801862060942ea196013860fea878042ea1ca010f000ea8630403aa19c12fb5237e213c1ed1f70f50bf533015b9fb1fed1999d19c84ac1c05e1c0ab4763f87a76fc0629b2614ca414c1e48060edca46cd2f44a06952c5a9c5e439c97e00752108054802bc24a45307c2b42f01841811e807320a9ca6521907b1948641427b7da65a059db6bfb1a81004c42953a13c83b006ed3ef7f271d6716650601402e1cd01767983c42b044c079c2aedf6a568100187177e7f000ca847072908424100a4325053c89a1d95db7da43a044ab6bfb12810a466a014ed18c5a43f10cc3dd8fc3e59845942c928ddb19d59cc03ee9d01060a830e707016607807d0b44e64fe5e84ee26407e07907f7ad5ee4680a063aba9dc4b0428007b65384300f40f60fb0fc47c0f53bc0f81201210fd00a8654043f4b8d3ad2ec02a14c814fa7a91210fba53806eb6596811211b001ec54cd0ac3bd8dc3c150f163913d3bd47d0680df0690f53b700a87520407af5314290ed6350ee4c3bd8dc4ed1ec2e1d4a01341943acee9ef59a99e1ff9f842b02c04f02a864b44b2eda64290419adf6a5a81b8fda6a076bfb2681011d4ed5ee32bfb268100feca6058d50854943d03e9e81cf03d98a6d7610e81d8fec4a046942ea50a010fd8758044e41b40761 0x41d018b16745fe57052427c7a0301a390619c18630642108041dd8f4ecda3b90762108043cc5b41ad8c0183100642000470c4a83c5d4e50ac14b606201dec4a4190197f0654ad7214a1069ea653290419803aa5941fea420905bd00061953ed59c44b71e12351b87a7775ec975490400618c1c81a55959a43d1bac0372e0810d2d07b86f86bc6dc8d1efc1c325f90ac1011f9b981bc6e99162683721d6010655610b875180451ab4aa4b42b62a859a759421a0402a508c1eca9429054c5bcc0060e91e1fe5300b8754043e1afc1a06cc4edf5af3257ec57506685ef099c192d0dc9858043a5c880372d48162750010840c11a507b6a8302e14c601853942b05fa4adad7658e81b5ca43a05f060226224dcafe4b046fdba44b6a4f10ac1b5da93a051bc03f6a54185a963a043f6a1601011a56ec2c5d4e506c14760dc97580404665ce4be73a23652a57e061ac037261016e32f57e244c0e7a87c65b04193c0feca88051a5af50f4633a90842413594e90ac10dc8738061f29968101eed2d818e40b75318042e54c6011e4ec953290402c3fb262015712e92e77ae5377724b172d4fd6a11750fc0fb114d9086813b00ef63c316420a0404ae72a060ed5b8b99ecfb194ca417605fd1302e37aa533064fdde82a1acd79cd8ccfde802dd48601276b7dc65a0724f90ac11e6fe421090407f2678131)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x418e1063941fd4a1fb9ff86b01a222cbe0ba803b65941679ed9621907b594ca41176069d10aea1f596c10790b921080439878d49ecf6a4a81a92c41b0403b2a40177c7724fcfea42190438c3840067d9df9f92cf658a8122f433ca962190658a906c17fd77766772b875ca4b0650a842c10bc42901ac16e8150842015e95e72297f9018f018b15fa0076430042e1d0e01062c41ad3d1cf818b51770a016e5fe062063d441f622b1f86fe6ac3bc0feba78048245916beebb262811b81094b64807c192b0ec875805ce94b9422e1b60018b34f16357391f24b97418f02631f6062b018aa5f31695f9069f81d8c420106577c225537640a041a686f76a55af3b578010840010742108044f169e1d2a4ac10772a14e486c1859210a042d4c42010791a4439210a042ea1420185a943a072ea50a411af639963a21b05cf050018a561cac7932ea4864100a9213046affb288641634738012fc187a5a92f92eb542605079032a508641942a41b05cd989804bb1c18ba22d1e01fb061db25d4ca4100d9752043fb5d6014f406362e77c061a48061c56e84c0d3e0067b3d762a046d76ec4b0472092804b5061b96dc4b5de41866377061c0a065e58855c4b1eafec4219053c13b803250841786e0188c4bd0b85308041b2cf65ca81536410a054dc84281fec4109065cb106c1012b1bd1bd81f41a171e8 (cond (Nat.blt j 13) 0x52b5ce190a8100c942307b65086410e9a86d94b0761bb12c100da87205d00ad09f0aa80064b83b1fd41a6d066e419ad00ba865048e59b12909ec1f43b0aa52b02e81f1fbbfb284241001f41925064a43a5fc8b00b87560480669c183f1c78801d9048100421020401d08541007642604398206427f2f91715bf0bc2e132f27400183237c5ea5e8062064ec1c09cd78806e14b5064f9f9c189adcdec0064b9ac019ba26b075063f419230649419270e17b426d7ea060c07b868c19ee6e663c6745bc0742be2bc72227122a0635e00e306e4a4556873a92b0571f21646f765d0b80be4631ba688841ae86dc0019b8067a018fb063fc19250bf7e8060b8186644193b5fc2e61625fe2f45b6c9854190438161625b9061a58c98521904ae8ae1dfacf614a8100b8524049aecf660a81223b3da82a042e084201982c41b060a9906810b4da6ec4b04c83617b12c113c0610fed838043fb61e01ca65329044ddf83d652a04accd0018fc67e53a00a87550419a7238063a818f2063d02b9e848e9eddff4f23e0600af402c0e6b35ad3676616cabd1c4025884c11f631b16feda92190614ea4ac1875a92b043ee14e0112d6e0b3d652a0450a00a642b1a20754108047a01aaf875a94b072ea50641006ecbe4daee3fb5a811b300193b7a7459dc052c7aa00dc982048c120076424042848f428039818bb 0x1c952109042068888a576384c990066d061ad8c5ebd486902c1965a40b061f294a815b226a0019fd83a962a05798372a0e0101cb84fc1832061a018ae066a419a50668c19a1065fc197b6ec0f40f50f36ee06006bc0021d904173f6b36256235f113f3252ee00ba8760418aa00a764304f5ff5fd4212a5353bd3d53c44f86a02e1cc20100b8732046f83a801d4c0810feb738046062e418b7b76ec4b041d58d9db819f21f90e4065ac7628eda9419053e43b2a0e01133232529410a040134065bc1975065e44cc18a26e6384bc9802fd780df82dc2ec4ac4c41b2b00ca423042e45f42ec5fc1835feca64904073106b853c41803fc4807201835062c4a7e912c00a410304006aad7ccaf818215f52f56a312f5e172f06afc19746bd065a8197012e060dc187d27c0ba8708053995e1c009421705c12406a94eee9db652c1b76d94b06dd7652c10780feda780418a90b753080597a86ba536420a054d884281121486882c436a5960100941030618aa46c1eda91090400b4602016a822af0a02fc2bc01bb56a53066dc0372a5410dca87804a9819620fc7ef060942b83f41f83f87b7da86a0432692e262e3305f22b0653c42b0418a56ad0f22b536500193b064fc3e5689fb19f12c8b836bb26281205d402ea190123f6ac3a8236001a730f7064c819380f67e9061972a188641b3d862a048262)) (cond (Nat.blt j 15) 0x137d4e165086810b851080401be063d5dc52ec19e0777775b5d763a050f06cc0361d4811b0019f0c91a80dad2801f418e4061181a742e887a963a05e853cd3d419ba067894f5db419ea064ec1cc9f018656abeda9429054e50828187a953a0400688d1ed1fdcac182f06d9d766359306b9c1972065b0cf09062ecfb75ca4b048b55a90a942109048a088d3bd4af72884241060ea1d6886c100a4203042dd44201516420a0400637237754e9066d830a82260a9563ca9420904072106cf48eadd7712c1ca95329041842e54c201060d0290062d7656eb875a43b061d690ac1066b87f87c6df299681010f659690ec1ca9653905cf418a30019ee00dcb72041b3f0648418ff06682ddb292c167e6a606291b8a1ce90ac1963a42b041973b7d963a040067a0192f6266620dc983805bbc019508c106c998b10f81b2a6c186c325062881b321e50b8731804890021d4d4112700763120401d4c4811c7a401508481063d418f306588d4f300dc42505ff8183a1e85600b83108060e5086811a31386b42b2061db2a594a410019b95981fb065841b2006bf18886ec3fc021d4dc1065d01b27065b98bcadd8c50dd0e5f9d016e061dc183d1ff523180194c9c16fe7201b82f3069f09e86e82e5486011e45f9707eadd7b12c1061b858ea5710ac100b169061c818ea063a2ddb712c1069cde8539c1936 (cond (Nat.blt j 16) 0x10b600ca645053a46d49ecf9020b03ef27f4ad27e001a3f0094325055b419bd00b7534047841a2727d5ea00193933d2f206cf56bdcacfb10acd9cde407fe068c4c0076432047901d90c6013b70ef064d8fb41c31070bc18e077600a64230418f742776f375064c5df4bb81d061ef2018f10dca858061ea50e81ca87429042c8c5d0828101fd8ec4194beaddb70ac15f1063b4023e1e81eb063a800e6064ec1a6e06ec4187d7794ed6e76e54e96b736d06a33023900b8752048ccb8c8c81be40feb758041c28070812e4ea02e148601701ae06ae101b3e0eb00eca45051fc19230656bb7e71f4654e47d82dd8c6010630688488c1b01cc9cc9d0788006ded2d41bbf773061dc7f819357b54f9067f8912d06b2307803b10941271760fec2109041921a96c21b06a5b10ec1068c01baf066f80190400126e1f70b93108046eea4f106c1236001a636a11f600fec45041bfb6ba3a56bc22b06e89aa1da8192c22c5a8515e01baa06794c063e99e8183e1418e0962a40b052517620a048b1522d5019f526e22ed96e42b040066f5886902c100a63250617298a81b5ca63a0437214e01067ba14e58ac1001aa96a5a96c42b0489c2ea5d601227753962b0419e9019c41ba76ad1fc73b1e606a841a7f0b67ad0eca858053fa16a58a810679018af1c384becc5770d4dd886815661fc22403fb108241 0x1121f290e81431a20b048ec8d0acc98006e013d120007630204da258e882c12382b001bfc247b2bb06c801b3b101c780623e350006b801b2e00ca96504406980197706fcc1afe06ce6ea329ac106fa1bb1ed0197a0662a3965a42b043c419ef2bb0ec2e86253bf4006fa06af01a2206ed01bf4065d1bd01aeb2b61f000a9541041b2718d2819770658cffb6dd4ca410ee4a0279070a83a449d1c81a6da65210904025509410095427041a200f75237692fb1250ee2b60ef6230698006f406eb81bee065b9bb81ae52b006aac46ec7a46e4060e96e94889a819ff62a652ca1b0424a5598844bcb8419e101bc8196c06eb01bec6ec09e896e018386e206a9c1ae32ae2765b64fe2694276263735f246c066f0006acc193b12827246b0019f906fa0196a6ea06cc81b2617b18ed0414019509c107198019484c1064b806bd062953ed9ac19f83e8001aae064d89b5198db5e4210019f46eb06af0a9c196506cb41b2117606f8ceb019eb00b87530418627ee005421004e064b41a34317ddae4eb0aa820f9001a69064b0c578069957c88f41b6e067cc19bc36a20bb8aa032b53e3062c9a901960feca40904006aa01afa0042105048e819630bb46d0b62e212a064f418af3e00ef08fd818e51a64b7064e400f0953c42b042ea54e01001aa306989b8419274730b874280419b4064904570068f4193e))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x10064212051e41aab0bc00a96250432a1d6015f8061f19a98d06d44ac19642a812d6b412f12e01d9c1ae84e323d311b019f3401abe06ddc1ac19e1066ac2ad7d6d7650e8106aec03b65141ed4210904447500dc4210548c037289412f262a01d841b2306b88a073981abe066942957c4bac2d97bc1ab607d0043207041b70064066e052b500feca50419eb2eb4bb23546406ad8bec19b9067cce898ded7710e812ee06fc14b02fffa90c24132d2ee0e1063ec388073c141ab94b82f806db018019b6070c9fb1cb018f46286226ba5ec2e056846b4732cee21f290a8130d4f947587dc42a043b61d60101ce019bc4b42f406da1c066c9f069ed46d5981a2c39cc1fa018f06205fe653ca2b041a70b8dc65a042ac446509588ae80068f84c8ee158c1a29060e4a23a0dc871804073306d8d7066b418eb592bcbbc19e7070a41977421ca0b04b842f217290a81fa421090403ea51414ed46985dc42a043b614e0101a90bd5ab0f8cbd8072b06bb4e5394a722106fdc19a9430121081bb507e43b12206b7eb43a01ca8d538067f9298b981b3a3819a4070801a2a301c7f0ec00a942504196911fdc182d22e2ed06e2ea2f2064c57bcc55082810eb0b731080499d9e40726061a92887f10ac19a4066c8906cd8a341a6900653210418272e1065fc1b2606d84a2a93e93a6531681d01b97adf943a01921 (cond (Nat.blt j 19) 0x163d06c912072e41af406fc41be523a065e41ca7071e48ccd8add710ac16b823c47242f1200f54e536242a7b0a87c42b051ac0372a0810144c1a25065d4182706ad9298187106efd4f529c3067d5ef53e53a52f93881c7106ba819aba97c42b052904e004910688c1973060941ab44a453b4a5070c41a6306fd4d071fc18e563706bf8c06fbc1bbf00ba76505eb0186e7a04f6068e18981b23292dd2f42e9d4e01119ed7fc6b07b7f29e810719cfa8400d071b8ea9df0b75da42a0445755019f7fc4210907b6bf12c10092019fa060d8193c12d181ae1001c71207067e41c75062ed8b41af4ca9632905dd93b01a2e5fc06be5fe94c01b66066065a01aa947947a070981a3806fa8036dd84106ec5eb7fb5d924157012a060c819382201292f506af4e621c40b05d7718a8101de47c9dcc1ba7071c4077806e8418bc071901ba807c4f4067c8cd0b4f200dcb80041a2906785dac1827767064bc2ad98d8f4032e90415a46245a852806bac35d90e014a447163d0645f306bc12a8371d4e0175ca42a0419003e99141530ed7fa6b05d7710a810ed753804076e06cc018b24ea26406df81c819e8070e9706b953067e91ccbe8300643260418376330b7060b4186f0b6130065a418252fd2aa2fe27e06b01db064e8262451c419ea06df1506bac4f81a7d06ba41ca8070067981c6206ea0032a1941 0x10602c2d02cc506d001cbd070b41c212764af4df8c1841d01cc1a657ef06ffdfec18230ba97280490b25be066981ac032500c187dc62a05c86502c14630018ac06fe93ec5d5fd85d0035ef5b069a41b81b41a3f061841c6b066bc1af04e01ef06fe41a7b0709c1bfb270072ec19217e94e167506d8883740ba8538045121568139a85c42b07b7f2a2810b685dc62a042d01880069068068e81cb6063f019aa060f01aeb4bb4bc6700c1ab406cf4a94eb48581cb8061d845b200b8712041a3306bb843bc0019c1981a38072d018fa66c06ccc1841af7060e81ab20629068069ce9cea11d40066065068dc19a7060e41ae84b84c1a6106ac4a885072d418735af068c7fb699241b8da65a044c01bef069c41ca536a7333e1695ddb4f585da42a042b80062061068cc1835070fc19a306b912d078c1aad072bc18f5061fc1bed072c41a371824b53a66690718d5841b3627e0f60f4066e53a079c006b841c2f141841801a32072b818f4009743304d2e266506cb1a061f46d01beb069b41bf906fb49881caf0075424048008754104300a75c068b81caa063c19881b295c1aed060c01aa806fd81bea23f061e83c139cdf8df44991ad1e1990006dc83fae1e01327068f9a068b01c7c17b167066c9af2e17b12c1985dc4b051d10c52d43dd5c0d80006dc41ca1068b46941a3b1585c1a290729418eb)) (cond (Nat.blt j 21) 0x106ae4c86da94a04e880723103f06a00066803945e01a7c069e03910954e1886811a6ca864290484b5001d2b065f41bb6065857ac1abd0658caf418ef076b81a7900c9425041cb606ae01aa45e85e606ce9b0a7530805b06cd419252a7b85dc4b044bc18f829f54d738621a043b619601068bae1b70ac1864dc2b052b400ba8438041b6a1370ac1538421a04036377f06a595a69ee14e8106ab00921c20b0403084141853c20b05de9da819515646a006aa0006d881afb4ac120061f589cce0661dec0065a82bc2b81aa01ef06e8c1d3861494306a901a6e43ddba94290454bb4ef06985d9c18f5064b4cd81b600fe001cf60ad0ac069f87b54dc18e60fcca9210904ea81ba0074d41d78075b4a9d5062e7b7f26281381a76a94dc2b04036a50c1067e819a0fed94290490649d3a4cec1aa15af06c84029d4d010a7531804031880c1875dc4b054c5882c10ed87380429cc420176a001b3206bac18e75f50f00ed963804c9dce00064e41b720749c707e07d069bffb6a5241feda42906e36a5a8126446d0638818fa76206cb51dd1843ad7d32a5042413220ed863805ce80078077069a41ce5064acb099fdbe520160c18a45e0069881901dc1d81a68066e018b4072e044fd5253f406d46a5aa06e52887da42a042d40072f8851f901881c2e070889dc1d41d01a667f0066d89c1bd92c02523468 (cond (Nat.blt j 22) 0x142b06d8802190d01070a01db7069ac7c41af94bb0731f94bc070c81c2c765b5da43a055e003b6914100ca875045bc0350c94118552d5ff625b87d43b041d76ed96329041bfe06abc6a73c42b04052a1215393fa001e2d5e3ca87319041a6b457b4006cd8ffed769ce814390629f6bb25e81069b18f95d16fd1e2d765ce8106f9b65f90ac10019e9641b355200730769c7b42190c6010d86438043801aef077f01dfa06aac19670659419617695f11623ae06bf47b819690b20a3381910e8036a14810644bb00d8657041b2d06bfcae03fb596010fed85804193bb7da85a041abe5e014191f89189cb82ea50e01561ba9dc2b047a0ec49ead761ce811e93b30019be381b2a064e17a0193c70ac41af806c981d7c1e23a506a881df146c0b7008653205e1f3d64ec2b050f36a7b0ac16e16bd72b3af06f894ed23ac2751e50019ba064d01a2c069f802190c810660ba8528057901901994e1ca01bf152b008532104c6108281a83dc2b042ea0c601001d61061bc19b33fa3a9859420a041de3074d002ea148106bf56ec2a83710820100c9427041dee7e70679c19e93a143d00c921304f07084a8419ea240218c94108621080402190c0177b067ac19ad06b846c8dab2a1cca412b8203b6a1e01a86dc4b054538642a0419f90019a642a1b70ac14bc0eda8580443b6776067c019a67fb6bf26c1 0x10ea853804462f1e363042d46d06ac418af0074210041b26874dc1b040072b418f066606f81fe01ce0075881cb1072cdaa819e8068810801aae62b3ef46f060c01a6009889cc1be01afe129060a000679cffc1aad072b02d18edd6190a816f04ef83b652a041aa1001cb6072ac1caf06cf81b3c4756620649b6e1cca415f4066c41963628b87c65b04762612f062e800b25d3072dd4541ba306e84506dbd1328074077bc1d3b228b8da87a041924cb8640904021d4c813fe001b774c2b81ca4072a01e7a2ca4631cf918891901bbf5a40087530041d68c98531905fe5fbc1821069ec1a310ad0ea06d94036ea44142e3ed0ad6f25b400ed8640419f10ed65380400639c1db907290192347247636b7fd069dd0d01a2d0a90e66ab06d8403b61d8142a06e89db6a5281001aec069e819ae06699ea8fdcfb02981974533066d0cd81b3e068e0006fb02901ca9209071f8a0a106badf3f60698c219042010608800a20729c310506dc47081c7c2f807f62f065fc006fa41a2406cf818df062781801841caf5e543506db02841ca600da85404036e94c100ba850041b6d00dba830436a14e01472076f488d853600865450458c3b05883a48951bc50864218041e3206b841977065d41809d989d7edff5fe4f914e19068147c76c57c2252240d8731805d2253ef0019fa070dd4c43a03944fc1da0))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x11bfa7d865a040073d81861682162067d41aeb4ba001a2406b990e52e40076cc196174de0193906f941c41cf4073d81cf8073f01e63068ac197d4b728583fb619241fed8329041d62066d4196b06bbc036a18c100db83304026194c1070c13d8186a00b8730054b7f194ca414b3070a19d94a16ec1c20a3b752a041863001e2a068892b81974078e81e3e50dbc1a01cf34cef01aec067b9cb03d48801a3c192bc367406ee10a75b94b041c2f1213a8001d7448db41981cf11735281c1a60072ec1c2c538210a04876ba82a041b60200078941d71078d418cf36a38edc19e90f006edee1b712c1067f12a01ae607a9c196e073941ce9073b4866e16f5240ba86280403219541068e8021884c1072d01c25853c10b04cf01b3a06ff2a0b706c173ba82a04006ad41bf106eae8ee18a81a76b94b041c210a76208041a32063803d41b34862dc1b0400649819624b108cf41cb9072f41ce1060b92d4183447d16312e6626fa06fb01a6e06090183e001cba072f12063f59cc1ced06fb418250819ef73947b06ae4182d060cd1f04b4183d6f9069b40075901a684418fc67206ed002e61481073ac1eb0072f01a25434072f96f867a1853b92b052c4186406a8a14f70ac17b90ed85080616e50e81436062d4183106cac0069881cb7068810a0e2c18f666e0a87438059ac1ce5072e02a14c201 (cond (Nat.blt j 25) 0x5bdc1d72502071b5aadb8dac41a2f001aea072902881c2a3bd0b6075c4197e6f60664c1ebc627381c7a069d92b81b3c47d4fd6b9067f1a981d39074f41d3f0629018be46f063b01aee06c9ae8f70ac1070b41c2525abc1a2d7a500ed862046d69fb61a81062cc1b37064f5ee41baf0ea65380418b400ea866069cee4ac1eafc98a043fa9ce01001d30079070841c7b3b4741c71069b52941b334744f4061ec18b506b945a28ee14a8107ac97f42b002a195411380086522042941b26573001c6d067bc1971074b3fb61524117700db8530419ff068ac02e194016a056f67a06c881c3ca3b652a04006ae0eac196c074b41a7647e47f0749c1d2f069f0567d678070e81bf4061c9c913071d82173068b819e04a85f506ca9aa4006adcea81d2c069d51f51f81d2a074b8246a6a83f64ea5f417b062ac5e41abb001b7a06ca12952991e82c41a60062c88e81af2874dc2b040074ac1a78069e8e9c1bf40749c913d0dab01c3606fc1c801c72081b7813f4a306bc16fc18b0001d22061b4e981bf3074981d2a6a24666a44e65f00629c1ab7785d41985dc1a4187d06dec1929001c7706599b801a6606ce81a3617667b006540305a897ba1f659681066e019680a7540806ebb662816fa0eba73804006ab19a01cff0748c900db863045070b5a8ee9f61ac1064c81a3e068b84a19cd9ec3b69ce01 0x15bd6afa87c43b041d3909be5bfc1b785ba0758418e223e57a06eb9c841d296661657281646b601627227133406a9c6c1ce44a40075955dc1c2c00d942505bdbb648424106a993f1bd96a80067941b29487dc5e41c756e426e26d330281d3a2d01725709852109052e8884407189ba42075843e41aec573070a1bcc1bec06a905d9bd16a0006c9d4e01c6132b4ee409b09accb81eff14eb869048d6c32a1902411a96f96f163e070984d818ec0c006c94ca53b0e1f3175071c5b809a89a4cb06074d87301d7e1431a21a306e9c1af706a8dbe018716f063d0da8758041c2413402a1f712c117b6a2061c80066f41b2107abca1ef171071b5af0998994ca001d90d01074c72a18ca4118c91598edc1847e01d380f056a1a406ffdba81be3069f46885b45f44dd9c85f01bb500c9203050c7082c1831920b06a3710e81168007957b50a01c6e06af9d6e18e81074c8006be01ea607d841d6f075ac3902c0fac19ac7240746b3387c59dd9e01aac0638818b806ae10e01cd9ac1a6a1b3dafc98a04206af45956941bbb170171001ea40759c1d69066a9c899d418e017b3fb065c85a41b32162436069a003248541675078bc1d6a074d802194c0107c853910b0402a18d41863dc2b04032440c142bb7ed86a041bb763f07f7a763ba82a041fc1c7a3e87a4ebfda6a043ad94e010019c2dc28cef8197f)) (cond (Nat.blt j 27) 0x46cc02619541062075a018fb06aec182513d06bdc1931071a5aa03d89888dc1e33076881b2f076a81d60073ec4f87f94ec7e01ec1bff2230eb753805976a4a8175ba84a047907d078c0068841ef31b5072c48f81b8aa8aa4db08cc29c6a4907c8c1aeb068f56b0307ccc1d7e075d81b295b00674734a5071941ab75ea0f01be6b80b86318047857a87881c22001ef1076801b0aa0a9cda87068ddb8c1ae907bfc02ea150100a86570402e99401072d88b81e2a062b0636006ce01b3206ca81c60782d9086011bcb6da94a046f0006cf48d81fc6846b41ca9067c5d9c198a88a84d908adbe0d85e524075b9f06414255b067946e86ec007ba81eec1ac072a019f07660652a12a036306c981aae06ed003250cc100c64030418a672d6ba67226a001ee723207b17d1a90729419ed763075c81ce7079c57b5691147906aac06e8231061226071c83075c41ce612706bf81afc079c21eea16815e56bd5eb3c507aacc01b988bc5fdf07cb8606eb01a7a068f9790021d4881521760b04306bf8663abafed9a041ca5001b326ed6c8801c6c6251a2071f81eb431cf00067b41b31562067ac1c6b481d623f63366ec1a1071f5a4e36f20c1eb373b251a16fd1b11ac187f063e5ab5aa81931070c41c296fca64dc2b04006cbd5801c77401d6017f071ed827427333607a8c1e7d06be41aff36c060fc187b (cond (Nat.blt j 28) 0x16b106e801cb8b5da94a0418774e0a86ec4b0403b6a4415356644f800fea9506d7618e810b5516320a050d019ba758421a07fa484241d84e92b04007cf01f7c0779c1dbf06dc97e53b81cae63362e72143577a071a86f18d01da3001ebb2d6f81a670739c7f4a987d82d8bc8bc4ed019402e1954106bc01aee06bb029402ea198176c076a83077901b71076881d3d6fb57d4e20a24e5a65d92b05c8c007adc1b370b21f20610a2076a01971072a42d50860107bd14b002ea1d01074941aeb156e01a61073841cef2ec2eb3ae07de41b67062dc1c01dba06dc41837a76dc4b051c14992c01d754e006680fb5da84a04eec1b7fd84ec2b059f4007ac41e7d073a41ba31f3073bc3aea16010ba8518047a82a89bc1e6b068d5eadd07aac02ea188162e720121604b41b2e06b901ab207923b075fc1968064c81ca006bc9afc98803b61d01073dd6063ac1c6506ddd40c51fc1fd17217775ba94a05ce41cf24b5001c3306ee6147082c1065d01de5001ea906dec1f6d060dc3f01aad06afc9a41e651e765ba83a05d6ea0e813019a3658421a048c889889418f0141cf273300eb874041afd1590feb65806dbb61281001b74073a02990f8e91cffaff26281ebafc9b0592ea4a8100eb864043ad90e01001fa5074f43add460107f01460c8281066841db4001e64079e065f806ab83ac1a7c225073 0x4de44071b83001fa506bbdb060bc3f81afd2b02b92b7071b42f1487102c17e787dc52a05f94006a981db907688183e52a185060e1ea4ad81c742ad001bf107e857060adf843e81cf1066dc1e2a51ed9edc2a194a0106ed0206d881c685280b7060d9e9dfa04074b0183c015060a5efc1e2806ecc183d074bc3e01cef066d41fbd0788019bb06a8c5e8432a52787dc65a0418347e6074a8183a1429d48601077d9e9019b7071bcac4aa00075e81f24078958dd206099ef0183a074b01da62730eb8538045d81fb9077f019b707cec37e32a60749c1837a7b863a041da8077ccab019b42ae001ef9075dc1f21078898d1ad07ac03f21141edafc8b043b694e013018207b60ef076801c6e06bbb2615024177c137060c41d21183b6596016b1ed9fc4b042e948601a5d942a040069d1fb81a78060d84cfaff662815a7001bbe11fe039c1cf8073901ce25ef5237b67a37a406ad81b6207199eb1ea5ec5fb1fa1bd9dfc196a5e7060e82077ddbec1ba206b99ea81d7a001bbd07385fdded5eac1ab577977b06c941dee06de5489e881b6107495eb9e901df077f2eebfb62814ff001a7707da41df80e43202ff3e22a907a94ad1b00cba80058074881cf45eb387f99a0021944810a207dec1f7706cfc1ab106abc1aa93e700a8645057fdde5ce01bb22c1b78064901deb07e3b8071f81bb006ea01fac))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x10a0a81ce5071affb484241069d01a78068a9cc840a87308042a1cc6013e872f069d0506590087d943a061f710e812e712d0665f60a531080658f486c1064fc0070981bac77d065d819722b1069c01cbc001fb506806b060fdfd48101db5081d61061c41de32e50c1b2d6aa72506e8c1b772e02e72e9001c24060f95a5ff1fa41afc06ea1fbc0069060f5fcc4b01de12e22e306cac1e2c6a87fb067b41ce72a7001d6807bf05068060f1fc81e3b07fc01941ab607acc7d44ac1f60070e01bae06cd01be600c865704fd5d809fc1e62077e0995d89f9c1e2006ca49f878df841821066c402594941066a8aec1d3c06dc81cfc279062d8b8889072e4073921ed94e813b4074fd7b0b90ac4a9c1cb52a9001dac07cd81fec078bc19018387ee078dc1841ab206be01e77127073f819e46691e022039ef85f41d3a081fbc06927717b627071d819b2064c81e27067a0d2e2066b81a3c077f41a7e2dfc0c0018c1ab17bd074e418377ed126073f419e31cce01b6f07db42061a41dbb2bc441e262419e7001daa07cd01e356671fe17b07debb63f1ac11bd7fb062c41841aaf7bb074dc18357eb1240729c1bbf062d69ed94e81a8ed96a041e225c19e32bd2bb87d942a0437ea01d060c5f9c19bd07f941e28078c01af1120066ac192b0788019e1181ca306ca419a7077d83217540a05fa019a22b12ba (cond (Nat.blt j 31) 0x164031084c13b0075b418e90b3963dc2b069fb65a81b8ed96a05e0eb875807abf6e281061e80071bc1ac28610a19c2c82d418a917806c07bc41db91c1f2406d9c1b77071b4183a698648bc1d3306fcdd0a2981be5060d0aa54dd08681061b856cfc803b61941fed642904036d90c1065bc19a9079d01901bff475060001c2e069881e7f0758819a864007fdc2bc1981db30650a0ec28610ac1724418343bc26d6ee07998286d2419b5070a419b112f074bc1c3f070ec1e7e070cc19391fd1ef324076a41e3a2f21f400d86450696e18e81141c250b60a75108041a6e0b62f9073f019beb84dc2b0696e10e81001e740a76308045c81aaa073e0006bf41da73b4078f8182c6a80a7781dab07b8c1af5061bcc3c7063c42f0f9429d8860100ed98404be81a23070c41cfd2fd066a4036e50c10a763180696e50e816e254007fa42841875141ae967b06eb41cb357b067a41a7d4ad47a0a85108040070e41da354282b07c07f061cc5881bbf06eddfd4bd0b8940ea8758042a1d46013bb1751002a1d4010a1b43fa9d60106fe41a2d060dc1e6a074b4197310007f901c3407a061b81bba4381f47f007773406e984f42867074c0e901bf2073e02869075f81eb6401f78062801daa0eda758045b64dc2b069db70ac117d065bc196d4a0281e3a43b873dc2b045001c2f4347a62c1c81d41869138 0x41bef22c06ef43c418a3076bcd981ba50779c18e51b4069cc1a7707aa8de0196706ff41d23068fc1aeb0b8066fc1b2b07ad0187d069d42e4dbc007ee01caa2c1bee22b06ef03c018a2076b8d941de61b31ab07aec5081daa069d82d0ddc1bfc06598007edc1ca90a0e4a101ee2071bc1ea01aa061941bed22a06eec3bc18a1076b4d901de5070dc6c9fa018740a2f9ea41d6d06fed0f819656763761e306ae43a9d4e01076888b802e50941001fb407b8c1ca67fd06188706fa889c1bb80ec061f81daa361077881dea077c01f2807fc86bc287e0a1e019f20719819b64a6071f01af007aec1c700769a1d6e52c122b065dc1d3b0678c1961061c01de50eda658045d41cc6fb6ff262810ea6438041bbabf6da81001de6072803981f31273062e86a438c1b34062b81f02878141dbc5e5061e01f4186506de01b2806ea01da0074a0bf81ac187306e0eba7580418710ba7218047c41a2aa7d942a042ecee0007ae41b380780a1b82fc1b300e2062d8694e075f11f01a600679819e807ab41955845074981b74060cdb8c18740a85218041de50c19b307ac1ac1b99bc42a14c60106d893a4cd4ff90a8192a376073c8ef0006dc41c31068b4cd01beb3fd064a4007ad41c78076f81d78478067881ea9069901d7600b4325069d6d0ec1067881ce806ca818320619c183407aac1de0066b906c1a2a)) (cond (Nat.blt j 33) 0x41cbd068bc1a3307bd8306685eb4ec8192106ac618ea4ac1078995a4df81c2037a001ff10a1c419af06dbc1df907fb419bb072ec1a2d07bd0626406fec1bbd301dff06fd41c35074ec1a75069dcedc1b2307b8836a58e01060d14e9486502c106d843b8cfc1be507bb1cea54a81063238a7dc52a040381ea307fb08fc19aa06da81df406fd81c2206fc0de4800a6545041c6b07cc81f2e6a1081fe706ff419b55ad6bc06a841aa96f03aa06ac4197907384007a841fea0a1a8c071a9a801f2f07ccc19a806da01df2070808f41bee377205077eb2ea15241060e97c41aa5ca85329057e9ae91a81c2c85da94a046337331001e7d07f981fb220286600a8651041fff00c8653041be223706fa01bfa008654304fa818730669c1f37078dc1dbd076e41cab063bc1baf370067fccb41ee6a85dc4b041c26074b01cb85f4069981a6806bd01a7807acc19e807af41a7e378081f236e7069b81aa8001b330e0062943840081fe8001fbf07bb86e83dc18eb481ffd23206fd41be3062a41dfb077d41ded076d4db08070dc6067f41c714b10729c1ee6076c419a12650668c29908601077c01eef07a841e2c06bd04e403aa1d01075947b41ac3fa9960106ba6ed84a041a25001df20a0e830f2341bf0062901db0077a0287a07b941ebd071c81e6026006f097b01d6e06880da81bfe073a0dc8007ee4c (cond (Nat.blt j 34) 0x41de206bc01abe072f15e14b01df607ca4599fbc5cc007fbc22c1801c21077ec18ff5e83e307efd0e90e41c390a1841c35067b58ac1ced523068fc1a613ac07c981ae100282207fb81eb90640601818419b029f070801dfa063f979d0e50e0f881c2e078b9d078c9a2750a0c0e00865350460fd8638041c32067a81ea407bd403f6a1015e37e406fc7f6a50a417fe06ae16ec1eef001ffd07ad1f07fa45681bfb077d418f95e24344333bd070a41e296d8078b552700a0ac1cb9067fc1ea17e20c900b8634041c2e070b019e607bc5780186856706fc01ab67fc07bb56e4007f9c1c2f0c18ae0a1841cbd068dc1efe072dc19fd07b91806fe41df3063dd7801c7b06ae478fb65082411e34a106bf1ae4007ac1b0a1e57501e294419b706ddc7621070ac5081cb5070f46c41aa1068d41efc001eaf07fe1a073a86066d81b76078801c2e26b06ff0e95606699707fb8d885b0da01e62081efb1eb068d0b881ce2001eae641ff7078bc1ce926a06fec55563613672bc070b4e9019a507fb45ac1e61481e273c19b506dd57fc1c290cc071dc1ab5077a4182808b845b018a4078f5880007ab5851107898e066d01b74117f81c280ba8638041ab30729402ea1c81078a01c22241dfc070a81c74072f91e95ac1a343a037c001ff32099819b106dc41dfb06ff41c2906fdce80e078841c7307fbc19bd 0x1004f6a1718ec1003cea1b10ec1004e4183b004e1efc013706cac00ee864a92b04013476b004ce16a50a81003a9ce194a81004bea17086c10039618e886c1004ae1690868100387fb6a1a41002fd0e80126ca854290400bc2b60048c3e80122ba853290400ff061900071ac1825002dc3fa19601002d50d400b40e865380400b2063a80076a01924001da70e864380400769418bc001da4064fc00ac0b865280400aa0b86518040075fd6900075f818f5001c3900dca9004007b84db8007fe1edc0070d5cac0070d003725c81001f8036a1941001f002ea184100388036a14c10038002a1d581002f802a1d501002f002a1d441001cc02e19501001c402e19481001eac129001b46b8007c9803f15141001f2400dc54504007c9402195041001f2300765410400a1a802618cc10018c02194d810018402194d0101f37a0028e31fb001d340096430040074c8ce80074c4e9c0074c08c40074bdbd4006fa803724981001be800dc9240400a0f8025d89c10028b66680028b70609c007ba8025508c1001ee95bd001f6000c432104007cf9484007cf40150c8410028ac00c94130400a2a8fc000a2ac78800828260020697e300282607fc81ebd0680a1909e418c1901c3c070b01c2400a854505decd078fc1e31077f419215ea2419b30640fed86804207fb18b41cf00a0f01ee507afc1ea8)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1141ffe081f640608c1a68001de906a07d952ec1e7947ea74dc2b05d52a4ac12290077fe0779819d39de98186c077801965070d81db8084210804197776c4b7079d52c539c0061ec2060e037fc4f0077901f600650028ae0aa802ec1f6d62207d9d5ec1dab06e8d88c1b21066a81e3943007f9c18bc070a40060d818687fa076e01de2066f001049c01049000c28620020a7f800fa0f80f60c40a9e828a80a2981df50a20a006e077bc1bb7077ac1f3b7fe062d41c61075060b0182e066dc1f65ca9631904012f06fec1b790a18004fc0a3e15cd5c83dc1f2e15d901a6807cd84078997893981b784e8069a819b40a0fc1c3e07dc01df2661cb863290428660e40ad06de402e1d401070901fa007c9018ff4e8015c15bc27614f90a3d429f30fa06c858cc3f02b419f607c84199fe13941c3b013e028f40f90e60eb075078901dc1d018019690a0ec2837067d4bb01df4075c81b74075c01aba641ef0078801dfe077f01e220bd4a206be818ae07da8ed52c42a838c9e41fa067db6d843a04bb01ac1bd29d8ff693b0ac107d89ea0a96dd7692c12776a9004b8c900175632004b1da4012ada7ec6b0401290688401282280049c19bf0049419bc005b6ea3716c1005ac1a3d005aaa3719681005a2a3659681003fedf619681005901a3e003ed1b0016213f00586a16e52c1004fea1770ec1 (cond (Nat.blt j 37) 0x106afc1b7312906512607bd4025084c1073d05fc1f6a071c21cee4ac1081fa9201abb132001b81e7606dc05b41c280a9901e36101dec07ed96fc1abc12606207bc81833062cc48c1cf207da028f7069c428f106aa8282483b642a041e714fd0a59c5ac1e690a12dc75f060787f01aa506081b603d545cd00db64504007e8ddc01aa7005d41942a2e5d2f1e07b9829fe081fa276f06a9801740640a8b564bb741ee507bac1eed178544c0207b9d3e461400a3a428ed07ff01fb607e890801ae606ad02a9685ce150a81064b83aa1ce0107b801e0f801b2e002a3506db42953bc07d2d82a2845807b8b6ebf26c116e07afc29f70774f33c1ee500b943204282a07b982aa50698c1827073a818a707cf2d0b706c1962dc1b0470819b007b4ea001fb10a7cc28e20a39028e8078d43a4ff10e1ec01926067c03ae1ce0107ae01a7cb8eda6a043b6a0e0106c9a0e994a810029ee0a2f428bf0a38c1a76873b42b041ab9875b42b041fee078b818ff0e007ac90c81b20069bba3f6da810fe87380401604029f90da943805298807ac029e807ac81eb80a2dc28bd0f906a801b3c07db81a357f9068dc1cbc061e419a30e87538041a6f07fa41f6b00ba832053881f2c83a642a041a69a62dc1b06e9b712c183ba62a0402c1871060bc18237ab077941dbd076e41deb065a81b01c3b07d9c1882e9d0e01 0x765f996c1004481c7b063a829280a4a8292e0a69c30a1dda8818760a3e96b81c730a194283b069841ae106ac41a6007dc65cf18ac100240292c071ec1b23065a81ded67800f0a4ac1ff4190081c7a0c19690a1919dc1dec00292a07fcc53ce071dc18e667e067c018725aa00407f89e94d1b206d0a9a16cc2925071f029391c292907fc8e7aa0a0f01c780659d9d4297a075c8183387da65a04196a5750a1b56b32a1d524101e881d6306af4a071cc18e20a4881c790a4984cc30779c186e00da963041b3c0a0f96941d660788019eb2707e65722e101e802920201c770ab8829240c3d55d94ac36a1ce0106e881dbe067a81a7d067a4007b0a3f86071d4196800b863004283677d074f81da4071b818bd0aafc28f90a48430a7d018bf0679c1c70064fc1ef2081c7e07ab81b6068fc82b8282c0028fc101c730a3e028fa77a0718dc0a0ac1ab50ab068a00074f03071b018bb0a3ec1c720a3e42d41a2e07ec01a2706ad1b77983a942a041c7b065bc1eab001d028fd2c5cc1e78070b82a6a078f0a077c81fbc5e5101fe609490307be0186a068078c81a2c015c1ecc3f41e69001c86842245c41c2c0a9a01e3a201df007ee978c1e7c0abb428ef072901ee0231170079b81e7a0a3ece069d419e11392c2994067882b53f00071205c01c2b0a99c1e391c1def07ee57885bc1e6d079e428f6)) (cond (Nat.blt j 39) 0x107fc81b6e3380fb0a3066a4bf09ead9770ac101764283806d986b4297c07ff8e101bb206cd05f81e2a57607a901fa4076b01df20fa4819e0233062901a3732307fe09ec7e01a3172028292306c81cea50a8146f27ba7dc42a04cd18c405150e3582af91ec00c9721041b3017a078995c81dee07af81e6607db01c22072901ca8a63c42b047e01d31721c40b0428f1070a002994c012312fe0a3f16d4cb0bfe5b714a8123e0e87218041af706ca41ded07fdc036a5441ba7d95b048b89c11969f654a81002e4a30282b06c9c5c41ff106ce41dfd56907794286f0a5bc6800258c9412eb072981ca20708028e90a3bc3b61ca010a3d01bfb73a962a041ff0460ba7dc5b04207cfc1d252f40759c8a49a801c1f7206e816a29f658a812f02680030a6b800d89c00d6c000989800a4dc29330a4c5b072901caa063ccd281afc166081ca606cb819750a7f81df207a901f28077b04d81901aea53e0a19184a8072d01ee406dd81ae40e007906907806be81b01fe800c241afb681ca3063c8293017206be41fe708286307f941c7b07c072cd907b8c19a7005c41af82c806be990728818f10abcc292b0a4bc293516506ba01dac06ae02a600a5e41ee8077a81d7207bf01aaf067a41fac0a7f0283e063bc2ae4b87c62b04286b087530804286c00fec6505eb021c84201fe65309041a68063a4e9c18e5 (cond (Nat.blt j 40) 0x13ec0a3b45999a02ae9072ccbc81ff307de51653c21b0597710e81069810fc05b8069d41eb8079b01ff8077c828ea06199006594007a0787020aaed513b1f8582839408e41ca50a5c82d433801f106fb98001e028370aae43aea1e015ae1e116513d06fb828ee1c1fe206fc01efa218540a041aa50ba821806ebb65a81a8d942a06a3710a8136f66c001bc1c428e006ad84e52cc18680aaf029ef2bc66b3bf0a0a3b5bf12c163a653dc2b06e3b59681001b57d56a81a6716a07eb81e3e0779028f3b8d965a041ae273c001a43e01acd0a0a88a81c760a58c2987a47069a1e89cc81eee072f97cc6881a6e43f66506f8b6a7f12c10bb43d6340019c2aaa104a8b1e715fb0021cc9810b806a98293e069941b3307bac28c1eb3078e45fd6942e42e803b6a10106ef97a81a765e80e6069943901f78003c419881e4b87dc5b0418eb1b90a1a028600a0a0036ea1811b006dbc02ea1c411b113100db865041fad07ab41e3306eec2af7629181bb70a4e0cb0282107b941a393280a4a81ceb0aa122098f1a901cad5e55bc006f4cfbb63f16c13285e301d0ec0ea7c6cc29a20a0f8282406ce81b6c1a40a8e81faa07aa81e3057c502b2400c6321041ead241baf06edc60a0941b374bd5751a812c12f06ed5894215086010a4ccc9c1ffc07b801aee43787b952a061ee50a817e51b50a3e41caa2a6635 0x4d07f9c28752750738429ae0f1070a4b0aaec19ff1a006ee460a5d0306bd01d3f0a5f0907cf41bf106d841f39b7d653a041bfa3280c18f4002d02c8287306ab1dd4006bfc18b6bafed6a047f01ae1070a400af0b10ec0709319484241060e87b40254c941153e41aed062b42975b7dc43a06df654e8107cd01bee002a82b09ac1cb7074c419f476c0a5c81d3506ba81aa987a952a042aa6060d40139065e828a30a2c420c9a829a20a5f01aa8072e5ba0edd8ac1f31062b018e90098c1d2e060981aa7067c5fbc00a60a806a0e307c9c8981ba506ca028a10aba418c5a42b780a18c6141ae60c28f7088a8292306cc81b3307b8c00a70aba01885a0406b948941ba406c9c28a006907bc1fb419e6767067ac282a1b06fb1e26fc075d17b90f43002981ef107ca41aa40a4f028f71bd7ec060bdd981b300a0a5be9bec1d735ed43cb86d92b0400a206a842d01eef06a8800a00a1673061e01abc06a81eec1eee063b81aa1002801f8288191a244069fc1eed079cc1aa000fca95042c58881e68063b18ec3b61c60107cdc1d73072ac29785f607c8c2afd1b74ea004a81f01ec18470a2d02ae0685807f5b06494187406af09075c820a5dc1caa072b84e41f3007cd86a16d90816f1084012907b07c07a061cc19240aafc6ac2e445b516316c16416b0a4d828f56650620abed58419f807ba41ee5))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x10639828c6d5898017b0ee581f77206e81b2c072dc8d41b2b0a4f42974279073e429e60abec28e7066f81b6e7ea19eb81bf106de41f290a0b56ec29a20c1b20068c81ff7068e5e9c1881b64d95e42b041dbe003a81b3106fcc293b501f75277073dc29e4068c54c5902c10a1982a54c6017a3003a45d9107dc831b506c9c1cb223006da428e20abf029af075c8af51f91fc1db673e081b7407c916d81a2e0a5f40401f71273073cc29630689c1f3173c005d839cf07dc09c81cf20a6fc2ae407cc81f6a07ac8297d06ed081a806c9450a3801b6707ad830a6941d360a188186573b2790a1f8218c420147c0768c1db3060edcec00e517207cc018629652109041fed1e3074dc29aa060e400e10e30ab801eae106901eb4142ba30a52c1f6c26e073b829bb0fe079f18801ef407fe97e81d322a70a686086502c13ae06ea8dc52a04016d0e007ac422028bb0a28c1e7907bc41ff7074bc1d33074aca901dbd0a5f81cb363a2bf2ed0a6a01d61663002fc7081a2e06dc06ac5ec1dfe0a2881dbc07fd800be0bc0aea42801abb0aaec282907aa41ba706ad402e1c8810aedc63a700b73250428770ec875a64b0402e1cd81061a4297c002dc2e41ec8dc2afa07507417a102ba406ac01a280076212041ab50a1cc28230ba962804e841a3e0648800b60b40abdc1c45dc8d01bb30785428af066981b36 (cond (Nat.blt j 43) 0x17f9012e59cc5e89900586d981b712612807eac29fa073d429f20ac941ef306fcc1bf50a4bc19f8060ec1ba806d850d41ced62907bc41faf7fd1e506fed7ec1b2f62d0f173a921a0428e64bd06ec619364ac162a261065d00542b2207bc01fae07cd81cf20a3a82bb606fb81b210123c491407bd45bc9a42b2107bbc1aab072e4994407e9c29fa0a7d87f0b8c1de30a38c28bb06eb98907f88fc8f426610a4ac28e9067d01ce906fb5fe41af8628065c804c7f12cc5d01be83720fe8758041beb1790a4b4ec01d21006b8f4501b0121301cb60a7ac3dc28bc0abf81eec1e307bc81f6c0aec829b706bf45f1bd81bea1828e663e06f994e01c780ea06cc028e006eac28a4775708076f8a0a2e0b00e40f0fe2c4802afd07bac7881ef107dac02a58c812fd06cc002594d41060d42baf0a6d029e806be8361d4e016f206f9828e207cb98ea9d7712c106a8c1c6b0eda638054c83901c720f30a2e81b2a0a2d81ba517a0a1f9dbc21cc420173a641a05ce988681076cee9b70ac10a2b800c28bd0020a2f80081bed0032650020a5c400ef0b3641f7a27c073f029e912c0c1aee0abb81ebc06ee8207fe81f2206e7be06f06dec2be5005f43b83b43c0206bb42aeb06fa428b7481d3f0758dafc29ae06c84182706284187a07acc2a41abd003b42c5707de09e81cfa0a79c4a890a4f82079881f202a7 0x1162070071202921321224060a48e82a2c0a8e04ac1bf2579737a7dc65a0419819380a1a8020297500813d064b001c4f002a5948100513a06e8401029aa0030a7800082b3c007941984d81a018c19c4e02b350accc1f2907c8c7e830769c1dab0b09829f633606da4186f06ba02e9d4a01063841efa0a8841c203370a3f01ef067456e70286e078d108c1e76338379001907907941984d078c4d82b3307c841c21207074dcb801fb90748c2a280c293d0a4bc28fb06898186906dbd18c1cfb06ffc1fbd272065c81a3606ca81ae8b5da63a042c2b06cf01b3b077b028f40a3b0182a06efd9fd8e49c019a3001904c9f1e1062134406074d46cc554bc42b3107bfc1f2507e8cdec9d440abe6e1f70ec1070ba1ee98e810a9d49dc5f41ab906ce09999bdfe428f1077c41bbc0a3a59f1026b006f87804bc1844c5f48de09b43008753604ae81d31301ca91260a3ac2b2d07bec1bfb07c84292f37f068c1ff93d82c260a58d9b41de70ea0a39c991dcdfec807906ee81b270a3bdca81b283f80e742d1877ff006f06f84b5f12f74b072a101250a3a82b2c07be81bfa07c80c0aaf01c2a2670a4b81b2b37e068bc2e1d42017fc06c8818a70aefc2c240b0c02961077941e3b0a39473750a2d49aaddb706c14f30076210059a41b230e626076f101bb60a3adc981b243f40e3429ebfda8a06dfb65a81)) (cond (Nat.blt j 45) 0x1267227061b81b6722907aa828fa002bc1a46901fe11ef07fa4b941e630a4e4293b06da028800ae0681a307fa0b902c776fa75a943a041da7079854c82939002b01982c42bc1ef4263441fbe1ec07f98b88b8cce81fb20b1d5be0f890b93be9f710e8100feb8604ac42070061981f41ea80a3d000a907bc4980e0a9a02969cf70ac15600a3c800ac17c07bbc1c650aafdefc1ee9069ec707eb428b30a0fc1de933e0c0250840164732f00295f0a62271780a806117a0aa06017733f06fc01bf1077b418b1108f0359dbc2c01b3a0a10dca738041cc0742902988945d9e0a37c5e0cf41bee077ac9bc2a6e065bc5476062bc2a62ba9c42b04cbc1a6b30aa0806ef82a2900285b06bf41ce507081501668888295c0a36c2805c85d45cc1ee8070f82ab87b8076999d42b3c7742373c28be07390ef1dd41beb0a1f828ac26c062b02a6b0a8fc196cbadc65a051c8c75a963a043729d6016600ba7318042061fc292c77214846b005b82a6606cd02e94c601317620a054ea58a81079b8016c061e94ea4868176c465a5dc62a0400743900793c5a41bbf06f819a4573e77607fa75dc2b041da306f57f181880072073307d0e0750773459459c1eba229181aeecba940904286f0a1f42c6b076e41bbc23d061f41bbd0a8f01bf6064f421d4c60173a141edd6a58a8157b06b0b09de921c40b04006d (cond (Nat.blt j 46) 0x10a7282ce0070d830a3f41ca9003bc6f49141c3610ad82ab50c207db01c78071a41c6f0a3a02a2c070d000ee0ec2c406ee818ab071b800e80a21c3ac3b430aff81b64072981d7206ee41c6d009a429460ea2421bc0e70a1078bdaa45c41cab062b018a907198297b0a394ae41b630028039850eb1829081c31bb0b2bc2cad0a0801ff47320a5d8bf01ca8072901c3b06edc1ae007fd818a500d9652041ae32756b62b2075fc1e796be062bc0181aa900506e98010297c0030a6bc00829bc003881dc3902fc1e46d01f27071fc416e3f019fdc1bb006ae4036e1c01081b3a07489e2f50b294296e061f41abc2ac2ab56307af02928003803888fc6c01e46c82101ab707c941c7d16c07bfc1ab107f8c28e9078941dff3772a9641c28060841c018a2077ac00bc0730bf0781b10e107c909cdce5bb81d660a3c8286207fb81c3b0709caa42970070a02aa775a942a041c607a5001c81d02e82fc1d42f81f22071e02b742713eb50da0293207fb01fe01fa00fdb8204806a008753405e882c979003b69d017b90c2cc388182007ac5d5370ac10a480006f1aa0b50b1f029650b1f9c841fef73a941a042c825390b32e10028fd0a28c1eb30798c1b72001a82c81b069c2c790a5882c7b6fe07f901fec3e307be89a4500ba75204f9d0cc60a6e53d082b808187006da8327e002c08c01fea0a4a01ef8 0x4008378f072a000c2a640030abb000cd541c6a00318b9c01030a3f00209fc28670070b0c801d6071e8020300dca800401c3e96dcfba8a040181cb800507dfc014cc401950708401940ac5740054c1c66004483fb65e010020a506ef400c40020f1070e001e0))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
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
