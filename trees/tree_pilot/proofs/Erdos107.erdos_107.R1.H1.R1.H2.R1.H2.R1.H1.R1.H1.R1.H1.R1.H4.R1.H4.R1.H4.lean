import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,false)],[(837,false)],[(292,false),(566,false)],[(292,false)],[(1110,false)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x403b72101001a803b6e1c1001a003b6e14100284032ea181001fc032ea081003cc032a6101001ec032e9d81001e4032e9d01002b0036e5941002a8036e58c101500a97610400f800d87630400f600d87610400f400c87610400f200b87630400f000b87610400ee00a87650400ec00a87630400ea00a87610400e80ba00987650400e60b80098763040000007f0403b6d5c101a00cba5604060032e950101600cba5204006900db9570400a800a98520400a900987570400a700987550400a500987530400a600c76540400a400b76540400a200a76540400a000a7650040000005f04032e9081001d402a61181001cc02a61081001d00261d141001c80261d0c1001f8021d91c1001d8029950c1001d002995041001c80259514100400db935040000008f04036e4cc1001c4021d8dc1001bc021d8cc101700965350405402594c4101500964350404c02590c41011008643304006000a54330407802550cc101c00854330406802150c4101800754330405801d50c410144401950d410123c01950cc10000000fc100a9822040000001f040261c9410000000bc1007652204010019509410000003bc1006542304000000bf040150c9c100000003c1008761304020025085410060064213040100190844100000037c1005421304018024c8541004006321504000000af04014c84c1 (cond (Nat.blt j 2) 0x1009c08ab994c8641009b88a2994c8641009b089a594c8641009a88dc8d1950c8641007985dbfb6e4241007905d3b6e58241008d3721d8241007805c3b6e4c241001c7b6a4c241005b3b6d8c241003e3b658c241008a87f261d8c24100896e950c2410088c8825950c241007bb594c8241006c0583b6e44241004fbb6d84241003abb6584241007f07ba61d84241004e3b6cc424100393b64c4241007a261cc4241004b6618c4241006f2594c4241007e661084241007de59084241007d479995084241007e86d194c84241002ec3fb72a01002e43fb72201002dc3b72a201004ec3f2ea2010020b0006b84e032ea6201002c03fb71e01002b83b729e01004c83f2e9e01002a83b721e01004b832ea1e01004b03f2e9a01002903fb71601002883b729601004983f2e9601001f83b7216010048832ea16010048032e9d601003f832e99601001d83fb71201001d03b729201003e03f2e9201003d832ea1201003d032e9d201003c832e99201003c032e95201005902a615201003b032ea0a01003a832e9ca01003a032e94a010039832e90a0101e00fedc40400a77003b72d0101a00edca60406003b729010028403b6e941002e803f2e901002e003f2e88100900fed950402403fae5410039c03f6e5410039403f6e4c10038c1cc03b6e541003841c403b6e4c1002fc036ea44100000013c1 0x100bf0ab3fb6e4a4100aabb6e14a41008dbb658ca4100bd8a9bfb6e46410069ffb6a464100698a8bb6ea464100a83fb6d8641008b3fb65864100bb09f3b6e58641007d372e58641005efb6a58641009dbb6e18641009d3b6dd8641009bc883b65d864100ccbb61d864100cc3721d864100cbbae1d864100cb0bfbe61d8641007dbfb64c64100ad899bb6e4c641006fb72e4c64100597b6a4c641007bbb65cc641008fbb6d8c641007abb658c641008d7e618c64100be8bb261d8c64100793b654c64100ba261d4c64100bc66150c64100bbcbb25950c641008bbb6d88641006ebb658864100bb0afa61d88641006dbb654864100aea61d4864100bbf7290864100bb4ada61d0864100baff990864100ba7b590864100b9fe590864100b97a590864100b8c7ce6190864100b877150864100afee950864100af6a150864100aee6150864100ae69d50864100ade5d50864100ad4a9bd950864100acca939950864100ac4a8b5950864100abca82d950864100ab49fa9950864100aac9f25950864100ac06fbb6cc864100ab85abb64c864100ab08ab6e4c864100aa82f2ea4c864100aa2e9cc864100a989a261cc864100a93f98c864100a8bb58c864100a83ad8c8641009fbe58c8641009f3a58c8641009e868e618c8641009e2a14c8641009da614c8641009d29d4c8641009c88b3d94c8641)) (cond (Nat.blt j 4) 0x13b4fedb9690402b63b2edba9690403b0fedb8690403aeedba8690403acfedb7690403aaedba7690403a5336fed97690400caa802ea5cc100e84fd0e93b6e5da4101193fb61da4101188e83b6e1da410118372a1da41010f90c0cabb661da41010f10b8fab6e61da4100fa0de3fb6e564100ddbb6ea164100f90dd3fb6e4e41009d7fb6a4e41009d0dc3b6ea4e4100dbbb6e98e4100bebfb658e4100ee8dabb6e58e4100b8b72e58e4100d9bb6dd8e4100d84bcbb65d8e4101093b61d8e410108b721d8e4101082ea1d8e4100ff8fc3e61d8e4100ff0fbba61d8e4100ea0ce3b6e54e4100b93b65d4e4100cd3b6e90e4100e88ccbb6e50e41008cfb6a50e4100cbbb6e10e4100a9b72e10e4100cabb6dd0e4100adbb65d0e4100eebe61d0e4100ec8c93b6d90e4100ec3b6990e4100eb8abbb6590e4100eb3b6190e4100ea8ef8ec261d90e4100ee4bebb6d50e4100edc9cb72d50e4100ed772950e4100ecca8bb6550e4100ec4d8b6e550e4100ebfb6150e4100eb772150e4100eafe6150e4100ea7a6150e4100e9fb5d50e4100e9771d50e4100e8ee9d50e4100e84dda61d50e4100dfcdf3f9950e4100df4debb5950e4100decde36d950e4100de4ddbe9950e4100ddcdd2e9950e4100dd4dcbe5950e4100dccdc3a5950e4100dc4dbb65950e4100dbcdb2e5950e4100db4da8aa661950e41 (cond (Nat.blt j 5) 0x405ac876b92b0405aa57c876932b04057a875932b040578879542a040576879632a040369574879432a0405a0876b91b0405a7a42b91b0405a5842b91b0405a3742b91b0405a1642b91b04057f542b91b0405a4732b91b0405a2632b91b0405a0532b91b04057e732b61b04056c876a91b040573742a91b040571542a91b04056f42a961a04056d42a861a04056b42a761a04056942a851a04056742a751a04056542a531a04052c875961b04052a873961b040533543961b040526872961b04053b842961b040539742961b040537542961b04053c832961b04053a732961b040538532961b0405264f8876931b0404f6874931b04043b864931b0404fa654931b0404f0872931b040435862931b040523842931b040521742931b0404ff642931b0404fd429631a0404fb542861b0404f9428751a0404f7428731a0404f5428631a0404f3428531a0404e5543761b0404ef542761b0404f4532761b040125527641a0404e9427631a0404e7427531a0404e54b6542631b0404ea4a4532631b0404e14b2542621b0404b3543960b0404a6872960b0404e2321960b0403e9864930b0404a8654930b0403e5861930b0404b3421930b0403e1863910b040478879310a0404ad421760b0400e5217640a04047a542630b0404a7421630b040476542610b040464532610b0404a1421530b040424 0x721f6dac1015e32e365ac1015db2df65ac101af321f65ac1018cdaea1f2e9a8101ae2a1ee5ac1017d3b6fd96c101a9a61fd96c1017c36eb996c1018f97bb6e7996c1017b36e3996c1017ab6df996c1015db65f996c1019ea61f996c1017936fa59681014f32e3656c1014eb2df656c1014e32e7596c1009854db2f661681008ff2b661681008f6eb661681014c32f65d681014bb2f61d68100c971f61968100c8e9f619681008aea2e5d68100bfe9ee19681014e365f992c1008b717661281008b696e612810088696e5d28100a9e96dd9281007ee16a5d281014b365ba4ec1018ef553a4ec1017a95eb6e798ec10149b65f98ec10149365798ec1018cf55398ec1018c715364ec1018be95364ec1018b615364ec1018af15358ec1007bf13660e810189d536dce8101895536d8e810188d53698e81018921dae4ec1017ba192e4ec1017f6952e4ec1017ee152e4ec1017e5d52e4ec1017dd7d1952e4ec1017d6952d8ec1006ed7cd52e60e81017c552e58e81017bd52e18e81017c21daa4ec1017ae152a4ec1017a5d52a4ec10179d791952a4ec101795d5298ec1016d578d52a60e81005f616a5ce81005ee12a5ce81005e56f552a5ce81016ed52a1ce81016e552a58e81016dd52a18e81016d5529d8e81016a21d658ec10169a1d258ec1016be15258ec1016b5d5258ec1005c717660a81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x6a2e5528126d013b0ad018519805ec6385b15b3087542805cf473419493387390fca528043f29520117613012e46e27e27c0a874280696e10a81dc8743904e94a740336316c002a1d5011210b91e1367016a0ee0029509010f32003b294c162d5a800ea854043f2a16016403b2a1c132b1b93570af0690fc875804fd140a400ecb81058f4032c3aa3f80fcb988055fd7f0c75e706069065cad964a072a365ac16b80a7642805388fb89b802a19501066410f4efc5944501f58e4062d57a5f760ea8747c00a542605632160184f85a1444632a50643bdcad875a042a1d4a012c05245765f350e9955d96d3ca8d65b04bf43843fb292011aa1a8272b61d2814b10d31ab275cad975a0509805733b5d87e65b04c62e00fcb84040372e0410034370a85428049e003273714355270b964280616e592812b30fdb8580429484201625527631a04ca804f35655e20feca8804bb03fb296013730feca78055902a1d520120ea729f596c1c87d65b04029d5181243f21d2010a74328052889a05c32b659681425017b54e803b659410fed6580729f65ac14776720a7542804053edbafe9b040638edbf98b040636dbae98b0406a4db9fe6b04062fd97fe6b040630edbf96b0406f0b87f96b04067c62cdb9ed6b04062adbae96b040628db8e96b040626db7e96b0406e6d87e96b0406e4b87e96b0406e2 (cond (Nat.blt j 8) 0x43f69d601a7b954a041d0bad2f406300bc63f63b0fb07000754220431d50a0106d0e31a80da74280468498d0d4fa41c01c41c82c44d41cc1d01d47dd78c03b807547073f0ae63b6b362c62e6630feda78043fb6a201680361d5414401d509010f33dca7b542a050d50cc032e554100fcb5405ccaa1f6d6c100db850042e550a010fc54280541657a81b5ca8db5b042c8fd15a82d69ee50a81a7b932a050d96d12f83f214a0133b852931b041d484201017e82ec38518803a55a7241881ed7fda817e5fa1ee54fd4ed4e54dcc953e61f659681a87b65b043804fc2a114e1293fdad4b229ca8d64b043f6e12010b60a843280612e54e8184b963a0482b247e015fda43572462c63a6785f10fed87804036a1c410fca87804d7bd7ae53452e52c5202fa4ee0b70614f60b44b8220203f29ca010aeca7d64b0429d4ca010b056d1ff0790fd8748043f290e015292e14e8112200dccbdd4b59b98893e5a0ad4e106952712f7b65f600a7524069ee54a81a7b962a042953891c06a7d954a049f405f16690ad0754208044ec4dc03b619413e842806c0a10750fca748047d4dee9ee59681a7b964a04036594c10600e40a86428043f2e1601642930b0468d5bc05f363f5b810920f0fd8758041801b003f6e10120973f3ae17e1362d1d8a9003615d6ed7c18f13d539c3f48101d4cf43943f2a1201460 0x418e1ea5968142e0038d0c43b05079cafdb5a04fb1390329c82010b100b890a9d78a983818b832a1ca012f901ed90d10d91c0025d8cc177d06180bacb9c02a5d48100a97540402e5d5010cb975805bc02a550a01cb9fe6b0418344f34a1252f4af5ed10a432d50a014d44b827ca5b874a0488c3f6d4a0157243000a85420402e5488137c1612be00985220616e50a8101bd832950a011ba1f030ae87f04e406ac6317a56a35e11bb00ba9530419c9296d002a551810a94328051d0f194a8025d84c13393a10ed13f0b875480509909032a10a010a933300b98400406290600fdba58056b0a0fdba8804ea56ec3f6d96015703a45661a800b9626044ddd52e4ac13780e50fdb75804032951015264a92dd8e810188170fdba48056bc6a4df56c56dd86716737a67a44b51331b11af5a740b1362a1ee596810fdb87805cb46a448032e1520100b8542072ffa62810fdb548046b7fa58c64127ea4b963a043dc7017d92b0029d510112c4f142327927b07d0c8742804c98bfa92e54e81cad974a043290ca0100f9070fdba78055fd69c1a1c9c32dd520117c0fdb7480402e5d0810a1113a0329d0a012f5015e93805c8af1ab405791735a107e2d394bd403e66e36e166f6696600bc00fdba60529c3f6996010a176b47c3403b6994147f17fa87b95b041a43f6a1e0100eda8504557a703f69d201)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x15ff0feba48046a4b863a05ab4006090900be445ed3ff014d86c5aa18e029d8ca0175b964a057e13a90d870a701adc4e03fae1201cadb84a05784394eb42fde88022a226cafeb8a072b6dd681177014b5c8dcb828419cd062c159d58cc06181d91d98a0aa0ab2330ca8758045e86b06dc417c0a54208041f89b46a80329d5813361b41e61ea061c15c86948885a1ef9ad86e4ba805292a330b9ca854956fc8a468cfc4fbc59469032dd0a013e41e84fa4240fca758042a42a1486016c02e1d401577011d9fe002ea19016c7a499d395da8ca4053a2f40b84ae01c811ddb381d5bddc89d1680f01e21370ea060a03f8182e3549c24ad64bd5a73a01bfcd322061cd39018774eac7dba6a041f02d41f558caf5ad696e5928113726e0bf06199aa96d15984f0ef07c81d5042010a5004310005b803444985903d294acc6c142f0f70048dc87b942a061ed90a8142c4f00f4cafdb6a04e0ca65280406f467900ba963041838060d819dce402a5918100a9656041a5b4bc4fc4fa2c2cca0a812b26200d9655054e47941e44ca8d95b043e523e1ed50a814f1014f05f4032a1501178cafdb8a04598ab03d82a194a016775a10e33ff652931b0439801af46f4fb17401bc419851ba53001dc90f54d5b0a46bd7a700eb965059b94c91e06d949949090a97548044b0699fb0388bc45c058459c66036ee 0x41865115b47017b08c819350a67bf4b00763108049887edddc3148420187b964a051bc3ee1d601c5d872a0403f6e1c1fd874390407a000a7543043f32b69d6811f85e27a0233307d8b2ae5642aa7f300dba820568d99dce45d08d151d8c6814e600eda75060a9506812345b80c82108048d3235d4a8101de5bcc0258c8c15f42786e02a20fed85804cb40321d5010c8542804077b7200a9108d48ddecddc9edd6d88f4329d52016b76af47d23b12263b169ee58e813a2060b0698884a73a4be68565b8805794ef6fd2322347e076f7717b4061ac183d70c0b523a22f06281ad5abdab51eda948c4a9cab58f4194029d8d01283fc3fae1e017018291fe0dfa1e3f375ce5ba4dfc68d2ed70a732080556be01be5ba446e7d8e965a049a32b6152816c49c06f637c1201f612601bd40258c5413e837a7e11f40fe124017bc3f8f9df8005bc0619818621ea764097b94803991983847e4ac0de8056d6f15bb5a7062c4186100a8646045bc79dd8963440608036e196010db8758041838615016dc183b5a31e9060f4795cfc351aec2dd8ca0162c52246a1e70bb01eb9cf5e8a96e58e8108aa06acdc87c406e90b80ca5328050f001d4c8417255ef6ab4a7c4d873a04310c8201015816b9b9018340ca865804329d92017a51c3ae1d601cadb87a05fb88c08d06ec2fc2bc3c19e10faeba59681) (cond (Nat.blt j 12) 0x402a150c10085422046a418f1a8b964a05b90fcaa16e4ec1a84b93b071f6d9681084310805889fdbfa4c424115fe48610c281a8b642a0432a0860100182616722e728531a072bfb56810c7210804e8b1f550a8101ff8c3f4060e4196a0f47f60608418ff061bc18672c5ac180eb018f421a0c2407a419a33f2441837015a4b84bc50846b007a25742c2a5cca011e71b7da7e96b05ae9631090573e5731960b05e8807f7061a053ed060c9fbdfc5fe80258c4811dc5a62fa272206a4784197b632874a93b043b0077a7f4060f4186500da93304fa4182e064fc01d0c8017ea7f506390fe02a1cca017bd7bb52a631a04e5a0431f6e96811ab1ba065d0f8e9d2e4ec10609c05ef7a37e50e426914193c4f100a87520418257fb0dba14b824b66a42cea02c42c818a05a826d6058465ceb1f6c183d7b67b428c017b5e8401d9088152c0a863180419384ed7e17f8064c7176592812a600c542405213c6960eca5d964a05ec018370feda58054aa1868152a731a04467b7aba76b93b0729f64ec10a6011e94aa4c681427610a05db93c807be3ed5710ec0097545057e1fad6e99f9dc003658d410b96418049a5d6a5928185a964a053e8197d7f17ef6aa1f42e01ed0a7210804811acd1fd9bddfcdcc607d0c5420804186ac5d874a055c402362630a74208047fd098c428119de81e11d1d4a4c6c1 0x1061d55acdad8ddcec4f72b6e1681320ca8d93b0402e191411f74a82e046200b86350618ee46c1063c4306895af04e61d2e4ec143b2eb57f009a0194ad89f03b54aa0c681831b90b0406eb06298372a1e0113e06000ca872045c019b70628819a46b54cac556f162343f1819ec6e1367ba8f96b07236d9681cadb65a043f07ac19f743606dedfba5a047c44150b538c05be5fe6ec5cf067d52881ac7c047e64e2edf965a04d843b550a0142a01b844d57eea1ae4ec15646e2a86b92b05b9dfdc0218c8010ca832806a0ee46c1428310a058c6e42c1f9631090436d8ca0133601e95df5dd4ddc32a1520125ba13e13d0ab078806b5061a06a528d8c4b76113c6a130187012951aac19f50668d6d49c032a1c20127c22f076199b1091ff10b019ae7f27a86fc7a4842930b054955f402d8c8c11be060a11f8b5f62600635c5a9980329482014994a4c2c116d2056a00068d1e44d4186226a061a86d05d5f4931bb0daaea2e596817e86e05f23285684ea47a7aa3e23e80607d5b0a01ab46c85cd0446e49a0186812131a8cdcafed6a059f04cd9e089c183f1a047a6280ca874805cdc01d50981067a8b7f4201a244fc0c8e1b173c7d652a04011f9a0864c2c156d52a2e50a8100ca8b932a04f4406a3060f83dc02ea19416781a700ca654048f0183412866d1fcc7d965a059eb2bfa5a816fd7e9165)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10ed742804756374db63a06936d8e810a7430804aa29f215281cadb64a0418f5017cc1aa51c32d8ca012029431405f106a8c294183f105853b91b046017bc1aa17693b90a3060f5094c428100653210614ed86c10a85328040061b19c12b18c01b018f13c2a10820100843200436a10a012034a53700a6a8db65a05ca8ec007316fd2ab0a8067b19adce418690b854280536f24ee06394e999c8cf1d1780db83280436e14a0123347c47e4e42fc064bdf863b90b057fcaec180ae9b77301998cb0da51f840eb5428048a003ae1501424065b98d8066332936647b3c1a2a322068f988dcc418614a54a76271726ca3251d6e43a48241c01c41c8e9c0622662730061813f02b133c18e9062f419bb4781b02cc84e068f41a295ac08fe88952912998985c5a24c9060e81c806f0700713a6002adcbd3ed23818bc28d5ab068a198418e8066e91dc18f6067b93e4cdc3b0029d49811ae63c2ad060f926e84e406298df04805be1cae46c1008742004500763220438e1cee46c1427310a041a01a41a8dfc0728060893f8df8e811a3b7ee16817800649419b96ea6e0371374a7cb85a040372e0c100bd03068c00062ad7d06e501019b53ee2f31ff068bd2b98f0c992c0200236f66b6a176d5a92f501be18c9c80580584929190bd16a006f707b6ff4eb00b8545058b09f58c0182e30026151c16b74b3 (cond (Nat.blt j 15) 0x106298e8de90369d52013240669018bd1f5a7b863a04b00dba420419b85e90feda4805788182e16b372fe9610905aa48947c089018ad001963063a01878067e0facb5ba066ad99818280076316041aff064969dae46c1a73b91b05f9da8c8b4c062d445e3060a4db5a948847b088018a90019f40669d9881824064d8197b3f63e0638547632a04e901afb062cc7edf9696e18e810038419667b36a5076061e43f833f30075423058d018367ee57a610800064e819b07a9062fc186d4637b100ba913056c16898f018766a2063801a632e146406198ff970ad1f06566140b9069d818340eda548041960495ed795edc92069419c193c3b344fd5d2a18e810a8632804329082010743208056856bc700b8613059e1ec07c6976d8e810018b60669cc064e4186ec8d965a0418634397a7579679062dc010c8081672861b90b0430635847d8cae42c10018b15373e86c19303a71569cb84197e2bb0018b006098183e4347a2574061a03064be9f2e12813e653559d553500062b8e932b6d52815a32bd31500197d062b0183a43077e570061919c0abd0c8fb01ec032e1c81064bb236d52810db874805ffc1a2e060c436a15201edaf98b0436e1520106ae15a018a80668cc95c00a84220436e10a010ec8428058f43b690a01843b90b04c8bfa58c241c8e965a04f00dcb6304cb8f965a07b7ee1e81 0x1c4db73a04c9d44281274001937068a018216b5077066a419b43b61371c4989a44c834690cb875805aa97c00066c019352be6b3063b5facce02b49d818ab36b0d83b1f6e128117f3b5061c0007874a963a050a0186e0019ac064c41d188c19f40710668c4c418e342f06384a8419ae3b0069852f41b81ab67e74e36c18b9dbfe98a041ae80629900c2e9d0a014661f779bb4196d0019a90639019e37818b6071620067c57c81b60062b9ab018e633a366069a019f72a319d2e58e8107274a853a041868065c9d0648119072650c742080694ee46c10bb001929062fc19be641b3b062a5a9c18b9063841977301c4031d5101c7db54a071f619281285c76ff99681582e18ca01063a8928c6e4ed8610904193f72a861a058a85f4b001921062c52b4c981ab9068c59fc196f061271065f8e811ef6e3f9ac1060f16982e58ca014360c743280419818e432a336c7d854a0761398ec10679761798ec100a8722042e14ca016b9064d57fd8845d31f610a81001972063dc18a70689da5e950fe9bbca8019ba675062bc1969066b821d0ca0100a87420432e1d201066ccea47d4021d51c1067c8fcc7fcc091b4182f064bd5dc7d8dedacc8bc7e88b818b70018aa3a77a81f4068899c01832062a019a70659002ea1841117239ed863190729f61ac1001969063b8196027766c061f819fe3f11fa)) (cond (Nat.blt j 17) 0x419342f4067d81a214235ea0705300a407c0019a3064cd4b5000b95140419ba00951030438419f31a1064cd1fc193942006adc2b41a602772a58641061f0025840c15fd4204342a220406abc3fb6120100db842040068cc24ae4782b200197b5ffed8751905089ce8ad8a84ad4193e001aed06bac19790a5068e10fc1929523067ac5e4192b477068c0db5a6ed6e14ab068f99e57f429d442016f43f1710b04b32bfb62816a947aa7b953a04329cca01064e5e2b02b1001ae806b98197406e982d019264af063b819e61744723ab6f20649019e22e4067c41a2b0698cfcde065e018707a24b836855ba1af12981a396745f83c1aa4520477182810e91d01a336f03a4629ee14e813fe0a9069802a99b59bf69f996c1671369ce810da73280592ac00196f06c9d7d402610d41676843961b052901d0c42013f3a7b854a07f98c4241831960b051e81a32ca8e63b041b5caa0c6810701e200196606ae01aba41dd0186233a6ba4785ea1dab802e585c10a52b54a9065a418f5066cc19e23e40e000b8751053c840bc00db8720436e1ca0106be8f959a17e19a86f4192806b067001ab306ad419613356b5473661066d418f3475009861305aa01a2566c063c13a819b216043e067de1ee552814255ff6bbcadb74a0614e586c136d0f166f36b87b953a041a290c87328058d589e146582c1 (cond (Nat.blt j 18) 0x4dd802a19401069f53bdfd81a7106e903d12b83d81aa72793610709419363401d8c8012c5101927068b4cbd48d1ec1cc1c43e3176192812ab427630a046bdddc48419fd01cf89c80060fc1a3506ec818234340619cdc13a83c481f72a18e41273008754005fbc1a6a060e418fd5bb067bc9fd3adceddf5ffdfd568d388ea0ec0183f36043106ab0036e94812be2767f62a64322742a500fca5404ab0aa32bfa6281275232279001ba81237374b3063e40068b819ac2b8062b12dd2c8ead8f00066ec3ec1a2d068e01a64069c86ec1bfc065cc1969739064f418fb068067cd2063dcba12c53cc899d00c754605de02c019300e611cb83e019aa318e8bd83295020147e547320a04197c0622f30638007a9066ddf941a7646c06a981a29063cd3bd39cb9191b74ad0a86108041a33221063d81a6d36e4e800a754004adc1b380649cee0ad81a784f1caeb87a0431d4820106ac8befae3d96c1feb86190614a442c13b9066818ca442c100b8522043b5588ba8294c820100b532507136d4e810019aa3e1067e06a83a819fe0cbe81a27429201b62064818c03ad384ed8f884069ccfc82c4fa59802062993b9ac1ac819702250af0b3001afb066a46a43a419fd00dca8104efc662e4bf063f83a4ed0f80036e9c813ef3e6069c01bb9064e53881921c87d64b04321d520106ca8192d06cf402618cc1 0x41a7d22b06fe8186b47c062bcee14c81ab4681c71541c2a06384ae82a1d460152606af4500ba93304894ad8da4029d090143e2f006cd959074ff3705232f1068e0fddf91988bb022f52bc2f862e764069a8006bc8a90b8c1a69001a26062881ab9069e13f0197c0076426041bbd06fd01865476062a4ec94b0183306ab81bb93f8061ac1a2d064dc0258c0c173a7640075411046e4bed87439053f4fc454bc7be2b53a12b60c54108041aec2ee841930b054aa1068100187a4f54b653a7367a8061e1dd837b67ae0ca7218051c40076210804ba1ce717618a81001875069acbdc28e1765928136e4b25344ef0019f7063844dc1a691f74ed3a9741a7406eacfa8183d4625344a91d0f11c01ba226206ee418bb569101b2747a0a120036a1c0147c63200dba70051a419fd0649de94ea11b40069c56e8a98d90186ed86e93b052ad2b4af1cdc19fb267633149940281968604c81a641f206f841832463061d8dfd3e4d881a6f069dc9064918c98b8806ddc18a8064e14bc2dd50a014365a923c2635b7c7db85a04d941bb2062d36ffa5a8106bfd4fc48018696370b8642805d2e18e815b91ad068e42881ab606d8c1a352615e92693a127912c72a531a0499c000963130418fc064a8206581012a068f07a92b49e4f06fa41a7d3322775264200018b3061944a41a3b1e93c1bb8060a50e8186d))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x419661b71f3768065b96c0dda9f6596810eda7480403b69d017611f700206ef80069bc9bca1081c1c6a0843208041aa400a8544055ac01c1af106d841af706af83b6a1e0106fa0186f060bdaada9402a151812a7223064b16c8006db84269dca8439041c65070f47f002a1910156553d06485684006998183806ee89993946981aef06b8c1ab80ac341c33426245c94b01b254aa7e0063e802a5d58100a8756050a55ac18e86ec00d9650057fd8855f90a90c9a9daa5afc1b7f0699c193f065f4025d80c17646a47f806cb4222c1f832776a63203b58c42410f866cca8d63b04bcc8f4cb00068f81b63070bc021d0dc16e3070f8580021d4d01c7d964a041be05756e3063d55894e400a0071bc5e81aac06adc1ae323a06dc01c29061a372a58e41061e52a818bd3e656007106fcc1bf1066bcf062c419752f90699cbe9589fd41c7806694c2cc881a7b76f7790c6d41c303b806c98187d06c90b954a9d068147d4ee2fa06bac006cf018af5615602f8063f403b658c13a606aa01ab34255f422d063921524c6c14ac06d9449829504201062f003fa59410064103071f614a81066a41a6d2ac5ff72a961a054c41af92ee4e556d01384bdcbc53941ae20019ea2fc53706691298bec01d4c9016bf75a962a041c2d36c06afc1b3a4e24bb2cbd0bc0bf0bd5da01a6e001aa60629c18c19a107116b (cond (Nat.blt j 21) 0x40070ec18b9062ad0dd8ac18f54a7064ddb9c19ff1821cc4201061805f40070e41ae5062dc1ce6065f59bd2959294d9889fa5dbcce1abf2365d681531760b041baa064cc2a5d0a016b6060f018784b10ea5428042885e329758ec100eda57060a94c6816e23b8c8d542a040060e9fa116be067f85cc214c4201001cbd06cd41c2e06c062b01aba070ec18b4071c1c6c1b2a06ad81ab406ab13c41a602ee06dbd9901ba14b43b04ab06eeda06dc41b2e5232402ea5841066e57f52b5f95fac1a7f060b61ea5528184a953a051bc788b66774a953a07236e92812cc4e37bf743961b04eb20a90c68134eb4c001cb5064062901ab2513a4183206ab01ab006c89346b5c021d4d811bc3019bb62f629c8dba7a041824067b0e067aa9d2d8ec146739eee0aa5868163e0c8432804e9f23655281c8d974a072369d281d9fe65a05ecce841a6fc8d742a075d398ec101706a98321d4e0116b069edfec1b3806b8fb69d86410699818641343e0001aa30608c19bf06afe12a58e8106189500196b072901afc4c1aa1481a79069fc0194c8c10054320041ce7061e41bb10cb8658041be8065c01862061a9888785d89da109ddb07c90ddfc92b8361d520100875460436dd5201a4db53a041bbc1a5752b91b05d36d4e8117fb69da410da7528054ac1b357661651fc0698bb5fe5ac1001aef1418383fd 0x40072a81bb006ec43a019284bf063e81bb300dca7104036a5dc14a4678067b1af94941ba806589ef01a30060f14a1a801b38071c0036a5941074c214e582c11f6843960b04e069afb698c641281d71060f018a40794e8432752961b0467581e67310c21d4c201062a8c53b001ba84b6063c41ba1064ec18f37b1a75b63b04321d4a0107c001af20eb1922bb74a632a0421d082010109d5c8da75a0439dde01d4c42015e87a9001c780b64e4075a818a2061f9ee90915d418419a87ae5e7c87d95b055814c0321c860100c8724041be87a7217430a04fe81d27829631a040071c81b79063c129c18e246e662066d81b72071fc192c7a64be072d019fa060999a81b22070e818e40651ad5a6073fce08187c061e0ff98edd7a8065b9b0018ef071f8785dcc1cfeeda74390419b41ab7a4068daa16d8ec106f88710f73d0c215082016374e97a45fb065a81a3264b900071b418eb4ed061b4aa92c443e1064ec1bc182300fe0032151012a80c84208040073c8de02d86b321358ec1c85d63b0769f98ec124fc8b06d80fb000a3071941b6c615e41cf200a8751051e418b4460634066a19e82e54ca0106d8c1ca5067adfdc1af30ae63b063f418b5071c018e90c8532805ec8dba5a0497651ca777753961b05d4e582c15ae3ed4418ad061a4bfd036e0ac06ec803210901ca7d63b04f8e0a9cc681)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x698ee46c1081b3f3a51ad33d1ff2af03b6be5ac10fd7a500ed75404de40068e41bea120121065a41ca10f2072e41c6620197d6f14655b806dc41a61065cc193b065ecac859daac183d7b97bb101d6e7bd0638c1c2200ca754041d4fed4f5691ea018e81af00eda5404dd9df418331f92a933737f37e6b577f003f43f81c3d0718c197a6ee4625b5065e1aa019707ac46e0d1b18bd4941a2e6b42ef37087cb65a041bee001be50fc0718419786ec4605b3068f0ab4197606db01b22063a0183c5236a20f82ae0ef4528c3e5d4ea46c1060e4188be8decde9ac4acc0068c83e81c3f073a41c7a0eb072c81d3587a963a0548032e1ce0135d6a58e810da88de50ed6b81929064c5d6e58e810ea001c3a7ed72d4395ac068d419330649dff5c95ea418b752a001bbd0f40738c193c071d01cf84eb065c019266ae7ea4b2067f159da9819fa6ee116ac036ea001a87d65b04dd1ca988dfa8006ee81bb90a64e80648d2bda8c19f76e907106ecc1ce0065b5f9c1cf5068ec18676ab06d8c1c7b06494188c281c81bc1f1fa4025d4dc1061b82062f1b5af063880070071069dddfc3008753305143b0ad003b419f36e506d067d421d4ca0157766e07084880183c0d6ad5f94a61e950a81062f4183d5666197bf690cc7b830fa07c07a001bb30ea067c1b894a4186407d0a1063565322062d14c6582c1 0x55881aa4005d5a87a642a060a99068100c8524042fd2e885d50281005c01b76064f15dc1afa23a73c001bbd16e16f101b75064ec1b63064c41b6906d9ce06bf41ae3062ac4e81c702fbdca9109041ab022e071cc1c304f80f926c0c85408041b7d224001c35068d81a70076b41a220640718c1c37070b94a81cbb1c03f658c17374b80af4b907799ec4182547c1b106de41aef067841be3075f41869063ec7c018fd5e63c31d90a01063b9b5365c1bf83df068ba992cc6c1077c81967076410804025040c11bb06fb50001c2f794901cb70c1c28069a81da7067f019e2101a76069c85071a5c092d0c801a2c4760719d4b529c3a14cc0070b81c2d068bd48c1cb600fba910403ea59c1069bc1c66069cc32a596010a96528041c23070e1e9dfec1a3947200da935041b6e5f2a76cec1dca9309041a2406ca0183c063b9ca81d9082015b80a106384e2a16990a81441a20064e86c3b68c424106fa614a8c6c1475a62b31b045001c212e9852a91b051ca98ae46c1c5da62a0402032148601527410a0418f8641930b040526310a050a4c42810c852080616a50a81001ab51b02e5dca9319051e1f900069844a44a01971072a41a2d262075d83e81ce1069a41a63065ec19630668c197d12106095ed5eb5acdf9df8df94036dd481070ac36150a0107c070a00361d581421072d96e818ee) (cond (Nat.blt j 25) 0x146e4a0218630a044a93d418b4006e41c271b8076f45b83982e4e077e01df41a60a963080616a58e810628e1ea5928100a9654056f04d81ce632e0a95328043a4bc42f82071d819e61ac5394f753b001c211b2067cd4805d41dee36d17806cac6ad3e55c41d221419755b9c8d754a041a62ed753190421751654e7101929070ec006eb819bc101c3a173163176001d22077a8da5cdd3f01b270708c1ce06e05ec0629c196f6fe4707630063101044e01c380019b90649c1c37001ae4071d46b01ced077a41a28068e9df01ce179400c8654041d3f48a719a9af1aad8f41a7d5b20f7626070b41b6106af41abb241c76569201caec8da65a076ebe5ac1069b4412b1ef060dc183147d3fb0bf5e62ac2290f60f7070fc3e13c44ea0aa4c681ca5e93b051a401a6076d81bfc06c99ab819a0064b8215042010754930f20f3553b4006ac81862067e95c00067d5ce418313f5001aba1a1073ec1c640ed8658041bf1067cc1ae3179074ccc8c40b6008754405ac41defa75b93b04294196b072b018bd0e637e3ff3fe735179374373005f81c60067c0182c071bddb01aac5a587ca65a042841aad00dca65040372d841731001834069c819ee070f00179067d5da41cae075a01c7629aa98b139c0321d541075bc18324a906bf019ee06fc0192a1b2854930b0559419c3067ac1a3b0718b1f699681 0x10040d5076a85b61b040101b01cbe0041ce328510a040089069840081ca05bc0027818ad002064066b00081bd2ac00d006ca8b953a0400818019ac002505800086786b401019819e70042dd751960b0400d006417a002063060f400644d29d88819ba080061063060657604489660536063ac18e5428610a053cc197e072a92811faa0ed86c10047419ba0062818270076c19b60071fd6ea1ed8ec10091c18390080699832e61201008587e1b88020d06dfc0201afe008073b001c1cf9007401969006076c8c8401c1afb0072419b80097a90080688001c1b37006070f80141d750051c021d08810061e8069c001479dedc01479802a1d141003118a00081cee003100087841a29007801ca4072801d62067c9ec001bf075fc1a271c1cbe4620ca85280478deb81e27062801d68068e819f0009843106a12d8ec12a7072cc1a7006d901c36065c14a18c681)))))

theorem ok : empty (outer blk 26 700 27 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 700 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292, v566]
      cases h 1 2 4 <;> cases h 2 3 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
