import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,false),(2221,false)],[(3294,false)],[(2219,true)],[(1435,true)],[(292,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1098731804013309643180401310b543180400f1098721804007d09862180400bc0b9521804012a0da42180401280ba42180401260b94218040083b401230ae0984218040083b001200b308742180400fe09642180400fc0c542180400fa0b542180400f809542180400660b709876080400a40db95080400a20cb95080400a00b954080400af09873080400ad09872080400ab09871080400e80b421080400e609421080400e4054210804007c00fedc504007a00fedc104007800edcb504007600edca504007400edca304007200edc950400bd00cba9004074032ea08100000003c107200987640402c032e940101d00fb9540406c036e548101900cb9520405c032e54010150ac00ba9560404c02e6140101100b975004006000987540403402e5940100400ba84604000000bf0402ea11010095c0261d101007540261d08100000033c100b9544040000008f04021d5141001d001d9504100400edc3504000000af0403b70cc1001b401950dc1001ac01950d4100000007c1009872404006600654250406402d0c90101700a4322040540210c9010130074324040440150c90100f0054320040400190848100e0064210040300150848100f00732150403401cc84c100b007321104024400432130401c000037c100432110401000c841410000001fc10032103040000005f04000013c1 0x7a0c84241009b2a0c84241009abdcc84241009a39cc842410099b5cc84241009931cc842410098a9cc84241009802f9d8c84241008f82a1d4c842410078036ea1a01006f832ea1a010068c32e1da01006b43fae9601006ac372e9601006f43fae5601006ec3f6e5601006e43b6e5601006dc3f2e5601006d43b2e5601006cc372e5601001ac3fae1601001a43f6e16010019c372e160100198372dd601008802ea59601006802ea1960100306000b76550401631b4098765804017a0fba8480401780dba8480401760cba84804017e0dc874804017c0eb874804017a0db87480401780cb874804017616c0ba87480401741a20d987480401721a00c9874804017017e0b9874804016e17c0a987480401620ba86480400c4d40244d80284dc0281ec01d505c10080b20075437040182c401d509c100413b0097545040084f800858000fa16b09876480401380fb95480401360eb95480401340db95480401320cb95480401a70ba95480400ee13f098763804012c0fb953804012a0cb95380401210ba86280400e613709876280401240fb95280401220db95280401200cb95280400bd09865280401730ba93280400f30ba832804012909873280400b509863280400e00ba53280400f20b9532804013d09643280400ae0ff09876180400ec0eb95180400ed0fb09874180400e80b954180400f7) (cond (Nat.blt j 3) 0x403a51abca76549040335fedca39040333edcba39040331fedc73904032fedca73904032dedc87390401affea87390401adeda87390401abfca87390401a9eca8739040323edca4390401a5fea87290401a3eda87290402fdedca42904023f2fbedc842904023dfea842904023beda8429040363169f765429040361167e76542904033f165d76542904033d163c76542904033b161a7654290402ebfedca1904016deda87190402e7edc7319040169ea87219040167da8721904032c2e1edc321904032afe73219040328ed73219040326fc73219040324ec73219040322fa73219040320ea732190402feca732190402fc135a8732190402faca632190402f8a8632190402f6a9532190402f40fd76532190402a7fedca090402a5edcba090402a3fedc7090402a1edca70904027fedc8709040121fea87090400ffeda87090400fdfca87090400fbeca87090401e6fec7609040273fedc309040271edca30904026fedc73090400f1fa873090400efea873090400edda873090400ebca873090400b97653209040263edc71090400e5a8731090400e3a87210904012ea7621090400af76521090402a4fe321090402a2ed321090402a0fc3210904027eec3210904027ceb3210904027acb32109040278fa32109040276ea32109040274ca32109040272ba32109040270a93210904026e 0x1011af7179cec100eb32139cec100eaaa139cec100ba6a1f70ec100addd9770ec100e92a1370ec100e8ae135cec100b86a1f2cec100afea1f28ec100ab5d9728ec100bd1d9328ec100ae6a1f1cec100ddaa131cec1011fd9531cec1011f59529cec1010d15261ce81011e59521cec100db6a139cac100aaea1f8cac1009e5d978cac100d9f2138cac100d96a138cac100d9b1d38cac100a86a1f4cac100cfe1368ca81009f6a1f0cac1009add970cac100ce6a130cac100cde1329ca8100cd61328ca81010ca9310ca81010ed9529cac1008fdd968cac100a99d928cac1009ae1e9cca8100ca6129cca810109899e1e90ca8100fa19261ca8100f995261ca81010ad9521cac1010a48bd951ccac1010918cb286c10108a8cb1c6c1010818cb1c6c100ffa0ca9c6c100ff18ca9c6c100ed98a61c68100ed0fe0ca61c68100fe47fd951c86c100fd0c87282c100fc8c871c2c100fc0c86e82c100fb8c869c2c100ea08661c28100fa8c861c2c1009b9885cc2c1008c9485cc2c100f9c7b5951c42c1007ad95c8428100f8d518c828100f8551884281007e4dc7fb726241007e7fb6e6241007dcdb7b72e624100daffb729e4100da7b72e9e4100d9ffb721e41007a7fb2a1e410079cd8fb72a1e4100ebfaa19524100eb46cff9d9524100eac6c7b1d9524100ea46bfe9d9524100e9c6b7a9d95241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100ead282a1b4cac1a86c73b052d8cbc88401a813c2bc017a15ef73aea68101087727fa2c1015dfb73ea2c100fefb67ea2c100fef727ea2c100feee7fb628100fe6e7fb228100fdee7f7228100fd6e7faa28100fcee7f6a281014dbb7eea281014d373eea28100fb76e7b22c100fa5587727ae2c1014ff72faa2c100f954f7727aa2c100f976e7aa2c100f8f2e7aa2c100f86e7b6a28100eef67b2a28100ef6e7b2a28101480edf67aea281013f8edf27aea28100edee772a281013e8ecf276ea281014a7b73e9ec100eafaa3e9ec100ea76a3b1ec10148f723a9ec101487b73ddac1013ff72b9dac1013f77279dac1013ef7239dac100daf67adda8100da727adda81013d773a9da81012a72fa1da810129f67a1da810129727a1da810128ee7a1da8101da9dc86a04047fb9c876a0404e7dc5ea4b0404beb5e874a04056a5b712c1012ead761d281014b4ccdd97292c100fa96c84b04036a5b1d2c10149e1971d2c1012c2d721d281012ba5721d2810128a5aea1281013fe1969d2c10032fd002478012992d13ed9661d28100cbea1ff8ec100cb6a1ff0ec10129fb73e8ec100ca6a1fe8ec10128fb73dcec100f92a13dcec100c8ea1fb0ec100f8f5d3b0ec1011ef72fa8ec1011e771fa8ec100badd97a8ec100ee2a13a8ec100b9dd97a0ec1011c772b9cec1011bf7239cec1011b771b9cec1 0x1ea86219040522b4c863a050b18ad5fc01502bd10ca4c86d72a128156b32c262da8e76b051b404a81705600fdcb58050fce0b33d75b54e64ba07720dc43ed4ca012fe13c078098b49807b8da8063457c0fb52180443fc4221a8b5ca73a06d728ca81376274014e402a108c12f8b96ca4b054f2d71cca8122e17a2e43e8b9ca76a048a4047c4d454ae83f69da0118036a61410a60fda8480494ac1f91bbca95429055bcee8fd369fb0ec1227011b94c0d40f38b0fdca3804c84bccbacb843941855988f50fd3a0ab4cc6ebf70e814e306600c743504e944b48c53e82e8c82015e83a24eb0604ad0fda9580489f6a79cec15673e80119c4d55b83fb6a2010feda98043f7292010fdca58043f729e010fdca88043f72a60100ca871041816a43faa12014f91ec4803710d410fdc32806a5b70ec11730f54e84b65204ea5f85b92f532f4bca95dc3b051f47e14e4029508013e13a33b93bd4b6a5c632a042e58ca0100ec63506a1b9cec10fec738043fb1920143dec72109061931cac1b9ec86a04c00ec83504cb59320ca8122c00e5774e82e91b111d2af00dc87504ca89f03b148529d2ecce96a8c812b6a571cec146e1e952a2293ab204e400fa2e61ae5a32d5d13951e51943ee596010096522047983c86b949d3b43f71da0136d150c61930cac10fdc86804c8c9d488d2829320ca813a4132) (cond (Nat.blt j 7) 0x14ccf803a9ccc123517f4f544ccc9013f87b8900fecb60403f72c8132c63653d401ac4f04e03f803aa1cc100feb850403fae94100fe87504df0dd0da85b8cd93b8ad95ccef85e0cb17de5ae9ce8147f2401e64ac4a86d7ecc9803b6e9c162f5e656853e5364b124025940810ed009653204f06216513300fdba50425f12f82b03aa007854d8c8451a1479110b96e73b045c03258ca01006f93b84b8b3321602fe5610e70cb9658057c803a1cdc100ea737051ad1950f5599590c3fdedba73904ba832e9da0133396ba32a0432588601167c9da76a048f8942a013954a92a51f449c03aa1d41db9e76b04c9c039d8d4136c1ec23ab9da76a057810ed0951854e94f002a1cc41edb873904ccf69ff8ec14bccbfda8a04047c3de3803fb298100fdca204866936a36836436227c0fec76804e94df48a48ac8958a93d12943f7196015750e8ea8f76b044fc4e43dc03fa9d41483f7252013733a594c632a0479001a32ed66a6645b257c215a94d05e52337283cd0cd0e43f7256011be95ca32a065729ce812aa3ac005fd5bd10fdcb48051b81a0c00fdca404b9c66645ac5760965218045c8b54cb05a8298342c087882f8017b2e5574298f178428ce3c056a17a4cca85a02914949880321ccc12f92f71ad0b93fb0a123b54063733226a3741f81fa57b4e34740b80ba12a101d10a168cacad3218a81 (cond (Nat.blt j 8) 0x1009d1ccd0d10c90b8d99c903b11c11a11e0bd0bd9895bd59dd79d78d6fc02550d8156f1796603a71b10feca98072a39dac11f11ff4da0dc9548065721ce8195ca83a0657298e812c3fb25201190e854640eddca710904d94d9e5320ca815f7c86e73b04a9c1dc0147c81d8023723f9ec194ca73a041cd0f723a9da810327a9da81c95e73b050e50bc38b72bf9ec101bf8cc50ecb854ecafd6c9bbd18d7c0fdcfe46bc5e42e6a3f9da81dcfea9a050aea579cec100deda956b03fb25601099a5be4cb0ae90d802391b73795bc1620680dc9658047d87b9d1a6c9ea86a0559544ed5e200e87330402e1ccc1792c46feb873907fadcc241206c9eb86a04d892c8eb17de1ae8ca81008c13996ec5f94f8dc16cc4e54886221968cac14b103fae9ce41eb7fa3b041d12b0bb8022b179293856d94e4dad6b84d01bd3f53c7ae1cc241b87ea3b04ce52ad7b8baee1b8cac1b9ea76a051efa9ff8ec14773faa281493008914d12f16c4d915f4188a865a73b056b832e196014b24b086ba73a06e1b9cec13644f2ebaf73b07fae9c2410cba32804c9c052c1002a1ccc15a64ab4a9261521150afaa3dcec13285a3014a4198db4fc4b5a400eb73704de90e91d372ffaac13274fd4b57d6f0a8cd8d1af72ff8ec1ba7fe3b061b2cca8113c0dc86580401f25224aa332598bc0372a50116112500fdca5046749 0x41b9081acc1b7f9c84241081c81991dd6dc1cc02ee2ec06e0b96218048fea5b0cac1c96e32b04dbc1e82ca572a128147200ba5b88afd1a5ec05b9be030650f7c87ea3b042e95a805f72e76e02bd0ed7ae16c6f6865c32b0462241ee11aad4d8fd86894b3b29cc2410feca880402e32211eb6bca86c32b042ec5c41a81b56a81b89885d80ec873090721b8cac13ef6a4019a42a43f9cca012a527700fec74043ad486011403b1ccc117501aad7b4ae43b0199ba15c5999ac81fd6a55a55bc039d0d4144707f201c061b422c2280fecb5804282d7219281c96e74b061929cec16670179c398181b8958d5ad980c00c9857043fb216010692f507853f6aa0775a124363a3bf4e1086ac9d534bf38f00ab8ac03101e41d002ad2af1dc6be56707557f0b6106a725b9cec1a96e73b041d81c403ce00ca833055d4ba6e7721a8100aa47e41cc1c8067a0bb55add4f8029d0d4106d57d53f63453bb86c73b045b14d9289d9d8dddb59b59fd5d9bc9830a889e83fb21a012e9103fb6d601b5dc84a052c4b84ec4d00a88a814c94d94e840db9658045ec7cea5b1cec12e63c4bd2d853ae629017d14ec3bae72a1a810ec566dbfecaa052cf2a39cec13aa625017c09edb9c031d8d416a95326277616615760db86580402a18d411a852495c832a04ad4294f1b5dbfec8a045f94fae771da811f50fb)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x14bb57b6654ad5bb469105c89b448835ad087d52dd02b94588403380b806c2b85d800efc1b4306b00cd0cd92901932e79dac15a9069a96e32b041a83e03f401660f962962b1803fb2d0100ecb730403b2e0c100feb7505900cb98f81d9ae45842edc9cc906d92b84d1fbd37f51b373d0f46243d68b71ff8ec12463c1981b969d6bd0f4fbc3fdbc84ec1b0886ca32a042d0c2ac0dca768057cf29ff8ec1dbfca8a0403280a4266388c0ef818c2d17c02cd8d02c32e1cc241b86c32b050d9bac03251ad0b27e629fb06a9cd188420a12c18006383243226204a4503b42c5fac6a5ccc3a97d0674197b2194a4157d5a54331828d7625b28ca810b1dcafe3b052a4a8406343202fe0686ab1330ad6f92f64a0403a5f9c695bedcbc3997c04c87ec3b04ea4181f295e41f50bc1f0207f4c9c5454eac2b839964a7016e81d428579929828802fd5ef6f62f31a57be096532805f8c685cac1e08e9d8825c55f8018acbec8e488d7857b448539d5d4d8c03b1cd41b87ec3b049bc5c58946ecdb42915f5784eec5a402f87b91ab7bf17d3ae4002f72f612a0a46f02ed0bd11ef9f69a885f1c99ee179dc18546757156b0c223573d1aa3c04763d65781240e8018a4bd4bd1a1280a27240bb0dcb65805eedbb5c5c03f9cd415673a1e7fec3a055b19f51c8037261410ba6ec5e15ed5ad2e506d37b4b21f8cac1 0x1078476628fec8739049bcbf4aec4c0bbcdff61f8cac100fb56f48c52ec03b066a0b5074069060ecfe81ac18a67e35ac5fc3b24a22ea7a9179072117a019c18c19803b5ccc149d9a575cc68100eb5af5dfc1c41986cc029d0c41060dcfd09df693b0ec17745a747d7a406d7be3ad2e5174317c59942c0fd419803b71c4108d7f232a13653437800194189985ef0c94c87fb290a41ecafc3b0403b28dc137445350018c81810d96328059962ba0b072e58c2414ffb2e824166f01df5ac0e81d94191c6418747b36801d8c0417a44b14711a53a13ad2247782b91680615df9d9a599c3fb656012faba7ec3b050218850fc36e9da01dbaec3b047905ad0d9ea86a0767a9da8116bea7fc3b044836ffaa28100dd8bc98c01ecfa803b28c0100eba330767b1da810d96308047b96ca3b065b2e8e8166017b57896cb32a051dc0141d44e65b1cca813290d9621804030cac03b1cdc113500da59e4d00fec3505db4183c0073205050e5d80916d7f23af23222977a3692a14791ec37562106c3b10fed76804dd803fb0dc100dcb9004ad86d2e5b5d2c132700fedb405091c847a98a179bb1ff0ec1b9ec76a04ed8033f36d0bf2672b127b0bcd87ec3b04ca8033d66d33c17012363362d06a0ea06091db1cd8788295ba058c02a1cd4107f29ea1e8029848c3fb296012af2f5ecb87390538869c03aa0d41) (cond (Nat.blt j 12) 0x126f146b4183662d4356f12bd3e510aa5addeb00062b1dd5ae066a400ca63505b6ef2dea9ad4029d8d410cbe0aeae7729a8153f00fe8ff087a76b25381e56b400a63220402a58dc167e00ca935065b29ce8153a37896dca3a0460607a0edfca9a054918a807253f56753fb6af0fa6794691fb4673fd18dd4cb4cacde57ede6fd1a14f9873ca0b05e52412801cc9ea1c8dc9cfcdab43e12f598418e0062f8d69ec13952e5ee82e1fb1fa8867767567300ca8350519803a90d410b900fa73505837054ed8d884fc0372140108fd4dccc9d7d45ed84f312364016b0fed85804ee5901bf1e85cacfb18e818b74be7e5189c418b97a94c02a1c8c14ad11c00fed34058f99811c11e8cf0ad459f69f8cac13b523960bc4c9406fe7273e8061d18d801d4844126c4a9062c92b418b47a400db9850400000fc16b5188d4a87fb69ce415263644785b063c42cb87dc3b0769ff0ec13386ecebfda8a05a9c07753e04fc1a962e062b5df470eb9658043cc2f94dccfd1cd6ad8dd09cf8ccd4bdfb6bf0ec11e5b68ca8101dc5bb0ef18a92f9ddced018a97790a10629e571cca8100762110529018242e333a0f15642613a81c8e98f18e8288fb803ea0d4132b1652e10ed10bc56fcefc3b6596014bc96dc32a040062852a1ebc18a37731332f23a2d87ea3b0403b4622061fd1e94c9299eb418a177152c6380b4 0x5b064d0f865931c6c11eb7407e277d063e51b49cdfe01c1c942a56a4373d2363ed5af32907636701f85df11b09c9fdc1bdf7244d93bc2351292c23ec5ae32807536601ded1a51adbe5bfdc8dfe1c945c0537b5b17e6767865c73b04784d907ac367496dc73a042c81d19f465777f201de11a0032a1cc147100c8703055b15d18861c2c17ee179ca8f73b042b81bc2b407732697ee6f36f70716fb7f06fd7f4063e14c54cdad47d1cfc182a2e43730b33e301189edddc818345493cec83fced09a1fb5bd0035d0d416f16f506406f6f97ee6fb16624a4f30fed8480761ba8ec1406f05b9da86a043f0be8db88f018333be7e3864a32b05abed76192810608c18350ac52a1ed01dad0ece0fea3280473ac1b700feda404a00eda3304ea08848f9f8dba1bb0199bc1f942e594a013316a97fe95da32a042e765b9cec1783060b948d494799cc4294d94ed400fc6647bd562010ced7659281b5da84a053f51a52ac18f43a13b11651fa46d130036a3a8ec16617b853d010b1c7f16e60639d46b26b05385403290d413d5383c4d3272473ad0dca7380437299601573ca72109053ab6fb2a6810608869ad77292810109c186063300feca504f1ef3760ee6367af53401095d8dcd5a9dafc2614ca0114432c360d85ea3b0402a1cdc16b80ea7ad4f43747fb5404217766bb1266a34376a54756b91c352b)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x57a460da95cc43dd2f5f8cfc448823290f60f842f0f977f012e03e87b10b840f5012d52dd5b55bc98c3b6a12011ea0f31eb96da72a043803f807e47e64b449da8183f6fa5e41d4b18c1698197b3390e2061dc036a1cc14fbfed8739059f9bb003b66141567721c30b043e48f25b71ca811e3012b8c7645a0065d4ccc18a7060e45c820638c8ac7618c9bc93d929018e537a5be67a62e42e061cd1c07b47a5ea807bd3f73ff00fec85043e98b803faa18106500feca70403f2a081012a0187b37307b19cf95e8196f32d56a0628418330b6061ac18bd225481e11f98a0898442817e56007f72200a742504da6d769d281001e158430b3061a188db854fdc868c2c10128dee5ecd2841d82c42f9cec183073d060c86a0aa4182e7377357334f1063ec186e5c59ca4230dca32805c3b24fc5ea00ca53105df538d852357106188de42181901c4dec7f88881e400feda5804dac037294014604bc6aca5c832a056ac0da8e73b05ab418245a900186c7aa7ef384f8a80182572a2e972c69ca01b418b3062c52d81d54d853ea3ec00eda83040372e5c15841f5061c44d9b00dcb52047d4186c6d0a4788027d6a67ff5a401e951d41a09ec18207254b17db9c183c2f572d36f0a3061f001c84041204e0900ea7340418ac00eca7707fb1c424106c5bb6ff23a3c0372548116f96ca83a0418680f21a3276 0x12a37f37f100dcb830403fb2d410cc9dd854a4bb8bd58c5e84da418e667b2f136ad9eb86a046d404ff2878c19019671a24770fa47b27f7b7067d418bc062a847ad2fc0aa7bd1a666317c339013f8182e3091e2063065986851d83e49f9f99fa1ed818ab067d3b6e18e4115eeca81fb59843062e818a8fa7310905ea8cd829c5e468c067dfdb8739051a1ee804f9060a4766b106f5e065845f11c43d0187a4222797b10629bfaa18e41fa865290512f67a546506289f9cbf4ecc4013d819a206099b2767e01320649df989e51062ece176fb2a28153fb29ce4100fa87504ebd9940065f93c9727212e7e22753418b729ea0187d7e84b66387aa061fc9eddf83720ca0100cb83705db818713f97ba7fcb87ca3b05dccb849dc7a9d9c03f28d41edbfc3b07b7f2a28186db32a043b619601013a419751257bf39ecde8418767a31ee2e786a732a05df1dd898ea1bdcec126f180065c9398187b062e4b2661227b62697bc7b077e061cc4b5cd97daa18842413a16270bc0dca84805e116b1de1dc88fd3c036e18a01edbfa8b040065b43f5e972e9cc241fca73090436e9d201edbfcab0404bc065a03a82bda7720619d6b819a336157e3c3e17e1eb0a94343c6345fe6e21bb3781f05ec6fc0e93f20dc87280407f07ea4ba342b587705ac06684cfd5f018650e8061f43d4032a1d415316ff63f0b0635) (cond (Nat.blt j 16) 0x56d9f91bb0db02b9af02ac19653a3060c02a8186a060887ad7fb2a1942417bd079ba7fc3b041e92a81ec0563064d4c06689ab49060cc2a0b8c182d066adfec18f07f77f14295bd473b96c73b06e5b1d2c106194187b1be064821931cec10f67b21a811e20a37730fc66d063a00061b94f877ee0a3060a1fc96e0186200edba5043880372a0412bc065eda980372e941060adfcc18e846b2bd7e90f5ec8f73b07fb21c241069667014e018ad07d2b806681fc018c7f06ec196b4b44b0133548060a018261981018e369fbbaebe9ec100fea73044e4dc06f86cc0535061941807e419684850609430618c1823541e8197d1b84b1062d90f8ad4cecc88ca425f737d73d6af10df999418fa1ea3255805347c7e019674440609372fea2c106184bfc18214d1b4bf01e0197b1b67eb7b97b57b35653284e71b01e473b63b873ba0b0479198879c0531064801861076065e5c1b44a91f5062c90e8ac5fa418be4f52b42ba00a843107fb290e414fd0c18ba3353b770fad7c5ecdebc6ffb1fe8ec11ab1bc014b54ac183d0727e5062e8ab4ac002a18cc11337b40db9328041973586b928c7bdee5f87b2bdcec1b9ca73a07fb29c24100a8703058c58cee728ca810db9218040524060d01a4196c3c69d1f07a0a91ef018b1499d822a73e07917b232a062bc0523060cc6060bd1675068065ace1a647f1e7 (cond (Nat.blt j 17) 0x40081a240018fa701cc1bc1c41f84e043c81fb61c86412c1a790982108040072061064068066071075063d53f43cea3f1da817ba7b61d3a95907bf2a3ddac1001b41a41d5d72d361ce81b4d962a07b61c42416bd0018c185be9c80dbd0fc0063bc1b81b41b11616781c81a41a01881ad7641c1c06a06012d26526bed9f76b0767b5da817b327f0fedb4805ea819ed00fec75045a40372d081a95d73b04de5e96d329ce8100eda9404d980329c4c1464862a71b06d36a0a81b4d862a06a0b1c6c1d86e73b054bc193cdcaf76b05aa8d88031a25bad3dd3fc9c448bb23ddac142600ea86304032a1841121e8fca6a04021ba0025d6e10086ba0090628402418ef008063c001c18f1006063c801418f300406688010192f0043d7fc00ce5fc00577f006776005069880101a630090689c0241a2d00a66700972c00872d00772e00672f005730004068b80101979003065e8008197b015ac187b0b0066cc18ec2eb4745019aa1256b544183b2418f67b167b188bc7b86e440619c37e5b96c32b04a947fcc015a42060942b819b1107b121c18f47af6795bb7ed2e9060cd5dc7bc7c0ec87f80568061e111818f37ae6780c7a5ef02b419b01eb4e4064b56e9fb0db82c1af819673a52e8060c018322a712a1b8cac17e17bf1eb1ec1ed3b03371fc2ef1ef1f11f00159818763c4063c5eb19d8192b 0x400840b75af0040e57bb6bddac10040e60b2500102e01ae57698e810030ae061f400c8060c00094729002c850ac066f5da15802002b42fc2ac6542dc2eff1cc82417f4edafc7b04b5a30040ab5ac0040c8840102b418070033c1b00082e9a980082cdffc024284c0a20b60b70a40b2702a426fe6fa061c1fa042fc57c0608050c00a70a40b60b10ad6c2a02842d428c19b273d15694bed4d5ffdfae5769ce81a8dc76a0403b69cc1578002b570a41c1827064732ca0b05fda5771ce815a30030a15257718e810020a95a8001bc1e42b81dc1d8d07507f2bf062215d47d8506b06900a7103046feca1090568e18b286c1426001d01d41d8294c07a0a80720a3115dd694eacaed5c47c94cf63a9da81fea7109051c1bc5f8c19a206700d07107d1c2a828c2801dc1d42881a029c1c01b82a01bc291b2af7e47938129018d4c0e06a98f0fed94804adf2a18864106394d862a0468763b1da810040760723a100407507195d873a040101c4df40101c03b655201)))))

theorem ok : empty (outer blk 18 700 19 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 18 700 19 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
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
