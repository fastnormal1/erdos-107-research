import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,true)],[(292,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x44f4036ea481004ec032ea401001e40372e181001dc0372e101001ac032a6141001cc0372dd01001ac03ea1d41001a403aa1d410019c03aa1cc100194036a1d410018c036a1c4100184032a1d4101f00ca8710407402ea1d4101b00ba8710407c0372d88101500ca9610400f800ea8650400f600da8610400f400ca8650400f200ca8630400f000ca861040340366180100b00c98600402402e618010070e800a98620401439802a618010040e400a8764040000000f041b40261d9010000001fc100dcb520400bf00ba952040066009875604006400987540400b600a86570400b400a86550400b200a8653040700261d101002b802a19141002b002a190c1002b8025950c1002b0021950c1002a802195041002a001d950410029402ea4c8100c009873404007e00a863704007c00a863504007e0065437040079100261c901001dc000007c1009872204007300a86230400720087525040070008742504006e008742004006c00873250407c0310c94101d00a43250406c0210c94101900743250405c0190c9410150054325040600290854101600a42130405002108541012007421504040019084c100e00642110403c01cc848100d00732100402c014c848100918010c848100710010c84010000002bc10042103040000006f0400c8408100000027c1000008f040000005f04000013c1 0x1006bc7ec261d9201006c03f72ce01006b83b72ce01006b0372e4e01006a8372e0e01006a0372d8e010068c7bc261d8e0100690372d4e01009882ea54e01007a4261d4e01005e826194e01005f0372d0e01008e82ea50e0100784261d0e01005c826190e01006f03725ca01006e83ee5ca01006e03ae5ca01006d836e5ca01008a83b61ca01008a03b21ca01008983721ca01008903ae1ca010088836e1ca01008806ac3e61ca01007f86a43661ca01007f069c3261ca01007e86942e61ca01004dc68c261d8a0100684261d4a01004c826194a01005f4261d0a01004b826190a01004b45e4261d8601004a826190601002680185a40181b801cc81c10041700097325040085e400c6c80086cc01e116c09872180400fd09862180401ba0fb32180401b80eb32180401b60da32180401b40ba32180401b20d932180401b00b932180401ae09832180401ac0d632180401aa0b632180401a809632180401a60b532180401a409532180401a2065321804012e09874080400bf09864080400e10dcb3080400bb098630804017b126098720804012409871080400ff09821080401720b32108040170093210804016e063210804016c05321080400af00fdcb40400ad00fdcb20400ab00edcb40400a900edcb20400a700edcb00400a500dcba60400a300dcb940400a100dcb9204013f00dba94040) (cond (Nat.blt j 3) 0x100783b29cc241004bfdd94c241003c7b2e882410089ffb5c824100897fb1c82410088ff71c824100887b71c8241007fffa9c8241007f7f69c8241007efb69c8241007e7f29c8241007dfb29c8241007d7729c8241007cc2ef2e9c824100dab6a18824100da32a188241002d72e9c424100a87aa1c4241009ff2a1c4241009f6a1d04241002b72e884241005f7b5c84241005eff1c84241005e7b1c84241005df71c84241005d76dc84241005cf2dc84241005c7e9c84241005bfa9c84241005b769c84241005af29c842410098ea588424100c9aa1884241002bdd948424100bf7f908424100beff508424100be7f108424100bdfb108424100bd77108424100bcfe908424100bc7a908424100bbf6908424100bb72908424100baee908424100ba6a508424100b9ea108424100b97dd08424100b8f9d08424100b875d08424100aff1d08424100af69d08424100aec1c9d9084241008843fb72e01007fc3f72e601007f43b72e60100aec3faea60100ae43f6ea60100adc3b6ea60100ad47d4372ea601007cc3b72e201007c43f72da01007bc3b72da01007b4372e5a01007ac372e1a01007a4372dda01007903ae1da010078836e1da010078c3f72d601007843b72d601006fc372e5601006f4372e1601006ec372d9601006d8888261d9601006dc372e5201006d4372e12010021ed (cond (Nat.blt j 4) 0x1012ed2df6a195241012e52d72a195241012dc8fbf9d95241012d48f3b1d95241012cc8eb71d95241012c48e32dd95241012bc8dbe9d95241012b48d3a9d95241012ac8cb69d95241012a48c329d9524100aefb720ca4100ae7b6e0ca41011fea194ca41008a3dd94ca410089b9d94ca41008935d94ca410088b1d94ca4100882dd94ca41007fa9d94ca4100783b2e9c641006fbb2e90641006f32e9d0641011bd1aea1950641011a7aa18c6410119f6a18c641011972a18c641007ba9d94c641010e7b710c641010dffa90c641009fbfb5c8641006ab2e988641010e7aa188641010df2a188641010d6a1948641010bbfb508641010b3fb108641010abb7108641010a3fa9086410109bf690864101093b69086410108bf290864101083b290864100ffb7290864100ff05c32e90864100feb2e10864100fe32a10864100fdbf9d0864100fd3f5d0864100fcbb5d0864100fc3f1d0864100fbbb1d0864100fb371d0864100fab2dd0864100fa3e9d0864100f9ba9d0864100f9369d0864100f8b29d0864100f83a990864100efb2990864100ef0f86a190864100ee85c79d90864100ee05bf1d90864100ed85b69d90864100237b00eccef058dd950864100497f2e9c2410048fb2e9c24100487f2e90241003ffb2e90241003f72e9d024100ba7ea1d024100b9faa1d024100b972a1d0241 0x1017a190a9c6c1017ae18a906c1017a618e886c101789d0a886c10178cfe5da8c8681015bd8a61c681015b54a61c681015ad6e90a61c68100da194dd06c10118adcb282c100fe9c87282c1016c9087282c1010f29cb1c2c1016b90871c2c1010e29cb102c100fc1c87102c1010d29cb042c1016990869c2c10139a1d6902c100fa1c86902c1010b1ca904281014bc8661c28100ead885d42c100ca9949d02c100e9d885d02c100c9994dc42c100cad909c42c100cd58dd0428100deffb72624100deffb6e624100de7fb2e624100afbfb2e9e41015b7fb2a1a41015afb72a1a4100ae3f2e9d24100adbb2e9d2410128bf2a1d24101280acb2ea1d24101587faa19241014ffb6a19241014f7b2a19241014ecaab2ea1924100d872e61524100ba3b6dd524100b9bb2dd524100b93fa9d524100b8bb69d524100b83f29d524100afbb29d524100af3729d524100ae89e32e9d524100ae36e5d524100adb2e5d524100ad3fa1d524100acbb61d524100ac3b21d524100abb721d524100ab36e1d524100aab2e1d524100aa10d3aa1d5241013e7b7195241013dfb6d95241013d7b2d95241013cfb6995241013c7f2995241013bfb6595241013b7b2595241013af72595241013a7ee5952410139f2e59524101397b21952410138f72195241013872e195241012fd2efea195241012f52e7aa195241))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x656e1ce8101c8a1969cec101c8219690ec1012a5d9690ec100d9256950e81014e1a999661ce8101be2a1b90ac1014baa0f90ac101bd2a1b50ac101bce5b61ca8101bc6cf61ca8101bbe4f61ca8100cd64f550a81012a1d8f28ac101af9d0f28ac101b9aa1b1cac1010cee8f1cac1013eaa0f1cac101b82a1b10ac1010b6e9710ac10119dd9710ac1010a6e8f10ac1013c2a0f10ac1013ba0f29ca8101ad6e721ca8101ace5b21ca8101ac6d721ca8101abecf21ca8101ab64f21ca8101aad8f21ca81013820f290a81012fa0f1d0a81010bdd96e8ac101181d8ee8ac1019da10ee8ac1012da0ee9ca81019f656e1ca81019ee4ee1ca81019e58ee1ca81019dd4ee1ca81012b20ee98a81012aa0ee90a8100ae64ed50a81019ba1969cac1019b218e9cac10198210e9cac1018f990e9cac10199a18e94ac10199219690ac100fb5d9690ac10198218e90ac100ff1d8e90ac1011d20e9d4a81011ca0e9d0a81011c20e990a81009fe4e950a81009f51b20e950a81018cd6f99661ca81018c56f18e61ca81018bd6e94e61ca810023f6018b16dd8850e61ca8100ed194dd0ac101889d0bb06c10119a9cb706c1017fa50b286c1017f1d0b286c100dbae8b1c6c1017e190b1c6c100daae8b106c1010eadcb106c1010e29cb106c1017c290b106c1014ba58a9c6c1017c618a9c6c1017aa10a9c6c1 0x405a5cbaf76b040060d3aa3ddac1001832ca8f76b040060c2a3f9da8100182ea8fc76a04057bcbae76b040060ab6a39dac1001828ca8e76b0400609aa3b5da81001824a8ec76a040762dbe876a040760cbe876a04073eb8e876a0407fcca8d76b0407faba8d76b0407f8a8dc76a040736b9d876a0407f4563ba8c76b040732b9c876a0405f298fa75a0405f298dc75a0407eca86fe4b0407eaa86fc4b040537cbaf74b0407e6a86f74b0405e698fa74a0406ffa87ec4b040571875ec4b0407e2569765ec4b0407e0c65ea4b0407be865ea4b0407bc563765ea4b040525cbae74b0407b4a86e74b0407b2a86dc4b040561875dc4b0407b2965dc4b0407b0865dc4b0407ae535765dc4b0407acc65da4b0407aa965da4b0407a8865da4b0407a2a86d74b0407a465dca4a0407a265dba4a0407a065dc74a0405a0985ca4b040529875ca4b04077ab65ca4b040778965ca4b040776865ca4b0407744fb765ca4b0404bdba6c74b04076ca86c74b0404b9ba5c74b04076cb65c74b0404f7875ba4b040768965ba4b040766865ba4b0407644eb765ba4b040762679965a74b04076073c865a74b0406e6859874a0406e473c659874a0404f476ea83a040572d9e873a040570b5d873a0404bb765ca3b04056cb9c873a04056ab6c873a040568b5c873a0404b3765ba3b04056496b873a040562) (cond (Nat.blt j 8) 0x12ec00a82110540953108043ee58e0120e062dcae76b07b7288641b9ca65a048b0657c09aec6e9640d012c994e9cac12c0329c8c1010f48c1add5e11ec3f71da01014104c8243b2386b55f44757a201a804dc039d9141483f6a0e0107d6310feca8805511df9da17d98907c818a52b20fb9658047b45b9ca76a040131341e58b58ecaed1b83ee54e016ad1acedca74906e729d6813b50fda728043f69da01117b8cf4187d2a6edca40906db290e81736010e10a01dc3f724e0177076e2a22344bbdc8ea7b045b43f721a0100df82cdbb93f807fa5245fe00edca5043fb6a2010fdca68043f72a2014217e81db959f48192a47f07e0390381be94f8476a2af43d00c742304a2ea171d2c12c8017d4ce1b9bb71d024116801fc53ecff002619501098542805d957ec49ea17712c10fe0b60ba853805b817bd3c93c1d842df7239dac15340fdc8580614f1cac101ac3727fa2c101ab3b67f22c101aabb67ea2c101aabb27ea2c101aa3727ea2c101aa3ae7ea2c101a9b2e7ea2c101a92e7fb628101a8ae7fb228101a82e7f72281019eb67faa281019f2e7faa281019e327f6a281019e2e7f6a281019dae7f2a281019d36e7b22c1019c3727aa2c1019c36e7aa2c1019bb2e7aa2c1019b2e7b722810199b67b2e281019a2e7b6a2810198b67b2a28101992e7b2a281018fb67aea28101982e772a281 (cond (Nat.blt j 9) 0x10b95308055b14d88428101c8db8ded05204bc4ad3a8ab47bfb72192417676a06ba0fc865804de1ec321ff92c17f827601afdec03faa0e01b5da83a053907a5fd5d89ad4dd003717b47b365b8114123c1bdae840ba3f5921a40b06e729ca8148036e065c9ea18e5af403f2e4410fc94380489c29c66a1dc9ea4b041ac3f724a0192c741a06e71d0a812c06b6725064aecf290a81b9ca43a05ed003ee4d0101e99e9402a0c8c100a98300402a4c9c10a50623313e0921a70b05a883ee48601063b9ca42a0405af064f8cf02adaac3dc3d43f6a160107a0fda81805cd83ee50e0143d062a82d01d41a4193d6a4004310704cac1949a41e43f259601dc9e76b043f725601060064cdee825948601683ee54a0100fb954043ed48601303f710a01b96dc4b058f802590d81da6ec4b05eb83f698e010c18330a24b26730742fdda7ec4b0406796b506a07e00eca4504a1e41c3fb1da0167100ec745046019d5ac54893c09e49d6e5b10ec10790607a66657298e8116e729d28106566c2ec95c742a058df71fa92c100197b729c24163a742a04df9986d7290a81dcae74b04056d009543406e5710ec1b95dc4b07b710c24101994bcd04ae681a83fa9da01257c8b3400634c2bd98ddedb90bc4e4661e3601a02d590fdc9680593ed697c0dddc1aa1ac0b96538041804adf0198018f87ae7ac7a62ee 0x5ecc400dca81041d091601b51c2062ad20750018a400dca8605df418b1007210105c39ae01e8182b0fdb51805cb5c871a040064dd5800261948173c06a12e288981827640060d15d00321cc010fdc738059edce5a5818240c18a30618d51ee72a0e811a007901cdc18a7b93c72b064f2a0a810fdb938046a020620c072f727060808ec0061e019c9004c84c418a300fecb605cc1dfdcb83fb6e6010fedb5805d00feda10403fb2901711f4e17020187a061d81874061c8ee8ce9eedc8719048129fea821904186e0619003fa9d41fea7109045ebfa9d02415301242a713693c862a05e9d23f179f01c95c85fc819334a06f5177065f04886edc874905fbdbe37239d2c193c842a06e7210e81060ac02ae330060a807f37784706ff35bec181fb0193f064f5fb9da83a04032a0c8147800986300403218c0100a763304182e060903fae4e010fdc838045a89f82f03f718e01b9ea76a04e904943cd2f58e83aee721968193c652a04d8804646f3762066ac1861060fc183b060e4e84dfc5182d83a02dc2e4b942fd8d477742730ef0e90e6003c9bc9d841a003f7290100edca105184a066a0183e060f01838060d8df8df2cf2a0a8100a8213042c42d0b802e98c030e30b209dbc9b83a8390384052e0b50b20b400183a37a060d1bb1cec4d04c018b04ef76dea65329054b02c03e82cacf218a81)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x418b10dca858049a46d83729da0177657375be9c6ca4647a4768523521740b0419e706384a202066854e145563018418fb06237d0019e6241d1086ba72a042063e418f737b0686c18040611418ddec0067907062ad1cc906184b510b9213e96b875a04e00fdba505eda7fe4b04d7770019b41ad56b00a87530419bf09852180514f9068cdbc0029d0c0149de5dac18a43cdd509c18f1137853a72b065b69d6810dc853804365886011a5ae9ca8185ba72a043f6e5a011924f21790ac151dac0065b9497b6e1d2410fecb880436e14e01b85c42b040061b85f3b29d02414e9062a003b29d4172dca7ec4b05da1af81871060a4372196014e443a062f65769ce810d9520804c2402e615c17e6b86c72b0436e19601dbfec8a076ff2a281c86e42b0729ff92c173802e5710ac13c3fb2e6014f001e80fedba74904c01e881872065b9dd0186506699dd8193057f4f72e85af72a7f900ecba5043fb2a60176e00a73250403fb2d01060fd09dde002a1d0416a7062a52c81871066f0dbc02a589c15ff732ca92109049eee9fb12c10e41730dba7680656e9ce810f5dbfecaa043f6e5601b9da72a04076816b16a6870731ae11d9818370c1e83f729e0116e1395a036d2b91627297610f03eb012e42a41b00062d418b3062c4fcc4ac27e856e13816c07501d9818b65ab5a7132db9e76b05a9d2400164 0x12390639599d12ba1c18766ffedba40904fe55e0197563ba72a0418b962d2802e59441003983fb2ce013ed46d1ad064fc0062fd984183a064ac1a6c0ec2b4061c0ed8fd019704a2470062d43fb18e012f914182306084cfccf7a1fe92c1dcfe86a0437194e01012dd2c72fa9da811b65e11320ca7528041d40060c8192306990182606ab419bc67100b84300418b81700699448c182f060a41827dcfea8a04ed04c91ea6f74b0418b4153854ee10a81227062b44f82e32fa9d281cbea65a05ef87e4006594196336d7210e81061b83fb2d6012a300ac03f8200300dca840402ad1fa0609418f6068ddfe41aa0068e4c0608dff4ea43729d201ca6e74b0418a80a17b90dca658047bf21b9d2c1064ec40a40a5db8e74b042e656e10e8101ff818ef068e01a6f3a47fc3a2063adee81a5fd9fea1ae9d281b86c74b04186207372832653185ba42a040063c418ed0638c1864063e818b5645b8a887bc18e960029d854100a762504029d954100a7211054bdde3b288424100ba325040328c9412198018781837290e0100ca425051cdd4e90ac10649818735b10818af5b736a06772000194ea41881cc00699c57b833c1c3fb21a01001a7f064a019263a43ae95dca3a0418250699003290d410d9521805ecf21fa92c10818a742c06c0a102e1f292c100b874305ccb7ea4b040066fc372a0e01468) (cond (Nat.blt j 13) 0x418ad0629d24331b11ee065f06fed7210a81061a88c88cc0062b4197e06afc4fc0321d0c12a600cba71055066d41a432a2701978064c14a50ec1875b9dc76a048fc00fb9628049f803ee5901060fd4d43ed94a010fb621804fbd52a35be001969064d418a4065d41ab60641c03726141065c84d4a27d00dcb9004bebb6e5d241db9ea7b05ed8865d0281060c47dc7980061f8196f061f018764222380fc86ca74a041f7f729c2410fec838056c12cc0065e01935067e0187a065ac1aac12c2741264419b6063fd4b1a849cd000cb8770418273002dcc9412f200ba736043fb2da010668141c36e58a0100b965604036e5901060acef436d88601270b6ca72a056a80064e41870065841aa212226a267b96ca3b041e019a55a84f126d060e4ef42a028c0064a418a40f800ecb8504766c0a64270dc8638041836066893b000639018a34ad3e95a4340065841968067a0186a064ec1a7c0fc0f606aed7bd0c14849801afd00853200419a31eb1418ad0f395ba83a050903fc6f3b2e1d2410f7edba3290418ac57f3fe264776062802801b0183000192c061941936069dc3dc8fc032e614123b53f4e2edca329041831060b6e5728ec107d07b0fb064843980066fc1861064c81a73067ad0064c03cc5882dc8ec2065f4197b4273fd23706294cbc0141860064c41a72064bc3c83b019ea0b64f24f7 (cond (Nat.blt j 14) 0x1474064b84c419b553cdbfea8a047980066bdbecce8d81bcc4b42a7fa908241573006b418f4063c819e30623380c3ac1ae0466c86ec4b0418ed062d419e04f1060a419f36340018fe067b8cd98063b8ba819bf50e07b0620e817a061f81e41e819fa0ae155f841f11292818ba63356e56c067c85bb23a9da8186ca72a0418a000eed28cac41a255a40019b96f3362242e594a014b10689c41f047f0fec9380419fe6e157a0dc96380406a9121ec874090419b2065a818b11290f80b6521806db29d68100ec81d40063c4b2bd1c18e1066c81a61068fc2066c1ba81e4cbccf41f41927063e41d91fdaf91f479019fd067e55e94ac2a8193e7a20af00a0638019b12bc0638819b357014cf01a767f86f9061d1894ae419e40b96218052a65b29ca81061f8372596013b32fd0018ec068e862b800cba730418bb066b01a3b0819f757406589b901cd4e4ca41c01dc18ad1be0a401f8c19ba063c81920278173b95fa4b045ac18a3061ad4e6e7e9da810019292ff062e419aa06bac18ad06cd01aed00a7545045a90f019a706694193d1aa062c018ae0bb6c187432e3241ba0b80cb8658042a4032e10c10ac0a9568064d437254e0195c842a042e5486011e3b9fa75a044f018620a727f0019af062c419a206b8c18a516c062cc4f82a8e068b469c3fb6de016c3fb2de010a7139074060ed80c197e 0x51cb8ea7b048e83bf6e3a9ec14ad00db86404c001aa706ac56d5206acc19e61bf7ae14689300d884c418a8017bced41dd6cd6fc19b63b900cb967044912a15c030678deac5fccd4ca0c9a18f28ac13a91bb06294cfc006eb5391381df51e12a8183132018cf8036e19811c0372198122b125066dbfec6a05fb10f40069f81b3406706aa17a01aa606aa8193a5c1a275ef5819bd76373f32d3ae07050cc865b87f77f34b84b64a64a4065c05b0bf05cd6896815f819b7066cc19af4a206c32f0db6538048e05c1db8036dd901b9dc86a0418f6ffa9e81225001b2f065841a79064d41a2244f32d07706206a957a819b8481a7f06a841aa3008653704906ad019a91bc22857893ba72a0469c029c80c106ae86a15edca20904186d0e400b86510554ac865ca2b055adbf1df8e0659c19a8752a41b05add8edd4a81001b2620c91cc56e8e903c14f08ad70bf2f24783217e75ac001973066b84ce5b29d68186ca75a04bac2f0bf88a0197e00cb871055b00069ac1b21065d54069dd6f019aa7302fa06cc419f400875410402a1d0c10074202041a70069c8ea87e0d136470eca4209055f568d6841948420116106991acfb29d0641668eca41090614a906c10c36e18e011468061ed01bfa1ae9d681171673005edb8549047a64ee14a8101c843c419b137e6fd069901a666f512f0ab5767b57b17a9))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x51c59adff01baddc9f76b04490fac18214a43a53002e60dc1068b81a303802ea15810ba5428072979d2c1143fb216012221b3220069807ccb62bdcaf76b0419657299281001a2766200ca85204b1fc3f52273a823337a2a0378b9dca5a0402a646563f06fac02e54d015fc07c63652200ba6500419f3208888d6e171d2c1279b9ca85a0418ef1f6b5dc74a0402e14c811f61ff0fdb538072179d2c1229010e0d7f393ba62a04d676070ba16e99281671fea62190419e7272e3a9ac1001a2406bb47f40321950106ca8032e14c100cb8630402e194010678c937ddc8fe7b049d0183f06b885067c48924ee18a81cb6e74b064ed90a8107089ff99985a09d00061f87d01ae8067edee58a01ae22a624ac8acc21673f027313c6652b10019f631085284b95c864a043800061ec1ae57be066b5ee1ed9f8001d5080106f8589019f306af81ae006cc01b56916f16e01ab4138067c419e900b5302044f9684faee721d6816b5061942d484201063acfec2e550a0166d95ca74a0437254a013aadcfea9a04feea579d2c1060bc006ee93c5dd13b5ea8cf8029d08c1060f4cb018270608d3a12d819a20fd36a0634365ae066fc0401d81c2306add7dc258c420106ac81ab406ae088419687e17bf7bd5e65ba63d33b36d06095ff41821062d939819a02002e58d015ab0601854e97a64e34b3060e8197d (cond (Nat.blt j 17) 0x4186907389ae0fb41b744be00eca8705b747063a97141f4fc0188183aa14ca41cafe76a041849c89ec188aa3b21486412f312c0019290db9538042cd2a02d1a00192706f9d4aea179d2c106bbc8f81d818f906d0b106e01ac81ae4064943984b01b6f067fc1b6b0b70b506a88186a2b806db5ab41fdf3be063c8186243006198eac18ea0ac071b01c2542d071b81c2d6af360411a43faa12016a84273793f55723f118fa49a4d072449ac18e106990ce5d85306955bb426108201086e18072641b0495a6c0069c4a91b0ea0a30649960a4642a70b06172992810018ff06d94196b0659e16e9d28195ba74a04c1793a8068ec2550820106206b941a6b27ecb8e76b0509884281ec86219041e4006adc18f82ab0ff06d8819f206cf82e42a82a01a75060d773f9da81060e0df418bc07e070f81bf73ff06cfd9fc1c510fea85804fe4f8da810e8f9c183b3af0638d0841caa3b53bb23b0fea658042614c20123b00eca6704ca1cc21729d281ec6531907b29c4241dcafe7b06e77196811e52bceca62190461a2b95c74b05b0095424048ec254842010ea852a71b040068dc9a9e4740018e706af4182836d062b01b81c2e06f9cfbc1c30069a8326f1dd3a9ce810628cae8006af419eb2b6060a8029c84c1064b019241fd0ee3a642200cba2304e8d94ee8ac13b10688899069c006a8018e17fe2b2 0x12f1401abc06ad13b1ab81e51482610c201743a10b042864f6d8a81edca10904e9ed8b286c10019704818ab0af06ac3b2fddac1062b83fb5da01062cc18a70f5072d41c6e476072dc03fb294136100fec7507b2bf9ec112100edc710617b1d2812e485dc74a06e329da8106a952f614ee8ac10fed938043fa14e0100d8532058bc03fa1d410fed5380757a1d28100193f068e4bc85981ba906e9c1ba506e85b9c4803981ca6070fd19c3c43bc1abc0629018a006288187c523069c42e41e4fe0192c6c1bff00eba820403aea1c136f181bbd06ab01aa1069e4afc1d8b91f4ed1251ab101ce2008621004dc40219050106853f4018f827306d00193a0e1072841c3a462062e41b82e88c41801b01a78063dee179d2c1001938503e44fc1ba2068c81b7e0ea0e806ad4187d2eb06e81b802c81c8fc419256e2061cc1c2407917c061d518c2fc1c7f06acc18793beec753290418fc4fb070dd0fc1ab029090af90e874610e212e7721681b9dc75a051881973001af3064d03d44ec1b7e068b81b7a0e60e406ac418753ba063e42ec1c7b070d10f07a428cb9c18710ae43f6be061bc1c20075178061e41b7c6bc06e3ed0648501d3e10850dc36ea16012e30fdb858041aab2b9a95c74b05657d06da40190804106680bf8be76e39dac10af001aed064b82d41c75070b90d878c1f41b7806fb8d80186b)) (cond (Nat.blt j 19) 0x1067982a41ec1c613b506cd81d3006da999ca074941b640d96538042594c20106da99840150c081066ec1aba175066c419af7b5071070a81c26065ec196f77fb28424172116563b6396b3179db6ea4b041af406bc8693b2fe9ec1b82ca1b058c018367b2da8107b001ae40a0072070e0eb01ab8063dcd0648418f906bc1351206ad81ab406ab81aac069c81a6406e9c2e990a01ecaf74b0594edcac107394a941afb06a9c8237b6ca74a04cc03b21960153b642a04ec803fb214106cb888ba1bdd2c1276fa19681001aba00cba43040194c9410699bfb29c241068fdef91d94ee90a81dbea65a041b260db5218050fc0066b41ab3072841bc18e8ecaf76b04032e98c17d4bc18e8063904c81cf2072ac1cf406cb9fd8032ea0c107090de01ae606be41bf006fb1ba24eea0a813b8feca219043999e039c1ae8699065952067c0bf3fb29c64100a8713041be6fec71090492ea06006b8ee0b1c6c10c1d89f4490c76b0748ddb41d290086412041cad0019a22fd93db82a049f9d06dab67aa168176b0d954280656e9928100197d06f8d2941bf736b06bb002150dc10a90ca843804ec1d92d8b1c6c193b842a049c8ba43a03c13bdd9150fb1f6db9d2c1001977069f59062c82d81ab7241ae606ef5ad418bc062c03f81cbe071dd1fc1ce006be81c7f06fc4d941a711b32b013f066dc4b76fa9da81 (cond (Nat.blt j 20) 0x106d8cdb72e1d0241001c29074d47063c018e006e88afddacefc5b9eac1aab070fccda5b6e8e81001bac7a30729c1caf2cc074d418f8074cc1ca93fd06df83c41c77071d41c712287a97a70626f943e00da76004d9c1c6a22b0e100653020403b61c410c02a1d441623062e87ccee5fb1f061060f806a606fb41ba5ca75219048a01a753ad065d24f69ca8193dba2a0474aa7e474006e8c1c7e072980372a4010feda98041b320e6066ec19b367a67867663806cd01801b7f0fed86804cdb2e1d064106ba1f954dd042810719d76ebd87ec4b040071e4fb41b2d0e1641d6a06f99eb81b7c38506b941ae106afd866506ed9ac76e3a92c1070b18ee10a8106dc18fc6fd6cf6fb21a812bd066001cef06c847c4b06de01d6c76f1bfb29024106866096ba43a059b41c2747377163ba42a04606dac1898e86e96b818adfe87409041bba331001afc06fb08c8029d00c106098183037d06fbe5ae9ce811ff07089db0abc3b218e0106d99d27b27a062e16a489818a832d06ed80073981af80b406ee47a3fb29d24122d06db8183c068071acefc1b60071a41aeb070e41c37070cdde5cbc1a64edd0a811b83ff22033e06912e72606c8bfb2dd24121d8dda5d9e4ee90a811e737c1eb1beedba419076ebb12c10639dffc6e7fb1042415617aa0a793db72a064edd4a81061a80065fc197b63e2fb06be00 0x196dba4a055001d75069fc1ce17819e066306fb81ce50f7a82c71b0402a08541060b01b7707f06306788ed81a6e73b5d6941cf5073f41e41e81cf746b13f14995106adc3e5dcc1cbd0dba8380402a1c441edba71904013b06af54fc306acd13c0075b81a78072f970609c1b7207a7819bd3b1069a5cd925a0066e419b1073c01cf8074075073c91981bb413a6c43f34450c1abc53e85da74a041ab13cd001b7c075b01a76072f01bb254182506dc01e1c066ecebc1a670eca8580419ae073bd18d83f03a4f618a8113693dca2a0403290841067e41be1076a1fd01a2900ba5450419b26350e9072cd281cbcb579077c819ae3f75363b62391bf17e06ec418ae06b8c5fec7419043b003b1d1c1060a03cc1a76eb9dac1036ebb1ec1d8ec76a06176e92810fed858040074f81a687260098656055bc206acceb05d018a447c06ae4182e001a6516916a36206e902550c20106fab2e188641436210a040064072e81ce279f06efc19656be5bc0fe0c1c2906ce01a331f3072a019f172c676d8eca7a05f001c2f070c01881bbd0658d6e83fb65a010fb072e50b76fb2a28106fd43b2a0e014a90eca82805ae01d6006cd803b728c159ebe14e90ac13aa30a074e81bfd06ed42614c6013620dca758041ae618ef01a62531740b04dc4260c42014b083a521a065b6e968163e72e066f4037d232376))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x48ec1c2dfecb64904f0fca658043b29960100feca704a1ed47806efc029cc541470078f41caf3eb063e656dd0e81fea2109043b4e8003a8c9413f82c03a90d4163adb7ea4b043fb6560195db73a04006ee01ca9064f4dc4cb9193b6e9c241175060f418ec069f01e305c5001cb406ed81ca7064ecdbc1dba078d656990e8100ca76404406da81ba2464078b51ae56e90e8143f4c183906eac0076c01d344a806ed02f02801e5de01869129067fc1d0fcc306ec81bae06ea81b6e06da01ca33fd57f07799c98ec40329914172307c06506dfcf3fe450a4edc00770619c1bb20ba07e067f4fc41aa9067e59f1dd81d324a606fd01c2717a073f81cfa130709174632075f0032a09416b2994ca410c1af013200ca72105eac1cf527d69b70006ad19e18cb67b1da81baec76a04036595011c4cc1986d4006f067c59d01bff073d84a01cf24bf7ee060fc1baa0b2076067d4fa41aa1074a01d300ac0ad074a91f81bec1722c029d0841653a42b043849d85daec76a04188693da62a0436e99601072941a28001da0067ad9b9da0190183913f0699f6eb9d2c11770a33ee061886d849418e60019e966c067876e3b1ec1710885d41800060c019402594c4100d9634041cea060cc1b7e0a606a067a4ef41a75073f91c81bb2166068ecd19106895dd81e270962108041abd0096424065ae9d281 0x418b30085327041eb3075c81d3c070801bae7e6073c4ea568819a50dba828042b07d402a0c8410c1b72061c128508c1bfa073b5643a08e065001c2b3611356a34b206ab19fc1825001eaf074e1f895f81d6e0dba748052c41bf9061e41cea06fa50d8006c841c28073e87901da2075e81c3e0fe0ff5fe06907ab41d6c074d81d347e05b67b657c400372e8414bd072d0b073a0db860dba728052b88f4187606de81ab706f981be0060d2576e9281432ec7fa4b041c307403b2dd41673001ceb070881cf2063074b81c38181e71581d6606fd01ce5065e4a1ea3ac30eb55a01d764ea1be33800cba75044ac1ba137c0da6796754a8a85c42b041aa1019176dfb12c17f6069fc006bd81ce6781d6106fbc1ce0065d0500dba84041c32074a0e9d5896a86e01bf006fa81bec7721fa471064fcfcd9b1595dba3a065771d2817e806cc8006bc9a0749569c1d3d075b53841c2f081be906f8c7dc1ad5641920079900073841ce80c1df4641d3c074981d6c4e0070b81d2406fa81cbb065bce8d4f8e95e881c2406de0dcde98e886d01e67072e6169d0a812d1d448d2811e419223ab5c1e6206edc1bb34243d99d140006bbc1cbf070c81ce7073981ce85c1d3a074901d6a4be070b01d2206fa01cb9065b4e854f0e8de801c2206dd8dc41dec7acedba549041e6695b643a05e896886c0029d94c1) (cond (Nat.blt j 24) 0x166a1685396eb72ba85d74b06a575d2c1078bc1ba76732f4674676234001e3e06da018261226700670718ae76a168157766a6e7001d2506d984a088818f030194fec036e614100dba87041cfb23d00db932056662068881a380798c02594d8166a075c03063c41a7b06a9c1aa34bd63106ccc9990f899c1d7a074ac8cc1c3acb86209041da70ee3290e9001cff7c1c3a00edc9504484037258812f91fa3f3220072edee81a3933b2f500db8620418b52ff13b77f06bc01c2300ca423041da206b8c18260fc13d06cb41d23001cfa07185a3f0076e41db76c4e00372a5810739d8d91401a65073c419f9072d4f075b32dd4ca411939c36e9d60100dba74041a6a069f1180be81deb072d01aee2f986db75a05dc04d003594d01074fc18bd3652f077706ba01bfb0f56af075edffc7c40073cc1b34070e81db0248b41d664c1ce10679c1e3263c076c84c58c0a070e0fa4dc01ba0141e7d06c941e3c7b47b0072c41a755f96f80aa0dba8480488418a14780db8438052888fc1aeb2a12300709bb1d08241075dd5982941f81aae1ed0a6001cef078901b7c141d62076b84b58b06076b0f3e51f2073dc18bf00a742004c9419a4072b02d01a2a2ccb03c418a700db962041d3c0688c02594d01001ceb073f01d22073ec1daa12962800dba86041ce2281da7072e0032e5d41070b8efc7b002614c01 (cond (Nat.blt j 25) 0x10729c1ca5076807ec1823da6e74b0435a40db9438045e19809a47e91fc8880065841af3267070c194f5cac10fed658041caa075ec196107299ff81ca2072a01cac07426e6c193c27479cc99905076e002e50d012feb9da74a06e7699681070ed9d000729a4f590a8193ca42a075ba9d281066e01c354280c007989f064d04981aef06b8c1939065072901b099930a926c077c0914d67993ca72a043b29da0166823c6e406fa363a9da81001ba5077b01eef074a42941ca00682623d68c3949a12133b9d865a056e451e25ba06dd8029d094123106c8d2f4cf48cd3ea18b286c1002849915c018018e05690fc06ef0006e84cb16d65769d281066f56d7b69c4241065980079d01b7e064b41b6f077901e364d9e8183c1386a6064a03e81abf23a00fed92048fc1c771253656c03f6e54100fedb6055fc206ee41bb53ea13163b6b7001e7006de98fc8d81de093da82a041dbb060dc4cda841ab822c06ad01928071cdb00dc93204192200fed94043fa54e013ba07523800fedc604031d094193dc72a048a88a01b30112e19d8a81bcdbbd6a0ae889d8da4f298a812ea6632fd95ea64a05ab418e1101cf6001b70232071a8036a14812449cbe968f61b9d2c1066ac1cf3edc71090418bd0f02b50f91e2001e6206db018fb06aac7fc1b2d060a84999d01aa906ab418f60739520719803b6e941669 0x41abf2bd075ec1d7906c8ff9d4ca41066b01b38728dc9e75b041bb93a00c954280400669c1ded077c992bc0f9069840365cd01d9ecb7a041b2306206688c00d9434042817d0a073bc8ec86b67b29e813330689c1c7e072809bc7f7b23e9ec1d9ea74a041834d9ec83a041ce9075b8192306495d4f28ac1072cb67b1d6810f4001ce8076e41c7e28186c141d6d073901cbe6b5060f367a996817694b92a3001bee077065e003654d01301ea50ec2af07e841e35078cdab019753fd16a06ae881c18690ba7428042e9d0201075a01b2c0a01396e72a007097fb1d024106e9d6c76579d2c10a73740a200b965404006ee07dc1976761075901aea001da107890196e163062c039578c03b661412a7072fc69482793ae0709456bfd9ea76a06e4f28ac106ca0193d0a106dd88001e20065b0384a901b81cbc0a427e1a4075a41ac294b5bf37d07d281d3f06b941ae1060f887621a86b414eacdeffb28824118032909c100ca746041b746b56e1067c01da60789c1e250659c1939064dc18a93af6ae4e867f074e9bec1a76001db45665ae729ce810778c0074e41820060899e0e800074e0183706af82e89f56a42b9a17e06ac01e211eb07a072c5aa81de9076881935fec8749041ca07fc06080df06fc0065981d02e01cb307b07580032e5dc106b8c02e9d981079bc9e4196606c381caf072ac1cad))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x106fc8007d13d32007e9c18be0c1dbb2796fa06d8418ba06091ee01c293ef06a06fc767b21a810628c007e9418bc076fc1ec19e607bd0bf81d3606e841b7d06de5b1c1d2c06fe419ed74e953a041e7d2f07e3ecfa81a05fb86a257b1d2816f70fd965804192877a6fa62c57100ea742041c40077c41eee075541b7106deca941f7f062d98470067811e81c8be03881b87081c0633a58cbc1efc3ba7b07a6409001c35070d09c8ef01f7c07cd5cf41f7e062d41db81342f70e107ba5c902b8f84cbc36e59601074a803a9d0c12e07a3079dd9a01c09c462258b286c1001dec066ec1c01ee9401a43654c201069b43f654e010e472b06da81b7027e451cc1acbc41a4cccca1dec3fb6ce0121ea01ca4101bf10748b67f1da81079c598acf658a81068840072841a24061dc1df40748c1e6f079b6cf650a81b3da82a0767b1d2811ab2a400ba41d21069c89f0a849dde9cdbc19f26b9077c02e8263c1019ec001cba068cd1b257290a81001e681a2b3d862a0419ea001c2206cf41b6306d9c1b3b3a907da41f2272a07dac18a21212e43ad2a462a6c5cbb23ddac16f016fd9ec85a041c3a06f95cb5b99ca9b95c8db8dde89d40076f01bff3a607d981d7a066a4b842ac1cf947576d72d07ab41afe2be075f01b240c1bbc06ce9ca843a3140076ec1bfe7419a82e00aa073e018a2151d1db1cb01afd (cond (Nat.blt j 28) 0x42e41c4ad1dcc020282e07adc19616fd07bb41d69067e41d7b079b01eb3365075f59c81f7cb5c863a05ae6d7720e8108aa0b981ab2075bc19a30b62b100282f079d803fb6d01075e45f8407ac41ee90a0c1bd59b5cc83fae560166d075d81e6707ab8d81fe83dc18ea074b01d72626079942ced769ce81072b41ab8079dc1975070981c240628dc81df00078dc1de417b33e075d81a260bb0b807f00d9837041e7f781e62068a82c01df8282d41b7e06df01b7a06de1fd4036a0d817e87ae281e7a4be00cb95705a00dc96604acc9182fc19a4065f0527f0c1a204a854197e96c875a05f9d2bc1b2e06a981a81aae064fc1ebb001f68075c1f900298c80107af41ea16206b33ce41f94007e881d6e7e2173062e0824db419fc7e407a80f380076ec1f6517233500a754107fb295241b96ca5b041f7e077b41b6d7a4075a81b6f7be067e803b720412d3f037218a0107ecd7e46062cae57292c10ec963804d9419f47b8079e0700b6534040372d801062b0016832b06ff09c019e107ac41e75069e9a9daa038436e48601b6dc93a05ecc3fb6da0100c9c18ab43706fe09b15b89c41de006bf03067b436e58e017b05c192c07aa01a75069fd1bc1e3e001e320086320041eaa46d069cc00788958819bb069c81ea9001dbd06d8dee81e2713f32200d9635041b2c079b51adbec299cb83066e418a5 0x1001fb2106901db8076d81ea70c192a076c81ea54b4073bae9f712c106be01c6607adc19b5001e7b076d01ea5076d8a8821a21bb5712a0060f1aa89fd9801938068e98dc1db05b9001cba076d41801f2507bb41db376f07a901fe548e0ca84183595dca4a047e4007eb50781f23076c41ea207bb4197707ba46e0dec1db336d06cc018274f31c332900a8703041ae506bb42829729301c41fb1060a1a9c007880029d914196ca74a05e902e590a01001cb2601efd076ac1e7c37536706ca81ee57671b22819c18fb0a0f81ee7065c5cb41da92e30a0a01e7a101823382807c818797a2b96ca4b053fc1a280d96428041d711ff1b4001caf541ee4065b81ee27641af1c19002e59401077bc18f707be41da7079e01fb900ca845041ebe076a19f19f4182e07e9c1934b5ca43a06d71d0e810709761fa92c17387e74fa4fb001ea03c283507af8196872407bd0db01d700688030652c807d98ac4bbc1a2206aec1d7807ad98c82fedb29ce812b9001e7e34283307af0196672207bc81d6e067f819fc076801e7107ae85b8da81da213e7a4149b84859901d365fe630fec8649058d9fcd8e0036e54810731e55ef0608018f2075e81e6d0bb072d81ae107a817b9788197e0e3621070b41d60ea7fc4b04187b4a90090a0bc1eb806589bf81eee075a819fa075f01e6d1a33663382e906bec1d727f4)) (cond (Nat.blt j 30) 0x1078981a3c065b01db6cb7fa4b07b7f2e28107a8c3b61960187dba4a061b6dca81fedba09041eea874ba0b041b2a00817fb729241076ccbd18982b4007aac1fe0181f3c0c1b315a1101eb34e22fc081a7b069d81e693e506fa5efc507a8c1bab3250799d7d4007aa81fbf141f3b00fedc505380be95fc1b2f0a1d41efe066a02ddd91ee41bf7069801f74071f435fd0788000c1de107ac81dbd076fc1db75e60659418bb664edbfa8b040077b41fbb3a91e63548c32f73374bd401eae081f3107bdc1af406bf1ac41db50a0e0cb1b73807f80281ad81837001fba077b01ce63a831488237c2f64bc07ab41ca3065881e6307aacde81d321e5069c03a1eac1c2152a33b061a9ea4efdedd1c5be81836060882e438002c6ac790e9c1dbf2ab201f2b08183f06194e85acc68c9e9ab01cff00287807cb81a6e7a307ca86a878ce981faa07ea01be7079841bff069cc1c25070841abf0e4062a06073f89d5aac193007ab41cb90818302773bd1a23673a00e3001ea20738c7895e0907df41ba207f8dface94287707cb41a6d7a206f981e6006af852747e6073f419b5069c8de01ca00709018a71787bf07ea41faf06ffbb27ddac10ec9538041f2307c941d2d6af0b40b9b3dc72a042f85c4006f881e3c07ca41c200628c5d05074ade901a6907c8c6949d08cdab42c84c5ec1bcdfedbd09d41c600bd (cond (Nat.blt j 31) 0x10ed9638041ae6001ae907a981dc1e3507c98286f0789c28a6078cc1e2f078ac19bd066ec2a019b9065cc192f07c88186f077c43b65960167f180329d1015b76b1edcfa8b041e387e5060a43ae50a010a6061c418b196da74a04d281b65001f2d071078b419b307ad01e2f07c8028630789d8b41e29065b41e256c1fab6ab076dc5101dfd37c7bc06e6b96e000edc4204037290413c18ad0b87f824aa01f67001f2a06e6a8076d0031cc941077841e2b07bf028650a1f019b1078a419af07be01de767607ac01e25065a41e215c1fa70a0fd4078c72bb71e8100dca7104e6ba181df506cf803699141feda7090418a70eda658042c5fcee571cec107cfc0066078a81e66063f8183e06588287d77d85ca42a041fc3fae4a010edc858041f390628721b5d2c106acbb6bdd2c172f0ed9538055b257690a81001ff8141e22078f81db2077e819a007a841dfc07bb41df2063d81df6064e82830060e0dd01b41b3106ce4287577507876d77407cd01f2a061b01aae7e9179da6f74b0418c3b724e01c9da65a040697fedca7904dbc37290a0106cac00788d7077d41ee60a0bc03b2e84100fedb5044077c41de94faebdd2c1079ac1e3806980ff41b27feba70904007fb12341e3407da0f07afd3b8ca0b081eaf066b1107ca81bf506a9c1e75001dfd44d94196f078a41d7d62bfedb749058a41e67 0x1078e8506cc81b370a30ed65380419bf5c1ba6699771ca8195dc72a05afdffd7ac28b3067e44e41eb3002f819ec07ee01fb6069886068e01a54441ba35f32d6f000a1dc2f42e920798c1f6a57900fa74507b73e9ec10dc742804a8c1e7807da428aa7419c1f33067a028f507bf5bd81b2f07ec82413141bbb001ea53ed067dc3b6dda01063fadf72928128adc00a1c82d81f7207dd81e7407d9428a66418ae73d06106dec1b7d06a86ec72a065b71ca8186dc72a065b71ce810fe8658056bc2941fa56385e600edb860618f10ac1064bc3b6e560195b863a040079e02b0286806ed4f801f3907506ae3fb72824107b89a90361da81c6e075f5cc81eee06eb16ac1b2007e8c1a2507ab65b290a81064d96a000a3801e6707ce028a1066b41f22066be1d3282c107cc41ba96a807da1ac61b290a810636e36b40a1c41a2533407e8400a1802981f3356207ae41ea6079e01e6a1c28bd7b40618c381ed41f6a07de01f7c07dc803ae4d0106bcc1ae506be8780183a07ba01a81827071b01c68070f018e3061f7fb69d24134197cfeda409041b7a37596da72a041ba30c962180400a007cb41e6e67907bec19ae0edc768041e3d07cb8286f078a41e2500fa845041876196c721f692c10edc8680418b6066a01ebf06bc41f74067db71fe92c10e4ebfdc8a040078f41e6b079e55ac19eb065c41f6b)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x41d25062bc19a6b9ed76a07b67ddac17f6078801da90e3b96d72b04d946572062e1fec193107093f29c4241fed7109041baca82d71b05fdc193c0bd101fad95da64a041bae003f08d14cbb6bddac1278064e400fa0af078a01ebe0a0c8a0a0a81b6a0a0983ae54e01101ff5732068ec1f3c073f81cfa0629018a2434caed76a05d9c1df67e200dc72305e9000a2c03d860a0801f2906b99cc003b21c4107ae4282d0a0856c61fb712813ea15d8c1d3f7be00dc42306e4f10ac1003c41fad0a2ac2ec282b07b07df96b43079941c6272b3e772aca7ed4b05be01cbd078d83b5ce1cfc1bf1074ec1f790720a407ec01a7a6f00a606d064b83139072ac2a8183007fa01b2006d941f33001fab0ef0790b90a0a4b079ec183a0e80a0079c41ee107acc284292420307f844b5cf41e6106f98286506d3bc064b5cf83fae5a010028a707ea41eb107afc1eed07c801f7a5a906cec1b2d06cac3ae58e0106498407cbc1b6107f8ad729ce81130739c8da76a041e3c003a41cb00c1927067001837061f41fbc06ca0007e8c39c1caa062fc1cae16d06ef8ee4187c735b3ca72a041be75e41241f007ea81fb806206cd0192406f06306500287f07ac43941bc1f725a10a4802bc1ea307dd01c260a2d4fe4180389a079aca0682c18bd07207cf819eb1f2c87fa4b041f6d20f8c19f00ec862807b7f21a81 0x1001e6a5f5001e69065c40079a15b401a117e001f6c00cba870400a085ae800a088bfc00a085bdc007d9c032e9dc1001f6567b001ffd7b700293177f0029323f60029310658800a4c1fec007decdb4007cf929800a4ad8b4007dfc031d9141001f7c00c754504007de99cc007de4021d5141001fee571001e2d063880078b558c0078b002550881001ff9061d8007ffc3dc007ff9ec0007ffd59000a1901e261600a1a81f7306cc0a07b00a7205041f2307cc4286f06ebc1d3e06ed01d64075ab2d94ca41063cdaa56bc18380718418391c029c404106fe121403b61d41544c05896b81df10eda768041cbfb684241060cc9004e41f6c06ca7721c424106fccd00dc873041c81e35640369c8c100da716041b32769da81060b43b725601862da1b056904981de3ed8fa7b0400a3a81df613000edca2041ef307d8828657c283f06dfc28370a0e41ca0078f403729cc17360a3d018fc5403b6e4810659c85e9069bc1a6d241fba07dc018e122c074c81d2e57e0609c19af070c01828060854901bb806eeacf258a8106094037218c10a2eca0ec081db2343a8e07ee8196906ef113c0078e1a0a0e81b7ac8ed76a0727b5da8144192c12e536ecafd7b041b3d076b01f720e6004981dbd0a306dec196407da41ced0028bf077ac494036e58c10a0d01b740a0b0282e5e0069981fb107d9c1d29) (cond (Nat.blt j 35) 0x163a00a4103041ea5560281b6407017c072e41b3e0030a1f81dfe645ac2969072a41e9cc41eb436606d9c2ec2a7e57a0a59daf0cfc1b630edb93805b8949401690a59c1ca70a5a41ca90a58c29650a1b0282b0a09c1ffd070a44a8b16116e067b81efc078c01e2c079901c790a6bc287c07ac81dfa06d849b81b652b30eb653804259082011bc0f100eb86407723e9ec1632079facf194a8193b652a0418fdebfdc6a07aff6a28106c9ff69082410029390a1885a81bff0a4f4293f069a43e41db00a1c03c02872077d81b71069b41d840a2f01dc6cc1ea4071b5ff83b618e0186da75a0400a1bc1df3069a81b6e0a8ed1901ebd06dc81ea16419ae06c9ae7b61a81008abb6ff2ac1008a3b7f2e6810089bb7f2a6810089019fa0088c6c002222210088419f9008807cc01ffedfca8a0401fdedfba8a0401fbedbfc7b0401f9edafc7b0401f7ed8fc7b0401f513b007d039001f3edfca7a0401f1edcf76b0401efed8f76b0401ededfcb6a0401eb12a007abb7f1da81007a3b5ff12c10079bb73dd2c100793b63dd2c1007881ceb007846a401e0fedba790401be1b8006f7fb71d241006ec6b001ba137006e7fb61d241006dffb615241006d7fb728a41006cffb728641006c7fb71c641006bc1df0006b849001adfedc7090401abfedc4090401a907a9c01a8fedc10904006fe437250e01 (cond (Nat.blt j 36) 0x5ae4012506c883c048c1afc0f306e901a3b06af9a9c29250a4858982abd0a0c01a41eb90a5f990edb85805adee371da810027370629564f8005f82ae80a5f81cbe067cd60ee075fc4076fc2b96b96915903e0186c853a71b041baf0a8cd98028b007d9d94e9c2c15a7060a4017b0a5e41cb94c2a9d84297b072eddd43ac1d7c08bb81ab10ae0b906dd419ed36a073803a01ce86bd07bf029bb07706b43e22c003c920a90e50ea5e417a0a5e01cb80a5d8297a241bee079a41e73072fc1e750f50a1882a79061a419ff0e80a2cc2f42e02d8287f070801d2d07395be01c6e57607dc1c8c2870068a818a61c1efb076cbfa76a057a030625e91f26af96dc74a04eb064ac00286b068853b72b043b614e01005d029740c1e63303916f829700ec079bc19f90a1e5bc81f6a079b4283c071a1bf41a240628028c2fc18630b2072fc1be80ef0e20a5c81cb273a27662d00964260428674a75e33a76a900a1720a5c028a5078941802072881ca006185ed42941b6e0028a406e8c5c4296d081e3407bc819f60a3b828765600719400a28c1ebd06df02836203802aa357f07ae41e237828b91700a5c01cb00602210a5b01b0cc860a1d41c64060e428a9081bf6433001eb80a2881ebc06dec283516f0a5ac707889d0a2e02fccc450a1d01c63060e028eccb8fa7b041a82a7f079c43e025504201 0x403b69d41da7fc4b041af20a42fd001c3f06cedec401620a6b01c2e0a6a829e20c4cc1deb07ea01db30a5c81c6a071c01ff60a0d8283208287c2252bc0649c00a784286f0a5801b65077d02c02a02dc292e4742a71ca942d400630edca880431382220a2cd4e0292c063c159018a9076c03d4296f2a518a8c282f0b100fca4504013d0a1ac293c077c019220709d2b41f7d077881dae0a5b452a10f50b10ae00db87306e9ff12c1063b0282bb86c42b04007de41daa0a5a49fc7dc3bc1d780a1cc3fcacc06cb0a89003721d417ba1ee441bed06fa418e32429b70a5fc286507fec283b0a4d85982a7706ee53072ec1ae706bb49ec8c82a439003f29d4196d843a041fe90a5e618f1cac1141864063e47e0036e10c10619803b6e1010a30e307da81b38075d436e90a01004a47cc28a427e00906f8428e213200dca75041cee079fc28bd081ae463006ba83ed8d11c41e48fc040706efc28e0073b52fc1e7e13006cb43ed7f0790c06af53bc8f88991c161381376c607ea41a28062a11e99c19076802bc5f82a2510283b0a0c436990a01ca6f74b040353b029a64be677fca6219059dcb6ae0a2c01e81ca306b8402c0329d0c106ee428ba079e064e912a06c9c3d57d83b71d201079bc1e09a9286dc74a0418a00a4a01fa707fa41d660ab8018e963e0a6843b81b01cee862dc1b05b12e369da81))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x12600be7a5073ecc84036e1c4116c13e753c40b043a21b71d681002981ebc1a357c0a5c1ed818ed07ad1ee04e41e284a40f40e6001eeb0799c1e6106599e803a42e40581a970740a19428ab0a1f46c0297e07598293407ae818c1b37081df21429b1001eb91a007ba42a6c874c40b041fbffca74090459019620f006f80394384d074b178429e2002801c120660a29c1d620a4c01eb606ccd5dc1b2d4c28790aadd5e82861073f4297a17d0a2ac297c0ab945cc28391c4d44dc3bc2a65078f01a0180369d4e01074bbf1d4ca410a1ac18eb0d85218041a2a2c5273082a7e2428e05730648419200018f896b853a041dfd063fc288007a06a3018028a1074f0292a07ac01b2d655c41b273428730aac55d0283b073dc297417716d0a0cc1d370a32c70ed9628044170074a02aac0639818ef85db72a061771ca810a0a01db30ea13a0a2b832ee063cc007af01e38078c81937063c82e83b6e5a01001bb196dc75a044d81daf17e00c7525048b48b8029d48010b10a6c81cf6002932067f518818bd0a6c42966073bc1bab0b013322b076b00540329d1c1785842a370a7ac29b50a6cc28790a0bc28270a1d41c3f1740a5a85e82af60a5a01c3716b284fc1b2107ec41dbc0a5ec1c73071e41fff0a0fc283b00fc875041ba6068dae1b712c10b60eb86580498c612000d874304aac3c21b69ca81 (cond (Nat.blt j 39) 0x41efc1bf0a5d86c41da807ce01fea07f801bab6fc071941afc6e90feb858042a30069ac6bc6c6e3b5da816e80a196e7aa1681776067e8007ca02c81d01d7f7c2a3d0a8ec1d7d207bc28610a0ec1e20077f019a31261dbb8ec83d81d3318297207be01c710a113107f986946a029bc07086e8b706c1b87dc4b044803b6e1a01863ba2b0401b007bec9cda0a8d81d2e541bc28c1cae07ca41d7f07cc46d41fe107eccab06a1bcd5c1bd04d068c2e8794bf82ec3a1dc15b82dc0077e81b81d790a20ac06dbc1ef21b60a5b01d7e07cc01fe007ec8aac1b79060f86884a50a01da22ea1a64700180a8d81d7606d075e02846b82aa4446f82af60a6d42971071b82aee07efc1fb707ec41c6a06f00fca7704296a12407cb8ba01bad08183c23c42606d946904bd1b80071a0296907cb41bb006ac46901faf24312c0fd2dae95887bafc76a043844a4007cac1baa2a606abc1fad0a8c028ee0eb31d81ec8036e9cc112b0eda858043b6a12012baca85329041fa16f36e4067edd0b042c1185e000b107180296107c94a801aa917c0a8a83b2a120156f0ff074c419280b966f6f056d85db74a05d0f042c1067d848c4845d0ad028e50e2a62dc1b06eb71da81735002ac80a8981d2a0a7e82a24741ec5f81ee90ac9c6a01d6d0a4ed6c81ee1074a16881a81b3e7b71c6881d3a0a4e72dd486411428e1 0x10a6fc31fd2a873606f881c2206fb01cb206d17b0a8bc7c06c0d841e2195dc64a04006906ca41f7f07e8c282b074888a47f01f6d070a11f4f0a2887c87b86b994f1cac100ca71305dd4206fa01cae06d942a2b7300a4e85cc2aa80aa9058d795ae8012e07df06ac1b26578077ac8e81cf70a8981bbb6255ed33c06698613717d0829390a4bc1de1121006b05f01cfe22576d0abf82b281f8069d618b1c6c1962c71b0657618a810fe004a41cfa2217695e86201f485dc64a041df6076ec1ca5102aa1069c298b1c6c195ba62a041d7d7700a6a9dc5ea049400a3b02926078f4197b1ad85dc42a04012356d07ff403b729813280abdc68430a4b429270a7f82b610728729b5d2c10e0001f3c06fdc1ffa0a4ede8850a4c5da08a2e5b1d2c112a076f02be60a9e16c01af11819f90a1b89d8792ebb5da817a7dca6219042f1807ec597b068000eba840431c1973001ff40a4d5df02af507cd81bf10c1b302c3aea1601003e003b2a10106e996d82d81a2e065bddc43b214e010c3ae14e0103aff2a2812e7cafd76a072175d2c107f8c00a485ce06f01f2c06f9c1bbf071bc1b260a7b01b2d0798842c1a27b9ed85a048ea14f5cac11ad03f71c4241dc8f76b0614f1c6c12f500bb01f2f0a1a028aa0a1981dff06b88283e2210eba768042a650a9846a428371ad0769429c3b72a601ebfdcaa042972)) (cond (Nat.blt j 41) 0x41cfe0bf0a7fc28ee07ab41a301b31a30b300313e070844b42b403f29cc10ea0ab983fc1fb30a99c1e2f0e30a7f428ec07a9c1f7b068b88c06c46842bc1dbe0ae005b029090aacc29fc0aebc2ba307e881cfb077a419e407606fec0329d1411621fc0a698297c12a07de41efd07cacbdca741905ea898429f867ddca41090440ab902ae2078901de82eb6aa0eb8638041f7007dd00259490133b5f8069f81e677fa0059830a7d81f7c63d073d44f47dc4941f26077d47182ba90a5dc1ef80a68440700aab41f82b7d066f81c41bf50778c19b30a4dc1af3066f019ea07db81c8b981d0ce88c85d42b042930001f09c02b2d074b480a8f81e26261063902ae10aaa47d40371d1410a3e029740a4d09b8da82075a028a60a9c01eb100588297d06c06fc4485af4fe3f729d241dca7409041eae0a9b44903d81b8cd329ff52c1c86d42b042929004f41d49a41d260a8d41d2e0a0dcb0aae82aa20a5a028f20a5881a3a0a4f82a3926800eca86041c61072edadc6a42af506facda0cd08b030a5dc296d076277065b0d8c3c8fc8cc018ecdcaf74b051a4013a0a0d029650a8d81cb96312640ade41cb70a4ec1c98cc7ec7881bed00ca703041e71127079e42bbb95ba63a042bbc96dc43a040298c9c15af0a9dd8869c2c1070e01db40a988bda1b710a8106590dd468801330a0b41df007e941fa1 (cond (Nat.blt j 42) 0x41fbe0a9f8cd8ea8039321e346d5a25817c2ba06bb02a3907f8c41e90f7b9dca7a05ab4e8c1d2f0a1f129c19f0fdca409042a613a707e8c29fa00f21a1b21951c2a3406ffcadc2a3607ec02b356a8dbeca6a05aa82a7b062981fa30a8fc19ed0a1d41cfc07498cf88c800903be003079b000c2a3e0020abd004525541ac0a0901d790aca42af10b0c029b50a6942c340aa98dd1a94d85a88fa429f50050ada00182aa60070a99c01c2a6c00c07f9c02c1fea00a0a2d40249fc02c68c1c3200a1a20ac0091a1070b802468003b29d0100717e0eca758040145f14a00105ec3b29d2010020ad80026b344f84a83d42dc1e350abcc2b3528c078cc794e98307eb89c89c42a2807fb01e3a071ac2bf40a1f028740aecc2a2e0838018fa2fa4e40708c9887b54b00081fad0a89cc0f40abc81e320b62c4a41e3407ef428f607ad42f01a387a34671bb1ab0bb00b0b5284a05984d47942a380c287a0a9c01e38243b02a260a6e428f507ac018a8239ca75329041cb00a88c01741429f6243c42aef078bc1c232f6126078c4ba42b2d0eca9380458c1c260b21c2aec13907ee49989d41d2293a742a043e9d0e01071e01c6c0a884286d0b90a3c01eaf068c82d46d40170143b42aeb078ac1bff2f2122078b4b942a2e1600708c2bc400fca71044d41fb526226107cd42ba0082beb0a1cc286b0aea82a25 0x10020d70a3a40118075ac010c0a2ebfda7a04008d309840082881b3b002101e740020adec00a7402a9b0a8a8fa400c8802a6e3b29e810062803ae19810044c03add90100307407323300306e22f00348fa8018b075b00141a41d6f0041f506c86eca4a040087cd7001dc1981d4a06406b1440700a2e81e7f4e5068b82b330600aa817901fe007f901ffa0aae8dc8f980181983b194e010090a8800202a290070a8b001c1b403b1d9010060a0a001819003729d810040612600030a0880082ba0001b01a580673472330aa985092dc1a202c2a722a7073fc01e359806c10623e31af0e0a2b41d6c0a6f16ec2b3c0a1fc1d2400ed76404dbc1d2f2261f6124078cee3729e81007801a550c03f29d0121ae01d3a074a898cdb001be3d34581dadca10ae83b290a01074d90dc1d2807598b90da82a20260082b360609c1e2e0a1cc7b47e08f81d320018950a79429af0aad8d9800603de0631bb1060a1fc1e684ae067dc2afc00ca403042a6827d073d42a7c082bbb1660a7f5ac01fac0a88c02d6ac1d60075f828f207eac89c006135d0c2b3b0a7a43b729e013a6163074c81fbf0a1fd6f81e640abe003df386d9b29921417d0ad8ca9c36af3a5074c4287e0798d2a419f20abdc40a9916a01fa6))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert c5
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
