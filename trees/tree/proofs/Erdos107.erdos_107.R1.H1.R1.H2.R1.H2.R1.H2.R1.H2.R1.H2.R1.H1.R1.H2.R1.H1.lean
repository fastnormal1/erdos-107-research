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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,true)],[(292,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ff09871080400fa098210804012c094210804012a0642108040128054210804012d093210804012b053210804012904321080400b200fdcb40400b000edcb40400ae00edcb00400ac00dcba60400aa00dcb9204012200dba9404012000dba900400a400dcb860400a200dcb840400a000dcb8204006900ea97504007000fa87504006e00ea87504006c00ea87104006a00da87504006800da87104006600ca87504006400ca87304006200ca87104006000ba8750407802ea1c4101400da9610400bd00ea8650400bb00da8630400b900ca8650400b700ca8630400b500ca8610400b300ba8630404002e6180100e0af00a986204008600b0ac00a98600402c02e5d90100900a97640402002e1d8010060a400a8764040101a00261d90100000003c10650098762040180372d481001840261d5010000001fc100dcb42040700261d101001d002a191c1001c802a19141001d002d95141001c802995141001c002595041001b802195141001b001d9504100c0098734040068006543504006300c872204006100c87200407c4009872404074000007c100987220406402a1894101700a862304058021d0941017006542304048021cc94100600742120401001d084010000002bc1005421204018028c84810040073212040000006f0401cc840100000027c1000008f040000005f04000013c1 (cond (Nat.blt j 2) 0x401f60fdcb480401f40edcb480401f20dcb9480401f00dcb8480401ee0dcb7480401ec0dcb6480402079c025e00754370401c29001d509c100507c00975450400c1f0021d51410021f1006e47f4261d9201008e02ea55201006f0372e4e01006e8372e0e01006e0372dce01006bc7cc261d8e01006d0372d4e01006a026194e01006c0372d0e01008a02ea50e01001947a4261d0e010068026190e01006a0372e0a01007f83721ca01007f07843a61ca01007e86fc3661ca01007e06f43261ca01007d86ec2e61ca01005d46e4261d8a01005c026194a01005c46d4261d8601005b026190601005a82618c60100509843180400dd00307400717000917f0090a700742070401c698025d09410051ab0060a20073207040106b00146b40106b800c6d00086d401b817d098721804013409862180401aa0dc42180401a80ba42180401a60d942180401a40b942180401a209842180401a00d6421804017e0c6421804017c0b6421804017a096421804017808642180401760d542180401740b542180401720a5421804017009542180401750db32180401730ba3218040171098321804016f0b6321804016d096321804016b0b5321804016909532180401670b432180401650943218040163064321804016105432180400e312709876080400be098640804013e12309872080400ba0986208040 0x7e9d0ca4100687a9d0ca41005ff69d0ca41005f729d0ca4100df6a190ca4100597dd90ca410058f9d90ca41005875d90ca41004ff1d90ca41004f6dd90ca41004ee9d90ca4100dcc485d950ca4100db7aa18864100daf6a18864100da72a1886410038fb2e9c24100897b71d824100687b71d024100693b2dcc24100cff2a18c24100cf6a190c241004971d90c2410048e9d90c241007effb5c8241007e7fb1c8241007dff71c8241007d7b71c8241007cfb2dc8241007c7fa9c8241007bfb69c8241007b7f29c8241007afb29c8241007a7729c82410079c1ff2e9c8241004f32e0c8241004eb2a0c824100c842bdd9504241003e79d0c4241003df1d0c4241003d69d0c4241002fdd90c4241001bf2e884241004eff9c84241004e7f5c84241004dfb5c84241004d7f1c84241004cfb1c84241004c771c84241004bf2dc84241004b7e9c84241004afa9c84241004a769c842410049f29c84241003a7dd8842410039f9d884241003971d8842410038e9d88424100195d9484241008e83fb72e01008e03f72e601008d83b72e60100ab83faea60100ab03f6ea60100aa83b6ea60100aa08b8372ea601008b03f72e201008a83b72e201008a03b72da0100898372e1a0100890372dda01008883f72d601008803b72d601007f8372e5601007f0372e1601007e8372d9601007c48d4261d9601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x404b2477639872a0404b0475539872a0404ae473439872a0402f5a72dc1b0402f3c72d71b0402a5743ca1b0404a5862a71b0404a3863a21b040467539871a040476536421a04047b4a1546321a0402e5721ca0b04033da72c10b0402b1842a70b0402b0832a70b040473861a70b0402bb721a10b040239643710b040471546320a040275fedc9890401e5fecba79040467edca869040465edba869040463eca86490404611bdcba864904046343fda8654904046143dca8654904043f1edfe7654904043d1ebec7654904043b1e9fa765490404391e7ea765490404371e5da765490404351e3ca7654904043342fa8654390404311bff76543904042f1bde76543904042d1bbd76543904042b1b9c7654390404291b7b7654390404271b5a765439040421eda86290403ff17bcba8629040179ecba429040235edc8429040233edb8429040231fea842904022feda84290403f3ea864290403f1ca864290401b8ea754290401b6ca754290403ef3eba8654290403ed17bf7654290403eb179e7654290403e9177d7654290403e7175c7654290403e5173b7654290403e3171a765429040139cba63290403bbda8632904017aea753290403b7a865329040167c765329040165a76532904012dcba43290401adfe743290401abed743290401a9ec743290401a7dc743290401a5cb743290401a3 0x10179ea1b1d2c1017a61971d2c101096d721d2810108e5721d2810178cdc5d96e92c101786196dd2c100ff65ae1d28100fee56e1d281016ed6de1969d2c100fdd5ed6e59661d28100fe36fa1ce8100fdad321ce81016cd952e8ec1016c5952dcec100fc252e1ce81016b59529cec100fb15b59261ce8100fa95ad5261ce810148952618e8100eef213b4ac100cc5d97b0ac100edf613b0ac100ed6e13b0ac100dddd0fb0ac100ec7613a8ac100ebf213a8ac1015cea1b9cac100eaf6139cac100ea72139cac100e9ea139cac100e9aa0f9cac100ddddbb1ca810159ea1b70ac100dfee1370ac10159d95370ac100df2e0f70ac100cf5d0f70ac100ddf21368ac100dd72135cac100dcea135cac100dcae0f5cac100dc2a0f5cac100db61371ca8100dae136dca8100da613718a8100afdd9728ac1014bd95328ac100c9dd0f28ac100a8ee9b1cac101496a1b1cac1009fee931cac100ceee131cac100ce6a131cac1014859531cac1009dee8f1cac100cd2e0f1cac100ccaa0f1cac100cf6dcf1cac1013d25721ca81013c95321ca8100caa0f298a81009fdd96e8ac1013bd952e8ac100b9dd0ee8ac1013ad952dcac100bfe12e9ca8100bfa0ee9ca810138a52e1ca810138152e1ca81012f61969cac1012ee1929cac1012f59529cac1012de18e9cac1012d91ed9261ca81012d11e55261ca81) (cond (Nat.blt j 6) 0x170eafb710c2414e4b96dc4b048a5584052c43200edca5043fb6a2010feda98043f729a010fdca88049fd8a53b440fdc71805300c721104be56ad142517552700ea8dd86f06d83883526096a95890884d84578189011e4ea46d55fcdd43846ec2ea10e012f22261bcdc8e76b0528ea77196810fdc848043f721601edc62090610f1cac1854c72b0569c2ea152013fea85c62b0426148601013dd0ac6d45b4031c84c137cedc2109043f71da0157a2e8012cf727fa2c1012bfb67f22c1012b7b67ea2c1012bfae7ea2c1012b6e7fb62810129f67fb2281012a6e7fb228101287a7f7228101296e7f72281011ff67fae281011efa7f6e281011ef67f2e281011e767faa281011eee7faa281011e6e7f6a281011c7a7f2a281011d76e7b22c1011c7727aa2c1011c76e7aa2c1011bf2e7aa2c1011b6e7b722810119f67b2e281011a6e7b6a2810118f67b2a28101196e7b2a281010ff67aea281016f90ff2772e281016f1696a772e281010f6e772a28100eaf2ebf9ec1016ab2a3b5ec100e9f2ebddac1018a7aa3ddac10189f2a3ddac100e872eb9dac10188f6a39dac1018872a39dac1017fea3b5da81017f72a35dac1017eea371da81017e4dd6ea31dac1015e6e721da81017d6a1b9d2c1015f25b72d281015ea5772d281017cd976e1281010bed761d281017be197292c1017b4dedd97292c1 0x4029c80c100a721304029d084100a7621050efb728824106967617e1200bd0fdc958050d4c6355ededa210907fa8842415868c1a003f721010680ea17807a0fb9518043f61960106406a95c621a056f771ba8ac1864da2b046e43f71920153c5fa643c72b04037c230dcea76a043f7196010114a920de4dd4a9500ae369427111dc0329c8c162cb9ca75a04f9c300a88db92993a09f12442e550e010b95418042e8f90ad81f17a89f2d3218e81015a85f0a2ea4a24b87266205b85b40965218046ac5b503d7b514859ee57292c175198e90646e2725a10e9cac15255ab2afb96c74b042e54c60106327d0b35bf331b5c843a04017547b6390fea76804d0ba3b8381814a0f3169805db3616f15f757346f011e053683643602740fda768041f048cfecfd5a0b926d2270fb9548041a2e72996814c053c16e4744aa5f25aa5a617e1605e0419a8196d7299281b5ca84a0402a108c132bedca429042c84d9636e5b292c143557b151850f49dc8ea7b04eb03f721a014fb864c72b040643a72b048f93e00463621a70b06e729da81edca70904052d57b16f5b15e314453f43d43b0fec768043c372b9dac13671d52c052a13c52c4ee63c57816c5ae5e0008542205ae7b7218a412eeedca629041d43f6a12010fda858043f729e01383ee596011ebca8432906a171d2c142b3b7098430804031d0cc1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x5b95b8d29d1cd0f50acd8c26150e0185ba74a061729d2810e05a00fec858042f6e329da815be93b862a0443fd864ca2b0470dc86580406bc33a6e247e0954308057ad0d88428147eec862190773faa2810dc864804063023207e4ba6f61a21440f25723f2fa9da814b75a35752ff2376b566d6a35230a3643b72b04c5e4008bc36e596016f24243e03ac6b266a6a04fe0a04725e22802e595c156d0630db9538055c05f8390cc83fb2d60163d673b64ca2b06d7190e810db643807193a8ac1dbfec6a0405f32250ac2210fecb9804032e1c41cb8ea7b07723e9ec15b756f53900b84210610edcac1864ba2b072d3a8ac10dc8438058b86f88f03f659601131013f83b510800d28c20770630130e30a837c017c5a8d48d72520ef0fdca9804295ab8c0fda9580436313e73e31201a74790fda83804ac80223a95c74b0656e9d281663dbaec7b04fe805b100a7625053d14a99e8cf01f01b01bc0329d8016296250f80a243f3abb95c74b044f03f6e5601017997915f07a82f53c13f14993b83fb6e2010fedb98043fb6d6010ef07600fdca404cd0032ea04100ba83605893b728ca4107106134029cc94100a7425041880329cc011be5fc5f800c7435047bc1ced769d28163000eda73041e403fa9d415ee5ea3e2065dc6e74b0429d8eafdc6a043d803219481dc8ea6b04062f5b55b15791b74bd 0x61529c6c11becafe76a04372152015a2c85e72b0406b86b6060f8ed9a90ef9ef83f0ae89283ee52ea0e8194b863a0652e9ce813b7edba70904fc0fe025504201416320a0406af5e56b17b70f52b30db865804036ea10100b86540402ea15813c3fb296013c3fb2a6013c2b03943f6e4e010fdb9480402ea54010ba7f56e86be47e3a616f660113c9cd9be95e2e531cec100c73250406e50ba5438041ca9531cac157372d07206d4f3016d97e94e14c1db9a00dca86058f4d4255790dba76805072e72872672453246c4ea3ac4723a600ecba5043fb2a201dbfecaa041881ac48c3fb2e201464cb8542906e769d6816320fdb8580436e50e01067db8e76b0652e18a814e6019dd9d58858ac9e4e0e573d1e910846f42b3fd1c96fd6eb294ed2f4d94b3002e8c94162c5e806707b1bc6aa07e96dca4a0401230dca7680403fb2901522009cd7ed895e896b56ac198029d8d414684243f600a743105bd5ab5b8c3fb29e015323d2d3b2884241eca432904180b1260f562229a8029150653019c06e566966726d0ba00a7321042ddbfbf7290a414fb0baedba20907b6e8ca41edba429048d08f84ad6897210f8fe8fa1a91ae9cb373fa9e814714ab1ad1ab506dd7ec4cc1b57fe5b71d281c8fea7a059dc1a0c57d10032e59410eb6c1e9ddbfc86a0405a27c8f818405b54f30ee5356eb6e96e7) (cond (Nat.blt j 10) 0x10dc9438047c653298a81011a5bc41831dc8fe7b04188b90fd9023d0b2263a94c72b06e772128176600cf5cadcdc183f0b817d33b0aa4f900ba84605d81ba04bc2a003b29d414c021508012207be77662636a00c742505ead1842f8923b6a14a4100a8545046fdc8c50b313c1036772cd95b843a057c10c1746c00cd4d95e9d0f42e84a05a86f85add9c1d10bc7c5ba4857107701cb8d91e985d0cc82854e97e0837a16907416a00d8de943a478555391c7ac67651ef00d89e9020db5002e54a356d6e500d81e892a94d97d0b932939cac1606f431e7b9ca64a05d807a8072716d32b00b8652059c19b04a656e19281cb6e74b05091ce8072367d075060ac5a4c9c1e01e43ae1960100edb870418a94f54f34294212bb7ddf5aede56d0e80a00095434043c02550c601854a72b07b6150a41eca5429051a1788032a140129f6c254c42010e41ae1e1dcafe7b05a8465e31c9441a4e1fd0064101053460c54e72b054f2186810fec5380407a00e50e042a00372a16011a64e45bca54e72b049dc8e72b0452d532a0a8154c821a060869c2c10373aa1681dcfea5a049f000b700dc8560721b9cac10dc543805bb153298a811aa01b91d898f8fb036e55201552dc9f4f944a4b9d66ad7737370072101057abb29c42411ee3036e506016326802550481b9c865a045dae72a1681dbfca8a076ffb2281 0x1270eca62190406ea72e7a83ba62017b00fec740578c187353537553348032e9dc16a467c6a821db9c99be84e46e46ea152dcac1367cb4e72b046edfca16e992817633793fb271b43e72b043fb656012e97e51b9d96eb4b0407255f717222e171d2c14641ad134188e036ea12011c4bc1fc047e0dba72805bec3f6e12010db8438072e39dac112a2321a707ab9ca84a04076a6b81bb00cba73045b11e5cac07a27687a03a66fa1211e63a476a1b91e5062d418a80f507b6e00f66ea48032e9c4165ca72a06db29d281b6ca73a05ec9f991f1281cd861752627246ee6e293ba72a043a01dc18277ef7bd5e75bd5bb54ca72a045843e42d41f4037195010aedcfe76a042a198806f47771bd37b76100a75250418302ecb9ca74a047ede8e5329ca813c400fe87504a9574a10608dfad9eceaca3e5729ca810025bd47f5b11f972754c8d1e547fb498ec006081fa19e18e93f8ea0734c89bd8c25301dbcdd418770f01b53737390619592e52e138d063dd58d5851dd1d76e79dac13206f400b96540402e591011f477a5b8009432405fed9cd8f42e548601a95c72b04384c8cbcc1c58ccee6a579cac194ca83a04a0fec9480437255201c95e72b040060e4ad403b21d412b806181fb1e918d0de1ee91c1be0856e62cdb9e74b04c9cea5dbdbedd9c9a94e72b05683a98842410b72f15773faa6812e8)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x126f26e2730fea7280773a9d281b4da73a046e4182e061e003b29cc1c4ea72a050f29ca810fec43804006085fa48b9cac68899c8e909440fc0b30a276b063b50a47dc18650fecb3806cf29ca81008adca0192807d0818ba0b15745f20bc01ffdff5ccdddc1f01b098d085f9c9888a9a125302062b418757255b15ad43332a3bf2e61a913b6ef78077666852a1e31a715ed99898f8ef8b946a18b01d41c81cdbb869836e14e01062a76ebf9ec1853a72b0418007f872e3fe07706762c063b88f95c93e21ae9d281b86c74b04182e6260b522d3320fdba88048876ffb1e8196db74a0407f47f27287e63f876c2383f67a423700cba8705dedd95ce45e05d8372a12010dca8380539d98d9a4aad4d4ded6b4cdc7ec563b1b6093bcac5ea41858c4e940768060994a85f82614c6011a685ba43a0407e0765008432204186257a3fc854b73b04dfc3729960109854080612e98e81534eca63290407e67e46fa73e0634c8a8fa1eb88a525645661703a6241874060f1bb1ad9ab8fe8bc52a8488fc9cb857a076e72c16b4bc37a638cb6e72b0616e98a8100b862104a99f9c076e171cac11e20db8548045a21529cec11048458cddc0736294f8df94f05a18a13a868c59c9061981864061893902fd2f09f86b002ea14810dba85805dd06adc88590036e1501dbae76b044f950db54380652e98a811b2 0x133800cf90f2e5b692c16e1336062bc1831b9dc86a04cdc0075064ac9c49e03fb2da012b44caccac9df81b141c032e18410dafda841a2e1b5d2c1063f018b0062b0182c3346b86b432c33b42a3267640613fc52e00197b0648418e90638dcfd895886e1b5cac1339428374061d9d886b4dc83a054ccfe4c8cccd4ec0061c1de01b8d06638acc19242710fecb4804ab0aac9e819752418fd0639418bf73b6215fd4a347fb4ca73a053c0cd5090abdcfad36a0e81062c54bcfd4bfccc85ced3298e813225b073400a632704c802e55020132d3a25b6061bb61b9cac156bb4d863a04006194196d2ab4690fb86580403eea10176d0630fedb4805a00eda770418f723d2642a12a026e6ad66f6019315818eb0628c187f72fb95d74b05043808499780fe0f3880119518dcc40371c8410fd327bafec7a0763fb1e8137a6a22b732e7f6864dc2b065ae9d281061c80060e5ecd0fcb9da948809fd0f5fac29d995c8dcad9a6a179d2c14f43ac3e20dc965804bacbc4be4186f5732e6c96e74b04b98ca03fb2560137395c843a052800060cc9ced76a12812e0278063a08bad729d28127067d210d5f8c8f9cec036a14813200fed858076bfb1e817204ea0f43b86f82e24782e8b5d843a04bbc187b5695392bd01e987cd8814d04bcf90ad2e76a168100182a7a70b52702731b3061a0ac94c80060ac1829) (cond (Nat.blt j 14) 0x1863c72b0418b60018b92cc060b5184bb214edcac11383019343c00658418e37f9062dd394032e88c14f8064e9fb1849eb0032188c1dc6e72b046b92d818720698802a108415774bb7ff7b51fefec710905dd9ee1ed8bd36e3a9ec1ecbfa7b048bee1b28ac100b862504182e4362e12e212edb4e72b0418ab4a395dc64a05df2d0f1c6c133795db43a0418701bd2bf5f2012ed78c980ab8dcc6b818ed3773767b3061bcdedbfc0063d93a8192c5e2063c9ef819fb0a30e595ba84a04bccd9dfe50a46b08f8063252400fec7504066a468062d9ec80061dc18297b93a91c3fb69a013a93aa00dca62040372a0816282c19b2061d865625687b446e062c8ebcee5eb873b03b72418ee060c8ed88001825061cded4c00edca7043fb696013a43a50feca68048b488189019ae061c887b03b51c031d894153d563a85c72b051a018ac3a93b17a83aa0c18e8060b0ec2a7721681016b12e818e4063f2977212813ac0018a63b172c3b24624f67a6062a005fd060cc1931064bc19275af6a7060dd1845a5cac04a67aa0a0064d8afcb8142a327c31cc03064c018f8063c9de98e18b12a8cfc426e372c8ea76a04ef404a472e6ea0c192867a5a6b9da76a04c944c4006280187c4a26e82ef2ee77677a2f3065988cc0369094123352d0fec74805db0336c12e3b83e63222f25a24e0062e2d7721281471 0x195db64a040066b1ca88c6152e8ac137e7e52ea2b00018f406480192c062987e948818be06ab81b97901f82881f1fd81ab0da6e72b055cd784039d09410a44ec07b060d0196c065a158019a207724efb29b9cac14b34a936817ddb5e74b04036e540195dca4a06576992812690f1cac1a64c72b04186b13863f137001922063a818f607407307c4e45b80780727ec56a06f065914e0197a1f04f8062d01aa40645ba4fe06188e4ac13b3612418681818be32906a151f85d93b25771d2816003729d8106b7b0065c194e9cac1014d019766700633347340018fd5234ff5b34a72f6533065d47ad3cd6dc62701f922e3729e813bd00c864505142463f4c0063b818fa063807a13c01a7c716c0032e6141065b86c72b07fb290a4126adbeca8a040063d53ec193752b065b419337ff06b0657bf5561e34eb0629d4f403b71dc17e200d74250440c19ad4690b433307bb5dc64a04fecdc818ac2bf064a98b8e84e88f917f90b0196053c0e60018b9063953dc18f1061adfec19c185eef72b9cac100fedc6041a7144aac18403b728417c1a12c16914d9b064c149019661bc4e4062816993a8182e7e4069c9688b9ccb5a060d256e992812ccce1b29ca8137a3ae322feca7090589d8f58bc3fc36ad5a523e4671c4fed0f1cac14b40018e91b74bf061ed8946ea5ae10e811ef064d0c5908281)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x49d89ad9e83654c6016b5010dae7219281066bd9dc067e06880e0e80e70ec6a442447f06afc1abd0e4064c01ae3062f1ed84ec8f76b041a7b069e43b2996010e17d49804e5d9ec84a04bf4197eb94c72b0402e41e81ec3fe00196f065cd5d59dc19f91c3841a693b557328394187947e7f97f5060fcfdb8ec7b04e956c0b8471e21e64f23fcebafc7b047a56b52c4de765b9d2c1d9ec76a0419a37b1cb8642904192401c954ac196f061b40065a0193c670067c82e4eb95b018fa95da84a0419c64233f5771201939241829066dc9b9db5a8ca4290630018e0061f0193a56c065a82f018707b232d008542704b068a41a270648418ef062e418ad4ed3a300ba8220402ea10811a943f0a5581af3067b419a53ef20fc58ed98419356b5063d4cc52fc6dc795dba4a05db17e91c5fb1fa3fb084241061da4ec2b04182295da43a0419af26676567bdaec76a05081a0019e70b32ac3740ad7e349af419631a642217c001922064c01872062d958819607a8323062901a2037a00cba8504684e06bacf9c197d0679418f7362063062841879062bc2c418653ad7f3060e418356a50608cdc58a58b610ee8ac1865ba2b041879064ac18eb060bdc7fd4b51ad52395db74a076fb29e8100feca507fb2842413ad669b43ca1b076d3a8ac14c1f9ef419a323a653b72b05ce99b8187cdbea76a06d931cac1 0x167a0b2feca209040067997b04f1bd0183242c5ea066c1165ba72a048fc03b6e941181b3d061a8a8d4d8ef4dbc6ae52e9ca81067ec19ef6e34a500d964404197c060a02976fb1da8107700db654048d08a82f0a068880066fc193c281ab74251356ed060acab4031d4941181a20067f0fd01924102e08c81a4185386a3b1d281d9ec74a054c819e836706c002d36fb1d6817e612a001933064d899002e9d50133737f7aa2bb54ba72a04cdc884c001930066d8ff16e81c44b0182237d728501b25067e0add0f836550e013a52b7067b5eb5ea5e9ccf4ae1ad55dccac7f0196f3343243ecedba719047f5c80187a124060e83dcaeccd091fe3c032e55411367b2d681064e83fb64e010c0061e88001a3b068ccaf2e0b1c6c133a93db82a040dbeca5a076faa168107553c01e855ad52ea0a8154ba62a06d531cac12ba46b064d819ac53b821a042bb6e39cac12f70018fd065dc19a33e95a7064d5e0f97ef36a7daac1a2d067843d43d1b543c98f479542f23ba1ec0f3061b5ebc1f0600db850047d83fb65a0117307b6d7ac2d50bdb9657610e8196d843a0518419eb6bb6a32a6065bc2e400f40ee7aa6a6068a01868658e03b56252847e98e97b0ca93f93d03d95e74b0418e31005a26aa3273750f20689945d8d899c19a60a60eb0629854a00710e80668bb2bddac1061ec0065e8f815f8192c) (cond (Nat.blt j 18) 0x58f06b0a475476062881afc00eda96051fc8b12e81b275b51204a700ed985041b7206bb8193e00d9750041fc3fb5d60173a061801abc069c00369d1814a962947a1ba6754f00b96538046e14e41a22224063d01a7e0b5310804183776b39cd6d7659281001963068b03a068dcec18790685d2c8f6ef6e716c00b87300419b8501ab6069b81a6806498192417134032e1cc116f46576e12815f62a627e754cc2e75bb212810b7d5ec84a0403650d01741a39065b43fb54e0172c00d95300427018a70628cfc0c840d9ecb6a0767a9da813ff061b256d90e81001a20067a1898193672e6c186c1760bb292940329c84113e1c1aa9063e41ae95753aa3f8063dc1a6117900ca76604bb00329d1815ff5fd6f70658c036e5481068a05a17809c1bec8fa7b0767b21a8101fd5fa5ba43b29da013e30e336b062984f03a1bd192620019715fd482c85b418633be061f4706dfdfcdfbdf9dbfcdfd700b865004188f99700d9654048fc1d02adbc479c1942a363b1da813673bf0ab063c819ae06a80f964f618a81cb86219040069bc19f5067c57ddbfc59c187706da8ac158cdf02b0032e1dc10609018fa061e8b463462461069e81a32063b81ae2249900365940156f0fed658043e3fb2886415bf67f0a3d6ec74a051067f819f80d9430805bc5b9436590e0107d061b018680db864804ed000e80b1 0x11e51e9063e41ae3523061e5ebc4d94d45bc0069d81a341e81818f8065f018fc5a10664b24b1062f870be26477a06bf01ab01e41e35a213266026121ac1c900372894100eca25057eb63b29e817ed562065b41a210698498c193106af418418757ab132531b5da64a040069b41a2f0614ad06ead2b01b271e3065dc18b933b1bc2818a5671067fc47754a8181af706aac036615c11be1bd065988eed771d28123b23d7274f9317d46ed3fd4c819355257af6b552d188fc706ae5ddc0067901b2443106ab13c95d0eb6e772168156d001a6866e1418a066c067e8cd9c4a806e9929c1b221be065c9dc128e5769d28116706bc41aa5206e46e019632362371b77234f5064c57c53ed4b9485ead4a54d908281069f82e54c2014f40e65376af57f001a64069a19a81a383326129128c196e062c01b2e5b834ae081d3dc03fb69014ad23a1e74b55352f7515f53af63a9da8176a16263c95d864a041aeb069fc03b71cc14ff0086427052dc79c4d1a8d5a10b4380186306abc0068f81a2a067b01a62067d9990196806ca16c872b200dc95204cad147c06bdd1f46cc5bc029d85413f1060e1f99f90029c84413f106b941a7d069e43fb69e01eda4329044e58cc788fe53e14aca4b11e1573061859f55881aa90ba0019b563e07b1ae0c19367b1d6815869c18330618c1a790bb0019f8068e819b5)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1001a3606bf81928062d19f928c18b6067f0032dc8c132b43143a43b0688ddd5de50062b418b106416c359e5dc59bd106b87b6ff2ac1edfca5a04c0edb938043b550e0154dc72a0553718a81fedc70907fb71c641621c70b041b3e06cda4eea0a81a82c71b040068a41af1063ed1d8ec818a153760fccef819bdedcf76b07fb729e413353343e8001a266b2069c81aee062919b818f85343600628818a847306d984572150890ad40d0b14c43b7296013ae6693ef001a7006891ac01aae063d9206bb018a253233e5418bc47100db985076e150a4106d899a8187e062901bf706b811e117b600c721504192f065ec0371c8c106cb0192a6621c3ae50e0114ea1e943aea160127a0fea85804f9c1a3d6616317ef4741d0d879818f322e3b1da8142f01a9ccd6e7b5da8106cb01b3a566064e019360eba768043b72a201ebfdcaa059c55c43fae16010feb938041a35271b8ed76a051991ac18ea019fc1abb061c5484cb44061a4186d401923019f818e4066881b12dcc06488206ae9480187032c0c0069ec1a6b67d1819a12c19215a606b4b74b61ed77f17706c841ab57291e91e85a71372661d4cd8844e01b6956a065d430f86b55b1569221b9dc76a041aae062f1dd81a30001a2d069e41a52d0197f25691df41aff5a51018ff175727157fdfcc1a2706d9c197356bedc432906e57712c1 0x4182936f37006b8c7066cffb70824175ba1e810dcb6bc06f0713d11419f8edfc76a07b6bf1ec106654da72a041bc006ec13d53c0197600186f6e50a0369068c44467066ac1835067ddb85593fb5c424106ea13cc2997c819720a74af0a9001a7b7276c182f0764ac065b56a4ed41b63063dc18f9063f53c42a93a019b90a3141a3b068bc3b71da014a85e6064c803729c410669c19f307a066d419af06e9419a30a20a36f35f30a406ae43b6a16010a54ef4ab065b80069dc1b7b06cfc18f9066d5280029c814158182a0714a7063b018f4071ac1b34065a13b029538c19a6501ba27f63c1938066b8183e4e4063fedc109043b6e1601060aae1f706c1b8dc76a043b69da0106de5290029c4041feda109044062fe1b69d281143b619601001aac4e30659218b686c1edfca8a043b619201001a68068901b7406cc018be077201c69fedc829052edfec1891e018e9070f01b25064e52f52d11fffb728a41fedca19048a92e06fc1aa5068cd2f12da18b286c14770018290679ffb72824147a001a616ed7f507006ca418b9064cc4cc3cfb67ddac10ed94380418bf068955b4de418b5063841c3406bf52d52b0b7a3335068b4a56a4b05ab069b419f3600371948136c3ff7aefedc879052c56901a7d14e94dc72a04c06da003b59501066e7b7e9da8100dedcfa7b0419b606da92bd2aa18b1c6c1) (cond (Nat.blt j 22) 0x4187d06ecc1bff0628d8201ba35200f16ff14406ae5bbd8bed7219281c8da76a058d81a6f001a0187a06ff03ec18a0063883982ad0d818b23ff069a81c3a0b56a80b10ae01bcc19b1066d419c187906ebc3e8900dca63072bb5da8106acc9067cd8a9bb5fc4006d91106446a06ad01cbf4e146d06ca019b0066b819b806ea1e061d81bf80f74231f8118d01a6c6304670d3edfecba049e07cc006ac9194fa8188187406fd819b6632069a97e819aecb9e76b0419ab066bc3d1bd6e7699281fedca690772bddac1edaf76b046cafd76a041a327e86e43c03fb2d01ebfdc8a047c1f903b210e010003f2a101ebfca8a043f210e0120381ae419e37bf001b3450186606fa07d81caf4b14b243d00eba84050e41af7065f419a1343981c616fb6f10a40edb95804b068c1fc9fe01b6263f665201b6a3f1b9d864a05093b63ddac1dc8f76b042f43fae5601b9ed84a042e210f5cac1066e802c183d06efc1a290be0618c1aeb3fd0edca980460a70a10700a394dc62a04006ca1ce01aec065c9b9819780098640047060e41bbb0ba060fc1ae76f10bc0eb965804f95ab81b3e0c1a2006f3f806cedfca9a04010183606ee01c20068b01c220b7060f003f21d41219865369ca81068001aa506ea42d019774f2060e41c7a06db56cd3ec1b630648c1921063f5bb42812d8194031c80c1290b40329c801 0x4186f1803f29941062f81c60068895f41afe4283eb766061abb7f2e28143a621a053fc6210904183f001b2c067f95e44ec1b6c067c9912563285dc64a0477419fb06fac29c18b9070ec3f29da010fca858043803f2a120106ab03b61460163b66f301835060e43e83f01bb385a621a04ad4186006bd0ff805c1b65067ac19ef0a1062cc1c352633dda5cfc207a401a7f06ee4ad01dc1bb10028018b2070d01c7c06aa01b64072b32990ca41067a5cf55067bcc069e41a7d0b2299f1094187f0c1abd06ebadc76a04af0007d062bc1c31067bc1ae7069f419ed23f130fedba7907b6ff1ec10dba64804182ebafc76a043b610e01edfba8a040076062a01c2a23812923e3f80edb848043980074062981c28071c01a7c23600cba80044981837060e48b8bac390188012506cd819bc0c3bc1c818a4070981aee7719281069bd7ec006bd01b34070062881c24067881aba069c15c41af218ca01ce5066e819be067808c848c19e6561070b81ab406aa01ec3b6d9601066ac1a6d00db861056ccfbca85f741b7e09cd9cb19b018340640f567b06e99a851841803f03f41843fc18819fc063001b4187f06ed41abb06ec41c2106cc419e10c1ab1562069d58e58c41c2b06a9419bd078066a56c9c069ac1831066fc1ab7069b55b81aef3250728418a50fa6321d8943cc3ae10e012c006cbc19bf06b))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x11325af5b0681d636b666c06b8802e90941075c81ae90ed72d296a65b6e92817f8fca4329044f8bf03b6e1a01001c7306fd41b2b7fb17e075b83ac18fd071fc1ae50e9729181ae9243b15074f81da56a163b063cc18f51da8c1ba7070b4193146406f9d6d88068a41ab70f04234fc071153d15a033740ee773061c4186b0e6b96d74b053942e407f9b8edc7a05db1fc838c0071bc1bf506dac1bf106c9dfdc5e839c18f9071ec1ae1075a8395c943b6596014018f0070a00329c88143e0688cff41ac1b2363596da74a043a41d7e67a063b01ba0064a90881ae200dc87505bf0390fdf6ebf1ec118397f7084241baedc7a05ca81afa1faff71e8196eb74a04006eedfb41afb1c1d306a31a9b86dc2b06e9370ac10ec72b3fa0fe96580690f70ac196eda4a0400b7063a41c6b16a06fec1b7b068ac1a2706d073ac1a17101ab1064841ab50f9b8fc76a043e45ada88fc59b83ee10e01062d5906bcc29182f3001941a81b780b4063981c68068981afe06ad16d41b36068a059c366306ad96a44872fe9da8106cc4186525795c005941b76067f018c4bc2c98f0c952101a01bf667e43b074a44c0fd5d98fb49899a9cf050c18764384adfedb86904280006cd01bae06ec458c1b74067e81844b42c18e8c8d000fedc5041950e04b41bf367b07498fc88fdce43b654e01009853004fa19941ba9673 0x15280768c4c019620739078c2069d81b381ae060f8193a6e87e456906fb01c72633065d9ba51b81ba046252b072a800659c78819a94fd484bc19610738c40c3a253728a814e517406cc1db81d20001c37070c4183d400329c9811bf066990801f8c06dd14901d81a7412c071901c6200d974404a069ac1cfd178ed9fa7b07b73ea2c1333b9dc74a0418c1bf007b5f3238071a99371ca81483060cc8c72e3e9ec162d4c006f21bc01a6d06dd43d0032e59c1dbec86a04bf98b0006d892b12e19881b72001c2b06ffc1bf106e941831121064cc1cb506b075d1b9c40638c182706dac1b21068fd3e47b46d01829864b72b04ccc1bbc07188cc81b7206d91ec0196606dc01c8fd10f8cb50fde98c9db5ba5eb17e16d96ca74a041a3f001ca6070b01bb606f80182e0680fe064c01cb21b1076843fc1af8065a01afc0fc73c65467a06c981af0073e83160121161156f418a46315be071816e1231de25bb5d28106400182c076d9ac81cb01271a9062d372884241001c28060a83e8192c072b81af4076d1ac1067606bb018f206d9003f2dd4106be41b210658dcc818c1a611ac06b13c2e3060fca070ec907f64db72a04036dd9010ed6438057fc03b5d981edfcb6a057efb7f29e81fca2109040073b5e9460e03207fd001bfe06fb81ba806ec818200f0064881ca4181af8073b068c193a1337a45f3) (cond (Nat.blt j 26) 0x4019706edc019606e900181ce5006070c80141ced005071d00241be900e062f003818bd00d068c80301a3300b068d00281a35009068d80201a37007068e00181df6006336007073bc0181cf0005073c40101cf2003074a40081c6d4af001cf5071dc1c3f22016d065fc1d21072d56d82dc1ab50705653f1781bbb06ecc1ba5178061bdac936919c1aad512072bcd7383680edc86804adc87109059ec86f3b9ed86a044f43ae54e0100eb95407aff71a81066ac3ad4c601c64da2b059b40071b81c6f071c81c620ae076ddca819c1926061a81aac541baa241ca633f0eb64380403add9010b96438041d7c06ebc5841973072a4e43b248c41aa553906de5a981cf51f4feda21907f6884241b9eda7a07aff69e81130001c660719c1c6a070b8186c1ef13c065b81ca4341baa060f9f3e016700dc871048435069efb63e9ec1074b01a7e074c8029d054122953106dc59f81df36ef06dfed971cac1073b019686f1071e04cc8cdef1f81de8197e6b90feb65805bc418bfb6ed84a04196c843da2b041cad6f0001c32070f8186407189752c134141b6c67906e881f888018f40769c1966073a079c1a7a06cf01862064f9bb01bf0071d8197a6ed6ee12f730065a9f81ee01cac6ef062f8035c84c106ca7fb484241ecafd7b041875779001c3a070b8186006ed13401b78063d01e87f018f0 0x10c1bf1231077848f0182f95dc72a058001a41cbb06d07607307107f06024187126a156cd6b98d419f95a626b062844061d43b699601062d91d41df2263066b08c41cfc5899657718a81001981cb806a07007c06e067d9d18186e00dc985056bd6a968899d4b18c4187d072c46b4206f8c79c7b81827513001b819c1b01e818a65aa066a07901cf84b2988424195da62a04006106906c06b073cc1cf2073901cc1ddde01a2d5a65c18a767100dca810481a84c917f070f8ad1d8194a500a73150419f100a832305291285dd8029884c100dca73041cf0edafd7b0721b5cac106ed006419018c1841ac1bcf061fd9a4fe9dc01a2557e62506fc50f5facec81879060f4183b4a65a3078a419af7717a6067ac1be10180637019418818019c1b81841a8e061f99a1cf4037288c1065d5db81a23067bd5f0a070d47983b719601063bad3258e8107f00dc961047f43b655201125769ca8116e06ee01f47b9daa18f68ac100199a6c187666017816f735079c41b6efeda7090419e10c0581a2c1fa5780669007c18dd951cb21b68ac147207381dfc02d3698072ed539d0615dd8819f75707700eb9548047890a8183606ed01db8061e01ab86fd17f06eb003b7214156f0709c691d851b01875b4ca83a041838064f01b3a06e8b23b5da8107b7f300306ff80141c2d7e00052019a6004072cc02dcc941)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1069ec1dad098541804365506016ab67dd95ea3b065771ce815716aa0ed9418049ec1ca006fc9dde536e0e8147b00e0ae0be0b10a30bb0b70a60bd0a4141c30070d1ff01ca806599ce9fd5c901c2e17a72c338060c1fa8d3196a3721071f818b256e109e468a1771ca810ed85480400b40b87724108c8001d342c2d41c680749c2e82b82a02882e41cac0b707f060b1f98900cba6105dd81a337b87e90728d9fd9f652e98e815b00654e82a46387f74a676f06fe81a767f5ecbf76b059e81d3500b8623050df6db9cac1071d418a95652959e536d8e81069ead8f1cac1002ac20c2801de44ae7e206ee81a2c002064bd6f4007a073b028c2882902942a429c2b02c19981c5efdec56fc1a66068c9a5818a26f65e4411f91e818623b406380187a4e74beb4d963a0423263bd070841bad477068ad6d819eb06fc538818b14e17bb7ee074b4e7ec002842802b82942adef4e0618186f406f06281ebc1a64068c199003fb65010fed948043fa55201201bf306fd6e7f1da8132f0b96308042e58c60194d863a041b7b068de18f28ac1062a3b7288641001b81ce00780770760790a007d0a4111b818b463a39ba91c8ea0186e4bb4b27b3060d8a5b8065061d9e941a3a5b34370678257b1ca814b6062951acae9ebc1be506fd657298a814b45a907481f85efc006b07a0a10730622c18735b0 0x10dbadaa83ae15201723101df64a8060f9c881cb0070a81c723272612099c00769c4a84803cc4a04841f81f448c3eca072bc1cb36e80698c3880372184126b078e1c85c811b95c73b041df3065841a674fe0eba838042ea14e01062b214f1cac13382683240feb94806e7b616812ff854d72b041c21001d7e0fd1240f20ea0f91210ff1230750ee0f86f979cb81c7a069f96d4707a881936064c01a604f70628036ea0e016e7062981ced854c73b06e571cac13310d952180456f264afdbf81d509367b21681003dc3f83b01d6b073c03c81d3c0e461ca01c74069e16bc19206a55a86790ab6c1a3606ad05546f8ff0400b9847043b6e5201073a11fd6d96dc0075d41d69073b41d680f40fb0e90f80ef0f20e155c941c71069d56b018fd5a50a8068cda899d9806ac698f1cac1446e8fe018f22e500dca8405ae80321494100c8321041a73070b42610420157f6eb7daec18fe0688a1298868121608ae99276696c06e56bc00f40ba821c70b04aea52e0868185dc62a06e3718a81556ac6d2e1718ac1003883ac3b8ae65371ce8194dc63a04ac40318c9c12b2002f82fc39d2e1e84fa018e27e536e8e8100db942056a51001d630758570e00e70b70ba0b30b6072e42e42bc398391af018397f358e7b16fa070f41c39070dc18257f2072c5edc196f00ea32505d89ff5cb1ffc1d2c240194c841) (cond (Nat.blt j 30) 0x45d040637c580184e073c41ced06cf5e95efbb7284241065bad8f286c10bf00216b763002060212880085cc19fe01b5c3945b8816c17517013c06113f0e6074fc2b81bc18b30eaebfc76a041cea065c367ad968147f07495ba72a0400c5a1a4ac00358182700216f53901616716e71413913413c165685a4bf81ae81f82ca101cccb49898b436e996012f2a150a412620b1264005ac5913641de516816a1664972fb060a1cc4362762a2e600dba7304af401371691624570778c1d3b16649316416054572d071f4be4182672f06b8d7ec1b2f06b95cb8d80ba840ae261edfeb8a048f91d03ae99601005984fce504d04c44b1213d4071672f606b804148e8ae41cf22600e9237197e40405944f8d4c4cc1d3713012b44b13c3c61622f51ef00fca75041abe2f56eb2ed6bf0a10a906bea176dca8185da72a048d8ad41cee0670e5233a63dc2b042a8020580d063a00202bc4dae7b1da8100612d00ecb75040142ac4c8cf80104c419720031302b2006138072880144dc1ca300413606bb800c4d41c7d002076c018bb001dad0a312c13013312d0a412712112f0f9728401e3f073ec1ce5072e41cb55ed241871727077ec1ca9612b6e769968106188990632d0f56ee2636ad5b216d3214e810c1a2fc85d72b04192626528012c076a44a42804a03f43d44bc1fc494c073857a41cb5061b41ca5 0x10020db073060e400c6919a000c695476e0031c5d5c880081e200618c0086941cfb002345f5f9c0081d630021a116a632001d732c5b0a16f16706a482f81b3763c863b72b041de8181afa85ba72a04182e4c201117917b3819c5d41bf4baec76a0653698e81065e03c4017b)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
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
