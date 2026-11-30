import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,true)],[(3021,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003f4261c4201004e829084201004e025084201004d821084201004d01d084201004c819084201004c015084201004c42cc84201004bc28c84201004b424c84201004ac1cc84201004a418c842010049c14c842010049410c8420100300fecb40400a606400edcb004006200edba604006000edba40407803b6e881001f80372e901001f00372e881001e80372e581001e00372e501001d80372e481001bc036ea4c1001b4036ea441001ac032ea44100c00edb8404006c00dcb8404006a00dcb8204006300ba98504006100ba983040000007f0403b6dd01001840372dd01001e003261c0101d00dcb620405802ea594100f00a976404007300d876204007100c876204006f00b876204006d00a876204006b00a876004006906600987640400670640098762040240372d48100000017c100ba955040740261d58100000027c100dcb42040600261d1810160098744040500261d08101c00b654104068029950c101800a654104058025950410140076541040200261cd0101000654350403801950cc100000007c10098724040000000f04021d8981006006542504010019508c100000013c100654150405001d085010120074212040400150850100e0054212040300150840100d00832120402c01cc848100900532120401c010c850100000023c10042102040000006f0400c84081 0x1006e43fb6d601007e43b72d601006d43b6e9601007d4372e9601006c43b6e5601007c4372e5601006b43b6e1601007b4372e1601006a43b6d9601007a4372d96010088c880261d96010068c3fb6d2010078c3b72d201005fc3b6e9201006fc372e9201006f4372e5201005e43b6e12010021e9007d07c4261d9201006d8372d5201005c83fb6ce01006c83b72ce01006c0372e8e01007a879c261d8e01005a83b6d4e010078c261d4e01005f026194e01006fc261d0e01005e026190e01006f86ec261d8a01006e4261d4a01006e86dc261d8601006d4261d4601005b826194601006c4261d0601005a826190601006b4261cc601005982618c601006a4261c86010058826188601007902e908601007882a5086010078032108601006f826108601006f031d08601006e829d08601006e025d08601006d821d08601006d035908601006c82d908601006c029908601006b825908601006b021908601006a831508601006a02d5086010069829508601006902550860100688215086010068c2a4c860100684260c8601005fc2dcc8601005f429cc8601005ec2d8c8601005e4298c8601005dc2d4c8601005d4294c8601005cc254c8601005c41d4c8601005bc194c8601005b42d0c8601005ac290c8601005a4250c86010059c190c860100594150c860100490484261d8201003fc261c8201) (cond (Nat.blt j 3) 0x1005cf2dd50a41005c721d50a4100daae9950a4100da325950a4100d9ae1950a4100d904efdd950a4100d884e79d950a4100d804df5d950a4100cf84d71d950a4100cf04cedd950a41003e76ea0ca41003df2ea0ca41003dcbbaea60ca41004afdd94ca41003c6ea10ca41004dbdd90ca41004d39d90ca41004cb5d90ca41004c31d90ca41004badd90ca4100c983f5d950ca4100394af36ea606410038caeb2ea6064100c803df1d95064100493dd90c64100bf03cdd950c641002ecacaea608641002deea1c8641002dcabb6ea60241002d4ab32ea6024100bc83a5d950c241002beea1c8241002b6ea1082410038dd94c824100387dd944241002fdd94c4241003b1d90c4241002edd9484241009fc3fb72e01008ec3fb6ea01009ec3f72ea01009e43b72ea01008d43fb6e601009d43b72e601009cc3b72e201009c43b72de01008b43fb6da01009b43b72da01008a43b6e9a01009a4372e9a01008943b6e5a0100994372e5a01008843b6e1a01006f03b2e1a01008fc372e1a01007ec3b6dda01008ec372dda01008bc3b65da01008b43725da01008ac3ae5da01008a43aa5da010089c36a5da01009ac3fa1da01009a43b61da010099c3b21da01009943721da010098c36a1da01009848f83a61da01008fc8f03661da01008f48e83261da010031b80021b9008e48d82a61da01 0x52c4ab18dd08681012bd4dd08681012c09bd95cc8681012ad4d908681012b11d1518c8681011c9952602c1011995261c281011914e61c281011890a61c28101180ca61c281010f94661c281011999521c2c1011908ed951cc2c1011888e5951c82c1008dd94dc82c10099190dc82c100989905c82c1009a98c5c82c1008f990dc42c1008b595cc4281008ad95c84281010c9518c8281007b7fb726241007bffb6a6241007b7b72a6241007acf8bfaea62410078ffb6612410079cefbaea6124100794ef36ea612410078ceeb2ea6124100ee32ea5d24100edb2ea59241006f4ed2ea615241007ff2e9d5241007f72e5d5241007effa1d5241007e7721d524100fcb2e99524100fc0ea2ea59524100fbb6e19524100fb32e19524100fa86a6ea19524100fa06fff9d9524100f986f7f1d9524100f906ef71d9524100f886e72dd9524100684de36ea60e41005fcddb2ea60e4100dd32ea50e41005ecdcaea610e4100dc2ea5d0e4100dbaea550e41006e721d50e4100ecae9950e4100ec2e1950e4100eb8697dd950e4100eb068f5d950e4100ea86871d950e4100ea05fedd950e410059ccfb6ea60a4100594cf32ea60a4100ceb2ea5ca41004ff6ea1ca41005d76dd94a41005cf2dd94a4100ccb2ea50a41004df6ea10a41004dccbaea610a4100cb2ea5d0a41004c6ea190a4100ca2ea550a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x403b5975c84b0405aeb65c84b0405aca65c84b0405aa965c84b0405a837f765c84b04053eba9c74b0403a9975c74b0405a265c974a040538a97b84b04057ea65b84b04057c965b84b04057a371765b84b040339530a98b74b04052ea96b74b04052ca95b74b040572a65b74b040570865b74b04056e365765a84b04056c65a974a04056a65a874a04053e568659874a040327a98dc3b040564654dc3b0404faba9d83b0404f8ba9c83b0404f6ba9c73b04053c654c73b0402fba98c43b0402f94f0a98b73b0404eea94b73b0404eca94b63b0404eaa96b43b0404e8a95b43b0404e6a9b873a04052c654a83b04052a654983b0404fe659873a0404fc649873a0404fa549873a040522654873b040520654dc2b0404bb87dcb2a0404fc654c82b0404fa654c72b0404b0a96b72b0404aea94b72b0404f4654b72b0404aaa93b72b0404a8a94b62b0404ee654a82b0404ec654982b0404e0659872a0404be649872a0404bc549872a0404ba639872a0404b8539872a0404b6439872a0404be654872b0402b3653742b0404ba2b1654732b0404ed53c421a0404ee2f676c321a0402ab765b21b0404e7a5b421a0404e8468a9b321a0404e365a421a0404e153a421a0404aa654981b0404bd728421a0404a627d654721b04027b653721b0402a8643721b040277657431a0404b3275657421a040 0x100fccfd4ac54b01ccd3fb5fc6222a90fdca68044a03f7296015f412b0ad2f356aedc8329043ee996010adba6c84b04a5351e80a964380460fba5480695320ec15a0643872b04dfa972192811c03e83ea2a6521068edc8429040321d1c1edc8729057a2e971d2c15353641e8dc8e76b06eb219681018eaebfb6681018e2ebfb2681018daebf72681018d2ebb72681010df727fa2c1010e58c2ea7fa2c1010dbae7f62c1010d58b2ea7f62c1010b7b67f22c1010c3ae7f22c1010bfaa7f22c101097a7f2e281010ad88aea7b62c1010a6a7b722810178509ea7b6e281015f0fff67b2e2810108d7eaea7722c1017f5086a772e281017eea772de81017e6a372de81017caea721ec1018c7b7e1da81018bf73a1da81018b76ba1da81018af2ba1da81018a767a1da810189f27a1da8101792ea75dac10188f2b61da81018872761da81016faea71dac1017f6eb21da81017eee721da81017e6a721da81017dd6daa6e1da8100ef56d2a62dd6c1016caa6e1d681016c2a6e19681015c65bb6d28100ed6a63712c100fdedd7712c100fd69d7712c100fce5d7712c100fc61d7712c1017aa597712c1017a2197712c1015faea7612c100fa6dd7612c100f9e9d7612c101782997612c1016fa597612c1015e69f72d281015de5b72d281016e19771d281015baea7212c100ee6dd7212c100ede9d7212c1) (cond (Nat.blt j 7) 0x1011c99cc4b91c11e19e59fcc98cb96a4ee8790b313d1b98f0a20630ba2ba2b44419ed721ce81065a6c874a06d721d2815f00dca538042e990e010b54318054ea1ca812a9fe87219040251a59a849519d1bd9c19d8bf4c95680ec46ec3729da0100ca871043941fc5fc484d9d6f8fb41d87f47ec1ed52a1ce810a9651804372996010740feca5804aac2ac3c7fa1cca41011bda850fd184bf55e02fc1e45cd9883f4b46766866e2f542b4f96bc6e7069341a81d0372952010ba652804aecab49e4fe429c1fd8c97a90edc86602c1b4c873a042e948601a5c972a07fa1cc2410ec4037259601011999e10d90e0bd15bc2d81c05a85c10f98fd994bb18e48481945b110f400ba65604827fedc7329045742e950601795989bcfbc6e69321ca8162757a1c842410bd010c10c8bb95a42c01a85a83f71da0143763863e2e5785958c8a0ed0ba6518049cbb71d0a410ba653805a07007670cb9695d368062a5c874a05783fa1d0a410b6dc9e87b04c16965c743a05d0e60ac101406a07042642e62f6352bc583f7292014276282e353e0a57c4c54e8c9d5f961a757cedc870904183b721d241dc8e87b05b27a2784fb17c00fe87504bef7279dac100c9652043f719601194a5c964a056c87dff9d0ca410c642080771b9d2c10002e951010ba5408042e950e012a63e61f40ba43080693258e81 0x16a5074602bc48838c3946804c82c06903983d0021d09c1643982b0429060ba530804188dbcce4021c80c1a64c82b07b7208241013ac5a50953a456bc09821080694f20ac1edc82190401793295354e76e84e53a35fe1650ff1f15fa421142bfb7250a410bca5c943a04a0bd325250e6086811818403255314e36e44e13e363a1610f22636383fd565659821a0594e60ac17998b24fa0ac1c74e82b06d7724e81a5c743a042cc2d69725d28101d52907366e07b4b94bb3775f21390f34e16e26e836f42322d0741e96bc161793a5bec7b45dc294eed8c83a88ecfd54f5f1ef22f2af0dca638043fb29a010b17a067e62600a9630041f6d772928134900a953004506465a843a05969d0e81060ca7e84b0402e6539821a07293a0ac13404fd0ba5318041849cae875a04a753821b04057a6704a94ab3675e21290e34b16b26b833f3f31fd0641b94b96eb1bd3e5007653104029d4c810a753180402d94d016b297a0ac1ca5e84b07fa084241fe84209058e608681315420a042d8c42010176327d1f51fcced6d83f42dd295a99ab0cccf9c7c581ad6a012500a97560583402a594011f31f11b30fec968042366195bc006447b3375b23e31ed4790f90b367c0e30e10fba76805382e9f212c1ec97429056cc000e874505291ad91d11d8cc96b43d02b86a01affa10ca412bb659843a042d94c601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x42d944201014f9cfc7907e8fe99d5298ac15b1df94f06f05d89c10f9ad53911e03945b803ee99010e52f12b10fb6538042a5bbc4d0053b73c5393f76721b917326500a954704912366d2721f443a6b11692ba5bc7ae0087327041a5998cccbd40321d0012b06fd6a56eb0bc0ea3381334d23ac4306c28c5d0cd886b916db5d943a045a76539cac132e1742c59ae9b1d2c1003f54d1cd54c8fc19ac6c85b08f999c9b07b90d1aac58cad16d9ea01884bc5bbb721ce4112f385a8e9d980aad0adea42dc5bcd07e3317246b458a00a954004cb0bb99fdb96d7219281331166b5c943a0458b2539cac100c942304c985bb7139cac10a64208044f2e9b712c1003cd4a86a18154a05918ddcad0a9a844e4aa840753286fb34585fe43bd0885999fc494e814c1cc5cdcef84c84f43acde8e90ee05c85ab2979cac1403fb292010149549c6943c3723f9ec13fe1627273e263d13e23e1e012227e0a96538044fd8c88bd8e0480de44f14adcb1cc8ee56f5e8002994c41581dc3ee94e010b66a2375653870b054d9082814f913f2f9133344a93952ec2d0c42016f3b4d953a07f9c84241b4c863a0767a19681863e72b0401211234e81241200f90dc95480727a19681a4c863a07fa18ca410002950d4112a6a7129013c53ccebd8a85c44ac8ac3fb1da015207322244f86f96ff3a642c6f31ae0bc0b20aa 0x1643c82b045bc3bc80a9431804fea50f20ac11b1f87432906d7725281b5c974a07727e1ec1016d1ed48e89c16c91c1bac8c87b0af9b9d3b95f83c61d0c4241601825d320ac1316420a057dc80eca6c943a040060cc591bc8fb438c58c05685ae7af5ac22c1e826a46a6e51e60e30e70e1008721304fa4300b543404584d210c850c03ed5655ab7ac26762d7ff13d2c34310ba63180403f106c1e75a97aa22f5a74656e02271e14e362ba6c843a069b21ce81731820b050c6082c10a9731804f93b65cca4117bb5d974a0400641bf5a17a22274bb6230b5310804150c4201429743821b05ce6086810a9743806d765ce81ed9742904057977a5771f77c6cc7fd0d5ac06c4a8c18169dee4aad1e5bc06a0be55fde81e990b52cc3f4ab4bb4db43805c4388c1270f30c2b82c8021080c10f70f80f9015ddde15d50cdab87d46bca85aa8025d09c156073b13919ac42e9d0e01742980b06e9f20ac10f363a721a043cc056f57142d6a81ef1a957777877e4254b92e312a27f7720f9a74c82b042e9d4e013b5015b15d1dd5ded0895b90a9a947b0698a88037298810feda6805913500fdc830403fb21c14b22bc1232785787aa27c76b2744a45345ec0b665a943a042a42d83d50ca602c16e90f0da7e84b042e9d4601b5da73a045a73c82b041e41f50e6082810a2517430a0440145cc82813a8) (cond (Nat.blt j 11) 0x10609988d385cf08f4cf4afd495df08d0e95de96ad8ac182c060c92e57bda9c18796bd0eb56523f2e12ab31fe1ee1ed9ec0eecee48e6d5320ec154a973a046f86fc780037294810097327051a699320ec10601e3732980b046f82e9906012aa438b4da63a042d5042014a0416320a044b9c130017e17e89e03808d02f48e1feca80ad988018210609d2b94d16d97919f1b8d6d02886dd31eb1ed1a92aa06d290d91904b86b84aed7659281a5d964a05d942d50c2015d24792a31ba729810a05ef50d884281edc810906cf698a81a62c81b0400b75ef5f77f87fe4a50791ae5f17f226f22b2ad2878879019003b721415aa17f00ed8730418350fed768050c02c48b12a9c9489ae97212c10ba1b60a30a42f772052766f06184580506eb53c82b04185ef45f81b05a46d74e82b042d6d75d0e814878935155800af5e75ef7f07f647d0711a65e97ea2672232a50ba6508046e46edb5a21772720ab22626e0b51b107e07f4a46ff2202f26fb5b2062f8c165d94e82b0437346552a5ca811a90178c9bd09d795f989aca856bd99c18395f317728b1790f9210c6602c14a97650e81b6d943a0419c3fb6960173e06e26da63c82b0500da63180401a75be7bf5bc47a6f523c1f62e84f8660060c853fe186d872092803ff5775bd7be5bb23b1f72791a64796f41f52e74f763f060c513c5bed7719281 0x1721c80b04031d09413a50ed65280403b5950167754672372132106292eb71d28107852c7ab060b69371ca8143a972a043b690e01001929771d2812fd6e9062990062fdad4cdc036e94c1a54b73b0696e5d281061b5a901825703b6a5a013bf72a771d2810eda65805e8a9b71d28194dc72a05ec83b650e0164dc72a0650edcac10ed643805ca45e8c9e96e5928101b8d56bb061e0032e1cc1062c1a98ca0032608c1063aded002a5958143043842854dc72a042a5486016f40da9658048a43b5506010ed5438065771ca81b6dc72a053bd2a57dc3b69520131fa69771ca81220badc65a05bda92e5ce81a4b963a04036e5c412f5ed9f87b05b883b655201954b62b0406eb661639633631062b81873060e818345fd56d4ef2b106181da89ad39cd947f03a44803a8f7a21f4063b50e509cb10bbc3d87f49c47fc8f11fd1b57b418267be62f1f61f71f81f91f22292e31fbb4d963a0658f20ac100862e6302ae31dfd6b89b18d81837060f53907c47e418314ec7672683682ea5307a723f3b07a56b222b26a12b26712a4a673d238263168a5c863a052f49b418207b00086327050a98861c2c1130b5d963a042a588601d96e72b0401f26292a7563627162dc8e72b044fc226212373512b0189589ca944f036350619d38dcf88fcce418282e300c8724047c04e48b929000f26252a31ee0bb0bc)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x176f5b57275e1060e9bbde9ffb610a41066a73d82b04f4354754f3a65d82b043b729a012f70eda6380480c18395622c9fedb29ce8100ba74d82b06db1d0e810ca7438049eb29f60ac11a701cc6602c10ca73180729f612c1060bc984684a889d000a52e42e653552fc74d82b04300b6531045c8186e30f16801aa8596d71d0e8113a2e701db02f1bc8dd1ce96817c018653aa6ba772762063fc2a4ec0032ea04100ca87304187f061f5ae9289280c803a8a9d52a58e810e82a707d4cbec3b7296010ef5323603360043100043aff61cca41fed8329058c6602c137ca64d83b044f0329906015680ea1f7a63d82b04701cf82c0192a07e066bc19a54fa2b0d87210905c86082c1f872109040321094172efed82090547777616ed6e10edc76804fb9aa0de0d88f989fca98c7ef009732504025d094156c42e0eba658049ed5bcbf5ad43fad9601370c94d82b049f0606098a8cb801f12ad48d9c69765ca8106184286d3258e810ed96580658f60ac100281098a9436a5ca015630630ec0af7fe061903f2d725928100dc971047801e898e99360ac17f14f8b6ed94a0488250f60ac153a972a045f0182c01c981e0cc8196d00721050401d081c1065d401cc81c16fb062e018818f16e9b74c82b06dcf20ac16e5db72109041814d3fb72024132dedcf87b05ba25cb202c1973c80b065d3202c1 0x1954b82b04182943b1c186a06095e868ee58a81a54b82b058ad00a5430804d8a59320ac1962c81b04ea869007f31650b6065a9cc4193e1eb13356b6fb7b900cb871050e002a594811356271277e9068c5ccd0c4fec02e995010bc37d3eaa54c82b046bbfb61ca4154394c986060f5fd82a6d5320ac142717bb3ca62a057c85f05ee98b606c1fed810904013b5fdfedc81905eca5cb206c1004e1db98a018a10690a9730805de51eded57edcd51f52f54ed96a5ce8146806a3602f62e206b007430204ac05068a1d06602c1749821a04010c40411c1a40131621061e8189185cbc32eb061f98e9d06811ef2e32e2004bc7cc2e9d06015a6da7420904194afffb6086412bf2bd004ad8fc18b472900753210401d4c981062d968c0194c901ba7c83b047ecca87c43ae9da011f13ae1f90721f3a75d83b0407b27b4066a0491ce98e00261cc0149bbcfc5d957cc186c0784672ff73d3bb0a9721806e5f20ac177b7a70659019c1a0197f77f5e50eda76804197a0777b60ed065f1dd0032a08c10ed0ad973c82b04a3cc42e0082105058e6082811b20ba63080440c2fcbfa9b610e811a82e156c177324006bc2dcc420172e5e8061846cd0d1ce90f1bd90f91f93f196a086812cc84aa47ad32b700ba7330478078c79879c077737d0600feba5804dc00065dc3cc025d8d8153e067b5cd10d82d948601) (cond (Nat.blt j 15) 0x17714e37a13828a152dcac14e6062b818ac06cb8dc76a041b003b71d41fedc70907fb71ca41fed721906e1b1cac1854d72b041926064621c70b046e153718a8100789de075e0062981aae5ea5f65ee066ac1aa8060d9d992e019e7066c4cadeb97d0032084c10985438041d7fb708641854dc2b041c12e16e0258842011001bc063ec19a5060b818301edcb706c11c01ba770060b9da1a6ea7b616810ea9438056e96d2d8b706c1b72c10b07fb704241006d3fb721e41463061ac18a106781d87b73ddac1768060901a7e00c8725047516f57956bc806ab818751a856db720a812019655e011ef819b5065f690ed8ac1a4dc82a045a801ad5a30dc6538050f019b906191d89ffadf720a81a54b72b04684d06a9cea5dc83a04193e7af5e17fd1375630dc86580403218d41009863005690186a54dc82a05ca51edccc2614860185dc82a04576f605dd1f403b6150100db86107b63ddac1005fc37208601069ec0320c941b6dc83a050b0186a066a4250c8201064e94e45d83b6a520100db96106a7719681ed9f76b045a03b654e0195dc82a040060885d1ca9fa05895e81a60451a06149b968152e1ca8120186c76973f3352a6065e019263697a15a3060fc5918d65721ca810dc95380407fe17013e5767267e43519002a5950100cb87604032e08c17f3068ec2f81972065a1ce42a550e01 0x1069adfc02e1761a4fa0ac4ea6c19380648adcf70ac11e86258f70ac12402e1ccc1873dc2b04036e1d0153953d0639d2a42a58c2010f9139007630104036e08c1873c10b043e43dc2b43e818fd27f71f780260068ddf060e818e83923428a1cb1c6c17f5062c41a64060ac1a34068f0b0eda938043b6a560163d6217bffdb7219042890db87219042550c20100fdb840429418a900c710305f91bc83f6196010658a19370ac1001936235068b14872c21b041d81a292ba060b18ebf21c86414b31b2964dc2b0428138818ea064800321c8c1edc721904182a062e3b6bf22c17e3068d1fec19fc067f9386a5370ac1061cb8721905f471a5b873a0438401d90c410eda5380721d0ca41a54dc2b0656e1d2810e00638daec996e771da81872c10b0692e58a81070962dc1b04063a06584406b8819ab081b2a0610af06f00885edc1997fc18e563900b732505b898b0ce81aec6280087325058cc193e7ad06e061c5ecc182d4dfac19e0066f96ed10a954180436a552010ea9548047b59e92b92a02ad8a81a92b01d418eaa4b873a047d8036e1c410a20a41f895dc62a04830f1ee0a96318049fc7210905c87042c1ed8fc7b041843b619601863dc1b0401f228b3e18f1cac1064ca92e18e812c01ef77d79e85e8c2852d419fc076078a9dc76a057987007b5e8d25eb062c58857e4192c77b701861)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x172600ed985055b46bbf21cca410f36ba0e124294c42010610019e1065e0ba81a6b06280193e0edc748043a1c841ba12b806e8c1a600727ab00c7645040371d9012b51372386bd6ed065b45e9ccd384ae49dc5ec3a81cc029504814e41a07aa17c0eda41804af94a490668c19b37355b50a543180418b006a8cafe9371ce812e5732c80b04be8000c764605d0f20ac106a901aa227f964c83b041a82a590601641c80b0402bb4a972f00c742107fb710a4100c72130419f70087421043c0495c9d3ecd53723696dc74a065b721281c743109041a019bdc8742090430bc76b335872c20b04284600ac65b710e8196d843a050c7082c11bffedc20904192f874dc2b040fc8742907f21c8241066c90c5c82c1001a6c060b419ac066e98c4183100c8745041fa1d3086c10dc9638047531720b042994c601461c8431090610f082c16f23710a65108040332490f4e00a6534054dd042810a6310806107082c1639841a04027806e801b7d069f41a6f069a41864060b018267f432c0e735b91cd831c84201095410804295042010dc6508042b5fd99a8a063e9491fe81aa1062e0197961ff14dc842810a600a6502042994c2010a96508043b69420142e068a5dc84a042c210f086c1009b01a6306b0c18f20fdfedc829040068c49a81a610692f0061899c01820062f1ff81a6f060d81a37068fc1a69 0x10643108042610c6017b35280087437055a8fb4ef4fbf725cca4100cf81820065d17d98b018ac067d0fccfd7725d0a410ed725ce813ef7f43ea3e5263001bbf26a3f12607f72613e9262001b317f87600eb00ce56981b6c06d98197f3c19bf06df00321d18100cb84305aacbedabc19ab065b43b6e1f20ac162a0bf2a71ea2e606bedfe019ae00c974304bd8bccbe83b69460106aae96dc868100a6512040190c841b72c80b0445741ea964b82b054a41979659721a048b80066ecbec1af247077d0dc964804f80cb9f904d4006888cac19b7069d81af00074321055dc19607ec066899e01bb516b0b306cf41b37065c018d70fa6058c1a336b4a5b874a04b9c480e309b85c74b072e1cca4100cb8770419e606984700db87306e1f70ac16a21e50780e8604dca8c1bd5a1dd0ee1cc7082c17bb96dc73a044ac06ab5b35af0e52a067f141b0032dd0c1069e419745b6063a83b6a1a01068a8187f0019202656a1d2815af0e100bf01a7f0095434042550c601062c018a276a065b002994c8106890481d9e1b71d2811b90953108044901c018a3cb8720904196400bd41a26341f81a6006eb41a762e472d0f4302ac197b5a5c872109040321d0c1066adcfd9f43d81fd085d846272794dd77637a9004310204f0616e0066c8732090721cc42413280076311042a03e00065e8bb81a6f062901960) (cond (Nat.blt j 19) 0x107036b074068e9494cc98e0ca0037f068b41a2f071b5fac1a2506f88db19cd5b5fe435cb96a0f20ac122236c370061888f0d881a34066d09819b08f4be15f1898b8c196a5657ee15590c8c00688c1be036a67156b7f17f722f14f17f1c1ae224217c7a9069a48c95cc196906ce8037c06bfc1afb76a56006d841a327ae060f85001ca306dc8183922800de81a2006ef4d9d9b88b0197022f36c060f88e0cf95a1fb92a04ac32a5960106fd419ed2ef26e4e24e838c99bcc1ae22aa2419f15730dc943804fe45a9c874a065b21d28106aed6ea5321ca817e52e60019fa06edcd859a1589fa01bf0067a0c8528864292e54b942b7e262c068b819baa5b743a069add0e810a806c8c182a37417b0019f706ed089596e08281068d83008742504b812d1ef520019fe36e060c01a24067d01bb12b4270b6c874a054c41ae206bb1de4af92c9ef4800db019f206ebcce5980cf8183022a33053a7e07e647a0fd37912200dc82307720842410087321042cc19ff065fcfbc1923063958dd885ed5edc8a0b8d59d7c56fcad49e88a8afc03720cc14ad2ad09ee0b52e180064cdf8473fb7b952e57152b3e42093f43f6001a733660076421041b28701827065ed8cd4ac1c295fd06df01ba4637062cc1b7a06e881829067ec1c2e00864210418e076a7680f55324723282be7b25ec2752252baa6d874a046 0x1677068f418a3062bc1b28063cc1b686ad3ad06cb9d950a97897916ccce4e8c19599cbc043306d72be060b41b3e06e9325f60ac1dc9720905684cccac81dc28007e40600018ef06d919cdaa4243c7614265af3350616310ccb1f8df001a6a062a81b2332f069801bfd320321070e01caf06c9c25746302b5001a693b9062a41b2232e6f506bf81825072d01a3f06ff0e981c35068b5bdc2dd486016702b76a6401b7d2fe2ff070d9ab0187a368fedca89041a2f3695a2975c82b040325c8c10a97538042a5d46011ec2890f500c9747051a650b202c143206bf81825060a545d0828156a5b34a4090a91e8a9c1b6b00ac91f90f8c5d0828106531080596e9ce8100eac1a29061bc1dcdc1cc4dbc006dbc1b2157007a07e001a393a9141b2a7f506ba01a2f06fb0dd99f4bbc19750818bd66106cc9dc4ee48b4c5772ee0608c186b2ac0688403a806fac1a62066fa952e0ec110032e0cc1001a33068d41aa63a57f1068ac1be82eb2a72393733720708419f967906ffc1c737bd7ab7a91cccc8dc1867335fedc8390469c19fc57e23a2a723e069883a17a19d05e84065c1dc81b630c1a74068f8dfc3908f0e982c04c0ef0cd7e1cc8241019c18e8984ec968003a1068bc1a2706f90db99d41c6f36f7a70c186357b23b5e57f12357ed2331a4237068fd9c419f94af7ef33106d980150c9810bd)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x13aa062f01c7413b13c742c80b051c429c2a18f41baa0949d7cc18672b33fb12f47b22201d81965d0e81174176639721a056a05f003f506ee818b7069b4bd12b01844dc8b82f403f46e26ac4c1a6c062d81aaa0dde91c57a01b7364200a901bc0063881b3b072994d030803622a206fa00069f81aa03f0071d09061a819ee352bc025d9181071a4e0699c18b1366068c41aa5069d41c32335336071b5a9c1a6d062ccbc1af4bc4ef4ef1b8c2d819c1bb45f95322ec061856d402a5cc81b6c973a042c8029d0c0106dec1b7f097c4d98ec0183a53e67447f07337133c46e475001a79063fc1b7426f77d062ec1b343603b9060bcad2e9320ac16720eba438040069d81a783e8062e01b31071f14a8cf5c901b2d4a515ad870698018aa068a9cb17901c6233f069b81c2b32e32f07199a801a66062b0ba418fc06dc49b1de81ac19e62ea3b6072e17ad2f03ad946010738979403ae9901005210204ca99b56e82f0b88ab80069c81a743e406ae818b406cb4ce43068f018a606899ca01c3e33b069a81c2732a32b071899f01a62062a0b95c80ec41c60068e1c8818f806db49a1dd9ac8b98ec81cb90075423041bb606cc018376c1cbc57d5e606ea0c2f32be2b92e066b2ac00f8818b206caccddbf81b2767a724408062901a247261118c0325d141060d7725082414b4440069b4efc5062841a75 0x106699c9822f60ed3b25a16e032d001ae743706af4c1ed069e4277b071e8df4df81cb5069b5bbc1ab5063ecce0192706e81c9419a50ed060f41c2e0ee5a8194ac1c41ba40725f16bf3ad3684f27670a8524010d81abc2c7b01a6c064981b7f72406ae8037210c1fec842904d941c3b6bc0feba6804006b890c81ab81c7a01a686ea720066801838070a43a568d8d5ee0025d08c1066a4bfc19657f906fd98ec1c74377378072bc1aaf063d4cc8192106de81a730e73fe72577577752506b36506c6b93a736276176336600a96320425f05bc320016b93e7729d0a414fe0ca7518053f8042c06ac9906989306dcc30087420042f42bded4006ae10a97069c01ab0071b41a60443d1df818ec06a89db0032610c13b93f66fd070e8e06b8c1ca5069ed90a106fb884aaa97c84b04187c0750763275f61aa06281df869c1a72060f979cca01bbda5b973a04ca81bb24fa432c80b07e10c8241b7dc43a07b73e12c1010881b2306aa01c653ef3c1abc401ba30fa481e81be7070d41c2f069a01a38243b1dd8f9818e46f6070cc7071f81a7606dc4ebce2060ea23923b3b3fed742907e1d0824147ba6d743a047d42b41bb02198d4b57e65931cac1061b10804d089d28003fd06a8c1c603ea6f1281c2e0dca968041ab6068c8c074281b7d22a5f20ac1071dc1a6f06da8ea01be006987fb7212410e476e) (cond (Nat.blt j 23) 0x13385b436417ea5b864a04ed91a4ab1bb0036e10c12b06e82ae062b81bfb064829b7212810a953180610f1cac1062c696e10e81070d4006847f2c1b6b06cd41ab51419b318c681c28066b41ba8060a4d80faddaccc44e31d360ec1ba6c83b055ec1c2e06fd018ab0629c191b842069a41a3f6e43322fe062a5f06ff15fc006547c00edc8405633c062a5707191806ac419af07090f9c4d003721d41066a1d998fed8739041b65070f81c38066f418693e1ba4c83b04be41b666aeb619681703ae9520147e6ec640791d41ce906aec1ab9066a41965072c1c941bfe06ef819392e3dc8742904f06d801b2a7fe3266625a2332063b8fb8ccf721cca416fb6e93343bf3a4fed8719050381c3b06089df81c3dfed710904e06fe01bb6c94d72b0418f8063d8a0a95108072575c6c1141c33070ac19b2060f2d3254e812ee0a9540804187c38192c06ffd1061ead7258e8147338046a068d8187c2ff56d061d81bfd06db41be9061e81a280c9530804ba95eed7619281061c9abdab004119c03721cc100ed87504c981c2efed720907fb61c2412b106be41b2f069ad458c8281516420a0418eb2e2061bc186b00a951204037218c16a312c1b25b5cac14660c1a2a6a5679a5d864a040071841bf946257200863250403b83bd06fdc1bb90689818662ef002072a4043806af81c7b42572c347b83b81a6e 0x14351fb062c4bc91a259360ec122c520641c20b04a808ec00af4e60749c1d2b1e1067d81b38068181cab14e9cbb4cd1dd81cf34a806df86f85821d30cac100db83307fb70ca4142f061bc1c6c002ad388cc1dc81b7a07084c9cb841de12e30718d28804e107488470036e18c1fed864904d801bea06a8404be06efc29c1aaa06032c76e073ad2801b76267073fc1d231b9067b81b301eb22837f3ef2e56dfb024dc88ad0192e2b61fb1b6012f42981a4183122732d00c8421048901a382651e9064a01aa806199fc08dc8ccad1cf01b3200ed964043b658e017be349a88e48f83b594e0100543020473a70054102048f42dd442010e10cbe08a88ca1d7086c123806ee8022a5f70ac156a012c81ec183c22973206ca08807f01a2ec8741090431418a3639741a059888d804af078060e48a819712f12231fe236229237661235001dd2b8183822572e06c908a5a060882e19b41820974dc2b043ecbbc8849848b818ff57e22f001d52b01a78601ced1f63bd24182047b361073c469c19bc06bf8db4acc9f0e2351b92fa73c06d919e96e818fa1489c88ca907e9cb018fe42b13b7084241b74dc2b049e44e04e47801c3b52c2632b3012a41c8bddce41b611ef23d1bf2800711a096d874a046e9098006f4a620bd1cd81b3e072cc8bc1ce7073ac68419b606be01be51382a5074e018300709c1bef))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x123e743dc2b0401d080c1a87dc2b05423906bdc1ab71f75dd0ec86c196ed74a05151eec006ff14d002dd95413752a700cb21304032c80c1065bdd46c82c10965108040070fc1c2f076901aac076f81c77060881a302b70617b6074e41c6d1e032d070dc1e27072c4259486013802dd854100b7635041aa106bd402dc844100b743104032e1d41075d9ef01c332282ec743c72b05d0f2cac122a26ffcb210905eec1edeac3b6a1201226b43dc2b043fa5960106c981aa27fe096420804006eb13234064c939cbfc1ca31b2070a41c3f7f45637b006ee0aa5ea01d2b0ac06dd0d972dd0ca41061f4187b2e3071e1ec54a64b72b04d070a43a990e01cb8642905206da0994c981cb6e3f1ec12e6a9ed86a043faa560100feba407abf6da81eb8fc7b06d9370ac100eb864043ad90e01013c9e909ec1aba06ad1ce4c94d841b8ca8caccb590f1cac1070caa771928132d070d653718a81002dd3b81d2f074cc7a419fe06d801c09dccf1df81cfb06e9857e22f53af2fa070b4cccbb4d2f800b7425041c70071b81cb2061ac18692b10719aa7721a81864c72b041bf606706ab4c36c001be10b306fed3a81b0ce1de81ba206ee09cc1d2b074bc79419fa06cf01d8a077b41caf072b41ca9076b01a2a4b9247dcae8eac1936064e0c8cbc4bb4bc05071ac7d89d87f4192200c7641047e06847e47e81aa5 0x102e131cac10fd0fe001c28071f45955f02bc18240769c753e060b81d612735bf060b01c343252b012837206d92e990ca4106cf4dcc02a591813e9064909c81cbf0ea9658049cc1825072d02066adf815803d42acebcec4ec8ed8ed01cba001c79161578074f4db8dc09c0c84a949b89d419e800c743504bad8ac9d4013f576071dc1d3b0a95b9060981c2e2ff7fe076841a4a8cd989b0ebc236c06d801b3e067981bea3a927d07833a063d0013e575077ac1af3078941cbe3e50ba2bd061a4bf82a1ff41da00728043390609ea5b712c1141ced381c7d079743c21b041bbf0e9270001df413b572069d0026195813b2061941d36149b32e1d0a41071e41c818ee073cccdf2e150a41743c20b041c2e2e226b015b44d81c780778c1aeb077f41cb63bd0b22b57b80a006fbc19612f627a061841a6f06ef5106f841bbf00cb74704f3ae2e06caee10b082c10c1e270639c1aed06d0974318045064b0192a07484b18ddc720929bf000096434042590c601b43c21b041928073f470ed863804dca18ec86c106bc2e194ca410963108042594c6016f300186a0719c19ae26a2b3067e21b710e81071f000710b5062e818e0072dcdacca40070cc4994f41c3407006efc1ca63ad0a22a50618c1c70007542704b949a401d484c13c192f7e30759802dd914106bc01aae072f41da51cabc1c6323d) (cond (Nat.blt j 27) 0x1001caf1a25b91001d50cc10eb070e83d21d370ec10f5016d85fc3a57e41866071b8cfc1a78060f81de1070e07079b81d372f33b52e33a6320068981b3208b90cac188fe0ca95e0c9418683300674005b517e18bc8cf81d363b42e2068941ce03a53ee00a54340439c1cbd0cb80af418ee062a0f8403b619010fb06cfc1a210708cba4af8cb0017b070f96c8394b98193c531073a4333b074ccec4afc19fe33e2ef068881e6c074a5e741c20b05fd4c94e8001795b0075d4a9c38d7cc1860071a0ce41838076ec1c3213c6d5c8186255fd0d4202bd2fa2a60f57fb2f8062d81ce31803210cc1cb8432904031d0dc1064842064dca95aec9067ec01755ac0bf070b8e90c84fb8c80d80cb419fe67d32e001c375ab1740be070b41d705907ef20bd4fec3c0bcc18b1072c17b8183b0718ca85fd81b2737b3342b8060cc1db656d060f41a6d2bf1370984308049a836cbe0bfe9ae1d6813eb2fd3250cbe018b13237680f032832c73b016a01cb1064c8a81b40bf018342a5005c0ce1ad4bb419f50698caf61cf086c137b005b96941c7937527f2a207380f9cbe43f4a8d8e40070c05b42dc182c076bd59818365e7060d01c3c32d2b80738c8d819ae078d8192e073ec1ced43631ac918948c183006880bc048c19b4074e472ed3ae0fa00fc87506e1370ac10609848c3fa99601843dc2b069bb61281 0x6e971cec136433d3a0007bc1cb4075941e2dfec87290403b261410ec96580440619c1a736b706aed0b325b60ec1b96c83b05c140c96d74b072e590a41643ae5960100795b070c81968075846a1be81d73070d81cb212f062909068b81a26068a19d402a50c01060fc1df2075f01bef2330709c1862401868bac864a06e531cac1ba4c72b043ae94e01524383ae50e01068f0187845aa526f95069c01be070ac1be507bb01a61068f41a2107ddc8721904187e006f05fd2070a41af306c9c1c2d126061ec1bbf06cec1b3906cdc19bb077e01db4076c95a818bf0a96528041b2800dc735057801e41bff00c873306e931cec15e0061e419bd066fc3fae92016ef3f1077d45e41a3abac965a04183cdc7210907b27ddac1dc8f76b06e571cac10ec9548043ae55201061a7aff72681c8fd76a072575cac1fd72109040071b97886ac3d4186a077b41c642f616e36b625061c81c7a341ea606cb01b2a06c88484bbcec819b6068b8feca065b15846120964dc3b0425a35b07af325061ccf901a3b066bcdf0aeccd4ae4cc0db41a77017806a41b2a0ff3b03f93692ed068b01c32070d01bac076841b2806ed81ea4061a01deb062d0fcd19ce90197c06bf01d6336b067e0bbcde32dcc4241333073e8cb8ae41a75070bc1cf806c8619370ec13eb00031cc84100cb321041a35067f5ea43b6a46013ed)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x45fc18f4073b81c3806ec01a3a068f01e71078ac1e2900a9542041c790a01f663c00c73250428818b907c0640a40a107d077fc18e60a5069e803f61d411fd0a70a60030a7071f81b38076c47d01b6806ed85ec1cea073903c1906ee019f2069b967aa078fcced6e80087cc2981c7d06d9c5e81ce95be501c3906fec18f107d881e3e0738c3bd84c1bb7069bd55b933a001d3d1c7c82941ca406dd802e9d841071ec1ca107aec1939064c41b390f637e06fe41bad06dcc1aa1076f81d6e078f01de8078a8a00dc32504b166067881c2c16c0a643180459c3c403a9d90133abf71e81001d61074dc1fc1c76071f01c7e1ec06e07894b07ad81934064b01b340f100c763304de01bf306db41b6b0709c1db80f90964308041d6700dc635041e3407782a7b71e81b8edc7a041d66cba6429044fc3a32dd0c241066dc5845984f41ca5167eafdc6a044fbf7084241161163001907881d41c6c06cd85a41cb86254eb06207cc429948601116b003721dc106fa018be078ac1cb00bc141ba4068f03a9946015a5326007ec6f81c41c6806cc818818c4066f019fc1bf0ea65380418bb00ea964040074c07e00371cdc100d7635041b01c637419e16c6e41b2d5fc4e2077c81c67160062d5cec2d418b71ba00dc8370403720d41074d06b8035d0d4172807684f075a41a78fdc872907721c82410d4d41875 0x65ae1d681079ee14f10ac100c8755040061073cc196706ebc1d3900a95c065875c42b06e1f10ac1076fc4c81b324390022a2792c40081e7b001db875241c6ca81adcf601812b40190c941008643307fb590e41dc87439041bed079e01beb0ed6518041962074b81bf0077ec1a60073d8193c07797fb70c24106fc610b0c2c143232100307cbc00cd52b00406ed40281ba200b2744fb00b076fc0389c90900381dfb00d078800301e2100c0788802c1e2500a078a00241f7b009077800241af400806bd401c1deb006077b00141ded004076a0cdc00c1d702b800207db802612241ab064802dc1d2e072c81cae06de13667491064888941da106888186606bc88981db3282941c01c41ae447b069981e3d2ddd81def368141a6406ba0183f3b572c5fb063941b30dc7310905691282e5b1cec1dc96329041e42c0023d0b3072a8880d063f8f221067f8186206bb88881b74663182841ae0477069881e39075f4e1ddc81deb364cba63290538c1be133a32a7a106b841b01ac1cad074a469818fb062dd1b96c74b04fac1d8fe0ea1c941823228a5b963a0772590a4157d0ab008e02b88063e47f01d78247ec1ca506dbca63e076b84078d149371d0ca4106a81db019ba00a9434041de4072069dc1c33062c40235076ac2ac5063d871f9067d8183a06b987e81ec61f8072881b6c63b072981d38) (cond (Nat.blt j 31) 0x41e7c070c461c1e62078e018f206eac1eee3a762a3a62e1079b807320af0c1f6106ff819baba5d84b041e7a662002c4289cc01e42bc2a02e4be418fe62b1403fb70c10758c1cc1bff0709c1c2ddc84329041e77181e33063b77210824106e941ee83a13a0624079a0aec00ad07e0a30ac0b10ab0b02f572c07cddbb819be427070f01d7e070c81d7862d063e849019bc075c01c13068a81a2e068b2a5f712c1b87dc4b041e730a752180491ae5f712c100b9753041d6f0a97508041a7c067875c20b046911e400ad2ec06df0606ceb25d4ca414a2a6b975a0402ea72107898dbbf21d4a410689019a0075d800680a00a80776ff079a01eba07ad018be2f9172fc8432907210c8241069c4197d47f075cc1a210b9751804db5fbc6ca5cf70ac146f001f2306c07d0700636fa06d07a2e307b0f27819aa074f81f256bc066b0032e09c15fa068bc03b2e9810eca9680418e5fdc432907fb71024143d00cb433041aac00cb421047681e7c06cccf811074f4607ab81eac07aa01abda65b43b061d710ec1569873c42b051c81e23832c40b05f88006a0646ee07706d2b7061063070233078dc1bb807592e1710ac147fb715241065f01d3006c89100875220425d48601341be43214b102c10985318069ae14e8106c851b65f714e81317520a042e5cc60100194190ab018b14ec965b43b065ae14e81 0x400c2077c80241fb0005081a74079cc0283b5176d0f668390c4c2d41b611b32ab06f948b6196d0ec130183d875dc3b041e7e00239da92c8010c00cb423040182f81c6b0050bd2e196d0ac10030bb26196ccac10038839ce762181db2076b82a594aa0057610aa0c4b43c20b048f92d00182e41a3b0070b8069d80201d730090bb2300080bc22d0070bb0e96518040142e4365946010040b0070a800c1a29002070d800b407c0ab0bc2fc064842077b41deb0708c19e3)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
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
