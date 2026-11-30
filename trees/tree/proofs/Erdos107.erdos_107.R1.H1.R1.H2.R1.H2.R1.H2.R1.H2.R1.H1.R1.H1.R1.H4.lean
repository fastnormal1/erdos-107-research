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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,false),(3021,false)],[(292,false)],[(18,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401300a5321804012e095321804012c075321804012a06532180400af09874080400ad09872080400a600fedb40400a400edcb50400a200edcb00400a000edba604007e00edba404007c00edba204007a00edb9604007800edb940407003aea44101a00dba9504060036ea4c101600dba9104050032ea441001b003b6e181001a803b6e10100e00ba9850403002ea60c100a00ba97504006700c987004006000edb640401002ea594100000017c100ba9630404c02e6180101100a98600404402a5d90100f00a9760040380321d88100c00c87600402802e1d88100800b87600401802a1d801004300261d90100000003c1240261d8810000001fc100edb44040100261d18100000007c100987440402802995041008009654304018025950410040086541040000004f0401d95041001a40390c9410019c0350c941001940350c8410018c0310c9410018402d0c94101f00a4325040740250c94101b0084325040640210c8410170074325040540190c941013005432504006700d421304006500c4213040063008421304006100842110407c01d084c101d00742110402401cc84810070053212040157004321204008b0000001bc14c010c840100d00842030402c02108041009007420104024010c41c100800821050401801c8404100414010841410000002bc1000009f04010840c1 0x10079c3fb6da01007943b6e9a010078c3b6e5a01007843b6e1a01006fc3b6dda01006e43b65da01006dc3b25da01006d43725da01006cc32e5da01006c43ea5da01006bc3aa5da01006b436a5da01006ac32a5da01006a83b61da01006a03f21da01006983b21da01006903721da010068836e1da010068032e1da01005f83aa1da01005f032a1da01005e86883a61da01005e06803661da01005d85f83261da01003130002131005c85e82a61da01005cc3fb6d601005c43b6e9601005bc3b6e5601005b43b6e1601005ac3b6dd601005a43b6d9601005905b0261d9601005943fb6d2010058c3b6e9201005843b6e1201004fc3b6dd20100216c004e4584261d9201004e83fb6ce01004e03b6e4e01004d83b6e0e01004d03b6d8e01004bc4dc261d8e01004c03b6d4e01004cc261d4e010049826194e01004a83b6d0e01004a03b6e8a010048c4ac261d8a01004a4261d4a01003f026194a01004803b6d0a010048c261d0a01003d826190a01003dc3fc261d8601003f4261d4601003ec261d0601003b82618c601003dc261c8601003a826188601005b03b0c8601005a83ecc8601005a03acc8601005983e8c8601005902e8c8601005882a4c860100580260c8601004f82dcc8601004f029cc8601004e825cc8601004e02d8c8601004d8298c8601004d0258c8601004c82d4c8601) (cond (Nat.blt j 3) 0x4dbffb50c24100db7b710c24100daf72d0c24100da7fa10c24100d9fb610c24100ddf72d0424100dd7b650424100dcf7250424100dc76e50424100dbfb610424100db7f9d0424100daff5d0424100da771d0424100d9f6dd0424100d972dd0424100d8cb945bdd950424100d8bfb48424100d83b708424100cfb7248424100cf36e48424100cebfa08424100ce3b608424100cdb7208424100cd36e08424100ccb6dc8424100cc361c8424100cbb21c8424100cb2e1c8424100ca85db5d88424100ca36548424100c9b6148424100c932148424100c8bdd48424100c835d48424100bfb1d48424100bf2dd48424100bea1d48424100be048dd948424100bd8bdff908424100bd0bd7f508424100bc8bcfb508424100bc0bc7f108424100bb8bbf7108424100bb0bb7ed08424100ba8bafad08424100ba0ba76d08424100b98b9f2d08424100b90b96e908424100b88b8f2508424100b80b87e108424100af8affa108424100af0af76108424100ae8aef2108424100ae0ae6e108424100ad8adea108424100ad0ad7dd08424100ac8acf9d08424100ac0ac75d08424100ab8abf1d08424100ab0ab6dd08424100aa8aae1d0842410022260030fd00223d00a94a982edd908424100223c00a88a8c88d95084241007c43fb6ea01007bc3fb6e601007b43fb6e201007ac3fb6de01007a43b6e9e01 0x122cfed864904022aedc8649040228feb8649040226fdb8649040224dcb86490402222a3dba86490402202a1cba86490403bbdba95490403b9cba95490401f9fed85490401f7fec85490401f5edc85490401f3dcb85490401f12753afba985490402abfdc75490402a9edc75490402a7fdb75490402a5dcb75490402a3dba75490402a1cba754904027fed9754904027ddc9754904027bdb97549040279cb97549040277379ba97549040275fe87549040273fd87549040271ed8754904026ffc8754904026ddc8754904026bdb87549040269cb8754904026722dba875490403b1fdb65490403affcb65490403addcb65490403abdba65490403a9cba65490403a7dc965490403a5db965490403a3339ba965490403a1ed8654904037ffc8654904037ddc8654904037bdb86549040379cb865490403771f1ba865490403751fffd765490403731fded765490403711fbdc7654904036f1f9db7654904036d1f7cb7654904036b1f5ba765490401bffed98390401bffec98390401e12fbdba98390401bf2f9cba98390402f7cba96390401bb2f5ba983290402f3ba953290401e5d7653290401e3b7653290401e1b7653190401b0dcb98090401afeca98090401ad2e7eba98090401ab2e5dba98090401a92e3cba98090402e1dba94090401a52bfba984090402bdba9740904017fba87409040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1a85b42b0403ef765b42b040422763b42b0404f7a9b852a0404f5a9b652a0404f3a9b942a0404f1a9b842a0404efa9b742a0403324eda9b642a04033383b542a04057d43a942a040526659872a040524639872a040522539872a040133639852a040573439842a040571743842b0403af653742b0405a342d841a0403e0763b41b0403a9653721b0403bc637521a0405693a5657321a040565943c80b040576577421c80b040574575421c70b040572821c40b040570721c40b04056e521c40b04056c56d421b70b04056a521b40b040567641980b040566721980b040564621980b040562563421980b040560721940b0404b4659870a0404b2549870a0404b0639870a0404ae539870a0404ac619870a0404aa534219870a040532219840a040530219740a04052e621870b04052c521870b04052a52b421870b040528721840b040526621840b040524521840b04032d651740b040360631740b0404fe36a621740b0404fc521740b040325653720b040338637520a04036e617520a0402ff657320a04036a617320a0402e9fedc9890402eafecb9890402e9feda9890402e7edca9890402e53fffeba9890402e33fddcba9890402bbfed98490402bbfec98490402bcdcb98490402bbdca98490402b93f3dba98490402b73f1cba98490403efdba97490402b1dba87490402afcba8749040 0x4067bc65d74b040679b65d74b040677865d74b04067565dcb4a04067365dc84a04046a86dc74a04066f65dc74a0404e9a98cb4b040464a86cb4b040461a85cb4b0404fb875cb4b040665865cb4b0406634ed765cb4b0405f7ba9c84b0404f3975c84b04063db65c84b04063ba65c84b040639965c84b0406374e1765c84b0405ebba9c74b0404adba8c74b04042ab86c74b040427b85c74b04062d865c74b04062b65cb84a04062965c874a0405bda97b84b0405bba95b84b040623a65b84b040621965b84b0405ff4a9765b84b0405b3a96b74b0403f4475a86b74b0405afa95b74b0403ef471a85b74b0405f5a65b74b0405f3865b74b0405f147b765a84b0405ef65a874a0405e25ed659874a040467a98ed3b04057fba9d43b040463a98d43b04046f765d43b040579ba9c83b0403bba5c643a040575a95b83b040439573a98b43b040571a97b43b04056fa96b43b04056da95b43b04043f765b43b040569a9b853a040567a9b843a0403a9a5b643a0403a795a643a0405a0659873a04053fba9d42b040431765d42b0405efb43d42b0405ed843d42b0405eb43d842a0405e943d742a040378bad642a040425765c42b040438763c42b04046276c842a04052ba95b72b0403ef529a98b42b040527a97b42b0403e9a87b42b040523a96b42b0403e5a86b42b0404ffa95b42b0403e1) (cond (Nat.blt j 7) 0x5da6ea7722c1018b72a76e2c1018aea772e28101df723b6de8101d86ea761ec101cfeea721ec101dd3b7e1da8101ceeea79dac101dcf2bb6da8101dc6a7b6da8101db32ba1da8101dab67a1da8101cc6ea761ac101cbeea75dac101d8eeb65da8101d8b2f61da8101d832b61da8101cfaeb61da8101cf32761da8101ceae761da8101ce2a761da8101cdae361da8101bf6ea721ac101beeea71dac101cc2eb21da8101cbae721da8101cb2a721da8101ca9bcea6e1da8101bc6ea75d6c101bbeea7216c101bb6ea71d6c101baea6e1d68101ba6a6e1968101cc6997f92c1014a361bdd2c10149b21bdd2c10148f617dd2c101687263b52c10168ea63b52c1013fb61bb52c1013f2e1bb52c1016d69d7b52c101bfe997b52c101bf569dd97b52c101ac6ea7a12c1013cb61b9d2c101bdd97b7128101b972bb6d28101b8f23b6d28101b8559663b6d28101afe97b6d28101af5bb597b6d2810159ea63712c101386e17712c1015eedd7712c1015e65d7712c1015de1d7712c101b86d97712c101afe997712c101af6597712c101aee197712c1014d6a636d2c1012c321b6d2c1012bae1b6d2c1012b2a1b6d2c1015961d76d2c101abe1976d2c10198eea7612c101aaed97612c101aa6997612c101a9e597612c1018eeea75d2c1011f321b5d2c1011eae1b5d2c1011df2175d2c1011d6e175d2c1 (cond (Nat.blt j 8) 0x440b96538050987ed872090404e276b2b2965d42b07b61d02410a6521804ffc0376653872b0599eeb6196811a0019f54a5a610c5b719dd5a4ed59e43f250a015a25830b00ac0fcb9280419d6e4066f199d1542e58491e5220fc7c562200ed8450725bb52c11ec0fc9658040670450a924e60f8703fb65a010fed958043f2e9601499bc18712a5ba6d43b06e9750ec17787a47aab93d42b0658f50ac1953d42b043f2e4e010fc9638043f254e01cb9d76b052fb25750ac10b965280525ea018f19843fb72e013fa0fcba68043bd2d59953c43f2dda010fecba8043fb7260163e00ecb95043fb24a010fec968043f2e560157a4b2281b803b61d414e50bf0a964280402a595810a965280725b5d2c15bb00ed745042a5486015bfb95d42b0400fa9218043ea506012a51a95bb5fdcb7ed4b04bd007e1bafed9a0407bfbafec9a0407bdbafdc9a0407bbbaedc9a0407f3caedb9a04067ccb9fe8b04067b7b5ba9fe8b040675ec9fd8b040676eb9fd8b040674cb9fd8b040673ea9fd8b0406717abba9fd8b040669ed9fc8b04066ceb9fc8b040667ec9fb8b040665c9fed8a040667a9fed8a040665a9fec8a040662cb9ed8b040661ca9ed8b04063f779ba9ed8b04063da9edc8a0407afcaedb8a0407ad633d9edb8a0407ab633c9edb8a0407a9635a9edb8a040633a9ecb8a040631ca9dc8b04062f 0x44a6d875a045f9ab82a5d4a01015a82adfcd2a80725064a4cf4187016313b0feba380403ea4d01ba3d42b04182b01c8dc857cd0ff2ffb66810cb9428058b42c56ec182e7ab6b7723061ab2ffb528183cb42a043fb20e01656572543fb61201131cbfed8a05af9cd83b9da13889d9ba83a5fb43fb5da014e3c87ed4b06e1fb52c1db87409059b1da1cf03fae0e010feb868072bfae2814637f4c8fed4a076e0c8241577db86209043f2996010e2a6c842a05ecc3e988201a9cb42a056ca9bfb52810fca95804254c820133d01b8dba018336ea143fae9a011771e307516d26100d8747042c45b96d74b0406bf1e81221600720af23eb96d84b0432e59601002891ec295b856ccffc03f2e901074181a97643f294a01ba5d42b0696e50a8166bcb9ed4b0407316b66bb47507d16516b5315ad3f94eeb650a8106e0fcba38051f5aec900ed9450403b65d41665565062ec4fcbbc1b01b4289f91fc1fd81b81c41d06118bad965a04ecb65bdd2c16a1011e0ba1716eb658e8167718072800ed9850452e5500361d1410fd9638059cd8e610a8100e0fd965804ea365b9d2c167901aa81ad1901b04e94803f2e8a0132d755ecf9c18b771b4c03f2e5010bc0725360651d8d803b59141c9fed4a0540fed6580697250e813a21fe7e30639055ec653d82b04006c53012a06e0629987e16c2a54c201)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1063b5d4e10ac1739842a042a5d4e01b6d973a056e80062e818d8ea5ca8163a721a052ec07f677b7a0578065a14e832e9da010668ee9f50ec1062c43b99c12f019ac7a07fc873d42b0403b61cc116662a224167065dd2d15e0181e1a417c00fd8750403fa1d412018e1061d4eb819ee6ae6ac383f32e75d2c10ef429ae50e810e33ae9b5d2c1062c032e94e0153a641a0519c32d4c6013807e976e7730e313d6211fb13e065b95bd4b54ddfc5da54f43901b83e361ff92c17361624f46fc7b61f90ac1d96e42b0765790ac1062e019e9ed8710904900a96500436594e01cbd965a0432e996014660cb5218043f802d4c90106286d7658e810ba01d994a9dc0ef196610a81062a83ac2d9486011d6e96dadb654e810cba6380432d8c60163a871a04073a73f1295ed1e712a064e94ed48dd841f8dcced42c1a06291c8c4bd4e610a8112f3007b37381280ad062d0720972b4bf060c0388073773e062f5cf018a700eda95043b83b5c0feda6805a6e8064f8dc818670f10feb93805518187e375965d43b047801dc48c7b2e5b50ac1b96e74b042a5886017234b7060a02e8041cd9db95b9cd03b432e54e011241002a5d5011f81a8753d42b055d5fd0072e73276a56a7304f40a95428043fee57612c1b95d74b05ad5bc5bf40194c9417fb7ff5ac1b20a965380569c32e58e0107d0618c02994d01 0x10b1b6c973a06db724e8106301aacbec39d19d85b5697dc1a63659843a0419770f52aa62a067e9ca6c852a042ad6b42b4885c529840a0429d486015b95b76630ba6108042e98c2010fba768069b208681a6c953a048b0889dc3257a0ac10019750602766e4064dfb720ca41465064d17dc19e90695eb0fdc768058c83f7296010fdca38043f729a0158037211c17e64a07327224fb7210241dc8e74b04ca6102817ed063cbb721d241008741304021d00c12742ba0a97418055f42e9886011a9b1d4a81a65c43b069b21d681759842a04193b07207000e0ba6508042e994e011ed57f4efedc9749041b41931a5c973a04016eb210e81063e8023c00dc84304ecc4067f68f210a81bad843a0418f600193700dcba205aed49c8ddead4fd22a70fba6580402e995010ba652804781dbb727a12c10ba52180697250a8101f81ef4c7e22305b2066903fb1da0100edc770403b7214100d5422040359088176b00ed545044d83fb50e011691aa00edc55044d90e90f00371940152f7af3b1edc87090407b76a94f51780f707c0c036508817640ff01ed56b4197d56f5da9d3cdefc19b942dba7d42b0570639d522a2642600cba628041c81a802a588014ee0cb621806db650a816ba3870cb65180432d94a0165a941a05969c868165a972a05a853ac07aa22056e7b4320b65d43b06db61d68176c) (cond (Nat.blt j 12) 0x10bfb5d843a042e418019ad06794b58c34ca8aa8e6e812f3d3402ac19a34bc7ba17e448bc2e9506010018a406ad818a67785e406ad03c019f30be2f4762066d428139002a50c010629c1981a2863b0dca43805aa0db05d99d0cf8192200dcb5204193a00dcb3204391740f00ca84106cf210a810b2b5c843a042c019a4066f03fb28e0100fba34054ea10a812fe27e0dca53805aec48a97210a811438fb721ca4107c065d12b5eac5bf2979d2c11ff0ba5408056ec0334bac875a042c02c9ff400be061d819e15419f762a2437299601061ccb842d5e8c2c81b02adcbc19a206d4b1066818dc18f10730743c1d418617fd065981d81dc1e0baccc41e57d42b02802b82841e89ad7fc0299484156eca6e42b05b0ec00a5324042d4c82010feca5806d7724e8107d07c00186c2ba0b60ae77c00ed843041a7b061b419b83019ee6210aa0640a3727065e81952a4197866f333061d4e73d5a962f0ff47f659841a041b41b8b881c057f4081a81b0a010bd0a6db210e81398ea50a81065f80dc8fe4b0403fa114133442826600fba66043ed94601002ac18612af665066b81e4ca43d51d41918e41a290618c0372e4810678d7d83729da016fb065b9947d065b0186900dcb62058881a60dc8e42b04b00ca9670437298e010feca680488802a58c01ca7e43b0724f90ac11aa065a82d8c8201 (cond (Nat.blt j 13) 0x106c84d94eac1b3f062b519ed7250e810a97438042e994601fec820907b27e12c127a5ee063fb65fa12c1973c82b06d765ce810020639103c1a310fc3326b437e0c6e83c93e0e8840018e33313ce6e7068c03eceadaccdf403b720c125ae81aaa6a6063b05d9ce93dbfb21d2413390c1a261529c3ac18a70e107d13b1a40e6061ac4f598c3b03a02c58f4ac42cd795bd42a58c6010b52332b6067dc5c85f80062fccb4b29b8c1a2c0f73a717377b067b82e5ec57f41aed6a3302b91fc03210d410092018bf068a81f81a6067300dca64042840372580126d062ec3ccca5ddc19ea0b54f90a10a36bf3a3063941f803fb718167e067fc4062802e81d88b45f41864067c6db214e811770085327045a98d0aa00062dc300fedc4041a230ee063801e5ea17d11d91e81c04067b40062d5e9d7cc1ae3062dc18bf0ff068881e01d83b41a3866b28187b475479111ed96a50e8107a00b6534041b419ea0018ad062f03f019ff0751c1878476062c83a8c818a03ecdc002e995810ba642804187206bb818b2071068cd999db019bf0aa4ee066f5e897b8192e783a43ac2fb29ba12c1a6c874a04ac0a98183606106291fd03ad6ab24fa0ac10eb067a81843a4006499fa03d818ae067e41b41a2f662062b0390be99f0d9818b606f0ee77e5ea062c0036ea041064a4196206aec600da843042facf610a81 0x106af1bbcdfc2c4aadca5bdc1a78067f07f9300dc87307fb721e4100dc86307fb61c2414c1a2a56b0648c03dd514100f764507b63dd2c1ed9f75b07b67ddac10a9b5d842a043654c2010d96528047902d194e1c2c1062d83b694e011e5a5d842a047885a43b72ea01bac865a040065fcc36d27972900db85304cd9db802e1d401066b419f406a801aa86e3375064cc7067b1ea6a7721a811fc53a1e2fed874907f21d024100db87105a9e9ae1d6812a8017f594e10ac1063b0372196013f300197c0648018fe36c06a069065069ac581bb81f02fc4d8ee01aa16b46cf2eb0629851670a6121dc8ec7b07723f9ec16720698c19f706cb3fb1d0241060b53a43f01f41a382a20a01380a10a20018f5063e81981941a671323686ea3b42ca6205c18fc0bb069f5ac180a87b6068a43d14e01a2764c065e01e0185af9fb0dc8ee01ac4cc1b4bc018f05f6068ded721ce81008732707fa1cca4137b1b10096327058c83f442291710f60b2499b818a0d97e42b042a5c86010018ee065c5f781a60071063cdf958c41b214018f50b4069d9aa510a112b3b1064066063a57bc1a3020dac2a5d0a0112b2e83606e23ac0c2a5946015f7401b61062cc92c4b4d064a4c001b3c34e7018f033e6cf00fec85041a3c127065b41b44c5f858b41afd6b35230be653942b0418e4380210c14106bf5fcdfc41a2a))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x43b6196012a3865c71b042c407bd0b806f941f508c1a3506bd01e01bfd0985218041af506bdc1af9067801b27301ac19e800c87430402e1d041fedc74905a067d61f72d281065a81bba66a5f45fc0605fa0eda858041abe06784cd43b6a5601141994701aa700c8323061d770ec1fedc3290400ad000003f04fec462f3aa771da81678203b659601001938064d8aa87dc4b076dff12c13ec067d03faa5601eafdb8a0400a4cb8740905c889b03aa5960196dc72a04f9ae1f712c1064bd1b87c42b05ab01a7b001f81aba06b8018cfa419fb43f4c90ca873dc2b041bb6062e8007c67f0a9305a0e4af3cd001ec180f9819a4067e01aff07400db84304036e114100db87307b63f12c1064b0c064901b7e00c8735061cf10ac106de96da996d0ec106a999de1d710ec1069fe5f710e810a65108041a67fedc4090545cc8281832c40b040067801b41b7a06b8cae818227263ae37806badda81a797b0063141906067c07068c4448ee018819ea06abc1aa91393485c1936068f41981a108296e1ce81079fc87329059b80066f41a8d06ddceacaddffc1a76fed832904036e0cc100b8430041a2b06aec1abf06af41ae53a42ce0606b0068dc193044036e1041177a9d842a054ee10a810e300a9212041a7f0edcb580696e10e816f8066f832e88601bad842a040066c419b5067bc19f0781ab4 0x1a7b853a04372e5a017c1b64061b4c5d48281973c42b042e5cc601001a3906e8019b354ecc19bf56f5670eda638069add4e81001b2306bdc4a4f3b006d8c01d48441066ac197b96dc75a05be83b658e01004a41f91e019fc72206bac18ae068d818700a70aa06bcc1ae9066e02e9ea9d4f10ac10aaa9dc75a041b236f83f4734525771ca810018a04e674186c0a306bbde980124079473602e03a50067ddbf41ae6062a41a3106f07108bdd3941e8295a9c19b3001aeb1235c2dc3a0f067d9bf11b81a2c601e11c9d066ea996d0ac10a65318041a7ea53b42b0402994d81007652105aa5eacaddbad4c40321c941066b02ba1d710ac1965c42b05c9a1cb102c106ae837258e01639821a054c5c82c10a63108040067b43d41be606b95898ad419e4066f81b03b654e01347065e443bc00a9654065b71d2813bf4446fb001aa30f10664605be00c7645041983a0f5e16f94bb95dc42a04ef0006af819bd5ff06ae8ee16fc39800679c3b42c90e01a6a06cf437210a010610a006fe41c3106ca81b280095434042ad8e9406ef01abb5fc00984340419bb066e419b30965218041801af55eeedcf74b05843700cb847056d96d0197e069a296e18e8106ad01b6e371d281008632704036d90410adfedc70907fb71c641ed6f74b040321c0c16e872e65dc42a061b710a8196dc42a043b594601) (cond (Nat.blt j 17) 0x5da019660638019205660096536041bbc6120ee0bc1c0372d1811340bc00edc45055068dc1a6b068b41be673d77b0ed06ac41b640ef17d3e19750ac117a06ab85b87d42b04506df19771ca817ac005f83cca06dd81b6e072fc1a6f069b41a6b0699c1b2d067a4406aad5a44942e85f17845a02f403b619017a60ed6538042fc017b0f06685f8863b72b04372e160106ff50853b72b058943b614e010b685dc42a05dfc0069a03d9db81bf906a881b3706ada196d0ac10e2068ac01730e8067e1fd019f406cfdcc81af60dcb758045b455b55af0708045fb068a430f016b0dcb8680481c0170067d5cbd6b41bfe0ed6528041b3b06d9c1b3f066981a3e67a5fe069f02b96902c5cb1f80016e0ff0a7441a3706cf8006bf85b401d509c106cd9206cf018b362306fc01a790688c1aad863b42b056983b618e010fb35de5fa61b714a8106d9c0068f45a01f04b41f403215041fedc549052c41a6b069bc1ae30bb0fa069dc1bf24b500cb877041fc18f6067f01a74066071068e02c1cf82c81b27063a81a7206206133875900c87550721d4ca41508066f00214c94111973506de29ae1ce813059c4dd5d8183e0f206a89dc21f714a81004fd6803c21d3102c176d7bd96dc52a04c980061844f02c429825d4860173c574179067a83b214f10ac1b85c42b0614b102c196b853a069ae14e81 (cond (Nat.blt j 18) 0x432e10a0106cb43aa54e0100b8641046141be006795fddff41b2d06bac1a69cb6d74b0594edcac1a9cb65a0400a76b306ac40063f81b34064d02fc1841b2600dcb85041b6316206f904c1ac5c8c197306abcc7af875b42b043aa14e0106ed8e753b42b07f72dd2412401a706a066c802614c010ff068069dc1a673e406ef9906ea81aff5376fd06b8c1be200c8745044065d81aa006400dc845040372d14149aa0006afc1bbe7b7069cc1bba2c184a0fea96804306edc186e069b8188e86cb75a04f001936064c1a881b380edc83807abf72281fdcb54907f72d024183cb52a05fe4006ceae0f10ac15c1a6906ec0193f0096534041bfb0c186406eb60edd4a810649d9e418ef101a7919df48001b3606ac81bb15b72dd024100dc985043b721a0100dca90059da18f10ac1a9cb76a0419e006ed5ee0006d841a3f06e9902c0372e1c1063f81ba3060e81a3638035d954106ea1ba41aa506a84ead0d98fd8e55e51c9c8c32e14e01dcb8709041be0cb8d74b05ff8182693b852a05ddd29032e4860106da6a7f61a81b9d852a05690006d8868c206e81b841a7f3a30e1569001aa70edcb88046841a330aa4760729818a90ea9528053a818f2dc87409041b76060b400bf1419020018af0085323041bb50098534040069f018ac1a70bb16c0bc0610624f206fdc3f03b6a4a010f606b8c3b6a5a01 0x10eba5380400a10e90720805d6dc26ef067d41b3f070d0186b001b6c271064a08943a01a300a017e2002e19501070c832e1960163a7ba061a10f94f01c7906cf01b3895d842a042e88e11303e01c2443966100dcb97056932575d2c152d0ec9538055b00065bc9a8f066bc8b819211b40e1068a41e49a019eb48196d7b5071d0a070e9026362b63343d53796b875a041b741444340fcb968054db2e3f52c106bc00063f4192357d3ff153a4988006ef58b94c802e610c195b842a04ff10b93995e88fc3b2e9a01001bf326106cd01b2e06ca9dc8035d91416e70ac4334be4faa9ed86a064ee10a8122822506fd018a7b9d842a042ac00658419a11a60b3067ec1ac2c9e6252989c19bd1029f72e1d241062901c2b0ea9218041b277fd0a6001b666828c3b2e1a011e06b9b85d42b041aec06c901ae206b801c2743d443fb21a0185cb42a07b2ff52c100193806ca42a819f2062545f41ce800b864304192507c29cf41b230708819b5c87db4b041ae67e80be29c169570066b03b2a5a010640ea9638055f06ae58ed0ac10edca680403f6d1410718a9b214e8106ad321750ac100192e241beb067c01822060a01b3806be81af606bc81a747306a86a46aa3832a14e010ec853806a721968106ead5943fb2a601db6f74b07b3f6e28100192706ddc1af80985318041e019e04018ca06906453e065))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4ce003725541b6c875a051891901a2006ff8ed3fb255241c95ed4b0518403fb2d0106dcc1e2b073e13ff14f50ac15a2ba7c53b058856cc2e9c8601067881a8193ea7d852a040077c019a63af074959f98e01da00edc768041a3d075f43b725a015ba96c875a04032a58010eba768053d43ae98e01434ba7c43b050d69b1d4e81073ac19f4067890cc3ae5ce01ebfdc9a040070b4ae01bb007795c1ed411060941ce207b1cf065949f4906fb59d5ddc8076c1ec4c06eac63a477d073e87811e14a037254e01073b657210a81a6b843a05688372e9a016292e04ab7c1935001bab2b32819601e82782cc077801820072f41d8372e4e0166f0b9642804506e901d3167006f9bfb7202414a31818a996c842a041ceb47826f064b8372e96016588cae807be96c874a0437259601001c212aa1bf00dcb8404032e10c1076d5fd41cb206b070f81d26064e4032ea04100ca84304182d2790edcb68043b72ce0126363d3b2bac842a04ec9d90ce4c84c883b728e01071a01cb6072981cbc63a842a0403ae8d013221725bb2710c1c707b10087426041b6847256952326906c909c4ee4006fcc9f8197b060958dc032610c106dc02b49d818766386284703a84366f2437fed84090418f537ea6d852a0418fa0ca6218040639752a058e5d0a81063e25d3202c1009d4186e27306d881b3e6f023f2695b0 0x10eda8680476a6678071903aa50a012b906abc18236fb6f306bdc1c2906a8c031d9541075c41d290748c1bb8062f81a2200b8743056ec1be707294ac2a3b712811e395a843a041d74001c2d1ab62e067e119859803721d4106f8c1ae1078e5bb57f149c988b58e075c0f301d6a356904074b01d2406d9c1bfdb96c74b07723dd2c1441e801a65c19b00794fa0eb963804d001ca40709c19f200c9847041be9078e4b883b650e01070f85bc03725dc100dc947050f0bbc1ab806ee9b901e305f34fe23900a965204c075981d64ba5c43b04a6640feba58043ae99601ba6c43b041d3c576b5c963a057c01bf2073d45e819a44eeb96c42b0725b50ac10eb9658041bab62500fd8450403202f92ea073c01be90019e24bf0ab1002fe067078ac1df4060bcc1742f107a3819e1067e4fa92dc1d604be0a953180402a54c810fe63912d2e0069845c7f721d24106ea8bd01ce5072ed4c5d02c1635065ec29d79d5f6e9710ac1b95c42b041a6d0eb9538054b9b6247d8e948681c87fd4b042d8c420106df485af00bcc1a6e076b81824077a5c078801d3f070e9093fb7212411232e506e0edcb98041ba0066d1999ab01df63bd070b8ff01d33066883b69da0138307491580cb802a58c811e14d8a819ec2e80744e53f1466065b91a0fccfdc1d418f0065a002ee066c41d304ae067a5aa598edb254e81) (cond (Nat.blt j 22) 0x418a1a5b743a041a320f66d962800db745041cb9b7dc94a0419aa066a2dd3202c1b4dc42a04b901ea6a5b943a0419ff2e6a6dc43a04036e5041567066841db470b8ced89d696e5ce8117012726ab97c84b040736ba7c84b041d1969d0e81001c703785c1c3d0dcb848058738070d01c36070e01c3a07b901de300ecba2041de806d8dac5de5badcc41df2066c4f3e40689c1ea1079aae97212c11c18a6060e81c683a10c1a223c3c4cd0183608e94efc1daf3a95ce9c1978411072993011fcefdfa41da826642b00dcc1b60066b81e7e077941def068901c32776070c01c36072a19b037258a01060c438c8066ad5a419790fd476067cc94ac1a97710a813bb362076cd4ea50a81001c67073d8dbc1de1077ac1a203bd3819e26aa336070b0025d944156137b065065c43b699601a6d874a041c3f378065941da6101ca16650bdedcf84b0419720f6a6dc42a0419e946e00da41b36066901e74201eb66a4fed8209041c25070a419f5c97d84b04c989379973d82b04037250c10ed975807b67e12c100d882ac1946072a40321d1810b9472070070c0032e1cc13332ff72106bec1a236b56fb53336d5c1d6c476064e41963699a41d7a4b867b639060b5c973a04d903901be8365c97d42b0419b3368001cb207390180299006fe01e6a1b33302fc0edcb78046bc1b01a3306bb41c6b398d41daa 0x11632351a8068f40241cbf283b72120114036190c148036d91c10729c1c7b175131853b42b05ac81d667b00618803e400db86104ca9eb8ea9ac01a3612e003069e4008f84cd80072d8f801fc1efb07bbc1ca50728c1ca1068cc1d6d18b070a402e0c941241d2672a061a8ef87bc1e2f076dc1f20070b827a03b736832f3a6063f898c1dfd264664001cb4072d41cb6201d2507d072847b81db607bfc1c2d729078b81ca30739c18b9072a6dc84a0402990d01077c819ab063b41d3900c864504ee9a8d6ba5b72128163f331077d81e30a5b963a06e7721a81001cac072b4edc1caf076071e003619141071e4187d00c8545041a2807b901ef006ff00320c941200321d1c11e34f9fdc8709040321d5c13752b506388e90dc0385de0de1589da9bb0be02ad9e56918dae9b20ec107e077b01dea077982bee9720ec1065f82a02ac3df25b612c1001d2407294eb41b01c725c49c1b8032a1cc176d674542071fc18bb1200a6068e5d9cdfc00728d406a071c1506c76c071b83066915f81870081b7c061a1d9819e670fe44e01e7f5c03aa0690719c311c848bc1c6d071bc3dcdf418a5068dc3ec1815fc1cbf2b2066c4bb41de0061a44c98b403a906807198021d088100f874505bf81eb8071b818b4403a81df5071b1106876807b881bee06298372dda01072d41c6907bac1de807788c0f30f9379)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x107806d909e09d81ab8001b7b2ab078801ab7001d41df706ec0db422e2065808f01cea074989e01860078941d7a225001d41baf36c073dc1df67f507b901ef7075841d6327c56506ed51073a4ccd2401d21078907e83f7f6e1d24100cb866041a47ed9141d7708acc9078b8b071f40072f01cba638ec8fd4b072bae1a8122b001df006ebc4071e41e2ac87d42b061f2d0a81072dc1cb51f96321f7004b65d42b041cb56306fc00ec8640444c07a3224fecb74904f65cb72a050001d7c06606507ad41ba033d074c8036e11c1072e4c8c32994e014767e43ac12400eda85042d802594c810778c0361d04100db7410418a6077bc02dd09811e0caed86a041ce61ff06698025484811e30678c19bf220268db8f74b0432d94e0144187f247dbb3f6da8100dca67043b194e01061e805dedc1ea85e806eec19ef06ee41c7b074941f35073a41ce70738dac1dec1c610719c18f9079987ec19e767b0bc5e1181cb900c87440421a77e02616e21b3001cea5541e3061c47e01d7573927d1f61a31fa00dca87043b72a6010120739c19ea0738818f47b207cc01c626760ca8658041ea206ecdaa819e15bb06ed41cff070ec7d41d753eb072e41cbd5e2071d560ec8658042307682c1eb81cb01f01a11f2061b1cb87b07ac7b40073a4f7af0c954280468c32548601063c5cbc32a54e01061a2a72e1a81 0x107f3fd3fc074a85d81c4dd01d620730799418c22f506c07907d271001cff073f59eee1ff52c1065ecfb86a049b800b2078cc7a8af08dc1ae406ae81e6107df81a34238066f88c41e7b001df70b106fac1ecab81ea8078c8183107c801cf54cd07ccc1d7d075fc1bb7079981e3a36506bc41ced072ed9e0ae698edcac10799c1e3f7f4072901d3c07afc1978063d8d841b420a6060b8ae81ae206b80ad8cb800ae46e06ed41e3806bbd9d81e3e074ecfdc1cf307d077063c43b194a010c9a5fa01c418f2434068b01ab60ca9218040077c81bb2078d41aec673078ec1d38063b01ce600f7655041cefecaf76b043b2a4a01068941a2706ae418edfdb8709041bc0074f029c2981be10712a4079f81981e282bd0609c1ef600c8641041d28441cea009652204707c9c1d71075ccab0fb41bab575078b85941ae566c078f01e34070071e41d31074b4aac196d063ac18e54aa06222606ad4021484c10672652ae072b2a72e168163cb82a048f43b718e01ec6f74b0418e2069001bb906927c079d9e07880ad41be1065a41df67a3074bc9801e2e20606afc01d484c1072f81c3607782a72dd681271076aff6dd024107299de8b888dc3b218e01238001e41ebd075e81df106ed01909dc1e712b00788c9e01ba4062981da8073b9de019f4075a09fc1b6406823500dca85048d81b7d075f40) (cond (Nat.blt j 26) 0x1183b29da010eca958041a250678c1fe5076bc1d7307fbf29f6d2c195a743a040076c43e81e300fb3c1f6b2aa401d7407f91d076801fe8701ef907dd01f65071b8a64b00c9857041b6f0edc858041f271ea1c1d6e075a9184192006399fe0fc01e2807b9420ea17f06791e076a81ea9001c3f066ec19230ea076a43b6a0e01ecfda8a060e9d0a81da7fb4b0400f200ecba40403fb2d4106e801f33077c81c2c481ff63e907ee01a6a33e067d81de007ba4d9c3ecfdbaa041ba17ef0e1066cc1a6307607ab81b2f001ba4060d0b070e3b2bf62c1631001da307cf49f002e991c1075941fb5341eea07fc4186d2a8283843fb256017ee00db875041927063cc1c39075dc1d3f079e81fb1068ec1a3f1736b2067bdaf81b2907b881ea80c96218076e18ca41b86d42b041a3ac9eb76a041d31074bc32a18e01eb7fd4b04187f6af0257290e8100ca9520418aa067a01d3607ea00075d81df706fec2ac1e620709db44ee0800b8645041c2232c066a81d6400dba85041f22074cc1d2f075bc3b210a01201eed076f83e818ec079b429c58dfbaa1f6d2c1d87fb4b04183a077abb3f61a817b9276001d6f47950290183a07ca41da6422242c030a0081d3e074e81aec065d0196c0e4063b134600770a307d0a12750028c18394c1da542120032e190107e0ae06fc883af078e41f2765c842a0596e10a81 (cond (Nat.blt j 27) 0x1068b4e078d52c4286d0a800ca954041a8329486010c1f0b4f04ed4ad06de696e10a81001eb61630730639441ed07bd01df12e5062a7fb2e1e410740800638c21eb07bc81deb201e2f1280bc32306dd40162521063887078b92a81fe4078c01c7c0a20a1990e41f3f077c85f81ef1076d8b9d3e9ca43bc282806ac8acc4e01ba0069a01e4025884810a00630b5101dab076a5c9c2bb27ae1a81075ecafb8b041bc1e6d06f94037d069cb27b61a8106d072004f04ec1c7607c0a1810cc1f3707ce41bee70c0a0881ab43a8069801a6236107cccec4732833c06de81ef906ab97183069cb21b50ac11c94c0076901da27ebcb7fd4b04183feafcb8a051c80136060cccb91c40077ac1ea7135136181ffc068e81f2d3ab07607ccc1a3c071c0283a42d3a2581dc1f31461067e01ee5441de2076f8ad81972ca9d76b041839351be972d0e81a5c863a0772fdd2c1065b0ca40077a81de6079a44c04c51062bc032a6141071076d01ffc07dfcaf81901c01f2b00a5434041f2c4240a0cc1da50768c1d7f06bfc19a9a95cb4b0419a206680036d914100dba450418fa22a061a32a76dac107ce83a9486014640edca58050de97210e81063c85076e01db4067ca972dd2810f80ea865807f72dc241064fcbf0007ace971d0a812b2067dc7fb4b041e2e2f9001dba12006107bf8fd81f7907da81c730ef 0x41dfca6b821a072e350ac101e0a1ece070bcc63a07ec0075b341a7e33e07ef48cc24f50f2062b01ebc01c56c07ef0fa01e7507ba4e301bab181bb5121069f41eab0729d233d0788428734f907eb91b45a9d852a041bbc43137507cacddc1eee5665643f5caed85a04699107bac1baf1381a00bb06bfc182f17fc9ed85a040079818079c4a201ba70ca6508041dfc0a1b93d01fa9281baa2c1a783032990a010a0e83f2a5a0133610dca5fd4b041ded00e070901c3c7231790123432a5960107a801df60a1a01aa407dce1ced0ac106acc1fa200ca9640432a58e0106e843298c201069b8021d014100ca96204cb01eb8079910f03294c20106dfc5c01aef081de50778ccbc2adffc187d272072845bc1f2406eec0070fa14f50ac142308187707a9ccc41ca306bbc1f224a206ee40070f01c7e32107c852841bb80030a0b80105d1ad00101e2c7fc00307fa80081fed001e2b078a41e2807b8d4c418f20b207dbc1f6d4675d11fa068c81a3607dd41f212860a2881dfe07da4bc818b607ab91b050b107424e863d72b0429bfb5c8241c9ed76a040078901ebf16e16d063b8d1f607bf41dfa0ae07da4bb818b207aa81a7c331068b802590d0107d91216364ddcde01941b7f63b842a06972d8e81001e23078841ebb529063a891f207be41df62ea062b81ea6077c81a2a0c96428042a41f6643e)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x142d07cf01e6a0a2e8f4040a3d81ff307fbd9f44bc19f624032a5581079941b29342ad4f41b7d00a652204007c07e07c9d6b8c35706107ff90a89d01eb706e06afc1d01c4dfc1eed1c287d00a98430419f2076901e6214a06df81b7c1e307f8c1b6207500da853042061c418ef535073cd6941f76064070b478400fcfeca84904590e8c1f2b1e6001e41ff9425067b81bcde81e34078c8197e37e061b83e800780731876c1ff842406806ae41b8de5da06f84078f41b3d081e33078c4df43e4186d063acb801cef7b01bd07dc81c29001c81dd69dd9c6f5a07fdd08c3078f01b3c06a7f707ef45181eb006706ae01b4de02530073b9ebc5d56801f7106f0f8070a0186c1bc7c0071076641ff64227661bca95db4b041e3a0687f507eec3101eae06506ad8dd8282907c9818e41e107bd10bc1d7e06d001b3342507bcc18e3001cc1efb581eac0a2c018c194d801a7e66f1a1007841c828691e307bb41ca50a18c1eb1541eab30d3730f107b841cbd062064065cb8eb4b07b2e1024140032e1141078c81bf6078a81d7e06cb0c98da6b852a041bf306fdd965c8681639721a05188329946010ca631806dd750ac157552646c07eedbc001b70680a0fc6e4b07a8432a58a01009862204d9c39432a586015c1bbe06f901bbc12a2fc0ca6108041b37229ae1ca8107af8021c81c1cb8ed4b0428e6 0x10cb642804007bb03997d81b277e907fb82937141eb7261071a56f41e6353d061ec007bac8d0394407ad89801de4069981c3006f80a9832e90e0177c7c187a0a3a002e9910106680186107fac1b240a4d1f981e60061e0007bb08cc2fc8c5407acc28340a0b849450a1b01de100dcba7041a6270182c070b3297612c10ecba580428fa67f639071f9e8c182b065f01b20060f4007ba08bc1f660bb0a0a84842933401eb307dec1c6107abc1f6b07bdc1ae9061c43b299601201afe00d87400584371a600cb985065b2e1281a5cb84a0418250ec9658059e01821ecfdb9a0405e62260b622707a9c1b35cb6d84b041eaa06b901ef40a3d0293207ae018330a3d81f26065c09855f49f83fb2df612c1a5cb73a06dcf60ac107fd01be55ef73106afc1eedb97d83b041ef8076a8806ff196e50a81007fd6fcc07adc7f88801ea407db01c32079f81ea02018ba076a818f8241bfa5a60a3a95a0196aca9d87b041e460a0801ffa628772a6b874a06e9b612c107abc1f395e823db97d84b072e7612c107bc40196e47e41eb11f800edca2041c2b063c55fc19630730a2b01e7d07d955841da306fcc1e77ca9e84b041e7826873fba5d84b0696e1d28107af81ea806ac01bae1b3002901fc1ef307406b941ea70a3944079e41aab06ab5965d0e811e907fd54e5d0a81002841c4e8828be0640a0841eba) (cond (Nat.blt j 31) 0x17be06ee9db588dcd18981cbebad852a04066306612e0b02a41330a0941fa40a39c1de60a4981f725ec07eb81d606394ba0645ea6418ee07bb90060e14b98fdaa54ca102c17b9072ed4d41d6f0ea00db755043b2dda01526b53d42b07fb2e124111ffa9ae54e81dcb9549041f73075cc1f67064ddc803105181ce71c8002a09ec9f04ac1cfa073e10bc1f72a6cb73a069b2d4e81075c2dcf50ac1cb5d42b041f620738a5ad486810a961080406345828281245c9d41f750a2e155bb062fc1ebf5bd07dfca007621105ff12a97ad7b17b41ff707ba01ff5076d828f607d881d306290a1a40258c841241cab398b9ea436700b9425062881f3d073bc7a6cb95a04027163b721a041c30cb7d42b042d832dd4e01018b09b41f6307db428b05b507ddf72e10241074a1884286163b852a041ca35b1062d41eb5066ec18f8062f81d613d8e5486810cb9318053b94cdd4a102c1319520a0400f520999fe002a594415240629c18f17bd965b42b041ce007cb81f3a063c6e5f50ac17ed539721a04008336c0f60a0d8008292c003b88fc293907b8c1ebf07eac1e6734a07dec1f27a53b82b041af84ff0a0cc407bc0186b06fd819a67f022406be81a7007ca01fb700b963204e981881f330779418c1c3763b942a0400ea23b07bc890a4d41ebf07e9c1e6306cadfb594ee0ac107df840668adb61d281 (cond (Nat.blt j 32) 0x100a96340428b247a067b41e210a0f830a1c80361d541077b81efe07fc93d01daa001d2707ca418ae43e003c9a945d42a0b98283f0a2e5367e0678028f3521066f81f78071f818781c183e063d4183f064a0edd1ddb8c1df6077c83b298e01072943b2d8e01066e81877077f3abf6e6810fea638041aa0a6ed85a041f2b169350b9e9c007dd41da40ec2bf16f2e05e9063b4036190410a0e00372d9c100dc647041f2b2b707cc428b0074f41d3b074e41fa547018346e6ba061c019e107a466063fe9b2e1681071f1184767700aec28ae101d3707ec658f10ac1071a11b0032e598107b941fa3060d43f41dc007fc059c3ac1f2207c801a6e4ab469ea8fd4b041c6507f8c1c25001fed07fa8ad0fe50c91fe1d750ac157907efc1eff07bf41fb9124265064d400e00766732b407d981c6c0a0d41fb4067f028f7075c09e81df60a4d81fa22828a70a0b6a72d8e81060bdfa01ae57e93f7063f5dd01efd073c41cef7bf0a9310806db61ca81b6d852a041ce4073a01c700f706306293b721a042824067fc2074ac1fa5061881b43cc00702ae062f5dd418610b97538072e761ec100aac407eac28ee5f307ed41ac80600a6b41cbf0087325058ee1ca815280a1f8013213366706a2a607ea01d640cba648041f6f0a4e81d27074fc1d75066e4182636b7ee0b1bad875a04fa818f07bc072c01ef0 0x419370a0d028324a12e60ee07df830ea00ba65705b902f97a57a9fa828fe075a4284193807cd41c839006e71341b70ea3260a0c81fba0738018ba0756e006880a0884a607fc1eac1da8502a818a77528c00a2e83a4c941b21073078941b33d87520904021d494107dcc1f6f07db41f7907cc57a41c13b82c82829061f4282f0a65208041ae20ea6218044a6b842a04032e988147f7a43402fe43816f2b00668006be1ae1ad2ff06c6b707ec41cb70a28028a8601dfd116901cbf7ad0b75218041df86fb077a81ff80688819e4079801e240fea76804297f0a09c1ab907d076fc1f67067cc6941ff35a6077cc1fe701aec6ac2f8bec4a0bf0be81a41dfa541fae072d0e726078b1ad019f60a4a54dc19f4062b81f3257a4690a080c241dbaa9c853a0428e493c852a043b724e0100ec934041e2e0a2dcc072a828ed00c6320052b0032988814a9068881dfc0a0801db8ecbfd8b044dd1cc06b31201a32f46ac067b003fb2901065dd398032e5801067d89077e15ec1ffc076d002f1067cc19b1077dddd01ffb00cba60041db257a0a60a394017e6ae2ef2ed71a9c1fa10729c18a10a388a1020a1e0807c941ca1181fb90628918819e507894196f0c19af01ab45f4bb4bb036a627107cc01efa071f11fc5067a818a127806790fb8196e0ec96380419ad001deafd87409042874074ac01792ea))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x14b256c6bd0a2f83077adbab2f6196816ec062d001211ee33f1eb33d081c2f0a3b81feb067a01fa362c067ac18f14a00668d9f41a6306ded2c15a92f0287d4b2067a44dc29ef062f818e907f9d9941a3506bb419bf067fc01ed06054f98207df81d7e0a2801ef606494b8c286a069899e54c406fc1691ec0ff33d0a1d01e2133c513884c90062f018e707fbc1cf5063bc18b50aa6f5068d59989065fc1b2d06c8c1fb107eac80819e94fe101a614b24e61c289f8006fb1eb1680fe33c4d3841fee073d018ee0a96f4068d1e581a360a5a55dcaeaa721d6813364a800598ce6a5710ac1066cd3e90e01a3d96cb85a0538401e1068e50b4b90cac4c019e4003e1bd47947805881fe8073b818e80a36ee068b984028b52418ae0e65218041b2507ea54801977062d0c3bd065881f7f07df4fd03067d454aa22895cb42a0419e000cc419b37b6067929b2dd68101bc07803cccc484b600cb846041f5ba01a2a0a4f55ad2f0b803b2e16010a0ccca91f006ed1bd13a32d401edb981a280a4ed5a41fe0073981ee2076b01b7e06c81fbc8981fa407df01d6ea53c42b0425ee0c292207601bac6eccac4e03b8cb01b7c07e881daa4bf0d2c41fbe0739018be0796e406890e181a260a4e559dfc81c51e4c9c01ba062f4196d0e6072dc1f3701ba44d86e4ca83b01fbc0738818bc0776e206888c11c734 0x400a39869001ba00ca9770403aa00cba520403a900edc440402370e0005a0021d0d810059c0361088100590184e848c81e2306bbc182e063d90e403a11ae7612301640607458ce805074e0800dca91041df147106a8cd840369d0c100d874305b94f99bf818f20a2ec1aeb008b48a8df9916037c73d2c19fe0a8b8292d071b802610881074c428290a0950cc18f0081975065e01a7306385c981cfd3bd0a2e5bf9bf41ae96fa72307694022837b1a813d60df1773b241c6c00edc9204292a0a09c1a2500c9652043fb196010a8a59bc29640a5f02aa9069ec28b7068ce56e10e817e75a3071d2972e0e81c6ed74a06e0f5cac12260028a8484d48804d81a761c1dee068d01eea7ff0a4fc824a065bc40c292396b874a041fff07fec8c0196b53316c338007f110a2990133134221068c81dec7fd141ee80a4f461c800ecb9404196c4673650c287b0f34ee96b842a0428ae063e01ae0076b829800a28cd1301fe077a5fe81a2f00ec985041ee40a4e7fb20ca4100c84300420659c1a3a069b819332f92b9076a85941fb4063d018f2007e828a21cda44b0636b737074b4582e5710ec1076e002e5940113a0ecb65805b9c1ab0573fd87329041ff36bb0a3d93b001829610050a58801029630030a5900082a66007c1c80d8448c40a3c01c314a207fb41fe9063cc19ea67f066941fa5069941b7d) (cond (Nat.blt j 36) 0x429740640c00ec0f60a506dac2e8707b381b3f062e02f9f06f142bc1a64078ac30a2ccae01a2e0a5cc18f6e1cca41002b2706aeae5b50ec10a8bc2fc00f20a10e80c1dc1b3b0a4ec1c01c41bf90a2bc1f819a5b97d43b042a35003883c01fc1b650a58c1bb77ab06ecc2ae50a5b4293100db7470428b60aca01d620a8b41d81dcf0e00a5f8292a0680677c1e4ac418270a2b01e76141b81cc1c828829380cb95180572601ff06ad02a322a4732840b05ebd464c8281002f0297a0a4068e41e2006e181b0188026906bdc026806cd0026706d8c026606d9804391ae010e01ba0010dd98802e206b8002610729400f0b95d83b040432cb7d43b0400eb06a8800eba95d43b0400eab75d43b0400e6a5cb93a0400e40b30038c89400e2a5c873a0400e02f20038a996e0ec1002f81d28002fddb400be965b43b0400bc0749800b8460002dddc001bc0b677a002d86ec28c00b595b743a0400b20749400b4074a000b31b60628003f41a6006d4192a006d01da800fc41e6d007f01e6e01eb9e9c03ee57301eb1d9003ecdcb83290403ea17f00fa57a407a707e8803e707e9407a507f8003e30699403e256200f8938802715fd00f80ae403be1b1009b83ea59601009b1bec017e57c009a9e9c0269065880078069940077067e803b600edca60401e100eca950401bf00dca950403b15790028e4063 (cond (Nat.blt j 37) 0x10be0f610206ee000630612cc0c3c81920143c43fc3882f4aa41f0293d0a9803dc1e730770e41b20b60a6d7721cca410080617c9063f830ef0fd0e00bb2a707a0a4ec2a3e07646b0a48c8c58ec29b996cb42a041a750f507bb00103c82cc6e43b8010800ed3250401035690060e40061240050a3bc01028f00030ad9c0082b7a0134950ad8c30e3063c83c42d01ab29f50ec10ae0a9c49e81bf053f06d067883a4292e07b802a311b8069a429ac0a71ae0e3002b610f60a72040819e10a6842ae406badf9c0342a710798aa5f50ec10e50a5e42ac1c3500f0acf82b29076d8284296c072102a6f0a9ac1e60c97d43b041b038c2ee5b2dd68100c0acec3c01b029630ac981db307b0e407e0a5a43c828e90a3bc20a172922307f0740c01c3bc2802b3a075c02a650a507f0be06df8d0720ad0640a8a429260060a60ace41d6f0a9901ac3cc183e2f9066e5e9029a30620610b10b007ab441fb0ecb968044c41e596dc86810bd00806be8eadcec032e54810bb2c1eaf280082cc00c2f400c39400c2f40082962001b710fc0f207e1c29ad0a4e53076077062f9ed828e30acd41d6f07206e0700a8e8293d0b70b5078c460a2e6e0f50ac11f60660670a10a50a607b95b872a041ea707a842a54420195b721a04008293406db029a80717b10a2f82b3006b0b0078b03dce062e43b42982ecae41a2f 0x400c21c906194010c06188011623720c824100307ac800cb060e4008a49f0046c3c80102aa10050aad8014f0fd005341fed006143a00141de70050a9d401429e90051210050fd0050a5b8019c6ce1e200535b32f00430c8000cb0a800212d0115542d65c29e60b41841201220fe06f801dae079f91e02aa70750a4c05a02d82ba200ed725042dd99f2fb5d28106eb82966069fc2a6901415306bcb6ed4b0439030a41e766406cf0012906ef41803ec2002dc3883c028800c2fc0082e80084a000f20e3))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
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
        exists_eq_left, v292, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
