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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,false),(3021,false)],[(292,false)],[(18,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1095310804013906531080401380a9210804013609821080401340b721080401320a72108040130097210804012e087210804012c0b6210804012a0a6210804012809621080401260a52108040124095210804012206521080401201210b321080400fe0ff0a321080400fc0fd09321080400fa0fb08321080400f80f907321080400f60f706321080400f40f5053210804007e00fedb404007c00edcb704007a00edcb504007800edcb004007600edba404007100eba9304006f00dba9304006d00cba9304006b00cba9104006c00edb8404006700ba98504006500ba98304006300ba97304007a00d987004007800b98700407402ea59c101b00ba9650406402ea58c101100c9860040440325d90100f00a9764040380361d80100c00c87600402802e1d88100800b87600401802a1d8810040600098764040000000f05d0098762040000005f0402ea55c10000001fc100edb44040540261d18101300987440403002d9504100a00a6543040200259504100600865430401001d9504100000013c10065437040100261c98100000007c10098724040540210c9410130054325040500310854101200c42110404002d0854100e00842150403001d0854100a00742130402001d084410060064211040284004321204020000027c100432100400c014c41010000002bc1000006f0400c84081 0x126bcb74219040269da74219040267f874219040265e874219040263d874219040261c87421904023fb87421904023dd86421904008898023a1fc0ab76542190400b6ed7630904007b1e4ba98109040077ba841090401e30fedba80401e10fedb980401bf0fedb880401bd0fedb780401bb0fedb680401b90edba680401b70edb9680401b50edb8680401b30edb7680401aa0ed97680401a80ec97680401a60dc97680401a40cb97680401a20ea97680401a00ca976804017f0ed876804017d0ec876804017b0dc87680401790eb87680401770db87680401750cb87680401730ea87680401710ca876804016f1ab0e9876804016d1a90d9876804016b1a70c987680400c49800849c01671a30a9876804016b0fedb580401690edba580401670edb9580401650edb8580401630edb65804013b1770987658040085b40138174098764804013c0fedb3804013a0edba380401380edb9380401360edb63804012e16a09876380401680987538040127098653804012e0edb4380401620987438040121098643804012213e098762804013c098752804013a09874280400f909864280400fa1360987618040134098741804013209874080400f1098630804012e098720804012c09871080400eb098610804016509831080401630b631080401610a6310804013f096310804013d0b5310804013b) (cond (Nat.blt j 3) 0x40328ba965290402a2dca93290402a0324dba932904027e322cba9329040088c8027d1b62ffba9832904027ddb9732904027b2fbba9732904027bdba6329040279dc96329040277db963290402752f3ba963290402731e1ed763290402711bffc7632904026f1bddb7632904026d1bbba7632904026ddb9532904026b2e7ba95329040269dc85329040267db85329040265db75329040263da75329040261c87532904023fb87532904023db86532904023b17af765329040239178e765329040237176d765329040235174c765329040233172b765329040163ecb9819040161dcb9819040160dca981904013e2a7dba981904013c2a5cba981904013a2a3ba98419040136ba874190402b3b86541904016dfc7631904016bdc7631904013ce76531904013ad765319040138b7653190402e4db64319040126dba821904012626fba9821904026dba97219040120ba872190400feba86219040163db76219040128c7652190402b5fed42190402b3fdc42190402b1edc42190402affdb42190402addcb42190402abdb942190402a9fe842190402a7fd842190402a5ed842190402a3dc842190402a1db8421904027fcb8421904027d0e0ba8421904027bfe74219040279fd74219040277ed74219040275fc74219040273ec74219040271dc7421904026ffb7421904026ddb74219040 0x1012b250b106c100bbd0e2a62d06c1012a1d0a606c1011b54e61c681011ad8a61c681011a54a61c6810119d2810a61c681011f990a1c6c1011f1d0a106c100bad94dc86c1011f54e48428100b9d94dc82c100b9594dc42c100b99909c42c100bb98dd0828100bb18dd4428100ba98dd04281011bcba18dc84281011b54dc84281011ad4d88428100a97fb72624100a9bfb2e624100a97fb6a624100a8ffb2a624100a87f72a6241009ffb72a6241009f4f9bb2ea6241009ecf9372ea6241009e4f8b6ea61641009db72e61241009d772a61241009ccef36ea61241009c4eeb2ea61241009b72ea1d24100edb2ea55241009aced2ea615241009dfb71d5241009d772dd5241009cff69d5241009c76e9d5241009bfb65d5241009b7725d5241009af6e5d5241009a72e5d52410099ce8aea5d524100997f61d52410098fb61d524100987f21d5241008ff721d5241008f76e1d5241008ef2e1d5241008e48a6ea1d524100e9b72d9524100e93fa99524100e8bb299524100e837299524100dfb6e99524100df32e99524100debb659524100de37259524100ddb6e59524100dd32e59524100dc8cfaea59524100dc3b619524100dbb7219524100db36e19524100dab2e19524100da07a6ea195241007a372e60a410079ccc36ea60a4100794cbb2ea60a4100cb36ea54a4100cab2ea54a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x55c2a4edcac1013ca14edcac1013c194edcac1013ba14ed8ac100ffd5a2a62d0ac10138959aa4ed0ac10139a98ed0ac10139258ed0ac10138a18ed0ac1013810b9d8ed0ac10138294ed0ac1012fa14ed0ac1012f1d4ed0ac1012c28ee5ca81012ba8ee1ca81012ba4ee1ca81012aa8ee58a81012a28ee18a810129a8ee54a81012928ee14a81012924ee14a81012828edd4a81011fa8ed94a81011f28ee50a81012898ee50a81012894ee50a81011da8ee10a81011d28edd0a81011ca8ed90a81011ca4ed90a81011d8f91d8ea0ac1011d994ea0ac1011c98ea5ca81011c94ea5ca81011a24ea1ca81011b18ea1ca81011b14ea58a810118a4ea18a81011a14ea18a81010fa4ea14a81011898ea50a81011894ea50a81010e24ea10a81010f18ea10a81010d24e9d0a81010e18e9d0a81010e14e9d0a81010ba4e990a8100ba50b24e950a81010c994e60ac1010c194e5cac10138d9661ca81013850a98e61ca81012fd0a94e61ca81010998e614a81010918e5d4a81010898e610a81010894e610a8100ff98e5d0a8100ff94e5d0a8100ff1d4e1cac100fe994e1cac10138d90e1cac100fd9d4e10ac100fd194e10ac100fc8cc594dd0ac1012fa10b706c1012f1d0b706c1012ea50b206c1012e1d0b206c1012dad0b1c6c1012d190b1c6c100bdea63106c1012c2d0b106c1012ba90b106c1 0x162ab53d82b0406f3743d82b040626853d72b0405faca3d42b0405fcb83d42b0405feb63d42b0405fc863d42b0405fa568763d42b0405eeb3da72a0405ecb3d972a0405f653d972a0405e8b3da62a0405e6b3d962a0405e4b3d952a0405e4ba3c82b0405e8a73c82b0405e8b63c82b0405e6a63c82b0405e4532763c82b0405e4b53c82b0405e2a53c82b0405e0953c82b0405be653c82b0406a7a43c82b0405b2a93c72b0405b8a53c72b0405b6953c72b0405b4653c72b0404e5a98c42b0405a8a93c42b0405aca63c42b0405aa863c42b0405a84f6763c42b0405a8753c42b04057ca3cb92a04057aa3cb82a04057a93cb82a040576a3cb72a040572b3ca72a04057493ca72a04056eb3c972a04056ea3c972a04056ab3c872a04056aa3c872a04056a93c872a040566a3cb62a04056693cb62a040560b3ca62a04053eb3c962a04053ea3c962a04053ca3c862a04053c93c862a040536b3c952a040536a3c952a040532b3c852a040532a3c852a04052eb3c752a04052ea3c652a04052ab3c942a04052aa3c942a040526b3c842a040526a3c842a040524a3c742a0405f743c742a04052a53c642a0403bd4fcb3c542a0403bb4fca3c542a0405a0a97b82b0404fa57ea93b82b0404fea63b82b0404fc963b82b0404fca53b82b0404fa953b82b0404f8653b82b040429572a98b72b0404ec) (cond (Nat.blt j 7) 0x1bac876a0407b9b9c876a0407b7a9c876a0407b57b8a9b876a0407b9caedb5a0407b4ba9d75b0407b2ba9c85b04066398ca75a0406657aea98b75b0407aca9b875a0407aaa9b865a04063bc98ed4b04063da98ed4b0407b8c65ed4b0407b6b65ed4b0407b4a65ed4b0407a1c8edb4a04077f62b98edb4a04077dc7edb4a04077b7ac65edb4a0407aa65ec74a04062ba98dc4b040637b75dc4b040635a75dc4b040633975dc4b040631875dc4b04077ea65dc4b04077c965dc4b04077a865dc4b0405f7c98db4b040776a65db4b040774865db4b04073eba9d84b040621b75d84b0405ffa75d84b04076cb65d84b04076aa65d84b040768965d84b040732ba9d74b040764c65d74b040762b65d74b040760865d74b04073e65dc94a04073c65dc74a0405bda98cb4b040738a65cb4b040736965cb4b040734865cb4b0406feba9c84b0405e1a75c84b0405bf975c84b04072ca65c84b04072a965c84b0406f4ba9c74b040726a65c74b040724865c74b04072265cb74a04072065ca74a0406fe65c874a0406e8a97b84b0406e6a95b84b0405a9a75b84b0406f6a65b84b0406f4965b84b0406bea96b74b040571a86b74b0406baa95b74b04056da85b74b0406eaa65b74b0406e8965b74b0406e6865b74b0406e465b974a0406e265a974a0406e065a874a0406e36be659874a04062aa63d82b040 (cond (Nat.blt j 8) 0x52b4d4eb01c801d81c03f2e56010fcb968057cd79ce01bcc3c55c53fc75ea0eb00a9656042a550a01103f258e010fc9658050dc68da90000ed875056f95c42a58c2010a96538052ed197b61c86416ad42cc95d74b043f254e0101bbdbcc3ea54e010fa9638056843e43d42f41820ed75219057e72e3b5ec177e0fcb868055c80062a2ebfb66810018a6bafec9a04006292ebf726810018a2baedc9a0400628f2bb6e68101cd4187eba9fe8b04072fec9fd8b040730eb9fd8b04072ecb9fd8b04072dca9fd8b04072b061d2ea7f62c101c8fb67f22c101c9bae7f22c101c96a7fb628101c8ea7fb228101bf727f2e28101bfb2e7b62c101bf72a7b62c101bec1864ba9ed8b0406f9a9edc8a0400618f2bb6e2810018616f1c9edb8a040060fdbcea7b6e28101bc6a7b2e28101bbc1838ba9dc8b0406edca9db8b0406eba9dcb8a040060d72bb6de81001833c9edb7a040060c723b6de8100182fa8edb7a040060aaea761ec1001828ba9c87b0400608fb7e1da81001821ecf876a040060972bb6da81001823a9edb6a0407fbdce876a0407f9cbe876a0407f7dae876a0407f5cae876a0407f3d9e876a0407f1c9e876a0407f2ba9d86b0407f0ba9d76b0407ebcbd876a0407e9cad876a0407e7bad876a0407e5c9d876a0407e3b9d876a0407e1a9d876a0407e2ba9c86b0407e0ba9c76b0407bb 0x1edc84190418bd752841b0406b14f832c53edc8e76b043f719601166771192f8dc93b8297b721c641bac865a055b83ee94e0152f0bd37ddc9e76b040edc872907fa1c8641bac874a042f83ee90e0101de98a8187b6e957e63677c7a20fedc98043fb72e015740fecba8041a8b00a9635052b99852d857231fe0d3a1190197e0cba658042905ac00a20cb653804aa45941b00772622062dc3b83a83903fae9a010cb96580403ea59015e54a10fa653804076d62977366077130d5e32c2ff2ffb62810fa9308041fdecc0258c08113a764677b8fed7a072ffb5e817fb0ca653806a72dda815ee0fca938072bee1a8101cedd8d7fc02a58c010cba638044dd6dd595d8dfa01b568d8c1fc84c41a01b81a54a41c11ec02a54c010610cba53804806d2755bd475ed874190570cb96380402994901537410a07b6104241281867629841a056ccaac0730472060cc191ce1ce9efd9fd2a92893d9bceeb619681ed8710906e575d2c1ba5d74b0432e54e0100a5424041eb2ffb66810618b63f9da814e06e72a4d95e74b04052a72e5327346210fcb7680490fcba68054f17cd688488f9818213d85fb0fc4c31d2bad963a04046246a639841a0586b6064cc0361d14100874120405220fcba380515f400fcb94072e75dac13b30794002e58c814ea0fcb63805056f43b3ad3bd0a953080772e1c641435)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x41829721d2810054302057c9f743810b05cfec81090658b206c101fe818221aa6b20648c900fedc4041901879065a8a3a1063e9da83fb5da015727bb2ae72b07c00fedc60418212419745f537d0611ff5fd06306422d062981f4288c5b15ab35ed94844801f837294e015ea07e4e972192815ab13556936fd96e74b042a590e0101fc9fe9aa818fb7695f878689ccdff018720628428419637dd00dcb32040372d48100dcb92059225375377065b03fc3fb1da01063bd7b819507215685284e45ae0725a07b50dca65804b847073dc8fe7b0569968194e1c6c17aa4f5421072dc9e74b041c837254e0112bc95e74b0407e71f13bd00ba654043ee996010ba5428044b84981c06d06e03fb296010dc9658069725d281dc9e87b04016f677063a0a7364b30dca76804cf8d90192f207997a9a89bfc3d0bf1b1e817e70be15c070dca638043fb29a010a34ee524773ba7c84b043ee9ce01ca7e84b05da848c07b8064a40372e88116766f06383b720864133c1be0ec2f44c78141765bc098542807b72152413e25e03382a44d40fba638042e98c201edc8409052063b83ec3cd6840194c081753840b05ca610681fe85219042a5d4e0137ec97e85b0403301b20fdc768056fc3f729a010fdca38043f7292010fdca5804edccd4cbc80bb2e3edc8749046b82e994e01273a65c82b069b21d681 0x42b4fa09a85e0e80926c0e0068d1ee54d8186c074066fd8f8a66e6321775aa7f916e97212c132d0da7538041858c803c186706e067066c02a47bdd6f7065a02a8f9499c5d4df462690bd1ff7b6533061a41c419bc63b1c1a58f418ee06f66b72338ec425a74791260e00a30ad0b20bf17f3b35b567d0b400186677f381b419819af0a81ee71bd819670a93e426617437c149a02f07f8de17c01a01868070066ed8f1d00edc8505fd1fc9fb8cb4bbc2843fb69a0156e2400618ddf0b06a063066b02947ad96f306590298f8498c5c4de7fb21d2412640b81fa3745ec7b152e061901b019b76360eca76804ee418d8dd86656fd061a418e800a753004484f895b168803729481b6dca5a05f9cb0b653080769fa12c1626539810a04e958a72c81b040060c4181b060ed90668818c19ae62f060e4785ba4193a07c062c4188ee41932063801851d4f401edea1dc818617a25ab5275f16978dfd0194b9d823b4271f106d0087421042f05c1f87717a12c130ee54e54a403729401ed97219043fb69601b5d974a06db65d2811f800b5422042d50820100b642604dfd0a604281064e698b206c1280060901823062cc182c6bc064b5ded3e9330197506e2c8b81805906d01bc18a454eb019255e400edc830403fb214148fe02b87d0df1d7dd8d5f16d07882a5d0e0153b2c182b4c197e5ff302e94c201) (cond (Nat.blt j 12) 0x4195d9832594e010965308041a6d1a82dda8036e1cc1fdb87490432e18e01fed874904b305060effb504241423a72d41b0727b61a814a3280c97ed4b049212ac0068063988e88e032a18e0153700db42307f6d08241060cbb3f6ea810fec868043fb24e01c87ed4b0528c0060976e1c8641063ec8bc0641932064f5c00ca764041b52007543704193d4801d90c416f70ca64380418f622a6f2063c8ac8032e11c100a9642041a743032e9da0100dcba405ae8e88182b064bc18b0dcb8419054869d6d0ac10ca6308059ac26a5062fc46e15e10100fca768041857843b032a58e0152afca9549046fdae402a5d4010082cd064b9d6e9063a47f5b94a9403729c810ca753805ab403f72941067b5a819d87d0032a5dc15b90fdcb3807fb6106414611a40e263f003103b69da010040678599819e50018e7068a9da002ea1d41001869063e01873061c5cb5c859d59bc7e419720b5078071073066e82d82d019c1e41ec2ccfbd1dc19e6271008521705999817e3a63c9c88a0398728500851030435af4a112e17c0e80ab6330e7759841a056f02ec007406d061b47d441fb720424129e954066d42b8189bf0196d0af3ea26c17a3a22c9b8388890df97d81a367bb538061b81d819e1660301b9989fec710cc0cb8cd050650a8537420a055ade00848186a07106a066cc2b07c8181be8196b 0x10ec066c990b107567e06afda6dc22206b843f82bc1c0183f36e1a2542ac73a00df93b23ddac1067c01866003a839c18bf5be065b02c03f019c406494192100ca744051950fc032a11c11f40636aa0019f86ab07a067b0289f940066b039839438c0329d8814d400cb766041a21678068c41a03d803b2a14106684700ec864043b2196017bf6a30eda868043b194e01425063e819f0a87db4b041c41e400ba00cb86005ed019e1061e418376a0064fb6e3ddac1063dbf6dc8241066a8557e0ec8538040064882d4507d060acce85b840fec858041de1729d2817ae063c419bb67a001979063fc2d4197b0b40b70b200dc843041e5d66606a9c02ea1dc100cba7104032e5d411e706a99f0e3074665067f8182433316700c8541041d8032611c1363480261d001066fc0321d10100c974404032a1dc12af0a50638832a54e014264244221b60eda6580432a14e0100c9542041862060899a432a196013fc00da8610403219101ed8f76b0723b5da81fed7219040369c8c14304bac9ed85a0418000a0630098420804766106689deddd587773d1489a41c1dc4d11ec9eb86a054b87ed4b050cc186a001f0032a4c814bd5656d6061a0007807a075638782a81bc1ab006ab818276f06ee32e6ec008742304021d04c100cba760418f1639065e8685dcddb69ae1d68100cb875056066c17f401d08081)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x5bc03ed0b0013c13f118069881b7d00dca9505ec0ca018682ee29bb8b2bc26d313901a49c83c4e88d26806a4386fc1381fb1f97ea7e6638578068dce06091ea89b8013d13a00edca7041b6d064a43dd89954ec00ca930043b724e014f2481a3d06de329f612c1feca74907f729d24100d8423043d477a83202e6ca9d76b05b97fb6152410e712e2b2263b96d85b04ddf2a761ec11ed749988f1e6f01ef7be7ba62c56c068ac3b72ce017f777d261004b44c01a33322060a01b61063f43ad7e83b6a4e0106bd03f72e6010c18203a637a0bcdcb8749043802fc38d38c0066e1ee8032a59010fc2356b36bb6b90ec062e1dfc19a50b6a65b42b047d01aaf004984a403b7280106e801a7d00a74240729f50ac1ca7ed4b0418f2004881ab70ff12112406f0f91340e7007532504187444a06dec1a7a73d007521305b903294c2010e65308041aa50af3b8060a25b29d681659842a043b6a5a0177176f0679c19a95f1a97d42b0418ef063a42e4e903fb25a01003e019be0f70fa0650bd6b80be12a0a16aa1c02ea1cc137100ca870043a402a58c810692e10eda638041f82a5ae29b61d6811ff003c83bc193c066e03d1f0b707b6a6068fda901d8186500ca7540432950a016b00b612206b8de7c1808c08981b2006b9457b822fbad875a047ec18aa6b3331fd7420904387b63f5ec12b9003a41936 0x772e086410edca380594a1c6c16666304babf5da814c19bc4b30018e21af1b206fd01abb538330550a01ae7070b01baf065d41bf706c8d0a82e594e0106e901ab806b801ab406de3fb60c64159c00db8750418a713fb74d83b04fb0036e08c1539a9cb86a07fb61c641ed8fc7b054901aa363c7ae063ac19b70ea653805b841ecfe53a6a7721a81fedc879043b72ea01fdcb879072db5d2c12a24a63b40fea9380403fb2901eafdc6a07fb2e1e414a000ecb64042fc017b17e077368ca9d86b043005f05e41d01d41bbe06a943068a0d981923fed8649044b81b7a3bf74a9419784fd0634757750a66f5005dc1c9f064f5806efc1aeb081b3f06cf4c341d8f419068d82d8da88113065ec4ec33f2005d85e41c8d8c1a04b0006ee87b81bb44e20ed06e72e2a2066dd398df819f2005dc1a7a061bdc9dbb5bac036108012a6fed821904cfc5983ec18673ed1231260f9caeb86a043dc9f84cc183a13101494306ef4f00b8430041a7700a065c8b87ed42a04b3a837627a067a92f8016f16c067ecd501b340edcb980419819c1b7f064ec03b691814402a1d04100a87430403aa11010689803b2a1c133914021d09c1065a40361084100d872504ea8db09c019e04b4005893f41a6806184291e00dca870443bc3a4125603d4394484006de41b7700a974305e18013e4f90da065132580372a5c1) (cond (Nat.blt j 16) 0x10dca938043b72a6017ad6f76eda5dcb4a069761d2817f7fedc719069771d28106506606706876d42d008948a01b2b06490281c3321802994c815ad3a546506c801c2606cf01ca10709019ea071b01b7847f701b3606cf81c6906cc110f9473110ddda9ed76a041f3fb5d0241060a549dcf4c8c2880221069b08903d91c0192000ca864051841afc07089a0a1071068b2a575d2c10095424041ba41018f90c842fcaed86a054881d9cb01b4006ff91dc28c1d01a001fe06ff41b01a2706806f941a7c3ee00db866043b618e0157a6ecb865219043b2a4e01ca9db6b041a2c067b91bc1954a59d454f9dc8fb7b041e001f706106cb01c717776e16b7067b372dc86415260edc868043739dc87219046d48f85007cc1b28071b41b223f7068a0036dc8c1a5cb74a045bc3b294e01ca8ed7b040068d47b81af1063a803aa1901573009653205b36aa9ed86a043aa54e0142806b8c03b619010ed6538041be73b4069d90f85dc8cc02594d0106cb81afc071841aee06bd8c0611da9d787b71c86414ee743c10b07fb704241872dc1b06dcb706c17263e6006f959ccfd0e41af006b902cdf3bd6803fae9013818ba520067a41a3e067b47eb8fc7b04700eb864053803ad94e01010d170edcb880418e942b0638418b564196e06cf81a39276e3f1ec10669419e3eafdb6a05b952ec01b8000003f053329 (cond (Nat.blt j 17) 0x13f022006ee41c65071bc1c6d694f15895d8d068fce643a829840ed066813893801a2767c065a2a7b71e81069803bfabf72281009bc1b72065ad7d42fc1c621fd071a9753f53906df95cca068f0b5839c28cde41b41a41a7a069e0196343b3ed4e7062ec1e49761617b41aed00dcb870419641c032dd90100cb86404192a00cb87104fc42bcd942bbb23f5ec132a7b21a810aa0e7009a01b6b06ddc2457997b8f993802e01c3b1f60718d053853256c0c1a3510f06206590dc81983801f01c81a73069c4d98b4f620026706da97b4f952fc2dc1c3a1f507188f53753106dd95ac035d08c1068cc03b7114131f06584dbc18c2f41e41bc1a70069b81ca706db81aaa00b6422041a39068dc032d91413614f1183064ed0dfabf6e2810e0012e42d81a0db43bb2bfada81eb8fd7b0404b6cb8fd7b04f8fabf2da81a9ecb6a042e4006dbc1cb406da419365be064816d01922067fc3069bc2d41a2f068b50e95995a861c81f71f81f943c67c008d88d08e56fc79c1c340a9070b0edc1b68069c81b6e072cc1b3c064d45e11dc95bd5b3067f81a7000b7423041a6d069aea372de81068b10df6a3edec10a05625660edca68072a36dec10eca868050c55dc5cc5c10d59d47c87c3b3f69a81068954800069e08b88c56dcebd1bc7809f01b66072ac1b3806cd0192d0a92c1943b694e01240372e981062 0x1064981d2e066362074a01bef1f04e8067981b6a07b07546a96b875a041b67b95dc4b04192800dca90056c5b27c5a5073b81b693c4a002dd0801241b7a4e006f841b627e47ecfc872190457fd7fb7b34a5b74dc1b041ae3070ac1b68698e5d0681972dc1b0497be001ae6b84dc1b047954a6106810719802e02bd063f81b662ffb7212412d5325cb206c1341872a97c84b06e5f612c17fc7b61e706ed47a1488e8802bb06ef0b8418f906d849b8037105010f700c410304261042013ee2b200db84304700dc87307fb72064196c875a065d3206c10dc9638041866001b634a900c8745041ba925f90006dbcabd5ade00ed985041b3c0ed9638041aec3f6571060f4186100dc84004037211c106eb0186fa97dc4b052881b3406c911e08d439c2994c201842c10b04ab802a42a22a7581baa0668c79819794ff23606ba87066d5dc5ffc4881cf9a7dcb4a04032d04c1fedc41906a1f712c131f9c1c6a06cc559c1ba4062f4aa4386d0b042c10bf009f8a8419732304f9401ba4065f45cd3b51f48d0193b065eee1f1d2c146c06e841afe24c065d830fe201b3a0ea86380418f76a70fa069c0027e0b446cfedc40907fb71d241753c40b061b71d68100806bdee1f712c106dec2e46feb8749043ae18e01009d53b51c4032e1cc14e20ed0ef0ee00196967b101a62009c81b75065b81ba15f80ac0e2))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x47062a10f4ef018be06cb4032d32a3f31a8068bc1c7e075bc29ce8c1d690669c19a306ae03b72da011fc2c2ec1c792bf1b800dc82305bd41c6e070a05fed840904c914e61068147147a2334a62340eba6380419602343e34b63e27623e5066c003ed06e857fc233b00c8cc84c98037210415fb5f75ff63d2300f1061fc18751ed2fb73b064fccae9cb606c1367fed81090402ff322070941f08993f819fc06e801d64378074f92802c57a82ac1d0ad4917d95edc4a043b710e0100edc840403b7218106aa721ba56c1068073f95bd4943b71da013e267e00dc7450418f57a300bdcbe81d07f91e17881bfd4f6067d01b780a90a306c073fc1b7a5b85b634a20406eb13cb21d4c241066b41b73a6b753a052d81c3d06de81b11816e818ac2f23b51002f72f406fe81c47ed3cc19f106dd51d56fc2982801a4714a064d41b7d2aa6418c1b4032e10c163062c66606506dc818aa6ea5f612c10b9753804192e5dfb8183406fb47fd4e96e8ee802ee2f02f3064c56cc29d4c20106a1018b0069956e17e01af306bbc1ba41fd660781b6c062e9790186200bb8bc44064bc1ac7d51bd6e41bf44ed067ac1b6f0a007a063074ccd9c1d2da95dc4b056b050680d65308051816d49e97d418a11fa06da41aec4e75e16c183f062dc02ee07d06ca41b2f4f8edcf87b041b7f1265f56418b700ba4bb01bed 0x12332b22fb33700de4dd81e1f066dc80f600dc94404196e0c1bf243e0dcba68055bc2e5aa5abc18e742300dccdd81d4b703cc1968066d01bfc0a9143c09e95c93d01862422107c0e882e17a0285ac1ab9ab0372e8e016e5062a43903b41bf106dc819290a10ba432061bc19af972c41b0403703736403b729413fe27d072dc1c41b630ef0ec27656e4f0121071d41db0067b81c2456a301c6b0f71a9b71d681a6dc85a0699710ac177b073d01c70852c41b041a22063e94b1100da8db41c3f565071981bff06c00dcb440520e90e806cf41c6f0e6270568069981d7106fb13a83ec029d94410e310036e1c4106198f072fc19a42c1c6b875c42b040365070a0da01bfa00c8743043b14fc1c6026b066941fdda41cb8563074d8be82e8a063be58ed06c187dc82a04a0dcb96804032084c1072e81cb8065f7fb708641b97c42b04029d490106d975dc2b0404bb0b2065da5b71d681872c41b05da01838070f419f6002d46d8353352906ed403aa5901068886c803390b34b71ec068a46d019af2290e8070f01a2f074e9e256ac1a21067bc2ab721d0641fdc87490403721c410ae070dc1b3546c2e9063988e7721042415210eb9638051a41cb146c77e060d01a200feba3807aff72681006b01abc0e006eacfdc206dc0192b5376b300cc01baa1ab0bf093f0b8c453600cb419a5068f43ae9da01) (cond (Nat.blt j 21) 0x772a1064106ee0193becfdb8a041be5001cf63a400762110419fa075844065ca5b210a810c9630804006f901be000a8747056b81c7a001ca13bd065068a45b002ea19c1076c41c36101c3a2e606d941a30065b01e3006ef47141bfb36f525071d0197006eddc906071a11a569803bb072f81ab700a8632041881a26169078b019b20629018a6062a93a41c340ecba68041c37068b41969078b41bba00b8745041c700c1bf736b521065b1c801bb307193b2ff62c15a146400ed0ed81df03a0071916f0ec1ce2e97612c1ba7d84b0419ae4e6064c003b03b307885b067fc1cf82be4e36a100ba65305c801a78069c166be0646ea6f006e9c4b81d3706ec4032104c100c741304187a143a98c2010cb6308041a6e63e22c06dedd896f94ac1936064f81a721f50ac1067f41c29475070d41a37477064ec03ac51ae01ba1061d01cfd072bc1aa21f6069c07e1fe9e074c46801a7207295c99be84ec19e406788b069886e41cb9337064d1d4ad06c127fa6cb75a05ee8506a8ae0b506c10ecb86804cf32dfb52c1001c2457a862b41b043aa58e010748ea5b10ac100e89ab81b77061d01c221ec069987b91a9f891b21cad06c1062ac1c3906885ed43b2dda01b72d41b072e3b52c1332001ca0069cc4b03b298e0136a221081b7b279001c3d066cc032610c10a50eb070c81c2a06ef4cec19ac 0x4a9c182c2a60109509c6d82bcbec1c6a614c4facab05fc1d2a06bf41e6e075e07063c48b823e55ca9818ad060dc18672a507806af4f9d7ec1d2807f53d3bb001ce8066b86d480ae2fa074a41afc141abc4350749cf0ec86380418fd4818f507e27afecb7490568a5b2dd681010881ce71b10aa2f60c19aa53626c06188e26e3b35fc01084ffc1ce61b00a92f500cb9850419a853400b8743041c62414a4f8ca909dc03a9d901074841afa1fc079b01af426806fcc032d0841a87cb4b04032dd141064fc888a0ceb01bee5f5c87db4b04998183a001cbb066846a0542800ec985045726576a96cb2b054886bc1d7606f809d7abf6de8100fd4197d07d23f060dd9acaf15cc1ae106b8c3b258e01ecfdb9a0403f2077cd1b4ec03fb28e01061dc18316a73b13ac06ef803ed3f0078f81cf306b981e08e85fc1aec32f79fd86f1616c114062f018a406ad85072a03075a4aa4193606ab372a1d241330073c06f41be22743ac3763ad370001cb0705f41e3c7f4505a8032d09814418a100cb825041ca4070bc196673a062e060798022712e90732803eb3e917a070b819650732351b73fb478181bbe0cde81abd2f50eca96804197a6f4002181c79069fc7d81cea0688c006a80ea81ce90688803e73e5176070a8196106f231078d5fb46cc1cea06b8c1b745c4e01c7714fdc6d51d329f6d2c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14764785a26f036e069a01eba4ee07ad17d81e7b073e089d0f0bf47c01ee61200799580a8101cb7069f81cad074981a5fd11c818a6073d2e57612c15b54ad06a845d6e4b606c1011cd1d43f41ae122457f4392fa07b8dbb4dad50a5115bc1d2d061dc1de62e0064941dec2ed13c5f3079e01cf5063ec3983064adf946ae596e0ac15f14600f7077e41aaa53e428065f83d81af4062a004714730fb06afc032e8c8157c43600ca971041aff078f87a41ced065c460dee6a5fb52c143c070f472c0659742a058a5d06815a2077a80065d819fa06bb1680032e5dc1011a81d6b5a03fe872d41b05ab9d875a0418765a6b92d41b041a71001b7b078cc3b81db3753841b061d750ac152e009753005407799686e5750ac1003a41cf90618c1db22ac063c41db8078b9ae56fc1e6407384b091140073e01e6306ab1ec05da596d0ac142b141de40ecba38042fd4a01abe065a00078a81cb900dcb97041b280ce570fecb8490419ef7a300bdcb974907f61c8641067b17b019400639c1e240bf070b002e109c16aa5f2d2c17a514025d0801067a002e5080156700cb9250400b91e0071c01c6c0719b2e761ec163c0ecb96804dbfb2fe1ec1770010b50ade2271bc5373f12b223e1a52a5079ec2d49dc7066621072dc3d050650c8848d019ad063df2976d2c106ffc0a97c42b05a801da1237003fb2a601 0x4c9cf0eb6ff401cfa06bcc1fc291212566f07e0ad074fc28f725c8641066d000698419b5066dc1f01a01db40e906e9c1af95ed012d85801b242670e95e247c33d0ac730636081a60066d019b607b067076cc3a01ba606be17b00073f92d52dc4fc1d6f07c95785cbceb418b9078a0c898d41dba07bd772e1524107ae41d3626547a33b2b000a5430043b290e0106aa08b002994d0106bfdc1802e59541065a018221e806e81f62f47e072d41f41a70076b42994820106ba41c95b819b9528410a056a838002e5d44113206cbd18c18e3131012b81cf54ac07bf0e9018b0077fc1a7e23d4723334f9077cc4d81afa2f8074a81cd41442fa0eca308042f5bc40298c08106b901d43d81bc1f81d0b0669804ab0a97428058a04c81d2606f06dd81d2a06bd99064c019e00fb301d32066901afa241d386ec3365a81818be15291df9e8b2e7612c10cb7538041da5066e01ae24ae4ebb72d81b0469405ee56162306af804a5cb7d82b072df612c1077d91f54f804a212a06bb88c50d59a95f048c1b22066b0206af04bc1ac1d26636001da253e06cc7725d4a4163407490047f073ec1b290671e453c071062b41ab95b5a72c41b076e5c86411418b9077b1743100ed845050d01d2a3a20650e6011ec48cb948a81cba069d4029d0841074a1af1af938802a5c9815772e54e5077a1fe45dc1a840629c0) (cond (Nat.blt j 25) 0x11774a8013cddad9c45ec1df607cc41dab781da706cfccf45077b81d6f067ec1863b8edc4a04032e11414bd00dc413041ce50b20b10605ea0611734a4013bdd078d099c1ef2075bdd9c5dc1b3b27e541f915e9081c7406cfdadd289cc43817b419e9061bc1a81ae94e906895f8c1b419c1923068067f41b294f55320691ed001d354ee51d999b01bbc1760b326653907cc15901f2a07cf89f41d76622063f01c2100db92304037249c100dc2150403710441181d2906bc01d784e407462806bd01d47a14d9d0a042c10097430054e5082810cb9438041cbd013941b6f73d66316d0aa06ec473eb06cc4b07423d069e48ab6e5d06410819f8060b0ebd6841cb106bf91f01a019200138538c5ac1b2f156f4973b66106ec49c97b529cda0b33b1aa075ed2bc5981cb0477b97d42b05ca104281078e02a5c820106e0059c1b2b141b9cdd8f41bad07b881d3f075dc20a506bfc4a419f30759d7cc1cba0af069cc89004be16606ca8406d73663c06eb028c8d81d7607b844fc2c01b3e06ef019e8078bcca42078d41e3106be0196e6de36a075b004bb16573563b06eac2bc1b2d071881ee013e06ca4306c0a206ea49b179d284d8852c1e22074f420a40ad01cd01d74164066d970d2a01d60067c19c01cb75b968183c067c81ab6012ed2e5ccd8e41ba91630a006c9c9a97951fcd803241d73325 (cond (Nat.blt j 26) 0x14fc3bd369070d0cd8021d05c11bf3a120295042010cca86a95c84b041d340372a1c64172d12833a12c067f41a7716b07498017b445014c54bc1cbe06b8c1ae12e0158ed3d4ed8aa52078d01c271b937b32537d066d47f44076bdc94a07388da01d26095410806a572d2c1001be6301e2f664014b4af0e17600b8413041cb91b4420078bc1c2237607da81ba818183806fc01bee061929b2e16810748372d042412fe074a41a2006ae82614c201081be11c1e2a63f0019f207699bf019f83a61a51243a777e53701490706fb4ad88170090c86adfd405265241ae3702f22b51c5bc1d69067c81aa00c2074945a09dd4d96cc1db6161163073e40072c8ad01ab5069ed0bc5841d7306fdc1de14b406f841cb463b078980072c4acc5b41bbcdb87419041d24db84109041e2306ac98e10b12c41bf4006a41b6d6313059400691a806db01db83824ec061b98c0b164001a0c075ecd07d85ddd5d41f3b1a7078881f3d076dc1a81b6b2ae07dcc53fc4e700dc84504e8c1cf33c31660e10f03f506dbb72e5524107a888f41a21001db400c84120538c1cf000ecb450440e0fec4109042e104201013dc1daf06d8d69049c032e98810a506191284fb419fc179079ed2a97808fc19c1b660975208041d7d06dfc04f476c672076a01dac17c06d80cf8a8c18640c44e0141ce947d067882d59c57b81b2a 0x1079c41c66071a91acfcccf01fac0085413040315040117e06ac10f8dcd0b4f85ba81c38659841a041c3917800c963204031944811777f50fec6380405672f61ef06843b079a86070fc7805a42c0e06d06a078153ec784ee41bff079a01cb60718c1fbb4643ec3353b17f10c6801af137ea9cb75a04ce8db45e01aaa015942b8c06b0680760d3e5fbc1def07de4bd07b41990e41e68101c3d1be1671bf3b706ff41e66072d01fb94623ea3af2bd4f41bc070dccc45f372a5d2410158c22f2281fb70ac0694603e81eb0644373ad079981fa106efcab166caed3c81cb0070d5917a32f06ed40079941c3e2f1241fb60ab06843f3e73304eb1ea07780210aac1b787f6079ec1a32074dc1d35167321077f00735079901c3d2f0201fb50aa06743e3e632f0623bf0fea968044070c864ef001dbd079881c3b2ee181fb30a806543c3e432d070d479cef819c03b21141077b84e85941a2e074c41d332fd163077e0053d1e53a73293310779c1e60070e4bb0407ec429818d0e8f88cade076801a27074c818691621293b506a84025d090122307acdec8da40075f85b5cd4d884d01a2506acc1a7f173176074b8053a5386c788e90ba41e3d070d8439990ec8cd0ac93f8ce0efcdac972e22108898aadec0cb8d84706ae805395372e868d2b121cb4ec48801c76009653004dbc1e3b076d81ce9332662)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x107af81e7742200dc61405b00c710304031840c106df01f210dc865806e1b1c6c1862c71b041ae1001801856f8ff443fb001841a8195f0605bd06fa41e6f077f8196307b901eab7b14494270dcb768043069f0feedcb042c13f8016e96dc18574244ac74ea93a05ed6a771da81dc7e74b06e171d2c100f65c077f5549706245a7a906f84806cfcfb0192b3b507ce01e67077d8193b24182507a8c1be30a0e11c90c0d3a93b72dc42413bf852b71b0594edc6c1069c83aa14a01a9cb65a050bb72fddac13600114955ae40e2c1e60077bc19347a20ea965805ff4036e1d810798802e1c8c13e9872c10b04f9d0943b7216013b485cb74a0400d6903b6a16010021418fd002077b18e00081825005341cf1005101db600407fd800c1ff7006077f80281b3f009073d40201cf8007073e40181cfa00507cac0194c941003079d401d94c41015c55d01e36079dc1c704b33231fc3be140372614143000dcb8504c94df9d804dcd981e2a077c018a2077b85d01d67069901a3c069881a603f02f41ef32367dfdcb7490400715c1fe43ca06c8021a96294ff6ed07188056f078c5607f8c906bfcbf87dc1c118c1e72381c671e81710b80750720a03548c7a4f841c27079c01cbe3b908d8ceecf9019af6ed52f16d17817c015b81e3356b2fd1f606f46216f541fe2201afe6a20b707407107f31488d4ff 0x5b64e060b897b17b27ab06f917f21cb1c6c1373a6b874a0696e1d2817d0b9fd4029508810a54208041f21700299098131e07ec42ac1b34471962dc1b0400b763262f0b90b40bf18182600eda9205006c00fedc5051062a2a7b1da815f1fec7219041bb8068b9dfc19c062d0b50b10b40af079d58a8c47707200fedc304d07af81e6d066c828018a420032dc8c106efdc7219041f650074203041c81dee0954208043b6a560195a874a04006b941ec3aa4c20106eb80254c081002982802881fc2a429030fa07ad01e63066a1fc01e81d81ec187247d0b142d00cb852041ae30029029c1eb20798419a60643b3091edfb81870074002a828c2b029c2841e675ff0a60633b2064070ec1c2b070b41eb10798019a57f707be01d7206206af41f7064a23843d008721707f21c8241062843b61d2012e7008710305ee5dccbe43b65960195b874a0658b606c107b901af8b9dc76a0405f307e0a307907b078f97d81e9006ef01c2268ea5b641aba07b981ab64e8070c81c240a1e5fb81eef06e801af206ec0ab76e1c4241541bf306bd4036e5841ed9f76b043b654e0118187806bd1da94862dc1b040371c5410ed8658065771d281465077ec00720745ed07a078d48b86d74b06e371da8107bf0f881bb9653c71b0657719281a9dc65a05d80006c5e7074edcf76b04a00dcb80041c2106fc41bf37bd) (cond (Nat.blt j 30) 0x41824060ac02a594816280ca9658059cc1f696ea0087215052f4031d884100c742104031c84c100c6217040315088106300dc76407fb718641c72d81b040371c8c16255a5721d2810ae581f72409bffb61ca4106184186f729063dc1b94813c0c06f06cf41c00294c0810710cba30804282015df43b2e5601060d9fc03b25960106e877258864100494ba418670fec95805dff27b5da81db96219040325888100032e94810ecba5805bf8b88067707afc1f00361d101c5d874a071b61d2815203720edc538041afd067ec1e41ca37dad1d141f3d003fd9c9907ae83d81e3306fd01eb107c813f81e6f3704e6368067e86a81b2c06999e6b307cf83b725601062eddc8307da81f3b068dd3b01df6262071ae96e5d281003cc1df8062d418752bb071a5dfdae01cbb06ec43b72d601c97d82b06d725d281003b43e120ef66b0087213051dc1a60066c0d801ea94f607be000f607ced00eb0f00ed669078a81beb00a965405ee4031d94410edc658041ffd5c1ca46f93b24a1641eec6ed00cb82304ea01c2f06bfc18ff07cc41bc707a80186f00ed656043b54c20106887b67e1ec106996dc74a0460a2f5abc1ba906d85aa81f3abadc75a04007ccc021d514196c874a042a5906010a2e1aa81ba406cf1a947feeb21d681002e82f01ea20be0e163a07bb01832079ec1f3307c901eb40678019b4 0x16700a1d44bc18e0062f0f88adc18b40758019667e3c8fd76a07f21c42415e2dc8f76b041efa073c41b633e0061c4017417b17307ce01ca8008742504e993941beb77407fa17fc0177081c78071d0183f0a701ba81fbf17a16f0b41716ed6af4fa7260a407e941eae071bdc7429998c183e0a30a76c0321c84100c7425041ae90a706e9c1ba507edd407de4193500fed85055d81ee77eb7be07b8cc0ecb65804192b181d2d0eca65804192c0c1d2643476f102a8286507c8e9b71ca813fb001d95846064b8506b89cbc01696e50748ddb029dccc1f20070b41be53f972e07ef8298007cb1b901a6c07dc82d419def83fb2ce01073063fc1e6ebac965a0419fe07eb1d9dcac1d01ab4070d028fa7227230edca5805c8dc9019250a0f0efc1b29a62d81b04016c16307c9dafc1f6d06dec1faf074a418f3079881cffcb9e87b072e7a12c17b900cb654041cb6a6b974a0419210cb5308041fa4069901bec06dc81ad6e829429819340a76fd2ea0a0dcee01afeb62d81b04016513c07f6b813a07c804f81fa406f079e41c3a07dc13941ef72a100d8723053061cc4061c58d418a173b067064a4281e0a106dbc28940a4543f28c2010a0cc2320061f997b769b06c88007c6b513bedcfd8b054bdeb93061a01822501bb454007a6b016007ef84dc4e84d5acc1efb13906906a079d01c3506c)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x16c187f6a5061f4dbc0760074f83fb14e0136f06fb41bab06eb717b5d281c96e74b05f0a964280618b5c6c1074ff17619281007987881fa17367391be0738c1ce100a963404186907690186a529069072f83c418b0729073c818e80648818746b40628c1876061cb2e7ddac10a0c01c3701cd84c9fd74a0599c18e906ed418ff365006e1cd06d0192806b801f3d07cfd78003f61d41063f44062e4d30206e84d8c18e76034401b81b20a4adabc2d818f60ec95380563c01b81b60f7075f0ec419262f3060a939904e7070c99b8f01cb06bc3d86c46f06cc1cb90616148018003721dc107cfc29750a1fc1ce8075a81d3c064883f97bc18bc5f50be57a0eba538041b6f2d7dc87109052075e00372e5415362ba00cb932041bee1d9a01b7a95c864a076e188641074b032e196010718425a407cc01f324be062b41821006cdc981ff6075881d34781b6c062b2d8b5c6c11c01a61a41b10eb7241aa1a895cb74a054b81be707fcc1d3f074c418f7dc86219041c24cb8d76b041b33063dee0b5c6c1fed7109072fb5da8167b95cb64a0418e107aebb2ff5ec10a0941f25131001f631a00e2062a56b95dae571d2c1ba5c74b05fa04060e090a1e8fa01cf93e706ff406f80bf074d95c9de01cc01a46f717d17c0be17b0728490ff0eb953804183406fc81fef072c1de41830a5b872a04037219c1 0x1064b9ab419e812f061fcdbc01ff16422a77a07f94888885df44d01f3e073fc4d818f50ec6f30b0076ac3b868c1fe9075dc4cd6a8ed81db92018fc62947b5f106c94037204c1070e01d660a1b05076e86dc18237ea073915b4406086eb7196810a1d01c7b067bc6a0372e56011a81a2070d01fb51a94ae1ad01de47f55c55bd2b41fb401dd41fe01fc7786ee0b95f3668067a81be07fb471066f1ff419265e40b80608019e07e200dc973041be307ec86804d85f8013d06589e883ae996015f00679c01fd22107ef1dc44ec7e1dd07e819680a7076c01da20a6ec1cfe073f02981cfa0a39418f874b0a1ec4b418a5063b159429419c1fa507d06628292f6275ef66407b06ec83ee54e0107e068075c41bbd0c1aff07df17fc186e7f5da81064f81928071c918007711f600dc963045f85fc18f0c96d74b05fbac953a053281d7200fecb4065761928143a6e8064e007681f407ecc7e07a1dac7bc7c0193f07e073cc18ef65a963a041cf44c187b073c048c18e2701f01cd4ec1ec287173b0a6c428bb074901da6075e01db6061f01d05d81d6c075a17b85d74b0418e900b865005800c95320418e80f54803fb5dc107db4e57713b27ddac1141f4ca0032e58410719001f00a0944a9d8c7a4db01daf076075fc1d7137310bc81bb70626e00758c1c650650a39018c192972e0a81007997881da1) (cond (Nat.blt j 34) 0x428335eb0070a0c8025508810050a0c032550a010040a0b402550c0100326406ce80081f2c0122c9906a4d5f9075b1e8d7bc3b2a5601068dc009f818a802671c87bf1a622463a57563900726147500626807cc80188f01b3600623b06cb401498019fa004260068a400c1a300020a6b0008622a002262074e40088d81f770030a0f4008297101eb88e1ec45e0684e06884353d62cfedc86904023023c2317ac23407fddebc8d45fcc5aa72d20292e0668c1a27771075a41d392419fb066fc29a65f9063f418ed19cad896a761968100db86106e76196810a3a4192472195b864a0428a60ad677076bc29d7dc1ce506fbd8a0023022c7aa237228065f8706889db01d345a5728082b01db82a2063ec1b3818022a22622b7a67a922f196fd7cc5e5691c9ea5b5cac10a49c29a507dac29ed0a3e4197cfed741905f067fdda41d310679c28a00a806d072a429c32e14e0106ed81b345f2a9ed85a059c5be8016b07fb08c48a0899e908a819780b7076c81db00778113bd5b10f513b008720304283b1a907d901d250f20f313c063ec75ed077bf72e08241070f82872102830065b01fe1872d71b04da83f06a428c4c4286d08fac19691243b1062884944981bed00d8c3b0022c22322177f07f9c1deb061ed7a41feb075e44d81f600748418fe47d0678419e50e70a1a41be35eb0678c2e003299501 (cond (Nat.blt j 35) 0x12c1dbd0062e00a06690052e02bf58010afd9ac0102ac8e00108841fa50040a90a22350030762360022b532f0032e307990006a081e65001e0af01fcad81d4b842901d81841cc7ecac4ac0ae0ae87a9c875a04193e6ff66063e2a067f077b41cf3073dc1ab96b12a4133dcb621905e701cf85c3aa14e010a0ebabf2e281cbfd76a0407c1bcac8ac41c0ac1c1f52ae2bb2aa2b46d21b262210283700fdb75050076b41ced075ec7638dc85219047218f0c0a2a8b07e8ce63d425351a49075e1da8a01c2b11f22a82ad2ae3c6bd02c28f9098c8e504001aca9c7c4adcab41b0ab0aa8a98ac1738f2828a807e857f81daa073ab2975d2c1fdb72190402dc854163200b7103043b2dd2011076363fe1918bfb2c4241075c1d8a18b2c6c10132af0692a83c28a007de4699efc19f276a7e177b77f07fa41c720120622a306a2ae06038a989f41a0a9d7d4695f8c1dbb06a9c3e9d944075af2a35dac10eca85805ef1d9def9df01c6f00195895e91eedef4027f27e7fd0601e427a2a02aa06d701b1f781a0a8d62a206477b0770ff62c167c85d74b04036dc4c1072ec1db567906a858f03efae3ddac111b81999b9988430a3a327ae168173d7b87b6009d49d02c01cba067a1dbc058500ca934041c6ea9cb85a0498c00c29730090a5d80258009642604025c00c965404025e0ea94380402428341e5008 0x10020cb3880660030ab17f0043060650061cb929b2dd2810050752e2a9cb74a04014b8818607be005))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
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
