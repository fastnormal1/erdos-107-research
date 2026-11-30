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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,false),(3021,false)],[(292,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f428c84201004ec24c84201004e414c84201004dc10c8420100500fedc40407003fb6d01004cda00edcb50406003b6e98101600edba404012d00dcba70404803b6e501004a40372e5c10049c0372e541001e403aea4c1001dc036ea441001d4032ea44100600edb860401003b6e1010000001fc100edb820400f800dcb870400f600dcb8304006800ba98504006600ba98304006400ba97504006200ba96704006000ba9650407802ea58c101500c98600404c02a6180101300c97640404402a5d90100f00a976004007500c876204007300c876004007100b876204006f00b876004006d00a876404006b072009876404006907000987620401002ea554100000017c100ba95304006900987540400670098746040065009874404006a00a654504006800a654304006600a6541040064009654504006200965430400600096541040780219514101c0086543040680219504101800765410403c0261cd8100d00987340402c0261cc8100000003c100876360403401950cc10040098726040000001f040261c901006006542704010019508c100000013c100654150406c0350848101900842120405c01d0848101500742100404c0150848101100542100403001cc848100a007321004020018c8501006005321404010014c84010000001bc10032102040000009f04000023c1 (cond (Nat.blt j 2) 0x1005f43b6dd601005883b719601005e43b6d96010089c8b8261d9601005d43fb6d201004e83b729201005c43b6e9201004d83b725201005b43b6e5201005ac3b6e12010021f0007e07fc261d9201004b43b728e01005903b6e4e01005883b6e0e01005803b6d8e01007b87d4261d8e01004f03b6d4e01007c4261d4e01005f826194e01004d83b6d0e01007ac261d0e01005e026190e01004c03b6e4a01004b83b6e0a01006f078c261d8a0100784261d4a01006e06fc261d8601006f4261d4601005a826194601005a026190601006dc261cc601005902618c601006cc261c8601007d032508601007c82a508601007c036108601007b826108601007b02dd08601007a829d08601007a025d086010079821d086010079031908601007882d9086010078029908601006f825908601006f021908601006e82d508601006e029508601006d825508601006c42e0c8601006bc260c8601006b42dcc8601006ac29cc8601006a425cc86010069c21cc860100694298c86010068c258c860100684294c8601005fc254c8601005f4194c8601005ec2d0c8601005e4290c8601005dc250c8601005d4210c8601005cc1d0c8601005c4190c8601005bc150c8601004984b4261d8201004ac261cc201004a4261c8201005a829084201005a025084201005981d08420100590190842010058815084201 0x772e0c64100bf2ea54c641004dfdd94c641004d75d94c641004cedd94c64100d944c5d950c64100dfb72e08641003dcbc2ea60864100deb72dc8641003c6ea1c8641003beea188641003b8dd372e60241003b772a60241003acb936ea6024100dbb72e1c241007fbfb5d824100dab72e102410038caf2ea61024100384aeaea60c241003d75d94c24100d8b72d0c24100c943c5d950c24100cfb72e08241002dcac2ea60824100ceb72dc824100ce372d08241002beea10824100be4395d95082410038dd94c824100cc372e0424100cbb72dc424100bc42f5d9504241002edd94c4241003a1d90c424100c9b72c84241002d5d9484241008a43fb6ea010089c3fb6e601007b03b72a6010088c3fb6e201008843fb6de01007fc3fb6da01007903b729a01007ec3b6e9a01007803b725a01007dc3b6e5a01006f03b721a01007cc3b6e1a01006e03b71da01007bc3b6dda01008d43b25da01008cc32e5da01008c43ea5da01008bc3aa5da01008b432a5da01009cc3f61da01009c43b61da01009bc3b21da01009b43ae1da01009ac32e1da01009a43aa1da010099c32a1da01009949b03a61da010098c9a83661da01009849a03261da010031b50021b6008f49902a61da01006ac3fb6d601005c03b7296010069c3b6e9601005b03b7256010068c3b6e5601005a03b721601005fc3b6e1601)) (cond (Nat.blt j 4) 0x40430ba9643904042eba95439040231ba85439040275d875439040479ba65439040477b965439040475b86543904047323ff76543904047123de76543904046f23bd76543904046d239b7654390402204a6dcb98290401ffdca98290401fd3f6dba98290404a0fdcb72904047edcb97290403f0dba972904047adcb8729040478dcb85290401efba875290401edba86529040223fd76529040221db7652904046efdcb42904046cdcb94290403bedba9429040468dcb84290401bfdba84290401bf3b8ba98429040462dcb74290403b4ba974290401b7ba8742904043cdcb64290401b3ba864290403acba954290401afba854290401f3db754290401f1d8754290403f5dc654290403f3db654290403f1ba654290403efb9654290403edd8654290403ebb8654290403e91b5f7654290403e71b3e7654290403e51b1d7654290403e31afb765429040370dba93290403fadcb8329040171dba832904017136aba983290403f4dcb7329040366ba97329040169ba873290403eedcb6329040360ba96329040163ba863290401b2ed763290401b0db76329040175f765329040173d765329040171b7653290403bedcb4329040135ba8432904017af764329040178d764329040176b764329040379165765432904012c3b2dcb98190403b0dcb8719040322ba95419040371ba654190403aa (cond (Nat.blt j 5) 0x1017aced18dd08681017a54dd0868101790ddd95cc868101788e8d51cc86810178d4d908681016f9695518c8681016f14d8c868101685952082c100de9905cc2c1015f4da5951c82c100dd990dc82c100d95945c82c100dc9905c82c100de98c5c82c100db990dc42c100cf595d0c28100ced95d0828100ea185d0828100e9985cc828100cd595cc428100ccd95c8428101595518c828100be3fb2e624100bdffb6a624100bd53b95eb72ea6241015e3f72e1e4100bc15db72e6124100bbf72a6124100bb539b6ea61241013936ea5d241015bb72e1d241013836ea59241015ab72e55241012f3aea55241012eb6ea552410159372e1524100af52daea61524100bfd58372dd524100bf7729d524100bef6e9d524100be76e5d524100bdd2b2ea5d524100bd7f61d524100bcfb61d524100bc7721d524100bbfae1d524100bb76e1d524100baca96ea1d5241013bd4ab72d95241013b772995241013afae995241013a76e9952410139f72595241013976e5952410138d1caea5952410138772195241012ffee195241012f7ae195241012ef6e195241012e49b6ea195241012dca8fb5d95241012d4a8771d95241012cc9ffedd95241012c49f76dd95241012bc9eee9d95241009893a372e60e410098772a60e41008fd0e36ea60e41010db6ea5ce410138372e1ce41010cb6ea58e41 0x5d9750ec1019d2a5ee0ec1012bdd96e0ec101b85952e0ec1019baa52dcec101af5952dcec1011c59aaa62d0ec1019a2a5ed0ec1011aea1ed0ec101992a5ad0ec10198aa56d0ec101196a16d0ec1011edd96d0ec1018f2a6e1ce81018eaa6e10e81018e2a6d90e8101a9d952a0ec101a9595260ec101a8d9525cec1019e99661ce81019e19261ce81019d95261ce81019ed9521cec1010af263b4ac101acb2df60ac101ac32db60ac101abb2d760ac101ab32d360ac101aab2e35cac101aa32db5cac101a9b2d35cac101a932e350ac1017daa5ee0ac1017d2a52e0ac1017caa56dcac100fd6a16dcac1017baa52dcac100fc6a12dcac1018ed952dcac100fbd7a2a62d0ac1018dd95260ac1018d59525cac1018b19261ca81018a95261ca81018a18e61ca81018994e61ca81018910e61ca81018a59521cac100fcd94dd0ac101894fc5951ccac100ed7263486c101099d8f486c1016baa56c86c100fa5d96c86c101081d8ec86c1016a2a6d0c681018ce5ad08681018c656d08681018bd96d08681018b54e908681017a14e61c681018a5965086810189d8e508681018954e50868101881964c868101885d6108681017fd96108681017f5ce108681017ed8e108681017e54e108681017d1ce0c8681016e4e95951c86c100e8d94dc86c100ec190dc86c100dfd95d0c681017b4df595d08681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x6ea761ec1001836dcbf76b04073bcaedb6a040739a9edb6a0407e7cae876a040060bb2e761ac100182ccb9d76b04077eba9d76b040060a32e35dac101ef41826cbd876a0407bbcad876a0407b9bad876a0407b7c9d876a0407b5b9d876a0407b3a9d876a0407b1b9c876a0407afa9c876a0407ad76aa9b876a0406fbcaedb5a0407f2cbd875a040764a9b875a040762a9b865a040563c98ed4b040565a98ed4b0406efc9edb4a0406eda9edb4a0406eba6edb4a0406e996edb4a04053ba98db4b04057d875db4b0407a1a65db4b0407bacb9d84b0407b8cb7d84b040575b75d84b040779b65d84b040777a65d84b040724ba9d74b0407aecb6d74b0407accb5d74b040525a98cb4b040567875cb4b04076ba65cb4b040769965cb4b040767865cb4b040765a65c84b04076365cb94a04076165ca74a0406eea95ba4b0406eca97b84b0406eaa95b84b040533a75b84b040531975b84b040735a65b84b040733965b84b0404e76e0a98b74b0406bea96b74b0404e1a86b74b0406baa95b74b0404bda85b74b040727a65b74b040725965b74b040723865b74b0406b0a95b64b0404b3a85b64b0406fd65b974a0406aaa9b874a0406a8a9b864a0406f74e3765a84b0406f565a974a0406f365a874a0406ea6f1659874a04067eba9d83b040728cb7d83b040726cb8d43b040724cb7d43b0404b3 (cond (Nat.blt j 8) 0x43f01c41892290b0180032e61410f11587284a348029d50417657332bc2aa067ed87329042e594e016ed1400a95408041981a8d80ce159082ae77da4b963a04037c4990f400ed875048dba542904f23c2a832200a5434042950c601ed8720904294c4201431720b04073973723639df4f00dcc181ed81857b41e41bd258fb403723c3a8ee1bb4fa0837a6ffba5d84b0696e1d281ed84209054517420a04bf02994420100db090e40fcba580418b9062c7b61c8641ed8731907b61d064127622a6b572b771ba5d74b07b5d0ca4100d956f43f2e9a013ba4402a595810bb5bd0fcb968043f2e56013bb2c2a5946010a96528043ea596015b42ec681882a548601ed8742906e575cac1ed7210905afcb810e82a55060195b874a0407787704fddb95429042a550e0100cd1ddc3fb2ea015ab5b13ef3610b70a37286f04e5423cb8ed7b05cec3f2e1a014f3db86429059fc07afcaedb9a040620cb9fe8b0405fbec9fd8b0405fccb9fd8b0405fbea9fd8b0405f9a9fed8a0405f7a9fec8a0405ede9fdc8a0405ebe9fdb8a0405f1a9fcb8a0405eecb9ed8b0405edca9ed8b0405eb7e4ba9ed8b0405e9ca9eb8b040773caedb8a0407715e1c9edb8a04076f5e3a9edb8a0405e1a9ecb8a0405bfca9db8b0400618b72fe1ec101d9f2bb6de8101d96a7b6de8101d8ea3b6de8100183acb9d87b0407ac 0x43b802a595015a300a9540042b43c83d832e952013eb3af5ef2ed0b3061a81826bad865a059f83bc3b0035cc9410edba5d73b0432e552017fc0fd069337d8fe76a06d3654e81060d95e72b0400a74a91714677784b77ea4290a100d87350401d4c8413b3ed8320904194c82010be26b2b7659843a04406097b610ca41019c82812885a9181d85089e9ddec57670bf00d874504eace9c2ac2e8c5d082812b606531080403f62b87ff66e42a07c47e166670060ec1842c4990782e575d2c129df83fae560128b7af0632032e59601b96d74b07ae58ca41068063082a01ecdeceec18407752fe324060a432e50e010b6b94d72b0403ed665421608ec02a594010cba65804ab5fd01c429ae9b5d2c17a5676e98ca411b377200943210559803b61cc10636bd0bb2c03fa1d4125dacbd0be9ffde9c1cc02a50c010acfe72109046c832e94e010cba43806e935cac1d94e72b04cbad7650e813003be6b2ffb66810b163506346512d208ac90a9650805f941dc1cc19b61fa0ac13b336337dfe8210905507410032e95010cb54080400087435048902a594e0133d7706ab0c68ca0cb53180407bc76e006432104150c42010a6431804de89c02a58c601b5d964a07b658ca4101891291a8983360a63108042a590e01639821a07b6590a41b5d963a04038f45200e959e1af57f51f43f2e92010613fa)) (cond (Nat.blt j 10) 0x4b901a92e94c818655fe5746f66fc6fe063841c141f81f41f01be7620feb968042c505ad0b03333a30629018b4063444b42841ad40a0061a019edb61d68138a102f9cc0a8bae5cca4118a753821b0428428804776ef47f060916acafc194b1d2d41ac6e4c1ef0ad0ac52d061817e4cbc18a07c1f41f1bdcf73d5a9415bcdfc18b03419c7ad16f1063b87d520644c19bf0a7521805be056c281ce608681427582a5d4e01ed975290404726ea47a7ff5a62ba0601b6e9d0a410651e54af1b3187a429c29949c183a5f3329061e9907707675bc497375a328183e1235693796f3601e970a9731805d6610e81ed97329050011b4184785b951d5fe9684ad5b4ab1af00a97560479028828548818355ee324061d540720716018672b656437406294036109416dd26086816ea00db87105cbd5ee9ee10e810fa0cba63805b8418be1e500a96320530cb631804385b9dfd829d04201db9742907b61042416f80a6ed9742906db65ce81b6d975a05ce610681753982b0429cc42010a7531804c5508281010e5ac53bc18225bb1b106f2f1061894c45eca8dd0e60ac11ac4607e556c2a019aeae9f612c11fd65a743a0432d94e01010d10f1f855a09f032e9da0152b63d0668c2ad8ea5ca81ed8210905c86602c1ba7d82b058e9c8681010b42a5a95a9dce42cd2d45f4d7fe50192c064a9fc802a59101 (cond (Nat.blt j 11) 0x17ef249841fdfcc87f7258ca411a03d343c4620659c3b250e01db72109072535cac194cb72a04aecbfd7b0407fb0fe6ee1f40ea9658048e403ae61410eb96580419a07e57e9307ef6e58ca4100fd875045d44fd87219050c10d8193b134fd72109044d00062952a861704ea025b2e1281db96429050a4ddb87219076e1c8241ecfdb9a052885d44a5cb84a0401f60feca5807213b4ac1a5c843a0407ba38c92a5bb52c10818c1c01941860008887d03b2596010fe9658065b29d28196ea74a0425533c19b206062a060ec024de5f2dc9489dd86a572d2c10feca9805d0f2cac1ecfdb7a065bb1d2810018360629032590e01626547d8b2fa95a743a0656a10e81743b21b055a84ed2b05cd83faa1a0137abf6de810eca8680403b29cc14a5729ce814807b01ec1ee76a00a9857043faa5601eafdb8a043aa196010ea843806196c86c172aa84cb2b04032a61410eca8580461c801de0036e1dc138689ffb27ae1a811f6dd0ca412e320032a5481ecfdbaa043fb2560101fe92e41868245f0da9cb86a072bae1a810eca958040063b1c9dc95bfd4d52bc18345bb2ef123306c468f2ffb62810feba6805cf5dad2bc1838db8742904bc859d5812c87d01879061858d97f95d36e990a41cbfed7a041867062aea72dda814b56630fca9580432990e01cafed7a040329d901011f03e1bd129018295b0 0x1fed72190693218e81c8ed76a0400ff061a4192a06baf6e1d06413f20712b017a1f0267069dc1931701a92c1e066066ed4f0035c84c10a953180484b40ab065e40061d01a670fb06ab019fc061843c590098642041aa55b8061901ec29429802e1c8c106667f2c1ec9881b07909807ac1e41ac194aad5dd4b549cacd906d0fc0087421041a71063ad70f022a0983108048a050a70a6a5cb83a07fb484241b83d21b040fecb729065b2dd281a6cb74a04298193107d07a003bee1f50ac16746c18f55e0062ecf890c83c402e1d141065b94945f42994c6010985318045eb6e14ca41db8420907fb508241a6cb85a065b2e1681063e5fc15d15c8be83b2a5a010fec968042f80068bc182d0699081e0189ec406e6694f33c2610c601db84329040068b018390610eb9648046f1c9cacdca5fddcac1a6013b2310ea9648049d832a5920126f723064806c84e018ec00986460418ef0fa96480418e646f24197a06490b58acca643b72b049909d06b84d72b05fcbfd76a06572d9281a5cb64a0418380663801c826725526d7ff2818f61bf6e1ca414661b16fa643872b076e3ddac10eb8648040060a402a594810ca9658049803b299601a6cb84a0418ed1a11286f81fe95cb84a04182d2c9946bea7ae1281062e5fd07c52f89882b4187d17c2cc4869c2698063cc6e50f92e9500495bd47ec19aa)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5106295b8c1a240ea96180402618481062cd8ed585da4ca418a7069d018b906aac2c018a53bf6d0824100fdb4507f6d0ca4186b431a051f51ec18bf0679025cc4201322dc8732907f6dcca411b9fd431090429f2a76dec10975318061d750ec1061ca9b21d6810018be062fcbf8398036e6141061d5acc19f40fea96804036ea14113113d062c41fd1c4ee5e940162062b18d0193f1ff6e1ce41db8732906e1f50ec11e7066d15e419e02a6433073db874390419e9fed4329041f47a17acdccdc4187d46977f3b33b907907a1370018a662e06ac420e706e0625681b8067acaa92900062c418a5065981b27781ab442f065b82ec2b4b00ecb8105789bc803b261410eb8438043b870679c1d93a81979a6eb84a043fa99601eafdc9a04ad725b612c1fd843290406a847c32a340061ec193c06bf544251ad0b1279068c818772eb2420678036a347b0a0300061e8193b06bf134240b02ea0a20a32e20a406aa419630648c1a31061d84981b84a01f13881e019ed065c42d81842b80062a08cc1ae0065f849419f6066f819b6060ac2a91dc9e46c440b52c9ee532e0e810bb063985c95d72b0400b00aa2a895cb72a043b255201004a41873064d01af530ff41f0aec6949c81aba065e0ab43fb292012819b7066b59f91c11ca932e0e812300eb865806e0f5cac1db83209056936e18ca41 (cond (Nat.blt j 14) 0x1cb8ed4b041a849e1d750ac1001b386721ec064e01d01b756aa5301211220b6531804021d4dc16e0a6b875a04032e98010ecba680418f3675677237067e81929fed842907f6108241373ecbfd8b043fb29a0100186e3a8742980b052a4006498db361d08241063ec19f85f76a54671f2006f81ae300db84507ae10824100db4230419ee0f43f1001933064c81b2606bd01901aa90eda868041e01d41dc18ed37136f063a41d81801983aa58e011387ae5a6009863205f4ab069d9af4c066f93ec40638573730f40f31b1ecafb8b041926a87db4b049064011066ed0b9d98032d0941061ec18ad863b21b043a98c6011418ff583a6c873a04067ddc8742904197b23d5e623e01a85dbc197a23c5e523d0019240649418f606b36412c068062f1be81a3b4a0b8743290418eb361069541a7a58a0e84419be1a596d0ec1659743a05faea5f6d2c1a97cb4b0580e31a10018ff141abe062e0cf038ccf818e666e126062062d9df01b74097521804c068983a994e0122c7b46018f4063b0ce3fb210a410bf42333f062b40063ecce8489e062c9bc01a313d5c097c18e206ab0032a58013fd00eca6305cc9f8803fb29014ad4abfecb4290418ec067cc03b2e101eafdc8a050063900063d018f306b9da33300ea964043e80261948173557b0ea6518055f003aea141069983b6a5a013b60638002e1ccc1 0x107f065c499c19753f17e36f36fffeb87490419a05f2069dc19b072a06c8c021d09c17fbd872109042069ed9e93a89d403ed065f419a728a941f9e07f7e53ef539721a0432a54e01001baa6e45320087437041a645a14c2c402a1cd0100a843004c802881b6006d8c2b41bee32c4838c1be46f906bb81b7b2af2eb1701712ea0073101041c48f41c83d019a65720740659b6e9c424118197ffd87429041d41d8f9832a50e010ca931805fb0c650828101ae88d1ec963fcbad873a0402a5c5810cba3180402a4c40131a420a04c6608281ba4d82b07fb608241001b7722b0720b373306dcc196306ef93fcbf0025d0c0156e06eb41b2f248b76dd0824106b742840b053a0196e42230193827ab95d84b0419819632bf36e5d08241db942090460a9743805880021d4d413eb1386c192f01aa01b6e222063b81bf00690aa72a06da8193a06eadb813d81bb506c9c1b6227606fb01a3b068e41a37638068b4be84d0196e96b873a041931598e4025d4c01067b4efed874906e761ce81299fed84090403b61141068bc4d5aa9a981928064e032e54e010cb9318069ae1ce816bfb95d42b04bd01d0c6548281752840b04043f43d0cb753804067906780192306ba818bf06f85a06ccc99c19396bd111fd1ed4224226367dc9752904db83b25ce01007c01920062f01bbe541a2367a064b03b2e5a016b5)) (cond (Nat.blt j 16) 0x41ed91432e992010678c1c36060d5d95dc41aea0f23ed37b00a953205aa94e6086810a91402b45f85a80b64ae3262f2068801c673a50ab06aed2c82f01ba506cb43b698e014d60ee061ad3fd4855941a7a5c19e32060660087213041936fed8219058fc1b702fe3ad6abb94d82b04da0193c47632763b972a0402ae5a2443a41c310b02ec067e81866560066f82a029423aa2fb63c63e060a0700ab568500e8070c02bcbac19f9061954fc19bd0a700b96320428c1958edc86811018256393a906da8c857e6dd360ac10cb74380402a806790d802bae5f612c1b97d82b0429d607b00ed825052741820b046c14e504281b94d21b0406b733037d001bec063076128070a5cf95d0dc41aa70e706e95b081c6a6b632f06aacdf06c82a000e65733700626819e50755e3070881c3206e90a88021d08c14419ea0a6060d94a14c14b819ae0a65308043e81b741243d0a419b954b84325d0e010792b61d04241874d21b04367725c864106ce18a402786a4005410204ec5965c8681a97ed2b04684f954dc8428107a075018e5d0681539741a04db41dcaf8f880066817f872bd36c01bd4197f06d99db558d8008742504f88280fa9fa019a80ec9638057ef725d0a4106cacae42e5d0e0128d9dfb4401a8019a60cb963804ab4d9d8e5c8681065db821090579406ec3f6066b14e81be906de0032e9881 (cond (Nat.blt j 17) 0x4021884c10a9653821b0403e1c9010a96218041cf300d872405bb1ba1bb832e1960100fd877042608420100a96340552b80a9310804fd5a9cec24ee0868106b981af3b96d72b0696e5928143606dddb88032d7b3174070c81d8ffd1d1d841c419a7ed8f76b04036e18c173976976d068841d23072f01b7afed832904036e0cc162b069849ec36a596017ac0eda65804f8ce8c9e81c6737b00db8230698f60ac1a64d82b0594ee0ac100a96360402a5918106abc1a6d8f60ac144cfae1f60ac16b14dadcff002a54c013e20d999ac81bad06d9c9b296e1928100bf1e88f80dec1ab2fed87090508d1a51b53b419ef065ec19671210a9410804290c420106f82e7619681a4b863a041ab146f0086327043b294e01621870b072b61968194b621a041aa6662a4cb63a04006ae5dd801d94c410ed00ba871044653872b054ea1ca813b036b42306a881b3515a801b7143e064e002eb00d872504021c85414e34e74f7401a7f069a692e1ce813ff06db41b31064d10e832d50e010ca5438042950c201434cad875a05cd81a6806a94021c40c14e5fed810904dd8196e4a854b972a04ce01ba2436210a068f2d8a81b62d81b04006a98af5badbeceb8b801c02fc01d90c4165b873a04a4b5069a4b0cb643806d9360ac1001c2473e2b806afc3fc1c3b1605ac5fc7e007c0708019f00ae12c07d07e37d 0x41d6006ff829829dac41ae732146b1a41bfb61ca41008720304fad69d6ac3cc1b2d06cee96e1ce81b6d873a052f0fb5fec0073d8ea81830074ec1bf917f0083203044943e47c01cae0a00f20098656041acafae1760ec14232ac0758c1c81bb273f0754b307090acd3d06063e5bbdbc41f12c13d402a5508100a9544041ed5060941a7942307159cec2b1bec1be96e58e8194b821a041d41b3d00e88182807b0609b63b68a810fd0f1074f41bcab4036884c10cba218045d1399ecc4c81cf806ec8021080c106ea41a7b63f9ec1460d84e72b0478ee139cac14a74e8fed742904fd89fdcc81bf700fed8504bad0d4bb01c2873318407481946082c12e6551d5ca81bb943506be185be42cb96d84b041afb4ef58badbb4bb0000b865004400dd3fb61924106806da019b901fe01b2007085cb0fb89ddca81bef2e442e4b91b9071dc1a00361898174035884c16e66802ea084128872106ec01bae516420a04c590828142a5bf28ebc1aed0ecb65804bb6d843a04b06bbffa10ca41cb9e84b05b3fd00f8d1942a50c601068fc07ec06fd5c80f889adbf81be32b84220053102050ec2a54420143a821a0656e0868142706b9943f65a8a5b943a041ae1ba6d84b06eb61928106e80ab5bc50f0033e7e400fed8304298ee50bc6901c62074d41a33066dddfddeddad24d10aded8f82b0403618901))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1073fc1d2206fa5c873a047a5b863a043937218c641863d72b043b2196012f437b56aec8fd7b055a00073e17aee3b5da812fd53f2ee0018773f113a3630ea061d43ad2b54e0182546d4e3364076881c60238073d83a03a5bcc1b290b42f60631686a5070908b2e1360ac169ea0c072d41c6d643d98ba5d83b041901ba52019617376f3a54b83b0438d4f01a93d81b7c0eda548041ae1060b56fe97618e810f3b63d72b051b43dae5760ec10f706e915883e43b295201739240a5b843a054b9fec5e80361d00100d872005184cdcd94ce08b01cea071d13cddfc1c90ca1c2c10a40ba62a0e84783324e1a5b643a05dd41b58d41c2406d9d4eccdf29b612c133706d80186aa5cb63a0697250e810c1b6e7b27341c55fc5fa2ab06fbcab325360ac100036d91410beb43d82b05458c8281a5cb43a041ddcd1ea803b9060fc8801cbe1224ab5207ed32b4750b2060f42cc1f10d4af8b0c1d6a070a02c02c5aec1af113066d06fb07d10dc1b39501e9abdc841bfa071a1daddcc1992d91ecc9d1f81ec03f65b6341b38001ba00e91b50ee0b95b15b55e5a6d873a043f256e1ce8106dac1b354a8070b81b6306ce43b8a0b65b7070e81c320ca531805394fd91a01a2006a8800c84001068fd5e54ee5ca814290e96e5d2812fc1f10f9065001d2f4bf06fc5f803e03dc0060d4ebc1c83e12847d81cb4 (cond (Nat.blt j 20) 0x5fedfe41c7a074981ca80629419ff36c7ff073902877210ca410cd94fb16ecfa96e97981cccc69bb2128100035d0941843d72b0729b5d2c1a6ed84a06a7b6128106ef4ca81c6e0a032b3bb010f869d2e96c01ced3b03b106e5ec3b22a50758c1ba44345a5061c94c14a41cb5077bc1baa501db7070c41c714363432e18e010cb86480455390cf9dfc1fb81cfb071f4ec6e13b4ac13a336733f001bb343a53e4ee441ba6073a41d3f0719418b8061a2e1fb4ac13e53613a653a3653673e93e718de15acd8d5a8d98d9001a15a15e206e90eac1a17989fc1d3d77e3a60086431042a5906013e23e1feb872907ae10ca4106288186044295042013e33e1010c81b7e073841d3714187fb5cca410b8b86d73b048070e41c253b708eec1cef7e4007b847e3071e0042e72c069d8bc81c23b86ed4b04042c06de3ae1d0a41076901c3e00ecb82041d2f0b1577b86d74b04dc41bfe3b7069bcee4500fecb504017037a5d6d41b6d4a356f570076e01c7626e074b01d2f069cc197d065e5dbddc41cee072b15d42883b61960106c881866060c9e5701e57bc4fe341ca37be2045b00f257ae3ddac157200fecb704c80bf4bf80062a57ec4570384b4032e908120beffb2e1e410018a65751063a612a2c00629656e1ca81137224116a800628c032e1cc15715700ecba480481251c500fe818a0076ac1c69 0x15b33bb06c0639004819f5079aa5ae1d681766965b73b041a6b074d018b9d875329056aa5add4e81001d25063a890097534065f1d0e815f5007532304032dd1c1074b41aee323001bf16372e8fecb849041be6fd87329041cfe073f001d0c8c197b843a069f5d0e8137400d8747040064a87b4fdd7ad48018b80b406fa98c8600cba52054843b2e96014320fd62e7ea536074c4194288afca889ad5e9db13072c55fc25d09c18f2062c95e00060ee52e1ca81538007a0fc82bd8b579818b34fb079074b97c4188f57c06b9d9dc20689418333ed073a068c00719c192447e06f901d2d1e3d874329041ae50f2597b16d002950c011b300d8721041bff073916a86dd5803b290e01075c772550a41062a48e0ff8de01d301ba150bd1d3725886412b5a4b962a043b2e560166a0018fbc9ed76a057c293258a815e7db96219057f94980063dc1ad41ba4ed5e307480f8cf902857fcf941bb75b806294fc558cae07071f0187f067dcdd83982f56881bf5075a050d09d7b57957f54965ae1d2812703fa2b25681240018f51b83e152b277073a01fc1bb55b60628c73e8072c159e9ae1d2811222b0008dbf61c8241070fd68d5b40063c41bb114422a3f01ba074a01aed964b82b041b7a4fe075857db72590a415bd3ff5e5007edff15fc1cb10119c18ed06eb41d6c075bdd067b418ef06c077801821)) (cond (Nat.blt j 22) 0x5aae5add0e8133a5f40b200763110419295d8b000738c19a063e23f5f7079fd9b9a981c36066e819018c1c603614374f500fec9204de4032a588100cb96204032a540100cb9520403f2a54106507200feca6041aff3b07d8e9794192706ac42a5e06484fe00071a8197807684ce41df7070e13a01a2620906f078c95981a01c4cb19066c802e9d4415c1dea068a4197b075801d2406bdc1aa97a1181d6607590192d064ac1a9fc69edd0e8152f07b818a9ce3610c8241520517320a04ef02a5d46016692fc0709c0071901972069333077c4036ea041070c4036a1dc1075e4180c910065d01cfd06a89de81de34e0067f91077c8188df99981c326f007090da3725cca411def41b460748818ffb97c84b069ae5ce810b973180578b61cc424100196a7b82fe06a889e4c98833c2763f900196925ba4bf4196d073d81a7b7736276352d0dc1dbc32a077a01c294b9067dca0620ecba38041d717c1a22629478063d81aa0101997e65b21d2815f01fd5be063c4a801da2222a3b962a041a40072a189818f343f5b162307095c3262240087434069add0e81a5b743a056e4bf81d35072074435063a96d17b45c00065841ca4322077801c214b1067bc3b2dda01065e9900ecba4041d685819f906fd4bac190032e5d8100b975304806b8c35fe5a9437429533063ad0ad8a41a756266c7f256dd0e81 (cond (Nat.blt j 23) 0x1241d3d00db425049074e15b01b2b5b67e7072e4ff0a071edbf4eed4943b298e01072c3b3f6e281a63b21b07f6c84241006079e01a6606ee01f341c806ce01e2306089db81ea206e981c2c3b200b743306996d0ec1061c8186e070f01d350965318056b8fd0258c42013b4065d8192a072c158d59829dbd0f8d3f00079cc1a6106ecc1f2f096521806996d0ac17fb767067f41afb1802e1d4c1065c01c24074f425944201674001ea80097636043079b418697f706a94032dd1410779c1b7a014dc1eea37e4a9078f0182b0c1de6101ca3b87ed4b04fe0fe8006a841875071841a710019ba534071e81ba00b80636a86e0071c002e5ccc197b743a04182e2cfd800729419b75310606a56bd07a0778003b661415c03b72401141da400974340725f50ec1c97ed4b04fc00066c41ce952b076e9a499fdadc1c67067ac1d41d01c710a8873d42b041b36ec9732904706b9f2dfb52c10075423041de2064ecfad18003b5094166043263f873d21b041d260b7310804ef55c4ef00066a56fc28019926776af070fc1db20698c1c69074e002e1d18100b974304194d8c247415abc1fd2c40073a4bf59909957f41ea507d0637b2378070c0ae0032e59012a343437c5713a608ab4a94a98aa002bd06e901dbd062a000668c1ce6073f01881d326612625fa07a899c5aa41c6307a3644705ef47d5b1 0x419f15b30790fec868051077c87ed4b041e36db43209065721ce810e806f940071060b81cbe07ba01ba8077fc1864061c81ac1f2f7be06ad81ef206dd01f2b0779c53acb87420906e99082414ea071f08077d5da0996ca84a0559c007bb801d0c84106ef41b02062fc194007b881ba2077e41e6d06aa01e7d07ca4906aa8186c06507bb01ebe7b806ac1b0768445a60c819d91590276e45a5a9001ee106abc1901ba1077e01c2107df41c0186b681da05a507bac1ebdba74329041a41826072da56a1d281ca8db7b05ed0036e1d4173f4c1a6e994ca410789ddabedd0ca4106d9c1efe076e81f22ba64329041d7b079941aa206af180eca8480403b2a10156cdcafb7b041be70ec8438041aae06da02610c2014e00769025908201564535710c72136cac17bd725536001d73578ecafb7b050b81821254d5f841d290ec9518041dbf065881b6260f931936cac1da8fb7b043b190e01ecfda6a040072bc1bf506fbc1d660ec9538041b2295ca74a054f5cd4045fb81c7e2c1ea806da01dbf52f07ac81ea406aa81a6e0798c3b69da01078c8183177d069d4fa55d81b35079d8036a1d01073881cb800dca8705c961d36cac13e352c0eca768041cb727729d0a41fdb742904ff895be073ddebcd753b21b041d390002a595c1079f81b3e076d5495f901a6c06ef81f3a34e078a41828774201d3b))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x16c1e3806bddc060cc1f3306af43bc1fe34710bb641e36078b81e307ff070dc180036d0cc14a546e061c9c4b80ca9518041d25ca6ed4b056b83077cc1dbf125068a82c819b0079c656a1ce814b24a50ab074e402c18680aa074e00076b41dea241a23077c802a194c10ca651804032a1901481e2f06bb93060a81f2a06ad03981fba4680b2078ddfd81a627250096502041dec19e8ddfc3aa54201081c2c47b5a5061896981d320a4001da77f307c9c1ab10e307edd1941aeb067f42bdc881dea101cfd077b019ff063e6196d0ec10a90a8635001de207c941aaf7f106ba41efb07e070ec1bbb07edc1e324630a45a250d067f419fb078a81dea382b41865060941cf90dc801de806dc76e1d4a4106ad01d36074b9de96882811dc29418f60a60a7633001de048b078a01ae7067e4c0608c2adfbc1ef920206adc1de6076c819fd0a51c29129900f8001dbf1c1d3444a0789c1ae6067e0b060881ef8070e01fb40a70a847300b4203042801de6061841cf596ecb4a042a01e41bb6078b55f41f2006aa90f9dd95fbfb2c824107b074a61d72cac1077841dad067e028196a1ce8107e473283c80076e56f81ae02c19f20096512041df60c96518041ef807bc01c3007eb01fc28001d90841077f83a5946017f84204f30af7d1a41dc1dbd060e01b660a0077d41ab606abaa1f2d2c1076e81da65a1 (cond (Nat.blt j 26) 0x156907c8ceae172dd281663073cc9315a8007ed19a0183e077a01f39072a01da007106da8b841cb4063061c81f7066b5f3078ec1a2206880df19810a8187a06490192233e06181efd6dc1eb30c95438042550c20133b078ef72150a4106600c965404032e15810cb853804df0b63c0fec85804537ca54b72b04036dc8c15ba53e07be0e807b158185b994c862a04063d00ca656072bb61681caed76a0614f5cac1538001830681d3a0eca938058ad7cf2a35dac1356c694edcac10eda53804037295c1156e56c6e3f5da8154cb72a07b3ee1681140b54d72b07b3f6d6810ec5438071535cac1001eed36b93a862a076e188641001f73627074a4193707d95006f9c1f7e078e81841b292a0071cc26150e01060c01df500965320436994e010ca65380563e500da86404037299c159ff42c485f7624077d17e418bb079b019bddb85429041bf006fe01ba627356d0ecb858043b194e01caed86a072fb61a815b866eecfdb6a041bed001deb077cc1d2e7ae00b84210418bb06fcd6d42c42dc1eb8077b10ed1b19981d610ba0b30ad0b5074c419e3001db6077cd207cd81ae0060881afa0f2781e31068b01fe6078ec1dfb7cc4742c183634a1030b8068c01de54e1d6d0ac17ab072fd2991c485b3001af8068a9a077e41820078c41aa8066d0f079d57cc1928100076cc1df05f53c1a29077e0824a 0x57fcf941f7607cc01f2e62c0678cbae992dcac16b75f86b8cafd76a058d40062901fec0b7071b828250098432051dd7b01baf505b419e30779418b731ac01ea06a50658c1ef007b801824181ea200c96520403259101073c41901eb807dc01a3162600dd818bc07188032a55012e32f6001b2e6a81f006281ffc32e10e01079f3f6e10a415ee00b6431041d7d67f5a4188cb2fb5da8195cb63a059f8007fb81dfb077e81ba42458819b8076e8bed6e01fe00ab071881ff907ad41cee07d53e5600799c1db6060e01e652c2ecc5e11225fc081836077c97071901e7567a064e0193a07b941e77073a81ab2580077e41da3066d54fc1f72484c41e29066dc1db96a063d066cc1f200953108041d6e853b72b04bb57e81eaa0c1de74f2dc87209041e717b0001fa200ecb86044d96ac4c3f6dc82413f37ad001fe6077cc1d7c07ee028c1c3a07fc41ead0b406df0bcc1ce60750a1c81d01aa806ae01cba073d81cf4076c8187007dacdd01eb7194c641494d41e3e078841dad060bc1e3c00b8431042c402e50c410f75f12c1859d98cc22a313112b381931241ee2005079ac1c3cdc8642904032a188100dca8504000b6433041937064d43b6a160166407aec481b854b72b057a81f323b0067dc8621904066d060841dbd0ca86580432a10e01070b41c31067cc1e3e07980d5e6073c7f6dc8641662)) (cond (Nat.blt j 28) 0x16f007b81b9419a307cc028215c1da1073b41c7b074d59061881fac07ce01ee25f96680669c186479bd0032e19016f44336eab64ed2b07ae3f5ec1cafeb6a0406e8201c419d8a01bea06f1a8067f81e20063c83c5bac1ebb6e0065f81f2b726067e01d3407ff01ef3071b99d0032e11010cb43080432d0c601181b2f7f707ae9a9802190c010651a52419f695cb83a0426bf062e4aac1aa75ef01b8818ec62f335071a03adaddaf0aa9af57b841406e106f8c1a068419f7077e418eb0ea0606e407ad1ae4197707c901fff07fc4825bfc19f1072842838074b5880584707bb10dc8428106bc01c6633366c62d07ad5a85fc8183706137c1a12a41419f21a66b91018b66b56ba2a86bb5ecc9ed86a0618f486c101af41d29009543405607fe83941c7c0a0cc4f17ec1fec06399afc1eaf13107bbc1bbe07fc019ba06a816817a0a899bdae0006d841eba079e9aec1ff90e4071ec283213b5fa22307fac18e569af81eae00b74310402e9ccc112e06eec1805e419ef077c5ac5bdc3cc28b30a65218041eeb07fb0800d761504035d9141075a81cb6071901cf4066d01cfe075c8035c8441d74310904182907dcc1eff00fdb75041f325770053100056f8c065b05e09e1995ab80062ed063c07fbc2e81c710a0a0547b06ecd81710679c1de96b407a91aa4196707bd01ee407f9418a7078c44065f48 (cond (Nat.blt j 29) 0x41ae3064941eaf0a194192336d476069ac1fac06b9d8d14d43aa54e0177b24ff8ed58b5f801aa607bc64ed88681001936075e01a3c07e9cc1a413572f07bfdc9019e207dbcb6b7075d02f19e819220a2cc1eac081924430064f81f75061f81ae0002877ca9d76b041ea8064d1ad41c2c3a3075d8494466a00b854505adea72e168107dc4187a06af000a1cdc9c28651300739c287e07ce8193117f070edcb41dad06abdac81ae172a07be9bfc1c293a0075cc489bdc2859bd89aa7b5da810ea9438041aaba9cb64a041fbd0a16aa12666d125eafcb8a041f6e6f0066f40064b01f2d072a1bfc187962007bdc1f2b6a9004a84ec192b0708c1e230a81e1068dc1e390a072407bd1be419b707d9057206750eca918041a3200dca65041aeb07df82801d3d074ef7194ca41060c02ddaa81f29001bff0a41bd068cc1e350649c4981f1c801ef06f5066cc1f6073b1370a3dc1982831758f566a806add39d1063cc1e7d319e001c840c106d06a8b6e1c424107ca01c440c2590c601722280075941df1667060a153fd4c18f101be01e7807fa41d64060a41e5fb81826068a83b6a56016f0141d3d643871b06a76192813f93a26646ef6f02a2c9ed84a057ccacc06fb0c00a3b81fb707306aa806f107b982e018bd5f0864d72b06d935cac10f332d3f5060810c61c2c1001b7307bb1bb48d418f70f6 0x7fb21ca4177437a074b01cee068901a2607ec5cf43e97cc006df41f6200b864304197607ddd9d01a7e1401950841075b41d65074bddc41f3aa9cb65a041d28078c01b7865b743a04187b0ea001a78071a8282707ecc1a22723074981e305b676e079881a7e06cc88a08a5ed400a2cc1ee02818ff62307ca83c418c1eef067065bc5c01c693e0076cc58871aa72dd28176c00b74250488c1d6700b7213041f370a08c1e3e874cb2b040074801de8067f03d01fad0028ad07ae81844063f41ebf07c983a8287f16a0748428b807dd01f3a1695fd07b9418f907ba41a710718cee81dad13c51cb802594c01069d81e78766077981ae80f2953b72b05cbc1ffe07ef1cb4e982b41ab96e5001efd73e06f91e065981a6e07ee459c1daa065a028720a1986d9d841c7207cc5d91cd819f407e8428fd75ba41de40af4c1f330652818b50ea73b076b851c2a41df2073b02ac18b3cb8fd7b0418b12bc36aa9ec86a04f72906ccbabf2da81061b01cff3790019f4a9c865a041fa406bd4073860f07ad8d07cb419621b016173b07cadcc019ee07dec18af735077a990a1c2c10a1d41cf70a2b81f6a008642704286a071a9cf01da2069981fb1541dbc0a70ea643805b8018a706ba41ff44621c36346bb43abf5da817210002d908c10a1a01901aa806ab0036e5941063fcde01eb5101fae953b82b04072f))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1201de9076c41ce1077e419716660a1b81fa40ea951804285dec1f2c1f206f06dd81dee07aa0282ba64cb2b061932cac1a5c643a041dc1ebd00ea76407723edec1770149948bc007e8d8077a9307fac187d077d018fa066c828bc7ae481e2e6b00f906cf01ff12de941c301c035d8941065f41f8287807c9c03b728014aa6f4201c81db83bc065d1dcd8a3abf71a813a5c64d72b0403b2d90122b01e881c28481de415dfc032e11c1077b418f3066ade9cb0789daa41b3507fa828600a2d4c07f903c81876066a5a81c9c18f6065063d4c80eb9295bbc0321914100b6430041ac1901db176c065001ef77a4201dea063c019a807891a981b320a0f428c1e7007f9c28bc1a7074f828f507ec41b2607ad8e07780907f86192dcac107dc81de50778db901d0197507307bedcad8e419356e8843b72b041f2006f00ea95405da0196576b953b71b043a94c6015fe76772bc84d72b04399bf8007bc46801d351c1db9a96cb4b041fb9061ac197e7690778819a007e841d59f81eaa064b8192a078f01cf6068e1d8d7e093a2101f6b06e98186c06f981f7f076b37218ca410ea8648057e40a86cb4b043f9d857dc007cbc1eeb0a2bc5e81d310a3a01fa40075427046a8197a06a801c1d8c19784c1f6907cd41ea4064a019241780f96af281f7b0075213041b7f6770b807d90306273c417c41aa51a8 (cond (Nat.blt j 32) 0x5b71fb828a407febfb5c82411220e901e7e67ec0a4ac7d81dad0a5902820078e4283207f8818e2078dc1e3507c9419e3101fa90668c19a17e80ca864805f981e2207fd421a317206ff01c3c06388006dcc1c068407ea078d9b16252507efc1e32067801f6a4ee078d01f22078c0282f062fc29281f3076a829610098640041ceb7e200c9650056a8791f9c1e019f26e673707fc5f89dbdf8ddcc6841ba20a2b56c9d8c1b6e07fd41a2013eb43d72b04dd1b9800a38428b50f0067a9ecc7078c819381ef067c06078b80190c941006432305ccae190ca41066e41df7075a4ebc1ef773076e7b876a0c9631804007cdc7ec28bc0a2c12edeb803fae90145ee4032615c107d941ce10ca9508047d07b0889ef41e2a064c01b819e800b643204807bd470a081df85a437e500ca8660419a8065c03b819337ba3a80f307f9c1b707620a1ec0076841ef30679428ef2defc4b027b67b517207f981c3972827707bbc196f7ac170001970c9eb76a041930feb720905ebc286d3a40087b07b61e0067841c6b069b5ebc9ac1faa7b17ba7b2065b400e01f04b0072e070ca952804025948811e21f87ad7b30640a3c828e4073a819be076d81d6406df0287322c00dba75041973065a5ef5eb9eedeb59909bea5b6d2c1a64db2b041ff4001801df20a3b828e0073981cb200ca9650419b7681ff2062901de3 0x52901e772260a4ec28e00a0d96f83a81ffe2a0381f2d1429ec0a3a0286e0a1b029f90a1d81ae196a874a05f885cc1822067a81f622a177e7fe2a62b4ca6db4b0402a19441079b0ba1ae4282b7672a8079a1ef428a7001f7f07ca41ffa07ebc39819bd6e50c1ae1077bc9f438dffc28e6067ac1f3f27e079c41ffc077b403aa19017ee06798ac818210e30f2060801d8b88007df4182507c9db8c28f6066ec1f3907eb41e710a1c07801e27078941def1b7077fc1f3d1b61e71bc7a07fd2b56028e81bd1c1ffa56611ffc19b91e50fec93805972507aba4f218a81001f7a07c91b8028f31b32b21ec7be7f62bca8cb76a043b2192011f81b3001ab71ab1b442b066ccae5eec0242b81e607b90609028690788000a5a48079a42b402d50c01225236073f91d47dc1a260a4909d1ffc1fef7f406ac81ab60a0fc28671610954318041dfb077dc0150c8411fb1b6067c028eb4f40c282506ed81fe9068b0032194011b2067c43c807f8101d7e46b7657a37a40f1070a0192a07be81fed1791f8065bc1c26077a01a2a1f600b6532047e81def077a47ec7f5ecc07f606880a4419ae00db873044763d8643290519ea7b61a8101fc863419aa0a4c019b4702835065a6a7ae1a810639819bf073cc18942270a1067ec1cd50f8427435b43d21b0423b877b6fc071b807ef0a4b432819b10669c1cf1060)) (cond (Nat.blt j 34) 0x41a2707c8c3b21520106f803aa15201060a5b806a72175cac17e0001a6307a949883a41e7b064741f6d3dd84c0dfd1c0a2905f9f077dc1eff078cc02dd0c810a09c196a071986e400a68c1faf07fd49c49803a0a0e91a006984d73f6dbd429285310a5d42967075b4b941d39067b5fb41892c01ea32322428f60a2881af1201f6f07a842067ac19f707e9c1861077e4183f26b0a0a81bff2ac2e37ef060c8287a060c429cbcc007fd029a207eb88fda0a5d02966075b1bd029272e406107a881d384af23106980c73e249c039c3a05fc80a2841af01c1f6e07a80282b0a1fc28f507ce019ec067b83981df60a6b428692e87aa7f22e90cb80182a7fe2b22f676c3e16990e81077ec1e79079d428383428787742b50a2d1b99fa80dca872904784aa5a99aa41f7b7f52ed0a2c9b901e73ca5db4b0402994c8153d001f32060a0b902823077c8afc1fa02e006791a8dfb01f782ea001fa707cc5bb4292007d8c3941e31077dc1df9078a41f67174547801ffe070fcafc1c3d0a0906c01df51bb1e443b0678c6cdfac00a5e81fa6068e047360a5b0293e0759126ec0a3fcaf01fb6648dc1d304a7079e88a41eb60edb87210904af01f7d4028ec067841f2f078bdfa4af41f65dc872190478c1f742e600297707e8c994f6e90a3f14941d2d06785f8419e307ecd60bb0a5a48d01deb0a688283e (cond (Nat.blt j 35) 0x10018b77f00018b6fed3209040062d17cc0062cdefc0074e01a26001d376eb001d36064900074d50b80074d0196a001d33065c40074c81971001d310cba518040074bd9e400a5d403b7290100297300edca2040074a8fb000628d59c007fec19a6001d2763d001d263fe001ff900a98550400a7a53d800a7a1c9000a0ac029d9441001fed00d98330400a1816a400a0d001d50cc1001fed00b98230400a1b401d8c84100282e00754170400a1b4dd000a1b001d884410130a3e81a7518206ecdcb01dab0729418680a1b81d7500186a4829310a3dc1dae0a2b42a2907d983066d050a3e41de016107ff829a0068f828ef069d029a80a2d5398a063b019b8070a81a3816507cf81caa071d81e785717690a7e528019b60a2e55e8282476606f89d915e41efc069895de56e18a810029b4061a034028f707780186e075a9384292f0a3d41dac0a2ac2a2707d905076f828ef069c81dae0a2cc1c28079d1ca41b7006db81bb20ff069e81a60161269b85d72b049281caf071cc1f2d07a7ed06fac589ec0d2059400a6c81fbf3828f5076eb2a79dac1076f4186b0759d2f8292c0a3c81da90a2a02a2407d842614860107df01db60a3adc801fec07de019fc07fa01db40a19c1c7e079c01b6c954b73b041b69854b73b043aa552010fea94804261502010985418044983d5b801ca6071abb23ddac1 0x40254c8410a6a801882c187b0a1a81f36071a829b77e90a1d01bfc0619029508da91cec286e06ec01c62066d92b3610c424109743180400c2a2d0040aae40102a2800407300447e0037670020a8fc00e60a6b42d070a0c81e6e0a4841d38081c66079901f2e063f4286e06ac800e50a6b060a0c41e6d0a4801d370a2942cc1dff0a10a79029aa0798429600aaf01ff90ba079d428350a69029680c1d29061e0b07284abc1c230ca854804c06ac000e30a6a840a0bc1e6b0a3f81d350a28c2c41ffd079c41af10a7b01e730a0cc1fbb077f41fc2f860798c2e8010c40012ab7afdb7310904ea4292007ca5eb428690a1841aad3b3062d400ae0e00a69429a706c88e0a58c5072e1ee41c6206cab6e190e410a3f030a4881d230628c255042010759000bd0a6901e670ab2c32a5520106bf8293f072d1ed41c3e06c997a8d0618c1e6a06bb01df60780a6ec29a1078e029370aacc1ff00b106ba81e6c0a0b0297b061bc02dcc941071d41bf90c95218043b2a520100ca94204ab418ea0fec9480727b6168147b495854d73b0429c32e15201002842cc297a06bd41ded070cc1e317ac2f907494cbc0063abb67e1ec10018e85bd0018e7fed854904006397fb61ce410018e3fed843904006387fb614a410018bf6fa0018be5b50018bd4ad0018bc7a00018bb62b0018ba7b90018b96bd0018b86ad)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1fd821090419e902eb610e81ba3d82b042d02ddae90c6082c1067f4006e0a1d8ff818e07aaca7d84b041a2606fec1c3b0a6881bfd0bb0a1ec1ded066bc28a7001a01a81b42975242060ac28b606be018be7a8068950d91e4006706a0a1cc1df50a5f029bedca97390428a6101f2000db84307fae10a4106bc02a158c1af47a4001901a0286f079fc1d7f06ab01ca50a7d0edc297a3790a6e029b400b8747041bf40a2c02870ba7d83b042981af14727a10019418018c1d6e0acc81aac0a290c062d4dc1c901e2a0e7070d8025d4481079ac2aa90a1e440a6d829b2075ec1e7f071b4036dcd413740a1b0036d0c4107aad40a7b90a8290006179c2028a07ff1c2b240c2b025c84201076ec1ee12c286948069c7c18af0a1f81f6a071f829eb7fd0a2a01c30061e02e42a3b0a1e060a59d0df2e3b4ac176e0e8072e41be3009721205bec297300982160456704bd77b7307b1723067a41cb972549c9006d80a1e81f664610a1982a370a1d018ab00ca964041cf90d0cc8009731204da9c84c01354021cc8c17f50a2801f3a07d881c76070a0287a06bf0286024cc832994201367965b83b059660428107595965cc6816bb0a1801f41ef06ab00d821505e9c1e1d0e086c1731820b041a2300287806ef1d901ee4074b0024b07ce41c6d0a6e9fb01bff4af875d21b05d882836076e81f2e7a2 (cond (Nat.blt j 38) 0x1064f1691058c8281002a6606b954ec1aee002d82d02e43c81b6400dca75041ee50798429e800dca95041f300a6fc4fc29a706988806ddca97490772a5ca410a89c29eb0ad076061cc28fe07da93857b03fb1da010658610f486c1a5c743a043f71d3b4ac1002ac2b82b42c029a0068ec4e01abb0a8e018e20668c1ee10e90a781ea85077841af406b9c02994481068dd9a03b2946015784bd4e7064e41c3d067891ec28bb4f206cdc28e7070e76e5cca414be4bd002a82b029c4d01ab74ee0a5f02a343fb57f43c07d9dcfb729cca410a3d134ef07d812dc1b345e2064e028e40a2a5c973a0772950a41974b82b0419f00a991cfc19b70028829018c1db00a6bc28ae07af81e3007c8029f30a6ddc061942aea0a3c028bc07ea81f3c6c380398aca9d84b042a5c86010a6c5706be81ba41c3d4e801c0ed80329950106dfc1daf076d4329506010a4817b56cc2a2f103983a596608681068cc1b6507ccd7bd8fc19ee439820a041df201bd1be13897b419ec001e81ec1f028a66d30b8ca9d87b041e270a6b82f43e429a64c183c0a39c1f3307bdc28290769c2b6b0abe01a36467070ac1c6bca5d84b041d280a8a428a60ca5218042a38067a36e9cca41067a01aae00a74300429d0c6010679c29ad0ea0eb0a7dded9b840294c841183b4029cc481081a240687660bd768001c9afd4e9c8681 0x1c96ed2b0697258e81003c03c83d42fc18b30a4f81ff807ff02baa0a2c8283e07da01d32073d989570a9dcdbc1aa60a6817802976722643e76d8c424106ba400ec0ee0f00f3515a04b02f418b10a4f01ff606290293807febfb20ca414fe060b01b6b954c83b042ba60a0e81f64074b988535790669029700a9cd6f01be2dc96439041af75b8065996003b83b43b019f616c077e02bbc0a7dc1ee4079e01f6806fa01eae0a7fc4a019fd06df01b7a0c816d16213e0feba5804197b0605b7078942937563060a000ea0ed0e8126077d829f50af880150c5c10054312041df6069c01aba00a65340418a8072ec1d750a4cf61d0c6410aa941f7e4f5071e04d428f606dc818277770038c3943a01df10aed41ea7067d84841e710a7e01eff0a8d1207d8418fa182a6206bd80194c8c1069b194e60ac14ff062914ec1b2a1760a4bc1abb07fa41f7b064f0197906cfc4c81b6f069de5ae10e810659658ee0ac10a59428a306cc060750a9c01df3565003802f81efa0a8bcd077b0b0c20a9bca5390628400e20bd0bf0fb0a8b81cff06c981df9062814dd3dc292b0a3e41fe506cec412e0a58c1b6b5828fb002f02f83843e82a33061fd4db61cc82410a4a41fe31c2b750a1f41cff5f0954b83b06992e0ec15a90a4fc29fc0e24f716e06acc2069bc1b6712a06cdc1971573064d16984002f6592e0ec1)) (cond (Nat.blt j 40) 0x42bc19c2b250a6c829e80a7986b46c82c221ef0a8f4a16e5290761760631a1062d01bbe063bc296e0610ab849079801b24074996d870a5894f01ef80a9065bc18ae141fea0738818737b65220690afb01d7edb97209042063914b45fc2af07be07ffc29fe014c5c82c1069f0183c07fec012e0a98402150841078c41c63063805dc1a7a004a44bc1cbe07f901e32078d01b2496b853a04012812a12d078d81b780e90a77c29be0abf429aa06e00d8733045b42a340a6fda17816506ed585200f6063a829750a0bc28390a69c6a4192e201cfb072e69b2e5681a65b83b041fbf060e82aa806addea85c76e54ca41079f8c61082810a4d42a58420196b831a0401201221250aac44f85c41bae0a4f93e43bc18e30a5b828280ada0293a0a8b46a01937069b84073d83c5698293252c4f2061e81e4193f069981e36077801b3c0a9fc1f13dc59c5b2dd750ec106ce832dd4601003f43ec3fc4884ec5b81bab062cc2b6106f06380296b1b36e9078ac2a2a06ba81b6606acc1e7d078cc192807edc306dba56e10e8106ab16881e3006f0f816c06cbc1c41c000f90fd078c44e45b01ba90a4e418b10acfc1b43a85f429a100b965704032e55015270abc81c8032d9401067d43fb1960114197c602a7223600a6536069b190e816b1bb61281068078a01a419c59000f80f506bb46a13c54c458c1b26 (cond (Nat.blt j 41) 0x7e1d082411a21380a1c59f82afa065c06b81c65a5cb93a056bdaaa1d0c82417bf06d84606ec03b65960106bf258f60ac1b96d83b05ab029ea72395b721a0401337ef0a5d01b7e67bb93d82b0432e54601519320a0400a9d41dfe072a02abd10013d13f1620a4ac2aa80a69419200ae9429770a6ac28eb07ee41ee9070942a726af07fdc685b88187f073bc6a02a74079cc1974b73d82b041ca606e941f2972dce810aae8013a13c1292c29a217f070d818fd0ae8829740a6a02e46f01e6806ea86f81e6a06ab84081ee6061ec2a6f0a9c41e7417e061a0013e13913b1bd0799c1ba90b81bb063f029a70ae842973284a029a117e0c29270aa907f81ef7079a41b2d40296b0fa0700a6e42c2b06e947e02977a5cb94a047060d81e3606180cb41863060d0d17c004f01e651fc07bd41e6706cace0a5a4406a981de706ea828fd07ecc183f531820b0402614c81004e42966070c01e6406aa01b28079881b82ae50a5e8297c082972073f81fb007b801aa5077902a690abd41fee178073981ca20700a7f41b327ab7ac079b01b340e67ad07691eb801381350798c1b27074a41c2f06a9c1e6106d06e0a5e4297b06feee5f60ec10639c1e3807fb05d81ce47ae060b81ca07b806e0a9b4183a0a7ec0150c0817a67f43741267ae0e3004c04d44c86d01e3e1f5063cc297e07bb82b780a5a81ba00f1 0x429b317206db81bea07c844954b82b04dcc2aeb0abfc19ed643b82b041b7e63873473e75d804c41901def065005f068c6805f819419a50658429ec0aaac90fd064d05b428a606f0a79878c66b70a6c05bc1b6b07bd819a90a0e028c7881efe06f9c1eac06fb83941bef0af9829b813f0b50a7f9dec183a0a589ff1bd07b81eec73d0c1b7606ec41efc173b73d21b057a818c1ce7005f05f8193f0af9029b613217206eb41eb095b731a06dd360ec10a2a0e005f45f81aa51fb0abf14ec19b006cac1d6f074ac19350a0cdd4e10ac10aab5ff41d81ae607c901ef2a7cb95a041d9ac01dc29a9005d05d85e1d065f459419c29be1bb064e429e40a1f82bbe0a6c0192c07a901be61370f50ad0adac29f80a7d87e029640ab84d6829b4202aab0aaa5fec1e7c0a4c01cee061f41eac732840b04293f1e10788e5ced0ac1b73d42b041df106ab05801df3061f020abd819aa36606e005dc1bbba65b73b04589006eb429a31bc6aa519820a051005bc5c43b87c41e7d06efc4c029829ef0ad9029f1060593065d819320a6f428296f40748429350a4cc19a6082aee0af36206c9429f5071cc016c16e1701730ed1f0079f01bbe12f0a50a7b82b630a7c1f5520a6b029b66f31b90a4f02ab9064c42bb60a6a06c829bc0a0a01d20066953441868a5cb74a041dbd00b972304036e5c41064869721d281))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x122c22b141de1101d2f1c3a90ca602c15fb0079479c78c7a81ef3070d46985903f02bba0a99c2a650a9ec99c19a81b4065ec2c2d0a8cc28f10a7fc28ed0b60a8b42a2b073848a82b019ec07006d2710e1b75d83b041902a6a073a180a5c8286007dc01cac0abe48a01d2c201c2d0cb6518041bff0789448c1dad65b973a0596e50e8177f0adc82b6006cc9cc6602c1627074a838c32dcc601517430a0428c58c8a401bd1bf2c6b088819a00a8ac28e50b09429f70a3a41eeb4002e594810a9b0032d95010cb54180470adac2b690ad85bbd52e5ce81b64d83b05fa9aa1cca602c10cb6418041efe121739820a05ee088001b307ba82e5c8601147ec7f84439821a05dd01be5631820b0459c1af57690028fe06f841ee472206c8400a3f5c884d419fc0acb81be27f90ee7657b206bcc007b901df0078f83b84c82b3f0adbc2af90acb45804d001af0a8cc8e429eb975b83b041b41ec5b81b62076881dee0acf4010c80c12429710a4c4206f9c1ee117e06bc4684192506e8c680023107bc01da00a7a00150400106f90182806bbc025d04810648832e50601743820b06e5360ec1519430a0400e30ac89c081bbf0655018c7b80078c82b6307a884981884d001a117f1a31a6120064dc19640a7bc5c028a90720a7a47981a019a8309071f429e70afa429bb07abc1bf11620b80a8843a1ae82b32 (cond (Nat.blt j 44) 0x42f500a9bc2a6d06d9c03721c412620a9d29f614e8119a815e57e8597d843a05a818268064ac2ba716007cb89ad30ff068ac1e20a97d43b049a254ed0ac10a9902a8196700891bc019f1076d4187d0a8cc02250a8f81c69077d82bb10aeac286e079882870260070f0aa829bc0a4b02a32061f003b60d41db95439042b390bf742830b0402614481519420a05460c8281b94d32b0499801fd1fb0ac9500a8d81f34071841dee07ae82b63182ba90ae9428660a191cb42868eb87439041c330abe82a29064ac2a6562cdb97439072e3b4ec10acc098a1d34cac1007d47cc7e01f2f070f01de906e8c8c42b202c2a310abe01fff0b0f4a902b6e0adc02b6a567299bc70add84bc1b7d0085321056ec2af10097522058e81fe500d8755041fb80a8f82a2207eb828aa0a3e029a80649439c3a14ca102c106e8614f50ac107da88e83b43b03b801f2070d89e41b7a075942931975b43b041dfa5ad065958882a2e16d070a029fe0709c1d24b97d42b048dc01ed0ad859956fc1f266b95fe075f01d7a075d01c266205ff007a47ac7b81f250abb81ff50b0cc1c32076fc9e82b640ad809a8282307dd41e2b0abf82b7a0a28c1d7b1250709422275b8071dd8c801e81ed1e90acf49a41f740abf428a2075d8029d4d0107c8c1c300a0841e290ade02b380a5d42aec07fcc2c310a8842b3a0a8bc1ce3 0x42d344c2d2c07bc01df407ce82d300b0842bab0a9c8019485010648150aa9caa818b2241d3f0ab8420a9f5ec429ed341bb8008f89802d32442d344930a7901eee0affc18ff074f82d2c2f1548d41f640aab028f8077c82a700b38c2aa62caa0193a50aa42ce107da8296a07a802bef643982b07e1c842410a7802ca40a9d83c81d24db9f87b04d274076fc1bf50aaee50f60ac1074e01b6406ac2992e0ac106cd42b78163c6ed94a0402390b4aca063e0ab02a650a7a41d2106ec196a5ca81008d48dc8e8f0b4ac92829bb07cecc0aa8c28ef0b4a480b4842cfa071f81ca507b941de90afd82a67063d9c86102c10a9f09f819300c1de60a98829e6073f81bad07898025d0941008dc8d02d26142d281870a6e01c7b07b882bf3063cc1d2e070e872109042cf60b48d1f159c6a01d231a90c2a6f65b972a0429be06ea4022f2310b48c021cc9410b490021cc54100872110429b207af02bed063b42a74721820b049db6e1cc6410a9e1c86042c10a7ec2a6f07cbc28e3076f42a3b07cd42935079ac2bba0add01dff0b3dc1cf1974b81b043c419300e9061ec1f26068fc19a20a60e2008ac8b089c8948a8aac2b3407cd42cf92ec071dcb981c731e81a62a913e0aff0a882aa70aaa56dc19b40632b80adf82b7c07d8c1ee90ae882b2c071c02b720a0cc282d0b1c42c6d0a9842a3f7c2a650f0)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1075e018bd0ad842b2c0abd81c2aa43b82b0694ee0ac1a54b82b0429e1074e41ca4062b818af53b971a041d7e062cc1fe4719810a05be0afa932d8a81062cc026d26f272381ae106bbc1c6106b8990670b58c1902abb0610620a7c42cb50aa9c40a7942d610600b4e4192e063481aea0aad41d692b842b2c1d710b1902b290abcc1ce712806b8c1d6b0abb4a0aee82bb81b412106ae82bfe074b43be50ee0ac1071ac40aebc1fac069cd0fc2beb7af081f6007b89ed5ecc1da6076a81b24068e41d6e068e8026b27026d0650b4fde064b0c06afc1ae0241d6f073941ae1075a42aeb0759c2af10b5841882ab97c18029ef070fc2ab30612b60b188498021cc4c10a78870aedc6c42bfb0aed41ab70ec071a659360ac107ea41a7043c0afa1eac1cba0b4d42cb10aa8c1ae64276b6123743d82b042ba70fc072c82a66072d02b6100b9521041ebb3130abdc5c1ff9eb3b2fe1ec12af170c6ed74a040264269266782d385c1925141ab806ae42075a01cbe06ae81d620abe82aea0aab1a2af075802d3a6c2cac0a9f81ae10aac986429e80e507bc01cb8072d02af40a6c81fa60afac1867061d80265268101ab72b8742d375819240758c2ae50abec1d3f0b4bc1bf90a80a7c41d2b0a906ef0025cc9414292e5ce817b30afa02bac0a6bc18a3061f4026026231a0b4d945429e607d9970aab828fa 0x41aa7068ac2b312ba32f0a5b4297d0975108054610828196b851a04006438b91f50afcb0672e264b8580a38428a714406bf7297b52c132506a8aa5750ec10bb0acac1def0b0f8297772e067c01fe3069dc1a72070b000612d13c180af0af977d90620645870a29002a5d5010b2d028bb06de029ff07b9d9f01ee90b0b02c3e0b0c8021cc9c1069f5acc7b42b28077b01af90a5d1cac03b2a4411ae069cc008716e0040abc402043750092ba069880282cfe00a0a1cc0282af000b2b1067dc028ac09b00282da100a0aaf002c2c7e00b0b0f4034aac28b700c0b4d403100a18402d00a5c8028f078cc024e0a7e8020d0a18401cc078b0018b0a0f401876700050b4800141e760043260030b48c014a881ce30042a106fe800c2ced0020b3b8027927b27e0730b5bc2d6d07006c0ab9da071b4d0b1882c600a79c29b9081d751732b72bf6aa4f82ea009e09e89f4c0b18429e6073b02c390720b5b81bc2ae606c06d0a7f03e42afe0b1c5c899071b02c3f061e029b80b0c42c3706bb42d6c06b060bc37202e02e10ab801d2807499aa5bc81a73070b81b2a06dd5c981b24727071de97259281062e818b5009d89ec9e0a0b0fc29e45c1c6a0700b5b01b42ae406a06b0a7e82c3d061d82f018b20b0dc1cea0f70abf02b260b0bc2c350b5d01aea2eb0b5aa1cf60ac1062fed5360ac10aaf01d74) (cond (Nat.blt j 48) 0x41d25f60868100507436b0053d11b100532c0748401580040adb40102ca700a3220a0ac00aa32707c07730a0a72db3c2b6606d8028ec3a1068dce3691f906af41abc0020a50746e20050750a990018c8428250050b7a001c1dc2ab500607600cb845040101d029b40030640a68c00c2801e2a0020ad9402f82f62f907706b06ae9b8ccf402fa2f706007d0792f406a2f806f06838032a554106cc8dcc2b380a2f8032995410a4d4297d0a6b41a2807894ba81ffb33a0689920ca6318041aad4a9ae14e8106aac0214c54101968180bc4191b0777819c2b37070bc5331333067d8ce82b3d07fd4cd81eeb4c2c3e0b1c01869178102b210a2dee5f50ec106aa0aec1ff8067dee7614e810165cbb0bb8185d074601c4bbc199b2f1a9d875a042b3332f067c8cc8f0b1b05d01ff132d0c1c2b0ace47881aa50a2d42b2d070902068c05e01fbb0a19c7a8006b06f54ba946df07258bbc2b32067c4cc4e070a82b3832c00db853047815b01ee532d065b828631e71e81e900ba8bac1c01b1b741acbb4a0abe8506c981ba50a8b01ef46a907bf02c390b1ac40acd938c28baeb8532904021d4d8100b9d0064741b41a8199f4cba8c8c29270a5bc29ed0a5fdcb41df71bc065a819fa0f606bf55a03e0cc4283f1e31e41e500190ba592e62e4501a173de182af6322075d070aca032a5860132a0a2b41fb3 0x400836c283e003301aed0032850660020a00a3e40082b6201724e4cc2270641610020a6068dc00cf009731004018e))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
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
        exists_eq_left, v292, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c3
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
