import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,true)],[(1147,true)],[(3021,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004fc24c84201004f414c84201004ec10c84201004e003fb6c4100700fecb50401403fb2c41003dc03f72c41003d44c003b72c41004b803b6e5c1004b003b6e541003bc0372e4c1001f803aea541001f0032ea4410049003b6e1c10048803b6e1410048003b6e0c10038c0372e141003840372e0c1001c002ea6141001b802ea60c1003d803b6ddc1003d003b6dd41003c803b6dcc1002d40372ddc1002cc0372dd41002c40372dcc10018002ea5dc101e00ba9750400ae00b98700400e400edb670406002ea59c101600ba9650403c02a5d90100d00a976004006100d87620407c0321d88101d00b87640406c02a1d88101907a00987640405c1e00261d88100400ba957040000005f0402ea5541001a402e9d0c10019c02e9d0410019402e5d0c10018c02e5d0410018402e1d0c101f00b87410407402dd914100000003c100876460406002dd51410019402d951410018c02995141001840299504101f009654504074025950c101b009654104064021951410170076541040380261cd8100c0098734040000009f0402dd0d0100e006543304000000af040372c8c100000007c1009872604018019509c10040065425040000004f04019508c100c0094214040280150848100d00732120402c01cc84010090043214040000008f04010840810040032102040000007f0400001bc1 0x407ea608424101f76521090401e00db97680401be0cb97680401bc0ca97680401f00fe87680401ee0eb87680401ec0db87680401ea0cb87680401e80da87680401e60ca87680401e42250e987680401e22230d987680401e02210c987680400c4f80084fc01bc1fd0a987680401ba1fb09876580401f10feb7480401ef0fdb7480401ed0fcb748040141b801d509c10031b20031ac0021e0006b47b8261d9201006ac7b0261d8e01005c426194e010078036dd0e01006f832dd0e0100790261d0e01005a426190e010059c26194a01005f46f8261d86010058c26190601006e8261cc601004fc2618c601006d8261c8601004ec261886010079836908601007903290860100788365086010078032508601006f82a508601006f026108601006e85f82dd08601006e035908601006d831908601006d029908601006c825908601006c031508601006b82d508601006b029508601006a825508601006b42e0c8601006ac260c8601006a4318c86010069c298c860100694258c86010068c314c860100684294c8601005fc254c8601005f4194c8601005ec310c8601005e4290c8601005dc250c8601005d4190c8601005cc150c8601003dc4e0261d8201004d8261c8201005a03108420100598290842010059025084201005881908420100580150842010058c30c842010058428c84201) (cond (Nat.blt j 3) 0x7ad950a4100dd369950a4100dcae5950a4100dc2e1950a4100db85b7dd950a4100db05af9d950a4100da85a75d950a4100da059f1d950a4100d985969d950a4100cebb72cca4100dcfb6e0ca4100cdb72e0ca41004ecb96ea60ca4100db7b6dcca4100cc372dcca4100afeea5cca41004c6ea1cca4100d97b6d8ca4100ae6ea58ca41004aeea18ca41004b7dd94ca41004e3dd90ca41004db9d90ca4100ca049dd950ca4100cdffb6e064100bebb72e0641003ff72a6064100cc7fb6dc64100bd3b72dc64100cb7b6dcc64100be83e5d950c64100ca7fb6c864100c9fb6e0864100bab72e08641003bc9e6ea60864100c87b6dc864100b9372dc8641009ceea5c864100396ea1c8641009beea58864100386ea18864100bd7fb6e024100793fb2e024100adbb72e0241002ef72a6024100bb7fb6dc24100ac3b72dc24100ba7b6e1c24100ab372e1c241005dbfb5d8241002c7f9d9424100ac02bf9d950241002ac8d6ea60c24100ab02add950c24100aeffb6c8241006abfb2c8241009f3b72c824100ad7b6e08241009e372e08241001f489eea60824100abfb6dc8241009cb72dc824100886ea5c8241001ceea1c8241003abe1d08241003a3a1d08241009a372cc8241001aeea0c8241009fffb6c42410098bb72c4241009a81a5d95042410019dd94c4241009dfb6c84241008eb72c84241 0x14a62a5654721b0402a3653721b0402ae643721b0404b227f657321a0404b02aa647321a0404a9536421a0404ac47a546321a0402ec742980b04046f219870a0402e8742830b040472271654720b04026f653720b04027a643720b040278641720b040278631720b040274643710b040265657210a040464546320a04023e473fedb98904023c436edcb98904023bfeda989040239edca9890402373e1feba9890402353bf469edba9890402333bd42cdcba989040465fedb879040428edcb879040461edb954904042eed9654904042c3b3ba9654904042a229fe76549040428227ed76549040437fedb8390403faedcb8390401ffdca9839040431fedb7390403f4edcb7390403a3eba973904042bedb8739040223ed754390403f6dc654390403f41f3f7654390403f21f1e7654390403f01efd7654390403fffedb8290403e2edcb8290401e3edc98290401e5eda98290401e3dca98290403f5fedb7290403b8edcb7290403f1edb9729040365eba97290403ededb87290403b0dcb87290403aeedcb6290401bd33dba9752904033beba94290403e3edb8429040224fed7429040222edc7429040220ed974290401fe331ba974290401fcfe874290401faed874290403b5edb6429040329ba96429040376dcb5429040325ba954290401a7ed7542904037aed65429040378dc65429040376)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x15bc865b74b0405ba65b974a04053fa9b874a04053da9b864a0405b43b3765a84b0405b265a974a0405b065a874a0405ae65a964a0405ac65a864a0405aa65a954a0405a15a8659874a0405265a6659864a0405a4654cb3b0405a2654b83b04037d527a98b73b040525a96b73b040523a95b73b040521a94b73b040578654b73b0404fda94b63b0404fba9b873a0405634f9a9b743a040561a6b743a04053f96b743a04053da5b743a04053b95b743a04053965b743a0404eda9b543a040564654a83b040562654983b040560654973b040537659873a040535649873a040533549873a040363754873b040536654873b040565db7eb2b040563db7e82b040561db9e72b04053fdb6e72b040325c98db2b040520cb7d82b040528654c72b0404ada97b82b0404aba94b82b040522654b82b0404a7a93b82b0402fb4a5a98b72b0402f7a87b72b0404a1a95b72b0402f3a85b72b04047da94b72b0402efa84b72b0404f2654b72b040477a93b72b040475a94b32b0404ec654a82b0404ea654a72b0404e8654982b0404e6654972b0404bd338749872a0404bb649872a0404b9549872a0404b7639872a0404b5539872a0404b3439872a0404b8654872b0404b62b5654732b04043ba94b21b040439a9b721a0404bd659421a0404bb539421a0404be658321a0404bc748321a0404ba728321a040 0x1cae876a0406a5bae876a0406a3d9e876a0406a1b9e876a0406bdcb9d76b0406bbcb8d76b0404edcadb76a0404ebc9db76a0404e9a9db76a0404e7c8db76a0404e5a8db76a0406716afcbd876a04066fcad876a04066dc9d876a04066ba9d876a0404bba9cb76a0404b9a8cb76a040665634a9b876a0406634a6a8b876a0404a876fca5a0404b0edfb75a0404aedceb75a0404acdaeb75a0404aad9eb75a0404a8cadb75a0404a6c9db75a0404a4a9db75a0404a2a9cb75a0404a04745fea98b75b0405fca9b875a0405faa9b865a040662a9fb74a0406a0db5e74b04063edceb74a04063cd9eb74a04063ac6eb74a04063896eb74a04063686eb74a040663c65d84b040661a65d84b04063fc65d74b040226c5dba4a04062ccadb74a04062ac9db74a040628c6db74a040626a6db74a04062496db74a040622c5db74a040620a5db74a0405fe95db74a0405fc85db74a0405fa62965db74a04062765db64a040625a65c84b040623a65c74b04062165ca94a0405f0a9cb74a0405eea6cb74a0405ec96cb74a0405ea86cb74a0405e8a5cb74a0405e695cb74a0405e485cb74a0405e25f165cb74a0405ef65c874a0405ed65cb64a040090f405bb3e7571a98b74b0405b956fa96b74b0405b73e1a86b74b0405b556ba95b74b0405b33bda85b74b0405b15e0a65b74b0405af5be965b74b0405ad) (cond (Nat.blt j 7) 0x42a5502016c181580df8dd93a03afb61c82413316a8a4b963a0401364672650a9651804db3b61cca41cad965a057fcac1aa5bca6d74b05166266a0a5431807b6590a413270a9643807b61c864136300eb8eb0ef03fc3f6e9a0122300fcba4043f29960112a43b5f66e80fdb958043f6e520100fcb940470fc9538043f25520195b873a06552e0ec14206792fa2d8ef2975d2c10074b0dc9543904a859c82a55060194b863a04cefb618ca41c9d865a0406710a9543807b5d0ca41c95d74b0407a3dcbfe8b0405a4dc9fe8b0405a5db9fe8b0405a3cb9fe8b0405a2ca9fe8b04057aed9fb8b04057adc9fb8b040578c9fed8a04057aa9fed8a040578a9fdc8a040570d9feb8a040570c9feb8a040572a9feb8a040769dcbed8b04056eca9ed8b040568dc9eb8b04056ada9eb8b040568ca9eb8b040566a9edc8a040560c9eda8a04053cd9eca8a040560ca9db8b040737dcbfe7b040770edbf87b040733dcbe87b04076cdb9e87b0406e0ba9e87b04072dcb9d87b040766edbf76b040635ecbf76b0406e9edf876a0406e7ecf876a0406e5dcf876a0406e3dbf876a0406e1daf876a0406fddcbe76b040736db9e76b0406aaba9e76b040732db8e76b040529dceb76a040527daeb76a040525caeb76a040523d9eb76a040521d8eb76a0406addce876a0406ab724dbe876a0406a9dae876a0406a7 (cond (Nat.blt j 8) 0x4032a55010ca540806952dcec1a54b72b05cb55f81bc60d3f81812c878454fc3a80fdb968052b401f530026194012832a59601206f52b802a35396a06aa3e73ff05431080403f51c182c00954020432a592010ca9408046dcba92a1bfd6cafdb8a054eca9c32a19601409f0fd19e401ea66330e0fca96804bb89f06cdb8d29002e1c8c13a90fdb8580505e056e5222a23ec2e266d098540804ee6152dcec10953108042550c601431720b04042263a43063c077062449c06ac199acc032e1c410fca938043f2a52010fca958049c1adcdf93e0ae9bbd4b0bb82550c2014b300fcb54043f150e01c54d72b0474744760fdb8680403f2e101dc87209049c43f2196013bedc864290598806ed66d5aeed7210904ccdbc803f23f023d0662680670681710fdba5804ffc9590943902d9ab91d5395285763c27f16270e9dd38bb5b981e0772e06806a95b864a0656e1d2810fc9658051ab25b5d2c1643872b05d00fac8d85a91ec9e563a15cb9db818d81c9967a006432104032a59010bc46d3de3f77243ef4c3f2e56010fca538044da96e1ce81a5b963a05184cf403e43e2608e996858c500a954204a0640690fca548055a0e98df93c150f328ce9ac4b00f84efc8b152375971600fdba4804fb83fb296010feca9804fc82c72a75dac167a7224614b100a9656051b03f2e120126918dc4739bd85 0x42a50c60100fe875051d9ceff9d0c64146e535cac127b3baa5b943a043f6d4e0153b921a043294c601012b448cc943d1ca018ea45b9dea199c3c03d9da04c04d58d4fcd0b51ad6f479018698edcac14267bb77d0cb86580402a58d810a963180692e18e81a4b873a043c98a72e3f9ec1631870b040218c9411b7fe72109042a4c4201621870b043f6e4e013aa93b621a04047e7294ae0e417315be418bb008732504021d09416e90ae3f437a7357731250ec72d3f20ef5aa0b31b3a5b864a04047a0f02f24aa405bc381f853d8384a4600e3083ccc0ae0f252c1fb011e43bcbc52a4f0bf0e0250fc3885b92bdce15bd3d5f813ac2aded82143c4406212c1760d4a401f90e452a061a5b874a04047643c0ec2ee0a800ca654046790f696e5d281a54b83b043294c20176933e1c04711c59929dcc159dee138c39cba42ec7c832994e010e8cafdb9a0448bfa1c82411b316b0fdb65804c8cbaccf5d91d0e60ac1011ac384b8da95eb99a599c56256290651f60a568329946012e43bc659721a05576ee8721090459406f27c01d080c129dac25508201007210504ae032a54601111bc7b8025944814be06c60af99b193fa5642b43606b1739480190c8c101181e8d8f02d8ae01e8f0ca650804ae5965c8281292d8067b43d0b32b50075203042994820142177e63706d675006542104ef14d8c4f4)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100a96500432e996010fedca8043fb726010fedc58043e432a542017432a50e013782b300965020528d1a5ee9fb9eb018c03259101289c9db64a0590edcac1773063c5d643a06192dcac1cafed6a075939cac1cadb86a041f47016c8901cbcdb5ec0aa002ea15c10feba58043fae160122f6a0628db8fe7b05da3276e1a81eb864290403637bd7bf72e77146e7fbeb72109050e419320793f37ec7aa7ae063e9ed0b62312cdbfe76a041e81c88acffb176e0e81c5db84a0610ed8ac1b83e72b059cafeb8a0404ee7791200ef07507337e602f4cf9e84914d883cc32a54e01cafdb6a0524685a07b5a5b643a0403374ea7752ab06f37a0b933a77d063f1c91d9419296263a47af1df95a910b887a5296d90c11a8e981f8abded57b8884394c853b72b0426150e015f87f77bb6e00f83aa2cc0ec0ca8538042f403337714e62a713c7207e16a006b3760b5336779a64b72b0418f700fdba4050a03f6a120173e33b0f506f13b0ca643804877d0ca9548056b42b118432950e012a55f01f77ef0bb0b66b80f0854b72b0426148601a85d72b0432a15201012ecca1cd818f87dbd5ed99d4ffc3b50ccee5dd1ec97a43c81847c83f6e12010b0843b72b0432a10e01012ddd89e732063d1b71c910ac4b4cbc3a539c6b03f4b42f3b569ef1dc1db9eb818c4bc39c1901845810d41a45a86d18df2a75d2c1 0x439938d3a59bcda1384ae8e3f276d96810e40af0e71200b4b85e72b040061ec18af06285ac13f88a032550e01ca9d75b04ce41ddce13800060e13f59bdfe019bc061e1ed418f00fca76807729c82414e91f32f07356b74e1101920639453dc2062a818a66ab4e322317e14033b7e17b2063b5000653230418344bf0feb6580418fd636664066b1dc05ca9d65b052d4cf05ec325486012ad434c9db85a0418680b76a50ae00182f066a1db19802d07f06d002a551010a952180499dbf9a886cd12a90a94308041860cad865a0713654e81fd863290501f20ec0feb948076579cac10629c0066a01878060d8183417b427106af2975cec11ab01fd1f9019a60ed0ee3f97b67a1062f15e5e0603bd4e14677019a4061b818227fe061805e47c939c035cc9411e8307805b4690bdc03f295011b723c1ad0b2ca9d73b0402a54c01db8f76b043f1486017f400fdb8505fa52f80314c9014b7386d19bc5e317619281173d8fe76a043fae56010bc061e4901fa14fddd418b0503892d5fcb1761d28100ed87105ed819780bf439060c92e5ea0791fd018603af3eb56b40d1a10a61eecafed9a072bfae6810a9653805efc2955982dae539cac1d94e72b0436e50e01c5d943a0499dfed2c002a54c810a953180432e94e014eda5b964a0529807ba5317aa065b02cd0b418264ad7674a7060d1b0b43bf3a3) (cond (Nat.blt j 12) 0x51d84907c44b00467063c07a83150c6010964318042610c6015e4125ba64329043258c601eb8432904329906010fb124864b21b0432a1920101fb55c5bbd9f46f88a51fd5854fd3959a5e9dcd484671a61a0659731a053a1965d0e81731820b05d0e086c11bc001822064f57e818ef1c25c842015bb11f9c38598c38c3fae9a0100a9655050fc8846a4063822c5360a965080405e6063cdbd018e94dca94d02dc2e0472c37d33b3391251f923c2a5eb8721905fa4db9c9c6ca952e0ac12750e814cb405e30b5063990727531063c1bc402e1c8411ba0feb82804da819241ae23336016b2371202721aafe8721904390ca407f5064c01878679101a20063b018be095410805bb15b8991e009543205e3760b47234fd00dec187553c066d4700a965404d9019a16351b3b87210904182556a0985418043255060100c965404dc01842f9dbdac46c90c51c46d1ff06d55a46cc0061bd4d8021cc8410f323623b2a85715656e36a9008721307e1c8424116a0628119caf9ec5ac4db63a07fa084241b63e82b0405af7e5064816f428828c3fb712010609c19e91300640619c19e067866852c7f340d7a4283b08bc8d07b1b2a123f0730746ea0cba54804b886569527525061d296e18e811e8fe8632904beae7a196810cb95480400757760c43108071361ce81581a990f112200d91eec2bc19b777b (cond (Nat.blt j 13) 0x432e98e0116c0b100a9630053f41a3d72363722cc5db94a04329d0e0165a743a04c8cc639821a0452960b73108071b65ce81739821a040064f029d4c60106a753982b071b65d681012e019381464602819ce315420a0404b666b064dbf60842410ba00d84250714f60ac1ca7d82b0403a10941ba4e82b050e003194d8163a721a06e97a12c100a420205b0c63108044b94c6882c10018af007621104329886014b21f11e62b2651980b05966086812eb0ca5108042a54f6e9ba0ac1a5b721a044ec04a8060c85a14063a5122326e4e4067f858c252c7346705ec06d1eb4ac0018be4e3060c5b84192a007432105cc870c1ad2a87a478c1947a81995936e0842417e506706622201381af8cbdaa9b83a1d0ca41539721a04af41893f0ac6db95a0403ed4bc1fa4a80feb8680419706bd060a5ab4025d4c81008743504021d4d415220097430071b61d6810c65318046d83f96bd1f5aa5e011c84062e50ad1e07888a58c11d0ebc78c18b76a01fe5bc13300db72505ef5bfc77f54bd521063a05063e891f312c00ca864044d04b10061c4d5b8011d48981a375a306f6fb4d8b51c4eb19f47ec54ff063e08e9c9c337812a7bb47d1f11f813312beb8632904186f061e56d97b87c402343062e05b5eb87209047bd7b006ffeb8732904182612e011ac19a4063c88d1c847ac35b1061a832590e01123 0x1d872109044ccbe818e07e4063a91ad1d4513c0feca680538803299581081a2b06398adc3e818e43e7562065f4f944841b01cd580a27f6700019726e9063fc1a3a2f700d7425041860ca9e87b048c1c86602c1065ac025d09410095427055a1486602c11b53390ca5218050ac6a07990bee53a0ac1a5b972a072e7e1ec13ba241a18b41972014c03cc19f3063d01a2f6ec66e0a972e6f23b1322065ec1a237387b2746bc6959c1c1c78840ddb9db10f49a0cd061a426a42b066cc36e596012703b82680018f2068b4bb89905f44067d4998c9803ae06880db0da0cc50e9dacbb498f2b6e56810ca54180406b817f66a32366e52a1a91aa3ab732067f5ca019f7067c4636936732e0cb9658050d80361c9417663222feed821090465b11e5ae1ce810658c8a8c6a000ff003a1c941067c419eb760263fe87329047f04869ae1d281064956b29ae1ce81064f819a41cab59eff9cc42410b50a643180488f65b9cec1643982b0717659281009e0314c42010a63108058ed32f8c5d963a04bd801e20ca6318058e19c09cc06a3175376067a018ee73342222d2f91f433456d7311a73ec0018e0064ada8818b8067cdac0b981a2d0cba7680402e9d4c1068f8dcc4f419e56b46f07f852e4f85ee5747300feb968041936064c819743feca9d87b0419b74a347706b0a9721805ddc025cc841dca932905e))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x419ea228068b14f1acc1aac06aa8a7653be7632b3fe7432904de89fd1ad3f419bb0dac019fb2211ff0611fb00db95004eacd98e8cda819e43a66a90019bd7342b75e21fb2202212226ee2b86a83693a50019bc73357e5a506db819489889c19c8a03fb70e0133500ca9520498c3fb256012caccac9a99aa96f98b01a330678c19f52212fd068954d48895f9ab01aa5db721090419e022600feb75059c09a19b9ce8aa819b120d8c8a56b88a327ad928146263500feb65048e402e188c1239066989cb17610e81fe62109045d84e62b0402642232252260019af72406d841922060901b27061c01b3306a941ae40699c19202382e2329068d45cc1872064bb2bfb628137706ac92912983fb5da0130bc56c99c97e1306bb01a27066dc19f92b92311722bb332ba72109054a15e418634dc00db72304036e98810aa4f80feda680510c65108076a7a1ec11f563e6a60f80a9653a72b061d0c824106785464c8281c5da93a058c005674a247c0fe06afcbc4580036a54811bbfeb7219041a24067f03fb65601433060930f658a810c54308041862436210a04013f06cb418ee7f006bcc183c06bfc1a33063b16819817999e01aba067d419a50679c7fc5801832db9f87b0588c1e87a250ee0ac10019781e21e30fedc88043fb71a011e21600648c1a3e1fe068884fc4bd4fc489013a67b13b2a4 0x1061b01f4183a061a81bb206de41bbb06acd1cc884f901ae706b952d58b1085098ef899d573c062f018ae1f406ab41a6d065d88b483226fe6f81fb38990bacbf0506aec99436e552013be95b862a048b761b9cac1001bb72fed96e72b047d02a5886016f406984ed47bc18f82f52f80018f10b446c06af8798fac6e879c18b94f84bc3ef1e823e63b972a0538c2e860e21c0066a5789ddc1bb20a906aa89a82ac9b07a81981948063bdead1a89068d01abe06af17e772a0ca412c3d81b340601e33e81b7062d93d43e49067ec2cc606a8c1a6b0698c7902c42d1ed99a99a0025cc9410ac3eb54a973a042cc8e47a02f12fc2d5cc313658e810b5963b82b042f000668d6f1dc4032a6141dca8429057c43bc1b2d00a97460419f34b1dca82190518018ad06ad003fae14106ac418a006390187a40b06cfc32e992012a82f5643b82b04aa6976d92813c3fb69601067ec1d52b552a5ca8172f0a2729810a041a6b074feb8109070f698a81a62b81b04076206cdc326992e0ac107c23306991aac0067a56ac1a6107b0ac07c53a972a043dd78f297612c12ed2af6f80019e673d4a00054321041a670688419ef0771ac561c5db64a041dd8fc1ab02365bf389e08b4ec4add92a5ca81a6b974a047f819e6434222c6db94a0488c1a40067810a96a41b722ba2b96ad066897958cc1a3a067b819ec) (cond (Nat.blt j 17) 0x4ec59c8ff06c419e0063881870063c818a2732065e819286ee066d026bc1f6207e018323b30e51f7062987d4de40066fc186f1bd380150c401539741a047d5d06082c10097432054e5042812b5760001a6666b063ac6a9ad47bc7c5d0e082c13ab1e31ef5e1c5da94a047b018b56770bd519430a04076906ff41bfa06b981abc7a91fc0c541080418e6062901876061c07c56c4e9cab8ba819b406de0ac018381f06667261ad3f0063f14dc842813771eb0c653080458400e72a82a92287c1bb058e9d4f821fc3ad06b8818fb0638d5b88d405732272a754bc81a6d062802c4186e061f8aa1cc88cd5dd3a4206388bac8d15b48f8298bd007b3572069b01be52a72a6061fc2c0186d232066a4bd01bee3e126a061f489942f17315764e80628c4cc2c41aac0073207041bad3a406ce58a01aa3069ff2535cec1068d11143fa19601081b250a23c28dbb8ba0832c0ac1c0069a01be1061ec2b0186922e066955a0842a1f8238feb730905195da894ed57f28b1bd3007ad56c0699818790aa22006fa0cbc8a09c41bbf2a12a00619c8b019a32ee061ddcad5c1388187d12d0ab00fed8404bdcca0039cc941d85e72b0713614e812158b136dce811f123100eb73305d8e56a1ca814e5ca8db7b0713618e81379863a72b04006ef41d0187c6be63c22b069ac8b0ae003f73a34f46e107301e801a39 (cond (Nat.blt j 18) 0x5ab41a78001a7513d327166325241f81e81aab1643260658001d90c417e54b842e4a06a395d864a052b84e504720d65b9a9db86a0418a9001b695c306ecda904e44141e81aa71603215212f34f9062a129038d1815d418bc001b6858036e588106ec5a89a904dc036e548100fedc4041d81aa32fd2fe0709418bedc9642904fd8bc09cd3f0bb9eec3254c601062891f9bd10e969f61d0ca41011dc8b88ac02590d015ae06fac187f069c0cb108c8180068c05ec1ab543b064c803b66141d9eb86a0462e1b864329048a4ffc5e8258c4201c5d863a0618ec86c103b6190a4147f069a41a737b07e83eb001aa47f9067dc1b7a06ee418a706cf019f532d3b73fe1e87ab4333e86a967300a8743041be00688819fe067e83d82bc18a853d4f500db960043fb65a01541aab5fdc5d974a0468018f118e999b43dc3e03eb1b6a5681707c1df879dca365facac1cb821090419a8feb2109051018f9a801bb8067d019ee061f9e9196610e81223ed843290578c487431090488c014c4081064b83c1bf8e90067b067a418791ff0f206cb819e74e806ecc19ef063ecef04064b5bf43f8e8c0250c4810ee0ca9318043c5c840069cd9e018761fc0ef06ec019ec1b7063a04653982b046c01aae37e0eb5be519820a043b83a4197a0eb6fe0ef01afc197d1fa2c7e256dcc681060d0dee9b6e56810e6001a6d 0x419234261e52e50609c79879c1b2406cd87b7b658ca4106180fa8006bf01a7f061cc1a86942fc1aec46b069cc4a0706f997f1eac1c4da069cd982ecd9c19a12604c36590e01071b5b901e0500cba62057c12ec6f019214bd4b93b01bd06af0788fe478d9260868106bfc790cf94e9906811e746d001a7a06bdc1a7e06ab0186c061b819e60db721804036e9d0100ba723047b01c2906b90aa802ea08c123700b732505e85e8d18419c2c4e9840dafdecc7c089c2063e5bb47b00069d019818f206098fec7cc7f07e06d07f47d48a47dc7d800619cce4fd837f90018666ec1b7338001a71066f5df41abe2a4063063d418f35e41e85a85b01e91c53a212d1250608cfe1cac7898edc8681316420a07176d8e811bb00196f1b77f51b82680170ac7f006ae45c81b7333306dec5ac1a41a3859506f95ae1ad8443800b9723041a635e81e3cbfed8a0528d0ac7852fc18ee470001ae6067d4fd824742006a706ddc195106f85ac9ad059d24c2a0cbc1c70096420804299082013f46a86ac4273210fa9658054b0bf9fad3c818bd4af32695b843a0729b612c1068001abf067b81964342890905a0cac5a8ca41f9ce019088c193006ea4a0da06dec1a3852900db862041bfb6af06a801a7a42a7e71314386a76ef432431433004fcb0a006ab4ca033d2948e41aab95d863a056f1ffc18ad42f33a7e5))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x42b04843f479c372363e06d981c7b4ec06c817002ac48018643a81bf0756bd66d2fd002744002a43f818621bd0bb07300da96205ae99b14c8006af029c788e8c2b8316500edb81041aaf5a2071d51f1cf4006ae818ae0ac070e48b81c6c3a31e23a10a50fa0f61e03a2088d4f724071d0193e064f13cc1ab062d5f90b422b43d06e508c418603eb161241af7069a1ee8187a1fa22723a229002903e4e8840c1b3c00a64340538c1b19001ae906adc1abd062ac02a58c810a8070d48a88ac1c6837f1be37d0a10f60f206c8c6f0df802a5908107291bec2bc4e81a2157cdca8729041922063064e189c8ac4ec3072b41af176e0a9743805eccde47ccde08cdfd4180006298193443972a0a9741804ddd0e85b5691680216506cc9a905b9ea46d8bd4fbcae4006cb49e819b2271272068d89acae03947b91ccaac2a50420100b964504ad5a9e52dcc681065ec0062801af972e06bac1b61227091b475731f1063e80066b41af86ed6280668ffae1ca41116ec1f4700eb72505bdc2ac1ae2060bc1e803150d012a31f547a01b28006a981b29066a01e01af372806b94d84182c09a3b71ee5f91e54e21e64781f2001aea23d12006ce96d851bfadc82412e83ee1f006190006c801ae836c1ab36a06e0e30bf06bc08ec6a41873066949911bdebc1a7762012c0fe14187fd9eba6a0578765ba0ac133c 0x43fb196010fec85805590706cdfadcc424106dd4c8cc8bb21cca4156b5750dc8748059f773fae2810fdca98040feb832904b6e76356310dca6580437190601dcaeb8b0418e106bfc1ab5001a2406f9ded1ecaa72d96815c06b30eb3e816006db418a433c641be91d9f4196e081bad33d061d1ab4df819ee4ef00f99806fa01939194dd9f1d8418fd06f803a84fc18a32253e73e83667657ef4af00b8733052bc18a8b8732090419ebfeb732905be5bd59947ec4e43259060162c285f419f30018ee063b1306f8c19341eb064b0888192e06eec1be10e513a061f81b672203e13e33612c1a6606489784dbc1bab7e2070d41c33067895bc02a594815381a27a17e93bf0628c8f54e6992e0ec162f66b26f2f9cadb65a048cd1dc5e0036e9481732980b046898bb17699281c4da63a044c018b1416320a04ca63b82b041a7701a8c1af206b812c41970065901cbd4b07727b87ba736072a803260cc1069ac19bb067851fc1ae700cb8370418a4061b8186c009751204025d04811e20ca94180545cc8281519420a041aa10609403b11f03af0b312812406cd47b8ec09201a727e6064b0021c80c106aac30800e04a772c072cc006b94187d0b70679c1b320638dc9d9881b6a071fc1933713c02f41b24066f440c9540805ca8fa802594c81061a42d1c2be2304b500c814e8ef5cc0009f3aa1e93a8) (cond (Nat.blt j 22) 0x1001cab06a881c651418300a1065a81b6e073c41ca15019242727e2070941da406da81c2d069809c5bf4800ecb730403b6dc416396f794db73a04630190199c988280070a41a7e071f5be5006480edc18ee063c13c81f4196606da81ced26e00a732504192b06cedef41c20075fc1b65071801cf67e50669c49c1a696f447900b721305b9403ae1d4173606cfdb6346a60dc95480490768c606194ca72a065729ca8100dc94004365486016dbf406a00dca948041b8189a8418cd6836a1960161bb18d800c9410804365042012965df06a01c801a6f070c81c6e069f41cea06fe818e1068fc1d6206ff81b81a2b6706ea06594196b064dc1b3b072f8ea4e91788ea8025504810d9541805ecd03a9dc9e76b043725060194cb83a0419c19740f4068d9be5acc1f8a201c3506ed52f802dc80c1075e1195706bad26f0da8eb7b065329ce8132536a0e8136a0f2cac10dca8580406f437d068bdd803fb616016ab0feda98041801cbc068c41d3406fc002e0c8c1068921532cec17e3069b4010c4081068f81c21072dde99ae4192606ca81cad381c615c185b85b959a4371506010fed9480653698e811555f72badec106cd15329ce81068aee9cc424106dfc0068dc1bfa074c69932cec10da64180418f1872b20b041ae406ad252a1ce81a63cb2b0547c0072b01a21074901be06ac073a41caa779 (cond (Nat.blt j 23) 0x50c1484182d4c183e0b577176f0dca938043b90b53801da406ac41de4071e81863341d13c41c36113cc1cf22f793a862a07ae188641001c2400cb7540432d50e01060a41aae06491532dca810738837150e0100dc6540773fad681dcfe76a06d539cac153a001de877c4f40608067621c8242ac18310a87640e2116993f436950e01daeb85a0404e43c1cb994a862a0400778c1c2973d0edca980400000fc100dca920428c1d3c060ac2f5fb8372a46010b973d378065a01938070bc36990e016ec0c8daeb86a04182c001bf0070a9fd8032dd901075d81bfb1333b15ae5ac0658832d94e010dc6538041a6edcfeb6a04006fc5cd41d7206fddfe81c3d08193e065816a01bf95aa7e91350c2c004b52b5072f02bc2ac37219601ec8642907b218864106fd4ad800b4071801a716b67f5070e01db7730066ac1ab5072d01c78071d81b7d0670658c19373ee064953ed8061941863512c618edcac1281842c8032a58c172a0fa9548050c436a5520106606bfd8f2a7f9da812174fe0feda4806572d8a81a4d863a05886dc2c122206fe4073c7eb070b81dad06aac1caa06dcd2f9d064b4a4a7062ec1c6e3818390aa726066841c363e4063ed3c41a676b00699419a700edca5041976da9e76b052e4032a508100da9420418b506c42248f8dc0fdc9480773faea81eb8f76b0428367ae16814b84b5 0x52fc1b2730716c760edaf76b043b6a16010d290206abd89819a157c17301fcdedd5ed8c4e2b8001d3a065ec1ba10647f47ae060f0c195e01a29369066a62db1b041c2201d061f81e324b94a36bf077d18f51f41cf206c8c1e34073a83f02fb72b9dac127b6990a4136e574576620341d3636594ca62a07b698864101fcc1e3f56b062a03b6996016f2769968107700da8500437250e015f906dd91074a552a1ca812ab624061fc1c7c1c1e83f05074e01d2e33d06dfe53218a817a70fdc858042dc6d9f89db1e93d862a040068ac1afb3ab5353297bc12006a54ca72a040068a41b6f06be4ea44d83b7216010edc93805e806325fb7210905ed7b6bedec10ed5438055369ca81001872071bc1d2b33093c862a041b71010f3ee1c864106dac1c27070944a7b6bee2c112b01ef01e28077d9a8d18de99253406181e881da4061cc36550e0100d9654041db6061bc1cb40054326057dd7f91073bc19048839419819418337a10e806338036995010677819e75e2060e002dc85410dca5380402dc40c106f803061c0c0b27ab0bd1d4ea1ca8143c073f8c8c72000678832e19201643871b0589fae1c42414381f0073e8bfc3fb64e0193da62a0698b2c6c1001df87ac0729845f15ea077999cd0cd490183059dc976190bb77600cb87505c9425606c196a42801ea81ca40095434057b979c1de3670))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1074ec1b6a7a30ed5c1bb0075cc1a2206df8193e06581e07ad01daf071e03b72920100ca94005dcc3b7252015bd4fc066ed4a00074dd306eb01dab077dda676073df71c84241066ac19fd06de46b0197d077f8032e5c41064c81d3907ab81c7206d901b66079d41e771a90f6069c9eac1aa006fe06e43ea592010da9648053813c97b81a747336fb527068d83d4576f5f60c037290810f97621244c7073d03f000759c1da5a4cb83a0475a619d803e83dc1cf20f92fb00b06e901d65074bc1b601dcc693218e81dc8e76b040201ba1075881da000b6325043ce932d8e811260fdca4807727f9ec1dcfeb9a057aae579cac100182b079dc1d2506cd01b3606ce01e655a36f24b04b20789dfd49219918d56b01ce5067a96ac2c4182f7bd7a1a9cb85a04032e1501a9db85a072b6e168153f0a50b216d066a02cdddc1be473d0759c4d97902b82ac3cee1b9cac10a8073882983a9532d8a81001de006ae41ab7172001e3d6ea4aa077ac18ba7ed66107b073f41b2e0681432dc860109ed8c06ad45c00067d81cbb078a01cad5f157f067d18f9983ee1c824106ffd1881bf9071a41c67061885acf16e064001912901e396e64a67e55370779c18b67e96644e0073e42062e819be06ae929c1848c8e12e1807fe0634a3078e1b95295f914d95d818a20779818b5073e01b297727e8077e818b3064663 0x106656d061f40075f01bab0c7c1f91707bd41e01bf1077c01cb9076d01a6327b0689c19ff94cb73a055ac1914fc007bb15075e81ef307606fbc1dee072dc1ba906eac1eba07af04b01ab713b5390676b306852706aedd895b81a7d069c480f6528068fd8d441617aa16c1754e05eb06c95cb72a045d41cddd41d2e3f9da8163b001ee9075dc1cc1bec077ac1eb712913852473f069b85525068f01a3e660069e81eb96b006ae0191ddd2076b419a9321ce81309d45c179c1caf7fcdc8eb7b044f84ce18f2cac1001ee507acc1bc4944d1481cec1a6a069d81eb500a96440402a550016aa06ac837295201064fc6fc1d7007ba41be5077901cad56406ab54bcb063f01da6068dc1cbb341c2d66e525952b80b05c86e02c17fc7f626d63cb72a06972dca81a4cb73a0693718e810da5208043fb2920112fdaec65a05ed40075981ebf06206eec1dba0728c1ea61018364f372e53a068f421ba06a8de994959903001ea50c18354f272d068f01d6507af81841bba076e41ca25390789c1aa07a332e4fa95b872a04007ad5f06ee01d7b0758c1a2a06e981966065a01e25077f41981e23075e41db706dc86e5a8819aa0748ce6b8066e0d0f57ab06ab01c240edc658040372d8410db865804600ca9440561b27270ea954805dc82069840075cc1db10ff413127073ff21b5cac1001ead141aa4) (cond (Nat.blt j 27) 0x107c941dbf0b7068881efb06bd91981ea7065e0f0f0070c01df3078bdfd5bbd9801801c681b5061e41875073c83b6a52011fd37d6f6061f03b6a0e010e47ef0739819740ec965805be4187406bc4284b2800b31419fe067f0b788ac1af23a007adc1db706f99ffc1c81f30070b01e2b073d01ded07abc1d2000cb87005ce018be00db860041c6e0600eda538056a019c1ec1c56a95a50e9fc84001ef36889c1aee43e079fc19701c3a0df01eb306e076cc1f2c0af070a01e27073c01de9069e99f04561567568073f81cfc070f1fc41827071b14dc3f6952010652b1a5db72a0419d0dc1e018af001ef05c8901aeb43b079f0196d103941ac2b01c25077a01db0069dc1aa70b553a77856006da54f418b4062c018f8062805841e489c186a94ca63a0548c1ae02311bca63db2b041ca10142210a9070881de5076b41a7407bb403b7290106bac0372a4c128187b241aa21b32340c1cf81ee0f5fb8732904006bc0706a806c50076a41bb81fd0b307ba41ae4434079d419665390bf00edc94043b6506010a3070a94c46fc1d6706ff01dbf06ef91b81a6e06fb802a1c8c10758bfb69ca411e394da73a04006ba8a1f706b885a0807b8c36a59601061c81da206edc3b71da0107be81f41bf6077d41cbe076e41bb8468069a0f985e81c2e0e300fb8750438dde803729c410ed9548046b65769ca81 (cond (Nat.blt j 28) 0x58c5eec1afc065b4c203b6596017677fc12901e076e41b686d10edca6804bdc19bd0edca5804032e9481076f94a49c81b39074f41ea206984be41a7d32773d07ae0183c075a41d67063b9e812dc1eae07aa8fb0f00dc8730494a862b4b106bd9ae98c4294c420195c873a041b2e43fb5c8241c96d72b0436e896b874a05eb95901af3001da1534073f8cb8bf1ebe592dcac10019ea066d01a3406aa81cfc0cb9638042994c601639721a053b92cc02c1db126506cb01d3014bb0be9cc0182f4bc074e818e1067e81e7dfed8729052e9c919a4db419e5068bd4a01cf7531065310804196b319420a041a7500a1c1b3426106ca01d2c068c01e2906e983c01d7b0629c1979065d54a82b03b725601067841932062a18901de062576a11c801826ca9db7b041b7a072912d8fc89ba5cae02c14ad003076a4197e062e418a7070d14d43b6a560153a06b8dbf81afb073b43bc1d351320040668000c19790098540040075a818ea0e00719c1c39077f01fc5f01ac8e18481da0101da406aed5cd5b9eb07b0197f1fc063a08d89b43bdcc6c82c1226072daa1f6cac1002f4f068a01de106fd81a01848d41f01c36077dc1e3506aa0b56f1c5c82a018e5062b41b01ddea429003721c4106cf4afc1ae37f4721b10b044841a7e061fc1ceeed8fb7b059ec2c43b619601863db1b040063841888bc506c909 0x5abc1df7077fc1cba6ad062cd1a800a70a406cad9f81b27079a19e11f81cb906dadab818b2077f91a5ab0006ec02981ac1b1d008721505e9c0361c8c100c8723057ec02e1c441064d41b9cd25721d28107ac9ff1a0794b9064b15640077a0280e0602b706a981e7f07c941df10db75380419ea43cb72a055f95fc1d83b710e01068d419a4c4db72a041e2907a841ae61018419e5078f41afc54db72a057cc68bb7e1d681001de200db762041b76075e8d90197d07886936dca8108192a7e577967806bf4076d0b806f06de10ea5ca810eda4380400734caa81b71075d41a79073941ce30779819be57306b068ac18f24e1201d7f06499f073bc1cad76a5a20e9972b81b041e7f08f4365c1ac0079e1ae802950c812419310dca4380529e93258a81962b81b040072f01cbe066ec3b819750788ca8c206ba81979178381829001ac1a0a881b77072ec1cbd066d818c18ea079a95e87073856f05dc1d7b079f018281783419c18ec762061a03b728e013e8f258a81066c82950c20106ce92821cac42c1962db1b041d38001941889f01b71072d41cb7066c1d065b01df2063901b630759c1eec06b941aeb079c81e2646d16aa5c964a042a090608418610ed943805cea5369ca810638c5a1e00185e27806cfc1a6707791407919d101bbd127076c818e2066a958402950d017b9067e01afe4ae)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x1a5cb64a05ea0306280024ea81f6d071f86d018ef11af41ba87e306fc01bec56007f897b18076e01ca464187f0619c3f7296010b9a5c743a04ec82c80079f0606fa41ded07ed41aa1069ac1aeb07ee5dd97a42e4032e5901264077d81ab4078ecdb10d01c3c07dac6b818eb06c881b26071e81db4072801ef5061edea42e8406fb03f729a01068929b1d0e810b756a5a500389c85095b997801b2f0ba0bb001e772fb0a407206c9819418e5081a7c06cf1dc41ef163c0038c38028cbe81901f602c1d6f07106ba41ee2285068ec1976060c41e7e06fbdf952f41b690bb00c965005b8c5901b2cc64d72b041e6e00c964605bc5b9c1e37073d1b9418eb6e4002fc1e2c181fcbd81801f3c1c1c6f063801bbd077841b4eac1ae507af9ed9ac018bc7320076531041bea079b56fc306d9252e1ca816b1019634569cad875a041ee872447f002e81be4068bcbc41bb85286c1f3b07a07cdffb5c864100dc723041cf8062e41981abe07adc03b728810ef07c07d232135cac11019697fb07a9c399062e441ee107eb0021d0dc10a3008643304182f001eb206efded41f28301d297210e81a5cb84a05c840077a02b42c0037261410edc8680418a50a60ea9658043faa56010689003fb29010799a1931cac1078841cbe6af062de572d9281002942a01b28079a42901e790b8081a203a40798c1a2c 0x4c8818a7105b460668819a00c1e390619c3dc1dab0759dbd818a61a10ba53f07ce02693bd3b94e0012a0a0fc1f3b067070a81895f89fc1b302790e30679d588a0be2c00610663c1ca708fec5ad9e99bc7063e818a4201a6e004941d7e078e819bb066dd9b8372a560133b00498490283b078e9e67100fe985043fa596011df941849e4a075d01a392fb062801ca2079dd8901a6f070915e01b2a7fb1663f6070a0187f081e321320758018b768e3c19af0b40048c283807cd01809e09075cc1a365386c1b29669063d018ee063d8372596015360feda38053901968a3d962a041a310b906fc94e02ea58b2c6c1077cc00fc0a0cdb273101d6e068ccbd4187a071f01e715fe06ff9657296d874a043a419f60fd9658059894c018e3001e68601bfb4d5bdff419ae3425fb3f5079b81876063f83a5ef01f26001e670fa5dff01e280639cc061d92066b5badd5fb7f106ff81f6dedc8729044ec1bf956d06bfc3941e4187419ee99901f2a07c8018ac3c6d03f728e010fdc958069721d2811c19a10af074e02b94ba58adc6c1003d02829441bf4077e0f809a41afa07bcc18f7dce875a048f08ec1eb4a5d874a052d76ba1d2814fe079e01f6932dca810a2003bc1e6a3077f106689f981bf306fbd58d599dbc1dfd06bd41eee5bd1b74a0063c802e588c1071d830ba061a41bac6f37e70619c1be4) (cond (Nat.blt j 32) 0x55acd881a3832307bb8013f07f068073809067d419f1702078a99b41e7437600287616113e201b6707d801ab907bf018a2075bc1f819c1cbf067c1b2f0067d1706ab0ad818390c1bff075dc183a065f8bc41c375746760d96318055d4cb41a8bd0fb4dd11a4183f06b9000a1d01c6913f13c07c065072f46067b99067c81ce306adc1efa06aa81ddce9cecad01eb666e3f8140372548106857308dc919c183d06b88007ad01ce176f3ea7672f17a4eba6429040064b1db1db40137401dc1801cb807ab58e81c3a0725ae735060c59f9cac1c3e069ec1c3406fd8db01ee9069f41ef32018b55b8126964b82b041a7eeb96429057072b81929edc942904f9198bae0842411f3060f90e60868106b0fda5c943a0400a1a04c04cc1b3907cc81c19072c41adcb8182a070dcd941a7607bb01874175241a7e070cd69caa01bf106cdc182c062b01a7c1c1a53d81926141e613e063e07db81c2952e7b3ec9632907ae58ca410dc9648047b4012c12f141b35060a01b15072b418a8069e02067060981c3306507cb9ca8d841a7207ba01870070bd68c1ca3063893a1fa9ebc1c25004ac286306617006b2a3060941c3200dca52053c0192072833f070b56841e31065f94e803ae1cc1061e16e81e3a5a3076a8499eb01c2200286012912b068441ca9079f98ac1c2b06357f078bca801d7b068f81a60560 (cond (Nat.blt j 33) 0x41ca606eb01fa5070b032e50e0107d997e41aee06b981ae80bb07cd01f3e145cca801920064e81db906391fe8af4182b33a7772620028b91a41a1063070901f6507e9c2f0384be5f07e081d22079981a3306ad479959c19770028b81a31a0781f41ba907e881881c290bb0e02f8081966475117601efa0028b71a217f07f8c1af7741f01ba807e841841c280bf065cc9f41ff3070881f6307ebc1f252f7241bec94cb72a043ea50e010da943804cdc1e25065a8197257c562072d41825a5db84a0419b741fba532d8a8140ca81f6e07c881c210d4ae97619281005ec5e1dc9a06fec1f3c0b306e841f7a3d5c9db01c3f7a20028af17a17706bbd5074641bfa07e9c1efd0b20b72ef06e801f7907ca41abba9cb84a041dff00b842505fa210adc2c1821b70b04c065a54e4b07bb4021909c100862130487654665250698c193f00964210403faddc1536420a05fdc2a54c201d84e72b041bf3a5d843a041f3f001ae5181f28774005b02a41b7207dac1da2771066946005ac5a01941aac0a30a806dc41f6a0fda958046b003f7290106b86a72e1a810659c1f2376f071f81ebf06685db6a72d928100287b16616306aec1b6c07d94506fb028c193726106f981f7307ba4aec1c6a37a00dca9705d995e15e8377906ec5ed9ed767ae128106eb81eef0058c2801c630799c1fea081ee606f8c1f70 0x1001f3900db764040073d90bc01ea7e8001f2a008765104006d8018c007cd0021d9041001f2100ba83304007c8002e60cc10103fc001f2f4bc001efc00b982304030021cc9c100a061a4024021cc8c1001f6d6b1001f3400763110400a3b0cb000c9f81c74066e418afe8731090401b407d9c1bba07ecc3c41cb4073061841c3a40206cf03e01f63001cbd1b31b0072070cc1fe007cd83adeb9ebc3c01bb907ec81ce140dc5f9c5062a82b418e07b306caded41f6e7f71018f27ba7fa00cb86404a95ef032d90e01078fc1d6d7e17ee006b46c03a020629c1b2806f07ccc1c3007ef43b41cbe34db9f901bb607ebc1c367b106fe81f3d7b35aa0aa07c9cba01de60779019ed37d3650ba364006bc1b81f32070bc1fbc0ec072f4c36d7e307dc01bb507eb8306806307c981de50778ded019e8ca9e76b04d8c3881fe9063e801ad1aa06c88395ea03a81cb13bf06c07cc01c2d07ee81cbb28dadf841cad62106ecc1fac47f205063b13064a01c3117b07df81f66a6cb84a05ff2e139cac1060c419aa0e1065c03ebb7210a41001aff1a906807cb01c2907ed83981cb718d9def41ca906ebc1fa8070bc507da80261900107bfcb807e81dbe076f1eb4cf41f37067844801fe30bc5a30be0669c182e77ac94e72b04990a8801a61a30be7a10e3072a8ee01941f29070981fb3072d033647ba07b))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x11f407785088aec1ead0a1c87d42979a54cb2b058a08a48f4047a075841f6506ba81d21064f019bc074e45dc8f48a1bc5bc0007db828b10a906006ba4192a079e81af507dc02b01d62076d81ee207d9828988db88293d44706fd0193e2f30cb6508057e81d65063851cc2a4508adc1cff064e819ba06a074dc5d48ec4d5bbd8919b80079d81d60076d0281b805069ed8841f64079f02a81e780a1b41d3a487bc1eb05600716750c1ab706ad4182b6740988989188d9b400a1c0eb87e01afc67713f1f3160001d3e076c81f9af83079e828b10a5741e74079d81f5b738067c45d05a05a50ac7b80074f41db107d6bd0cb9648057f4b06ebc1e780a2bc28db079c81e7407b0a70c28690a18c265cd819ef1722f71661674291f51ef6741f0001a3e06a98e8ce94e900074e81f3e52600cb642041bac0a3079c418fa7b106a981a3c06a901aaa3a33a23a107fe85b57ec19a55fc069a999b6bb192811e407efc7a85a4023706da8023695d874a04023406dfc02331b3008c86a80231065b00230066dc022f954b82b04022d954b72b040078873b72b040076fed8739040074075b4006deffb610a41001c59f80070065e4006fdc8732904006d23a001b1cb0006b078a0006af873209040068e87320904006643300194190007485a8401f31f2007c83bc0073f9fc001f0062e4007cb002ea1cc1 0x107edc28fc06cf018429f20a38028a80a2881df7243cc1da9077f41de507ca41ae207eb439438c286e0719c1e81ca7072943afb720ca4128b6fc065fcba81fa8075a0f076b1044710bf01d6e07588bf8196906aac1af306bfcbfcc80c8836948601431daeb95a0406f74934a050cfd8c6e02c1064918f4286f4e9542a96a5cb73a041aa6001938639302d46e19941a356af07f00287a0a28028b807eb428f007ebc28f406cd12e01d7f077cc1dbb07bf41e428e807e8c2f42ec2866070fc1c81b28071fc1c7d0e3fed83290432d94a010cb651804032d948100cb95205bc019732be00dc833041f7b074ecbf49ce592e0ec1075f25cee0ac106c902a590601301d320d8be95320ec172423c001d740da541805b9c2950420100a541205b9037290601a4c963a058a8283c4b600a6536041d1ccae02c1a5db73a041a6f00286c076e52901a780a19828a42e37e552f069b828f2c6db73a04b9428352f66254ac54a963a05ad03b69520127d001f750a2e01afc0b007a841931079f419a806706bc084a00759c1dbb07b941ea3069d028b007dac2a58a81ba26e906ef180a5a8e2bb06594bac9858881af4063a471f81437e1069a81a78069f07c403b5950117e36f2251ee0a0a4006bb9623f06bc91f81d650a1d0286e6c2062c07e0881ae07e59fc7e87ec006bb45e98a88adbcc047c0758c1f67) (cond (Nat.blt j 37) 0x107eb4183b1ff0028ef4f907780292907190ac81c7a07f9029ae1291262a72a6070ac1bfd0a59cea0293f06b8d6b81e7207eb0183a400371d0c12b37fd1fc2b27657a0001b73068ec28bd0ef0a5f43a81fee12a077801e3407d801efc07f9048029ac5d6071e01d380a3b490096423041cfb0d40a0c81c2e070a1ee46cc1b2a6a228506cb9932dca814363346a8065f83ac1cf8071b00071d428ba124076f41fe1065077841fe3062f81bfc073ddefdedc1b28dcae87b0470dc643804197b64ca72a069cae06c1001e2c0f8074c028e5071c01db807ef029a40ff0fc0a1b45076f01fbe073c82065e41fa47b20a0ac1ca66247f437e1f4001dbb07ef41c6f076dc1fbb12106ae81b2206af8282a0709837194601183f7196010c1d651d1a41cf12418b621bc000a1a4286d071b01db407ee029a0078a03f838090a09c1c2306fd41bf7f87432905eb4037299014e442f00dc652041c31070fd96a50e810fed658041ab66ea7f0d6eb94a07ae7e1ec1001e200ec0749028b9076b01c2e27c071901fb00a5e03cc3c0292f37206abc1e3e5780a9065b41f787a6068fc9f9fa07981be91e727d73076b001fb9077fc1dab0a2a03c81b3e068982fdbfc19a2061f05cc9dc1daf0a1901d6f4bd06fb8292e06ab81e3d0a807ddde941a3e071f4784192b1e2573273003a829a90a1ac2863074885c9bf80 (cond (Nat.blt j 38) 0x41e3613e336069a57981db406adc4e03c83d83a83f01ef8061942fc1ae506b9c1abf076b9ca47cd1f9add4bc1c39070941b3b07d0a1a4d963a041de75384e3963cb2b041fac004072a40103a800c4b400829be0029a807fec1ff906e881ba00a580293c1419429f41240a1a81ca10bd0a19819e937e076bc4c44c83ac1eed06dd02137077b41e6107db42b01981df107fc42c81d42a360a49028ec0a3981fed06c361069076cc1da7066b8d8c1af006ce01b6436436536706747706800406412407fe8293f0a1a41dae0eb070f42e81ff80a4ec3a84c01b7f123067a029f31210a69c1c7600b8642041ca552206b2e336d077a41e3d07d9c1f2507c8c19b306dd81fed0db964805a8c196a0a82790a60a4061881aeb27106bf49c8fc48809c0a9c28ab001ff50a4e01ff70a4f01b7c0a3981a6413012d0e80e70a688a52032c0779c1e3b07d94390293007fac180037210c1083f1cf019bf32a062e46c0ad01dea076b028f30a284f801bf30a5941e6406ba41e785b407ec81860588776072e9dd419682ad5b01ff2b0013f81de507fa429b31270a3904b84ac1c7f074fc28f4181b70064b85541ae806bd8296c06ff83b590e01070d43b59460136706fb8287c6af64db72a043c4ce81c72066901cfe0048c1d3b0a3c01c7b077841fe50a6bc28360a0d01cb156762f7ff3a906b901cfd770 0x1002101a81ff6004218963db2b0400dc52d0036915a1002401e2f0022439c00c1df30037490e8003601ac18a80030a4bc008296c00207db007819d20630872e806ab01df10025c92ef00370bd8009b3ba00206006cb00144068a8010306aa000c20b5003501bac0034c1c3700313400360ba80103450d000d006b8c014283500660494015712b004583e000c4900085900081dbf0033832594601002141b7b00218bcc00839c008297e002281e3800252e00620a160078e0206e94ce01a6b5e80c1db607cb84e83e01efa06b9c1ae906b843807d47d9ae54c5cac1c3b0709c1b3d069c4abc1a6f077a01db42b00619c1fea0a49dcb87dc7e00149121123066f01db50f80f70a09d4a402071060a3b4292b))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1147 : CC8.value h 1147 = h 4 7 11 := CC8.value_turn h 4 7 11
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
