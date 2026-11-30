import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,true)],[(292,false),(1147,false)],[(292,false)],[(18,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013e00edcb604013c00edcb404013a00edcb104013800edb9504013600edb9304006e00cba9504006c00cba9304006a00cba9104012e00edb8704012c00edb8504006400ba98504006200ba98304012600edb770407802ea5dc101c00ba9750406802ea594101800ba963040440326180100f00a98600403c02a5d801001ac0361d901001a40321d9010019c0321d8010019402e1d8810018c02e1d80100185e00987640407dc0098762040000005f0402ea55c10039403b6d1c10038c03b6d1410038403b6d0c100e00b654104030029950c100a00a654104020025950c10060096541040100219504100000013c10076541040000001f040261cd8100000003c1008762604006b00e432504006900d432504006700c432504006500b432504006300b432104006100a43250407c0250c94101d00843250406c01d0c94101900743210405c0190c941015005432504007000c421304006e00b421504006c00b421304006a00842130400680084211040066007421304006400742110400650053212040063005321004006178010c848100238079b00432100405402d080c1013008420504044021080c100f00742030403401d0804100d00431070403001c8404100a005210504020014840c10060052101040105004210504000000af04000027c10042103040000007f0400001bc1 (cond (Nat.blt j 2) 0x79d084241009b09b75d084241009a89af1d084241009a09a6dd0842410099899e1d0842410021b30030ab0021f0009849881ddd90842410021ef008f88fc6c195084241005d83ae5da01005d036e5da01005c832e5da01005c03ea5da01005b83aa5da01005b036a5da01005a832a5da01006983fa1da01006903f61da01006883b61da01006803f21da01005f83b21da01005f03721da01005e83ae1da01005e036e1da01005d832e1da01005d03aa1da01005c836a1da01005c032a1da01005b85ac3661da01005b05a43261da010030ec0020ed005a05942a61da010059858c261d960100213d0058c580261d9201005844f8261d8e01004f0261d4e01003f426194e01004e0261d0e01004e44d8261d8a01004d0261d4a01003d426194a01004c0261d0a01003c426190a01004bc4b0261d8601004a8261d4601003ac2619460100498261d060100490261cc601003942618c60100480261c86010038426188601006ac368c8601006a4328c86010069c364c860100694324c86010068c2a4c860100684260c8601005fc29cc8601005f425cc8601005ec318c8601005e4298c8601005dc258c8601005d4314c8601005cc2d4c8601005c4294c8601005bc254c8601005b4214c8601005ac1d4c8601005a4194c8601002ec2e0261d8201002d8261d0201002d0261c82010058003fb6d41 0x401adb76532904037bfedb8090401a3edc98090401a4377edb98090401a3fda98090401a1eda980904017fdca980904036ffedb70904036dedb870904036bfedb409040369edb84090401752a1ba98409040365edb740904027dba9740904016dba8740904033fedb7309040277ba973090402fe33bedb43090402fced843090402fafc843090402f8b874309040333edb720904032dfcb410904032bed84109040329fe74109040327ed74109040325b87410904032327613776541090401357653109040320fdc21090402fe321edb21090402fcfcb21090402faecb21090402f8dcb21090402f6fe821090402f4ec821090402f2eb821090402f00ffba821090402eefe721090402ecdc721090402eaeb721090402e8cb721090402e6f8721090402e4e8721090402e2d8721090402e0c8721090402beb8721090402bc0fcc7621090402bac8521090402b8b8521090402b6b7521090402b487521090402b20e576521090402b02b1fe421090402ae2afed421090402ac2adfc421090402aa2abec421090402a82a9dc421090402a62a7fb421090402a42a5eb421090402a22a3db421090402a02a1cb4210904027e27fba4210904027c27db94210904027a27bf842109040278279e842109040276277d842109040274275c842109040272273b842109040270271f74210904026e26f)) (cond (Nat.blt j 4) 0x7fb6e124100ae7b726124100ae92b7b6e6124100ae3b2e6124100adfb6a6124100ad772a6124100acceff2ea612410128ffb6dd24101287b6e5d24100ee72ea5d241011f7b6e1d24100a9faea1d24100a972ea1d241011dfb6e59241008c3b7219241008b91cfb6e19241008b3b2e19241011bffb6d5241011b7b6e5524100e97aea5524100e8f2ea5524100887fb215241007ffb7215241007f518fb6e15241007efb2e15241007e49b4de6ea615241009bffadd5241009b50efb6dd5241009aff2dd5241009a7b2dd52410099f72dd524100997729d52410098f2e9d524100987f65d5241008ffb65d5241008f72e5d5241008ecd8eea5d5241008e7fa1d5241008dfb61d5241008d7f21d5241008cfb21d5241008c7721d5241008bfee1d5241008b7ae1d5241008af6e1d5241008a72e1d52410089c886ea1d524100d88fcfb6d9524100d83b2d9524100cfbb699524100cf37299524100ceb2e99524100ce3b659524100cdbb259524100cd37259524100ccbae59524100cc32e59524100cb8be6ea59524100cb3fa19524100cabf219524100ca3b219524100c9bee19524100c93ae19524100c8b2e19524100c806f6ea19524100bf86ffb5d9524100bf06f6e9d95241006e772a60e4100ea7fb6dca4100e9fb6e1ca4100e97b6e0ca4100e8fb6dcca4100aeeea5cca41006aeea1cca41 (cond (Nat.blt j 5) 0x15e3db8e42b0405e1db7e42b0405bfdb5e42b0403eba98cb2b0404f5ba9c42b0403ee763c42b0403e3a85b72b0403e34efa98b42b0404eda97b42b0403bda87b42b0404e9a96b42b0403b9a86b42b0404e5a95b42b0403b5a85b42b0404e1a93b42b0403b1a83b42b0403b8763b42b040562843b42b04056043b872a0404b7a9b852a0404b5a9b842a0404b3a9b742a0403344b1a9b642a04033283b642a04033053b642a0403a1765a42b0404e1659872a0404bf639872a0404bd539872a04012b639852a040324539642a040375653742b04056142b871a040371653741b04036f653721b040372637521a04053c36b657321a040536537421b80b040534535421b70b040532821b40b040530721b40b04052e521b40b04052c621980b04052a521980b040528529421980b04047b526219870a040524219750a040522219840a040520621870b0404fe521870b0404fc4fd421870b0404fa721840b0404f8621840b0404f6521840b0404f4334621750b040325651740b040328631740b0404ee32e621740b0404ec521740b040322631720b0404e84e9421710b0402fe637520a04032e617320a0404e2521640b0402edfedc9890402ee4e1fedb9890402ecedcb9890402ebfeda9890402e9edca9890402e73f34b9edba9890402e53f1ecba9890402e33efdcba9890404b3fedb8790404b1 0x404b4d86e74b0404b2c86e74b0404b0b86e74b0404adb85e74b040660c65e74b04063eb65e74b04063c65ecb4a0406ebdbec84a0404f7a98dc4b040636a65dc4b0404efc98db4b0404f1a98db4b0404f3a75db4b04062ec65db4b04062ca65db4b04062a965db4b040628865db4b0406264e7765db4b040624c65d84b040622c65d74b04062065dcb4a0401f7c5dba4a0405fc65db84a0405fa65db74a0404b7a98cb4b040462a86cb4b0404b7a75cb4b0404b5875cb4b0405f0a65cb4b0405ee965cb4b0405ec865cb4b0405ea4ab765cb4b0405e8b65c84b040432b86c74b04042fb85c74b0405e2b65c74b0405e0865c74b0405be65cb84a0405bc65cb74a0405a5a97b84b0405a3a96b84b0405a1a95b84b040477a75b84b040475975b84b0405b0a65b84b0405ae965b84b0405ac46d765b84b040575a96b74b0403f4465a86b74b040571a95b74b0405a4a65b74b0405a2865b74b0405a065b874a04057e43f765a84b04057c65a874a04057d57a659874a040171c6dba3a04016fc5dba3a0403e195c643a04053da96b73b04053ba95b73b04042d539a98b43b040537a97b43b040535a96b43b040533a95b43b040427765b43b04052fa9b863a04052da9b753a04052ba9b653a040529a9b843a0403a9a5b643a0403a795a643a04053b659873a0405e7db9e42b0404ffba9e42b040))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x72575d2c1469dc964090403b5d1410a9652804d995e82a548601c95d42b040631dc9fe8b040632db9fe8b0400608fb6ff22c1018bb6e7f22c10189fb67ee2c10189f727ee2c10189727fb62810189ea7fb628101896a7f722810188ea7fae281017f727f6e281017ff6a7b62c1017f72a7b62c1017e9fb76e7b22c1017e76a7b22c1017cf727ae2c1017d76a7ae2c1017cea7b72281017af67b2e281017af27b6a2810179f67b2a281017af2a76e2c1017a6a772e28101ee7b6fe1ec101edf6e7a1ec101bbeea721ec101bb6ea7edac101ec7b6fddac101c93b7e1da8101b9eea7a1ac101eaf6e79dac101b8eea79dac101e9f6fb21a8101beb73a1da8101be1e8f6fa1da8101bdb2fa1da8101bd36ba1da8101bcaeba1da8101bc32b61da8101bbb2761da8101bb2a761da8101abeea721ac101ab6ea71dac101b9aeb21da8101b92e721da8101b8aa721da8101b81a96a6e1da8101da76fa1968101a86ea7216c1019fea6e1d681019f6a6e19681015bea63f92c101cffb6ff12c101cf7b6fe12c101cefb6fdd2c1013d3a1bdd2c1013cae1bdd2c1014f7663b52c101ccf6e3b12c1014e7663b12c1014f6a63b12c101cb76dfb12c1014cf663ad2c1014ee1d7ad2c1019da197ad2c1019d14d5d97ad2c101c8f6e7a12c101c876dfa12c101bff6e79d2c101bf76e39d2c101bef6db9d2c1 (cond (Nat.blt j 8) 0x10fca96804db05e0b466dcb8749043f6e160100fcb8405ad538721f6d2c1dc8740905bf1fed8e568cfbd8b4b9426148601c85d42b05db83f214e01853b42b0406777756fb062999b99a83f2dd2012a1225cb6d74b0772dc824100954340403f2d9010fcb65805d943f194e01653b72b0403f766c76a3fb00fcba4043f6e9a010fdba58054f14890983c02f8e89cb50e94a1efc3f2dda010feb768051d9e953f01801edfd372a552413002a594010a96508042a59460107d0742c01d9404136b5f112bed8750907b61cca4111bc1b995e58cc1bc1a1db069418e96e50a817832948601018e1090cf296e1ce81730009d108871240fca638043f299601a6b753a048ee996e0ec115899ccdd4e10ac1009b91d3b61d024165ada9ae1d6813a85fe0a652180596610a81003fb28a010feca38043fb2a6010feca58043fb29a014fe3e80b24a20f4364763cad942a051a403b61d414beca9d76b0402a595816953dccc03b651415b97e26329b50ec16f96f118323e4a02b2b658e815ef2c06235d4cad965a04c8765bdd2c15f20188141110fd965804bfb65b9d2c15f1008d91e00361d1410fd9638057998e610a81000372e4c10fdb9680403f2e5010fc9658048ba5ae1d6813bb017cc7472c96d74b0725bb52c10a965380579568cbbdeb1b9329750ec1017b82a590a0177a0fec958043fb25a01 0x14673f50ca92180404b573b060f83841c5c9418f406e06200ca96605573e00fdb84053e53bc187e2210e20ca96180432a58e013c18cdb5b8c025d0c013b60cb943804500b9741069add0e81639742a05fb404ab4f1061d81e5d8c2dd7fc98d1cdba432988601a6b872a069ae10a815f8cb8fe4b0518dab4025c848137e0cb9218065adc86813761230018b800b743205ad003add14101280e696b0f0fa6e0062f4400b8432057f5300db84505cf0f011f42a42a8f339061c5abdee9a961cf50ac1132bfb6281314bd2dc2d02f832994e0101cf5cf93cc032ea04173673053c5f04b476f00db985041c04f51843d83e01d2596d0ec13a67e70ca8538041d4047400fdba404d57f0fda76804032a58815651bf4ad4b2bf6e28172e5345e876743843a77d7440feb43805a85937b0ca865804000a87430418a15ea67ea87db4b0769fad2c10feda880404686b80629c3f6e9e015730fedca8043fb726010fca7680403f2a501603f2a4e016193a253c1b00e347e1a200fdb82043f6e1a0100feb8605b9c47aa2ff95a743a056f329f6d2c1010f1ab03f6e9201673953a42b04eb802594d8172a32177c4ff0fdb638049865b42b04db618ed0ac1096520804259486010fdb76805cf018e34b163b751a07a1d442417285a53fb019919888c361fad2c10fed8680404a7431601cd70fca928043f2a5601)) (cond (Nat.blt j 10) 0x407a876176706698187c1363b33a395dcb4a05df9dd036548601060aa569d0a8195a842a061f72d281ca7fb4b06a372d2817b67e6edfca8a06a1f2d2c1016876dff92c167a72c4f0b83e42b04ff44881b909c2c405e85b87e20aa00ec5dcc196251965d0e8100b843304dbc000cba62048f458004fe7730b90ba0fedc88043fb71a01061e461291280f07d8a94b87e01835062a55898c018e712b0ea062bd5e98985a869418fe69544ad1ce81939144f4d13730923a38182d2c28e8edd4a81533759842a069ae5d68101db53e07d14f818e30e60fdba380449048d4a418a454681030abdcd5fc802a5948112917c47412f46a739842a044ac183eca9d87b048ca96e5ce810a97428044bd4a84013c4192e1ed537062f02fd5bd7fc182a625061f948c3f44c996610e8112b22e061872bf6e6811d4e610a8153aa6b953a040064ae8edd0a81a5b743a05e7fb060cc03298d0143d22716f12a013a19e818ea0f573873037695b874a0696e1d2810fdb9580432950601061944e04f00061c13fd8bd7d5ef8dc51f5cac5c85a4192027f2a36e7a5b843a0696e10a81060a83e594e1cac1cad865a040064e5d90a060cdee4db01964007430105cadc9432a596016380fdb74804cec8a418e46616357f4143f6e0e010b307b3fe2a03602787ab06d0fdb658072bfae2810e10ae0608cdc00273623471 (cond (Nat.blt j 11) 0x100eb8450418e55602c021d9441dc7eb4b0460dc875804caf723ad2c139cf210a812afa5dc73a04a0018a1635061ec18307ed00d9857043fb616011ab072062f14dc026194017ee00ca985042c018733f57e7c87eb4b061cf2cac1a5d873a043fb696012a50fda9580436a59601dafec8a06a5b2d2c1ec7fb4b0436590a01d9ec76a040060896ac18f000c543405ef3717ad2c17f7062904a418f4063e819fe5297b9060bc19606b500ba74705f8019e1640372e981dcaeb4b0772badec1edcb8090597290e8195ca43a04329d0a01060e43194860100dc9500402e1d1c100eb8750567e126ddcaeb8b04ca87843f725601060e4372596016f2a87eb4b065b290a81560062943658860186ca42a0767a9da81d9ea86a07a9fed2c167bdcfea8a043721960101f9dfd8192767c061ac19af1757a07a27a6067b80372a4814d40feda9804f804c4e89ecb29fad2c1124066a83f69d60195a843a076a3ed2c10609818c372a1a012636710fed95804186b95da73a0584e5a73cb2b07b72c824101ee402d9088177900cb6450419ad7e8063e59b95a000000fc1edcfbab04da0372d960100dcb8604372a56010dca76805fb8c2019ad7aa0dcb74805ca4590182c24f87b7f2da810dcb86805bcff2e1c24100cb825053c402e1080101d95dac18304a9c87fb4b0418250ed653804dbfb7f21a81 0x195a873a047908d00062c8e0638c1a7c061c50c71761ce8137c0c964280437751818f90f40fed96804843817f37c4aa06c061f84b80065d96dc025d0d010c96518052949f0187b001868d96eb4b0717658e81062e8186876e76c063c93ca8db4b050659742a045de5aa10e814a1069b81875001a7b7e800b742004036dc94106180186232aca9db4b072a76dec177400db87704036e09411395b836800b94200596a50a8100db92504990329946010628b2bfb66815a3d97eb4b065cee0ac1c5d973a040061e0186f063f01837241966078065b0898196a065c81a6c7b95a1060cc1e41dd2431210f47c8606194e060068f84c8207110bfcf001875060c8183636c07236206b0744b67b21a810b8001b88c4bc15f01b1a06ba5c843a041a418018af0002e1d141477062cc607800186d070060c0032dd1410619d5e45060f402e191414740cb865804372dda0107300186c062ed9bde060ac18f07c3b818b1064e81b0182706d064f81a607ad060a5317800cb845053062a8b91e901ecb100372c8c17af2f1daecb8a042940061a19ac1823481a2e063d15bda0609c193c1f6a95cb4b041935067068064e50b8d00da952041c6a771da8195c843a043ea596013cab0187e1be625761ce810018e5068a40321d0c196c741a06971d0e813330da961804037294012b74c0062b18f9fd802e10881)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x44a85bf727adac113bdcfebaa0420f31390c99d4e80064982f03c767ae1a8166c0650019260650b134192153f067e85bc18e71706af604e0032e5801083b8b3fe06133900197a0649818c2bcb063fd4f419f86ad584d819fa2b453152f0638403add00100b7645058bc18e10638c8c02e85a9cb76a04d194c85bcea836a1960113b13e0fa0ba46dfecb709043ec0063f8cc83e65b2dd2813a6edcb709040063f418f9063ec59018bc1656829802dd0881063d54cc19ee6a3304b0032e59c100a54340419ee2a80639d8f42b1fbe576e1281a5db84a044e83bc432a0f5a9cb86a0767b2da811000f096cb84a043b7b2e1c241daecb9a040063bd4a018ac42e7ba36adc9eb4b077279dac16260b700c942405d06ac81bc02e508810b400cb9230697250e8100eb945058b432e596010fdca58065ae1d281dcfeb9a07fae1c2410018e4066c839019b827206ae01825062849229228348065c819684fbc5d874a041abf06ab418ba062d01860c5db74a053b5695e85e08d9dedc7b98942a40062fd3a86bc9806d13a14810066b7276e1a814ef863b72b047ef17618e811ed4270018bd6e0066ac2f43fb7160146f061f41aba061e45a90fc3996b419b0069f01ab07fd00db325048832576cec10c9521807176d0e811fc061cc18b14852322330aa06590bfd6fcb8a1cf6cac1c9da76a047cc18fd (cond (Nat.blt j 14) 0x419fa0c965380402594d0170182f063069a94fc6fd32204819e3440065ec193816506d1e4064f0795aa1e2e13f63819f767a0618819745a607c106e40372a401a9dcb6a041e41f80067b418b5677065c41981b74064e44c01967064d41b6e1323418bf53a842a0437294e0114ca8032dc941063b07daeb75a0436950601001972065d46ec192f065064cc6f19fc6ff6bad96810760da542806972dd28100196d0678512b40096434041a3b7f2064a84dc192c27b064f1f064a0192e0608135344aa1b0301966278067ccba47c50e819b41abda8eb4b058ea10a810dca638054b4adaec86a076badda8142d13e00b76550528ba1fed2c10668d0f419e81340fdca980418f0dcfe86a04af0e65c842a04006a995c55cc36994e01a9db86a076bae1a8117d00193e418ec2bdf8c1aa2063ec4a018fd26c064b4f9432a54e0110193656c250fb2b6e1a81653842b049b40066a402ea11c1063f018f61232c19bf638066d5fb0ad5090a804fc5a419a27a8060f05b019bb6aedcea86a04ac037194e0165ca42a040064d419aa061c8717e063d0036d914106ca8187700b7545054f958159032550601066b89c05889e7276d9681c9db75a04b902b80064c5ae8192f178063b003ad91410689019fe2be13006d1310b9539554ec19295672ea0dba6580403ae99411c7f05ec032a548142453413807c 0x1dcae76b042c41be45c1bea00b8545043848e038819b0064f84b402e1c94100feb6405b983f994e015630670fca9cb85a0578029c2d773fada81001a38774067a48c819aa2333c32d94e016802ea10c15fc0dba7680419a100fb840057b02dc1bbb064a1bc019a2066912f97e019e01620ec16317800cba75045d04ac9d0cab14f6cac1568cadb76a0403194d812f306aad7915a032e98e015402a58c8163a742a04af8c816dcbe019edda9f84b0418ac63a942a05bd40066e5d9819bb06ebcd00b8412041bb4064ac197900db840043fb612011a16fd16c0aa221065d42ac19792226e3653a82b05ad82ac19b27301c1926653b82b0488c3fad96010f3067e1ada9ae1d2811bced871090432990a012f847b01ac01bad067c03ae19601064cc9f000a16bc065b0196e065c0af459c5e4f08f809fdab90d819a82f50b242a1e10019ae38f881b3b065ac5e0196d2bc065f4280196f5735371204e71c9b0642ba95db4b043fb69a01070a6d953a050c81a772f13b24260dc9638040067e019a907b065e01966065a14c83ed38899c93bd06cdb657ad2c15e1070065ac5c819690da96380436a54e013ad162069c0372a5a01c6d953a048d0ffc6a86d037254e0195ca42a0419eb1ff7f1062941a246f7001970073064f819600658818261d6a802a590c1a96db4b0419781bd068959fb69bad2c1)) (cond (Nat.blt j 16) 0x1ca6db4b0549dadc0361d0c10eca95807b5fed2c1caed76a040068067d019f6067e01ab5063b17901801a2879d068c81abf443b6a1a0137906a84b4690bd06c989069d54bfb73ee2c10651b00ed0eda638056f4037299c13675ba4fe0ec653804ec761fed2c1caed86a07b3f61a81425014068a41ab6067c41aac5f706cb1f067bced8a9c3b721a015e227a0067419e9553473067bc79819fd06ca9ce418f7067b41bb9062cd6dc3b6a5a010ed9638056b42812d4ba90cc9dc3c01af84b300a6534043b729a015ed001a78069e8d068881aaf6019e440e46e0f100fba450419eb067dc1aa4062ec1b24733063c41a690679c19e924a069bc18772ac064aea1fed2c106aa47f3b7ea1a8177b26e27f181bb15eb0edc968056932576d2c12e216e0ed95380657690a81001a701419fa06a9c80e90679019bc190edafb4b07b6bee2c165da42a041a65376061b4192106a81dcc0066e0400fb845041a787292c18f162d5b5edfb86a049d00067e819f8067f1c9490638c1a3b727063bc1afe263066d403ed9141066e898c6b58807896c06a9cf89c98c84dc9ad0a802594c81a9eb86a049ac1b3b4a80095430043aa50e01a9cb84a057dc8f0c983b72a6014800641bb737601a6e2888068c18e962b423082c40067c419ee067bc19ae5300631a51ba7362418e85c6898a81d44d0ce10881b355f4323 (cond (Nat.blt j 17) 0x42d41bf1201b3d06ccc1cab06a981a301ac6b86a46b66bc0ec0edc658047f43ef1b6dd281c9db76a069b6dd2814c3b6996016e706df8dd08f46a403ee19410a9001aa62ef06fa802e991c1069a0192a0b3069999b83b71da0106c0b30609c1aab06f90193b7af065b41ae5071e819e7068fc1a63069fd97a34e906df03b6596010651d23c1abe42926600dca87041d03b721601c7da84a0599c02a1d04106cb4fb9ea21729ce813c0065069e1df01b73068e1ea02b0196606af802e1d0c100fb745050070fdff81aa206eec193207c07dedafb7b04037290c196da42a041abf2a2065ec3b7256017ea1e40c962180407a00a4064f81ab6226069901c3d741a7077406dac19a47f8069f01bb5064b01c6b066e01a30068d0424306d8c7c25a9d0e811ed18f8c1abd3b574e0649c706c88577d001af30a27f6069e81bb3064a83b69da01681a6d77106da1df4193b06acc88c1a61071a019b5068b41a310076321069cf6cac11260b31e9da7fb4b04ef81ab895ca73a04ebc8001a6d0bc541a6876c06d8c1c6d77807c064d81aae1fe068f01a28b87fb4b041a2b00a65350560eca6580657298e81da6fb4b046c823a906ac4784b9c6114d4e3004eaecfda8a051ec006ad81a655f200a9857043b6a56010eda85804390e8c6cc1aabc9ed76a07b2bee2c1475007068e9cf81b3506e067f97b019fa 0x41bf80641f9a5cb84a041abe072dc9f81ab06b806c7fc067901886841ae8072e4ad00371d14100dc84107b63ed2c106c8f71fed2c16a60e26ae073ad2e92ec1b71073841a2e06aa8aad2a54e1fd11c48de9721ce81001ae9601cbf101bf1068c9dc1fd83e019be71fd019b2742c41b2a33206a903c594e60ac17e7066bc1ce406b847a01a6b4fc3b496db74a049f01941854b0006cdc3d4186906bb41c26065f5fc419af555b4cd8aec2b81b2706a841aa73310c1ae1b87cb4b041e8da5f915b81b2c3600a30e7001b3506b901aa532d32e0f332f3313c032e914100fedc504186506ba41c22065e5fb419ab455a4cc8add9fc2a9fbc1b7206da1bec1ce0072b81abb24ccc02e591c1068e878c1aa600b7325051d0cec61687210da9428041f41badedfcbaa0432a72763312782220da86380402df9c3ac19a506bf41aab060843a4cc0006aecc901a7c3250ea3263286f400b965204032e5941060e8bac1b3f06ac9f9019a206be9f993b46f25b72d28127058a87b7f2e6817fc32b001ab90e5060e41abd06fd9f84197f06bdc02d5088100ba54704ae01c306402e594016ec01ef4384197b06bcc1a6d06f9032fa2fd0ab0dcba480400787bb0bf065e41af1069bc23a03eb6e90ac26162f069fcdb01c78001b2506abdef02f819a406edc0372dcc17b9065dc0372e0c10bb07506bb8bd81a68))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4e99ff0182806766245a00c98500524e695c863a057c02cd251536b06c817001be4076077781c247b7070f0182f32406b9d99c3cdfa9db76a0402dd9041239072c01be80db653805bd86fed8749054dcb3a8062f41b217e996d0ac14beb65c42b048a0eef6bb2da814c006e7af070d18fc3b618e0100ed86404aa0ef4edd976dca81cb87409057062d4006606906a7aa070bc18222f74e74d8e8399fd953a552ed87ec4b0418b306bdc1bf8375589b86c42b052d57803f618e010dc863807fb2dd241d87fe4b043fb2160106baf21b90ac10018ff0db865804eaa19710ac1ecb874904b883fb2ea01fec87490405db6a1f6d0a813d8a82d8036dd14183db42a05de01bfd7f07e40a2448bd20edc83804de43fb60e014fa062801be53620065216061b6d0a8186cb42a05972d0a8100dc86604d8c7c8fd2196d0ec106ff6576d0e8177136a37522000dca8507fae1d24106db47f018ed008303f6d0a0100fdcb4043f720e0100dcb43060f2d0a8100219ef00081be00037600037a9002072e4006da41afa073b81cba06ae41ab706acc18250608c1a3b6e16a5127067b419e10672ed57f4c1c20075272cf6cac106a3c1bed06faea572cec11ff1a806bbc1ce006df0aecde8c00dc743041b3a0bb157b2a7b5da8147a0fea95807abf72281001af306ab0480906f95ff019ba060578303b729601 (cond (Nat.blt j 20) 0x4aec00e26b2068f81cfd070d4a8c70b1530531077d0192eba6510907ae1d0241277279001c2c0be0bf7ff0729018776af13b0a706a06b2a3068ec1cfa181c3206c110a428818c1d419290ab06e65db42a049d50b8206e06db01b6a3992771bb3f3001b9098fc800bc528b865109054a81deb002e42e9fe81c7f061c8d9d4dc2bdaa84d82881941bac6418b00729c2b1ff05bceacd3f5150918c949c1dbb2dd02410740648c1c680619c3d36bf2e2813abcb7fe4b041d81b3f002d42d9fd81c7b061b818626a606c06480025884813e10da92180767adda8108a90306d841cc1833002c42c9a881a018fc07184186012e7f2071dd3fc1ac3b41b6006cfae1fb12c1eb7fc4b076bfae281002b42b9fb81c7306198ced9f8196c12a00fedc7041a45070f0306e3f74439c196f67306fac1a2dedafc8b0400aa0ab7eb071c19ed3e05001aa406006fa0cec006c9418f3671fcb74090438800a7060d4388680ce2e1ff12c17c1b32002901b7a0a55227e5071a8183d67512106d40cb41b6b06ddc1ce0a63b42b041a8372d0e01340194c9c1061e01c6f7e413725000eda85041bbf0da8428041962069e802a190410b9063a7fb699241fcb8749041aa7070b03698c6013e6863b41b0418290b6001d81e4197607a7ba070fc183266a0f606215ef0dac1b0c9c18c18260653b553e4818e406ca01c29 0x43941a7906e8c32594a0116a114e829d0c41b2e077d418f6066e87070c11843d5ba81d3707906bd9d070f108cabcaab73fae2817b5feb740904ac4aa800f80f96e906cac1df2063cc19b7101c2d43e6e71750e1074d01839072f81d818b143b1fe22f5227771bb0c1c72065941af3fb87409041c361f1001a3d068d41c351f0003d43d9b985c81836072ec18ae069c95cd3071edde0d5653050c2a558d180032e18814371be003c12edfcb8a050d4e80306c067d4193f1000f10f20ee6e2069b8956120f071dc1a7c56f060c81cb7062a85b82e81f509c453f0ad12d7b03a30eb37f0dcb8380419f5660edd4a81064f00070f03b83bd5b11d4182f072d018a76bf16b0b707a424069ac653e141ecaccc1c8241831072f0a074a81b10e44e43a1e9c1c68064ec1b7106ba50ec87409041c2e2a7dcaec8b04a909ee9b2dd681001a2f0a1071901937003a41c370ea6ba1660762ae1c36d94601060a41cae062842c41d01a6500965120436a54601060a41cb4653b42b0558c1c6b7680b60dc6518041d20074202d14c49f10d42f90bc2a01a4907506dcc1b71541809f8788fe800e30e45610b9060901ca9061f1ad05802b01bc1bb6061c01801d2906fc82d003b72101144b42f1094ae9decfe01c3c0818818b9072c02d418253fe4290b61390708c19a306af4ac8192d0b7071c8fbcad0187152f)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x136f004bc4c01870073d418e8074bc5e8c9c8d499837201ac06ab01d6b2ab53917e0bf56e57f06c81a00b7403041ca8065ec0071ec4b84b5bf86a82e819ec07080186e073cc18e606aa81d692f20f60b9641c626fc4731273d5f42f43f4a264537064901cfb061c021e3206001c7a12d12c6fd067ad8071851c84981bff075a01aa9395f02f0186d073c818e51a90f50b92f16fb0fc2498d4d81923073e860b8062e6e1fa12c112006d065d86b81e05e81e50d0bec19ec062881c6c06ed372bfa2c100fe845040071d84a44a01bfb075901aa5295e02e01869073b818e16f91a50f10b52ed51bdc19e7070f51b84883e0523f532063fc1cf036b073da572d0e81062d0d986a45d86a8197206c891071988840071d049849c1867073b018bf6f71a30ef0b206fe41d6206a8c85760b60b32eb49bd419e5070ed1b04803d8323d530063f41cf4061a4fe03e418b346942e4620719ff6a1d24106c801970072d50c818b42f7161573004904941bf722a2b846b0619c1cf2063ec1c780b22e6571dceb86a0773ee1a810f7b87fe4b048c01baab65e42b0400ff1206f0066f8b070d11943e5bb8032e1c41060fc1ce4062dc5ec39c2a81b31074e81f01a7b077e01ba5063e4416d1d0d14f43065ac1c780cb7528041a64068f81c3e4252b12ac11ee019fc2b52ae003f03f4183d0738818b56ed179 0x41d3206494c0f84a24dafdcf41a2b070fc18f906ba4c9863240658c1d3a062bd066647900d96340403f72501066d41d2006d944841d018ff072acdbb72bee2c10dca938040167072d05a0e7381e44c1da3062a01d2d0e506b903dd6dc1f92cbb72d524109606d8450729c182146e2f50019b0066c836988601072f81aab072951b0bcdffe9b2d4a81edcb40904196d00589cc81a201be06af81d7d0698819fa06ce09072ec19ae5b10f1081cb52f95ae2fb2fa4770058058419e37311bd06cdc19ab073c018ef063b51b5dbc1bef067e47067fc1c33062841d26063e41937074b818a31529dcbcce3b721d241edcb7490425ac0f80fa17a6bf4744303f056f0fb4bc43206f9c3f802f632f3f2479004f1abc0372a5c14633f057147712d32d004ec4e9cac19f91b7070b4187b0748018e706adc5068ec19f306cc402e1d4c1577378578066901cb36b8073a46f019a6063a0dd16a569d69832a18e01072b0192f074981d20061ecdd56c55b15852db61b90ac106f8001360728c4dc1d3629c9c6cc02dd5041070a01d71061d81cfb0b3063b81ab20e11a032d23b26c0c192c53f1c3951ac7e16941a2206c9880658019a0a6db52a054b80133134061d01cf9063b01d3317e32b23926a0bf1c1d6f0b106381c901d21073ec78c6d468803258d011b5073a8197d0639e1d2d02c1c5da93a041b21) (cond (Nat.blt j 24) 0x618f10ac106988cf12e423a72263be1654ea3714ac37306991cc81ce406c881e8017f069841c751ee00cb87304596e0f10ac11611654bc16695db83a04cbc1d6d337065d8017e17f06507276f1fb071c41dba062fc1d640fc064dc1afb78036dd9011291d380477a1b442b0f1070a84e89808cc18e0075ac197412b0d7ad3a04882d2e1f10ac15ec074a84b41bed0e11324ed001ce817b17c071b818bc0758419346c49c188500fedc3052f43b88c018bd075a01971073b9dac7dc1b81b6b06d067941d2a7770709c1a394e00660699c1af70db8638044cd7997a419a40a786db52a044b00177178062e01d3d064c1712379da07d01db30f54ad31794a073ac1b225e406c801806cd1fd0a4c9830670e042536f58cac1836060c84cc36994a0107d32707e001ce2175176076c418b6074ec3cdc2978c8073a41b20791f4c901afe064b951214ab1b142706bc978979402e1954106fd5d947c418019bf067841d24073b836dd4a01069e1084dace3270c1ca8069a81ea9b214a81069c4f32303b721d641060a44b0f86cb52a04197a005b85bc18af074d035bc0649ce0fa4a455cfc7ac1c61063ec1965074f018b14234604aa0819b9073f91ec18fd4c2f46a92d42f90802e1cf4d982e5012b06fdc4a91884b8016d16e51cf87a818ae074cc192606da03941cae0b64753654b4005b05b418ad 0x1066e41db0072c4339ad4c0649c18e7220072cc1aad062a5fa4b09d953e92d91d89001d311e41e34c1d61072b01cb000d764505acca0648c1da8065ecee81cad00e764505ec8efb72f9d2c13aa72d0a812019f200dca52044b12bf6a79dac1006f01cad062fc7e01ca50729c4ed48bb2fdd2c11774af0608004fd2b473b270006e41db95f71e27baa5cb43a046c801b8072bc6dc7074d41ca8062e019ac075fc18fa062e87cc2810801d2d00b74310402dd0841071f81ca0063d81d7b065b9e981b325a24fc3a375ff1ee92f48dc89027b63f43ef006d06d4fdcfcc1ba12ae00b8703049a419e6a9db42a0568001b21b1063c81d77065a8193e7a206cb81ca422e43a069c02941e2c00eb841041dd306bc43c84841d2a067ec1c3f067f41d60233620064fc5601e47b3ae194a41b86e42b045a01d22070dc19a50a6075f018f108e993d589cdf02957892dd4b07f400700f872e0f747f006b06b41de806ca5df4f0ee06bb41d26067e57f04f018ed075c83f41c3b064bddd41939067dd2e46841da80a0078941c37069ac1c7f863d42b057e4900db86604d8d38093ae4f50ecb8680403fb2d416741418eb075d8197f5b236500eca6504290cec5df19790ac1dcbfe4b041c2e0069069418e5075a97c9dd47179076803d41c33064c439819ef4b106c841ae5073f819f15f40649ddb41de0134))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x146c5fe001d7e0a0076b81cfd06f073ec18215820b806906ae57f41adc859b800749c1d7d074948c15066077f41e6d07f076b41cfa06f7e0741ea3a53b42b041cff064c49a83dc192f525073dc03dd9141073e81b01e54064d8186e076a41da1072d1ae47a9db65a04fa1cfdbf4466a060b7b67ddac195db42a04c800075dc1d2122a3c1801e41da7073e8192a472073d01a50d41a8dfe572d0a81001cfd06c908a01cf8064c01da3072b9a9c1df5073075edacc1cf439ab41cf2061a01cf0060b0186e37a066e2a72d96814683ee20c819954b819cee8ea6172d0a81a5cb42a04369486013abdaeb85a07adbdd2c16a41280dc85380402205350eda53805585ffcc92976d0a81cadb65a05adc0073c41af81fc481de906b075e41cec063f88dc19c1ce4073981cea2002e190c10648c18bf075d81d6e77b0dcb858041ca06a567c67953ecb6e74b072dbdd2c14a952d7f812685db42a043b614e01001d62070a41df4078c81901d72072fd47a52c36e54e0107389f901ec193a0788c1be2060c81dad060d81a300689a4ee10a81066cc36e486010dcb938044fae571d2c1b9c842a042a550601dc8e74b06a76196811a7062d80074e1a075a01cb900c764505ec81cb6201cba063a81cb27ba066f81db54dae911832e18e01a5b863a07b72e1e410dcba580401e4074c94075881cad072d418e5 (cond (Nat.blt j 27) 0x4192e6274e83f3078c55fe57698e81001daf262261066881e2749abc75ac0b1076fc1d30079060a81832077a41f37072f01d2a06ba888cfe82625078bc19a42f727c156b50069f80076b89809842c01dbe074a461bf079809dc2981d2f066841e2645ab96ac1927060c41ae90db852804fe01e3b2c18604dfa81e7b074c0196606ef07b4fdc19283f90eda928043069ec1a79067fdabb2e3dd2c11a11a25ae008f48f01daa0ac076e81d2b0749507e71ea064941e78074b419633f4086ec1e3c2730a2065f41e2235aa8182d06b94fd569c2a96a01c291a1063b56b40074cc8f08ec197c07884c6a90ab076e41d2c064f12901e7706588182c0778c1f31072d81d24081ae457e060f07f4a9d1d88d50fcaf4d844d4fe01e296655ff001da8074c88ec8e81e3c065ec1e202daa02a81db8074941e8182b077881f30072d41d2b281d772f9dac107a4e643d0cb6428058f2d0a81624061e043eb57e065e81e255fb1e53ee0629030b03660fec63804fe018a1002941db3073f818260d1ac4069c80235076881d2c2340a4076c81d25064d51f41cff074111801975077e856a27e752b079c0193b060941dbc07ca81caf073f4cf58f97e01e22065dc4b83e14f5093ae3dd2c14690db8428041a6f001d7f074a48c48c81972077dc267f0a1076bc1d22064c91e81cfe070073f0182266f670722 0x1077ec183a06ed8000fec850447403b210c10759c03a1d041077ec02c193fb96c84b06d7210a810db9638041e7d7740c7e41a704370748036d4860107584186b061ec00d965380489019a7060bc03a1d0c100307be40101af63a6004075a9df800c1eb300207ad0026f076f49c01ead066c01e350bf077b41d3e074e82bc18200606bd541e6f141de3064e8306ab01aa207f08fbd0a09064e018ae0a4066e82881e290a007e001dbc26e26f081aa106aac2f81dec074f4407788193907aa81d3f065d5098e066bc1e347daf145b90a6060dc1d37074e56906f0ff81a2f28b23330026d26e07aa42f41deb074f819740d094d066b81e3379aed35b8074f0183e070f11d4036e19014251fa5a2064d47f800758c1db926b26c2c183c066b01e310689114f916e71ae56d82ec1de9074e828c1834074f0196c562077cc1f61073981ea71e90c1c3a47322d424230064d98bd687fb21c241078e13bcfe96989001db726926a3c1e69066a81e2f69adc1ea70b90779c1d340a97fa074e02841df107cfc1aa6069f01f29079113fd0881cb6062a218f1cac1066d6a7721a81078841f01d81e81e00074f81db4266267069e41aa31819a7078b176b4316c42d81de4074d41f8182f074dc196753d060dc1dee07cf01ce1074bc1d3107a887915f06d01a27062972e39d2c100cb843048988a7b23dd2c1)) (cond (Nat.blt j 29) 0x58ee14a8106ce41b3d7e1060b5f8a596d0ac106ea1d077e0a2c49d4e5c868100bdcbd02a41fef07bac1ee507b8e996d0ec165b873a041a387bc10182806cd037ab06bd996dc8681066069bc19c02f02f30087327041b317ba72006e856077c6976e4e81b95c42b06e5f10ac1b97c43b06e4f10ac10db951805965c868107aac29944201732840b05464c8281001b6a2e40792e7069fec8329041ee85819e1681feb07ed81dab0769c1b23fec8209041d2807c165343b2d8e010ecb6580419ee076d81fa5141fbb07adc1eaf7aa65b743a0418fd55407a881ae37786f01ae5f20ec1077801ca6063e81af265b942a0402e00710b206ad802994d817e707a8819bb0dcb9680402e58c816b4b97c84b041dba0728018f406bb18ee50a81001b3c076bc1ac1db1076d003a1914120197b1c1dab067a6db21d2817e00db6428041a25061bc1ea200e8725041a7e6793c18a8b5c874a0436d50a01001b3500dba52041f73078bc03a1d141061a48f87a41aa706ac41e7cb73c82b06976dce81668063a40077d5f066a002e610c1381ba107aa81eae07db29ae10e8166d067e01e6f079dc1e657aa63b842a054ee10a810b80dcb63804372d4e010b8201d72078941a7e26d7b0076f1dbddb84edc8409041969234060fc1bbbfe87409041dff06bc800087403041ae606bb81af0b6c852a0436d88601 (cond (Nat.blt j 30) 0x42e8484032e14c10b807996e1320ec113a00c8430044e803b21141fec840907b23f92c1079881e28078881ef733f0f707ab87e40372e041dc8e42b041af0543d0c061a4183e062a8ca0906db8183307d8c2982941bb6060b41b7806ef83a7fa1cca410a95108043a0192e06bc2976d8e8107295b721a04184372e5601b96c43b0436e5960106ffc18f56ff7210048418782fd00b965304183600db964041bfc001bef071a5fb1000ba65304d060c41cb4075381ca0401b0c06eaaa76d8e810db6318041bb206da02a4c420106706806b8e4edc8681178064d020ef06fd818ec6f16f2001be929d639521a058e5c868170006f98d901f650b31c2802841b44d81b3a067060a4406e980214c941069a6b853a041f25001be3070f43c81841823a6dcb5a06d4f10ac100dba6205ef4021d49c106ded9293078ed02425d486010b75218041c6b070ec1fa5ae14e81514ca102c107bf29b6dce814c2a41ab406eb25ad486810a961080400e60a96318052752840b041a7b7f3201eec0a63108041d4c6548281b93c82b0436e4c60101015e0097520041c0b96b753a0400b706ee41bf9060a5b841eee001e2832e5f20ac100b9523041ac1aa4963b82b069b6d4e8107ba4006c8d8edc8681b75c42b041a7da6db75a0406b6953b82b041baea6db95a0400af2fe06099fbc1802994c60107b818ee1ca81 0x4707fa860a2d81eab07a9c1e2bba5c84b041aa800e87470765ba12c100c87250578c5b01fae7a6005cc1cfc07ced957f063a81af2062a4bd418a8070b80172081ea549807457e074ec18e9005b8716506bc01c003be17007ef01fe06af52b00edc83041ef0065c8192c0ec8628043b21960100dc8620418300cc079fc1a2b00c874505207d841aea07e9428af063881e3277d001c3b3b816a072d41f038dd981a2da6dc85a041fab06ba01e68853c42b04407bbe9b6e16812ecb85c42b04183400595d841ae406ab81cac071c81da6073061e41bf407dde1d710ac11c207a202801bf506ec4007ac03d44e41ce2639752a040070c8ec05841ef70ff1c6895b43c818b833d07dcc6081ee80c4901aac062b84dc006afc8ccb941b7b061d4013f062d81abe0f007dc41ca6076801c6c06fb82c42a58860112533d061cc1bef96b852a041b7e133001abb078ec1e39067f41872062a418711322e106a9c1ee3066cc0070b01ea33a913b3a60a1a43e41f7d07dd56aa976d0e8176a0a0841e331c03710841078e01e36067e819b073b07b807060f6e0f1cac106e9c0371c941cb87329069771d281673079c8cf01f21001c2537f1340f20a1881f6e764061d0287a062d4186907dd82838223a5db83a0419e0075d01e6c07bfc183d873c42b042b81ba1060d8007088df04c41f7d07e843bc18c1c74))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10608c0cb7d42b041d33a3b721a0418ee7e80ca631804328c4201071d0042a1bc072b403b2e1410ed7b706ce81d24075073a018ef075901f3e13407ff41b2407bc018ec069f81ebaecb8409047942f81d73073cc2876072b4282819ad8687723f92c1074b01eb0063a32e390ac10b007fa839c4b41c69001ca81b71b55720e96f60a09c282354286d073b0032e1dc140fa43f72ea010a5065c8406bf9ec402a1948106b06ccc1dab07ec836e18a01071b01df417f001ca307bd90846c86bcf07b942868170063c891f316300a9536041fe307ee44064a019310b006fd96f41ea607bb81eea064c81ae4b96c74b04f802b41a3d95b842a04007bc81cf92c1ee10a0f1ba01ccefc1da500c8655049e658f10ac106384a886881e79073cc1d7593b852a048a8007cec6a828f0077070062fc28e200ed98504193a078c1985abe59770ac1001c7807bac69c5101eba0a2d4283d07fcc1ff76e61655620b907ff41cac07598306590207fa41b5ea419386ad00fd468469879dea84dc8881fb8226063cc1ee317c06fac1d6f063f4007ba40321914107adc283a068dc1d751c1ebd07d981a81be9001c741a007bac1fef07fcc3fb68a0100dba2205b804fd4f02cc283900cb86304283c0ecb76805000edc87041b83fb2e6013b00fecb68043fb1da01072801d3a066d2eb218a81bac865a0403b21c41 (cond (Nat.blt j 33) 0x100283f00dc9850400a180192500283f00cb9850400a0f8036a6141001d7600dba66040075d06d402a200fa9640402a000da96404027e00da96204027c00ca96404027800da86004027700da7600400759c8d00275066d4027400a9654040272061b80076f1eac00a0a59c000a0917bc00a09002e611c100282222f00282200a984304007eb4880007eac02e150410028210087545040074d4036e8c81012b002a1cd410098002a58d81008f802a58d01008f1790007fe4029d8c410129c03ad0c81001f7c00a643404007df5a90007df002950c01008c002a188810028ee009862204047d00eb42204047b00cb42004047900b842304047300b832504047100b832304046f1a1001fe94f9011b40214c9c1011ac0210c9c1001fee007621104007ec802e600c100283e00763010400a5900210c141001ce74641f61f5074bc28b200ecb83042871074f849c3e45b81b3e7f10af076b0283707ca9ccb8ed4b041b7307484036dd8011bf07bb019270fed768041cab075dc19235fb72e1241cb8d42b04187c061f44fc1dad060e01839a6b852a041c7c07280f063b8183a07b9b61790ac11d15aaa6d753a075d790ac10a75218043fc1d62075b0187907d8b2a7616c16b7065af65790ac1007910dc1c35a75b42b04300a975105ef97c01ce900794325d4e010a975380725f50ac17e00ed 0x1017fcca805fe068b005fd0758803aaa7b853a0403a8a7b843a0405f5d83e42b0405f7a6db42a0405f596db42a0405f33f6017c8fa005f1534017c10c405efa6cb42a0405ed96cb42a0405eb3e7017a8f8805e95b8017a01d700179c1d71017981d76017941d77017921d6d0ac101788ba405e1075d405e0973b42b0405be873b42b0405bc539016ee58ed0ac1016e41a26016e0ea805b7953b42b0405b5068dc05b4753b42b0405b2075b005ad83b742a0405ad5bf016b196608681016a98e6086810169a0cad02c100cd81e6c00cd7b2e5924100cc7b725524100cbc1e7100cbbb6a5524100cb01e7000cac1e7100cac1ea8015e7b2e0ca4100ca32e9c4241001dfb0689c03290fda96804032766100c9819ee00c95b9c03235f900c8818b9001df3068800077c9cec03200609802ff0ea96580402fd060f802fc064c80077b036e98e0100be5ae402f8064e40077a036e94e0100bd41a6c0158938400779036e90e010028390da54380400a0dc32950e01001dbe0dba6280402eb0da9628040076e836e94a0100b9c1a67014d4372d0a0100282a27d0028290da6428040076c836e9460100afc19e3001f61063b002bd1f9001e270985318040076ac36e8860100ae05ec00788819a500ad82a58c201001da5064cc007691ff800768c0372e84100286500cba850400a18403b26141)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x11e6a3b842a041a604ad0a8c82a6a068e72b6e4e8100ca534041a20070f42aa071d006e05edb9da2390aaa41f204370c29663f907b98222a069d81e6a06cdc1a75136139067fc1f30006dc5e9b99900b874404fdc8d028803610c010adec1eb7d87e42b041c3806a841b3700ca6540418f4079b41ebd0a988c28d1b8077c44b4e008c02b787e20feda380478c9c08c48c82aa20f907be419651b11a47623b73eaa6db83a050bc8c8293e0a3f829f10ac9c1b2f3f122207ac8206ac41b6706df41b33063c41b21079d01eba069c01b2c2428fc1ca1b5077b84a8b008b4fa10b8293d0a7c18db2e3b12c10a4802b2742e73f0b700653230402e98cc10adc81f3a0aaf48b42a7d07bd08c49b418fd2e70a6909a428f80ac84be72db90ec1378066cc00adc06a81c2e06ddc1b2d063ac1afb079b9946102c1069a4329442010a3d296dc86810779420a5cc484290e800063841efe063a02a5c8601067df65f90ac1a5d973a0406620678806640679403f5067bc03f40688c03f306cdc03f206ce403ecd95ec4b0403ec27b00fa7657a12c100fa41b3500fa325b9d2c100f9ae5b9d2c100f89e8403e396dc74a0403bf0639803beb95c84b0403be23200ef4183500ee81d2200ee81d2300ee01d3000ee4183e018a69b6d0e810189e9b2d0e81018951b806244fe0188c1d62018881d65018861d6d0ec1 0x51c970620a2bc1d2306007d9c1efb53b942a041886a0b9d18c1838cbe874a041bfdcbe865a07fa1c824106aa8023a0a9fc1fb00accc8881aa70e1182ba513f0a6981f223f5dcbe84b0418ec065c82ef2dfa12c10a6da4edd0a8100182e06e2302bd27e1ff07eb0ae41f66066c87f82be427c06d0aa948d02a7b741aff5091910aab41aa3a5b963a04a884ed3c69772ce8100b9323072cf90ac1002bbf1002594d4100a6532043004801bb822007da89ecff40077a50d81f230a9a19f029f10aeec1fb307cf402594dc1181826075d0282c00ecb4504c0a5942abc0eb9538043ae58e0100b9651041db0327275001de343007bf46b42bb51b907cfc1fa906de81b7907bd4ee4ca0a07cbcac10ac1be742f005bc5f41ea8061bc29380a5f0021d084167206f8c1cf5073bc1e7f07a84ad019e34274281d3941f2d95c842a04ab50a10a4182543406f90026c0aaf0a981f331eb2330a4dc03a108813569471f4069bd2f01bac0a9e43fae4e010698803b2e5c111fe84a01be02a907ca032e54e010cb963804ab42822063ac5d42930001ffd0701660a5cc1e7f011909a4a94ad4a8429bc066e8bfc18652e70fa6538041ca11b7007f42a630a9a49802ba87f2487d098898c2ab307ca819761e21b51a500edca505bc003fb7101062172e3ad2c120292b00feb45076e3f92c10689801f20a8e42a63) (cond (Nat.blt j 37) 0x10c88c1aa706cb41be30ae0668432994a0106ad85d41aa40bf07c8c29a906fa829250abb82a2b06ef429e30a3b419a107ccd406ef02f531640a88c01c1e320a7d02be3077f81fec0adbc8f81b3f564182aed4641740ab943068841f7e0a8881e41dfa070801af93720a78a5d2e02c1751c41f6d072dc1be7063884e404620ab8c2aeb077f01e3007e90bf518c03b2e541077091d41bfd06f991dc186d06f941cb9070cd1e8283307dac2a780029f00a78829be46e43f072e11d8006af83e01ab60aef029bd65a066a8007f982b692b90aca48e06e479ce14606ce54f840ab9c9e41e6a06af43dc2bbb0a6f01f38cb6e84b0570648819a8068fc1ab86029ed65b742a0401b60096531042a01eee07ba04f82beb0a7a819290a5b01f744079001ad1b42330b4071d403f6e1410b4102ae107bb01ee60aff029e8fd87209049841ab2cad875a046dc01a90a2f41f230aec08bc1c710b11f21e607bcc9c01ab4a5b943a041bae06abc2bb10a3d01baa0a79029b2cb9d84b041cb106a8029f106ec01aa2132065bc2af65fa12c1007881eef1a522c2ac0abf08ac5071b42b430aae81ab0a5d963a041baa0aeb41ba60a6b81cae0b106eb4196c0068c1c6b0ab0aa1aa07b8c29bf0e306aa91d078403f6e5410ab002ab01a807ed4b881f6f06ca14b460aad9a07b8429ab07c9c2bf10a6f48d018f20e1 0x106bfc1eb60acf42b310ac8c1afd65a843a055dc7e81b644be0acb12fc1c6726532134a201ba60669c1e7d066e0fc5db93a043a84b803f610c1071f42afa0a8c403fa11c1fe87309072b61ce810ab8429ec070a365b90ac107eb48f401f807f895f01fbe065d01973dcbfe8b04813723b4bc07eac0741cf800e8744041cfb5f176d8e810a8c17e81aef065f01fa8068f41fba782a3e002bfc681ca700ed8430717610e81065e41a3a57507edc2a3b065b25ae10a811302340a8b12a81fa449a06bac007ef55d160a4841f690afd8c0a7e429f707dd4d0fc065814ea50a810acac2aff387a420aafc1e6812e061f02c2d065a489cacc1fb4073d02afb065d829ac0669c1f26008a00299448107cd879d30a3f81f6628b0afcc90a8a12981cf4073c8e0feba58041ae6066141fb5065cf17698e81066d69ae50e81174eb9f84b042a2e0003b72901281b01a2f07eb05882a305ec401f7a00c28ab01ff90adf028f707cfc2bec00eda95045ddd06bbc2c250ac842af50afb54ac29ee07dab6a7a12c10759419340ca94280596a50e810a8a41ae80a7f51ee96dd0a810739b6a7a1ec10660da6518041ab9066d41f28645a419a9065981fa8064066bc372996011391d78c1f7100a8c98b697a12c106b9829e52b70018700b0067d09c8980bfc1fa82e10acc4b8018c28f82fc241e340a7d9b9c2be5)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x41b33374cad973a0428b200b8c1eb37667ee06ce0193e0a1b42bf00a1f41e7d37b3613645200a8b41be006f841b2a071981c6807fb41b32071958fcdc81b7d36606cb01fe107f969add4a81072d0db028a227706fc81ca01220ad8c2a2a063d8dac07ec23c0adb028254e30ad901c7f094f0d882a6b06ef81f7713f0b506ea81b2401fac282406d88357dcbda52a042a2532526a07d3f1079ec1b220f607007fec00a08828c1f438c4f01ba706c8400ada0282127c1440c3fc1e770acb81f003694d010028650afa01a280a1fc1fff0dcba6804ddc372e8e010ade14d14d4dc42a630abd81f6f73c4f623607f8c28eb071805070ec28b3070e42aad0acf0dc81c770bd0a8849b803658c810a390707f8003698d816330da3108041b7036907ed000abb81c3a07f841c3b00283e0af841ff80710a0981cbe0739019c7cca242a3a1e352f53036c06ca42a3e0ad9c2b3b0abc41b277374f122a2b42670aab01fbe07ee88941f7426e06c887070bcc881c2cec87329041fb10aa9c533437006880db029fb0b0932df90ac1da5e43b0449c36944201008941bac066b44b01afe067c03bc49c29f7128002a3406bf02aa61fe5a90ee32f0a7d81bab066b0c067bc19bd127071b02b31a6b873a04bec1c2507eac1afc125001a47ac02a54c8107fbc1ffd072d5e2ae747ec032e94815a57b5075482c29 (cond (Nat.blt j 40) 0x49bc1b890aa9c03b211c106decfa41b6f0659c2a745f32a1ba5c42b041cfb5e26bc0a9b450a3e6eb21d6816a57a92eadbfec9a041938c95e42b0400b9dae875a04ebc1ca20029a707fbc1d2f5610b33fa0a827a002ec29a607fb8ba4286206b0aea49e483660aa802a7e07fe82c819e5eda8709042c84082aaf52d07ecc1d79065d01a3806b801e6306d90283d0c193f001eec07ba81b790e127d002aad52b07ec41d772aa065c82c3b07ad42dc1896e03dc7c400b70ad102a7a17e0ae3620670ae94283e0a6881fea0a9801fe82a50065325040254c94107ba14a02ae2075d02c0196f07ac89bdf063d02b79064b01b3f06adc28340aae01eb01d10a09000643352760a9c42d08d8ee02b702720ae88283b0a1a41d210749c2a82c7606db1b5c2c352f70a48c1ee75594e90ac100ba543049b08f41b3932b072cc2b7600c653404e5e252b1ba0adc41b62102943f729a0106ac8282f0730aacc4a41eab3b607394207ffc2b2c3028e70ab002aa452d0b20aa06d8c0065b0283106ce31b610e81064931b6e4e81c6db53a071b65ce810a6e438b6d7f92c10a2e02a34375072f8407fe1d4a106c1071bf1b61d681002b220a975280428be06cdc07f206cf019620a284dfcda049d4901be406cb82a2f07ae418fb370072e41fe907fcccde8ee14a810abfc01d4c9411a90ace028bb0ad881b34 0x4a2b54b400a9424041e3f0f10af9880afb82bec1322b363e077b7b21c824107fc045b85bf0a0f82834bac842a0402a484812f8003fb2d60172d7258e811e40050ade42ae607cb01a240aba87b52b01e38075b01e60da9e74b042aeb0ecb74804ce8adc2ba10b3bcd9829e20a0a838cad41cb35f700da654051e9a7bd0a9b50c81bbc009dc1d2a068802bf50a2a81d680aba8c33c0aaf899d6d11f42aa6528181fee06eb4ad58941cbf320072f828b60a7a82964529840a0447bb0ecba68055dc1cbb06eb01cb80a4a83698c2010ed0a19cf901b7e0028a60ab981fea2b1072ec1cba27306ea42a8abc1d26075909dc296440eec9f17c41b7d074a85502a7c0a4a116b57b92fa4819694c04780aa842ca80afc02be60aef81ba63332e62a407fcc1ba1141dbdba5c43b05acdc95edca88be0283c06becbb2e5b10ac14a13f6e7f92c1202a7800b881fef7b311ed11d81b7f66e076ec2a77072ad1fe1cf90ac1075c800aafc19f50afa82bee0a6d41ffd0b2a8287f074f460af802bb80e85ea0c2ab10aab50d03854f438c3949f81b7e076dd4c83b2e96010aba83ec1e2400cb82caa06eb41b7e0a327b62627c076d5ab1bf9ec0bc4283506bd0b942c91ec1d252721ff92c1c96e42b042a71002aba0a1e81fbe2a508197f072b81da4072bd4e02aa8006eceb8ca89981cf90a1e41d370b1941ee1)) (cond (Nat.blt j 42) 0x5ce028730a2cc02d4c941362a6cb53a065b2d4a810b0a43b258e010a0dc0341db60aba8cbc2d3b0ade0293a2402e1d5412af0ab8e9b214e810b0942834066c01efe96c852a05bfccee1d6d02c10a2900242b79201db3066ac2ae532a07dbc28fd367062ec2d360a70ad9cbacdd4be48f01c680aff92a9584a882abf2a90a0c419fa0b08a9b61ce8106ef42bb70a2a82ae00a8d2a76dd681002d330ab88290c9c2bbf96c875a069b21d68100752110419a7064982ab30a09c2bfc002abe32307da029787790aec428a4004d0ad81da70a3a429ff07a0b0d01a3f502abd0a194c891101f6732076d0adbc37fb082b6b07884292d3662fc14edc00aaf0c841f660a5c1da42baf0a28800adb4f2fe0aaecc801f6500a95240429285b57f90ada050b3882363077c029685af0e000292b0b4a82ab907b0b0c02c34322067a82cb3096b42a2546e07cb5e0028680a1d028724dbb8ca8fd6eb214a810b8002ab62fb07d81fd6e721ca810c36e54a0163d1fd0a1912d000b0982d390aaccbe01f3d008742705fc462f50b48c1d42c2d2aa142bf10afbd488e9c2cc2cac4672b2bac872a041db14b100a971604c88286000a92100405a90a3f002a548812f00aab4bc81f3763a952a058ee54a812bc5615785a10a7dc0068b02c250a7b028340b3841d74342bfb0ae841f340b4b02af20abb82aec3641f5 (cond (Nat.blt j 43) 0x13a0002bbf0adbc2b6d26e06ae59c81aba3c28e1001b8c07384cd81e240aef837a36ff077889fc1bad6e62b806dd0df81df80a3b9f94006d2c1ce033507794d801e230aef42afd0b5e02d764370b0a8287937d0b1b830acade8826fe07784adc1bac001de606ad1d8c18b0001ac2bbb22ab87e42b041b6f077d01b70001faf07fc41b270a4f418fb0b1c82b652ec077f41cbc55d85ed168c1d6507598af8286b0a9cc1f311f6066a57f1cf54c5d02c10a2915b4bcc00ae94ecccdcad91c4286b5390abdc00afb4ddcae02bb60b0fc2c3d1c193f101fac0a4e818f8077e82ba43282790b0ecafc1fee0b1bc19690e92e94e7c6db75a04b9c1ca9a6d853a041cad072890f81bf70ac8800aecccbc8d81df7db8fe7b0429360a9982bff0a2d02aa60cb8428041eb5002c3926d0b3b82b200b4a42be70afe42bb0072ccca6cb83a049b9084ffdad5ccc287b0acfcbb02bf22e5737a6cb73a0402dcc9c10a1ec2c20182c66a65d43b043324365076d028722b5547ee9b21ce810abe5cc9bb01db5001fe22e32b35a6517320a040006532104ae81d337a2016077b02ba60b58c2af23370b407df01af40a4a818e80acc950778019b8381dea072a40372988121cb5636f0c2be40a2dc2aed5e896cb75a05dfc2a3e181937075a02c2d00650db42aef33407de41af13b37230b580707c842ae9727 0x10a7c01f380af882d360aab81e340ada04074f81f69f214e815ac0b1e853200b19800a60afd81e3c0713b71429fe0a7f0aecbe41e81e300b2b568528c28ba32836a068a029ee07cd82be40aef82d36078e81dfe07888dac1cf923b07dc82b6477a4a0852b40b069f614e810610b1dd6a4bf4c5d482810b188006d0a2078e02cb90afc8f842c29281a24337078b0296a077a860b0d41b600a5d81934062b02b7e327730101c6b0b2ac1a6f325071b41a7322e078d81cf577a7ed06f126077943068b41df606bb1edee5790ac10acfc02ed0f57310acf80068841e2907f0afbc30b0c9fd828ff3af062a4ef8dc8fd4ea01ae60a2ac40a2d42ca018be12b96e42b042b3c00e88ef02ba50adf42b7b07f8cfcc1ae46c6b43f69960127ba6cb84a076bfae68167d002c20064079078bc2be93b83be510f8bd0bc9344db0fb57077841cec3420a2941c720a1fc2b7906cedbbc1ef52e6078841a24001e02be82f1302c3b581ceb3b706afcd801e2e0b1e4600cb84405bb5dac2b7700b84030428b40b0a418e4064a0b62976e0a3da972dce813a56ed96cb72a041b7a06ecc1dfe079983002c740b1d81cd13b206ae81e290b2a82be32a42a56eb06aec1b79077f41e65081bb227b2bd3a30a3cdfa82c260adcc2b71270676076d5c8400af881dbc00fe875042af10c2c24061edfa01abb0a3c6e5b9cac1))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x419e50b2ec30b1ec2c710e00a5902b7a0adc8182196db75a0428e5078cc19e3002b7c3e10a0981b7e4600a7882d02a340add81e320a3a019e207dd82ae60a4802dc50a4e8fc000b0bc2b7b3e00a0941b7d43f0a7840372d4c1065c029ac064f82deba6cb85a041fad060a02b73063b0d802ae30b19028fd0b40a8c42b02937078bc2b4fb42cb696db52a0428e4066f803f3581e71070cc19bf071d4296f502c740b188233e18196107fdc18260a6a4193b00fc81c32066f81c74063e02cf10b0a82ce30b2ecbc5cdcbae972e0e810aedc03b2d0c10639d1e91e0cf82d640aaf828f40a6982b7836507f064e0e84f841901e640a3b81f0cc428f6063f02c7bc87d42b0403c2c3d3ee441e6c070b819ba071c018f41a3339335081eec0aaf02bb4102dad62e073897ac29a4002c25401f632b607da41db108ea028e1142dbe202b650a2ec007fe81db106dc82bb000cd82c233f21c50a531080423a507fe019640a68179c1dae3270a2d08fc19f233d0a3b800b086e994ca410a2f028e24230aeb82b60077e01ee60a2d81ca92f506dc819bb07ba81e220029330a4b467b47b70a2d41ff52ba0a9531804e842afa002ca63300b2f82c6e3b85b232b0a2c402e1c8c1feb8729061cad02c10a9c81a27531720b056f978c03b90c1e3e0708019ac36d0afe0293c36c2bd2fb07c0b2bd68d29428bc32a (cond (Nat.blt j 46) 0x419ae0829a34332203650afdc1f37001f4182a0aca020b4dc1960064c4ccc007c071e7fb720241a9dcb7a06dd3202c10003e1d1410afc02df11f9535073cd0b0fed398297c0ae93f21d024107bf69721ca815be064e01c72001d029a95bf3418b3066ac18e50a79c29794290819a4065c01e6b13f062a82bbb00c00cb875041c8ce65b6dca8107ca02b7c0aee02cb97b0001c029a946b065ec29a55bb242d220b2a0c842e330afe42bf30a6cf2e1c824107fb8bec1f2a7715293210b3b428f812e1f1c2c1071d3fb71c241065a4197d2f4001b01f271429630a4fdbd5085ba8ccc1968067cc00a6810941ea40a6e81cb5078982d350a6b8b8818b42fc06cdc00c1a82c2d3bb3b206b8028354240afdc19700a6bd1ac1ff52e1539742a042cf7001a02c3d0a6acc0ab07a8428330b0ac1bab065fc2a3533c3200afa429bb0b388d9828750b3d865e83600b1d0dc039c1e3506af80254c841072dc28f236207de82b7c0ca9318042af1629062065310804c65c82810070a60b0e018c29a6079f02c262fb0b2f4d8428700b3c4282e06e991a029ea0a8c040b1dd4e5d4a8106ae0ba02aed0a49c2faa76d4a810a4c01ce9001802c351028c282b065dc29b30acb429a3079e42c230a59c2b7d0abcc2fd4a5d06810ca9528040741e78070e82c320679880b7bc2b7e3e31600a0a019740a6c04 0x10a8a82066f41cb4079c81dec066f029fc069801e761254b82e9079c000b60a7ac2c6f07dc42c3907488e0a8a4296742e0b5b3fae5d2410b3b41f6c0aff02ce13bd4b20b5bc1bfd06698192c0dad5a85a83fb7212413272ba0b28c293f0af9c00b2fceed2c01bfb06c0b30ecb968057ec1e713b7063c5fc419ae0b3e81a620aef6576dca81002c029e90a7951a81ee90a7fc1e6b0b5e829f30acac29f518287b063e49e01e25081f690b0a41d2056e2e1002b340a5e8de01be076c233002b829e70b4f0c151a41ee70a7f42b330b5e029f10aca429f30a5e42e2610025949c1073ec1ceb0a5d02e270ada81d610b09b2a7612c107d948f4dc419b7002ac29e00b19029e44a65f6066d8cf02c38063d01cf707c9899829b0460074fc8b4dc02c2407d9000b4e0da02d300aa0a6fc2c63117d5b0b0dd7073d82c7d00b9743041e7c0ac9029ee2644829ae290f81f3022b0b0881f62370066e419a5cb7f84b041bf007294193c065accf800b1982d350600a70a1c828b40b0d01cf3102c7a06faae1f10ec13b000ec433041cf307db000b4c8d842d2a0a6e42c3d079dc29e94a5073c82dfe0ad8c2bfd6a407cf5a881ca1064e0196733a002d290b4c428ccec2cfd6420a2c0be8e852902c760a7a0000da9730428429b65ec482c2e382c74079d029e62803f21cc107af7b67e1ec10b1b836dd0a01)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x10b2802e793828b20b1d018b80b2e82db107ae82b620a8b019305383750a1f829b007e72917553a952a0430b3e829ed2a1071074c81d78b9c875a041d2f0b58db8db881ce2167069b800a7e42c7d0a1dc2c230aadc7dd7bc7e02d6207c95b8428792260748c1ce1069b4007c0e30a7e02c7c0a7f054ea0ab882c700b2d82a284e437107ac01e9628287a0cfa01ec1d330b1882c3c6e307df1b84b572b6e5681078dc020287836f07ab838429f60b1e828740a7e88c9ea5df95fc2c600b0e8dac1f7a06b6bf3ab3aa241a71078d818f2b65d681002fc2ceb08de0dbc2d670a8c8f9c4f800770be0a7cc1eab0754450a2a42077cc193c067d440a8c41f750b095ff4c0a5a5aa5e98007aa81d021028a80b1a82f429f20b2c02da70a88819260a1a01d2707506fa48b9e941e3e43357b0b7d81e3d0b0f02c365b307dd87fc50030a29c2c690bc0a7c42c7534607fbc4074a020b2bc1e7b0a885ae9af02c3b074b15e9e9003a507fb820a2981d02ec29f006ff818fa0b0f01d2b7a3069ac1eb2066dc18f16a60b08800730ba0a7bd0c9894296b0b9ec2c670b18cdac28390a7f41b01936074e0007fb01c82e429ee066fc1cb6065b429fc06988282e078e8e9024316240a5a8da82c660028a33e5078e81ce30b0c41eff062002ce30700b70a7b02c7007dc81f700b0e82c300b3bc1d230a5a0f42f 0x1077c16e42a340a8e1ac9aec197b6f407ad8045406c201feb0acac2d2d3e80af9c1d7c0c2a335a30a78f1b61ce810b6d4030181206706a068401c41d7a078c42d2b18f98dcc2c7b07fa42cb907ad42be542e0abac1df06af0658029b10a8d5ae1b856e7275d4e81c6d753a042da80c63108050c1b8036a4c60100185706b1c5062181b0d0b4982d2806d80025d4c010a6f43a828bd0aaa42cb30aefc1eaf0a8ac1eb26f52740c65318056b71b6a5681075c80081941ba100206343b0019464c189c0631c1982dbb0b6d42daf0a4e8e90f995d90ad4b82bbc0a9f81fee064882a260b489bfc2c726fd0b9ecb84fa49bd6a41c26075bc18b8c65d43b0509c319442016fe004541e3a003556900099070b0071f7820b6d4293437e5325290b480801d3df181b333b40a9ac2cf9063ac2d3a082a2d0aeec18ea0b3fc1aba01e39c3da141b323fb070852ecff118819fa3b50a9e02d3142d07ed8196406ea0342c0da8538041ab80ad8c1d29074841a2906ac85d8061f965b2e1681073fc1ab00056580a6b02e4fd828ac0b3e82ca2feda849041d70522014f82c623390030b8d40182caa0094a50090b5d40354dc0352c803428e300c4f300c4e900b4ea00a4bc00b3ab00a3e60090aaf80252fc02118c01d1c00190c40150f00112e000d0c00082caa003a02d7e0860b8d13f02c2b3220028039c29fc) (cond (Nat.blt j 50) 0x10095323042cb817d47e078edd9829b8070066ac4fc1cc7905801de517f0759418fc4eb46f001a02ac9079102d0a07b07607c142918841a3147845be01db14ead9eb85a041d634a80778d4cb1b614e811be06c0020734a70020b6a800c18d1d400d1cc00c2adbec0094c0007006d0ab6c1cc1f02b4e7c2a42c82f621fd482d741ae1d482410ada44dda8c1ba50b7d01801dba063b41d3a4e000fdca405083f72d02410a8ec7caa72d4a810a990197d002a1a5c50a60680ab0ad06e1f8342d6d066842d6f0b6c82da81f70b2c42a7b0b2a41936066a029ff0a7f54ea1ca8106ec81ba00b7bea72dd681c6da53a052e41db3074cc0141e003f72c41003481a740020b8a40401942801bd3941d6c0b4ec907dfc61f2142d65073ebfb2d5241fecb40904372d4a010a8b800710ada42bfd0b5f02a6f001c4180b0776ca07b0759c2d3610182946e060893801f7a36c0b2c01d6c0aea13f5b9d0f99c01902d73065d11bc1a4372dd601c85e42b0419bc073cc0288601f41b5d0678819354fa102cad66b0628c36e14e010a7b99a01b7007fc90e419e2075c819e3d9ec85a040695081e8ef42826075c01db143706db80142ce100506543d004067069d400c1982ab6002065071fc03c1881a81b41ac1c42e610b4c02d2e0abb893e947807fb02cbc07ff82be807ae02ca40a8d818b2096dc1ca327d 0x400c2406071b400c2a03ac1a71003499004202e418001028c7600114980101941dec003064072e0010d741a800d2c000c2b538000c3c41be5003702d00102a82a610040be0e9065ac00c2f42b2f0024a80040ea0bb0780a60b60e60eb075502ada0b6ac80b19419ae16a066fc1bbf065d12a367add681077800083952222001881901801c818c2a429960e40e15c1cc28c032e1d81064ac19b3cb7ed4b041dee077bc2cf00b3c85f18b02a340a8d81d6b0b8a71b6e1681352cc00e00bf0e40bd4c384d0a507f06f441b82cc2da40b6987f48066e0606ee128539da0729dc843fae9a014f24f1067a92a81c340b8983f725a014e0c9db85a041c2b077a92bf1b6e0e813fd001e819c1b02e82a31077d87896a02ce9da8fe4b0400ad0780bd077182cc1f81a990a6068cc306ec42a2f))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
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
        exists_eq_left, v292, v1147]
      cases h 1 2 4 <;> cases h 4 7 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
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
