import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,true)],[(566,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4d00ecb650402c0372d84100900cba610402803f2594100800ec9650400f200eb9610400f006200cb965040088003b5f00cb9630400eb00ba9620401402ea188100f00c98610403439402e6184100d0e300b97610402c02a5d8c100a00d87630402002a1d8c100600a87610401050098765040000000f04000007c1009876304000000ff04036e558100000023c100cb955040000002f04029d95010019c03990d410019403190d410018c02d90d410018402990d4101f00964350407402190d4101b00654370400ae00a63210400ac006532004007300b432404007100a432404006f009432004006d008432404006b0074324040069007432004006700543240407c0318c4c101d006531204006300a4312040061640190c481019009621504007d009421204007b0094210040079007421204007700742100400c198019041c1001ccd006421004007100542120400730093215040071009321304006f007321504006d78018c8541001adc0063213040069005321504006706300432130400650610043211040000006f0402e580c100e00a6303040300194c1c100a006530204060028c814101600732050405001cc80c10022c044400632050403c000043c1006320304034028c404100b007310104024018c4041007005310104000000cf04010840810000002fc100000ef0400c841c1 (cond (Nat.blt j 2) 0x43aea62010049c36ea6201003c0372e9e01003b8372e1e01003b0372e1601005f036e61601003a0372dd601003a03725d601005d836e5d60100388372e1201005c836e61201002f8372dd201005b836e5d201005b036e55201005a836e60e01005a036e5ce01002d837254e010059036e54e01005a029d94e010058036e60a01004f836e5ca01004f036e54a01002a83724ca01004e036e4ca01004d836e60601004d036e5c601004c836e4c601006f82a50c601006f03610c601006e82a10c601006e025d0c601006d821d0c601006d01d50c6010049036e48601007c032908601007b836108601007b02a108601007a835d08601007a029d086010079825d086010079021d0860100788295086010078025508601006f821508601006f01d508601006e82d084201006e029084201006d821084201006d01d084201006c815084201001d003fb714100800fedb50403003f72d0100400edba7040000009f0403b6e94100500dcba60400b800ecb930400b60b300dcb930400b40b100dcb910400af00dba970400ad00dba950400ab00dba900400ac00cba960400aa00cba910400a500db9840400a300db9820401003aa61010000000fc100ca98004007c00db97604007a00db97404007800db97204007900cb97504007700cb97304006f00c9875040000005f0403b718c100f00fcb65040 0x11faedb6209040372272ecb6209040370cba620904037cec9320904037a2adcb93209040378fa93209040376ca93209040374cb73209040372ca73209040370363ec6320904036e361ca6320904036cf65320904036ac653209040368a653209040279cb97109040333fec6109040331224edc610904032f232ecb610904032dfea610904032bfca6109040329eca6109040327dca6109040325cba610904008ad003222f4266cb9610904032023d23e9876109040330fec310904032e1efedc310904032c23ecb9310904032aea93109040328ca931090403262bbfe631090403242b9fc631090403222b7ec631090403202b5dc63109040088e402fd2b21eecb631090402fb2b0fa631090402f92aeea631090402f72acca63109040088d002f42a92b4b963109040088cc02f12a61f998631090402effc531090402edcb531090402ebc9531090402e997531090402e7f6531090402e5e6531090402e3c6531090402e1a6531090401f1cb92109040274ec62109040272ca62109040270ba621090402b8cb321090402b6ea321090402b4ca321090402b297321090402b02a1f6321090402ae27fe6321090402ac27dc6321090402aa27ba6321090402a865321090401220dcba880401b20fdb9880401330fea9880401310fda98804012f0eda98804012d0eca98804012b0dca988040129)) (cond (Nat.blt j 4) 0x1012d14c6582c100282086582c1012c4c86582c1001ea12484281012ad4c9d82c1012a94c5d82c1012a4c85d82c100eed294c9d9428100ee5290c5d942810128d1d0c85942c100d87fb729a4100bd7fb6e9a41010f0ebbfb2e5a4100de0bc7fb6dda4100ce7b729da4100bb7b6e9da4100dfbfb25da4100df3fae5da4100de8e8bf2e5da4100de0e83b2e5da4100ddbb6a5da4100dd3f2a5da4100dcbb2a5da4100dc32ea5da4100dbfb2e1da4100db7b6a1da4100daff2a1da4100da7b2a1da4100d9f2ea1da410042ac00a2b800dc986040246d40207a801c7cc0187e801488c0108b000caf0008af4033a33b361cb987690402eefedca590402ecfedc6590402eaedca65904027eedba6590402f9fec96590403e3335fcb96590403e1333ecb9659040331cb97539040329c9875390402ececb652904032bcb97429040329cb95429040327cb97219040325cb952190402e2cb652190403f03e1fc632190402aefedca090402acfedc609040260fedb6090402a8edca60904023cedba6090402b7fec96090403a1feb960904037f2f1fcb960904037d2efecb96090402e52edcb976090402e4cb876090402e2da87609040276edc65090403732e5cb9650904033a272edc64090402e1cb9540904026eedca309040222edba3090402bbcb97209040378fec6209040376266edc6209040374 (cond (Nat.blt j 5) 0x402e8a87b63b0402e6a95b63b0402e4a85b63b0402e2a75b63b0402e0a84b63b0402e787a963a0402e575a963a0402e384a963a0402e14e0875963b04017e849753a0404bc879653a04017a849653a0404e1547653a0404b9a4db92a0404b784db92a040272a4d962a0404b6b94c62b0404b4b9ca32a0404b2b9c732a04026a84a962a04026874a962a0400a174a832a0402644a4875962b0402624a2874962b04026013f854962b04023e754962b04013c849752a04013a849652a040137859732a040136849732a040474879532a040132849532a0404ff470879432a0404fd759432a0404fb12c849432a0404f9749432a04046eb94ca1b04053b52c632ca1b04046ab95c61b040468b92c61b0404eb425b62c61b040533a32c61b040531732c61b04052f520632c51b04052d932a61b04052b732a61b040529532a61b04052732a971a0401f187a961a0401ef42e874961b0401ed754961b0401eb752961b0400c3b036e0ca010079d3ec39e0ca586c1007953e5cca586c10078d3dd4ca586c100382125cc681003820a5cc681013c4ca5cc68100fea1e54c681002e21254c681006e53ad4c9d86c1012a0feae5b282c1013991ed8c7282c101394c87182c100fb61da982c1013824c6982c1012f9cc6982c1012f4c86982c1012e91bd8c6942c1012de4ca842c1012d91ad8c6842c1 0x10189ea1f71ac101896a1f65ac1018898aae5f29ac101886e1f29ac101ad2e5bf16c1015a7b6fd96c10188b2e7d96c1015976dbb16c101ab2e5bb16c1016af72b996c1014ff6eb996c1017e32e7996c1014ef6df996c1014fe9f72d681014fe1f725681017b6a36e5681017ae9f6e5681017a61f6e5681019e17aae5b296c1017a2e5f196c10178261f196c101792e729d6810178ae7299681015bf72b992c1016eea36e5281016e61f6e5281016de976e5281016d6176e5281016cdd76e5281016d2e5f192c1016cae57192c1016c2e719528100dfea5ed92c100df6a1ed92c100deea16d92c100e8a1ea5928100e8216a5928100df95fa1d6592c1015f21e595281014bfb73d8ec10138fb6fd8ec1015f32e7d8ec1014a772b98ec1012f76eb98ec1015db2e798ec10148f71f98ec1012df6df98ec1012d76d398ec100d8367ad8e81012de1f72ce81012d61772ce8101595d76e4e810158e936e4e8101586136e4e81014fdd36e4e8100ccaa76d8e8100cc2a36d8e8100cba5f6d8e8100cb21f6d8e8100caa176d8e8100ca1d76d8e8100c9a936d8e81014cae5728ec1014c2e5f18ec1014a261f18ec1014b2e5718ec1014aae5318ec10078a61318ec10149ae5f14ec1006fa61314ec1003d6e329ce8101482e7298e81003c6e3298e81013f2e7294e81013eae7194e8100baaa5ed8ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1ba7c63b049deea7196c15c36e9d2010db754805d2a54e81b75c63b04cc021d4c601014dd3818a76a7b1ac126301a3a40fda8780419485344bd62a6286ab0fec658042c89903fb262015760fda748049ab69fb1ac10a8754805bb569cef53dc29d4c60100e9caf9237c4dbc03fb18e01257a0862262026326139934ff9a0085326042a1cc601085210804cc108499bb19486411ee1f196c11c2a1d4e0132500dfdba2ea3192c15b25e037332d4f23fc26122100c65250549eea3196c10a8532806e1718ec10db8548048d97ac4e036e1d6013f030c84d00ddc3fb2ea010fecb88057e43fb692010feba48043fae9e010feba8804d9876baba4c63b06e9f192c16ea5b55e522a0db874804f9ae1f18ec12f60a873280404f147a5e10686e617a005beea318ec1066429017bfb6ff2ac100d836ffb2a8100d9bb7ee628101893b7ea628100d8b6bae6281019f6a36e5e8100ccf72bf9ac100cd36ebf9ac101ca19eb2e7f9ac1016f7b6ff1ac100cbb6ebf1ac101c8bae7f1ac1018fbadff1ac1019a2e5ff1ac1017f7b73e9ac1016c7b6fe9ac1018b3b27e9ac101bd99a32e7e9ac100bfb6ffb1a81016a76ebb1ac1018b969f6dfb1ac1018e365fb1ac1018dae5fb1ac1018d2a5fb1ac1018cf61fb1ac1018c6e1fb1ac1018bea1fb1ac101b898d32e7a9ac1018ae1fb29a81018a2a5f71ac1 (cond (Nat.blt j 8) 0x4056f5780e70feb63805ce403aa59c157127e0e9195a1cd803b29941dafec9a043c836a58e015f2ba9ec6b04043436b73c76a0bf6c3fb2d2010bf3dabdab5aada9cbc0bb9ec9eb02ec39ae1318ec10b90db8418042b42bc85e909b07401ebc2ad70bc6e30eb73648fe7b2a5964100ba972042ea5d6012f02b06f32ec0ac0790ad07b07c5793aaca9e65b042ea54e0101ae40372a5410ee4733e2b8ca97a054ced329ce81a97e63b04de4d8c04250a00b0302c56a55e4a6b86b60e072b1ce98e9036a4ca010db82180403aa4d41ca9e63b055f56e6e328ca811e903b2a5824100a9603056d519c03fc3ab47a5b81473e734184ca46e4928b66c5a647430e941a9222f6e25e60682bb00fd4fec2983fb2de010a600fdba5056ad6d4f901ac36ea1e010dba8480436ea160106607164e955a91d07eda960904c886ca1ea596810a965380436e1c60166257c46a087532804de9f1c891add6edd2b001ca8fc0dfd1b95d16b2ea718ec17383ba009760304dbcddd7da1ea4ca8185a932a042a5cca0100b97310436e1ca010db8528047ec6e6e1f192c1b85c64b056e16c18c17f98d9d2594a81749653a04a8dd2a4ca8106756d3ceba7c65b0429d4ca013c027384a932a04436000ef95e8ea58e98e18d9cfc9e5cf49c41c612a5ce81cba9609072ea596412f41ee23e84a732a05a8169003194d41 0x5a86e1398ec15b7b74e63b04191da1c0a72142550c3f84a0c224074125dafeb8a04032a3201255c5c36bfade815004ff62f42c2786b3012a86e57891b59d19f1dc1dfd6e52e94e818b6726724722369060acd9418290f60e713d0f247767684ba63a05e8885b417016e6655aa12d8ac134372a12010a8410804c10facaf423230f42f90fe405a4f3800f40fea87c65b047e41a43e90013dd7bd0807b99fc04a26fc33d13546f66e4656744b20be4b80608c2fdbe1ff5be8182166c6fe361062b9da19e8eed34f657226f5803994d416af2a027e6711ec5a80d84108044b59f153bb3fd84b532a072d798ec12ea12d86c100ba8770402a1d001191aaa1ed96c10fda848042a76bf2de812eb0da75480406c3bb6bf2e2812f20eb0ee1e4011d1bb8cbc49d185981bb188002ea1081ecba96904c9404347376693aa0db7328045fd39003aea4415ff56100fea65055e48ef2df98ec167563d3ee3726e774ba93a05fb4046d46b3a00feb988043d81c43d01c0c77241e81ca57e803fb290100eca830403b2a4c17285ff0bc4207642a85767b01cdd8c88285ff9b84036e1d0100b87360436dc86015ec5e8b7ca63a048b12b6df28ca813b7011857e59e43d05f1a57b5371264ab974a63b04d9d5acecd8c88a49ccc9cdfdae1e3b506101d883a90d02e57955b9ae403b219412f9dafec8a0436a1d201)) (cond (Nat.blt j 10) 0x17a077a2271f33e13e31e50676ee1b1547210a04553f0148d48819d2dc3fb6620133a3386f510ef8f806a4191bac6a0cd36bb2e2813e71ad063f135a8776064a4d972a04e98888fe97ac077a76a50a9c6fc18004f946473f3e800a984105cb0185d00da8420436a106010fed8480423301c04f837543f67e6276257742252213b50ea854804361d5201485f80215048142641afcd988b83fd8bc78a16e98e81013cdcd4dc05f0b008542205db802a151411c510ee0361cca01323d8eb97a04066e4776e656400684ce9abc02ea1481019b54efae7d8ec146b6f2013a5af4d990c11f8186e3a6954c63b045c036a152011c3614ca0100d87540763b25681d8eb95a0763b2de8147f4a11306aa7a83a112e00cc85a01bdab404af1a31f553a16d0feda58057c16b4be0bd8bc89a1acc8c8e99cad1a0df1cd42a150201365549210a04ee0030201da92ec03fb2d0100fecb605eb9d915a53a51f01a4f1a25e87a177f6b16ab6a37357337315e400dc97604fc4ddc18393732a50690dc7548043d05a9b941ac3fd55d6f9a9c8881b1dc01902bd071174433432ac75e63b044b81805e76bfb1e817404ac0dc8748044884b10c87e65b0489c1dc4a01d804b34b17600680677a65614e14745e07776a96a367b3ea0620611dcb5cadca48370060c8db0183017a0ee1645bc0f93d147e27e0651fc67d6bf (cond (Nat.blt j 11) 0x4036ea0010660634018b43fb22700edba1054e0da17a403fae9410ba7328053c3a9fd8ec109ee8289185b3ad7660ac22e0ab015e95d802610c413b1078d84e63b043fb616013217e6754a62b050d367a9d68173e84d953a04e98ea9525cca81766015c9ac01b1600a843304f95bf088402a1910106294fb02d01bcc7b945bc4294b7af36e62525cfc6f46ec1835060cd69d68520a9754805d894e4e95ca94a56e82e9d52014e2753a60b069d718ec1219530a0767b29e817a5ecaf63b04fdc01c6945e5c8ccc96cdd2e8ca814bb011e870783e2008754405eb81bc02e10c4133642a376060a41d46bc1ac6c4036e10013617325f800ba740045fc5cdbf4cb16b612e8ca814b500ef0906a062a12982913d1edd0a8dd9ccc28c025d50012ed060906a86b01f4198f9e13718e8143862b014f54f0ee528c285c0638db899b59ad9a50cd8fdee1ed9ed08f418e13f9062ed09cfbc790ec6a1370ec1d95e63b05b983fb6a201061dc6a8a7233f81a50640e875480421d502012607e136a4a8115d6e98e812346f13a4cba92190436a55201077019b12b498ffb284241014c5023326956866a00dca650436a5d2016e62354f96ea1fb97ba63a0552e98e816656e98e8184d973a0436d502010646fd472a550241d8ea95a0405275223a346d18b7687363f12836a1d60117d00a8754046a836aa633631 0x4183e06808752180403b29c014bf00ca974050a2a5318ec1379377079130d8ec97a076bb262810fd0da8328049fdeb616ea528100a873104394187c4360dba75805dd08c40769635ec9f63b0559dfb005e67245e55e706590183d73d52c7f9077063ec3e1d9dda4192e12a0e5062bd8ecdd0fe08cd5b0182d7fb4aa1fb487f8ba19bd10687710ad5b07a177f5a063106b53ada7e63b0492a9d398ec106a00ea7350616e9d28106600feca50403b28c81060bc5d80329cc4106d4147b2b9ec75a0405bd53173e1210bc07f0707b00720713f30740730757f846b016f04802ec3b882be6654a073d06490a2c3614860110fc5eb81a4182a36585da74a0519a9d318ac1065a41c1fd01c519c00b953180493670630609018805b60fa0b5064d0182d0e80d9732804add8f9a811e5cd9fa2a2dd5281007542705485d82c10a8521804da418207dd5318ac17a33e64a80d953280402548401d9ec75a05fa3b1fd8ec143c01ba56a82941bdc063813c43bcffdcd9a91a14182606088192f4674694752327747723e13bd56777e4711ee0e34b157576656584ba73a0616e9ce8100db842043882bc39005a65a30a106b3cefd63330fed75804fe8806d7314200bb0b8d7eb94a05fa0676000eba95055b87a06d479d490784ed83ae9d201daeb97a047a8369cca0101af95fc2c82d5c84f07a3f472b631)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x4fb8ea00399514100dc84065a47063c9fc5fd57c84ada8d7d0329cca017696b85ab46b3e75790d97318053f8183f062bd798b6b307c4a03b27e128017b26c469066f5ef1d95cdc18b0062b0ced3c59b819b12f7129da4ec3b047e8a94a98036a10014ab13c16533d00db1db57e02062ad3e919849d1f9d89fbccc806330658818fe00ca977045d84c418fb7b75e0151913e0607e061cc8b8cd3fb194241a9c653a04ea9ee425d4ca0127c0e407c0e27ba5e95f97ea018b8581ecd180025cc881242ec182046300953260419b0261064ec19743ba061ccd91e857b1a85eb5ebd2c01e82ddd5318ec17b407a3a90a95328041f0025484815e106191f812e57bcfdea771d6817bb0849c5b01f01f402bfedfcbaa05f857c006241377aa4374e923d063b8196d3b3060eadd318ec16797ab065c019e0061d41873061c41a801d50dc185ba64a06176dd281256dc0164644c82a819934e4974c63b050c5fc005fd47a2a61625c4c067e720a4bc0ea73280418ea066e4186c061a0c4eb4353a73a50a706313e41112d0f82b04734697be7a82650dee1526122e57d75a932a04077e3e566685ba32a055b805f506584ea5ff04ad8a90ad40097522052f029828019de0619d0c0e8805f6062954b5dea9d798ec147227e13a3c4a1ddddf418bd7bf13e975c63b065d698ec14b20dc73280418e0066bc1862 (cond (Nat.blt j 14) 0x5ee801d4c48126337d1a700eb734045c003ad8c0101aa9aa5aad8746f01925566331064841a2806a95cc419737655e2065d47b99986a4f890914a17c063ac2723ae1a0060fc980da86c41e469363b196813b17664fd84a972a04788036a1d81060c83fc036e9cc16700618406a56a47e41b7063f15bc192056132c0688c1a29069f81aaa5bd1e91a47b37700684bf4bb5a100ca61305691eb82e018775aa146f46f019b9115f94b06ac7806faa16dcec185a973a043e8182d63c66c060f407e06a00da86380419b5063dc19fe069802a4842010d92108058800248408100a9324040364c9010db84080436a10201da9e63b0767b1ce810ee1ef0da910807fb1c424162f06082ea71c6c1060bc06735a96711869418ea563067c418e8069b9be97f4021cc8411b61712fe1391734f837473d06256c3ec0098211053bc2a0842015b600a8724054e46bc066e66f1b216d5418f32fa060844d403b6a581060a0f2a247f4a900b97350419f27f177c77a72176c0639418e306384e80db8dc003b14d41525067a53d69364ca8100a8744045a87ff65bb16c14ea43c1626a300feb6504025d4d0100753260401c8408176e3be00b9755041d4842010a8710805eb99f968e93654a81126018f838419283713654a93f36ea00fec650549018a5768062d4187fb74c62b0419a35eb42a36dd2813e06b70a9 0x1374135752960b05d770ca8129788197385eb94a043a148201183f7fb69da411a13690f2a7d8ec13313b8062ec00649802ea4c8133b066c0da00066883b6a1601062dd2d018a732d33000b3660ed754804d9fb7f2de8100220aa00118bc01c18bf0060639801418eb004063d000c18fd002066d80066e418da9830659c18752220e35222a033b32500b973004cf0185bd14dd1a418780e100185a90627e5b400b9737053fde8818727fd7f906599f3b73bf5a77241bf4f34ef3a9edafb9b043b65d20132c5bb67f1ac1313c9080df807fc5ff6e30699d085c679062819fc19b206b901ae2069ac7ed9cd885e91dc01aee5a37667b25ab56b00b653505520d8dbb4d951880261d4415a7565cb75219058b0dac78aa36dd681094e5e061c1aadabcdf418a00019af5c19616a03fc674061ec03b2a5410eca8480446b24cde8bac0064f01a65519dd32b354a973a04c8d7a819722e9443b6a12010eda54804fca976dce8100a5326042948420113f1948641434a8dc65a054dccf97fc02dcb4e88eaaa36d968137333c0ed8748058ea1f6d968133501acc798192f57033b065f5dbc766a67485db73a043b61520136eedfcb8a04e8ccddbc800c192f66e6700ab3706a427400f9c263f061999bcf859d418620a901abdf8419771f2061069c07818e1da4192572b068b14c0507e2f57fb3b2)) (cond (Nat.blt j 16) 0x41f41f1606bc41a233853ad185bc6fd8bdadda8c19ec0678018f606ae6177192812aa1b60c27643a137a3a452c6f03b40018fa16a5bf0740018ef7bf5346ee065d407ea3dbec18f8067917841aeb002063dd7801aea0678c18f1063b418f537b0c1c9ef54c9bb01973001eced863b23b414de9d7718e813b7070064e4032e9d414002e9d0815fc0018f06a1066f9906b940270069dc18eb061c819bd430ed7fc6b041ae306c571374060a99fceb97001c018775fe06b904063bc614e80dc0187007d42eba9fc6b042bfb7eea2810ad00187406d5b52e706afc1e819b837d6ef7be001b17e81ae008df0db0e9c70c07bc3a46ed5f1066d8073d3f087dc65a04ef02a02b40061e9cec1a3f06806706c5f63ee06af07b41a71068c8186c7e77a17614307e94d2061c4de0bf1106ae97b8ad018e74019b75fa3a72c0372e841063dbf2ea5a4136b3a337b31fbd9d21294ca81ba5c63b0436e95201a54c62b044365b87ca5b061f7296810a407f01952d0002994d416e33e91fc87ba65a04a9cdf818fb061e5ab0ca212a54e81ca9f65b040062b9ab4193436e56f33e6bd063a018e43e5380068bd85d606ab1cc4032594c13673ff06181dc0032580c15fc060e958819a95e4066841969062ac8fd9d9aa818b300d8744053ac1930749532a04182c4ee56a0095313054f5adc192a47d062f9486582c1 (cond (Nat.blt j 17) 0x11e9064e46c8fdf6bb25e810733383be621065b02c4f800668081b2c066fc1a250a6064cc192b064dc33f5268072065f4ef4fec07ac0b90b706e80bc599d0fc1b2d0d2ac18bb061e05f46bc9c2eb718e816aa067acacc9b09981977065ed0fd0acfe4af0eec6fc186f6e60c19a5002d5ea82dc1ecbbc727607c3222bb3ba224061b9b94ac819a44b3ec9f65b0418b81bd1ac002cdea02d4bb41b313e500953110418257b3702ea546017350658802a59441067f5ebc1b2487ba63a04bf0ad47f8ab06e12b469c18b301e8c2d42b82bc2d01aa70b30b063e43606c901a5406aa4193f29cd90f08a4f067fc19fb66206c88fbc72019ab184064ec032a59c1fca971904c062ec1c4ef800ad63b06c85f91e91cc5bad3e578cef418b63e847b4770642ab06acbb5fe9ac10a75ac3af0619dae9480197b01b9ce7e2064d800a7064e50d81aa306bf8cc83065b4d1c077c0a9060c81b3b067e98dd0bc1afd06295a8418346f5064d01932061c10ec9b1e812dc3a19cd3d419683b92f43e4062c81851dc1aceb018646b74fd065e0077b0ad0a60a70ac0a90a80a506a84193772e43400ba976048806067d98e4f9819f206be58d50b41afb00a96370402a5cd4132d068065a0ed6df2a4e81fca965904007f06bd818fd063ddd2e98e81ca7f63b041963331724064ac3729d201fca9609041ccebdbc80 0x106db01b6a067f41a630e477a22576c061a5e1ff428276065d55d83941a3b00b953505aa55850d8dd0fe998d8f5d6ea4e810669d0b807e806bb03d43cc3d03e419c192232d6a347b6bb06da419f0063b4184b06ae018f91ac1eb621063cc306d9c19fa0698038488819726c7f03889a49cd7fc029d0c4157253e068dcfdda990ccdc50d4acd8e819b7066951e0a8407e60f306ba83c4cac906ad86a818f1067b0a062d1b941945901b67063dc7a5a851e41920067b818eb7c1bba061898ec197208fe03a50a10bc1a3e2672206400f20f10f67e53656b81f85fe06d987a0ca9a811e019a15b052e2a0066d476a4431433183062a5c81bb819bf84ba53a05c23e1f82ec01f8c3c19f91d82f4fcea5718ec187ba95a0407e04732eb0b94600688019ac2a1003a81b7c068ec1a2f56a1f61e106684bc11cc00eb7be06b883a83a419e400ca93705c063dd9e11c1ac01b3e0c8b19f1bc01a39068b4196306c987c01bc6fcbb91c4021d0c41065f8d1f301eec3b03a01b3c67646e0678c18e0501b28320068b509cf065dc36e99201318d58bc19662c18e90639d0a8e991a92a470b46292a87f41020018ed23000eb6320418e317300f9c652e1c0361d0810fed748040061e81bcff800e00ad0d75328058875fae568127f060cc0625064f09d0f8819f03f2002f19a81b3006cb819e10689c2a01935))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1061f4183b74a653a05cd5e94ec01a3806ab01aa85776ef06ebd9dcbc9ce47b51804a87c01c198654a986c1068cc0065b4182e16013913b13806decdcc19e606791345ba41ae70b52b43ee067c13841baf2e006d90fb02e01926061e0183673300a760305df81a350a63ad57467473612763e0688471801d50c0100b75340655298ec1b7ca95a0401391340d1d1b9c8b01aa4004cc4e089c3e41a774376e6b75ca3b051c8013113013206bd5d3718e81070d7ec63a04da019ab77a069fc1a7bfeca50905b841ba184d732a055e8b8cca50f94a91a4cb35fb196810f20d7531804196f0003b18c81064a0784006e8dd9dbcc18ff00dca0304bac03728dc100da304041bfd01fe019351241231256b34ab06de51062b818b25f906410197e0649c1925468069d01a703e36b706ddd9b57dc19a43205213290d8740804c88a0075402059cc2acf890cd29818d39419007f51221203818af062acce9ac12a01b761f8297d0bf42432060842a88a483260048018aa5f3068d19a419a033966ffeca969041b745f47c18ad1418a722d069bc1b786b22b50818b772e06b067b400bb401842f01aa5d7eca5a042f295324ec101fbc3e83f03ed7b8bdc1a2f664065ec1b701f25f06daa928888cc821eea4e816d0bc3a01a6a141b736ad06788c9cac35fb256817000f90f80fd6bf0628802e50d413306a6 (cond (Nat.blt j 20) 0x11684e24af54a932a05ff40061ec036e1c814b2523068e8f7636390b906bb01ab487a954a05cd8ec9484ed9480ed00061e0ef41a300a60609c18f663906fac1a2200ca935043728c6010dca3280402a4c88106ffc0294c881070d01bf07f400ca4350402a50dc100ca5350419e200b9425052d35fb2928187dca4a0532e90fed878041a2c5f9d8eca5a041abd3a6728b85ca3b053c8006be01ae3067c41bb6067b41ab346106bc803b72841631633281c6c3380def418b4062ca1ee992816ac0689c0177061981ae006ac1fd418e462706ee419f006fed08c1bbb6f542506a881a2c06fe5d6e8ca8173a5ec0d8752804361c860162287ba32a05cac1ab4068899cdbfc1a364ea954a62b06e32a5681001aee060fc19e306e997881a7d43706be18a01c37821a30b05bb50f01a7a43f921a30b0419fd00a9427061eea5281002e0dfcc8818c1af3067c819f0067d9f742623625070c81c2c2f5341a2a001839060c4196d16516416637e067c419ef79bd0e9d3b01bba062f4900ba6330403298cc1066fc196d7ae4c1c6306acc1aaf530581923087410805bd41bb55af2f84731f31f61019a6749531a052917666068e56b254b186c107f0680a0021f2996815b3462068b9db40060c458c4f44f04f819e9062d41aea067b418b73760679d6502e01ae86ec4e406ec84068842f83acf98bb0192b 0x41afe002062dcf800062e87b0333d57d63f72f273070e5fa41b32071c41a600a8721805bc9e98034ed052062711d9dddcc1b2a06bc81b32775068f8186742e16c00a8544041c20064d5ce01a617a06ee06aacfc03069dd58c02ea1c812f05397272b23f106b3f301fb018b506d90a3b167406bbc9b9dc01b2f068ec36a1ca010da8738041862064c5cd01a3d77c6ea06a9cfb01a3b0aa068dc1bfa06ff01b2577053b167429068d43b6a1e0100da87204b9d4e01c8fb12a4372a1e01ca8e64b072a3d8ec1092dd4a14c4ba0aa8fac18c05665680622e73ea0018ac073071841b2606bd81af2068c81a2e66766306fd41a3853e2091c1b2a11390306d841a68069815944bc182d0ba93280418c6b41a63001a304ef4bc060ad2f80660068d41a2f06fc81a3106fd99904f538c18c7e8183c06994b4ee4bb06ae41828060a9b883b6086014bc62f00d87240401b206f801c3b06c801a2c06fbc1aec06bc18f41a325380ba72180402a1c9c1060cc192266506fdc1a2e068b01bf163f06ba0fa4db0af9c068f0d06888a7836630097543052cca9d2d9fc93a018ef068fc0068e81a2606fa418310648198c9a58e41a2e068a01beb06bd01abc33f141818a45c1aee95318ec106ac61ee95281ba9c64b057a01a3b00182d063f18fc1bf1068a18d41a2a639068881a2476b761e94ca812b0668167063)) (cond (Nat.blt j 22) 0x1061341b797bc57506dddee01c7e5b21c1ce60c1a2e068a81bf806fc17a0785c981a6b26953a5baedfc98a058e5cec1a3e0089818fb063cc8a0507390b06dd5ed91a56b81c7c5b05af0c1a6553887c653a041928064809acc26600890307388183406bd41c3a068f4906dcded16b98e18ea1f6d4e812692640088818f77888dc06dd418ac1c1b737b656f77406dc5ec91f52f16a96b1f894dc2068916adcb8fe19b0601d22206fe4606dc9ed55b9ebcad81c6d064d9dcd4d81b707b147c4bb00fc86505783b6bf22c1a7db65a043b69d201007f16063c41bf52205a6069dc1a7306280694196f772069edef1ca01af53dad896645771c67ae06d8dac15e96949883b61d60187dc63a05b981935069a479e1f6cca81721960b0550018ec57423c57323d001a6d6b06f66e4064cc1a65072ea176cca811e633b007d0e3c1820063a501c1b693ff069bd5f818780659dda81a737b472006af402a55141069a803d94d4117b2fd22a3e32e36a657f06ce524f00eba87805e8c1aa657f00eba97055b4ffc29b2a3d96c147e224007b880638ca069a55e0187206585d901a6d7ae6fa06addbe10a0bf422f83e93bf3eb6a206cd41afd7a03fc56b3fd4204233fe0051ed1c7b81a68577061c41960763069b1eb5be5bed0903fb69e0166a63606cb5485e81cf94e40187b402a5d14100406bb80101af1003 (cond (Nat.blt j 23) 0x41be10029cf0a506fcc9d42ac9c150aa24a77d56e00ba844053c41bf642306cbc1b3353c5b153b5af4bd0608819341a55fc009b49b8547306aa93801aac08187d06aa15c9acc026e1c9b060a206fc120a828447236406cec353a5394bb064d01932095ad7e97f11a46e4dd4026d189ad11ca241b3c6a106ce83471363064d5488cf06e11a0dd0026c149a8299024806ceda801b39091c0d881b2b5eb4ed1b7064d0dccced19c03c30a57ab5f24ec06ca8014a58024193c5ef00806dcc02428538802028118001c1fd0f80181f89e801c1f402a1d1c100507b00a87450400c9917d40081c65008ec193023d5e506006ea81ba67eb072ad78d3d42a1d0201749210a0524730638c35e242f5bb7b5a4dc63a041828067ec0064b5042c701ba20729c1a3b060bcd1d6e5ca41a311089c1a7aa4d953a0767b19681001c08d4192a2363440695b646e072c01a2a429641ba57e85a17e22e97a606e8df901d354a40087412041b7e0f45a1d95ec3b059f0ba41965001b48c819260699818291c02194d41541b7f7e05b8068d18c01c22251a81cac068981a3206e85f915f5e892ad3a81caa33ada8ec6b05795a842a1952015f2069c5953b0ec147557b578da7e65b04022b064808b44465401b7a7bb4e55b306dd81c7b072856d41cf653d87b653a041d29fec51090598d9856fdcb56ac022822922a 0x1003081a620030646ba0030631c7ec00c1b690033d9ec00c3894a40083856900081a9f98008a8d2a4008a6a00027d1f8018511f06ac819870bc066e7b6bf26c137006cb14fc1969ca9fc6b055f58b00101c65003071b001018bb003069f00081a7d009e02c49e91411f860c27f0304e56f1e91b900582cdd065e9b94da01970065853995d8193d625009e11276502c02bc4328391f0db92c11cd9d0dfccbc19773a5060b9fb8caff99486412761f996c15b8009d4e2736512d1e4dac50c193d7bb111c0df024ad3a20180ab27310193c00ba87505ee4206f890a018250153c9c4998d853bc7e41824)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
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
