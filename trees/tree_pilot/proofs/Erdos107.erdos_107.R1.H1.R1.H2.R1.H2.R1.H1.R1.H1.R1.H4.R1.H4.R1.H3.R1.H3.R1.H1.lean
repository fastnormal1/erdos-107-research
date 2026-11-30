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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,true)],[(566,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10aa00dba950400a800dba900400b500cba960400b300cba940400b100cba910400a000db98404007e00db98204010036a61010000000fc100ca98004007700db9740400a400cb97504006600a98710401003b719c100000017c100edc63040000009f0403b6d94100900cba660401c032e990100700ec96504007700eb96304007507000cb96504007306e00cb96304007100ba96704006f00ba9620402c1b402e5d84100900a97610407802a1d8c101c00a8761040684009876504060000007c1009876304030036e550100a00db9520405c032e554101a00b965304010036e51010000003fc100db9420404c02e591c101100b96450403c02e590c100000003c10087645040000002f0401d9518100000023c100cb9350401002e58d410000001bc100b9633040400318c88100e00c63200403002d8c80100a0096322040200258c8010060076322040100194c8c100000043c1006532104006500c4322040063009432404006100843240407c0190c90101d0054324040064009421204006200942100400600084214040780210848101c00742120406801d084010180064212040580190840101400542140404801508481010005421004048030c84c1010005321304038a0043213040308004321104020028c80c1007006310104000000cf04010840810000002fc100000ef0400c841c1 (cond (Nat.blt j 2) 0x7d4c84241009eb94c84241009e314c84241004bc372ea201006f03f6e6201005883faa6201005803f6a6201004f83b6a6201004f03b2a6201004e8372a6201004e03aea6201004d836ea6201003f4372e9e01003ec372e1e01003e4372e9601003dc372e16010069036e61601003d43725d6010068036e5d601005f836e61201005f036e5d201005e836e55201005e036e60a01005d836e5ca010039c3724ca01005c836e4ca01006d43b18ca01006cc2e98ca01006c43658ca01006bc2a58ca01006b435d8ca01006ac29d8ca01005c01d94ca010058836e5c6010058036e54601004f836e50601005a01d94c6010079c1d90c601004e036e48601005881d948601007a036d08601007982e9086010079036508601007882a508601007803a108601006f836108601006f02e108601006e82a108601006e02dd08601006d829d08601006d025d08601006c821d08601006c02d908601006b825908601006b021908601006a81d908601006a02950860100698255086010069021508601006881d5086010068019508601003d81d94c201005f029084201005e825084201005e021084201005d81d084201005d019084201005c815084201001bc03fb7141001c003fb6d4100900fdcb404006c00edba7040140372e90100300dcba20400bf0b000dcb930400bd0ae00dcb910400ac00dba97040 0x402a5edca6390402a6edba6390402b0fec9639040320feb96390402fe2f9fcb96390402fc2f7ecb96390402b82f5cb976390402edcb876390402ebba876390402e92b3c987639040274edba5390402ebcb9753904026dedc653904026eedb65390402ea2e5cb9653904026aedba4390402e62e1cb964390402b92a398764390402e22bdecb96290402e02bbcb9652904023dedc642904023eedb6429040266ecb64290402b82b3cb964290402b1cb95429040260cb654290402adecb94190402b02abcb96419040230edb62190402ac2a7cb962190402a5cb95219040234cb65219040228edba6090402a427fecb9609040277ba876090401ffedca509040220edba50904027c277cb964090401fcfedb3090401f7edca3090401f8edba3090401f3edc630904027226dcb9630904026bcb953090401facb653090401ebedca20904026a265cb96209040263cb942090402e8fec32090402e61e3edc32090402e41e4edb32090402e223bcb932090402e0ca5320904023c237cb961090402bdfec31090402bb1b7edc31090402b9231cb931090402b7234b9631090402b5fe531090402b3fc531090402b1ec531090402afcb53109040225cb921090401b4cb621090402aafe321090402a8fc321090402a6ec321090402a4cb321090402a2fa321090402a0ea3210904027eca3210904027c)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1854932b0400ee849752a0403f4879652a0400ea849652a0404623f0879632a0404603ed769632a04043e0e3859632a04043c759632a04043a0e0849632a040438749632a040436549632a04047a3e2879432a0404780b7859432a040476759432a04042e547632a0403f6b95c31b0400b0984c31b0403f2b92c31b040479b32c31b040477a32c31b040475532c31b0403ae875931b0403ac874931b0403aa872931b04007f852931b04046b732931b04007b859721a04007a849721a0403a0879621a040075859621a040074849621a04037a879521a040070849521a040437376879421a04043506b859421a040433759421a040431069829421a04042f548421a040431321a50b040063821930b0407e1658828100ca7fb6e9a4100ce4c9ffb6dda4100c8bb729da4100c8fb6e9da4100cf4debf2e5da4100cecde3b2e5da4100ce7f6a5da4100cdfb6a5da4100cd7f2a5da4100ccfb2a5da4100cc72ea5da4100d9bb2a1da4100d932ea1da410022a200717d0061b40051b90041be0032b50022b600cecc94d872e61da4100b9bb6e9964100b93b6e9924100d80cefb2e5924100bf0ce72e5d924100cc7fa1d924100cbf2e1d924100cb6ea1d924100cacbd7261d924100cbf2e5d524100bc7261d524100cc0caf2e59524100ab7fb728e4100abbfb6e8e4100aa7fb718e4100aabfb6d8e41 0x1dcafe3b040222db6fe3b0404ededbfc3b0401fedbafc3b040567b96fc3b0401fadb5fc3b0404e5dbaec3b04053ccb9ec3b0404e1db7ec3b0404bcdc6ec3b0404bddb6ec3b040539b96ec3b0404b9db5ec3b0404b7db4ec3b04052ecb9ea3b040531b96ea3b04052acb9e63b0404acdcae53b040520876dc3b0404fe876db3b040527522b96cb3b040525520b96ca3b0404feb97c63b0404fcb95c63b0404fab97c53b0404fd4f8b96c53b0404a7b64c53b0404f94f4b96c43b0404f2b9c653a0404ea876ba3b0404f396ba93a0404f196ba53a0404e4876a93b0404e8cb9e32b04046ddb7e32b040468dc6e32b040469db6e32b0404b185db92a0404afa4db92a0404ad84db92a0404bab97c52b0404b8b97c32b04047a987c32b0404b94b4b96c32b0404b2b95c32b040461b65c32b0404aeb94c32b040168984c32b04043bb64c32b0404a8b9ca62a0404a6b9c652a0404a4b9ca32a0404b84a2b9c632a0404b6b8c632a0404b413b98c632a0404b2b4c632a0404b0a4c632a0404f4b8c432a04047b96ba32a0404aaa9b632a0404a8a8b632a0404a697b632a0404a487a632a0404a275a632a0404a074a632a04047e54a632a0404e275a432a0404e065a432a0404be64a432a040424874962b0400f9854962b040436420876932b0403fe875932b0403fc874932b0403f7864932b0400ef) (cond (Nat.blt j 6) 0x126100a762404295042010db8748072e9d8e41547631a0471803301d09836e1ca011cdfc85d8c2815a4279ec65429042a1d5201b87c65b0402692616b45380a872180402a1c90100a874605ad5d2a0868100e8c2b13f50fc05ededbfcab0402fedbfecaa040322edfb98a040320dafb98a0402fedaeb98a0405e3dbeca7a04057ca8dcb7a040629a8db97a0402f0dbafe6b0405bbedbfc6b04062ce87fa6b0402eadbfec6a040633b9fec6a04062687fec6a0405aedcaec6b0405afdbaec6b0405bf5addb7ec6b0405e7d97ec6b0405e5b97ec6b0405fad87ec6b0405f8b87ec6b0405f6d87eb6b0405b35a1db7ea6b0405bbd97ea6b04057ddbeca6a0405ee87eca6a0405b5a97dc6b0405eaa87dc6b0405b1a97db6b0405e6a87db6b0405e487dca6a0405ab5e8b97ca6b0405e0b87ca6b04027edb6fe5b040569edbfc5b0405e5b96fc5b040565dbaec5b0405e1b96ec5b040561dbae65b04053fdbec65a0405a7a8db95a0405a5a7db95a0405a387db95a0405b55b0b96ca5b0405aeb97c65b040570987c65b0405aab9ca65a0405a2876dc4b040577a8db94a040575a7db94a04057387db94a040571a5db94a04056f85db94a04057cb95ca4b04057ab97c64b040578b95c64b040231985c64b04056e876ba4b04056c876a94b040534875964b040568532876954b040530879654a040223 0x7b6a596416c2c003b24d415f75231ddcd88d8872e1d52416e16a5d2814fb19082412fb2f70074202055b42a5c820126300eddaf0025d8cc17290a9732804bb029cbd0021508c12ff0a97548045cb87539042a02986a57a0bcd5a8623d5244968885d4c281ec65309040008754605790bbd59ae5f94ec14254ff08753280403ab4a11f61ba3c29d3c5187a965a048e525021d486010a962180616a58a813f7b75c32b05cdbb18842410db8528041dc03190941b85c64b042a5c86015e522c2ec63e0db754804037f4fb5973780fda878041d5b891d07a46b7b6a58e414a507900a9654042a594a0168d6d9a81b0b83b6a50e415a01d3814858c2c122e0610a9521805abc36e1d60122816a1245bd0a8521804a96e170cac110037037436d06b6b847c00fdba5053e57a5794a889f836e152010601402ea15c100ba8770445800666b34773e3514f5795784ae89e819002a1d0811250fda7480418769fb1ac100db43fb2ea010fecb88043fae62015e60feda78043fae96010feba78043faea20133d6daa06bc5cf2ea58e4146b7c2a595201218c428c1d43fb262014f53b552fa7fec6a0455b63f4754932b069f6d96810fa75480403b04d0c9288f1e950033b499fd18cc2a0cba94390558034a01efb87c32b043e0756b26400ce0f67c46a24ad51808fd1b1bf96b96a829c84201cba542904a))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x56bcf2c4b1de54aca809914f44c4757b0fa2e40f541c91af4a06a0bb0f40a96208042b42f0494018840417e50af0fb53f009641504031949410bbba8c65b0488c2ed9d82f0cfc2fc042f1267735376a56a133e33a0be0fd0da8748042ea1d2010bd0be6e5130fda9639045843ac3d4042b1038838d090367d67b36a76f53d53333233606b0f94e71a80872090e946d5b15ad12a2806b20687800e042200feda005be568803aa59c10bf0612c8d95b4ad826af61d01099da94e09a42f42f836a4c6010da96280402a58c410e15a9122eca9639056913c919002a4c0c117e3be0db87180493a7b8ca62a07a988424100ff4fd9bf0cf0ce0cd18a42ea14a010ee42a17963a3443f15a20fb3ef57e3e143e00dca6506e329d2814a42f3218c003f93300eb4275f33387a30db821804b8c36a5d2010da975804cdcccde898b03e1c8601b87c54b06e1f192c112a00c543707193b0ec10ed5376de9d8dc1a5600ef76bfb26814003f03ea0a50a62029c1f15a95d0f8c2901c036ea12010dba8780436ea160124c0ab3fd2b0629116d4eda9ec6b0403b18d4152f4ddfd8bd8b4ffc6d8f06140ca8c99157d489d000fecb78041fc80a73f96254772321f606b7438d4b429a16a592810fec658058a59530cac1018ccc89c9c19d3ae12a58a812e947e07621080403e06af59cbd6a8becbdd683b6a59241 (cond (Nat.blt j 9) 0x4029909411aa1efca6210904a91984019509c13e900652130448c3c21ee996816f0ca654290407ad4a83bf17a4b66e63e7060c82c4dacf8c4943cd8982c9980032a5d411e83fb1bd4ec1ec6fc3b07b1bf8ec1fec6309044897cd79d7945d9b9d9cc2e9c86013edfec65390769f8cac10da7548069f194a81a97c65b069d70cac1124097521804047a3b116c4a86b86640a83bfb190a411b4ba9ec6b057f8032993b0ec15bc00300fecb404a011cd4dd3e52fd1ed0f9f918f4ec8ea85a9ab58c58ad8d5b8c595485c86582c13b32ab2a72790d8721805a9d6f56dc8caa1ed92c15265e67f6ecba969059ad7d4ba8cb96c403f98d4126717b1e787ba64a069930cac1011b51ac49048c4881f9700feda204a2518c46be6bc6ba0614fa3a90da964805eb402a58cc1355c17a8dcd2a84d879404c03fb2901150f5c80499cd43f50fc60fe0a006a2755ac2f509bb81dc1f004652a80fd07f06206028b1ae5e71e2535066137872a30b04fac36dc820130b00e00feca6043e03e41ec4e1e94ab0a909e09c15cc4f403f28d4100fea350515a35a11242ee0ff72e25bddc6836a1ca010da871807f2a58e4100eca6104690ee0f896f436dc860152ab7ca62a058868c2c1010dcb984b9ded4fd4b5afcc06c0bd0f6102c02ff1978cac112711fa070fe562143843803888a43959f0d9404350ec0ed726 0x10c3fa1c6015b00cbfddb8072d42e42c0a61a7016f90bc38d90a8c2c132027c0d875180421d44201feca43904bacbc4efdbf9465082810018b80f107b01cf4025d08413bb6fc4675fc1ae6ac36967476c1a7241f61eea56816a5528cac12736befeca30904ed194a8c2c1419520a05d254868108741080403ad176087541805d6e8ca8175ba62a04025d48415ec3ab0e36b4549621a0404fa6761b1067060f17b8d8cc9d4f98a98807d003fb0d415f90f33fe00965340436a596016373a40f31b367b4bc5394548d59582727331e80aa0a972bb74c32b043fadd201388d08c08e1aada9c2e836dd06016dd2594a81b7ec62a05d2588681417630a0616e99281a65c32b045d0031884c1085410804187fb084241754931b04582dd7b0ac116800198701394dd03986dc5bc3fae1e01475009642704ad9ca4fa05c8fdae3b2568116a954c32b051b99ecdc804e24e036f179007642004f8819c6b54bc032e1d4123b1b41b1feca63904032994c16c2e994a017058c4cc4d8577867313c974c32b05096e3b25e816fd0feb858044dc04b7362b9eca7a050e69d30cac16836e1460185ba74a0556f73fe01edd2c83f4fc4fa4183c6be1a40bb22f3750dba0fcc2f19a929c7cd8e104791a52d1634632feca729053cc2e0ea804b03e71a24be6ee3ef060e82e4dec8b42f42f970bf632e990a41)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x5ead38964ec0fe8728044a1f811c61fb2d281016a0036ea14100ba8720418a356d381c97a99a0029d8cc11a347a00a9603053bd39d873e47b34ce4276273c7a01334e5064a04d1ee90e4d9402cce1cedd84186006f432063d0995191183b1be8ec10ff1206ec6e422a117986807749630a042e9d02010088018290a20f6654a32b04dd43fa1d201077011dd1d5ec8dce1ee95281654e32b04c8c00f91dda466e97750f443a015d40261d4410fd1830f20f56e7219630a05d99dc83d90cc006142406399cdd0d8ef1dc4865942811bfb19424110f907a018e80018e91fa0975328043bdd4e982c14313b776c219530a0407f8699905b01e56c83b837265bc2e93234b90b30b20ba7548042cc2e07d43c83cc07a260fec18bd38025d094107b060a1bfc1948b4058fe418bb0da9328041868063fdec5eb56841d451e11c18a477f7a711bbe16ea528152f0b64615ac07c0fd30b8dc99c8018d2a4ff4eadcf819a5068c2c1060069079014ec8905c129c07ab338372ea592416ea015840261d04111bd8e47f975c32b04e9169c4fc7feebb25e816e60d690056932877d0e701e81e9018f429c903c835be32d77c0f300eca6404ae1b6f12c000a64310402a50c417344a35646ee01dfc18ef00a8753061d6992c1875ba4b054f16d880018ef062801b403b189410039cf88c759621a052e42e9d4601 0x4361486011b7d8ea95a04bb940018e543b7647e017000c9633045b1cc42ed1f819600a71ed6336e51ec063b16d9db500c02ea5c0163c5f83693a32e1060b04cd8c05b468c4d1dc05bc4889d85a01832174173539170017b45ec19c1a10e1d85ef45b59ac7ad8c50c1ced8cc2e51f1eade95e84800ca965042c0da5db83a803b2e0816251eb00feb8404d721930b058c4f17987ba62a046c43e82dc361d06010bc3be0af13e06a017981801847918a9af11d419371ac12b62812c13d76826e1ab23e2e30ab0a62599aa3b25e81d8ec97a04ecc03faa1010d87548041820fea642904a8c3d41825017811bc19310781be6b673e00edba1046f018bc12c76d0e862f33c2a76272b262116f56276146a1a414af003fb6101016f42a51b06e818ba064b81d4a76315d84d00db852044a48e5da93dc3958b0ce4a91ac86e9890abd7f85b14fdcf919c68763ae5e812b80fed858040062b802a594c100c9653058d56ec03b1954106081e99df3fb14c2417254201301d1d8cc1ec5db4b0028118c6c56a49caea70cac11bd0da9218048016c5907d4601ae062b81922069060ecb578301a0a77709eb51c91b8f12f239765137061c17fccb08b13f03d48c8194ae04d8077607c11da17f8cad0ec03298cc10097212044b0a84007943c4b20cfc1bec24418801ff3a31233c0139077064bd18018bb) (cond (Nat.blt j 13) 0x17ec001938633062f418bb062d5f064b09f95a819303255fa21ed47066d55f95d819717ed060b446776753ae3ec7eb574066fc18692879cd92993d4ec1fa6543905e850a018216af001935062e018b27018ba064a4192d5f715ec845737ea0ba9548049e95e838c3ed2f94d159937f55265f06f16330720ac00a9651042d82dcf8dfb1f986f55bc6f818642a14255d8018b5590bfd5a0aa8c9019e3061c43a45eca955a9f84ea03bd9bc186152600193162c0648418b60649419295f3062d018ae6158cbf959caa55ac18363232770f84bb065f5fb877ec00ca9670451c80b62fe0609c3a1c86014eb6361a5061a1de86c86fdfe86a939cac83061b83985e04f8a899b959d48c8d4183ea97c64b040064b418b0062a94567060c83d12dc19797e800ca93705fa418b100ba93207fb2a4e4109dcc18fe064897b09c15c080b90018ae067a068bfb18424100ca6310538dfa1ff978c19a8065a94c61b0763b2928100ba944053a018210019232695695350ea00fec65042a0bc1fe46b52f85e1db5fb45f52e8a9430605e063b63927e87dc65a044849d001a9d8eca7a0763b2de8117e17f2713aed87e65b05ec3f9950a41538b7c654a041826017d5dcd70e14a41f26eb46043863b7697637e5673187d8b9c9fddfc4c56994a18f44cc9f403aea5c13e75a1060e92953e5eb8a8c3c4a82e32a5681 0x100cc829d4860153943700197c6a74f20b92bf7b500c531304187e724062d16edea14d56accd5df00194c0c12256ef6e3a8dc65a04371952010a85308042a150601541630b042a10420162afec62190463730a30d4fed853904dccca4dac2b1680c9418ef003b6152013e17718a8157d325063b0c880066f5e85eb4cecda4182d6e700196d22667832f0aa2b077a527066c5af9fb818206e276e063b818e0062f818bc062e0cf69d6d92c146a690e8c8436a1d601daec98a043b69d6010eda508043fb6960143100a850205abc18a3630574fec620904236814d8c182e6be00cde1f718a81103b61d20101ad9d8819b033d364edfcb8a04cf828c3b61ca014a900b930305cdc06676685f926900984210418755fa062a418ab062b4187f2a1d6d92c11ee0a85108050c0183913d10192633f0a875180402a5d0815f81257f7007cdad01878427630a04006594e7e612c2ab57b577106f89333067d818a45c1bcbad0959b13d4187e061993e47a2ea7192c1a85b64b05ed0057c06194186b0679c18274ec066b9ffc197e00cb631053f41838067813c4196c3f9060f036a0860152252ce8fcb4a05ec3f2ea5a4100193d064ac490a8d68c1976061d93c55edfc93a55dc186632f1b31b67a80e3060a018341b84f500cb65304afcb82ea7196c17ac1e7a87b65b06a2dd5281061a8ab0abd5d418f3)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x41826652c31b056c801d484012213a0062e16ac00689019f27200097637041a62060c19fc2a1cca01060958915a0d0ec652804032d95c11dde4fdc18f3063ac1d81837060cc186f060a51f8196d0659cced899edcbb908050fed988054d96ec3b0693658a81011e0fe21f6d4e810aa018a93b0192300a8744040067a0a8419e63aa061a419a153e12532b06085fd41b96a2a530cac1063a9dc09c82f01ec400654250589aa2d95281063f80067909f4e994e8484c9dff41a818e726f7f157e5f40604a676d063954c1989cd418657397e5288a85b32b046edfcbaa041e4b80036a1c815ef4e30fed87804193d60dcd9343e818a5d8ec95a048a804030667270019bd5330fa3207f6063063809a1fa95dd7b5947f72e2090740620feda48040066ec9d0187252737d0f82fe7f4639a54b32b05f9d5d17a94c018018bd265763062ec19a872b061b5eec0369510100da94404c0a87408057952e41934063d0da92844061f082220da85480402a1510121a37a01dc55c00255048166b7c2a1c42010074100040061d51a07ec3b6a1e01daec95a040066ad59d6f490a24f962b7ae1c0369d101a7b654a069d2ccac1542630b0401d08101015851c45063902a1d06015b40002a1d5013a43d701aad4f419f27b67a41385b7463061987804336ed62109046b85a95d62b040063ddd248428152f5fb (cond (Nat.blt j 16) 0x11d7e818675745723fe141b01b61f6596810d96548041e5fdc2062acfac18a70bc31098a3fd172381d828c0669066d019ae3a266d7fe33506b46707c00bbc1aa73f80618d5b81865060dc1ab8602f5fa41aa5061a59c02c9eac1d418bf0a80604207f5682066cd9b0fd0f016841836062a0fa018a43eb10073f2ed3f60617e706a8c186766e3ee5a07a9060d41aa52d9a94814d819b1065c5fcc18a73e74fe141cddfc29984fc0bf3ea0e00e10c18a35ee3eb6ea0f50e5061fe176d8a81014f94e90fa176cca810e200ba418313f274f8d5f018a37ef069fc186366a7a1062c41aa13f5071181ec1b85ab63ad9681d8ec65a04dd8183b061f55a3adbf0ec10feb9480400e243b3fb56500b8c1a6700d964004182a3eb581aab2c2c01a7806198183c6630a56ad067d5de8290184f9cc9c1962067b107e810206e0e04395eb563060d8073342177d069e419ddcc3b69d20128fd439840e83a101cc5f941a750618c18396600a26aa0a1007541004c8c1bcf8cff8182606a9c70ac77a069d81e8377020fcc39029d4c2010e537e00af1f8819e6069c8183663d07f3e5062d83fb592010c183b060bd9530c6c107500182106a880194c9010a6069b81832633060f01a7053787db65a06a36d96813eb7829c287617b0ec16a63afa4d852a04197201eb4025950010ec654804f8818bda96dc3b041832 0x51a02d018e30097313057c41afd24a2c186a062c84cd49c2e0036a1081313c8361cc6011eda87b53b045e6a1f2d6c10618018e806a06690182a00ce5eb01a7e06bbc18b36b23eb0619c19fb06ca419217fd06885bd82c91897b0da84b62b06a12d4ec100cb32304032cc94100cb6210418a81290ae84d962a043fb612014e71e317000cb655041837062fc184197b060840069dc18f8333066e1fd01ae6062a9aa5fb06d1f802d93d419200eda858043b6a120116306791bac5b44067c0f82a12ccac1060ec18a53bea96db3b04006b8def53c8fadfbc19695e8061cc18f1470065b4ff5fec21693f407c062858c18a0ab41935001a715e7063c0196c7fa5bd063901ae27bc7e6061c86b8fc4a81fd019342ac4243f400975230450818bf62a62c2a3064d4000fc635055d8775db32a0440018b775db62a043b5d5201edfcb7a07b5ff1ac1b75c62b07f188424100bf9dc01aa94277b606399ee8186606ad81f8c0679819b6066d019b05631333fa0fb6ca7b0a5db64a043b69460100a85120445fc6f6062b421448def50d5181194006ac9eb0186206ac21f6d8a8146343e7b95aa064a418391a3123016ac18b206180186e062b95ad59d1ac3b61d60187db32a056951810ec076806e0f652aa5d964a057ec1b8186800bcdd9dd98ff1eac18bb06aa4186d5a6060ec1aab6740b666e0677ed)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1110c188d8944814ed5ac2d436594a0123e111fe176d92814ab46e068e8b76137801fd81dc1b7d061cc18674e80fc3a6068acbfc18f7064ddaa819eb5b20feda88047066b0e06acd9fcc9c99c365c860177600841020419ee5310da85180436a042013701b3a8b721a05ab16901a3366c47737573a46a47000c06181384df8bf8cd51d9a876bb25e8122a1b92344655b2a75b32b041a3036e737001ae0063852f818311fd18bd418ed064b5a8019e10c36a1060171dbc19d9d489c19a2331015813d19a99d25d2d8ac176d0097412045a4be803fe5f152953906360006ae8dcdf983b018bb064ec18ab007630004183647b060a81a6406ca018ec6eb62f063e07d81a3a068d1091cbc18a06944ea1eccac1087210804c221087540804a6f608fe43a5491d78006e985881a3672b068c018ee0638863fd0dd1fd327065e0025d5001574065e5bc19c0676e001a2e419953a5cbd5cd524842816ee065dc466e0952108040062f418e90b8065d59b1da949d8c6810ba6eb0b856f13d065c93965d318ac12c7d9601ee5ee82fc1ae6060d92d01a22066c11c489018f01054ff51500d95ee1ee42f91b8192dba8751904688b0b7061d9bac18344b20688019ae46f222063c818eeeb6fc5b0765bb16c12100d873080504fa001ab73607b3068c880dca8480419270608c1a276fc06bd418b96b83f10b8 0x15c19b1068b418bb0098651041ba006591d8c1941b7100b94230402d909c1065e829d8860100c963505bb4197c00fc935059e0197f481bb300b9431053b419386696a500ec43504193900dc435041934061e8187e0648018e40064200041a71069bc1865a76dc4b057b47a86db4b043f02a1882014ea62dedfc98a061b6cca810ed86580400668836a19601172a86b32b044f83618860113fd86ec4b0403b506bf022394be401b3c6bc064a50fc1a7d069ec38c18b7001afb2383c1b3b6bb064a8806da8192e72d667061c15e42065b81a76466075063884e819a40a7125465001afa065ec18350698c18b5237381b3a6ba064a47578061bc2069dc1a750610a71390a600197a06206ad2a52ccac1060cc1a61062cc1875301b386b80649c18f94f63b3101a3987da94a061ea5928112000eb81af566b065d019f0061f88c8906cd5ad419640a8065d9e061c818f64f33b0060c01a3e062c019ec0649003718d4157206bf92d819210669c186916b184cd7f02b4197d07f74db32a043b5d06010a03304bc43833400b6541041a601a400b7542041fc006bbdfec8b10c94f5994196e067a81878063c048472611224af85da74a042d83068f5285d911c4dece001aed3a67f94af060f8196e066818e598c18ee22a06cf81b310a906bdcea4186a068b81dc3fd4065b019604eb067a163a8061d8e) (cond (Nat.blt j 20) 0x45110dd50ae1b10c1c3406b88ab4986176992817360668419e16cf067e4042a061f5f060cd326206a8819f25418ac06ae8192c00a9644050d01a75009643105b941ae8067b81a6a063e1aec19e206ff81a76069f94c41a2206d9c18e4065c0e00b9524041ba53081a9069ddcdaa2d94a8166fcb5210904bfc18f306ab69d2d4ac100974230402a5d18100d9744057a16c819f117a1a7002c018e45654224faa65b32b053a48f61f699681723065d019b43b69bf0ec1067ac006d8cff0186d067911228069f0706381ee48ec0255084111ab81abb066d42ac19635603fd068e41b6c524067d49fc01d508413731b80b97218041b2a4e6065b419af0720f200fe01869067803061e81aa8062f1ad4d06ae019be068e88901a7806fb81a66521065801bb05e15755bd57306cc818f666500edc610418e3222066adc997f9ed1ba13c4fbc8d83e003f60619daccb06ad819bc068e018e66a9066c08881a767f9069b93fc18ae06be01bac065c0197a064f81b2942c1ac00a8712045d01aff1327727e263e0eda718041bf20074102054f5394799ea9de01bfdba9430906a5370ec10659dbb81a35067ddc65082817f71af1ff06aa1dad8d46e818e4a95b32b054990c281719520a04006cccfb13d418a427006706dcdbcc1960476658083e81aa4069f98c47a43d44a43e003eb06cc8183a6a8 0x17bf0a1068f93b465637ff57f06af8506fbc1970065a0fd9db41c6a06bd81af4066d819fe067f028018eacba7649072ea192414fa0a000dba72042ac2986815bdac829c2a02a4006ea418b4581a3a071a81af8113a72ea1524153e7fa57a06ae4032ea14106bc81af8066a01eda954f08f419225a55aa57a067e05a53d90f85b05f4006bd5bd019ff4c18aa38b064cc206ced5bd39d3b00062c01af649bcc19fe34a064c9a8d4e8193406bb81af40719019a606ea41b3c068d91a4776567508da41a3e62d064815e018f25a3460068c92bd1d56bd6b4bc4bdcbd17cc076406a95cf802a509411bd068c0197e063c0da24868c2c10054102041aa80d8510805d9818344740018ac6ed067e019a006fc019f0067b9ae5abdadd1ad58dbf61ee8ca8164ba32a042cd6945c55ed0e0bbd7bc00709c1aa10096420059ddcd5dcf2ea50a41067ac1a2b6aa001c3a6ef067e01a7406488606aa8206cc15895ad3ecb4fc069f9fb418ae068e000628d0c418344a4060d8fc01aa706b941ae706ba41c396ee067dc1a7306484506f9c19ab6e633b3af4a156133f068a53ec18e73683b70648d9c81ae1069f4a0d0e0ae18817f81a2553b069841a37065ccdf8183806ae43a1d46013750018a20679c19e5d94ec3b0518469d5f406e006db019f506206bb41aa5060c819e76018af06af41a79064be992ccac1))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41f41ba506e8c1bf44b4064fcd2224a708c06bfc18ac4fc37006cc429c2a58e8cfcba4006ffc18fa063ec18fc308841c3e06889f060a56a41c60765069b81aea00b65310402594c41065d9cec1a661fb00b97310419ed068f5c99c81bf1ca3657b0ec11fe5af54ba32a046cc3fc36d5060100b6543055ec9ec36548601555ce56e8ca812273f66a25690027a50c006de41be8732064a57b01a714b40018ef063b81b7806f9d29c193206dd93739069881abe065b01c01c32067d819e41f547a10890cc4036e1c816ae33137106c8d8a98b0206aac1aa506a84ff4f9d6bc0064e9ddd6fc3e80063ac1b7506f901be8062c9d810736068fc1abb065a419e1095cc7ec18207fe6e206bd56f461c837e62e0018ea064c1de41b7406f8d28c192e070b819f23dfe55e5cb41a38110a8884361506012f83f13616e98a81066e92c400639c1ae506af41b7106f81280192b06f9018ae73c070ac19ef31fd9cc81a3b06adc196572a068d419bd06a848a9de01876061d13a0cf05d8eb94a0763a1d28100d874404ddd89c00638c36e1060106bb03610420184ba32a04984f8019b20ba654804ef80068901a226e31a785ba32a04690bb00062f1bfc1a2a06c88c14cd82ea1c6010ba875804186b6ad06fc5dbe52e8ca81067f5ae0006eb418b5201afc071b9c8c1a2c06aa0193607d6f906881a06ff019e0 0x176e76c5f82281418685b62b86220935f92a6220238001c3306580193e0e00a3073801ca206998186d5ed06406b917f1ea41ab206cb819bc116d55cd7bb2e950e410728d406a8dda97f019f123506a85db17d889849849d6841a335e35e5469581c3411df81aa51cb273228148909f616a4ca8136b001c30064f41ca1481a7f06a85da97d0890490495da0db55cc1a3f0a07a606abc1b2b066e42f41841ae15f95fa067bc1a315e15e3467072f54070cb2e990e41481c7e06988186977b06a88aad6c81c396b13442e9da9ec3b057b9d6a4ca817b14ba0628c0734edafc9b05536cca810eda648043b69520100eda54069b6cca81403b55060154a621a0419eb008daeb65a04036a15811c4e40361d5011b2768061d80064a82b1dd41a7e06be93401ab0201a20066a17a16c16c96cc1c21cba65390418fe06e072ac01950c41066a81c6c068c018375b77b77b91c1c3020930a35500da65404abd5d4a06f916a0406dfc196d0c1c2612757e00da761041b3c1ab014e89ac1d16c16c400a676f069e01af434a06aab2ea54e41067e419a15e15a95ab5ac7b4063e01a01c2b7b254a962a0436e9520100cba5506d530cac130a9d5b402e5d541ba5c32b043694860106ad90f01c6006890182b4a8065889904a56d989c9d09b418250018fc063ec1c3f0688c180182a766069bc1aeb065e5cf81a69) (cond (Nat.blt j 24) 0x1062b15d0197a57853963f06c9c600dba5305fdd0e15f819e42a706fd81d66062bd2dcca19b818a75e0068f01d2206fc1f8cec96e003b28d412a706bfc7ecdd47f1b88ef91ed3d8032a5541ca65439041aa723b06db419fb003f9e06fc01a2c6931a9073801aa406fb818a756f065d55cd4d18e81b227e71003b14d41da5ec3b05bfdfc40065e5740699b0fb072f41aa106fac18a456c065c95c0036a5581072881bee074f818a74af32006fb018a50da8648041c780689d4bd8d41afd064f90ad0bd5d419bb523066f59941be506f9dee9f881aa5069e40328c4c12f10638c182b0609c1b6e072986ec19f400a653107b6948641752a31b0418a8067a40299484187ba52a0418a200a65250612e94a811ae97ba65a04025d44c14e400db840041b2a4611e9972c31b04ea00065a884f6066c0c06ee81d300ec00dba8004036ea1c1cba842904ba422a166c2f3776062d81a75001967113c89b41caa069b8186d216981a2206ec83a0036e908126eba4c32b049b01a660019630729c1a6b141bb5061b98c4186a5a3067fc1bb9061c81bb30e5072a41bbd06eec19a3075066ac1ae962174a962a056855d82c4193b2b35352bc061ad6c599c9901d484201230072e01a216240a75328040065843841ca30699dea81a35072941ab306cbc19bd0a4061b81941ae55fd5e55fe5e7067cd606a941aa3 0x106e845074c81aed06cbc1b2d1eb62127173c73a6206371f627b67f1ac17e597db32a043b65d20101949b30e064a21ea5528106fe8192506df002a5510106fa41b7d00ba95204192d061dc186d77f3a8098c019b7737066c41b381ef062cc1a2200c241a3900a9755058b1980182963006cd01ab80a9532804018206c980241cfe00a066f1ab802c19bb63800b06fa00281c290090758802c1ba500a074a40281b7700a6ab009063a802018eb007063b001818ef00506ddc0101b78003072c97e00081cfb001cef7f67ee06af41ab312d06d075c41c2106ffc1bfd06fec18ba068ec18b8062d9388ccc1a54dc19f1062555f86e01cac0669168958d9a41b31065c90fcb06ae560648896203ea10192a64021d4981062ec7a41a2206df01b68009721105f063e8f9818302260019a806a06ff81d6e073b01ab0062dd2fccc061e83e77eb066534201ab6063f41aaa7c6d44a81bfa062cd5ec19a157f4605a606ff01a3856066606cb819ec067b98dc18af5e80852108047b03801838a62c31b041b603bb1ea4a30097542065f2a5681063d4f84182732a0019a306506fcdfb81854bc306ac4bf81b7b0688418b87e6381ce706aada1b012506fd418ae576065f15e90ed6841bf7068cd4ed9841b290679d9c418ac4fa063652a31b0400668419a2071d848c18c1bf5068c5f606b81ce506aa41bf3)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x5a941ba9070941b2f61a0e806eeddc000a807c0780aa068d41dea065fc1d7d06ce01b7a06de08d99b0af100c197506fb1ebcf45a88365d52017a477206ec4ce9a002a02801fc2941dc1e81d7b06de19a81dac1fe06dd81de8065d41bec074f86f002d50941060981c2b076f41c6763d5e1a87b54b061f6d528187fec4a041ba47b930cf8182506ab32ea596417e006ff41bb3ca52109041ba076700a54250418785bf4b187db64a0699314ec106bcddd819e4ecafc3b040328c881001a81a2707106e06b06da803f2cd41075b8ab41b6b63d06ca489c1dbb7a0069f5ee803f29941c65210904ccd02ddd01ba128ca9d88365cca0123000d972204186a076b59c4035d094106dd00365d18106fbd9d01c2306be72994c24157594a652a06a5ed96c17370dba94804032e6f7067bc1ba0001981901b01841d6206bf47eddb01b3d2a106cfd8c599436a5ca0100a9722059dc186062e66706dac3b69ca0122306f999ac036a1d8172406bbcbb40061067d9689f71706a066074f41b3a62c7356ad5a176f00ca637041b6106bdc7d5d981b3727b281da9064d81bad073fc5f4025cc901061ee5ee8ca81060ebfb1486417ef06d901b7606f825ed4ca81a97b32b0402594d417f07e497db52a041c22064b57d87da9ec5b0441f801e06049775c341da0064b41ba406aa019350da952804606ffc192a 0x4b0e01c2fc2dd29c1d3d7ed300372a40106fcc1bf1070a41c2506fdd106fbc03b299c1066c419ad00eda63041dfb07295b9d1997fc186653787ec65a047fd3c595328ac1078bc1b6900306bd00102edbd800c1c680020789400bb0be0ad0b60b0077f819ab07088183d07299506484747d074cdf8eea729ac1060801be906ffc7a6521090419a7376077c81c7c060f61ed9528143c5f587ec64a05b06b89fddf8c1c3c06cb01b7a067fc187f64ca32a0400aa0c2e02982b42a42acf077e019a5060dc1ca05f72460668c1bfa090ad09c19230629c1c3e6ae077981a37063dc1bb87ff064cd0a000b70a6082a50881cf1073b52940072e17b000b35ed0a60a70b5066a81a3406ed5bd90b10a2dd718ec1002b82cc2ac2a8288294a077cc19a006fdc1d691e7341832071ec1df5067d81de9071cd7b5ff8e6b05f1063c81bb3077841c39063f825b267a6e546206cc400a90af060ce1e9952813c1a3f06f8400a20b00a80a707f0ad077c0197d060bc1c781d7bc1bf407598790a081bf2065ec1de6071c17a8b317b81bb07e577567706f8018313800ad77206eec6077bc19a4063902068a85002b029428c2ac28050638c1cfd7ab077b819a36a46a60616b8062841ab07ed66f6a806eb16265070a01b32fc653090436d94a01765001a360a007d067f81cfa7a606ecdc33c774503263061f81aad) (cond (Nat.blt j 28) 0x454fb065ec23b37eb2ba064dc2fc1bf26b6062e419ed3a4073881b600628c00f94419140f319fa0567200b9727041be80d3e41c2863a72223b069cc1c6e3beedafc6b053dccc41bed003d41843d83ec3c03e83add0fe0075212058ddbfc2141d6c7fa071adfe1af9c9cad0197a064c81ae706facdfccbc18a406cec380384187e0e2072f419e8003f03d1b0f30e97c3b8f0f91019e9075adfe41c3e070e819e70678c1e32072f1bf91f58d8187d0e3641b3a2666e3fc6542904df40254848106fa818b17b3065ccac53cdaec00f9703a03d83c01ce90c1c3706781bed4feea1d524106fe000ee5c3d03dc3a43cc3901ce50739c1d667f4071941ab50dab1b9dae019e22ae078b5c84192c06f94ca4187e0ba0bb0ed97580400e221506a803b839c1aa9072f41a68074f81d640b2069d1fc01bf506ff5188ecc02d909413a500b762005ef32dc842412aa0030be488ac00c1d2c002075c000e40e20e50bd0be443b87069e43801d2406ff91cd8068fdecc1c3c7b1070f82981bfa06f985072f15816b1799bc019b553d070b01c2a6a306be01aa200ca977041a68071e41cb5071c5dd0029d09c162b62037dca72109041bbb7e0061e8a8c29400e90e80b9243a830bc501c380a206f89eb41bf606fe9ebc19a3066fd3a41caa066d41c2c0ba9748041a647c18fe0a306edc1872003941cf80e8 0x400c20767660033419529c00ce065b000c1c3000310186a0032049529000c49599c00c1bdcb80081b8f00212a067c4006b1271dc0719d58c1d72081cf7067f81d5c840181cc50686c1abc073c0196b5746f847506a9c1c280040680659001019c1c7fb194a410020f606f57a0048448d60f051c2c19f8202067a9bec3801a7e079001943e81aad543bc3d0488184729fa4672463c6730c1bea)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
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
