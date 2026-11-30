import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,false)],[(838,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013300db96504013100db96304012f00db96104012d00cb96504012b00cb96304012900cb96104012700ba9670401c036e194100500db861040440366184100f0ff00b986104014036dd84100d00d97610402c3e402e5d841001c40321d8c1001bc02a1d941001b402a1d8c1001ac1a00261d941001a41980261d8c1002ac02a61581002a402a615010029c02a6148101e0098757040700261d54101a00987530400e100b96530400a000a765004007e00876500400bb00b96470400b900b96450400b700b964304007600765460400740076544040072007654204006d00a9832040100261cd4100000007c10098733040000000f04021d8d410019801d94d810019001d94c8101a00d64320406003590c0101600b64320405002990c8101200a64300404002590c8100e00964300403002190c8100a00864300402001d90c8100600764300401001950cc100000037c100654310401002a609010000000fc100a9822040000002f0401d94881001a80350c8c1001a001d0c8c1001980150c8c10150064311040740250854101e008321304070020c844101a00732130406001cc8441016006321304050018c8441012005321304040014c844100e40010c85410000002bc100b96030402c010c81410090043203040000009f04010840c100000033c10032107040000007f0400001bc1 0x43b729601009e83b6e9601004983f2e9601004903b2e9601009d03b6e5601004bc3b721601009c03b6e1601003f032ea1601007f43aa61601007ec32a61601003d832e9d601009983b6d9601009903b6e9201009883b6e5201003b83f2e8e01008f83b6e4e01008f03b6e0e01003a032ea0e01007a43aa60e010039032e9ce010038832e94e010078c2a614e01008c03b6d0e01002f032e90e01006f42a610e01006d83b590e01006d032d90e01006c83a990e01006c032990e01006b832590e01006b02a590e01006a832190e01006a02a190e010069831d90e010069029d90e01006a81d950e01007d03b6e4a01007c83b6e0a01001f832ea0a01005fc3aa60a01005f432a60a01001e032e9ca01007a03b6d4a01005dc2a614a01005e01d950a01001c032e8ca01005c42a60ca01005c81d94ca01001a832e88601005ac2a608601005b01d94c2010059c2a604201001c403fb7101006c803fb6d01006c003b6e981006b803b6e90101a00ecba4040600372e801006a003b6e50101400cba960401a400edb8604040032ea18100e00cba8404030032ea081004b403aa6101004ac032a6101004a4032a60010049c02ea600100000017c100cba720400bb00e98730400b900d98750400b700c98750400b500b98750400b300b98710400b100a9871040000004f0403b719010058803b6d901) (cond (Nat.blt j 3) 0x403a6b9532190403a497532190403a2b6532190403a03a2fe4321904037e3a0fd4321904037c37eed4321904037a37cdc4321904037837afb43219040376378db43219040374376cb43219040372374da43219040370372ba4321904036e370d94321904036c36eb94321904036a36cd84321904036836ad7432190403663689743219040364366f543219040362364d543219040360362b54321904033e3606543219040332075dcb96090400acdba9609040260db976090402a6ba8760904006ddcb6409040328db9640904027db987309040324db96309040279b98720904032cdb4320904032acb43209040328d543209040076dba91090406f72d8424100bdb6e584241001c2ea584241015dcb410904006cba941090402eeb9641090402f62f8f4321090402f42f6e4321090402f22f4d4321090402f02f2b4321090402ee2f054321090402ef0fedba804017b0fecba80401791a80edcba80402e90fedb980402e70fedb880401a20edca880402e30edba8804016f0fcba8804016d0ecba8804017a0edc9880402bb0edb98804026a0fea9880402680eda9880402660eca9880400868002631600cba9880402b00fedb7804016b0edca780402ac0edba780401380ecba780402a80edb9780401630edc8780401320cba8780402a20fedb6804013d0edca6804027e0fedb58040139 0x1010a909f661d9241010a1096e61d9241008a36ea552410089aea5d524100fff661d524100ff6e61d52410079f72d952410128b6e595241007f2ea59524100ebae619524100fdaea1d8e41007daea5d4e41006ef72d94e41011db6e594e41011d06df72e58a4100fb32a1d8a4100faaea1d8a4100f96e61d4a41011b06bf72e586410079b6ea5864100deb6e5d864100de078aea5d864100efb2a1d864100ef2ea1d864100ee8edee61d86410068772d94641010f36e594641006daea594641006d36ea50641006caea5d064100eaee61d0641005d772d90641006af6e990641010bb6e590641006a2ea59064100ceae619064100e88dfe61d906410109ae5950641006836ea4c641005faea5cc6410058f72d8c64100ffb6e58c64100dd8dce61d8c64100fdc4f772d0c641004ef72d8864100fdb6e58864100bdb6e18864100c8ae618864100fc2e594864100fd7fb50864100fcc4bf72d0864100fc76e90864100fbf6e50864100fb76dd0864100faff590864100fa7b590864100f9f6d90864100f976d50864100f8f5950864100f93fb4c864100f8b6e4c864100f82ea0c864100efae60c864100ef2e9cc864100eeb65cc864100ee325cc864100edae5cc864100ed2a5cc864100ec8bfe61cc864100ec3b58c864100ebb6d8c864100eb0e8ae58c864100eabf54c864100ea36d4c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x60ca906c1017b0caa50681017a8caa10681017a0ca9d068101798ca99068101790ca95068101788caa4c681014b61d2586c1014ae1ca586c1016e610a586c1016ddd0a586c1016d550a586c1016da0ca586c1016d1cca586c1016c94ca586c1016c16c90ca586c1016ba0ca506c1016b1cca506c1016a8ca594681016a0ca590681016996a10ca186c101690ca1d468101688ca19468101680ca1d0681015f8ca190681015f0ca150681015dd509d86c1015e14c9d86c1015d95e10c9d86c1015d14c9d06c1014a55c8c9d94681015c0c9d90681015b8c9d50681015b14c9906c1015a8c86582c1012d61e58428101598c85d82c101590c85902c101588c85842c101580c85502c1015810c9442c1014cbfb2e5a410118bfb65da4101183f6e5da41010f89bf72e5da41010f372a5da41010e8a936ea5da4101283f6e1da41011f899f72e1da41011f3f2a1da41011ebb2a1da41011e372a1da41011db6ea1da41011d11c7b661da41011c91bfb261da41011c11b77261da41011b91af6e61da41013c88d772e59641009b36ea59641008c772e5d241009a3aea5d241008b7f72d9241013a3fae592410139bf6e592410139089f72e59241008fb6ea5924100fcb6e5d924100fc08eaea5d9241010dbfa1d9241010d3721d9241010cb6e1d9241010c36a1d9241010bb2a1d9241010b2ea1d9241 0x4043dcb9d54b040474ba9d54b040439cb6d54b0406f4b96d54b040435cbd654a040667987cb4b040668876cb4b040666876b94b040466a97b64b04063f987b64b040462a95b64b040460a97b54b040639987b54b04043ca96b54b040635875964b040633879654a0403fdcb9d53b0403fbcb9d43b040432ba9d43b0403f7cb7d43b040629987d43b0403f3cb6d43b0406aeb96d43b0406653efcbd643a040663bad643a040661b9d643a04063fb8d643a04063d98d643a04063b96d643a040639b5d643a04063795d643a0405f3987c43b040633a8c643a0403f4a97b43b0405ed987b43b0403f0a96b43b0403eea95b43b040670965b43b0406273eaa9b643a040625a8b643a04062398b643a040621a7b643a0405ff97b643a0405fd87b643a0405fba5b643a0405f995b643a0405f785b643a0405b6876a43b0405f387a643a0405f185a643a0405ef75a643a0405ab875963b0405ac5a9876943b0405a7875943b0405a5879653a0405e55a3879643a0405e3859643a0405e1759643a04057d879543a04057e876a42b04062e43a542a04057a577876942b040575875942b040573879652a040571879642a04056f879632a04056d879532a040370ba9d41b0405f2b96d41b0405fa632d41b0405f8932b61b0405f6932b41b0405f432b941a0405f232b841a0405f0532a61b0405ee) (cond (Nat.blt j 7) 0x10a87328052dc2a1d0a012e2ba5d43b049c45afb5904241327410a042a0c82010a53208049dcae6eb660e810a8753804de42fcaf7b595064100182bcaedb9a040060a72bb6e281001827caedb7a0400609727b6de81001823a9edb7a04006086a3b6de8101ab6a32e9e8101d9e632e5e8101fbb2e7f9ac101bd32dff5ac101d921ffb5a8101fa32e7b5ac101bbb2dfb5ac101bdb25fb5ac101bd2e5fb5ac101bcaa5fb5ac101ce321fb5ac101cdae1fb5ac101cd2a1fb5ac101baaa5fadac101a81cc21fb71a8101f86a7b6da8101eff23b6da8101ef6a3b6da8101eef1fb6da8101ee69fb6da8101eddaf25fb6da8101ed5c8a1fb6da8101c821fb2da8101bfa1fb25a8101e893972e76dac101acb25f6dac101ac2a5f6dac101bdaa1f6dac101bd1bc661f6dac101de12ef2e769ac101aa2a5f2dac101bbaa1f2dac101bb1ba661f2dac101baaa1f25ac101ba2a1f1dac101b9a1f2a5a8101daae5bb56c1012af2e7596c10138aea7596c10129f2e3596c101ae661f596c10128f2f661681012872f65d681017de1f2e968101ac661ed96c101ce2e5bf52c101cdae5bb52c101d872bb6d28101cff27b6d28101cf6a7b6d28101cee9bb6d28101ce5d7b6d28101a8661f6d2c101ca2e5b6d2c101c9ae5b652c10119f2e7592c1011faea7592c10118f2e3592c1011872df592c1019ce61f592c1 (cond (Nat.blt j 8) 0x47a986e5061901b8ed9798e81969b1832e0860106311afbb59502410a7370075410805e0a07c05e037074a2c078b07e25b36f0a46ba01ecc1cc2d1bed7882e97a0199cbd0d99d5fccbd81847f0f414b1380ef89d926bf060f9780de819ccd8c0683b02c21d50a01087543804019508c100e5433056e803595101d97e54b05570bc8d368ed6510905ca594681829651a0555807a971c950b19adfa4bb175b637074cb02a5d0e01068756f432ed557ed974190400660a76ee5b50ad5bb65c890a59a1f98ba541ef00ed6430403f991414fd3af6327aa2690cb853804998021cc9816ae060b5753f5af3690873208042a5cca01d97e43b06e365d681265754961b05d52582c1087532804cd0c950428108721080418dca590681829641a06e365ca810b821080407745a91dbc0fdd8d9ed0adc32e0ca011bc37e6217792385874c86bb5a207a5a033a2b82fcb8d973a05ced9754905c0a9753804214c82012f001db8fc4025d84c12f0372ffb668136137722f3dad15ec1ccda5cb95e57a8cfc02a1cc814520a87438058c0bcca8c5f509c70087541045eaa16d92c15cba42a14ca0122c0f60cb532806d7660e811b42a83d14007e80a7543804bbae9f596c148076157433c6a957056e5fd5e557c0fcb98804694cccf8ceecdaccf419d1b4025d88c100976430488403b5914100764200402a1cd01 0x51ee1ea58e815032e1d6012ed6a45753e12eb2fd3b900d6535041d484201075320806ea3596c1326410a043876e504241b85d43b0614a506c10cb85280406ddb18d4ff43fae620162e0a1063cc346e4201a67396fded54209047ec006263262c3e6602818d0fe9b502b49a038d5f153d007f081c9c941ac006163162b3e55c1fd8ccfe5a4c2b099c3895ed4308fc394fc5ab01910d59a922d7950ae16a58e8187a965a042a594e010a96328040214c9813a63ae07f085210806dd750ec1527641a0432dd4a010083576276213bb0756293ef4090a223d0b857128032e5d010cb73280490cb972804021cc901598f0adc1e41e03b7d653a05637c075017cd661cb0e9c06226203e840918021cc88107a2354f9757e4ecc1b42c15a6e5f50ec10cb9758041a904ab0b46e646f0995510ba00ac07e81b41bc1c005fb3e32c32e616010cb983804032e61015f23ac5fa52c36c060b0b4780619cff1e36e4a66e12aa46a32832a07300a9732043ea5ce010cb9738048adaa2a7fb5a81db97419042a840ab1f307207d365db97549041c007be07e5eb3a57265ed5f34613e93bb0e50730720a12a13615c1c5ce9a8047fe32106c227307bc50cc8cd9cda41b42a02b981f108741080407245eb0e307c0bd5f106f73843f67e7fc2ff06a2256195353e727f0cb8738049b87d65b0759790ec16f7)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5487cb65a041c006fc6fd07c5fa376063a5980dc001d8c9810762108056a89a12f12b0b063a72dbb52c17280ea06088036ea4c100dca970529d2ec2a594a012096305b456e00dba65076ea14e41341909103fb262013725bb52c101bc5bc8dac8fd2cc1c528c3b2e6201062fc02e991c100dba45058a067e1f2d0e814c0362374601eb6d94864161676172d0e81ecbfd4b04058d07c37007600f6697258a81dca7649069f2596813829d4c2010a53391c033c660532640b0528d1cc2c82d018ae57f539625062e81fd78c1c802d94d4187cb63a041c4f85207a85cb63a0490a875280432a1d6010680ec875804b4a93323ad8e810feca58041ee9720ca810a5210804032c33e0a753280418e9f2d96810680ca8528043b214a01caeb98a07b3ee62810feca780400ff0c8532806a32d9681c8eb65a043b2a1e010fec87807b2bf66c101aa083214691d0e41e01e818745654ff62546b062809fee5750ec1ba8d43b04f06344fc5632d5d33a7643aa0ca0166a3ae5681583d006a31cbf1190036ea5414330744f9465061b8187a43f1f15b527931f6b048036ea1414bfb50424124e84cd43fae1e010e3b8ed63a04077d6ad6667f342e4c1b0500ed965044dc3fb662010f87328049b4bcd6b47a4066242a07206906b7793d8f1990e2f2061957d93c08a90f07a16f14d97996b1cd49c2e1f50ec1 0x4fc1bd82e0390196752a12f07553a1f0cb6fd4b04bd5ac42a18d57bc18ea67500753260449019372e40098653042a6a5b2d2c107f0aa0e10e70e97790e60a90e51260ec8658044902190420186cb43a0772a192410a86328040064bd9b019b824fa1d98df95bae61486416f56f31e232328ba5d8c19c4a4c1f587c965a042a438dde42faa3259681ecfd98a042a150e010b8c85db4b0403e1064d1aad99419b1008743404193530b73e53e3766e606085bb9bb0bf0036d9141a96db4b05ce88f83aa596017725b6d2c10ea730804adc7a43b25960175a943a043b29d6012b2a7c943a0400e1008753404ed59b4aa419e258aad8e4192867f3af0616f90624fd00dcb90053b0ae16c97a93a99d2a1ed0ec1a75b43b041f01f43aa1d6010a7eafb98a043fa9d60114607f0f74fba76ed4b0448829d8ca01752941b0438c39003ab2af66b4f34e306227f0690a206507701e0787c1ac07300b4066d8e9cea418fc673060e02bd3cd4a5ab4906f0a95328042b46dca8739042e21ea50e810e83241d8fb2a7b52c16c3fb2a20101ca5ca82b82a52ec380e84e8da9c1a53ada4ed502a5942010ca965804a9d3066b989418f466b37b3418f67360a80a16e5fed4309058e0d3803f65141273eb6fd4b056d818da998a16b029d8c2010065301040218c801076310804010c40410b110021d4d810bd0be) (cond (Nat.blt j 12) 0x1009652205485902c1305ee14e506c117c00a8522044d41844e69f2e56810a7531804029d49814360a72108045127009752006a32e5e81db972190400ae1a11ad5a50058defc036ea441064c88b90e7fb65924100eda95043b6a160163257c0764108054990428157e5a80a85208046961658ca8116716523a4280a87508043e9d64c828139a883f2972e4e81004a50b18a8d91c80186f5b642a4f606496d9750ec15735630e21a21a43a9065f99bdcbd5c5bd419a01c49888864274390b50fd7be0fec85d43b043b29ca0100a8722050f13e84f0213f162160005883f0580501098197b56e53e0bdfecb6490419a617817917e3a356b063f84dc3bc4d5d658ca81ecfdb8a05aac3bc3ac012d3266e256a53a179063f44b8e801975666620726568778232bb6628124a0ec0ff43143743542f1224f31381351390e0303ef23b59681c8eb95a0594b506c12f4126001938128062a1dfddcdea81a2a3fb3cff419706e7565065c9a8403650c8176007d6b42f207e7019633f8344c15063d41a54d1588c81c817e99814c84e5af03881fc1a8aecfdbaa043c42bc32a1960100ca8720432a1ca010ada86b43b043d509c2cc3cc3c6a16d0ec10b50ea12e528631a044b188c3258ca0100fcc19666bd3ef3f16f70b90e553b52b0aa0605292e9082c429c3ac2a02d80064b43bddd8fc819656bc3ee 0x14ef029b595281341a74063b80067f41aea1ed0600689d3909f41bd5c81a803fb594153d4e1148d89b8021d510106a856e09850749651a055c4524183547f0a83108047841ab82f62c01e85630b93208049e55a3fb5946411818b800b9830054e8b8ea2e50e81060bd0eee97592c1bad654a04192e5292b12780019f1063566790f2e17592c110a815bc1a76276262008a49841a755acb7d654a06e3595281751960b07f99442410cb74280418f682b751a072df996c10019e9060cc6dd6b0666c27d066ada98727a061f55a802ea1c415b309694bbc46c1a360018240ecb8580494772a0001ab0060b8182f067946cd9a09e56a002ea5cc127556500a9752041877069e819a56b200ba633041a38062c19fc02e990c1004310305a8528c21cc420106a81fb882e6476a8b975a0512707f7dba72190508818f700a732004ca904281327610a06e93586c14c0066e019b61a63f90098633041a350cb843805f94025d8cc1068dd6c019b70618c3c45e51066fc02e61401063a87b86a4021d4881060fddc18d95d8ae801d484c15e90098613042e5d0e01db87219046ebfb5906413f7b87d64b048ec991498021cc80157f741960b053c0182da5b973a049dcca184281328410a07fb584241b84d61b0401730669c3845a48fcf9818e30096535041962469985d43b0419b95ae76a6644432e54a01)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x4fa0036d90c16fd32e5fd63d0b72f36a5060dc19a4064e8192682b641a0428d4a96f0a8432a0ca0123e2a1373b75d64b042468343b42bcabc0a8cb75a0432dd4e0132e5f50018a4062f41a73069c498418e3063d4192b6f60e35e60658d6c0c9d7d98d82c0bb17067a5867e065bd95bc670060c01a3506bdc01d50c41061f418650609d294c8d1ad19d03290b87438041ae34f400b9434058edb0bb1ea35952815d1b02843aa10a0100a8424043b2d0e01065d8d9cd06e07d0e282b741a040069a018b423862d0a766713f67552dfed6509041cbfb594a41fed653907fb595241ed6fd5b057b16f14e019a3065aded0b98b94bcc18707fa2b147a739651a07b5bd52c13c2952b02a0c6594281065b0197c82b931a052982a084201061e6a2e5ca8100186f062a08b19a51bc0372e541066cc0372a441064e3fb6a5a415fe0784fe3a83b26be00db65304f86a1f596c1a87b65b0402ea54c10eda83804186f069d8bd55e41968063f0ad402a5c88127257a2b50c8732804f9d406ae02a550e01574445dba541905e27d0a518bd8aec7f4ae94b418355e7219640a0472002a48401065c001fd63a00a6541046065a11cc287fb5902412b62b5060c178886990281ed6f43b06eb58ca81065a801f772e00a95410402a509816aa7e400a9320054ecca584281541960b041f81a81b0000ba5450418f0 0x41aaf0665b253c1ccb85e0e98ed99d98d001d4c8817a10639d4854c9842c1542610b0402594c01739542a0503c02b75304c19bb06a8c1aa906006d84806ad418c1b65066e41abb06406da41c019bd56e5f592c1540261d04166e37e7780f00b0b9d654a04cd818a100acc19b7069fc1b01a2156a064994b01aa57019e196a832a041b4ec169c1b3c4f54832e60a012fd0cb943804c5a7009632004a0632418a276834e128062e84eee53586c1329410a05505d82c1829541a06e57592c10cb953806a32e568162137400bc0589680ea000cb9328059b818b008bd85817f0df80061dc02e5cd41668009732204006acc18fd066941a6d6819ef538063d13e8dfc1975069cca576061c19d8025d80c10ef21985994de42e1cca01499f15064f616e4ca81142a5d4a010f2521760b042a148601012f55cccc4cc9994006aadcb8cfc1868065f41a65069ac036590c14bb00a83220500678d3b8192b53600a53260419e44f3374069d0036190c106c8c197756a069e4035d90c106c988e4533d36d00a875404dd16f9898dc0cfe106582c1569535433064c0cfd3b53cccc819b847352b841a040101964065d01a3c2402ea1cc1a87b64b04566b10006ce818002a0c9010018e7069f41a7b26b7200ed5f00e83316206600ba2f6060e9398cad7d83d43cc3dc3d83e00063981a7c062b40372e4c14e2) (cond (Nat.blt j 16) 0x41bb1420060d01999c03b29ce0136b07406495ce50828153c0603e90621af07000197306ca8be019fc06b901aea0a15ed60cfc1be93019f034e06df819f806bd82901ba6067e81afc0a506ea81b780639deb53d55841e4ef999d9b5995af44d019ea454ecb3e13f94fd66317e5f16ab0ed98380556e84f84ba00ba84104f8d5dc1a3c0cfcc2958dc2981a622bb56da5b842a0419a900bd019f806b801af20a006e8819f65690cb320804fc98a98b296e10e81fed94190428019a5ba7d94b0429d04201001969064c41b20067c81aba06b801dc753106db94dce7a366312a5e3335062f41bdacc1af207b06e81b8c5c53ac29819fc6a77b506bb01e99ec02a1cc010679419e100dba6104036990c106dc419eb0a46f007d07e07c065fdba19d81bf45aa0ecb838045c8294c42016b80fd06f904dc02e806da14c4877d63d124066e819ec06ad01aba0715bd32f06ee58d5af5a8448c28419ee7ab066f01aec07506de8c6a50b9754804021d4c0106c82152586c108eb829c381b88dd449402e4067a03fc1ab006ad81b419f27ab52916a06de832e1ca010b85438051fc02e1066d419e506ab41ab306a5b606b941b81b7307a068bcefc36a0ca0107b06a577068b01933537383062bddd428019f83620ad0ba4793a93b90b95438058a99f03b8ef00067881aaa06b881ac1b700075436041be1 (cond (Nat.blt j 17) 0x10699c19a47f06ae373064a94e01bbf068e418701655b006a94599be8dd19f97c019ac06cf43981beb7323e40a462e4316326243a2067fc68ee9f592c11e067b001a3b06c8c1b3b0e406fa43c01a2b07706069081fd886ac3a4764067c57e046ea2a50085322041b6c0098533040741a3806c801b260bd62907437b15aace943b41a28068e9bb5fdc1b380e106f9973fd12f06cc83801be2068d9aa4e84906fa8eda5d6d92c17f26e47600688c1a29064a17981b8fd81a2f43e1c3bdb88a0f20a85360c193c984b61b059946f44006a890ca001a3406bf03a41a2406cd02f41be24cfe5cd419e45ef7ef068d81b220b96250703776e97f312b641b2e0bc06ef81a32068f978c193d1a90a93208050b9b881a81a2b241a2537cfea961905cee616d92c198b654a043faa0e01067ec1be14383ad0e76bc0ea0854208054b509d8428193b742a040327067ec1a2b06bcc1b2b0b406ee4a3f07e60e072c066ed7981af90b05fc06736e068d419341a04266ba6c1aa70eda738041a2c6bf7e912106ec0f0771615bd065e41cc1bbc3a8a75d64b05ad8329d4e01839542a041e81ec025d4c01061e4187700ca974046f372a586410dca838040068881aea06bc029d7cc1afc0aa06eb01a2006ea0706f00b9841053f8dd41a2b74d91ad9f911067c42d81a54d82c158868c197036a0ca8738042a1cc201 0x1067d4be819f7fd65419076d950641ecbfd6b04bbc0067ac71419f506cfc036591c1064ac19f04832a4ca01060d83840067a002ea5dc1067c419ed0964108048b5ea41bb83a17e90019e4369069b41b3506cc81b6d06cec1f8488c0f60f207f06fb41bfb06fcc1a7763e06fbc1a67069a5306eed7c17f988019b2066d019bc76206081de978018a05683f406ad45d4d0b41766a86ea1a4385ec1bff1690e04450ba3ba0e100db94105afdb857ac1e03a1cca013ff87ed95a040067801a6906cc41b370ee069cc3f8f5fa066c1ff01e81ec1a2562e06eddae8dfc193656406fac1a65061f05c56f01ab11727263a073e350a1d4a586c106da03c41bf63ef5fb066dd6f5dd419b306cb475eb06bc18e50f15846142e9d4a0100a875304029d4c81175068ec0360066ec2069901b2c0f9297d419ab7392108c1d41b320e9069b9dc54fc1d81be606980187716c5b706ab05b5b845ec5c81bf67f76354381354313e2068e0ea8ebcfc9adc0066e8cfc70698c1b2800dc6430485e50669c1b2a06cc039c1be80f75f3066a54f432a50e01069addb81c81cc1be3068f418741695b406aa45a9af85e32a7596c116e06fc84f1a841b600e906fb9cd4f9c192d63143406998790019040c116a67edca610905a843178068801a3412f6753f20019b4068f41b2506e06f0f20d7b819f962206eac1b2b0e2))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x136f2e1001ce2069841a6007d3e5648e01bf306da4f80db1ef9fab6e9d9241ba7d96b04036e9d414b341f95fbc1a31071d0a941d50fd0bd1b499c18b3062d4197f4fdba7ed6b05aa01aef1320cb7438043faea201233061d9fc018fadba731905ccca1b6e5cc6414300ca9738051bd0c92e4199884320c820132d06b06a00c873404ce41ac0068d41a34072d88b08b41cac3603b43fb42a7300a73208046dc329cca01ca7ed6b04ca1a066065335067001a31068c36e9d4641dba754905290ce8eb87a50d421d44201428065e76e9d06414241e8eb9f54b04329d0a0169bcaeb97a04dd8c81f001caa068a41a280653ad22000ba975041881aa4068b92ec7f081c1a323fd00dba6304036991c10658d9bcc981ca1062b418b540c4622eb08443c22f46326d1c1bf601cea58a816ff060fc0072901a2374fa41a2d0cb97480432e5c6010689c1a291f81f9437071e0d06289743e081bf1427268070ec1878241ab32f73c0009754105d52a46c1db95419043e419a8532910b04067875a963a05ef40067e0c901beb06ad43b59520123f769061bc1aaa7ad4241c8349001c78067dc19f64cdec19fd322441a21067fc1b351ee40880186c061b998a1d6992c106aa07b8fdc18317ab169009731105bc0187642b1784e1fb596812b2a7b5ac1364141aaf764fd65109076d9442411832d952010019ee 0x402a1d5c1071b01c22062064dc19273c183f07381ca5cac19e91a5085310804ddc1d2eba752190570c87528053a55d13069e90065c81920fdb64190484a6008754604996ea150241ba854190490054100053941ed2f8197b06213347d327db9751904ed0325d4e01567001a6c0e106fdc4066f8db5385bf97060d030b63f1072fd2aee9d506414e14ba065dde12f47932347b3b1062565001a6a0bf069c01bf500db6470419bb36a4be6fb5018310c1cbc0b64a84bfdca7549052dc19746c4b11d8c811e0eb9f562001a67069b52060bc1c7406cf102740c9754805fe95801a7c3ac2fe001c6606ca29d6d92c16b64a33f9072ddeaaa2d952810638c03ff0b7062901cb3061b8b88a90182c3ab53a06046c5665ac2ba063b8036e5d416b31b1064e4fd91d20e5d0a8147000ff02d01cf926f0699c18a1378063fc1ca816d060a4ea0186b2bf063bc1bea2a1563072c01c3aba87549047d91e0036d95410aa06d901b32064f6a1ed52c10c87438051b94ec45a57f70639ffb2d964100feca605aac3b00068e019bcdb9f54b0419bd6e906c880372e5c17fe06f841a3e068f0cb97d54b04025d04c1462b94d51b0432eb069a43c772a596417662264a107b7bc00fb9b8c1afa3770fec83804032a0c816a1064b5ce590a8147d7b8077fed51090488725bb56c1011cc325d0e01dca97590548c1a3f) (cond (Nat.blt j 21) 0x1ea9fd6b07abf6e681066d0187283b642a041b68001d7212d4752e8072843a4b802c41ae0063e818e43f13380602fa074956f0185f081b7b73272a07446d2704bc064e0182e001b60068cc1afa06afc1ca00638ccdeea19064106e8c18f80749c1bf306ba8196262006af124f00d7d97b13141ec1a3e06eac196e4aa065a1781da03aa5ce0112c0679c04711294ee06af018e0334065817f81aba62006b881ae42f6063d81d25b64d51b041843072b89ac2a41dc4801bba06ea019b36af6ad0790e87438053956c97a8657236a6240b46b00a2017f41abf06ae4321d52010e8754804a893b96bd79d3881d24068dc32d94e01095b8d99880fd1ab16a0294193607e0b0004881a3306af419419ff6f506acc1af006b8cef01861ecfdb9a053d179b725d0641974b51b0725b552c10ec973807fb2d464106dc819b9a96cb5b053d49e818300ef003e81aab06cb81a2106ad41be206ae418bd6de1c2753067dccf5bb4e985a53e819b14fb4f4017916e96c0ac43a1d42010e8753805081d650428173737b064cf72a506415f2010f03d01aaf062dc192b5eb2e13e53ae57953f116d56ac3fa1d60100fec840400f14818b450197a067b9b90df4321d4e014f03d7b53c418af064b53a81f41b80437074d01a7a0ef07306a881c632aa062f0eceea18c6410739818a52f92bb57d0ea8438041ce90a9 0x41b36066e01d71066b81a200b066c06ca0343116912a1bc537642a05edc18818c18b7001dba073bc5d4cc018ea5297b40ab076e1ec8cc41db0073fc1beb281be91d9a06f895685a3ec9fd6b07fb25d2412803f591410699c34fc5235625245aa075c818a70ed653804590052052b796d4006cc05ec488ec819a00ca75280418af4206c006be01db20739cca1ea8ca41cf706f8c02a594c10e2072898fc6d54fd5e8329690029d5101075ac18a01e50692ea13f0018bf4fe7a97a75645760e80619548d5d43854981a7b5a2001dae4b116906cb4cd97e019aa0758c1b772fc170073ccc901cbf4ac06cdc1b24065c98066819818f81b2206be8e06ca8fbc3b2a16014220eca658058eb29f6dac1dca6419054e01f9d06ed5dd1dd8194c84606eec6b8353f571068881860069570dc975490404f50ec97580418f725cc6415a653c0372590641065f29fb25a8100ea96404fb0f012904f01b2006bdc197b06ed0196547f06da8ca43901c2206bec1d6d066a4197d5a70ef1a10ca75480401d94c01060d401d950011419760ca9638058d4fd419ff46107381cc41d8c82015eeb65db4b041a7f001d7a47d13506d84196c62c065d81d2f3222f07727747762f15610ca9758057fc197b06d3774255b90b60c97328041966578001af613247506b941aed06d9802e5904172e73006e9d1c45bc1b6f)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14ea06ce886190281063accb15fee358ca81006e948819e1062d41cf00fd06add1941927065c41cf2180214c9014217f8064f819f4064f0f8418bc5b432056956a3bc381c8032a1481c8ed97a04fe83fb21601006d53f419bc062c01ced0748c035d91c106afd69c1cea00853200443a0067b9989fd13cc3aa14a017af36fdb6410904192c480066dc18ab0659c18b35ab5600819357ef7f15e436d006bd3ddda81ce50f206ab002ea1d4143a063ec1c760eda75804196407394ec14d54f81b3e7ee975d43b0403729dc106bb0192e3b3c75d43b04252f3e452d062e4052f703b1d4a0152ccaed97a07b3f6de814600018a85a027153552a06c994a0006ca41ab55a60fb5a752e009c94fd6954b569806f706acc1c22065a41967522677dca9649041b32001cf607406eb823ab064dc4941b330139c5fc1cc1bad074a41cf506780db01d7962e5c18f4066e94d11cc1bf5622504a0906fb47572141c7706ccb6e9d8641065f43438177341a23069cd5096a54c16d94075f818b31f838bf45c4006ca01de25703387ba3390f32297be6d4b8b38006fc85b84bc1a4785ef404e317b141bd3063c14bc19b67ba36862a073c419a20e57784bb0eca838046b44b418751bf0002ea5c41062e5bdc38c1b2b067eddd43912e004bf17706b3c19b206fb41da8067881d6b072b41ba5073b4d903fc1c3d 0x14b4001baa061801daf06c981838252b149c1d63074d40372d8c16b766b06fb01bb96f5071e12925d6d0ec1066e01b6006ed81ba006be81af8071ed4a939dae82e01a744a04ac06fdd29297218a81dc9fb4b0721b6d2c1eafdc8a040066cc1c766b51529402a1d4816b04a6071c7abf66281068d7f6504241420001da406bec19790754ac06db4006ed81da306be81da54e807406db81d69073cc1ceb070bc1bfb06ea81ba606eb93a41a72065eb6e90424106ccd59c1aef060dc18771968d5e827ad1bd570573070815d019211795755764a4578007c41db7067912b8182a06dc81ae806b992ed8bc1a64215d128c4a41d63092ac6912a82911d801f007fec7fd6b053a81a1d72d0e81001bb1064b87ac1976db97539041a018ef85a732a0616a58a81ba7d43b041a3c06da92cc01e8075881bac064f41dc557d0748078c1aed2a153d062b54a01d36541af362366517157c4bc073f84ac1ae5625060a4182757956a1e666f56b474562081c360707e51e106d0738128801e7076073f574a756c0636780ea7528041ba3ea7fd6b04006ea01969064859941c3a06094dec1b7b0ea975804e802d03faa1601001d391e1529067a018bc073dc4901abe511b402a5d5814762ba06494192d06ef019354fe1c02a614013a657306f94dd01964770660063d8026190c13ab32c3a1062a696e4ca81) (cond (Nat.blt j 25) 0x10689019f806ad81e7347100fec8507fb2d06415727e40018a9077e01b6f06284187f067b41b37741dea7de060079c0025d49414052690076322041b210097321041afe06c881b2c075b81d6c070cc906a8019e85ba06bd96d019680e685cb93a0419f533a071a11a819f347f56d00c078a41e6334e06dc04f418a4077cc1b6a061f01c040c1d31070c43b650e01066241b3f011e53d01b36001ea5062841df006d9c1879241b4cd96079a01d6516e00fe984041e25078fc9281b6c139061d819e406cb81de100fec940419af00cb986056b19074bc3b61d60187d943a04206ce1f070a41a765b03f64664ff067d01aa6461001dea077b12e4036e514177806206fd00077f81e38007543404025d514106d8c4c01877077981b3d061bc19bb077a0b063f48e0a4ee064ba8e87b0419ec4e0073ec1cb106cd01b3206cc01bf4a87cb4b052cd2d2a1f6d2c1da9fb4b041be36edca9db4b05cb94e80321d481ecfda8a043fb1d601001bb822d57500975350418f322e078fc1875061b41dbc06ccc18651351370e87528052f41afa00e8754043a14ca01137066b81dab5312c0372d9c116b00dc647041b2406c80b985b43b05fcc1bf45bc06d9d5d403ae1cc100feb840419a553715efd0f10f94bc1e61064cc1a77531759210a052de972e4a81b92d41b05598006e841af706bd54b53a92cc1a73 (cond (Nat.blt j 26) 0x418e1201e34068a41bab101c355ac53c0b2dba8739054b81d6b06e801c62a97db4b041c85bc0062f81a26632076b819e606d881eae4ff00cba800420d4ac1b41aef0179c1d7b062f1ba81db7067d129ca001df8078902a169418bb0688d8bc1e2e06e941b3f07aad3f01e3000976470548c3068e0187006f801cfb06df01b7a7f64fc070d9ceb25f6d2c14ff13b5237b3001da8067801b3c062e01e2b06e8818b2564078e4032e6001070d41ab562a0688c1ed7fc02795e1077ec18ba06da01e29067f81ba0062c9273a076cc6f12841b7607d076901c676f2301ab4386156852a045a06569020178068c1e2806be418e106ee419fd52a079060ce1fb50e814b15bc066996901d41d81dc04b35a9060b5ea41b6d009d4239cd86e01b72062d819fa0a3520009d16f01a41df606d8c18b50789019f906dec18ad35cd46dc1b7107807188706abc9064ec1af5062f5c9c1b81b6d975c43b041a626b43ba077a42851d82cc3981e7e078f41bf406da93fc1b2200ed635054f1bf41ae5114b03fb25e010bc22456312485c962a054897cc026f21cc06c81b6c064077c41b3e062c01dff067d01b76062a01cc1c3d0ecb978041aa90c19356af07c0e14fa068f42b81b6306fbc19bb3b5077811c419f107f4b15695204f4127a7cb43a057c028c007ac41b730628c02e504c15e04260ec47652f572361 0x15b966d52b66b781c65067ddf18062f2e7ed6fd4b041bbb0d9a59ae62dd4a8117866973400b918b10c81c61067cd0d262d8ca812402e262a067946c01c75077808b419fd5255b3c97ed4b05d981bb842f665317640a060a5cc6810ca821806a2dd4a81662660070e819ec42da8b632a04036d8cc1001c7e071f5888ae81e30062472073a085fd5a90689c8fc1c710c19bd4a706bd5cec4fc4ed5d04abf59042412b20749c0071f01c7b2b8620068941ce0078e01c6f078b81811c01ce623d5a75fb3a45599dacc5068f5ce72e7b52c1063d92910941bae63963c739640a043b98e4869cc281070c819e4075bd09509806af4598c1cbc078d1c6651350e2062dc18f3124636130017ecacdb1a000a9754041c632c1cf8078a0f071941ab906aac1a69066b55a040f207af41e7c070cc1ba706d841855f058403f6d14176006c903b99884c98983a8025904c1130066cc4b0fdc39dcec5a43e53cc3ec006998dec5f119c1dad071a01c60078940372e441072c1be44bc18b75681671355344f606d845a58c03f98cc19b16316a9070bc1c2bc97d43b045b003b2e5011ac4e5fdb6409076dbd0ec1066e432d8ca01001c6b141e6907a901e6e07aa01c81e7406e941e3657d52707057e7e5072e1da5d9ddd41c76075c003a1d58106de0aa43a5d0e014b0071941f81b631616a5ce81001dfe301e2a)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1063d5ded6c262dcca810611c18b806f990faa32dca81b72d41b05dd01d2b072f9a6a46a613c1c8c75d63b040072a81ce32ff072e92d81a3c1a0201b24067e9fd04881e1dd96ac1df73f906ad01e757ae7a81ee0769c1d29072f05bc1a7e00cb645041c3d0f9071d459a60ad06c10ea821804467f6a1137a8c752a044dfabf71e811a917106fbc0071e81a28062c97001e72072f01c41e6e07507ae41ef4077d81ca9072c49101f1bad38c9e8ad41afb068e41a37068d5f8569019f3072ac1da2074901cb9179064dc580cacfec18f5168067edbf1ba8b732a042072c912aa77c1aa5e867c53a67a06d071d01a2606e540079c0bd98f81cc1eb707bc9ba41af9067c41e81d22064d44f81a37076f81cb5072dc9e1384025d9141260068c14e1799de918d00076402041be9062a59e19e99e59dc1c71219740a041a224630ca921806a758ca81001cb4072cc1e6a2f0638078079d81de463f072841a41d361c6f4ef1707a801e7e00b97450402ea50c100db94404186a0758d29d9f8cd9bec19e84a176e06dd12e90ec80096422059c41be112c073d01c7f85a942a059b81c68067e90e90ed0f01da5001cae071ec1de806307981284a9c1a750699c1a2b061a418bb068a41a65576076c01c7d075d01cf6072ac5ac1ca97b513a537641a0419ec1b7859732a057e54c07f870728c227b76d17b 0x11a8a5c972a0403fb2901eafdc9a07fb25ce4106ae03b26160100d8c206c060e01e3b07ae41ab81a3073901c3a070e1e847c9fc8680791df85f16c01ef5001ced07498d89aa81ac183700dcb6504183a00dc96104cec1c65163078e13dc1a7d1e13f9381ab56b56f506894252d1b07ef064f5a8000748ccfda9d3d81a7c341ab46f36332aa0b8064c01a01b64060d01af4078dc1a620097324042072fc76e2071fd2b0197d7e1463001ce807484cf53d01a7a2c1ab26f10b6064b81981af2069801d81d4fd58c4acc1ab02a8078e4032a5cc1060dc1e340e46bf6e10097522054d02070c81c3077916c7e062c01af99e01fa0a54c68147401a801aad3f0072e41cb50699c7063c41f4025c8481829721a05b0cb921805f92e758ca814a4001cbe33367b70182813606ba02c01cee554812841a366be1085d9028106f0087212041ded00cc01cf46780a9075d939c1a6d1b149db99d4d0ad641ae54fd068cdaec1ac1c2506847e073ac1d32076c81a7b074a81b350b807ad9cc8c07ccc1db80a9210805e89accf92b751a0545d90281141dbd4f56b20952108058e656dcca81a5cb72a0418bf00492616d06c123e42d0085102041a018bc0779e62dcc681001ce966d3250a2381aba1d3c81a286b07277fa07381ad01dbb064901aa407e075ad2f01a621a676366a00db41305f06fe418bd) (cond (Nat.blt j 30) 0x106be50f59e1ce4182732d103aa1ce012246f8dc64109043a81a690699cdedcedb88e80197122a63c32f37400a06bd9cddd84182e73606a881bae079ec03aea001060bea3b59681060a0197c7b27b03ec7727b1064b11801aa4070b0d9f5950424142f3e47377e47397e301b94df41ef5188069f81baa06ee019ba420077847801df756a07be432a14e010ea85380402a14d01ca8ed6b0418283f53e87aa7e206498192407dddec41a7e5f44e13fd36106dd95dc0081f7400207cec0074841ef06be3760fe07bf03cc1f3707dc867a746c7b70cbb01ae9081eb406dcc1afb06acde901a29068d5ecc1a79069c558dea9fdc19b5075d81cff4d59c88def42f9eec0081aea0f207cd81f71141ea47687b60fd07bed1adc99ca5cc01afe069d01a787a906ec019b4003c41f3511ed44bc3f01ea326107be91a98841f707a5074bdefc1b7d06cbc18f506ea41a6f069ddea01bb306eac1dee061ac182d070e4ab4792616d8ec17b841ee89ce972d8e8167d001cfc3716b90ee0f907a079a41b6806c98186606af01aba06dd85d01d6b069b100e043d1af6273d1c41d73074fc1d2c1f2065e87841af0074072c01a746f606fb81ce86fc76c0a952180402e5ccc1099f1dc447fe7e40aa7ad07191ad0192406f066001cef069f4192795b632a0406366ef67976e06ef6616d0ac1a85b62b065cad06c1 (cond (Nat.blt j 31) 0x4cd81b336b167a061941eb82ae066f5dc18b41cb5001d6a0768cef41b346b37fa33506cc819e00e262c5f8074d81cb46b015dbc18640c973180403bd06806cc9dc81ef53b8073891d88f9cc81aa27b607cccf3a00b9753805d996fddd41aa33be7b6523199d8dbca36e076981d6f066f42fc1cfb064bc1d33073b69ced06c1078ed5dc1ba0a7b653a053f54c5902c108753180403b706cb1aac1eef3b2072f11c095f03b0fecb60904a981ffd7b92332347b8078d9e801d333a7d65f43b07f5950241079b01ae7003081b3a3a5069f9ed8ebded41966074d00078a019270738c1e3277c06de5cc40701f6937706de01b6e08e8c1e27730731073c9ec5ad006c18ad0c606ebc1a717b001bdd83af681ee73aa072d15f01bea06f981e25067b019aa1dbe9fc1cf9ce93d8183e6ef066b01ea7075981d62060c01af006eb81ce82307a27aa0f7066c8ea1ce59a4e84eeceac192006ae01ce07b1078bc37af779069c032a54e01064c4dd0087fd65a061f2a5681381b68729541a040074d1bc4ea5206f9019e606f815d81ee92ff06bf01afe06aa81bb634606e981ae6060a81a68075801d32a8b973a05eec3060dca7b9064d41a3b7ba06ab4b37f7ed2357ee0ec9838041a64001d3d11b992801a6306bac02e60c81424001d2f6ec34e901d68201bbf067841dfa06eed5c41ebc37f072a41eba17d 0x41cfb07a9819bd06785ed81bed7b0069841b2d7357782ddeddac1aeb069f457646240605ff73b7611a852966c0ca870805d901a7606cc19841b345f9776721952d61b059b323b6568173a001a750095322042a1c86011d391ca54c681b93d41b04199ca4c428100ff029c5068e41971074b41e7c06f8c1a3706c8ddb81fba7ac7a6066dc1f343f7074852d41c7d061941a6706dc5ec0286a536410a05dbddb01a6c5f16610a87208052edca54c28173700fe028428c1f70760060a41f303f3073f52c4183907646606be52941afb070941aff0087641041ba06660a865380402594c81a86ed4b05eb52d01c6f06aedce594a81b95d42b05d9dce5482815fd00fc1ce01b65060ac188d314f94a04ac1cff073941e7006ed54942001e8506de1dfee5f596c106bc52d425d4ca014b106bd2e7594e8100fac1d81e6b0065403041bb106cfddfc1f223e5073bd28c9adcfc1aaf7e33ddd17b5e8d3b41ab17e4531143075f6a2d94e8152c6ec7e90018eb06dbc1d217eb2667ea7b206bee1f2e568167d725001c5d95d99f99ba4006ce818200832403e407be8c9c1ce1068859bc1f76075dd8c41b6b072e5cc8197f001b0f8c1da706ce1de01efb3be073a11f0991ce01aa8061c9c8dadc186636c07ce5ff953e106db01ae676c14dd4dd845fc73b641a0419e526a0a97318040075ad206da41ae3))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1b65d41b040077a41fb843e07dd0eb41d29441eac0739c1bb307de9cc8e841d3b3b406ec4187b07ad01eb2069ec1aad2c1ebe00b654107f6d95241db65409050cc1b6e060f47061ecaf0193006ea0aac1dec06cf8183e7e5181a2c7eb0ca9728041d31074bd0b32d7b52c12e86f397cb53a04b943b25ca0100183132406dd418bb077ddc9d9e4006ea8807dc5fa81f6b07a8c1cbe0d3b54c4187b060e418362a5001ba91c1f707e907da81ea2072f60e590a81069c02773061e418e206da0187442706cd00076f50c82ec1f6a42d074dc507db93ac1d613a70758c1f6807a801cbb06a841a6f07de8036191c1074e8e9c1ba400a8434041870ba8d54b04ac0192427f07780ab018223b106db818b4077c1c819c8007e981fa80a0241bb3061ac9c41a6b06cc41b23061bd3e01b73201b350818bd062bddb81de5068ac19819a106fcc1d3f07ab8007e941df107e9ddd50b41fc806ec81a6a061a81b30061b93dc1b721c1b3406da97901828739641a057a09bc1b21060d18cc1f6257a53d319640a055b1fe0182a7594e81b8d653a041aba06007ab41ebd06cf158eeb594e81524076ec18000b207afc182773606fe15a81dbe062a14e159004260b176e07807cf0da41d2307cf90841d2b06ded2fc18616fa7bb7ba0729d7077e0186f069c4f07f901a6307ee0197b0759d8b99cdbc58fc1d37 0x53f0186f06207e94ec81d6c7365b606ab026fa7ee078881bf6003e4a4fb061061b9cd56d5df5df826b46a41f06a3003e05253e8180186d7345b406aa9df1df41f2507181efc287c06f881fa976106b8031ef7a200fecb5059f81bed6ad727003d91adecc706af81be0781fa7060801fa3466075c1491f801b30078f53e16c81aa867306fb81dac141cec7ff07e84eb81d6856e7a50670869818a907581ec01a267aa7a906b881abc6ae66406dd81b7a7a663f7bc7670686b30697a2003d460a1e41aad06a9c1f22070f5ef1bfdaac1a216a6003d028ae0f3153d9c061a5cc16c01aa60729032d94a017ba007532405889eed9cdcac01d48081072c41b41ab701807acc1fa107dec206db01d3607280ad41aa22e6062992c83a5df404647ac5c1f7a3625a5095f15e41d7307b9000ec07de5607ac41cec07dfc3078d41df62e406e90acc1836081ffb07b8c2c81bea06ac8b80007ef11881f78541eb007df82078d0b8cac81df506e8c1f3a3603b1074b428a373b06eddcd81c291880df881aaf06dd41be906190187f061941b657ec24183d7f2434074e41d376fc28bc4b2ef300077b1185ea41f770a289433f73a07df4e901d3e3b706ed04066d81c7c06f901d7207b841c281c32594e01069edf801aad06dcc1a41be706188b84193506fdcafc1df106d8c1e212da8c1a317311dcc818307a5) (cond (Nat.blt j 35) 0x11b81437ff1b7b73d41b043fc192846b012e1e4058c18f60a30ad7aaa96d54b041de807cdc1ca007872f06ef818b701d552064841f601b417f6dcc6410fb0649119c065368a401f7e06a9c186307da81ab34b6065d418f533507be9bdffb29da416ecfdb41090519050f866e004f16401faf079a81e6206a912cc1972063c8cc8186007d9c1ab0321060f01e7276b06fc0cc772a58241062ec18ab0a566c1418b2062cc2065cc8941a2307a07784db41f30061e81c75066fc039606a88183e07d941aae4b1065c1ba023af0790602237aa076900344e48936dbd52c1076f01f2d0723ab066f03d43d802c1e31078b55ec1f2c061d819bb6bf07207d901bbf00407ca401c1dad007079a001c1c6300707ed00201dad00b079bc0281eb600907dac0241e3d008079bc01c1ea200607acc0141eb600407dac00c1e2757c002078fdef80078951e9f884941fb03f006fbcef41bed075dc1b41fb6532581f325149c1c6d316ec477efdb653905ab16b44141dfa7ea77206b99d9c1a6e196d07065b81e2a081bba069a819007e047812306b501f30071ac1fae2926ab077e5fa5dc41ae506fb41fb4530db65319041d4c420177adb6310904ee01d72763069aa0a58c6815af00a8724041968061d5ca58c6810c96528041d663205b25a54fe765061b1846372b76c2fe97cb43a05a011bc3e8b07c9c1c62 (cond (Nat.blt j 36) 0x1423002e82adea400b9432002e0197c0029819ed002cf23b65a81002c6a3b65a810028c19f6002a41a3900284be000a07a8001fea576d2c1002901aac001ed97290e81001f6a3250e81001fc1af3001e9edc007965a943a04007506ffc007a072f80079073940078073d00077074b40060fd3ddb900075076ac0075076c80075077840072078e800760ed9658040074562005e8fe40179064dc00684f9005d4f98017443c005cc18fb005d018e9005cc183a001e722ea013990a4006a06417006ae01926061d139cd981f7b066981ae43350819ba068e01df607d941caa067d09063941bec005bc1a41ac182c4e406306add39819a506494d94187307de81ae333498b753a058a81f2907f841e744c192e41ed0a67f0c2a81ab43b1065a019345fb064841df2181f635bf6dd52410729c18ac067c4006806616c06006ad01f2762806488d8938c19a2061c01f7706b80cc41fbf079c9139ec8867d064b0186c081be8063847067c04dc1e6206b06ae018e30e301f601f7e07de0400531010444b30638418af063881ca8241f3f077c00063061756781912f8182606ac5380197f063fccfc186d07dd01abd32e061a41f24076d418231bb06ced2e8406f9662d94e81082d018bf1750a406ab82a17d57c81dec07cf40079841f3c06fbc2880166681f73062edbb819ea001859060896064941f64 0x400831c1cad0030bd003341bc0081a850648800880678c00ca06b0020670648000642019819429274ee08283107ffc1e2a07ac01eae07b06bc83cc2d82d42d01a76069d01a7c07ce01bd2881839069901b801c40650a4981d63163576069d41f37dc9654904257f066f9b901a62069c81b01837069e81b40142841ca10670a20af00207c002079dc0082d00781a67068e42a42b428c284457a00e8734041f03a0c820107bc419bb01b068d82a81c41ea807fd40259504107b0a607c0698c2941fc2b81a6b07cb41d41ef7079c418e5c95db4b041b56077b051819c18b310282b0a087a953a04796a3254e81061062ac0068fc2841ec1c41e6d068c42941b01ea307fc13965db4b041d82841dc1ef2063801de80a865280418818ae0c8652805f079a01e6c0a7069901f267890a106f070743aa1ca010fea878049062941e72a36dac10690ea7208041f3136fa7c652a07abf71a81c65db4b0403002a59181701a7f0ea6528069972d2c1a65db4b041f3733107c881a3e069d8187c7bb3f69a810ec65280401019ff0700667c1ee1062bc1e39073681e7107db81b41b79d96fb4b041e2e2c1d800828ee00207ec400c2001d41e360744819fa06dd94ec0070e41901d6708e067b50bc070206e06a06b90e754bc1c3c00180206794e983002e8ed800bb0ae))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 3 4 6 <;> decide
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
