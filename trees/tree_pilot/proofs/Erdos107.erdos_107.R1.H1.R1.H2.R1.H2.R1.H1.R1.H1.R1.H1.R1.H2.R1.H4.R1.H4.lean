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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,false)],[(838,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013d0edb84804013b0edb7480400a60cba7480401370edb6480401350edb5480400f00a9854804007e0fcba3804012f0edb93804012d0edb8380400780cba8380400e60ea98380400e40ca98380401250edb7380400700cba7380401210edb53804006c0cba5380400ba0a985380400fb0edb4380400660cba4380400b40a984380400f50edb8280400600cba8280400f10edb7280407032e9ca01003b43b6d4a010180cba5280400a60a985280405032e8ca01002882a60ca010038c03fb6d0100e00ecba4040300372e80100a00cba8404020032ea081001d8032a6081001d0032a600100000017c100cba7404007400d987504007200b987504007000b987304006e00b987104006c00a987104007500db96104007300cb96504007100ba9670400c032e194100b06d00b98610400c032dd94100906900b97610401c02a5d941001a002a1d8410019980098765040064580261d8c100f00a9852040480261d5410100098753040000002f04021d940100b0098747040240261d1410000000fc100a9832040100261cdc100000007c100987330404c01950c81011006543004060f0064323040580150c8c10000002bc100b9613040000000f04021d84c100b140190c54100214020000037c1006431304018018c8441004005321304000000cf0430043215040000007f0400001bc1 0x1009a09ab6d0c8641009989a2e50c86410099099ae10c864100988992610c86410098098add0c8641008f89825d0c8641008f08f88d7d90c8641008e88f08cf990c8641008e08e88c7590c86410040a900dba61040086c0008480023223422bb643219040230232229964321904022e230d54321904022c22eb54321904022a22c954321904022822a8543219040226228754321904022422665432190401f26f72e58241001d36ea58241006997dcb76090401efdb876090404f72d84241001af6e9842410079b6e584241001a2ea584241005db6e1842410078c6d661d84241007b87c079d90c84241007bc3fb6ea01004e83fb2ea01004e01fc3b72ea01001f43fb726010079c3fb6e601007943fb6e201001dc3b72a201007843b6ea201004b03f2ea201004a83b2ea201001bc3b726201006e43b6e6201005d03faa6201005c83b6a6201005c03b2a620100212e005b43f432ea6201001883fb71e01006b03fb6de0101e0edca780401a80edba780400f30fcba780400f10ecba780401a20edb978040503b721e01005f83b6e1e01003a432ea1e01005e83fb6d60100c0edca580401760edba580400e10fcba580400bf0ecba580401700edb958040000004f043b721601005ac3b6e1601002d832ea1601004903aa616010048832a616010058c3b6dd601002b832e9d601004fc3b6e5201) (cond (Nat.blt j 3) 0x1377532861b040375377432861b040373328741a040371328541a0400e4542761b04036d532761b04036b36d432761b04036936b432751b040367327541a04036536733e432651b040363365432521b040174759210a040361338432610b04033f432510b04032bfecb9690401adfdba9690402bffecb7690402e5fed97690402e316cdcb97690402e1fea97690402bfeca97690402bddca97690402bb17fdba97690402fcfdb87690402fa160dcb87690402f8dca87690402f6dba87690402f42e6dc987690402f22e4db98769040171dba9759040134fdcb6190400e6fed96190402e7fdb96190402e512edcb9619040167dba961904027512adcb8619040277fdb7619040275126dcb761904027bdb976190402bcdc876190402badb876190402b8ba876190402b62a8d9876190402b42a6b9876190400adfdb65190400f6dcb65190402abdb9651904012dba965190402ae0f0dcb62190402ac2a5db962190400a1db652190401b6e908641004db94219040000009f076dd0864100aab6e8c864100aa36e4c864100a9ae60c864100a936dcc864100a8ae9cc864100a8365cc8641009fae5cc8641009f098661cc8641009e8997b58c8641009e098c19b6d8c8641009d898499ae58c8641009d3654c8641009cae14c8641009c2614c8641009badd4c8641009b25d4c8641009ab594c8641 (cond (Nat.blt j 4) 0x12e4cb8d64b040272ba8d64b0402702e0cb7d64b04026eca7d64b04026cba7d64b04026ac97d64b040268b97d64b040266c87d64b040264b87d64b040262a87d64b04026043c987d64b04023e2aecb5d64b04023cba5d64b04023ac95d64b040238b95d64b040236c85d64b040234b85d64b040232c75d64b040230b75d64b04022ea75d64b04022c975d64b040230a9cb64a04022e98cb64a04022c97cb64a04022a75cb64a0402282ada97b64b040226a87b64b0402243fa987b64b0402222a7a95b64b040220a85b64b0401fe985b64b0401fca75b64b0401fa975b64b04027da9b654a0401f887a964a0401f675a964a0401f43e8875964b0403e6879654a040273ba9d63b0401a685cb63a0401a4a87b63b0401a23be987b63b0401a026ba95b63b04017ea85b63b04017c985b63b04017aa75b63b040263a9b753a040261a9b743a0403ab85a983a04017487a963a04017285a963a0401703aa875963b0403a8879653a0403a6879543a0403a4987b32b0403a2875962b0403bd438742a04012e942d61b0403b7b32d61b0403b5932b61b0403b3832b61b0403b1532b61b0403af3b1432b61b0403ad832a61b0403ab32a741a0403a932a541a04036c875961b04036a874961b040368872961b0400f6842961b04037f832961b04037d732961b04037b532961b04037937b432961b040 0x4f803fc8cc02a50c814b52fa290d04a1500a74260550a721080469889832e1d601cbfed8a04392d761ca81bad875a0428032d486014bc52a741a04023d5313b436a0fed64804c9ced49d8ef4b98a891cd0c0ff8f943f2e62012f6ba5d63b049f0aa80294c981009761304294842012310a97438042a1d0e011231790fed98804035951413740b1ba7d65b0429d50e01bad975a045c9d4a586c10a87528040574caedb9a040572caedb8a040570caedb7a04056ec9edb7a04056ca9edb7a04056ac8edb7a040568a8edb7a040533cb9ed6b0404e9cb7ed6b0404efc97ed6b0404eda97ed6b04052ea87ed6b0404e9a97cb6b04052aa87cb6b0405284fa987cb6b040526a87c96b04036acb9d65b0403a3ba9d65b040366cb8d65b040364cb7d65b0404ee987d65b040360cbd975a04033ecbd875a04047387cba5a0404e6987b65b0402e4ecbf64b0402e2336dcbf64b0402e0edaf64b0402beed9f64b0402bceb9f64b0402badb9f64b0402b8ed7f64b0402b6ec7f64b0402b4db7f64b0402b2d97f64b0402b04b0987f64b0402aedb5f64b0402aed97e64b0402acc97e64b0402aad87e64b0402a8d85e64b0402a6b85e64b0402a4d75e64b0402a2b75e64b0402a2c9ed64a0402a0b9ed64a04027ec8ed64a04027cc7ed64a04027a2eacb9d64b040278ca9d64b040276321ba9d64b040274))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4cac1c13a02ee16a50a8106100fd16ed1a11802b0c845fc2ac70b02b307354b852cc3fb65e010b3cbfed9a042c181ab0cb97380432e5d6012ab1e5781b65f5952810fe42306b00b84fb9188dacc9d0e91910c0ccccc4b9c61c32e616010ae421109821ea596810753208052a8ecc1b9206f1b8017d8af50f8d9d0d8cbc2a5952013fd32232c00cb984050a8b84019040c12f443943d4760780633381a41b81fa2b40a6087410805380290bef725d064117a4b700cb97606169d0e810cb753804214c82012ac00f8169d0a81dd0b01e0df87e45acbb50d91bd4e01f09fcab41b81f94884c5f53e5284f04b247f00ba846043faea20100a98300616a50e8187a943a049d032e14e0100853260432e1ce010cb832806e365d681085210806e365ce8107926f0873208050b87d65b04ab8d654a041cc03ae9d413e407300a7522044b1d52586c14fe205cf2ffb5e8182a541a0449c2e084201b8d752a04052f00ba7460432dd4a01178b7d654a04ee821d50e0100e909dc197b59442415a127e009d55a559ce88fb0026184c12644e5238749b983f52fe3ed3f742e4f92b613006000a8424046dc4f4184ed03fae1e01ba8d65b042a150e010f6293a51dc02a1c80100a875005d6a10a8122f56507521080431c84201852961b071f614a810cb8528043b0700dd099cef8fa0bc46acea153ea131227 0x1002a02b050ff2681849c5c070710760029cdcd380cf432e10e0133800db986048c42a6a2e5d6814ad0fb2640ecb858044885ac4814a1d068106b45d06582c1b84d61b046c8ca10428106a0bc012ec1f8ca0cc0da92e4cf98817f82e1d0e011210b87528042e1d4e0100b8752042e5d0e0122d1b92ff2270a51f93375645928802e10901a5b842a0449c4bca52b741a0402e1480152b841a047e03c6106582c10ed985804c9d042811a30cb732806df650e81001b96bc44af34d906805cad7650e810cb5328040ecbf98b04e0ecb5280469c5b404ab0684a52fa4a332800dcb87056d8d9c7943e03a15f0f84184784e0f91200ca87580402a1d4811f92eb1f51f35320e90ec8758047b0398b9039d6acbb2eb650e81175cbed98a072bb662814fd4a20eca3280696e50e81a5b872a07b3f6628100ca534043b05eb2b65d6810f3011dda4752fa33a0eb46d1b85a93623605ab53d4ff4ab0be2b807232a122601dc1d01d43fb2a201fed610906e35d0e81b8d943a04036e154107416d167196bb2fb65e811bc1fc974d61b042f02a5d4a010075413055d071e924a007d06b832dd0e0106107c00b754106dd3586c175a943a05d4b586c1b54d61b053df2bb5d6811b10ca5418042c47815ac04a546400dba9504c982dc6c8cc8690ae120cb943804032e5d01202a0e806d0036e1d410b51e7) (cond (Nat.blt j 8) 0x1543d43d87ec98c8f43d03b5d4a01a8ed97a05d53586c12f00b9752804ffc32e60a01a8cb95a060a5506812e00048c484b9d094acd09c036ea18156f3ee53d3be3e21ba06e1b30aa0c9743804fe4d00dcb90050b10a832e60e011260ecb98804ea85ec4ec5f43a0af88d82a150a01143bc1c40372a0813fa5777101e80e50f20f0554a5d06810c954380542f2003e54d0ee49f478ea2dd0e810e10ea8328043b6a3b5d681003ccae4fdd490fe4f854b8ead8b14c0ed56cd5a81c5319a949e549a56dd0e817e612d86c163c075541760b04eb0026150412b12e912b58e9400f05293a63f406b3c3b8ad0a814acec0388032dd50112100db74104eb089828ca3ea6635b70fec9880402e614c100d9855046dc2dc2d038654b586c1b53d61b0727b5d6810ca9528043254c6012fa00394aa5480e9403fb29010ac53b386c82e02b405385a13af4fc37978036e11414a54fdecfdbaa05953c1b34f2952b61b043b254a01183c43b2dd601a9cb75a04dec7a42a54ca0195cb43a0403a64f537a3ae23e0ecb838044db8320905884036f5829d8817f262dd0e812b223a20a00e853c0dd459ca9c025d504128e6303498002e5d0c157152816d237213925d2d86c1954b61b0505f62ad98cb75a042a15060100dc98206a32dd681237075105009f832a5d60116527917f0ec9758041cbb3f6e681 (cond (Nat.blt j 9) 0x1365463302a5d4e0107829290dd91f17c42982b60e5d0a810a8320804053c1b2359981892a58e401e173c6b11a76650087530052d51dd29d0f50b58dcba5b973a0405fb6fd6fb4e74a93af37347f17b37d43d43917867c1be22f3616355243473f3316b863217a4edd0a812109d84281439085420804021d4c813756aa012919dc80a9320804fb53850dc81a90ba435fecb619046a4294c820122972dce8163d0feca58048b400e71804bb43100b743004eb8eb0bd10baa72dce811a2638985b43b04042d1fe6fd23f17f63642b859743a045fc07645a257c6ff0e01fc015886e50d96950a8376357f5a157bfdb6109057d56f9bf4da4cfc7e87ec2f805ab5a51684345a13fe67f1b75a34244281223fa3f21216205b50eb46c2f857746a1660e31fa0c8743804021d098132a0a50872108054a1206376c1a41f50085324040215090100a532406a16d0ec12ffa5b743a04488b912f8ae8036e5041271196d059a165d0a812ea162a8cb97a04c946c8ed97a041f03fb21601004e9198cd988d8847d3abf6e6810eca858043faa160143d2275ed120a5cb72a06dcb586c1015c50815b4fa99ad5bcfd05a8b752a046806c82a0842016e22b62f25636c207d06067b0b43ec061015b0fb4021d48011af2f050f885008732004eecfa401d4c9c1405d02e5d4e01425004b168559cfb05a432a0ca01 0x10cb953805ea8de81d58b60edd0a8107b07c095420804fc0ec19a404b385b743a04dd8cb826670a107b013f418802e61481007bd2bc2818f0f8c2a5485494fbcedd9ec7b02cc02e5cd810b35222204ac221142b82d02dc4b807a71ed27c62853753552b5295234ff4b96621ff0cb7508054b07c16add64c82811fe07756e85cb93a06972e4e816a952b1a6ecfdb8a041d86a068d4b8a6350030800df894a94809a801e36b016c007908cc1ec74a40686393a84cb00987500503ab009754304e77276e76a2b600985470553ef1b32651e45aa3a12fd37107b608891bd3cc29829c367912100ba851042a404f74e74236a401ef51f81889c02a1d4e011797a436d47b6aa5a62610691e933d4f3a5b843a051899d05d4d907a429d04201017f48a4df91e81c5e62f1742473a218e062378009753504346b4671fa1f23e933700dba840401b77b04ed4e91e30ecb978048e8184d981f01c01ec037d658ab6e5d52410087536047987d15c84e47952dc6c07b53a4dcc7e51851b47cc7c0022137646e4720695989c45e716b66a5ff3e21f34d18031e54700a6a8b753a052a500b343d015ac195c33c4c046f624206847854b51b4788254c8201008543404f84db402a5d401679192c0cf032e142013fb008743604b7e165842813354bf1ad011a1c84cb002ea1c4100ba743061edd0e814a91851bf1b8)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1220325410a04880026a52a395808e03b650e011f14bb5610cb942806e53586c1101c41c908c5905d8580ca504281b9d753a04501491289488b1601710095322060a54c6810cb9328054c5d82c1b93d61b042a4c420102a365d6810d97538042a14ca014f8008e53e5ec8ef42d0029d0c8176d4ea5247ab6a96a552c32253816c2202212e937eba4d61b0402e5d04126663f1c2cc8953d08b047792bf2241b60ed975804ca90428136677b1f2008cc7d4ba83294ca0100d9743048a4da4023067d6a17a942e4e23f82762e81fd2753627731eeba5d94b05dd92c4027d0683f20624ea4ee72f48573f07c26126f4ec4be4bc46a26000a953005ef4ec5cf030ac13667a52d3e50aa3f5273bad973a052b9dcc04b74a35c663c0b14270b201aa0e4bc0642793ee793a9bb5985b943a04eb4e8de0d0a4222467e6e143b3ff26a2bb5b04b75c05343b4642f402276f85ee7287a56b322b22a00b983205c759610a052cd2c56a09982dcc82010c8320804032e4d0187cb93a04036dcd4100c84340432cc82011bb4723741e701726c3e1452f5ab5b81bf94cc47a12af0611b80a8750804ab4fc802e1d0c14b92b767033722e0a73a71ff455f924daec2a4ea541b8019e14c12e8ef821f54fa70aac8b4e992e07dc8b0052f4b53bd6b166642923a5a02c7f402e5ccc119ca48ad2d8025d4c81074229067 0x42dcb89298dd868cdb85e0547016c27927e01cc92cd3d4dbde9978da0fca8580406f856d0b343577172608dacdccafc2d1cc12c53ccdb418203af31bb002ba6f70e963843e6731791a5a5cb92a06971d0a811654300b92a11a452c17452472d0b1b92d61b04aed68406f377900ba85204036ea14166d0ed3e027185cb43a05dcc3b214a014603641f217b5b83a67686e3a5cb43a0614ad86c116f36001394b9dbf10b404ae1c06ea2ad6a46a253f57956956d4717be5cafc7c0be89fc7f95acfa5c805a81d0bb002a1950122036406189bdcb27500ed9650403b699413720767232ae00da977051bc308072618a8d6a10d0ce401bb26f373ca7ed6b046983f29d6014774311fbcafdb9a0401e36fe5a133442f42d1fb1fa00a899dd9e9c81bb4036dd0c13b96f43bd00da61304036d84c1273275752a61b05dac72a2109e5cf06fc233857c26632f1f64281f501be06dc6f52c46c43254ca011b50109ccb06855ed5e432e54a016f54361ba0c95428046b46c805703f25682201f52606e54200663217bb01ad09ddea14a558d4cd4dc18277f06a43fb0f200b74320402e1d04106b79ea0c9def8ac1ea8036e90411bf2b33a46e900cb9800402e60881685ec3b6a0e0100a8324045985e84fcd820add0681238191bc025d51414362b432626b16682b541a0402dd488167537e4227ad1ec) (cond (Nat.blt j 13) 0x6a2e54e81060e5ddd64e27ff00a75410400617f3377064858f9663463c448ac815b945b07b022f03e66d4994b9eb99800ecfdb7a046c43b1d4e014f5018e9d34ca0036e5dc16373727f66ee6d7bc4f4cd86bc23b52be1283bf1396a613b13a1b17e313c4b12e000c898d07e85907b1dbd4e0077f68dc0f2802ea5cc16347f36eb617b18d84ebabf6e281eafdb7a043aa1d60114785da128c4635dca961905e89da43b2a5e014f952b4ef23b34cf06d56e5a90efccb8784801fb5b943a9d0e011c036e5d4162e1bc76347e62c41791f8d3f94e93f002e9d481243b29d6013371b000dba75056cc8d59f8ee4ca06ee1729ce8101f99af8b5bf063b1f89dfdda1ae13cd3a4e94ee445b132606552b1bd7bc7ba3ad5ed1bc2303a43eb3e7fec9619058889a7abf7268147b01db8baddd93b9df13c1efdad5d95f8daec85bc063a43a9d4e0116c0ca753804ec0eb1fcdd943aa50e017686724b7ca9db7b045ad7f1cdfabf71e81a8c753a052b006e106389bf8685dd5cf93a52fc5fcdec06e01223374ac0fc5a80bb5b40c18e16fd1a07a673d00b9751052f45f4de407297642e67230b95b21203354aa0fa5a600dcb770529dea1ed9f99ff80372e0c1062995d981380f30bc46842000db7450402ea51c143c1a40f722532f6a506f3f43f2503b6a1601303fb1d601180372a1c147d1a50c036e61c1 (cond (Nat.blt j 14) 0x50f08c892a00fea8380403aa0c816205ec00853220403a14d41061e418775b200ea856050ac3a94ca0123967646406099a8297260e8107f67901c85fb018617397e35644204343697f456c5a07fa56e7bb060b1880196100b653504f009543405680b67246006088477d67c6383ad37f1f85fa5a40bea5c973a04183223542b07b0ec9858059d007a6060f1cd14fcfed0f5af59bdffd0bd7965cad86c15d1d853a73f8985b62b06a16d8ac1060b48c19801da9725ca813f64ef00182f44a94ccc3aa54a0142501f81dfdce8cf5ebdfb8183572d060b418b97ad7b54fc09ef48acca81dd5e02eccc4dd47fd8b8e847e8f01efddf9ce5ed8cf0183472c060b0ffcfec9060a8add5e54ccdd07f89858b4e81084e0fec958047e0a8007bd77c737064a0183272a7b45353f142533a7e553d7eb53f060a802614c411b1009532404388a884918a42548420100c97540402a5d5013fa3fc7b10c18b17a57ad26e06f0ad7b51f23f81c329d4a010003b2a0c1a8cb65a06a31d0e8127276646f5b1752b61b043b1d4a01a8cb43a043a9d4a014f343f06701c8deb8dfc1a418233237fb16a060c419213e46ed5e01743f610cadef1e95ed94c14b86b418818cfc8fb818357a70ea953805ea9085ad12ca9d65b048e11c1de4183b0655a84f063e06401fe18e5612875b974a056e09e48d94913a002a54c81 0x4036d944172c72afed6519056a52c418280e2060e122fd5af2f12bd4a901dc5a89edd47e100875440487e218182872167b00874320418f17bb6f00cb95480432a58e013e300b965105c9dc95c8d1c568d2acdfc182a32f24a00183467c3b16ee7263e101eb59edec0d7ba0a87548051e82e1d52013b106291de83aa10e01063a419a97b5062b5db48819e9ee5ffea2d952816ff6fddb6510905ca15f12919f818237fb3f118183c73d111a82d4de0eecca3725946410ec964804006281de018280ca973804bb15f8b80ab11b00671062d1bec2d1ce594a811803f81e30e2061d030a26f37fe6bd09fd9bbc7b42b5d982ac29806e00b45ae061d403a77e40e0061c818b01e1061e1db818be062a0fd98e58c41e092920ea0b04bd00db9430402e5cc810d2dd8cc643d3e42620f708d94d80d01f9df84e918d81d42f4186f3f31be06294187576b062ed8b8f0ad00b975204443b3e22600f54331461dd993f5abca980372e5c16ac6fe4b8061d5db49ac99869c5f99b03b4ad88c03aa97250a810eb4f336a01ff8e802e4186b632071087532805d6e50e810bd3ed1b8061fc186f765062d58a0900db945044a92b440eda758052c82953d90d41909810e9f9cd9003729dc107653d069016d0dbc18204f800183c0e500ca852049843956a0ae0321cca0123d43b01ecc18697617eb56c428231))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1061cc181db1da81bd7a93c9bb1b061c4186943f6ac105dcddb725d46410ec9738040066d4fec19b36e17f3481cc19f27fe063d9ed89a4182246e6b1064c82061c1d06c6e943c6a9060801a1da53bd79dfe818f479f4aa6bb32f3e34e74b52fb0705ed0019b4060f5fc8fe9b8114a96ba6ac072067c5ff418f57b52687f9063cdffc19c1e5c90375da1d981ade066893b9ba173f6061950ed5b9aa03ae5ce015d81724e532d0019b23f86be28f4a76b80707ff009651505089aa419ee7fa063c9ec8995fd032d952015f84770ca943804192a065065a0186606189bd6eb5952814a562e5f552c14bbca9ed6b04fd4ee9a83b2ff5ac1432fd6510905af80066a419a7060b0fbdad5bec64626a5064999e419dfd1d6f336a47e6af6a171fd9e00a8434051892d12f8af52431210f01927063bcfa8f807a5fddb993b99e82e5d520182b751a049add46582c16b900fa9ac0189fbd741fc5c815060ddcc1aa912856832a10e0160ab52e55d4d009743206e75952813e30018293e66ac18195bc1be9e066f5fa418e17a12342dff5ac909c019440c1087510805cd9fa517eb3c183172a6a46fa7e3062f5ab0773273c212e1b060bcf9f6e5d46410c97548044ed2b8bd803e16a765fa0c3419b87e4062f1df08bc67f86ad4227687e61ce060b9c9da848063e1f8018ba06380183600b97310662d95281 0x4191f47b063817c5ead2b1c940062061a9ce018c18af0754720b657406b0608c18b33a64d525e47a7418bf066c5ea8187d56e67e72472000a9430052c8021cc9010fa0e873280419a473b32b57707c438627061d88e5ca9506810a95438057954d61b048e61fb65681066c95f50a4069b46a0697c18ab37e2cd4fc0ca8738042a1cca010a87308059c5bd4186e77d779061f13f509c3fb29e01a7cb95a0588402550c81739542a050fd509842c17be739420a04050189181c9b25f596c152b0a301375f43e7243c1850068b0cf8325cca0162f5e972100a9732050fc19670679018657725247aa854961b041fd4d464ed00a873405991b8018610b85438042e550e01536541960b051ccf9d1e4ad819386e3232019a87b65b0402a1d4c1062853a400818704ae00555a80015cec015bd9e80011cec00de9000818700ac00f06094182442c6f2062e018a177663e6225366ec4be14377a07d070067f5489481be91b5ee423603f44f84e632c0a15fe0018a97fe7be6f10608ce06090d062dc18a063d53500b65450419fb07b6f846b7b7778520061f43b2d8e0100db65304035951c100b651305dc9dc1b99084d98dfbfb2d464106280aa97cb5b0725f552c14b400562a004667003066f800819bf0019b8066d9fd9b901d819f5060941823060841ac18f97b926c552b51c5af9ad019351418aa) (cond (Nat.blt j 18) 0x52cd8e57b4fdc00a6062b42902dc29c1869062a42d42ac18f73ea0773b6079662288b15f98a057685337640cb6fe87c943a059a5afc5a55569062f018c856b6ff0659cd6716af071581c11d400a50b70629c18ac77a063d55f13d41b41992f0de21fb5968147b5670e206a902fde85ad449000a20a70a00b50a3063ccf981cc1d418e777e093cc4a4183d060a81a2e06907e4ba063fdfa80062a02c828818640b10a60b44ba061b018f2155e489c606181be5995aec29cc8201164061c418b700a753405d6f9065859ace06b3c1ab23b5968146e1856a8001f5dcc18a507e0ac4ad0a20b00ad0ae3e106e3ad069c81876063b81c01a790f10a65af70021d0d01060edad818b30b7543805585bd56ad99d0f19064f447e17bd06380a2b60677772c1992d11ac18660618832a14e0131a9032150e01002ac1f5db818a04a8063943b02856064e999018375aa060e418e973a73448192e356e919c452b7300cb87280432a1ca0131199880184188076b0a60a50a84a507307a5227376610e95a7369ee54a81a7b953a04a7335fd4ac87cb95a05e76e0fec87805c46a4613b823b0ca85280723b656810095413059e032150601001c418b972e060ac3dd0ba1ee50e81a7b943a0419b700a73240402e1c8814fb720001e91dd5e419e65f9ba8d63b0729f596c10ad00a832204f066ed0d10c96980076 (cond (Nat.blt j 19) 0x56d038ae5f596c15ff0c3ac2e1eb43885ec3b2dce010018f00ff0f10f2120101aee5b10bf51ebdc068065b8196a7ed00fecb5042fd7e13e1ea82c18c02b9ae21fae5681003adf81900874300419205247235ab47d7fd084c4406195fac5a41966003edef8032ea0015eb0e30619400e70eb0ea063f5484206106584a5a76a26a010031e9c1810d7fb2a5a4167212000193e063e8a7a549e065b83b2a0e0166e5730eca438072b5952810819610b319df9ef94c400e00f20639ded418f66f95a118e0bba8b973a044fddf1ef14bc00ef7fbdca9759050b019670018e37b113c0fc0f60fb002fdec02f02ec3b5506b8c18207fe00b651104fb0394506af001950d410a9653805bc44c95e509ea1f2d6c10658419311eb002dc2e839418780e8063e9ec53b9006af9fecfa0dc044f15217f91790629a1f2d96815260ec873804bf000b3061d418b50b70b40e506b8438438838cd5dca81aa96226ec176062ad5d818e9070615e1cb019745e267e1dfe018f77f64ee06107e4ef7ae065c019660754108053a8187c4fb0d4e32a3596c153619080067fdc8541904bdc3b214e01002b4186f0b10aa0bd063e5c999e1c905c01a8196e061addb94e450eca8780436350617ab065943b2dca0106106306276253d002ac2f02b939584b53b55380659d7bd4c19e59dcbc88a000ad06897b2be62c17a70ef 0x401031c32e5d201003060ec00c3e4498588008499e9c00df9000818ee003fc18b3063cc3d04883d448df5c706bcc1af10761b4)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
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
