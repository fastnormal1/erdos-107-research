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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001d0032ea101001c8032ea081002c003aa6101002b8032a6081002b0032a6001001a8032e9c81002ac03661d41002a402a61c41004b803b6d90100188032e9981003d4036e5941003cc036e58c1003c4036e5841003bc032e5941003b402ea59c100700db86504014032e194100300ba8620402c39402e6184100b0e300b976104006100c87630407c02a1d8c101d00a87610406c1a40261d9410190670098763040000005f04032e950101f00a98520400600098757040780261d54101c00987530407c029d950101800987470400a800b96470400a600b96450400a400b9643040000000f04021d90c100a00a98360402002a60d0100600a98320403001d94d810000000fc100a9822040000001f040261c9c1001c402e589410000000bc100765220400a000e432504007e00d432504007c00c432504007a00b432504007800a4325040076009432504007400843250400720074325040070006432504006e006432104006c005432504006500d421304006300b421304006100942130407c019084c101d00642110406c0150844101c00832120406801cc84810180073210040593004321004000000af0402e580c100b006420304025100432070402401904141007006410104020014840c10061001084141004000009f04010840c100000033c100000bf040000007f0400001bc1 0x10cba7580402770fedb480402750edba480402730edb9480401a70cba84804026f0edb74804026d0edb64804026b0fedb380402690edba3804017d0fcba380400f40edc9380402630edb9380402610edb8380401750cba8380401b30ea98380401b10ca98380400e80edc7380402370edb73804016b0cba7380400e20edc6380402310edb5380401650cba5380401a30a9853804022b0edb43804013f0cba43804017d0a984380401a307654380401390fcba280401370cba8280401750ea98280401730ca98280401fb0edb72804012f0cba7280401f70edb62804012b0cba5280401f30edb4280401270cba4280401650a9842804016b07654280401610a98518040167076541804013d0a983180400fb0cba2180401390a9821804013f07652180401bc0cb32180401ba0ea32180401b80ca32180401b60e932180401b40b932180401b20a932180401b00f832180401ae0e832180401ac0a832180401aa0b732180401a80a732180401a609732180401a408732180401a209632180401a0076321804017e0a5321804017c095321804017a085321804017807532180402003fb7101005dc03fb6d0100400edca6040000004f0403b72881005c003b6e9010029003f2e9010028803b2e9010028003b2e801001f80372e8010059803b6e5010059003b6e481001e0032ea5810058003b6e101) (cond (Nat.blt j 3) 0x403a20abdcb21090403a0dba210904037edb9210904037cb98210904037aba72109040378b972109040376fd62109040374ed62109040372fb62109040370db6210904036e33db96210904036cb95210904036ad652109040368366fe42109040366364fd42109040364362ed42109040362360dc4210904036033efb4210904033e33cdb4210904033c33aba4210904033a338d942109040338336b9421090403363349842109040334332b742109040332330974210904033032ef64210904032e32ce64210904032c32ad64210904032a328b6421090403283269642109040326324f542109040324322d542109040322320b5421090403202fe65421090401b10fedca80403200fedba80402340fecba80402321ab0edcba80402fa0fedb980402f80fedb880401a50edca880402f40edba880402280fcba880402260ecba8804017d0edc9880402ec0edb9880402600fea98804023e0eda98804023c0eca9880400878c02391f90cba9880402e10fedb7804016e0edca780402bd0edba780401f10fcba780401ef0ecba780402b70edb9780401640edc8780401e90cba8780402b10fedb680402af0fedb5804013c0edca580402ab0edba580401bf0fcba580401bd0ecba580402a50edb9580401320edc8580401b70cba8580401f50ea98580401f30ca985804027b0edb7580401af 0x100fa7b2a5da4100f9f72a5da4100f947c36ea5da4100fec6d772e1da4100fe7b2a1da4100fdf72a1da4100fd7aea1da4100fcf6ea1da4100fc4fffb661da4100fbcff7b261da4100fb4fef7261da4100facfe76e61da41011a468f72e5964100687f72d924101197f6e592410118c5f772e59241006d36ea5924100dec5e772e1924100e976e5d924100e8c6baea5d924100ee7721d924100edf6e1d924100ed6ea1d924100eccf87661d924100ec4efee61d9241005a772dd524100682ea5d524100ee7661d524100edee61d52410058772d95241010976e59524100da6e6195241010844ef72e58e4100d9f6e5d8e4100df4eaee61d8e4100ea6e61d4e4100fe44cf72e58a4100fdf6e594a4100fd76e58ca4100fcee594ca4100dc4dfee61d8641004a7f72d824100fb7fae5824100faff6e5824100fa448f72e58241004eb6ea5824100cb76e5d824100d8f6e1d824100d86ea1d824100cfcdb7661d824100cf4daee61d8241003d772d9424100ee76e594241004aaea594241003bf72d9024100ecf6e59024100bdee619024100cbccf661d9024100ceee61cc24100ebffb50c24100eb76e50c24100e9f6e588241003df6e98424100ec7fb50424100ebfb650424100eb76dd0424100eaee9d0424100ea7b590424100e9cde6e590424100e976d50424100e9bfb48424100e93f6c84241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61da50ec10158e1d650ec1015861e594e81014fe1e590e81014f61e550e8100b9f2e750ac100b972df50ac1014de61f50ac10169ee5b50ac1016e650ed8ac1016ddd0ed8ac100bd2a5ed0ac1014b661ed0ac100bc2a56d0ac100bbaa4ed0ac100bb2a6d90a81016ad0ea58a81016a50ea50a81014861d658ac1013fe1ce58ac10168e10e58ac101685d0e58ac1013e61d650ac1013de1ce50ac1012b618e50ac1013ce1e594a81015dd0e5d0a81013be1e590a81015cd0e590a81013ae1e550a81015bd0e1d0a81015b550d90ac1014dee5b506c1014ca10e986c1013861ce586c1012fe1e588681012f61e548681014fd2ee1e4c8681014f6164c8681014edd64c8681014e5ca4c8681014ce106d82c1014d1c86d82c1014c94c1086d82c1014c0869d0281014b886990281014b0869502810129e1d2582c101496106582c10148dd06582c101485506582c10148a086582c101481c86582c1013f9486582c1013f13e9086582c1013e886590281013e1486182c1013d93d1086182c1013d086190281013c886150281013b5505d82c1013b9485d82c1013b13a9085d82c1011b13a885d94281013a085d902810139885d5028101391389085942c101389485902c1013812f9085842c1012b7fb2e5a4100fcffb65da4100fc7fb25da4100fbff6e5da4100fb46ff72e5da4100faffaa5da41 0x406edcb9fe6b04066b87fed6a04066987fdb6a0406e7cb9ed6b040623cb7ed6b04062bc97ed6b040629b97ed6b040627a97ed6b04063dc87ed6b04063ba87ed6b040639667987ed6b0405ffc97eb6b040635a87eb6b0406e8caedb6a0406e6c9edb6a0406e4c8edb6a0406e2a8edb6a0406e0c7edb6a0406bea7edb6a0406bc62787edb6a04062587ecb6a0405ebc97db6b0405e9a97db6b0405ff62d987db6b0405fda87d96b0405e3a97cb6b0405f9a87cb6b0405f7625987cb6b0405f587ca96a0403adcb9d65b0403e4ba9d65b0403a9cb8d65b0403a7cb7d65b0405f9987d65b0403a3cbd975a0403baa97b65b0405f3987b65b040663b96fd4b04037bdcbf64b04063fb96ed4b040672caedb4a040670c9edb4a04066ea9edb4a04066ca8edb4a04066aa6edb4a04066886edb4a04036bcb9d64b0403a2ba9d64b040367cb8d64b040365cb7d64b0405b7987d64b040361cb9d54b04033fcb6d54b040623b96d54b040374a97b64b0405ad987b64b040370a95b64b04036ea97b54b0405a7987b54b0405a5875964b0405a3879654a04032dcb9d43b040364ba9d43b04057d987d43b0405edb96d43b040579987b63b04033ca95b63b04033aa97b43b040573987b43b040336a95b43b040334a9b973a040332a9b753a040330a9b743a04032ea9b643a040567875963b040537565) (cond (Nat.blt j 7) 0x1ba8d42b041bd4ea086816290cb531806d4f50ac1b5d983a058e81bc7ad29528c02a1d48116e694ee9ee50e816d8a1c2356ad761ce8101b85b8ccccecde2e14b13290611a74ad2b173a009860304ad8ce0e893fdaa803b659413290623c79468d8d029d50a010650c8e01dc02a1c8812e35b407a1404a8592b12d13ad1f11e803595141ba8d64b06e9f596c1ba8d65b055cc2a150a0173a842a06e17592c15f80cb853806df614e8133617992c101acce8ce2b144ca4b4a14a9bad875a0402a1d5010a8752804ab02a148601859642a051b11aae1f592c1d87e64b0432e1d601cbfed8a0406a94772e547d2f75fe47947547f4b66295745304ee4bc4a50fcb98804fc8bb8de0da0bf8be01e83f2886010097603049d32b650a812a30a97428042a1d0a0116746d5c3fb66201bad983a06eb66168100ed94505095bb97ba7d43b06ea350ec15ea5e05bc853962b06dcf50ac1b83d42b060e590a81839652a060e550a810fcb738043f2e0e0143100d64210403594941239d97e64b042f82f02dd506010b85308044c8abad975a05d4e582c1019b4025d90c10fc00ed645050a4fc478dae82a1c8601ba5d43b056d94dd90a810a8753804bd42d49afb595024101ccb2bb6e68101cc32bb6e28101cbb2bb6de8101cb327b6de8101caaa7b6de8101ca323b6de8101c9aa3b6de8101c919f663b6de81 (cond (Nat.blt j 8) 0x138036e50410ef4f353b7bc2356a6b93d42b04032e4d0167ab3d642a052a13f0e9861cee085602ba06cb87d42b04f52f66a0065413043087541804f0710fe12236b014e94d0e89f8de9801d90c010a9743804a52a6653f83b200cb98405ab909c02590c010cb9438053ccac418d453756edb87549076e5d524100cb97404806c40196dd750ac1463087521804d9001f1b97d54b04c100155d9c841e549cdd54b54bd48cfb41921ea596810623b00f328cf032e5ce0142e5f50ac101cd55c9bf41d42b548cdc54ad094eac4842c03a8ccc2c8195b95889791689ddddcdce8bf5141ec82f6e3590a8123c859643a0402e0c90100ed643059e1a8803f99141739642a043a12c540a9753805def65f90ac1d97e54b0765f996c1ed975490403950cc10a97218057c4cb3f995024101c99c913f0fd8bd166b65f37682ee0cb821806e3650a810a64aa43c0632f80cb8428054f95c16c93c4cfc1f8c84281de8dccf8c1ed4c13852fc2c06b42ca16a50e8187a943a060ea5068167106b6670cb87380432e0c601b8d975a06e365ce81753962b05ce594a81b8d753a0429ee3595281b87d65b0538421d50a01b75d64b075d7992c10cb7538072ffb5e8101bbdbc4f84afdda01b0bbd03673390694bf4e753033706f3c02ea15416f25e95af00a852204b8432d48601b5d982a06d7650a812b406e47273b 0x4717000b060c4c5a842212c38d7c32e60e011324395a13ef5a9b87d54b055e1acd198513a2ba0a06ed6f972300f87340428c5a85fe1ffb528107a0a353607bb97d65b041c42a05a8ecc0204b50d049870fed97805c91684fed157b3e94b34252273af0a96528054c829458ced01dc1d41c4e975d42b040104a5c855f8fe0e2ba322530224015f4fdc4843cbfed9a0419849dbfcc0d72382b856652e320222015ecfd55d41cc194f494eca0618418265695653ad4b946b2314a71432e1d2010fc542a09a8a989a15c1be439c4ac3a57861ea58e8187a942a051d8dc801818225e076b0e3060b13e40358c9415763a84a257056022c466060f12d0fc01b8180a5360a03be5785af4780f6b87d63b04dfc3fdba03f8f9ee5f592c15ed06306a0cb9758042984b42a02a55a42a82ac2b4295bc01f847f647136d015c8fb01a8971bd43fae620156b5737fa11bc1bb9ba81adec128cfd47dd2b548ca85fb03cc9a44d4ffd585a963a043fae960137d1325e83bf015b8fa019832e6120152d5d5bc3753842b044c43b8fe807f456b3e50630cb98580545b373e0b656456c5ed7b66e143a556294a03e214e50ac14fb0e07e42a7b85d42b0476bbb87d43b049ec32e1ca010cb8718051dcfa489cbe61ea58a815364e65ab6714242762e4653d62b04ddc2d838405ab7360ae5f169589795fadeb9ae50c8d)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x43fb21e01c8ed95a0723b59681953d62b07fb588241016f068032a14e011a1c85d64b047d03b214e010feca7807b3f66281ecfdb8a0403f651414ff00d942204ff805ed1735f9062b818b85ab009632504366900dba85045d06845d468c5dccb45e1e806c805ea2b65ee00a8743061ea59281ba7d64b053edb88fdc18a073a942a044a1dbc006a062c168c32e5d2013725be0a80f00e90629c18a55e66a75a000b632505fb578d79c68c321d0a0106ea8cb97a05da9ce550a81b95d64b0432e54a0187cb95a044aa5d7592c14c491dbc02150d011d6bcfae172e5281fed9609053a493834614ed66885a964a0405f32ea16d8ec120068187a53b5b15b5061b8d00d942004036e51413003b649415a0c8ed97a0418661d7b6a16d0ec10eca85804032a1481ecfdbaa043fb21601009dd0cc3b18e805a65aa5ac0fa0f814ee8ee032e50a010b0db9f64b04710575a942a057e89cc05a65a85aa4b614329d4e01a75b64b05d6a592815f64b7016f069003729d410feca88071d7592c1ecfdb7a043b1d4e01016c96b10b0fe84d98484f574b80cb981804eec183813a166359068126c0fed64805c0619850a5531722973d62b0405a73f54c4e12ccedc4d818345ad427131481910fcd577183e1d0a01008743404695bf85b41f54f55f41826973d42b05ade61750ec107f7260a016e0ae0a80703b9 0x46902d47859c98e802d94941237142dc3bc32a10a014a6a8b654a056a5ac406a80f9154896a85f52d0742c2331764f2b9d654a0439ffb59424144aa806a50f666d794844f84840372e5c14fe064d57d99c0196c67c1f648036e5d415a51321234af0c97428060e5d0a81097542804192922b00d742005fb129c6e6165d0e814e800ed72505ff1a954e5d0a81a8b743a06a2dd4e810633360a80a954180432550601a9cb75a05ab42dc3fb2620127ac9ed75a041add4f58ac1019ad8ecc4ef12c13f06480192a5fd07463f6610cb9728045a81e81c99e9c1c4bc8dc32a1ca011f3064c10c4025c84c123c07d5ea6002e4c9417f07ee7ea85cb93a04b37c6e75721f592c106a4c066407463a4e813812506c674583f018fb6341418f90648d7d81b58e0fd947ed7e737a00a5434047bc2a1d46010ca8758047ad09c8d43015902b51902b006334e31331eb1e90ecb988047b58b818fd2428188018e718da5cb43a06972e4e81cbfd64a06e4f58ac15e401eecbf64b04687cb42a04087cb94a06972e52810ec8758043fb296015c00aa6250670cb9538058c01818992d04903c58660a87b64b04bd439c6a5b98182d063b978589c5ac7a87fc6c0c9c19c6999fa9f2e568136a32e5681a85b64b043b2a1e010c854280435f042e00d9545041954b440710c00a1063856897e018f807406907506b070) (cond (Nat.blt j 12) 0x48f42ba62dd4e810ae0af00192f064b5ce85c819b26736b35356ed067a58bc1c57fd58cedcaa89b93f5f00ba943054b148819a51390ff2ab0a20669c4ec3f93c82915062c0c803d81ecf0722ac061d55b849df9c4595d0032a0d017b2061828ee50a810019a200a943205fbddddc908a49c048aeb595281061e802a1d4410ca741805bc54ea50a81231caed97a0419a67e4128ba5d64b042e5d4e010ca5438042872bb5d6810018a24ee6be3b03e4caed98a04036609010ed98580534e50ef0ca821805bdaa2e50a810018fa725063e1bb17a88e53b9fe52f14b8a2754f82774be4e8065c548018e45f86b83a262a2e50e81060e20ee50a817a51d46e223c33e0b95428052f4a233060e919dcee50a811003fb29010fea83804b3a426807a200063cdbf9b95e800372e1c15e252600ba973049b13bc9b92d5abdacd3f43b2dce010ecb83804ced4b49fc73b137f0750a70bd0018a87230bb4fa007bc3b21ce01cbed98a042e5aec00b874180499d49c7cd4bc91f472c0eca5b943a06a2e5d681060d08bd4e1d0a8123023100ea4f2630ea84180430018756e11224ef00494b82a3b65e813a5f595281013956fd4b4196867f76063963b67967d12d16742906a34035950013a200874360418240d6c469084bb3db948e9ff0bed3e402a10d015ba6b61807e0065a02a59520137e52816266e 0x17018fe7b1068a5d8018216fa067fc5f1e891b818e775e73e67c57e43a4fe0619d698f899f9676a3f42ab066724061bc18317ef7a406a06742e063c6632dd68106c2ab98c753a043a9d4e011bdeafdb7a07abf71e8100fdb45059901875532001a227397fa6f306b7b0067e05d5ded19c18e0703b25ce0135e8019200ed9738059cd5d50c53d4183e067c95f5cc5cd5ddc3b2616010ec9828043b260e0100dc9770725f592c165c983b62b04bb818e20ea853804ff818af5aa3ae76866ea8c743a06a32dd68110f83b1fd92c169cdc3806bc6b407771af79db99a15a9cb10993a81833067d5fb5b99e8c19eb16843a062ccf215c9ca8ca01922410902f440b92b036298b654a043a3f6d9424117c01dd06b1ca5b32576b665567067c9fa9b8de8019e8165437062c0c35085ee90062e838114257e46fb2018ff1418e776f0688c97334841316bdc9ed65a0403f6d9410e4179006a5dc5800dba950418e3776067b9c95f99afc19e4161767433062b29ced8ac10eda73805c85da5ef9bd4bfc32a50a01a9d654a05cac03b7280100dca97058ed4f5dda5ced8ac10ca973804fd42bb25f596c10afa75d64b05eb2616d8ec1062ac2c432a54e013f50c9542804182998b742a05fa818ed6bb00d74220403f5d141066e19e42a42adbbc416f753b62b042cde9c2cb6dfd92c10b016500bcbb2bf5ec1)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x13b23ac0fe985804ae82b819c1938008a440fec958045881e83c42ddf9db8578de951fd58c18ac061997acd132101edebd0e4bc01a7f1ad363069901a6e73f1e14b3064b018707a3067fc3c818fe3ad18bc4547395cb73a04bc8193306401fb88981e03bc5f08882d5f95afd785e8d1f558418aa061917a4b13000db653041e1eb10d8bb41a7c1aa069adcf1fe41a611be4b0064a42941a3d36007e7bc061b5e818b083aa2eeb73d62b045067ec1920063e81c64edd0a81a5c983a051b4192c0720fa32706282616d92c101fa1efdae56ec1a380797b7135a8cb73a051a800e8604cea325ce8146837c06d2e6001b82adeedad56ddde51cccdc1a62060e9ccc18344ed7773b74841361f80e5c9ed64a06a3250e810e401ea1f84f0a87b86b25b4776470008742204cccecc3aa10a010707e5068f4183572e068cc6c128818fb0710690eca73805cdc1f81fc1a2e7ea00dcb93056e1a00ecb9405787b3f6e6811215c03f6dd4106697b654a0418a906085089de1598ae7fb2d82411ea32d9281a7cb64a04325d4e011ba85a743a041d818fa001e9ea9a91699da1188c98e99498186f068c418297227bf0689c6911d818ef06b72c5ae7665f43ea6a678ff1dc8ace5d6d92c120e84c909e802e5d0c14341818f785a973a043faa1601eafdb9a07abf72681259b0187d53a002f01b818620c07ab072 0x198cb42a040664062850e81a36068d018a9125064c41de4f1d0a81dc7f64b05b811b818ab5ae73cb42a040069f5ed0187576e7780e67f66f04ae5f23720a91419330c2910d18d818a5060d420619cb281c83841ec1961063bd65ac6606be073008d9ec4394187e7f56ef5f1101a2d064b144a17b34ad3710a80eca838058d01833069ec187376c064c4288a570062e57e1a13f442a1ef1198bf41aac1ba7760bd0be069c47b938019390642fe4818cc82972dce8107e064f81c407fb233201aaa606e0295dd0389fc9bb17b82ec2f01a6b069bc1a797b0061c5da87b12f819370ac7ea7ae068b85a11f8406240186632dce814c1dc03b2a08101fe0289dc42fdfbdba57ac2e02e41a767ad061b9d9c1824069b07a52ec19340b04a736b0a97e77ab0618040c2e8193e1f60b41fd060f10b54ea9fd7b041a8da41cc1ec18e706b5a46b6008b820bd7ed6e75e97ab4a53693b30c1822569062c8186c5f14c4e0a0a17b543f2f60652be0626215fb06c07301fd48b42f1fb1b997a1ea9290da0ec8183d060855a018b1061ad7c1213724281ed10f8bd4190299f901a69069cdd90799fb819ceb87ccaf4193b0b701fd08b1ea42ec18207eb6e55e74a3567062c0186a5ef444d8807f7b343d2f406306a8c6c41f81a64069a01a727631e54b7064c0295f8de9c8a03d5fb4716600fec94043160311d88) (cond (Nat.blt j 16) 0x17ff7ef2819ff1e00689418a81a500b9752041a3b06af5fd018b57ae062cd5a9ec1fc801d50d8106698ee0df8cfaa1ed96c11f2a8cb65a04de6172d928137a1fc1ff0018e6105fc02e5cc8163472e06ab41ab77ee062bdea08a85d802d94d41334533065d00060dc9bc1ab57ec062b5e9818ab5627e206aac8a18c9fa83a01863060b819aa4fa4e6060c819730c1e0ea83bc18f33f40791c606b72a0e31790a10609024260ee0f03a90bb3e80b526b07d0018367eb062b18c4182d06ad1e9418aa56106aa889d3e4021d0c01063c4510385ca01861065c43b418a57bc0e67e0063e461d3885ecfb2632d8a81a9cb64a04694183023a002f51edfc4cc80060c438819a4060dc1aaf7e60629de801aa5222060a13d0196d0e30e4060f43a418a17b806295ef018797e07e40a00ec307063d418b7061d43aa50a010ea9738042d03ad2f01963065d45d43c48f82a0f90182cca9d64b05feea31d4e8126200dc9750429c1821200060ac6061fded9f8018224ba37e3e806aa418a177a060dc1a7f1fc4ee0659c38c2f018310bd7fa061cdee9ef8f9032a5d60137c00a973604bc4ee819370eb12a065bc196b2270e522e660060fe9725ce8162d0ac0a807c184009832704006098187a7b17bb7fd4b53793e30b77f5061b81a7a06a90187c7751f77ff0783bf2242ee065b03a0043c6e44725b2 (cond (Nat.blt j 17) 0x654f50ac123523b2370019c18a6063d0182b0ca7428069ed95281060f4186d06bf1fbc1a078d606a896f418e60600659850a0060cc6dcfc49c019ba06243918df8a98ca0ab87e0ab419e43790019c182c068f07f4f08a9030018dd0698418e40661e1781a78063c01827060bd3ec98d326e4b513076363f00d43006270183a068e81af97ec063bc1947813069fd6e818e374196300b972204182507c060bc18a0061a431b33ed26c066d9e435009732104de4a84c8caa47ccaa019bf374001881a3710a7d9060dc1aee060a403995141068f018bf1bc641a730793f906bac1af57e823f060a8182c588a08c0856c066fcfc4edc60ca8738048d48a88b15d48c09ac8c889802ad060a818eb068c81824270ed9f64b058dc036e50c127e010972a3996c13b03ae00eec7bce42301640182e068b990638dfe818b707106b8c1aed0609018e57be260060881826061b2a72d8e81065f0be2a72d96810a9542804984320a808b87e92847f87c0efce8819ae2d48c4b8321d4e0101ffd844b068bc1ae87bb062f941af00b9742041a6d5a8062c4b0699419e423000dba750468418f606691cea58a81235dca9609058a407f43c1a241e527b068a818ad1aa1c18b97f006ae41ae37fa062eded08d9ed9ff01834153f1d72d92813af27b00db87504cf889c19a91f026087cb64a051dced402032d95201 0x12ec4613b02a8067ecac8007e0b660a6f72360fd66106bf0186323c23424aec18b1a9cb43a0419e133d06199ab9ea019271f806b060f9f06adc183c3663a663c07a06288790fb01872062e418fb07506abc1b2706cc41868064a418222a40609019ef067ae1f2e4e81a87b63b069f2e4e81062f899418b40eca758072a3596c1a75b43b04fa819f526d42726e3ed2713ec010081d9bbc8b83d41b3866f33f063d07c41b81aa86a77a106ca8186106489fec19205b7060fd4ac194193a27a067a0bad5949cc006ca5ff018ff0751f006306abd7a81834241a3c060f8552a064068e8193926d0971a21e93e5062ec9d479019e727906566e77200b88183d114a4186f063c81d07bc1b01aa6065c9106b908068ec1b28060fc19207f9063f96d419360ac6a5060e5dbd49d1c59b599c7b01af65e31aa0659019e61772e937f271062e86d4ed5700a821206eb650a81066980064cc183a062b4276c52466a06bcc69cee019bf0019320701eb06e6a177b063e81831060e4183d0cae89a08d09e4fe54fc186506bf0253d3bc23827b5a527a067880063b41bc7a819c29c1b237f64342233a062a0679ccbc8a4006e41b9ccdc1873062a81ac18ec1e906606a80036e5dc1068d018f7060b82941af706c85fd09ac1836060e10e05e8518186206be4423400ca872053348ed5dd68419ea2773fc232261))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x13f3141ae75a0854960b042dd50a016e05280cb72180400b87528041e9ad4efcfb14a400638c18aa06ae018765607a86a606cbc4063ec7c41a2553b942a04506d801833257fd0c9ad50d46067d8780196442b3b91e623d72757b06284fed3f47859f559cc0e443d6eb1e7434061c418791ed1be1e80ecb5380435225264663bc5780770018e00629c1ab52f80c1b3e060c475fd7a54306b3433061cda8d4f44067d06f819624293b71e423b7255793f9061fd9d55946a0ab8196e6e91e543206cb0186f061dcab4fed9bcfd819be577641d81b47ac6f018fcd97f64b047b51981a213ba001ab1062f81ab32f6061c41b3c060bc55fb7a342e6b14316a153b00a87340419f11bb064fd098ed14f99c95881a0694aac196b06ca4fc5a98186c068b46d01ab2b650e81067928ee10a81064d4aa1466a066e40062e8bc9dfd9f41b260bc06bf95d419e6061b54dc6884061a4025cc801067d419f1067bc1af35783ae3eab7d943a059d418e8062f8780194f8c6bc6c80061a8196334277c5346b867a063841b231b73e8067bc031a07d064a82807ec1b81aba060fc18fe078065881f9ac5eadbe41861065f81b2a06cd0186b064b018252a70609c1865061a4da48e08d8188ea48f83fcbb198d9858fcb062f018a52bd1e7061d435f31680b72aa00b8732043e0193f2aa0732672793eb1bf2ea23e 0x1322a5b743a056981832128064e5ce8ca032a146010c18f94b3985b43b041967007062cdd8cdd8e82165d06810018ed062cc19741320e206aec036594c149fa9bc0bbc19c3fc1b7106dec186c2ee06d068e51e04061b818ac062c0ed4036e5d013bb3732ef00b9736049ec8d8cec18ba2fe3fb3fc3fe3f6069849d4be0c8c006bbc1aed063e8cc9bd418a9062b41ab97bf73f7235777ed46a42e6bd1ff6ed6e306d991b019ee6b36b140f1c29c3065d018e91e41f722b068801a2e062e50cc03aa0d011f7225065ec0063e01aed3300629def51a1badc847f51a8500d974107b5fd92c10a3301ae5062a55cc6f9ae5d2e406691abc3e11e1bc4b8dcc47948a729fb5ac11e0237001ae9063d0cb0a2418a75711bc7b96b76cb8819a200ba87105c9802a5088106791189b95bec7dd1901b3e6ed06ac5f9418a7065a01aaf00d9745043b650a014252320d0acbe41a46f402a1d4c1068d419ed062b86fcfbc19a31e14766a20c006b8c1ae14226b73e16b106ce90f9b841926062f47f07ac2c81a30068887f87b10b8197042d3e73ec3e0062b4efcfb9aedd52582c10018a127d2b6062ec006b8018b232306da4183c498a1ec1ab81b3743b6be061f95a1cc15061e818a243e3d69019ff062a90907a5498196d1ea1ef4346a62663e252a0b8541804b064887e01a2c24197c21bb41dedf650a81) (cond (Nat.blt j 21) 0x1060a5c9400680ab16306ed41bbf063d819b7062c0cc819300b1060b81a7d7344bc06ec5e067e442c036e510136b0ec009742004188ffc0376073064b4182b7316b1067e85fc1bb206ef018f3066d018ad32f0ae069e81942a1ce418f12a047753100b6540045fc9f018301e998cb64a055c41929157be5f2d9281081801830276001bb8063bc19b0062a418ed1f21f31b808ec004ea17f36d009f92a948dd9caa8193533f00dbc18e606498182472a06e9c2844e41bab06ed418ec066b418a63280a7069cd2c94067bcf803901b1aa819f316b0fb693267067b4300754230418f5125277064b4072806e941924701fc18e843543618506d901a690698c35b800b9741045a89ec19b437777701c9818e6063a091bb72447047a16b859742a0419293a8009f85ad6d0036872306e8018ff5c1e84c92c818bf0638c1abd063f427732b03a63734a227c27773f2e006990192d32527d27e3371ee14a90a89b2a301c881b7f066bc2620165068f4036606eb018e306690187d065b254ed8ac1063e81aba72006df4a0679418ae07712f4af062f018e000db743056bc7bd723242f0cb7528049fdbf06064a0cff2a7596c11702b20a95218043b254e0195cb42a04032d4b72781e32795b71e40018f47f26f806dd41bc49c1b7906e8c18ba065ec18742f60750698528002dd0c01064f018b7069a81a66 0x464b64b8001bee67736c06ad00772061b0807e193a98c0193606fb4192a06ca93a4fb4fb97f1ee90a848c19262f717906fac1bf5063a0cfc1abf06af41ab966c2f44e22f62f54e026e6fc4212f8a8cb93a04bc0be81aaa066d8c90021cc9c12f033927f01dbc1869141ec34e762d064cc192706c9d398fa8fad7e5edcfd048019232f406fc818e5064ad3b91bd48d8acdad2a819a232608ccd2c49accd0cd8cd4ce0007a101bf106390192606c9824e53e93ea46e52236a1754f532332f76e061a13998b019320ff06488bcc30668c192832732632932832d37a32c0018ff765362060ec0065c42066841e05cd3cc1bb576c2224ea33a7b4061981aa54243b43ee3f14ef063e93d11911bcce1390f85d90183c0019700770ba06fb819250679818bf06385daddbc192306cfc295006bac036ea4c12207a05ee061e1ea8898186406785ba0aa01aab381ab510cf419fd21d893847ccf94032e5d813e52a9469064b529d1c41be44a946f0a75438040065b0b06ac8285dacc061d5e9c19be6e52a506aa01cc7f43e1d9c186106cec2d85b81bea062f418ff00d94230418f272e0ed94380418316a12a642812406890192946a067e2ebb6528106efd1ab6e9d82410feba880402550c017390609caca5fae528100eb97604ee83add4e013ba43e00277d066901bb606f8018b332a063d4dacef01bae)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106cb01b283ea0e6068b01a2a1f557700feb94045064fb6dbf52c1eb6fd4b048d88d56f15bc01d884017b9064c418bb3b35f914988dc08a00067841887065881c29272066c01b273e5066e03841a275723e6068941b23067b5aa81afd21bc0187206c84183eb63d42b0447b7062e7f6d902415f6a5cb63a048f8db089005ac5694ab5b05f27f422f0609019f32311b6400066f018cfd1d00db64704193c0679c19b20708da901af7973b42b05ba41a3a7c186b06be8183726b066a419f8fed632905593fb590241ed6f54b04036d8cc1064c5eb4196f56206ab3fb5952411e917993b652a05ec51b949d902811c1af906bdc1af53b10b367806aac19f9067dc021d4481563517640a04ed82a5442015e57e795b721a05fd819e56b21a81b452a56c56822147d223c97d42b040066b5423e066ce9d6d0ac1066e25d6d0ac1066881bf3674060a019e9539953b42b04021d4c014713b8222068fe616d0ac1151855854f41a2e066843aa54e010669260ed0ac113a07d06ae9fb4197322117ac75d42b040065ec1a244a726a6a706a824edc8681318520a042a4c42010019a018723106bcc197b068803b590a01a9d643a041b3306ab0036d90c193b642a040081bed00192f2c2065c4186b62976d4ed00a06cb02801bf7063a9dd0192c7bc061b90b0fe484eb4ec3ef632438064e034f34b908db87 0x4ac819f05ad158e18d819f60819fe4356344e94ef07707427f2670630c19ba06bdc41e506e4bb7fe001a200a7067dc28419819a172f5ac061f41aa00a56d6b882b1067bc1a2612c3d0bc18b6dbd52c1074066e01af5fdb6549047881ad2e1fec0067f429019f407e063065f9cb16a41884065d8187a069f428985ab2ae067b01a296a6063d819b806bcc18a41e106a7fa4b707306b4e50715ec653d42b041aa298b653a040067e828419f1061dc1a7a07f556a01ec180197b7290a7642804aa819e8067fc1a2500fd6450552569036a1063c419b306bb8187f1bc0657f54b206e06d4e02715e7ea7fd6b0419f00019ed7250e87218056841a21070f5af81b31718b17f98a84067c90a58a02f7b2ff52c14e227297cb42a040067c819fe067a41c3a6bb06cb992a33f95a33642ab5bd6ff0c97218040067c01dc19e7061b4b57e071581971067f01c386b906cb1706385f8ca841b63067adf9c18e96270c0372a481067b0aa02e0fd9a88d8419ac5ba06b948ec18706367e82406250678c1b6b06f50196f067e819e5070d9adc1b2a549b418bf7e16215604b60640075212041ca4d9751090456210b426a97cb65a0725f552c1dc975490419a47e206afc30018b97bb53b36667d061b58c419a57e106afb6d9502410019e65bb066f419cc0659dbd41c2e061dc1b260618c18a3277066d41b65) (cond (Nat.blt j 25) 0x4c061675a65db4b050b8c001a740fb32506f9c1a6f67b0670a07e1069ade8c19f5a96db4b041964061991728068c1f92a576d2c10669c19f1073b01b680648c1bb206b8019f506b8819f906ac0196f0c86428059c0a66c6226e20ca641804c9032a596010ca952805a9d8f290a816e6da9fb4b0419bf3f942506bf01b6e063fd1cd806ed019a70649c3b194e015bb3f69a81a65db2b040068bc3bc1a3f06f959ddd066ac196506266906466f6c1d1ed4025900c16d9f81a3c776067a325b6d2c106ad819ed17700dc9470419e200cb423041935060dc3a1d0a016f8068801b39063801ad9a130ec9428043b259601fdc940904eca8db6b06a1f10ac100ca865041a610ea8738043aa1d6010fea878069972d2c1064e818ec0ea7308041ba0063ce9f194e810ea6538071976d2c1eafdc6a040068c0fa01a204a5ca9db4b04000eca9605a8da96a3250a814a13e4001a2e067d42d40372d8c1664068898e01a2406ea98f03b660a01065bc18a9518c4af41b7f0689d8e41af8063a41a32068e01cb206b0608c1971065cc197d065e4192900a7325043fa9ca010ca9728043b25ca010a8642807aa3edac15b76230ea8218049a2a3258a81ca7db6b0419f0002a41aa20a7067e4187f06709fe53064001a210a806620197a067e0187e06a84299c5af0a2067066881a2d071a5ba81b3d068730 (cond (Nat.blt j 26) 0x16e30b30f87418041abc0eb7747304e6060b01a7c07387ca42a041983fb18e0106b06ecdd7290e81c65ed4b043aa59601065941c22064065d4006ae41aa016006ca41a6006ac0196a06fe41820064d838419aa062b01c361ea36a070b02e01c7c0ad6e86e06be070f1bc0ec82b81dc3b618e0106ab419fb76d074069d41a3506eb819630ab0e47e7060941a39068dc1cc195a0a607b0eda87804036a19c1062319914dc3a1d4e0132e0dad81dc2c41e81f0cec1ab90a7066daa3259681441f4196f07e07f0a00a100c0a8653804196d0ed9658069f25968187c965a0765bed2c147006af11c721b6d2c10ec8658040132069c9ac81f82dc1c2806bec1a321bc07f6e206a8019c1a2806a89ee81a2c07906e61fe01981a2a064a02cdac03a9c86016b9064ec1bea7f1073d81bf206fb1e8c1c16e9aac7f03fa9d6010a864080429a9f250a81a7c962a07abf6628172006aef727ed2c1067d51a43a188601a5c863a07abf72281067eb21b50ac1004944981a7f30cc01bf2069e9a981c82adfb01a767ae06880d067f81970061c9d734068f01b75064a818fc0c7642805a85ab41aee06894192f06ef9f9402190c0106ce41a26073a41aeb068801bfa67837462e6ee0ca640804ee8cc0e6b541bd5bcd1965db4b041b2b06714193606f8ddd1d72a4e814270600fec75807b3f6a2816a90032194e01 0x57070b01af5441a7f07599f9c1c3a1c8074bc1c282cc7257f117f167067dc581cd5cc44bc4b41afb001afd1a31a4581c2b06bd0197a401a7e075941b611fd0718daadfb01af67e6070e461dfc01b6d06a9019ae070f418640a106ee4eb81b23141afa730a9c753a05e94196306adc1bf20668cbacb065ec5c4dd7abf2de81376cb6fd4b045d81a73001af917f53106bc01976063c120709cc069e81d617e2070d4025cc8c100a9734041d2807084415bf81d2623b7ea178067a018ea3a80719c192c07290918036d9541081bf006fb01a2d06abdea43e05806fc052d381c23074981bff00e9831041aeb1c1a75074f1ef403a1cd016fa327074888dc1928072803d84fc488006bc8b070801d2106ba45069cc1d3a7bb2360748c0260c8c1075d41bf13a206b80ad662d94a815aa063b4006bbc5d8806ff5ef82069c05c01ae6065b03dce801af51644fe1fb6a467a5a8069a8006bb85d0706ff1f841b3e069d41d3a201ae5065fc1c2e00963230402a58d01061b4df41c3f06b9cc76107a6f96f30790ea971805c65902810e8710804006ba05bcde41b36069ac1d3206afc196506b065e41c28066e418bb06ce01a6f074d01c3b06b8c1aee06da05b5000a943407f6a4ca417f9a93d42b064e990a8193a742a06a4f6cac1074f01a63068f5cec19f3067f419ff00db64505cd9a9aa4f2cac16e7)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x11bf067f1bf81aee075e41a78061a81cb30b306bd01dbb06ddc9072bc1cab061c2a1ed0ec1061b4029d4d01066f00194c9c1532640b0548432e5c6012bf065acf5f8063b5c64c82810a871080400651f237f201a30066d8186c064a018b8632064c1d6590a810b8721805bd42e5cc601a8b973a04197a32b498e18851065920ee48681b8d652a041be700180186b062841b3106da188d4dd9802a1cc6016f206581ce548681061f429d48601b95d42b053c80641b3f5525771e66c1d65069901836071fc1fc1ae00769c1cf2464066c8197006098186c772065b8032a5cc14a30659c193506cb41c78009721205f981b736ab5a05bd4bf6832e4860106bdc18e0e5c8681859721a07fb2d9241070bc1ab24ab06781c90bf4684696e7594a81064d57c97c466e60609d2981c660a8310805784c5d902810cb931804025cc48100f071e41c77071d54dee5758ec14b60a851080432e546015ba519320a0401c196f00706bd00372d9c1007065b80181b2a00dba91040101aef46c003073800081ce1001b2553d1ac3b606d8c1afc06bd019a21a6781c33070bc1d36074d1255806a981d6d7ee07185339cb0f2018fc327640a0486f36bd6af16eed6fe4b041a7e06af01a7a67e06fe6a7adce8116e33646dd790ac146f6af0719c1c652217ec06fe41b67a9cb73a041823172518320a045c001a4536 0x10028c8d02a418b406ea99819b1891be19d1aa019f6073cc1cef52753106fb41be353b6189d6c819e473963ac87d42b055c14e405e30a50a7076808bdcd81b2606ea01b59e59ac7d41b64072847dc1a34062c81db106ac018a2073ac3ac1b2c06cc81cf36730769d8b0406ec41b7a281a2473573773a067d818f406399e066a01ac1dad0c1a0bdca764904fb400a35e10a522d1f306d881c7f068c9cd01b24073941ce14018a406eb5b2fa633064a9d7800a407e22e062bdf94463b15ba01ce406294021d4d810628819f466561306edc19a406bc95c1b8ee1758ac16ed008b019f04b8063c819e0731008ac28018ab63c6636a76a066b0668419f127c33e401941c323e706bbd4d8cf6dd758ac1063016e81f08a41f81cea076a01b2906dfc1919a81d7e62322672d06bf59c19881dbc1ec06cec1c781ee0e206c8c1cf006ea01b71409a73b42b050d0f9003729dc1ca7d42b0729f596c100a7212043b288601cad652a0419786c18be487ddca819e6067916c819b26335af67e5b1634016c88801d81c01d07f87901b33071c07981a2372506bd418a1076801a7f061c41cba1e200d6437042e41afa077841b76072d41cb1061d88061d329f50ec1a7b853a0419e20678372a5924152b1d4e13e02a5886012e8065c9d06b91af2172d8a815f6535538001b56ac7e41bc1cbb1f71bd06cb01c69) (cond (Nat.blt j 30) 0x41820069c800e4076d41dbf2702710e659106dd41be70ac73c12a06daddd032590a01064d818e6067807d5dd4321c860107491ad9abc67af6a36a706e8daa01cbe06d8c1b61cb6ed4b061f2d96817fbb65fd4b057e7b27edac11f14621f2001bb67ec3a7061b01a6a06df81cb9009a4e079d42e1d4e011ddc019f4073f5ed06068b019ea4f47a86a84e807b0ea8318060e59068100b97340402e60c01002d81da70b22630b8372076a4021d4d01073ddda81bb807d6a31c02dd91c106d95cb03e81b3b23e53c6757a306dd5af41cb06ba0698d9c59e56b5ad9a841ba75ee066dc1a230650a2674101b331e31e7ec7fd6b05d72d0a815ef002cc2c418be6700635ed06c997b9d72d8a81002bd7b41daa0b10f506cd81dbb06cf08e5d807fc1b3006b801b6e062f0192c072ac1a3e101e3d078ec19ac064c01de173f068981a24068814adab19d18b0193c068b1ac58fc19b21e9729521a0418f70639426af45d8c1ba3068b40076a02bdcf419fc067f81cf9073d54b54dc1bf3561068a15dd58005ea0ac2380a80ae23673d06cb41db806adc18a9073c87e87f5a06ebc1d01a6b6a06722018ab0c1cee073a818af067f59958a5bf58d4263c073801937061bd4c01ba1322008dc2b418ae067e819fc32032253e573575002b19c0ce18e82008d81da40c19fa2dce59d81be773da5b973a041cf0 (cond (Nat.blt j 31) 0x15ba06a896d81a247b9004884804984a0d078c81b310648c1d6c06b941c2916c06eb41e742b000dc647041ba8079c43b41dc192406ec81a76281d71075b430b675a963a04df04fc1d386bd775079b9ad02cc1d6207b068841aa1078003fc4941a746a9070fc1bf6a85c43b056b16ae97258e81101e6b6b1074d419aa1310ea851806e5f50ec17f867c5a3066a800fa0f7069bd6981b7f06df725bb52c123057500aa43f9ec1d4e50ac1069c99e000fa0f60fc06ff43885801ba1078981ba7075b81d686e8077f1a85f0658d7069ac18ab66306eec1cf606aa5616a5b5386070903067f40194c94177d063e81d33363003e83e018a906ee41cf406a9c1d200be1c6b65d42b0418f8301b781e2a96ed4b041da5003dc3d43c418a606ed81cf106a901a666ae73b57d069901bf80a600dca87049664db653290419f63be0b9760a7cb65a056e8406dc41863225ecfb98a06172d0a815b70321750ac16765b55b8003a43bd8ac1bf048a24187e06eb81ce9069f01a3e575077e41b7a064d81d3b0b56bb077bd9d1f0bb356d53d01b6e06bd8407e0750a96538058f07a47dc19efa7ed65a042c400ec081e760679c2b41a61003883ad5841d376bd77b6af064e02b019ec074ac1d270af063aa9f214e815a01f35a9b95d43b051ed69a1f254e810039c187606e981ce1069d1aa41a3807606ee81bb83af 0x458cbccbd05a432d90a01069841b3f201b6b0076422041b6611ef4193e075e4bc019680769dcc9ab9bad7b5ca9fa1cb92cc1d7f076c4bd9fe59fdccfb2ff5ac14b96b10698ff5950241001c6813e2ee2ef56d069e41a71070ddaacc7e5075f0067f1632ee12b735110060d81a702b012cb9d642a0402ec2eb13b078c12341e6f068f037330b97218041a75069b41c336a721f841d78001e2e078b01c622e92ea67b29000ba643041e6c064fc1d7e73a642a041cefa7b642a04a068ac19ad201a370f8069cdcc5c9c1d607ec07bcc02a5c8c129bf81aa45720bba8b641a06a2d90e81071d43b2a0601075c02bc1a7383b642a041d7d072f5fa5bf5c8df98a941bb606fd03c41d312a7001e2307894b80b847079901937075d9c8419a700b7643041a307e5067f8196e0ea92180402e190c1068881826060a9c948ce5ed90a81a8b642a05bd15a00130078a4aecae84a81c31076b41e3a06ce4192b075d01aed0f60a054192d15ef819a1064c41a2b7e2075c1c89f801d7a6fb0a50609dbdd2941bad4a60eb985807ae7f52c100feba404012c070b43c81a7b0855a66fe06a841a27004944ac48c4a44885bc1bb0079dcacc506eb01e75078d41b34064981d6f06ba01c2c0f107b40192806ed81a7a381d75075c470ba6a9634069981d7d0eda8580555b006ea41ba7061e425a05bc3080048c8e97))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1066a01de777276a06ac9506132f2f4ca9ed6b04187756372306aec19b721ac4dcd7f0193d062841c672ba4f60768018f106cacb901aa3003077e40081dff01afccb45f4cb868468c1ca406306e981ba2742fc19a40778ddb8832b1e706e8002d900c12ef0709c1e65062e5ba5c998a1d95fe002a5cc8106089da1d841872076e41db7077ac1c606fe00a8736046c81832075ebfad90241062e1dadaddcebfb2d02417a287eb65a04aec1a7a76f7612af06fe93fc2f42f8017c3266b8327701b7b065f41dbc767067b4207ae81adcfc1b655b3068fc1a3d06c064138060b09f01db406acc18730667712e907489d88017b3263251726c1b7e541b7a61fc419b4519069d01b724c1aa85b2063076cdff20ee5ca81520143060b01de0a5b643a052d01cb962b069f8032332217806ddd5065e41db873b642a05d8c8005d81e6d3211756b206dd4026190c10086422041d6c06cf41a2f0a96428041b6e06dd8d075b56a01930070c81c30069e9eb1fa82e1d0a01063f7b67d52c12be5b706ac01aa83a8005c0be9ab01e70073d81b3906dbc1971070cc6062bd5cc1a2f14183b00fed6504af03773069b1dc8eb1d89da8eab2e3996c100bdcbe1ccc196e2e9064a0e942c41aa47b17627b0068f8057757606a8c18b10b07f50649c02f66a70a72bb060d81c34576ec9fd6b041aa1182b81a67064940 0x137501f07ae8dacf36c079981b3006bb81af2061bc1a32067881abc0788418717ac081b20141d2717c5365b8078ac187301e36a36b381eb9741ea31c3f81c3f067941b2f061b81aed067841e207ab17d1af068c41abb061c01af906aa41d3e072ce8ee4868117d0ca3108056ac03673686f96992c1b2c06a981e6207a8040fb070f32a750ac100a9212041dbd062981968071e81db532b066f01dfb7a606db01dfd3270c4075b5fe8717f06af005c1eb3601eb1072f4d90d95bd96201b2906606aa41a2b061a01ab5061a81af35b8066ec1dfa7a5078fc1b6b077f018a5326ca9d63b0402a5cc01075a81ae507b07d0a8069b4329c8601073f41caa076e616990e81281e20324061a01c735ad076c05c4c984f6eb594a8117906ad80081f6b006cd044cf5bbcf33e07db01bb606ec81b41a26066d01df377e2c1e76078e01b7c06b80187e079b81bb006b9019a4320fed610907b29902414402a50c01cad643a041d61075b41dbba3b642a041d2cbad642a059fae9f586c1076b90c8029c8401068f81aa4069917c4182257c1326b806890d8c1df5060f54e990a815a107588f896801a610068cccccd071a96e506ea019aa077a5dd1706eb1cb5db1dc01df3060ec2067881981e019ca95dd41aa211bd17bc01a83323336e41a218417f1a606eac1ba772c76f077c8183a009642205ad9ab01c2c) (cond (Nat.blt j 35) 0x107d9400632230710602221fd481f73067f81e6706f8097e6201f31066c81b74073881dfd06ec04d86771074dc186d06c9019fc33b079bc18b37a814032a1d016e50618bf594ca4132a00fd965041c7f071f4a065ccd89df401fe73b07d1f94d7e94068a01972071f801fe06c0c19ad072f41df806eac32a58e01772137078f5eedff41afe00e98e9c19fd7e7078f0069b06960e99cdc7d41e4e947edca92b41b30282a5d4a01061c01b6f7ba7b5db9753905d90c941af4072e1ff41e657eb077cddf83a1ef41ba6369071d90a418ea6e277638cedaf03074b5eec1b6a074067e96d81e39db973290401f73a11f5075077c41ba406cdb6ea152414a500ca87005abc19f6067d01b661212abc8eb65a07b2bf66c16b0011060487c8df0f0701ec06c9c1868141ba506d9c02e5d141db97529041e3406bac1c7b07bd1ef03aa5d60106eb1f843c9ecc1e39071b9ed819620f811db59c81d3506cb8070e37972a1ed06c1e82c1f3106bbdda46a41efafed9649041c78068d0406cb19c018365e8caeb98a041837064fe61750ac1071a801e928dd47a81a1d946941ef606fcc19e5078b81ba707cb41ba506ceca801c7500d964305e941eb4074bc1ebe767078cc3b5fc03067d01c68061e32a7b52c13f86f96fb00195d6a58a811760ba753805be1288fd459c1c340041be7680031bd72a0021e2 (cond (Nat.blt j 36) 0x1181eba00607a9c0182b88dc01c2ec1b680070710060a83f5060c80142a0fd418eb0040b706cc800cfcc3d80081f60063d400e47c8f49982d01bb3067d5dc41d256bc079801bf30c1ce51682832594a0106d980748ec38898982640a20a10e07a023f0b20600a46470609dab4e06f841b3f06df419f30748c1e3e06ec5dbdae8ea41828060d8de08b08b88bc1b77064cc32a0c6014660ca921804ec9d92a7594a81a97d65b041eaa06d8458c25d486016b17fc008f5de9723e3c2b08f130bc511681f880c1bbb06ce45ec7c41e7e1e2067b41cfd078e01beb06eadda41c8183e06cfc2072f4599e894998cdd95ff1da8edc577107aa0584023c588d08f4e482ec2ad3402a87a87b42b041bb906cdc5e47bc1e7c1e007cbc19eb073ec1e3606fa41ba97676b2074063ac4f91b019312b20ca731805d9dfe48aa1729ce813b3085310805db14dd90681008d9dcc2d42941ac2632641bb60639c1b32008d5dc8f0b4202901cd22342c9236076067941cf5078c01be306e8dd841a81f646b94e56b10ca8718052e01a2e068d01aa26f207a841b367ba16106ae1be2a16d0ac10c8521805bc41802066981cb21f84b76e7008b08c9ebf23ae56813731f6072b800c1f7c00322f06fb00141cb3005079c40141cff004074d40108a9cbc0101a240041800c19dcd80081f7600ec08941fa50096420041c69 0x10020c3d01ba70031819c01172a4271003089f81900116061d001097bd3f100434b060f400cf27f0618c00c1e78003073f000c1d3900328192a00225ed8fa000920f734e06c065a03d0eb58d81aaa00226f6ee0030700f57a2004201adba00149d41ba00042746bd0040b306f1760053fd2721310060b1060d00))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
