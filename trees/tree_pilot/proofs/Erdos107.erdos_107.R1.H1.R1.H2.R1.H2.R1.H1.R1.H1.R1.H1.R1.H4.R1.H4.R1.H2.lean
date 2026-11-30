import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,false)],[(837,false)],[(292,false),(566,false)],[(292,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4007300db96704007100db96504006f00db9630404c03e6194101100e98650403c02e6184100f00f9765040340365d9410048802e1d8410048002a1d941003f802a1d8c1003f002a1d841003e81c40261d941003e01bc0261d8c101000a985204006b009875504018029d95010040097650040000002f04021d940100000017c100cba42040000003f0402a6108101c009874504010036e4d4100000023c100db933040540261cdc1013009873504007900f643504007700e643504007500d643504007300b643504007100964350401001d50cc10000002fc10065435040000001f040261c941002cc0258c8c1002c40258c841002bc0218c841002b40194c881002ac0194c801001e40310c901001dc02d0c901001d40290c901001cc0210c901001c40210c881001bc01d0c901001c8021d84c1001940258c5410018c0258c4c1001840258c44101f006531204006500a4312040063007431404006100743120407d700643120405c0258854101500962130404c0258844100198021084810019001d084810018801d08401001800150840101b009321304064024c8441017008321304055700632150404d5006321304044014c84c100f48010c84c100d40010c844100000003c1008760304028018c814100800632030401c010840810000002bc1003210504000000df04000033c1 (cond (Nat.blt j 2) 0x432e9d601005fc32dd9601003dc3fb71201003d43b729201005f03f2e9201003c43b721201005e032ea1201003b43b71d201005d032e9d201003a43b7192010039c3b715201005b832e95201005a431d952010059c29d95201005a032ea0e010059832e98e01005842dd94e01004fc29d94e010058032e8ca01008883290ca010088029d0ca01008803290c601007f83250c601007f02e50c601007e83210c601007e02e10c601007d82a10c601007d029d0c601007c821d0c601007fc32908601007f42e508601007ec32108601007e42e108601007dc2a108601007d431d08601007cc29d08601007c421d08601007bc35508601007b431508601007ac1d508601001ac3b710201003c832e90201006d0310c8201006c8210c8201006c01d0c82010039c1d944201006b8310c4201006b01d0c4201006e431084201006dc2d084201006d429084201006cc21084201006c41d084201006bc1508420100f00fedc4040084001acc00edcb404006900edcb104006700edba50400af00fcba40400ad00fcba204018000013c100edc940400b200fdb950400b07003b6e541002b9a00edb930400ac00dba910400a000cba960405003b6e141001f0032ea181001e8032ea101001e0032ea08100c00edb7704007400cba760400b200d98710401803b6d9c100400edb65040000007f0403b6d8c1 0x403a32bbdb932190403a10f8ba9321904037fed8321904037ddc8321904037bdb83219040379ba83219040377f983219040375e983219040373ba732190403712bf987321904036f371fe6321904036d36fed6321904036b36ddc6321904036936bdb63219040367369ba63219040365367f963219040363365e963219040361363d96321904033f361b96321904033d33fa96321904033b33d2399863219040339f95321904033798532190403359753219040333f653219040331e65321904032f96532190402651f1fedb9090402631efedb96090401a3dcb960904007deda96090401e9edb86090402faed876090402f8dc876090402f626df9876090402f426be9876090401bfedb65090401a2ed965090401f5f98650904026398752090402f5d96320904017afed91090402271b3edb91090401b1edb6109040174ed961090402e02379876109040170ed951090401e398651090402b1ed621090402e1a8321090402bf98321090402bd2bff6321090402bb2bde6321090402b92bbd6321090402b72b996321090402b565321090401380fedca80401360fedc880401340edca880401bb0fcba88040084e001bb1b80cba98804012d0fedc7804012b0edca780401b20fcba780401270edc8780401ae0cba8780401230fedc680401210fedc580401a80fcba580401a60cba8580401a4)) (cond (Nat.blt j 4) 0x40371edba7690403ab334fed97690400c88002ea5cc100e9cefcdafb6e5da41011f0da7b6e1da41011ebb6a1da41011e372a1da41011db6ea1da41011d0facc9bb661da41011c8fa4bff7261da41011c0f9cec76e61da4100ebcceffb6e564100ce7b6e9d64100cdffb6d964100bebfb65964100e9cccfb6e5964100b9f72e5964100787b6a5964100cb7b6e1964100dfccaffb6e4e4100ca7b6e94e4100decc9fb6e54e4100c97b6dd4e4100eb7e61d4e4100c87fb6d0e4100e98ea661d50e4100e93f9950e4100e8bb5950e4100db4be7fb6e4a4100af3fb654a4100dffa61d4a4100ae3b6594a4100bc7fb6d0a4100de7e61d0a4100d84bb7fb6e4641005f8bafb6ea464100cf4ba7b6e58641009f772e58641005dfb6a5864100b8fb6e1864100b87b6dd864100beca93b65d864100fc3f61d864100fbbb61d864100fb0d8fe61d864100fa8d87a61d864100ca4ad7b6e54641009a772e54641009dbb65d464100abfb6d94641009cbb659464100b97e6194641009bbb655064100beca9fb6e4c641009abfb64864100bdca8fb6e48641008df72e48641009ffb6e0864100e9c9f7b6d8864100e97fa58864100e8c8fbb658864100e84baf6e58864100dffb618864100df4e98bf661d8864100bee61d4864100eac9bfb6cc864100ea7fa4c864100e9c8c3b64c864100e948a7724c8641 (cond (Nat.blt j 5) 0x1005a692e60e81004e6a2e5ce81004de96e5ce81004d692e5ce81004ce12e5ce810148952e58e81009eea2e18e81009e69ee18e81009de96e18e81009d5d6e18e81009ce92e18e81013da152a4ec1013d1d52a4ec1013c9d5298ec1003f612a5ce81013b952a58e810099dd2a18e81009953a952a18e81013ae1d658ec1013a61d258ec10139215258ec101389d5258ec10138e1d254ec1013861e594e81011f12f151d94e81003cf13660a81015bd8f658a81006f692dd8a81012de1d658ac1012d61d258ac1012ce1d254ac1012c61d24cac1012be1e594a81014fe8cb646c1014f54fd8cb646c1014ca1dae46c10149e18ae46c1014de8cae46c1014d60cae46c1014cdccae46c1014c54cd8cae46c1014bd4cae46c1014b60caa46c1014ad4b58caa46c1011de1ca586c10149e0ca586c101495cca586c10148d4ca586c1011be1ca546c1013fe0ca546c1013f53fd8ca546c1013ed3f58ca486c1013e4ca594681013dcca194681013d54c9d86c100ff93ccc9d94681013a21dae42c1013c58cae42c1013921daa42c1010e61d2582c1013a4c86582c1010d61d2442c10139d8ca442c10138cc86182c101384c85d82c100fa8c9d94281012f52fcc85942c1012ecc85442c1008c0df7fb6ea64100fbcdeffb6e5a41008b0de7b6ea5a4100ddffb6e1a4100dd7b6ea1a4100dcffb6dda41 0x761798ec10fc85480569803f2e10100dcb810403f2c87d63b048c42a1cca01016cfb6fe62c1009c72ff66281016bf6eba62c1016b7b6fe5ec1017ff6e7f9ac10179765ff9ac101aeb61ff9ac101697b6fe5ac1017dd68f6e7b5ac1014db2e3adac1015ff6eba5ac1015f76e3a5ac1015ef6dfa5ac101ab361fa5ac101aaae1fa5ac101aa2a1f6dac1014a72e365ac10149f2df65ac101a8b21f65ac101a82a1f65ac1019faa1ee5ac1017ce61fe56c10159fb6fd96c1017be61fd96c10158f6dba56c1015876eb996c1016cd4ff6e7996c100fbf6a7996c10148365f996c10178e61f996c1014df6fa59681013af2db656c1013a72e7596c10139f2e3596c1007bd3972f661681007b72b661681013872f65d681006fea2e5d681016c661fd92c1015e54976e7992c1012e72e3652c1012df2e7592c1006ff2b6612810169e1e5952810169661fd8ec1013e76eb98ec1015ad3df6e798ec100e9f6a798ec1013cf6e398ec1013c76df98ec1012d365f98ec1015de61f98ec1013af6d798ec1013a76d398ec1012b365398ec1015b195398ec1015aa15364ec1011df2e758ec1011d72e358ec10159315358ec10158a95358ec10158195358ec1005df13660e81014f1536d8e8100ad723618e8100acf13618e81014d9532d8e81014d2952e4ec1014ca152e4ec1014c1d52e4ec1014ba152d8ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42ef2b65d681754962b042a1d520100dd49c55903850e5b84b9e1ea592812204fb72e6fe0b00a87318057b05c52fc037226e5610be4362e457b0cb874805d2a58e812f253100dba8504ba53d99bc01ac0fdba5804db4afc9a47c54f10c42e402fa5f44f906e00fdba6043175346a43f69520100bdd0d57e01ad3c90952fc03618c814b64225e100ed8650403b6594162d62b6f05fd00dc96104384036e18010ae0fdb8780403258d8107500cb9330419e1d2e4ec100bb41852e53893e17952cd2d45a45bc3f2952010fc3c3f290201568538a4b932a046d86a0689ca0e98b5b55b3a74b92b06a12e4ac100a7402043f2a12012be14800d9633042cc2bc1a83f2e1e01721d2e4ac100b8964ed432338270234236a4b832a041a84fc1a41999012889c292e58e8142d00af926780fa52f13a0fed638052a56d528d2943ef29358ec1009843705b8dac43f28c6015a147c478276474470678cad963a046e44bd0e4df72b6152816522c3f2e12011dbb54f03f208601ca8d64b06a2e5928100ca8220508ea2e4ca812620212e4ca8184b962a048fcffc02ae0fcb9880599c3a53f91ac48d1bd2896951cd1d56e130e712b2a55b6522a7b832a053d84e63b043f29ca010fc87480729f612c11a64f3015fcc00fca84043814a53ee12594a81849653a0403594941467ca8d65b042a14ca010321758ec1 (cond (Nat.blt j 8) 0x14a1ea5968100ba87104e98680e893f909140fdb828043f6e0e01652d802e6088100b9830048f0bf032a152010ca8328046f098aa2e54e812a92fb2fd0875328069d798ec10ca754804466b334821960b043c832a0860101ddc2e0b7bf0e21ed43d66acafdb7a042e42ec06f762e1fb0a45b807571a6d0fd8aa9d2d8ac16018df0a965380418469d18432a1d2010fb513b0fcb2e7f9ac10097603042a5842014a352539dbc2c08dc8c692e54e810b92ec2ea2ee7eda4b732a042dc3dc315042011e21e00fdb758043f6e1601cafdb8a05d52d86c100b9850043f29d20106d853960b0729f596c126a0a75308040157c58cd7a42f0c932b61d2812c3d19d361f98ec10002a1d1015bf5f71e406d5a1783f6e920100b9630043f6d8e012864290fdba780612e58e81369ee596810fdb848058a19a8cd53fc18c6ac3b4301091380db0bf0a62700cbc02a5d58100d653504516901be8036e5841cad964a041f168c05e83fd10032951815b55a5078a4b962a047bcaa4eb401660d3e91e17f692e14e8172b0002a1d5811632330a85408042a54ca010b12c02614dc122ccad875a04c3b14a5231542760b0551d84281212ec3849fd0dc1b42c03290820107500df4bbccfc49c9e55b03a518495a630e63853e3252f732f5705680096535051c8daaeb6596810ca53280429d4ca013eb2230b3 0x55d5622b029d6e4ec14630a80ac00ff10a95a0b6f50609872111273860cb963804c9d3bd0cc2b84acce5d2594a813fc075210807b59486410b40b7302e4480042556300cb9840432e18e0110480753937f1e34ab1331361e90a8cafeb8a042cc8a7cb95a043ec03f200cb9740589032e5d6013202b25340aa1e000be61d6e4ec153212c1bc00fb432e5d201111b9090dc1d2594e810cb9538055807d80a7cb96a0432e5960163a53f01a8c9c03e58b43a82b803f6e8810b006300feba604e00b96350403658c4112c5b252636e36c1e26bb6b74ac47a7ec7e62fe1280792bc1b200d9535046bc1ec03f6e08100fdb84043f4a8403fae1810ff0e90fe8748041c03f61d201875d63b061fa59681076079ca7d96b0729f656c162b0e0530019d09843a97f82ed50a207f0fdba6805df888198dbade881fc2812902a52a0294e7e02f60674d500ba9610772a58241dca96190419d3ac96aa6a87b70f827f27936133533346f06b121a4b653a048b08a82903f6dd20106b07f1e974b953a049c8cd212d4ca8122f0c1882e81acae41b82df29f6d6c10019489c19c9bcecea1ed96c16955d601cc4180da43c04a18d81b87dcec4026109c15d601fbda8998329f592c1a7b964a04329c8601524a7b932a04d8c03b266122e0b75eb0a806c06d06e077073581d86f11c83f6ea20106e63c503fa9d201)) (cond (Nat.blt j 10) 0x11a1009e14997f04f48bd0b0e5366343d0852961b04bf713614a814489d32245006727a46aa7666691b05af6a03237325bb00ba96304de1aedda418781e46ad178c4dba2a0559696e58a81769061e212a58e816ae271a8b963a05d8c18722f213c00db840043fb61201061b8c897e1489680bb02a0c8201224c4d873a050d0c9d842815f96270b9654806a2e59681a2b961a04bb832884201d87e65b04032949010a8753804a894c9d82c1985e63b047c005ad77063573e1762c5e98bd5eceadcf1ce9cd85ec5f1ea08a403658501061a81864777cbfed8a04de43f6d960106280187017c060d94994885fd4f9952e4ac116cca4d93b05a9c49c2e83fb29201ca7ed6b069d2e4ec12390f80eccafed8a04016c62b6622e50720d89d88dd2ab5b30cb932804fd0046343562916a6602e307006606a0650cb984805f6f11a662a062ddcb5cac183e060eb21358ec10c841080507ef7ed5364f607100db636054b4036d8c41374754932b05513e13f3d19c3e82b50c612594681064a74b63b06a12ccac14e80fe1dd254ca8100953130430875318044c41f83a82f03a03940332a75b63b051b44c82c90b42d85c0052a0095323055ec02e54d012300108dbf0182d6fa6131360cb9318059a418701264ea0ed0a01681694432dd52011909c8845a928d0e402e589c11d600b6525041d020a83a3 (cond (Nat.blt j 11) 0x17ed7e974a832a047adcd1cb01947dc29cc420100dba440428c291687b61cc6410a62a701ff93e5b8c8a98a418b72697747a24f5764736060ec03b6d84163424d88d80b00dba720418240a00b600db872040366108100db842048b46d89a4ee199948819365ea4a800d9735049d16c5f887c86ec03994d4122e3f82f41a71f384b953a046a03e91ac7bc06fb6b25fe7b73403fad9412a90a53ca9504404e26687396b86f91a933627b4aa4667b97b53ae063a018e400a532604ebf1365ce81286a9fbca9030a9753804c8c1fc9bc7a09c8bfc1b01ac047457a2f0327510a07f994424101fb1ae9bc9ebb1360ca817af062f8cf818bc7b106381ecc18e21f75f66e736a7796b05ae6220691a822c06c3e006e6f541be5c8c1bc781106da8b962a04aec906a1a306f0a821080490a52108076ba61681155a05f41849bc03f6e14106dc4db82a059ca0ae5868101f8dac5ba5e9418b45fa0613b86fba5b963a0713694e815a47ab062f078dbce9ee58a810a72108069ee58e81c4da73a05e8418b03307a3062c87f8036e90010feda4805d2e58e8100db740043fb5d2016e23e96a800ed96305fac03721c41c4d872a040361cd81c4d972a061ee58a814214291b363fcbfe98a07fa5c8641dae975a04ec0321d52013a91003a595c1324fe9510905476853b035f994e81da7e65b054c9842c1 0x111dd41e47a69d364ec10ca74080405fc3644f450000dca8105511977b001e84cc214c82016f2007ff1f6a1681548320a041c006e2773061d8191df402ea19416b500a87340402a1cd81067d0181bb57c57956cd68d58c02ea40c152aa62b90b06a0ee42c1a83b91b04180480021cc0c173e6b00619c1865060fccd2ea3e5ac1065dcad0196d00dcb6306a36d8e817509dd32d8e81a7cb63a043b6a12010da87480436a1d6010609deade9403fb6941edaf96b0585b000c7402071f6d8e81ea8f96b0717698a81787add20c42810ec7308071faa16810c521080402a14d81531a90b0431d4c601752831b05d7698e8113b0ed752807b7ee9e8101a81ced09802a18d01062d5da1cc9c9d5065956d57dc39019297236e76774bd4f5060b01824ca8d96b045e8c817a1ba8193c064c879432a1d601a86b95b0529b136d8e81874b63b05d2194e8157926b1b8dbfe96a058a8a1b23f0a7db85a071f6e16810feda780431d50201da8e93b0552084281c4da82a06a0ae46c102a16e4ec10ba748532a06594c824101c98193d064b42c19ecb9d8e72a358ec11b10ca8728050f418f07f66e94bb1a937127a1aa00182b2376367273aa7b96f0063917b99882ea0ca010da8328042b952a0ca8100a83240402a0c88117e00da877041977065d5cf53f09c1dec85786b21e2006210104018c4041)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x40321d101c8da74a05e95df403b69d415bc0a97328051c72365d281c8d975a048a548cb95f97235d5281c87d65b041849e8006484f7e60757fb060952e0fc0193e21db19c8ee1d72e57272a728191f919018ad589d90caa16d8ec14ff10db03ac9f018e0218530a056e1d4e582c177954989efc9d80063f4fb0193a6ba72aa87b63b052cd9b55b5fd8ecdc951e418a8449c5242d3ea1ed8ac100eb96505672162176500ba87505ff5ba1698ca5842817018be062e021c842013de81dc90469cad86c1348e8cbb135d4a81c4da72a0510018f13e03b800da87505794bf1acc3d1abc18e56fba8dba7a04036ea081a87d63b048fd298ef9781ce99817d96b9581fa5ec84cc21cc820146b0e000dba42041879548732a04984ff6a16d8ac14ea1dbc90b8e31d99ae95e2a2d94e8122e062c018ae085210806a12d8ac1752961b04bfe935d4a810c05a40f0374174003b0efc8ed4dc8f29d764ec1d75e63b048f32bfb5e81005e8cb0bd08f018a4060e819f332dcadb84a040577329650a0418a12f101ec8423e065084f18b55ec2b5dfc06f60786f06ec07935df804b3066e5bbd9b4e846f0ae406f44c1a2d06284320c8201061b818700757ae4db9d1e419294b34b94eb748320a05bb9bb1ba9ba17a9aa9aa1a98df81dea12e4ec12e6874c93b041e032e1d6017a85efc8da63a0481b6a3a5ac1 (cond (Nat.blt j 14) 0x47847941a7966b065a98f58e4329cca012ba060802e594e0133e0618cde4de1d6e58e81cadb75a0407ba061ac2b418640feda88043c819a627937d37c07e062a8187c2eb067d55ec32e152010818387a40658d0b01a721f91fc00186806184186a061d818a0068dc1a314b1063a802e590014ee00d9640043fb592017a24f60c19b6c8db64a047d018e81f701991e801a8a70031d50c157b5751588c18377e185b963a043214ca0100c8756041c1fa12f98a01b800679d2dc6561061c95c41938064c81a671f15636e74bd5e30097613041b9e0c8540805e547210a04d801f01e9fe004b300a96300418ab72a00ba62304036e98410b2875a62b04933e32b1722b90694677b96bf0625f7063a018ba064a898565bd84a532a041d4c82010c753280769798ec106fc7dba5a0713694a817eda52b61b040067f43064a01a372c78402a588c1017e57b7b69942417aa84a653a061ee59681062b5ee94006b509f236e9e816fc141a26067e840648418b95f45f6c8d654a05edfb59442415b60019bd068b433b2663006a1089be11e8bbc4fd0d07063f41a2c84a962a0612a54e815266aa5a85a62ad84a732a047f769f98ec10da75480401a27a65be5e67f277c7a02a91721b00ea73280418a000eda7704d06e017ed1cc18a6062d819e974a932a0612a4ca81063c818aa5e500c85440723659281 0x10a8063ee176d8e81ba7f96b043b614a013000638dd905662064d4192311b67a007532206996e46c1060f02e00063812a5d858e468802ea44c163e064c419fd3f2063fe1cee46c187db63a0431cc42010ed874807b63e5ac1edfba8a04406bc02c3e54c4241ba6f95b0400609402194d41060c31f6196810a20018b306089fe9ff92d819f12e2068c92981aac7bc0629819af06b821d2a4ec13e4333063c819ac63f76b00ba9530612a54a81063896bcf8d8fddec02ea48c10668c1ab27f84b00639c18b1062a019b136dce814adda7e96b04321d02010ed2224c1a3d3c8c401d50081126875a92b04ad470619588d8845fc321cca011a1fe95219052ce1ed94e817a8060881d41cc1df697a4ec1a52b91b041d80061dc197806a9c197e06ab58c4025440c1668654910b04197006f063b9ff71f6e9a810787e4eda65190713698e8100021d50c157e00c87540418b0061062754910b044060d807e3479069cde8df951f418ac5797e7061b4bf7236596811fe795e9f062b69cae46c17af060cd51cc828163c001876066a81a650b814e996948981ab106a8c1a670b17f56b16694610e606b8419720087544058d9398186e31ec9ec14a93b82a21ea4ca810c87218040061c9f842d058c19f7063f887ef66566312422247500dba86058b95e0e9419b1062c436e18e01062e818b4061ac88c19ef)) (cond (Nat.blt j 16) 0x1063b08f0197b1d1dd8a83dcbf54b14986c8abe1cae46c100192e0c036a58c106a858d49fc197801cc01a3f06ad9980d841afe63c064ec1965791ac8d4186ac5d874a056e419ec237065d83295020127c062a9ec0f8c56ec521760b0696e4ca810ca5218040067ec3b4a95aa000818fd5c842922e00192558af08b818a26f86e02b55280b84332e530642f08186a62c276065bc0548b5bdd49dd9d0c81af500a87520419372ee00a87460419aa066f179cb89ddc1a77312f51c436e1d601001a231018f3061a41865067e32b6596814e806c9819391b7a4cb63a04006bb9bc1bf17c18c18b05560429067d4032d5101064d81b2300cba40051b806af2a5062ec06ec061d818e60854b4062915b1b892cc06b121b852c80067e882206ea4fa2ae061d1ac88841a72069b13812e12cbb6be62c11ae5af0db8748047066cdab819332202b6243b695201a5db63a04ff42a0192da4c832a0419ea06395aee1ee58e814ab00183f063c019f31e1069d45a41ec1ae90638c183d060ec1839060d59f5fe419ec067a93cdea41afd06be41a2e064c019220607c3c108d7bc2a1e061b5dc52e5aa59a46a16bc6aa132d8e81064dc1931064b7176d8e814edc8db63a040320c88116900c5326046ce14ae46c10cdb41c89bc321d4e015ea2aa063f42a851111807696614b1069e46875a93b04183c26c06c5e8 (cond (Nat.blt j 17) 0x17aa066e41c1fc01a632ac06cb8ce124e736d741af0063a818762a906bb5ab9b89117900b87550418ff060947c10e018bb200214c9815300a85218054ca582c1101a7106e80beccd5b9a1ee54e81fe65219056a80065bdd8dac54d0006fb97c10f214e586c152c075310804018c40c1064cc4737321ee4ca810a872180400699cdf8c8614ad86c1001aa306006bf8d062e9a899f92bc18ae06b801abd06198288fedf801a3327c4b733d00ca855041972066a019ba1c4f94851e80329d5c12e0063b86fd0c818aa523c7d854a041a2627f6b1066c92857f696e0ca814f364fae14a582c1217530a04be41a3f001af107b2723f406585dcc19a20098653044064f82a194e0167fdca8609054841be6730001a784a40628c183b0772fd069881a3a2776a906da4b9019aa4792fe5f567d4ec2f12ba06495b9c0064f147b40689c1d89c019af4ab069b91b01967065f4bf01b6206ae036594e01c7d965a061f65968113a00c75440419f9272066950c4fbf2b6e1e81cafd87a04a00c75220403294981158d919c19322e8068c4be8bbb13618a81a2b861a07f6184241014d14a832e0ca01061fee3658e810019de9419f826147c06680f801b33063adebd9dc32948201cafe98a041827a5b862a0549000633bc2e938196a064a5ced1802a1d4a012f166a60c43b0c1924061e818786f6068bc1a25 0x436e0ca0100dcb83043dcdf419637a106ecd7065841a3a7ff5e37f906ee41c3f070cc014c80c12ee060817a01be2067fc19e906dec032e9c013838c1a6c00b843104183000dcb43046068a01921293d450688020f60f106ae819b50eb003c8ba927fc5e45aa7f80649be59482410e8a4b652a041ab7001bab00cb640041a2300cb840043ba12d94e8100dcb6105fc400698e1d318ec11819e0029ee55281a7b654a069f2d9281061e57b40069b41a3d6f82aa6e2060ab21b656c10669693218a8106aa4006acc384d9cae41fc1b3d7ff24192d7e37a376ba87b95b04da858869c606aac1aa72e006ed819f347f43d152e94cae42c1064956d56dc0372d4c1568a4cb53a041b419e6001aae6b87f6063c15995d01b098c19e50ae01df4197d065dc197f0b26bb06dc54ed7c45a959436e15201001aba06cc41dc2e50c8197f7b1202a93985065bc309f3c6811801927001ba8538536537003065d57f42dc197d182a0ab8407506ccc18ef6b76b3066a018f953a4b16729f616c1068f4ad819e9475064911a1d99b424423001ab60b5065ec40a62ac0fed878041c818786e4063b1ac01af206bbd38419bb06cc10b41a7f069dceb8ad0c8419e76ec3af533094d12b91cc18281f3330062f8cc54dc0066e82cc197908290aa81a7606e94ce9ae4ce5d32d063ec19615b17291c006ca82c90ac1978))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x49070b54d9fcc19e9068850e4031d4901164327001f47070ad4d0197313d067fc1b2833d069c0f8dfc419e7069901b20070bc1b70069897fc5fde8c6f9c8d7f41c2d0629d89d2d93b8fe19654ca810096525041c25064b51b41a21ca8d95b056e81ba00f6064ab617a4ec13b65fd3a62fa070946c43e49a4aa418774b675a862a04c810c84f80077137381a280ccdc1b2206af819f97f306fd419b7c7d964a0403019fb075065fc1a7a06fdc183f1354ae069a02067ddfc5fccde419b52f646f4c6d819e97bb001a672c19fa068ec1d0197e069e4183e13406bdc346e063e00365954132a0638cdd4e801af037606795eac0241a3906ff81af50e6070901a65072065f01bf4060f04c92acee138cfb4743b6194241ed865190761ba56c17e906bb3a54c82411afc4d953a04dc419bf7a90019f206c060d84b1294bb72a3f9ac1064d4ea4d84006bf01a81974069bc1bec12a322060d17f01baa065b8ee4ec0182c060c8500dcb87041b327ef5b30b86548057f019aafed86590419677e37e16b106bc81aee327125068e81a30311846a0006590498eb019727b0066060b81828061d81970069ac1be80085323051f8bf869436e14e0130b950f82a19520100b865106196e46c1865b90b0418267a67bc1a106bae9f6d8e812ff0eda748041a31edafb8b069ee54e81b86f95b07e54c8241001aeb (cond (Nat.blt j 20) 0x106d8c18ea0ac0b206aac1b697e62f5ca8db6b045dc1edd2a18a8107f07c07e060887f40069a8b060f418eb1ac7e706ae99b41bb46330628419af07a7797fd52057dfed651904984036594c1f96521904ce42a194a0101a9818e6f985219045ed7ff2b6e1681003071b40081cb4005c42001b623693f60b0681c3e567068c819a4060901b3d06cdc1bb4067e8da81c667b800b65350436271692f616b16116c069e15a32b6d9681005b42b57070ed5901a2f06ce8d9c1aa63f30608419f77b506cc01c3f06cd01c630668c1bb3070f53070dc193f062dc1c39213981b3c069d01a3333132e42406e981ad09418af2d48159c606dd84918c432e18a01129734736a4b862a04e955932badd681069d54f01b7b3bb064d8193a279d75e93b040064c819a60a8481c3653f068a81a2e070e018b219288029d89013aa070cc021949411664bf32706406ca41c383ec7fa067c1eb81a6d32a06dfc18a84f956006cccd80c071e01920065f0cf818706381e60f606ed21d6d8ec11256275623b2754b92b058a07a0ffd5e403428c1c33209070b419354751634bc068a4a5e3068d01a6a070c54e81a2506cb8d8c1a7606c981c3506cc0cf4fa5fdc19ed065e41ba9071d418fd06dd93d01a683fe0ff625064cc694b7a93e01e47296231c31c84201129d6e4ac14be00ca754047d4494013f3e507f 0x4d8cc3a337b34eb43b5d520134e75dba3a0419fd278001aa906a067e0192a4019bc66423a7fa067b99c819f24d106b8d506e9c187c1eb060981af96ac7fe060894fcd986d4dec6d1fe002e1cd4154a862a059846d0183e1b50b85b1160060f01a2246727f001aa606706ea419f54019277ff067ad9bccf9d941aee1b9381ae0cadb63a040328c8811ba36c0ca3208041b7f072c0cf41ae52819b663e1e5060801af37f8061d818b60639818f85f200874350468858c19bb070bc18f1065fd4c08d02d4850dd8ce5d2194a81378652b91b04e871f6d96810ca85380419f126ca75b83b05d76d8e8136b36a001b7e69c067a818fc00986300419ad63522b7eb0678c206ad1fbce101b70063dc2e42fc1ab806dd8c88db069500ae01a0c1b710728018fa7ee061b01c2fa4cb83a057addd419e1673001a77616061a818f81b97f406b9d9e81a6a069885fc02610d41070c80069d56061d16841868063d86ddfc81ae5678063a879c1b710c193e10f8111419ea4350819a867e063d01c3a067b14ad8bc8a0182c062b8193836712e001a74541b770678c1867063d46d9fc41ae4677061cd68018e91e60a9210804193cca5d92b04ef4e00853200419e643106db41c7e7ea070f818a462c0ac3c806f8155002d9514106b992ec30ca863805494d8cd98006dc4f3419bd063bd8a47fdefdf8c02e10d41)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x11ed722073b97d7136d4e810619400aa0a84d2067d003610d4100d874005189fc81b310c1ce006ae81a2e06efc1bbb6b66bc073b81cea52f7e47a443dd8fe96a04cb819bf0679d0f86d08e90c41c7506cf019e306984c997c42bc006398b0a65ed06cec5f8206ecc187c2f4277072a14c018700e406aa00357b01cfb066941aa9c4d963a04014c40c106ec80081b61003063bc0326118100307d00c84350400c1f419e900506ac80101ab300306b9c0081af0001ab7078064e018aa1f9467060d01b276ba0617c1af10631def81b214285e1103099c819ea6e0071f01a2e671170061b8197a001ab60770689420c1801bb20738c67e5062a419371f8060cc1b266b92671e21e62ae6705be061b45bc39c007606ad5f741aef061062a054657bc06bfd0996fc19361f7060c81b256b8475061a8196a060919c06d4007506ad1e701aee0600629c44647bb06bf90956f81bb0073857a01af8064d47d8183106c91addf8d5a81c3900ba86304e969dae46c1062a418eb0619c6f8aa91c8006ac41c81bb406881906badb06e941cb406eb41cbe064c87cc182e06c841826060a818a20629018e4063d019266019f6067919e99b0da4e99dc0dac1b7506be41af33721e4c7db83a0485ff3c18732c6c05c419e9069a418237fb070f418ff0c7320804984031cc88100da7350402e9cd411e248dd1e3a0 0x400e9064ec3ac1c01cc906b941a3900b98360402e4c5010093103041bf77be062c8a941bf5832910b04c071801a317c192b065d41818e4035d50010718c1c61ca8d54b041c8fd802a1d00137e069b019e406d9cbc0ad91e01a7c613841a3c4bb001b2206b0e3068212c81927070f0990187f06dc87063ec1c2a1ae46c16f2065881aa6069a018b4063a01bfd06fe41bf5074b81d280749018306356747b87f136e8e8163306d901b3c0628c1abf067841873475cb8fe6b04ca1842814b8065bd307c4bc068df2b61ce810020c8002f01901c74066801aa0061f818e27b206fbc1cfe0019270b9682ec19018018c182506d901c340689403660d81072d58a0021d0dc166f068c40260c8c106b881a2c06fcc1bef06fac1d24060e81cfa060801826060b019ec7b406cec1a3e53a067c1ba02f87942f5fc1d2e18a817ed06cc90a5184c4702a8478067cd1c558558819f733606db02fc1a71621001af50b67818fa237061c81b6500ba873041c2e00a8742058981b370dbb8197e069e02a184201062e41ab106f981875073d5ea40069801af10b20b06da067f0a2d1b1ff01b3b233061c01b6300d863005fa5f9c82a35e019ff57ec1d6906b941a6926c067b41be47254ae2e100a752604cbc1cf246d634463d7e965a052991c0186ffe96109041a264780a7320804045406af81a34068c81bbf) (cond (Nat.blt j 24) 0x42ea18e01002073c002c2e01cf309dc4af01bbe2f9002d84b850b324a201c61075c01824063c01c65075d11819ed0ff72a1864106ad41b2b075ec18736bf671070c802950081002073f40182bc4a82c82cd3201cee101c65070f41d76075b018a4300260c8413018bd069ac1a3d06c8c2990e96cc1aaf2b606dc97f81a79064af136a0e813ec3ea3eb4620049c4942b0306cc4192d06cbc3c48801bb6074897f1da40081b654f5001ceb1250ad06b8c19e900986030418e6064a9fe81c370759800719448c1ce3305f44075941c3606cd41b2d0749c02a1cc810cb8738041f0ce0006ab84802a02a42943c49066b9fdb136e0e8106806ca418e9063860ee58a81062c81a60070e41a3206be01d6a07b30aec186606a901b01c2b00865110772a146410c3fb616011b85267e51f95fc63a5a52b906ea000fa06aa02881fdfc01b24070d41d66061881b7d06390adc1c2751fd81a6472e13b06a4f1168069c81bb29f58ec13bd5e62ae6282b7003dc19680f80a007d071c41a260699802e6098139c5402e485013802e5850106bbc024840c134025840c1070b81c227ef7e9068ac1a67062f4d2b0070804d070ba86280418039dbc019bc06dd52060a29ee19681a3b862a0419029d442010ac0699fb61d464144006cb03b4193d068ec42c506b9c606ff802ea4cc1089e8183a06cd41a720796fc 0x10030937b300312706c5a9003304955d000c19dc8400c1af30032c3fdb9400df6c009e06cb0006c941b83f0717738189e065120103f853672b6074d419250698c1b7136b0b12ac6fc3600c53208056841aee069a31761ce8101a06c883f03174203e4431f6c196808d901d81d32064a1e981b6e3680a22a96b8007603e01a81cec7a37a7062adad5af00101db4004601875005074b00141ca2007069d001c1af300606bd00141b7d00406be04c000c1db9002076e804418cc066a4e343b059c18b96ae4f700b97540491836aa064e82e54ca016ae6a62a60649c1b6300b2504c3a43b0a381813d018b606d901a3a068c92cdd89abc1c736ad00ca5340438028caa44801a77a3b962a040066b43983a8b1c3a4036614817e00666a9007532304a94193306adc1c66068c54d80686061c032d5020167c7bb062b401c1be500c494e802d16a700b3c02a19501009348bc02018a000706b8c2a18c20100506b844900101ae0)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v294]
      cases h 1 2 3 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v566]
      cases h 1 2 4 <;> cases h 2 3 6 <;> decide
    · revert c8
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
