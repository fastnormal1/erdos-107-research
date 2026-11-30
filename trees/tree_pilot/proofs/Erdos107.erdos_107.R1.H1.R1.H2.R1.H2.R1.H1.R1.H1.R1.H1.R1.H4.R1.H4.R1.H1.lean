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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,false)],[(291,false),(294,false)],[(291,false)],[(837,false)],[(292,true)],[(566,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x107900db9630403c03a6194100f00e9765040340365d941001e00321d941001d802a1d941001d002a1d8c1001c802a1d841001c02c80261d941001b82c00261d8c10000001fc100edb5304040032e958101100a98520400a700987570400a500987550400a600c76540400a400b76500400a200a7654040000005f04032e90810000000fc100a98420400770098745040075009874304007600765460400740076544040072007654204010036e4dc100000023c100db935040068009873704010021d8dc100000003c10087633040064007653604006200765340406803550d4101800a54330405802950c4101400954350404802550cc101000954310403802150cc100c00854310402801d50cc100800754310401801950d41004006543304000000bf0401950c4100000007c10098727040000002f0401d9490101400e6322040480258c8810100096320040380218c80100c00763240402801d8c8810080076320040180194c981004006532304000000df040194c84101f00c4324040740290c90101b00a4320040640250c8810170094320040540210c90101300843200404401d0c90100f0064324040480290848101000842120403801d0848101100932150403c024c84c100d00532130402c60043213040244004321104000000cf0401084081004003210504000000af0400c840c1 0x10da63280402320ca63280402300d9632804022e0b9632804022c0a9632804022a0d863280402280c863280402260b863280402240a863280402220d763280402200c763280401fe0b763280401fc0a763280401e5076532804023808743280401e107653180402360a74318040234076431804013d0cba2180401b907652180402310cb421804022f0ca421804022d0b9421804022b0a942180402290d842180402270c842180402250b842180402230a8421804022109842180401ff0c742180401fd0a742180401fb08742180401f909642180401f707642180401f50c542180401f30b542180401f10a542180401ef09542180401ed08542180401eb07542180401e9065421804016d076540804016b076520804017e086320804017c07632080401bf0c421080401bd0a421080401bb08421080401b907421080401b706421080401b505421080405403fb7101002a003fb6cc10029803fb6c410021000a33803b72d010028403b72c4100a00edca404007d00edba50400ac00fcba40402803fb6541008000004f0403b7250100700feb950400b500fdb950400b307000edb950400b106e00edb930400af00dba9104006a00edb8704006800edb8504007700cba8604007500cba8404007300cba8204006000edb6504006f00cba6604006d00cba6404007d00db96704007b00db965040) (cond (Nat.blt j 3) 0x4a9fb6e542410028fb6a542410088772d94241008cbfb64c24100b889ffb6e4c241007ef72e4c241009efb6d8c241008abb658c241009cbe618c24100afcc8661d8c241009ba6194c24100ad09c7b6e44241009bfb6cc4241007fbb64c4241007f3b648424100bd661c842410098a6188424100dcff8c8424100dc7b4c8424100dbfacc8424100db7e4c8424100dafa4c8424100da660c8424100d9e5cc8424100d97d4c8424100d8f94c8424100d8754c8424100cfe54c84241006e83fb72a01006e03fb72201006d83b72a201008e83f2ea201008ec3f2a62010041b800eba91040086e002362330cba9880401ab0fedc780401a90edca7804022d0fcba780401a50edc8780402290cba8780401a10fedc680402250cba86804017d0fedc5804017b0edca580401ff0fcba580401fd0cba8580401750edc7580401f90cba7580401710edc6580401f50cba6580402710ed765804026f0ca76580401690fedc480401670edca480401eb0fcba480401630edc8480401e70cba84804013f0edc7480401e30cba74804013b0edc6480401bf0cba6480401bd0cba5480402390d765480402370c765480402350b765480402330a765480401b30cba7380401b10cba53804022d0c7653804022b0a765380401ab0cba8280401a90cba7280402250a765280401a50cba3280402360cb6328040234 0x401b1eda95390403b1edb8539040360ed97539040439f987539040437e9875390403a9edb6539040338ed965390403a0f98653904037ee9865390403a1edba4390403e237fedb943904037dedb8439040427f987439040379edb6439040328ed964390403bf42198764390403fc373edb54390403fadca54390403f8320ed954390403f6dc854390403f4ba854390403f2ba754390403f03f398754390403eefe654390403eced654390403eadb654390403e8e9654390403e6338986543904037e33bfedb929040138339edba9290402e8fed9429040378335edb94290403bff9874290403bde98742904032fedb64290402beed964290403753b79876429040324986542904036a327fedb919040124325edba919040366323edb9519040364321edb93190402ffedb63190402aeed963190403653a798763190402f498653190402a8fed92190403382f5edb92190400f1eda92190402a2ed962190402eae98621904033737998762190402e698652190403f72e9edb32190403f5265dcb32190403f3fe932190403f1274ed932190403ef26bdc932190403ed322db932190403ebcb932190403e90baba932190403e7f9832190403e5e9832190403e336198732190403e1fe532190403bfd9532190402f22affedb9090400ac2adedba9090402ee2abedb960904023afed95090402ea)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1879652a0405a356b879632a0405a1759632a04057f849632a04057d749632a04057b748632a040579548632a040577547632a0405bfa32b91b0405bd832b91b0405bb532b91b0404a6862951b040535872931b0404a2862931b0405b3321b90b0405b1321a90b0405af321950b0404e952b876930b040478865930b040476862930b040525871930b0405a5321760b040524217650a040537546320a040270471fedba9904046fedba8790404b046dfedb96904026a46bedba969040469fedb869040467edba869040465fedb769040463edba7690400c98002ea5cc1010f12890ffb6e5da410129d0f7b6e1da4101297b6a1da410128f72a1da410128538ffa61da41011fd384f9bb661da41011f52fd1db6e61da41011d10c7fb6e5641008b90bfb6ea5641010b7b6ea1641010affb6d964100eebfb659641011a909fb6e5964100e8f72e596410119908ffb6e524100881087b6ea524100ffffb6e124100ff7fb6dd2410119529fe61d9241010f0fe7fb6e4e41007d8fdfb6ea4e4100fd7fb6e0e4100fcfb6ea0e4100fc7fb6d8e4100fbfb6e98e4100dfbfb658e41010b8fafb6e58e410079fb6a58e4100f9fb6e18e4100f88ddbb65d8e41010b7b61d8e41010af721d8e41010a76a1d8e410109d1a7e61d8e410109519fa61d8e4100ee7b6e94e4100da3fb654e4100fe0ed7b6e54e41 0x1db8e93b0405f7db6e93b0405f5dbae53b0406365f3db9e53b0405f1db7e53b0405a0d97e53b040679987e53b0405ebdb6e53b04057ad96e53b040670d54e53b040563cb8d93b040561cb6d93b04056bc96d93b040629876d93b040666c54d93b040664854d93b040662754d93b040535cb9d53b0401a1c4d983a0405fd876c93b04063aa54c93b040638754c93b040636654c93b0405f5876b93b040632a54b93b040630854b93b04062e754b93b04062c654b93b0405eb876a93b040628854a93b040626754a93b040624654a93b040625875963b040623874963b0405bf621876953b0405ff874953b04056c864953b0405f8854943b0405f9879653a0405f4754853b040569dbae32b0405aa567db9e32b040565db8e32b040563db7e32b0404f2d97e32b0405eb987e32b04053ddb6e32b0404ecd96e32b040539db4e32b0404e8d94e32b0404b3cb9d32b0404b1cb8d32b0404afcb6d32b0400fbcad982a0400f9c4d982a0405efc4d632a0405eda4c632a0400f5a4b982a0400e7a8b972a0400e5a5b972a0400e3a4b972a0405e3a8b632a0405e1a7b632a0405bfa4b632a0405fd64b432a040561876a92b0400b584a972a0405b787a632a0405b584a632a0405b374a632a0405b154a632a040535577876932b040575875932b0404e2865932b040571874932b0404be864932b04056d) (cond (Nat.blt j 7) 0x17a1dca7439058ade98ea98c53d82894c53c88f08eb2b61d2812c2a1d52011c3f295201a5b964a0696e192813ed06f07300fcb84043f21d20100e998bc991d524cac1331cad975a04087b965a07b61d4e410eb874805a9c01273f336907d73d0c1d8c4201016f16e3b54c42414b8ca4d53b058e1ecc0230097c42e0023122b7e50a872180404e6dbafe9b0406e5edbf98b0402afcbfd98a0406e1dbae98b0406bfdbae97b040720db9fe6b0406fedb9fd6b0406b9edbf96b0406fa6b7db9ed6b0406b5db8e96b0406b3db7e96b04063ca8edc6a04063aa7edc6a0406f7a87db6b040629cb8d96b040627cb7d96b0406f1c87d96b0406efa87d96b0406ed87dba6a0406eba87c96b0406b06e987cba6a0406e7a87b96b0406bedb9fe5b040679edbf95b040672986f95b040675db6ed5b040624d96ed5b040671dbae95b04066fdb8e95b04066ddb6e95b0405fcd97e65b0405e7cb6d95b040233bad985a040231c7d985a040461a9d965a0405bfcb8d94b04022b5bdcbd984a040229cad984a040227c5d984a04066a87cba4a0406a1876b94b04067f876b54b0401f5a8b974a0401f3a5b974a040679876a94b0401ed85a974a0406b7879654a04066cdb9fe3b040627edbf93b0406b1987f53b040666623db9ed3b04057ecb9ed3b04057ccb6ed3b0403fbda9eb3b0405fbdbae93b0405f9 0x5dfd5d9ca95f819cc63d0098637055a56d87edaf0a07f57b07337f127542d5c664577061c538559d1bf21b64ec1159ad7fc7911e83fb61e01cad865a0761ba4ec10168dc9150606710fca728069ee0ca811b850296192e4ec158056c7205747772a5964163257e5e05a467427f2018418794b74a50741b700fcb64043f2d9201747d5ecd7d03f1952016696319764ec1599829d2e4ac16e52f45644ee64b953a0403605b906254db99b5726c6f856c00ca94704032e50c17d5a03d03f2a1e0157456156300cb935053c92c86e05b92a0a90c821930b05953b52ba4b821a0429d88601636237239a76b94b04f91f0fcb868041c99f32a365ac14fe864b32b043f2192010a862180721b64ac1009e5ae1ad0c654932b069d2ccac14715be0fca7480729f65ac100cb0e5715a56e4530518e4d26430dd002e59481a4b962a043f2d960100cb635045e04f11d11e09c292e4ca814bd11ab81d884201a54b32b0519dd500621930b053ce92d8868122400c855e98b88cc8e5ae43f29060152c0fcb988057a89cc02e58c01204c12d90c9ca58c6810872108053b08658c2811f9a4b921a0406b15255234fd0ef157909c418b72a59241ca9db6b058c18e8fec3dea1ed92c1270637014e93e4546946517f00d96350403295101cad965a0404f56a9528339a7b965a043f29d601009653405f8429d4ca01))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x696e58a81a5b762a05c864c2c10ea17675b621a0432dc86010fdb75804ae400b94bc7397337e94b413c0650fdba58045f448432a1d601164cafdb8a0402245e26e16ab0604627e15386730b83b400ba765041803f6e9201178191b29ed9528100ca74405bfdbb4cba92d94a810ca874804ca82a5e007f56edae8187747b722060c549d5c43f6d9201cafdb6a0592e54a810ca6548058a65b32b05b8407b4147dd6d5ad018714756fc52b56b617a98e188873f324a74a932a049b1af58edbcdc9ca80c00c75440568d0fca30298d01ec402e58d811f35b16b0061b51c5be149d59d45b75e63029ce00fca74043903f6e9e013ed75a930a0486a4c28164a932a049903f1d42016b46326fec7d965a049d8036e994107c579435cb6fe3b0432d95201013f0bc14f0cf0869d828106f2c294c00799691a8d9b402594c414237a24f95393750790fdba8805a0b613aa7b952a051b42d019d4864c2c16f306d6ab0732ee0a865480403a05a45a67385b75aa0a25ac07568eb99ac4d819190e406bcad964a04a0645354f51fb1b14eb2e7215fd5bd9f32934cac1060e018a843c0fca21805b88a872b658a812ec06207a06406a070c86d32b043f29c601067a7b821a042d09e406fd068009642504057a72e5a206b41984f0ba5ad5bb2206e10d3985ca4d93b05bd0186f029ee4ca810642588819c0372 0x53c02a16bba5948641a7b865a0418631e2cafe98a043f6e1e010a5874b93b04076173da4b653a06614c4241fe531090488e92e14e81232e3f96c12fb0cb8748041f50c01d80064ed4cd0f4c6b667867437b84a953a04baa1d2a4ac147b7b2060b9a987acbbc5cc2bc4c8fdb6a053807f1ccfa54c8241015896e9c8c32195201863a91b06196a4ec1176732531a90b07a54c42416e21f1006811b92996a9d2a0ca817286ae3fd018c018a05a053e57637419ebdeb449cee0346807784a932a05ab1aa0fec5f5c9928c07ad3783721257a97b10a706407a069126a4b862a0421bf12006c56b0f46fc4750651610f913801e9cce8d80182347053c37c12c12d00fec99d6ec2a18ad895c9018e14e576c3c18204b352b4b1382901841dc198b46f104caa1ed96c176710e8002e5d10100de05b45bc7e9973133600183200976330421d4ca01062d4af5d88dec88c885db1ce8e84de42e1d520100b984004fd43f6e1201008f57edbe92a55c56c41f9885b9890b96528046c84b452470a75218057a4d94bcc4c8e1382405ae4363e206c6e57214622e4197a07015b48e57ddbd818b34b773e3695ad07a5fd5ff62c7f66e01a500963030419418950065427054858c2c13c32e5960112406a0ebcb9fe3b04329486010c75218043f6d96015bf33b2e70c87518042290b0ae8189bdc07ec5633375a32ff) (cond (Nat.blt j 11) 0x400ad7de066d1ddc19e27bf7b36bc3d2815a92a0e88bc0bd8193e064f1dcdda5a99ab9ad82e94ca010ca532804182100a742104029d4c412a000ba65105fd02ce1524cac111bb61e99528187a965a0468407ac47777a1306b322100dba85052d11e94f82a14ca0112d52f17e0cb8548046ec7f365bf8ec101edc187d7a51270e40fa3347f542a244e04066e1fa4a00a7544043a729f596c157801ed09f4029d08c13f40e717a09080ff8a99efc01bb4ed2ef1e923b6a31b61bc1b91e50019b27e31329f552c10019675f26781af2be1763b80e30ca721804029d0941066b806b03018fd063e98f53dcc9ccc419330feb87805ae418671f04ee0b80ee0bd3283067e97bd72d57432e542630b042b430ca4208046a86c84bcfa84c19c803b31752b767101aac1bc70fb6ef7fd7fb7f97f7065c8be01883a82e4ec85d17a86063d53c8c8a9dae4ec161ca2e1b64ec156e3280cb86580429f2ffa62812b25e401a9919c1a9fd002ea4cc17f77f56e97f1065b0bc9c0b33ac17716e5e41a1066996c83c41b48a8197a0e4a74b93b043f6e9a01065b1fe43cd9d9fb5db5dacfc85982a5d52011640ca75480418a81a1a75b92b041d48420124036dd94107d0b30fdb74804bf02d2996e4ec1768985320904f0c2b402e1d0810a543f00196e328874b92b053188ac07e116037e06580ab8a895e96d06ac7 0x71765d28100a9535045dc187bdca8639041982a194a017b913d4620a95218044fc025d49c126f01485ccddc02a5c86014ec43c4e24ea0650097303055136009630105fddfd5290025941412352a33236e3061c92ac30a8732804984fc0f906540523a87b63b0432a08601218730a040067e3f594c2410095303072a7596c10a953280403645a42e86fe2dff4c009479749652a0559849c4a48be16e59281123061b35d78cac147cc8d754a0404ec76177712f217630a04025d09414361212fe060b5f841867c8d974a049b51dc29d5ecafc85d4c281fe6530904067a5305262604e44a4060953c1ebddd5ecc998513fdbafe3b05cb818346e120fbc7c87d94b0407226f50e607e0780737ec1c4c19dd3d5385285eb1dc9cf1ec1c86a42c100a975004e94c9ccb4192706181b95bb552a4ca81744e5dd4182f5682e864321c860187a932a05c9c8f9e3e06ba012f41c9bbc3801b419b80a973280419616e27e16fd4818e50638c03f6d9010f912e379064dc3f595201060b5fb592e4ca8142164b832a058d9af11e002e90dc12ff2fd671c7db86a0403f6e08116000fdba4041c46885e803fae181277a64b93b05b883fa192010fda64805eee99764ec1d65e93b06197a4ec112313bcafed6a046945f807b4060067e02b9af5f066d5f99de02063dd58c9dcd9c7fcc94c84bdc4d84a583ef4d6)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x47d50c819b333c060ac2c9ec88e09f84a807ba069989bc6f95bc18725ef1b25e313653d56506b981c41ae806aac5fe12e4ca8106096a2e4ca8133d0a107e2f287b932a05906284187f57433000db87004b2802a1d08116b703b61d20100c874204182332a2f0060848c018733b01222ddf89d8187f7e5531630b058be9721d281c7d865a0418ea0c75318053f9890321d520101eb558818655e23c187532600cb87005ed018701a45b512806ae018c19e34e9062e8806599594ba402ea18c1061ad6ca613d4ec1631fed86390418bd774068a8037218c14e7061d018e8a7c864a058902a5eac1948a5ff468696e4ca811a300192406ac5c4e2062cc19bc53a060f56e85f55d96b81ab3200372e0c131db6e1281329f2e12813018b6066ad8f5e98d4e1388f0f4018644a1ae54e817725ec061b72a3656c13d1785e8052252a534324065060dc5dd6a01aab581aad00931050419ed067ac19e85e30689c021d4c41a86b93b04ae58a6a16e4ec10db87480436e106010db87580418ac066be1064c2c1066818c92d81d504201854931b0436e192010db854806196e4ec185b932a04f0a85218045a80530069ec64ac0670a972080500072101053d83576522060945941916c8f90aa836e1c601014b0d4f84f0069dc024c814112f7b60ca93080430802418e406701ce9ddc19b16f45a43f43e8 0x69cacc6c100182f060c019f00609c183e068a8bcc183a3ad061981a3500da9630419a5065c4196f065b419657c1ab66ea4e242485a964a052c4183e060c018230feda8805ae9ac06a58e10c8ea1b881961064ac7c5fb88b4a9990a4c2c1009742705090be08bdfa031d886011794e5da7e32b071f6e9a81a64b92b071769d281c5da64a0769b8cac185a621a05d69886810c8510804183b517420a04b840007542104af8021d490113d016f41b280b331fc4ddc1a94e41af90be06aa0ac439419e87fe0653a1a8b952a046fc8949a4fd1ad94d018f31f97b8064ec8ff5978cac12bac7d654a0407f85b9066c818b000ba9630472677f906c8c2b90c1f9018e306a819c9a890538a7b964a044e47c018306670a700a975205d6a59281067ec1934132138c7d854a04ccb6178cac11377af01fc41afd0a85fa5f05a616d063bc18a91e90d800974200428807ef5a40629d8917b818ed6ba5f816b06ba818f7063d57c8ec1352c00b8741041aeb5f30db721804800b8722041d43c1a9dfd81a27064b15064803b836a086010f400a854606a36d9281a8b965a056fcaa2a2d952810148c1ae357b5b75e55ef065bcec45d5087b964a061ee55281063e01a650e872180439bfa590a416750eb06488021d510187cb64a061fa5968137827f87b654a0407bd065a0037258c1138063b05c802a1d101) (cond (Nat.blt j 15) 0x6169c86811790db851804006c5e387a964a041ba26be1a85e80018a35bb069d81d8ffc5f41a80321d1810795e00a82a7062b41d0698788294026647b060fc187700dca81041a3d060901ab54b0061b85c01afc724065fc026109c13350cb8218054f1f88196b06ca1cb019b35be0da8648041a7817a53947d060f56d41ae17b7072061c418a05e5a84b32b053c84d32b05ad418b206298ba81981aa1065d158cda4fdc1b41cc6e81d6996e4ac108cedd1bb12400a2c6e4369952010ec652930b04321d06010745b0417520a06129886810c84108040061c81873068c533ee061f4fc018bf06a9d6a819419e70679419e3066fccf5da96c08e1d0096213048a03807b99f5dfc18e006ad5dcd9ed2848d818b60664401d95001063ac2a5952010e30695a906a1f200a65400594a4c6c10639019b484a652a04900a95340612a54a810095323054a4c4281064d5ff3b6994e41a62b31b0713698a810002ea54416b33eb849532a05ec80061841a2008ef418780699d5e531a0061b0efc1870068f01a22060e418ae50c8844210018ab060d8032e10816690700a8066c002ff17f00875460432a5960157400c8754042bc0321d1010c8540804321506013665a8064f551d8868113973f4b94af84a962a041871546310a072a76cec163e3227e8061e490668551c84281eda7639071369ca81 0x11e8272066ec192106bb58a81bb11f90698c1981a0a0688c18e032d74b932a0419be065881a7236dd28176c6b006933d1e5db7fe6b0431b25b11e91e26390f7061e721f596c12e9440067c81a3e1e51be061dc79d8dc01f000c8722041a81be900c74250406ab62106ea07c13f478d48ddd58cc19419fa7c0062f81a41aa50bd061b0182c4f84e82ad4e20c1be4068e41ac18b6062a018a65a6066d420106f35a1329066f80060a97f81b2a060802ec18e9064acb06abc4068e41a333b1624c4da82a05fdcd2419322d7a578ea1eccac16fc7e83b83b901a9c1ae26a5201aac2a84bd4f30609c186700b9734042dc18e5063cc18b00628019af5aa73c18192f27176a12811c19ee067e1be57fcac18ac96310ca974804aac9805e8ac18981b6d00975310421d4860137472c32d0f50e5001af20a86256f7001b207f64ec0608018600b1062fc1aa9081841ac18aa71cb01af107b001928c7da84a0518019e70da8748057dc006d89d9819ed5f8574066f48242cca0722c4065bf23659281323009642305c9140019ba066f819e006cfdd8c19ea069fa5934cac17307a857a0d292a2e592816eb5fd3ec06790eb8067406cf1d8019e756e5f200c864407236e9a810abc8da64a0403b69941d64e32b0418e4062e09c8dba7a0721f592c16ed066f068a9d2d8ac116dc8da74a055ac28803b69d41)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x418a3c4d652a049e40067d31f6d96813aa56ee96541907fa4c8241c8fe96a040064fcaecc906a019ab00193e06ce9bfc1d8ae819602d05d6fd9064cc2f8196e2a1aa4ca8106332206fd419a907c0a2646987881a73062d1ce0032e59411726a96ab009865304861942810ca854804ae018b81bfa8b653a04c888614c28106fe4c99d4e582c1002064dc18fa644b8400193406c2b0067e819ae5b57f93436a1960100193206cc01be600976370418fa06498187042d4ac0c8732804196057506998491ac418ad063d4b0682ac064cb1f6a1a81c76d93b059f46847a87b93b061ea54e81875a93b041977063f031d4ca0163b067d8a2afc7da65a0400c1bf9060064a8193206f1ada84b93b059c81b41a3301e063ec2981ae20fa064a01936070841bf9069d81a2a13c0da832804a070981bb90619018ea6a6060c95a908721364ec1061fc0321518147e06e883a00321d581596e41b2d06cf41a36183ec3f01cc1d369ba4ec1630064ad892a2e54e8152b063c7236d9681067ad5f88cf2359528100187252467c066ac0063f01a20069b09e0db018f10cb93280402e4c881163064c0192457d1fe068e032e1ca0154b932a053941a2c067b0c473181baa00eb3220418b400fe6350403facd41cb9fe6b047cc19ac06a908e40063cdad019f726f063f47dc746e335064065064a55d81a31574662 0x106dc43b4cc42c01ca60a20a706ebc2b98d81e01c6f06bfc1cbe06cac1b2906c9c1b2306c851fccadc901cac072a81c7e0f0260864a93b0432e19201075072d01c690638018e24018e453852e067fc8981be76e4875a92b04cd0e00b865304dc002a194c1069f0307006cf93ac1886a4190196e9ba56c116b36a3670019ae32a36d069e818733819a30719018bf5294b9072bc18bb2d4cc19f26a562f06be019b0da4e93b042b45a061069d400da640043fb59201001ba43b71a3067e9df4d99d2a54e810019a832462907190197d070f818b9523079072a418b5154b418e706bc819aac86d95b0418403654d41341ec5fdde40066941978063901ca6062c81c3b00b9625054a419f06b5ca6d93b041b672ff6246f2065e018b44fe1f6079062c802a589412e2071de1d2a4ec14ac070f41c819e567806bac19a35c1c6500532030432194a010cb65280583c18bb07e13914eac5dc19ee063cddc5d2a54a81532a90b07fa548241067f54b00ba6e93b0698ae46c1a62b51b049064a14ca442c100b9530069ae54e81d6eb53a041872feb510904ca5442810019bc6a106e901afe452ac3faea20100e96550459ee9b94ec132800ba657041844a0006cbc19fb071b01878065b41a3706210ca1952e4ac1248dbfe96a055d018a6001b2c065a819acc8fed6a0445e637e2ec1600619128994aa46c1) (cond (Nat.blt j 19) 0x41a2c001a2306eb8e06bbdee01abb060e01bfb2685a4067e9398182c37f6a45a8068e5a981b617723a3069bc1962063a81ab706ad5cd1cc9ce00372994106dc81b264af067944d803e58d415fc56aedaf96b04573306cc21f29528187c654a072b6d96810b400196f779060941a6c0eda748069d6e4ec1a7db32a069f6d9681367653b90b04bc40067d81ba17ff372677072c9eac1aae060ac1bee23b577067b52e4329cca0157a0698419347e6072dc706aa5c99c901b6506be5dd819e6129065b81c6ca7b953a04037254c1ca6d95b061f25528106985d2994e8106af8006de819ef25e907e41cb30a9652805fdcda99bc1b38065850072c01caa06a98182323356f0679418b545be5efc18e906c3e996e46c107a3436194601066f520086534041b3d06ced2d403e59541573735073ed8f96b052236068ce1f6d4e815630b90019e7063881cea7f036366806cc4193a00ba903041ac1a68a52b91b05f9095b806ae41aab7b600ba95305dd41a385671bd64a953a041a31066d08c41b35874a52b040067841ca300a653405fa4cf19841b2a064cd4cae42c106ed418a600ba92305ef402ea50c15b006bc6192a4ac16e77715617ad062dc1a419ad064b7e54c824106cad295592e9be56c1063edfba8a0613298a810ed8648041a2186db53a050069d00066d419f9066dc19aa1a9135 0x41d21a85b92b04021948c1001a6f06fb81bfa066b82ec182406c9c18a42b406080036ea1812eb061b42c818773ea064d42c4196900ba913041c635ee6ee5f2778660069901b3106a8c1ba106d85bc02c81bab0bb7bc07806ce50b01ac02990c410ea4e7070c01b6806bf0187d1c1bbe06ef14da18aa46c11024a23f05ee1bb069cc0069a81c2e06be8187b061ccf99badffd7bc1aa06ed06ea1ee41b22061fc19310ad06594484e06aa03cc2cdd3298a8106acc1ab75e41272bc16013f001a68070f818713e406cd109dba5ff57b41a7e6eb06e99edc192f070f1095d3218a812ba0fe06ad44f44944f80069981be5061bcf881a7c6e906e901ab206bb9fec1afe064b42a419b90a17e3821a90b041a28065660ed7f96b05ca4db32a043b5d520164cb32a05d76cca8106ac8c181afe00c865404ff038618ee42c1654a92b050dc1a7b22e9be4ec1182905001bba066b9ee1384cb32a041aa406ff81aea061ac1b787eb0618c192100dc861046a41c4ef890ed8548047b11be176cca814310ee0c85218044e00066a1ec81b391a40c021d08c11c1d31001b3506cddf90183c066980361d1011f85b13b7a63b90b0432994a0187ca65a050a45c40063d45feda639043068d56c21f29928122601ef018f217b17c225001ba900dcb330723b6928187eda4a043b208601264c8db32a061f2cca81)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x50c8d081c26791ed8ec1b22001ab5072c4906fdcc121061a8afc998026195c13f20da8548041b6b5320098323046b818a3062ec1a2508bec6ccce0ba01aa317c06df840bc5fb140070c01caf06ac43f418662bb149881b2f073c01b691a120025cc8c10618418ccb418e5062e50b018a10688c1c7006ae81aa73b45731b80bc4302eb06f813a81b2052d0bd0b73ff06a84ea81b7cf965309042e57e036d95201001aad070b040f9060f8180ca8186206d9418e2062d90a4197217b0729c2071b41ae306adc1aa473072e3b157006fac6d5ff15b4ba10b56b41bbd06bf539c0065c45e830f80618418b52f56313310eda82804b070b81966541beb56b7f82e4173001ca60f6060fc1b62529061ec18b3065c5c06ad1300da874049070b003729cc10658d200ca870041be706abcf069b81a6a1a30a71a85f0069e03065b04f85d46a4cb03214ca017f332c16e001aa5072857341aaf0f1061d8183a06cf54901a6c1a11a6069d81b71381c28069a0294298037298c1edaf93b06ea3e4ec1067d42f418210da8758041caa062a92e109802ea1941edfba6a041b610ed65480402194c4165da32a04c881b740da85280661484241003b6a1e0106fec0372a0c11be06a8438c18a0064f8197206fa5f88bf059436a18601064ec1bba06bc05a01ae474ca82a06a0ae46c10086211055208428153c13a 0x55d914685683f306aa00061481aeb06cf018f367d06dd8182f076d81d6706f901c622af1c1c6a071911b97881835072a14a8d901b68116ed6c84916e81bba125cafed8a0419f667e061b81a66c4d862a04f0018f006eb5cbb65bf96c1fe532090406c1af22a9301ae5063b59dc1baa06db81b70074bc1829076c01ae106afc1d6372172b46e66b5b50cb7328043f5c88352b06d855b83f91801a6c061f8025940c1018681826076b4ed5c918c1bf81ae206bc41c23060b81be3077b01bfb43b629c7d864a071f65928156a337964e53b04036e9c813360feda78055af6a3a5ac1d86e53b041baa0018a8401c667fe0769418e266c3ad074901bfb06098fb41d2d5818f0062e018e03c506ecc9f81ab2074f87a21ee54e816e3a8b954a0432a0ca0162106fb0d84dc4daccb0d90182106e981bf257e36306ba0006290c071b81d2006fdc18be668062f0b2f30699003724cc164c932a041b33063a8ca81d205e70708d1801ce83ff060815b885300b8654804187918557a06b903a7c654a04d981bed7fc00ca21d6e4ec15f73b70051a43a53621a6001a2e34395890e0018e3369064dcd9d7dc006ae418e2435062a81cf606fb5fe01b377f0075dc1c2b0709dfd93cd6893ac1b29073a81aff57c5730e55280e627006e94da019363665f600306b88036ea081061f81c3c001ab6122062fc186b) (cond (Nat.blt j 23) 0x418f706cd41979739071c818ab731071a818a9727070f96c832e5d201cb9fd6b0418a32f1063dc1ab7075fd2fc1d67061dc1dfe358a4036e9081067064999950955c59e5fa1fd10e41e212614e582c1ca8d65b05280006cf01d79071c01c7e07606cf8195628c00fe5350484b700b93240498d18cf06ea95d01c66362c7db54a071f6d9281d65fe3b041d3700fdb650403fad541434013e1cb4007c075c81b41b2606ec5c066b97d92cc1b77064b9ae0186a072941c7f5fd061c1956537f5ed06e8d7d5689d068f077818ae06ba01a340753108044e4007a07c6819ac06b06ccc192c6b6075b81c65061c01aee7ec181bbb06e8402a1c88137c7f3061b59c41c3c06606306400da8770419a5938cac15af066ed86539055f00075075ac1981aff06ea950669d7bd2b0192706f915dc19796b106ea002e9d9c10d5e97956f832a1ca0153c06b8c1867479070d969d5dc1aad32f57846007089584ac00061901ab80708424785a657606ab15dc0062d508818ad12f06aac007006c901cb9072061071fc1afa06e950066897a83fb29e0107595298183d077901ba267f58192106ef95c41de806da9aac1c680758c03994cc100e9531043f94ca01965e53b05cc40394c881732cae654a0403aa4cc100ed9330403fb5501d54e32b04e06fe14db1364ca81a4d932a041b6a071983fb69201120 0x166e678073f178040b60feda58041bc036e948157467567267706ab41abd0649daa95cc46b37230b65626bc6b2063ecde419eb064959003d81cfd063a16f41cf706fbc2c41b7e063899d41d211c66b7063e81dae077d41ab2067a91a181019260649152a18a813770ca5408040481b3d06aa4dccac432d50201003bc3c403b6a141073dc18e20a87408041cf4073c01be80aa077941abd32800a8740041bf34f906dd8d073e598c1e2807995aa401d50081062ef135d4a812819b86a16b10ca752804029d49016a200da750072b6e1e810a721080419f36abdae965a076ffa62811ffa58c641063c8d901b2e001c30062edaf45068d49001d29064e838019640e2062b81e35076d9c39db963283c1ca7066b8192c064b818ba063801bbb5e75dd98a901c7f062f8036610810fed84804a073854f59a4186c061ab1361ca81581981f3b69c8641064e802a1c9816784380a8210805feb61f996c1060960a58c681fe6531907b58c4241700073f81d6a064b42d42dd12c19a3763071f018b573b071d018b372f07198192106cfdcc41c680a97418054e41ae20d965480403b65941074c41da8062801e271c1b2606090183214193007100dba4004186f06bbd8f505d8c28163d0ca41080400649818a84e4075b19ad0ad5dd9fdfb9fe90fc1e27ed653090472129c00649019260ac0ae202e595201))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x4036e140100dba50041ce8073b83fb616014d09c1926063f168419a6c5db84a071761d281c5dba4a0579528803f6e141067e94c361ff8ec1072901cb606ddd7ab61f8cac167c6f306d892c0006ee04841d631c1881e3f069941cec063dc1b2b06784196d3e8534071c1cf41b39067b43dc5072882073e01cf2069cc183d060a57881bf206fa98d59ed9c949c1c7a4af17b06d8d195bd4006edc4804065b01c6f18f9c1b387f873c067814cc1841e3e069901ceb5b0078f01e79069f19dd2e41926070b5af50c83075c419706f4071dc1b62068b10bd6c5ae96d29f25968163806ee8006ed419760fe074d0196a7d9d4fb82064914d01dbc4f327d066f94c52dcfb01cbd3fd73a6bb6e5071b419ea06ca04078f01a62073a56b818f443246243c463063c91941ce34664345af06ee45e19bc1c77003f41d3f0cf901b350f3063ac1e72065a5ce51e819bd781e3b069841ce85ad078841b61067e41823060ad0e16b9bc41bbcc85d93b045f90f118c1dbc069b91841cf34f1003edc074a01d24074881d20672063bc4069e419bb0659ea12e4ac167a071a4f0778819e6070841bf76b10819f6528060a1bb81bf3540071e818ff6735300019700f80fa063981e6d4b5077d41d2157109cd019765770b707100196f0f7073e81bf20b4077bc1ae706e8418e5079b12d01df4074815c018eb601d24 0x71534cac10669031504201417620a04006fe8a5764754fc071c0006fe44068c108c95fb54a962a041c6e0020c706006fa81982841e7e06a901d2b5f0065981a1bf41ba0064c17c57b00077d020a019ad9f06fa4194192d07ad17901cae72f065941b6d761078bc2c80160066d84f85781be806407f079e81eb7079f0192c07acd3ec1ded77a068e019bc76a066a002ea1d4106dac1a2b0658c3f01a7d06ad55cc2d9bb96f819390749178ccd94f4cd5486582c10698292e54a81004e9a06f901c21060074b41d27079a9ee01a74073bcdc8e06dd16d5fa9a981bae0c19ba776a87b94b052e41a270748018ed064e418b14ab004e01d25601bff192074ac1e68069c81ced78c5b37e806eb018ba06dc81d2d06a981d2f06aa8d7b6079079d81a7c0748c192ec5d864a041be1064957e1c9b2a3652c1068901cf584b962a0418b36b96a66a36a96afd86e32b05bb03d401336531d6b9f8c1ba706db41d2806a841d2a06a948070901bfa07481ec41e67074079c41a77073f819290769019af069bc02ea1c410cb8758041cee720067fd78043019250087427041cf5073ce9ee192813ef73d001a24352f1bfc0066944b44bc1d22069ec1d24069fc02a1d40106ff4c06fcc1cf97aa073ec1a72079801e64073f41bb6481b41e6a069c01cf7063e81ea14e9078a53b0183e060f0af5583176d9281) (cond (Nat.blt j 27) 0x436e0ca01071ec18b0071b419ec06f98031d518100c7541071f6e1281079cc1ea3574075f01d3c864b92b040190c0c1179101d32070dc1ebd84b953a046842a10c20101c0613c6b8e1ac681c28367071941e6e43c070e1ef80321d481070d485e74f1101d24218630a05bec5e54a9bd05e01964061b0bfc18e0a7d654a059dd5d15d801a859391b8802e18c416ad6bf061a418bd87db65a04035a5511a5071b018a1075c81c3e0708403a58d4106ff81c2206191ea028402ea0cc1073e952a0ca815fcd86f93b04029d50410758c1e7267216a075ac1d2b4a8063a15841afc070a04810fc1d23077e55ac0245fdeec028e7310093c03650d410083403250d41009078b1abc0201e2d2ff00808aac0281b3a00a06dac0241b6c00806db401c1b7000607af00141ebd00407bcc00c1f2400207c94016c0ad07aa81ab0074dd7f01c81b01c256734db8ce068e90f05065801d2f0d8f9f8199d5841bac4315fd4b4092cd2c559c1dbd76243256806f80016b0ac49b88d068e50ec1ea906abc1d365fb07106b070904064fc01d508c1074b58f19941baa5fb4b27be53f341efe73b074bc1ba45e57fa42a06ef92bc18e885b962a040281a362c2a4f6bf06806fc81c2f06e07a981aac074cd7e0193663146b0a87418041c6e6fe201e6806ead2ed7e17cc193772472a5fb18506e85ff5bac1bbd6bb3e7 0x419dff818bc2e1074fc1d39a76d93b069f6e1a8127c5b656e0ed740805fe03619520172c87db32a04bd2a1b64ec1528748630a0400b70b2078e02c02b81c7c2b9068e81ac1c2c062d01c32060881a362b100dcb6305d74cb32a041fb41a9d364ec1a7d954a04af41f3807cd81f2c6240ea7218041f215fb072969f2d9681075f41d7f064c818267601f5002ac7f428c2c01e310aa07e071d418ad2aa070941a2f61fbd92b27fb068cc1c2d071e4d2c1937301eed077c81cb6077981da6287bc1e992a0ca8176b0eda548041d24075ca976cca810c2075ec1ca0065814bd4f000a56331000a4064b0019509412b06a66a900289be9b894eb2b6e1a81001a6a0a107a0a7078a07d07c82801c6c06290a841bfc06898f403b69ca01a7cb32a041cab0eda75804192b077992c81eada8db32a05f881a2607080fca8db3b04e955b41c75064821b90b041d6f52800d8631040194c0c10ca865807b5be4ec11e406d908880215094165db82a048901d75001e419c1e81b41cc79479c1bef067e41c3f00f983507b6be62c1061d53981c31071841da6073a019e563d008742504cc7db32a053f4036a0cc1070c003b69d010ec721805d2a18a81ed8f93b041cb3070ba1b6cca8176db32a051a31fb61a81001801b41b06e81c26070d01c36504075ed8ca9d364ac1da8e93b04690006a061741806d41c33)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1003f03cc1a7f071e41ce357e0e0073be19764ec1077a400ed0fa0e80f10e70f00e92670f3072a41de2073fb1db652c1078bc2d41d2b065801e31069a8182116c069f01c76073801ce21b6a18c2410086303055e432a19201dca8309041ce86ba0778c1d675a62fe0b93ee568003883841db806985ec1ca000e60f30ec072e01cba072f1d0788c1de707594c073a0b0c1d3766c5ec66477b067eb6e3e4ec1063fc7003943903c42fc3a83a01d23064e01e29073a0186e073981cb8072e81cbc00ca87605ed729f64ec17ab076ec1d7d075bd529cca81076c81967064cdba81bb5075985d1dc418f9773a5b832a05dc5bb000e30e50ba0b907ddc1b7b00a7640041d6107ebc1cfd064c81e23073801cef074f41d2f0ca74080598c1db2068ec4f57e1fc8bcd5ecf8cea94f4196b0ae7d37a66fe002f43a42dc1a6c071981cb4076dc1d71072f1eb8be0bdc00bc0b50bb0e8079a41a6b071941cad070072cd6c01c3d0639418270699dd36cca81566081db5072e8890197867f003842e43982fc1c3b069941cab0638d72f006e06094ba0183107dc41b75077f0806eb419676e10db865804bc1b85af0aa025be158d800b70bd06c0608c1f30064f6e1be4ec156eedfb87a041b7f2a3002e4182c076b41da7ca7db6b049fc1cf42a1064cc1a31077f000ba0bf0b20b80ac0b622c070d01a3e401ca4 0x10a0ec0083001eac07aa98bc012812d1200fe0fb12507ab84904981cf20b532f6c1cbc077e49a76c94b05fc41e62075801d21065fc1ca1064a41877061ac1aab3260775ab2ee141da02f1101cff077e9eec3069e41e3c27000a75460419ac07b004843f41eab0f812a1251230f7081cfd077e01cef32c601cb9077d867ef073fc1c7f0b2061a56a432ef077a0d901a81975060c81aa9061d419275b35792700f00713360619989800fd0f61290fc07aa83dd7072e01df515fb81cfe071f81cee0b1061a16a29f2e1a812ed077c818a300cba70041aaa072901cf25ef07e809929ee552816be078d81a73004803e04949c89c03cd306aa01ca2073a82b4c9c1cee074ac7071e81922061c0186406a9028c207eb01df307d901cf8077ec19b84285b42642ea7e1077a400f70f20f10fd271073b432e9077a1f81cc01be1079981a7326b3ee330a8db65a04026f26d07eb41bb1078e01de47aa36e1a812c1be8a83b90b041d41c81d76003c83fc3e83d83b41d25341cae0739839c1ce8074c41966078dc5c820b7061b83981d715de9dab59c01cb01fa003e43f83b43d43d03b09ac3ac3dcc072b41d30065941e36069bc1826077981d22181e34073950913e41d240e6077a0186f0738cd62c0ba141ffd078b19bc2dc8cc307789ee88e1ecc8dc036e9c01541a246a4064a8ef4197e527736633635) (cond (Nat.blt j 31) 0x1001fea0799c1ee5090983074b01af0001a85994063061545941ac1917078810060f4e98283a0a0a41864079981a2b068a428d7981dea060f0e9c1c7906dac192106bc41dbe2a4073a4a94acc016c07dd45953741a85dcb881941dff3c183c3a5079941fe807b8c2e594e012e56fe0a0e01e70077f108dccc1d29281dbc075eb13614e81c4db53a076ffa5681072c866a107cbc1928ed852190402ea14c1a7b853a05d2a14a8107784006013c74591a2dc341db4077d86060cc283007ffc183a12a141e49ec3f5fcc183227a01f13b24c2ba07bb9629b3a5078ec1fbe07ae4ed418fa3fa074801df514183237b0a0bc1ffe060e41df30f6063e018ac229f6d4e8174cb53a04dcc1dbb0fa679862b91b040401eea07ee81eb5078dc1db1074f81f7c072f81b3ca4b953a04eb0ec2932d4e81063c80372d4c1003072d000cabc4f57ac0081fad01013012f3c1fae07ab01e26078901bc1aaf0a08018bb076a81d3715be98a81a3d070fc1b35062d49fc3078c01ab93aac6db53a0418ec004e44b84d9012d48e137341b41da807dcc1a69066841fac06ac418680788818b906ab5be21d6e4ac16e32a50788c3aa1d201062c41d33070ec1d640a089fb41863a4c652a042b594ae46c10070a09001c282500712c2a46fd0060a0bc0181c300050a0bc01c1ea300607a900141ea700407aa000c1ea9002 (cond (Nat.blt j 32) 0x1072b5e8418fb06cc72b6e0e81006d06c86c460610aa1a80ac1a71b31c90770a8201fa0079b01bed068c41df800dca64041a62077e41a3a072811e52bb1db64ac14b106ca48ac18a406380f8518c1c2f078a832988201063d859a18ae42c10f20041b40738800c1cb1002074a0017f1a807b1ac06f1a90a01b207107e0a41a5077e01db60769ca620061881ae70ff072961d364ec1077b4ba81834068e06141c78068e84d01df1ca8d93b05cfddd41cef060d52c988d5b431d5020106d809832910b050e41d61001ec6901d4699507688506b890b41db1078a5f996a1cd00501e868c6981da1101ae142c076e8183b0fca6580403f29901068cc183800680e177075f821ed060b019f2067b91cc1e752b5061b8186d005d85fc1901e06841ec6a019c1e81d01d7d077b86061b42e81e74078a02ec1bf1068841c6f22e2310739c182d060b088818b1546210a072bfb5e81072f75dba4ec1c4d762a04006d07317117817c179281d41801bc1d8684b0b9077e5ca81df5075e01da7077a41de70619dbf29dae4ac107bb81e6a1f5061b818a43ab72547b726101cb7ed86219057d01c68072b01cba0f97ba27243f22a6b9fe9310905ad8017607078717806f07206b185fdc076c419e61a6075d8182107794ab03f218a010608c9d10d9181fbf2bfa5a8143e0022e717562400368c84008283e 0x400c20fc5ceec00cdd01d8ee000c2b53c80083d4a3b50021fd201dc00c20f4177003079e800c1c01b780040bf0aa2501770040ea1dd32e0e810030789400c1e6e0032450f600310772a00207df19e800c1a419390030a11f26aa0020a0071dc0142d01868004079c800c1e7500207ce800ba0e11ea0e31e11ec07a0b2062072e81a7440b10187047306ca01e6500ca740041e624e72653fb7a04eb00b8633052c41c2401f0bd1e3072dc1e380a08c312c06ffc192fa4b832a041d3a0079c2f83806edb0bb1e50ad078d8282106bdc1a2f069bc30a2a81b3f062e818f60a587cb65a044077dc186f002d4795b1e41e30ab0b90be641e3407ffc1af506ffc1a6d07dc41df2a74c93b04fccfd834e0068f01e25077d41a60061b46a4c862a0419028401e2602d82ec600ca761040329d98107abc1ff8070b81a60064999c89b41ca4078bc29d50201a4c762a05f073f000a11bc1be0b31ba1bb3314c6f510b2069b41e245e0068ec1e22072ac59cc079e95101eac070ac1a3d16d0648c9a83b6992010789e9b6e0e8173b06cdc1e347a7006e46e01f86ec2bd0381a6a078841e7700ba635041b330729c58c032a19c107ed41a36077f47400329d9c1141e2e62e00ca74205d328ca81))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 2 3 6 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 1 2 4 <;> cases h 2 3 6 <;> decide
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
