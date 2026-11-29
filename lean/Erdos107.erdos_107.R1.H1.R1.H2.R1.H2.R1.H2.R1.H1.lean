import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# The left negative five-chain case

We assume a packet table on sixteen labels with `h 6 7 8 = h 7 8 9 = true` whose
first five labels form a negative chain, and that the table has no cup-cap witness.
These assumptions give a set of clauses over the variables `turn a b c` (the value
`h a b c`):
* the packet stripes,
* no positive five-chain,
* no negative six-chain,
* no (4,4) witness,
* no (3,5) witness,
* the five fixed values.

Every clause is named by a 28-bit code (a tag and up to six labels). It is rebuilt
by `premise`, and `premise_sat` proves it once for all codes. The empty clause then
follows by linear resolution. Each certificate row names an initial clause, the
clauses it is resolved with, and the clause that results. The kernel checks every
row by evaluation.

The resolution core (`literalOrder` through `advance`) follows the hinted checker
in the sibling proofs of `R2.H1.R1.*` in this repository.
-/

namespace CupCapCert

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
  [[(1656,true)],[(1929,true)],[(18,false)],[(291,false)],[(564,false)]]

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

/-! Resolution core. -/

abbrev Mask := Clause

def literalOrder (a b : Lit) : Bool :=
  if a.1 = b.1 then !a.2 || b.2 else a.1 < b.1

def insertLit (l : Lit) : Clause → Clause
  | [] => [l]
  | r :: rs =>
    if l = r then r :: rs
    else if literalOrder l r then l :: r :: rs else r :: insertLit l rs

theorem mem_insertLit (x l : Lit) (ls : Clause) :
    x ∈ insertLit l ls ↔ x = l ∨ x ∈ ls := by
  induction ls with
  | nil => simp [insertLit]
  | cons r rs ih =>
    by_cases he : l = r
    · subst r
      simp [insertLit]
    · by_cases ho : literalOrder l r = true
      · simp [insertLit, he, ho]
      · simp [insertLit, he, ho, ih, or_left_comm]

def join (a b : Clause) : Clause := a.foldr insertLit b

theorem mem_join (x : Lit) (a b : Clause) : x ∈ join a b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp [join]
  | cons y ys ih =>
    change x ∈ insertLit y (join ys b) ↔ _
    simp [mem_insertLit, ih, or_assoc]

def mask (clause : Clause) : Mask := join clause []

def tautology : Mask := [(0,false),(0,true)]

theorem tautology_sat (v : Nat → Bool) : Sat v tautology := by
  refine ⟨(0,v 0), ?_, rfl⟩
  cases hv : v 0 <;> simp [tautology]

theorem mask_sound (v) (clause : Clause) : Sat v clause → Sat v (mask clause) := by
  rintro ⟨l, hl, hv⟩
  exact ⟨l, (mem_join _ _ _).mpr (Or.inl hl), hv⟩

def resolve (a b : Mask) : Mask :=
  match a.find? (fun l => b.contains (flip l)) with
  | none => a
  | some p => join (a.filter (· != p)) (b.filter (· != flip p))

theorem resolve_sound {v a b} (ha : Sat v a) (hb : Sat v b) :
    Sat v (resolve a b) := by
  unfold resolve
  split
  · exact ha
  next pivot _ =>
    have drop {clause : Clause} (h : Sat v clause) (p : Lit) (hn : ¬Holds v p) :
        Sat v (clause.filter (· != p)) := by
      obtain ⟨l, hm, hv⟩ := h
      refine ⟨l, List.mem_filter.mpr ⟨hm, ?_⟩, hv⟩
      exact bne_iff_ne.mpr (fun he => hn (he ▸ hv))
    have kept : Sat v (List.filter (· != pivot) a) ∨ Sat v (List.filter (· != flip pivot) b) := by
      by_cases h : Holds v pivot
      · right
        apply drop hb
        rcases pivot with ⟨i, t⟩
        cases t <;> simp_all [Holds, flip]
      · exact Or.inl (drop ha _ h)
    rcases kept with ⟨l, hl, hv⟩ | ⟨l, hl, hv⟩
    · exact ⟨l, (mem_join _ _ _).mpr (Or.inl hl), hv⟩
    · exact ⟨l, (mem_join _ _ _).mpr (Or.inr hl), hv⟩

def unpackLits : Nat → Nat → Mask
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then [] else
      let literal := code % 16384
      (literal / 2 - 1, literal % 2 == 1) :: unpackLits fuel (code / 16384)

def unpack (code : Nat) : Mask := unpackLits 64 code

def lookup (premise : Nat → Mask) (saved : Nat → Nat) (base i j : Nat) : Mask :=
  if j < base then premise j
  else if j - base < i then unpack (saved (j - base))
  else tautology

theorem lookup_sat {v premise saved base i}
    (hp : ∀ j, Sat v (premise j)) (prev : ∀ j < i, Sat v (unpack (saved j))) (j : Nat) :
    Sat v (lookup premise saved base i j) := by
  unfold lookup
  split
  · exact hp _
  · split
    · exact prev _ (by assumption)
    · exact tautology_sat _

def unpackRef (code : Nat) : Nat × Nat :=
  let low := code % 4096
  if low = 0 then (4094 + (code / 4096) % 4096, code / 16777216)
  else (low - 1, code / 4096)

def chain (read : Nat → Mask) : Nat → Nat → Mask → Mask
  | 0, _, a => a
  | n+1, code, a =>
    if code = 0 then a
    else
      let (i, rest) := unpackRef code
      chain read n rest (resolve a (read i))

theorem chain_sat {v read} (hr : ∀ i, Sat v (read i)) (fuel code : Nat)
    {a} (ha : Sat v a) : Sat v (chain read fuel code a) := by
  induction fuel generalizing code a with
  | zero => exact ha
  | succ n ih =>
    simp only [chain]
    split
    · exact ha
    · exact ih _ (resolve_sound ha (hr _))

def deriveRow (read : Nat → Mask) (code : Nat) : Mask :=
  let (i, rest) := unpackRef code
  chain read 1024 rest (read i)

theorem derive_sat {v read} (hr : ∀ i, Sat v (read i)) (code : Nat) :
    Sat v (deriveRow read code) := chain_sat hr _ _ (hr _)

theorem advance {v premise saved base i}
    (hp : ∀ j, Sat v (premise j))
    (prev : ∀ j < i, Sat v (unpack (saved j)))
    (row : Nat) (ok : decide (deriveRow (lookup premise saved base i) row = unpack (saved i)) = true) :
    ∀ j < i + 1, Sat v (unpack (saved j)) := by
  intro j hj
  by_cases h : j < i
  · exact prev j h
  have e : j = i := by omega
  subst j
  have hr := derive_sat (lookup_sat hp prev (base := base)) row
  rwa [of_decide_eq_true ok] at hr

end CupCapCert

namespace CupCapCert
def inputCode (i : Nat) : Nat :=
  let j := i / 48
  let block := (if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0x986218000d9870000b9870000d9860000c9860000b9860000a9860000c9764000c9760000b9764000a9764000a9760000d8764000d8760000c8762000c8760000b8764000b8762000b8760000a8764000a8762000a8760000987640000000f00098762000987560009875200093213000732130007321100053213000432130000001f0009870600054301000b4201000842050008420100074201000432050000004f000432030007210300042101000321050000002f0000003f00032103 else (if j < 2 then 0x64321090543210900ed976800fc976800ec976800dc976800fb976800eb976800db976800cb976800ea976800da976800ca976800ba976800fe876800fd876800ed876800fc876800ec876800dc876800eb876800db876800cb876800ea876800da876800ca876800ba876800e9876800d9876800c9876800b9876800a9876800987658009876480098763800987538009865380098743800986438009876280098752800986528009873280098632800987618009875180098731800987218 else 0xed421090fc421090eb421090db421090cb421090d8421090c842109087421090c5421090eb321090db321090da321090ca321090ba321090d9321090c9321090b9321090a9321090f8321090e8321090d8321090c8321090b8321090a8321090d7321090c7321090b7321090a7321090973210908732109076321090d5321090c5321090b5321090a532109095321090853210907532109065321090f4321090e4321090d4321090c4321090b4321090a432109094321090843210907432109)) else (if j < 4 then 0xc7654090b7654090a7654090fed41090ed841090dc841090f8741090d8741090c8741090b8741090a8741090dc541090da541090ca541090ba541090e8541090d8541090c8541090b8541090a854109087541090cb931090ed731090eb731090db731090da731090ca731090d8731090c8731090b8731090a8731090b8531090dc921090db921090db721090b9721090f8721090d8721090c8721090a8721090ca621090c9621090d8621090a7621090d8521090a7521090875210907652109 else (if j < 5 then 0xdcb87490fda87490dca87490eba87490dba87490dc985490db985490cb985490ba985490fed86390edb86390fed98090edc98090edb98090ecb98090dcb98090eda98090eca98090dca98090eba98090dba98090cba98090dc985090db985090cb985090ca985090ba985090dc984090db984090cb984090ca984090ba984090fe874090fd874090ed874090fc874090ec874090dc874090fb874090eb874090db874090cb874090fa874090ea874090da874090ca874090ba874090a985409 else 0x321850b0731840b0531840b0721840b0621840b0321840b0218540a0621750b0321750b0654740b0621740b0521740b0321740b0621730b0327540a0217540a0217530a0216540a0321540b0fedc9890fedb9890fecb9890edcb9890feda9890edca9890edba9890dcba9890edc98590edb98590dcb98590eda98590dca98590eba98590dba98590cba98590edc98490edb98490ecb98490dcb98490eda98490dca98490eba98490dba98490cba98490fec87490fdc87490edc87490edb8749))) else (if j < 9 then (if j < 7 then 0x329541a0328541a0627541a0327541a0627531a0874cb0b0874ca0b0631c80b0721c80b0421c80b0321c80b0874c50b0874c40b0721c40b0321c40b0984ba0b0874ba0b0931b80b0731b80b0321b80b0874b50b0874b40b0531b40b0721b40b0321b40b098b540a0931a80b0731a80b0921a80b0521a80b0321a80b0874a50b0874a40b0921a40b0721a40b0521a40b0321a40b021a840a021a530a0541980b0731980b0631980b0621980b0321980b0321940b0219840a0219730a0219530a else (if j < 8 then 0x75b843a065b843a0a9b743a0a6b743a096b743a086b743a065b743a0a9b543a0a7b543a097b543a087b543a0a6b543a096b543a086b543a076b543a0985a43b0975a43b0875a43b0965a43b0865a43b0765a43b097a843a096a843a076a843a075a843a065a843a096a743a065a743a097a543a087a543a096a543a086a543a076a543a0659873a0759843a0659843a076c532a0a98b42b0a6b742a076ba32a076b532a076a932a098a832a076a532a0659872a0659742a032a541a0329741a else 0xb6c843a0a6c843a096c843a0a5c843a095c843a075c843a0a9c743a096c743a0bac543a0b9c543a0a9c543a0b8c543a0a7c543a097c543a087c543a0a6c543a086c543a0a97b43b0a87b43b0a96b43b0a86b43b0a95b43b0a85b43b0a75b43b0975b43b0875b43b0a65b43b0965b43b0865b43b0765b43b086ba73a086ba53a076ba53a097ba43a087ba43a096ba43a086ba43a076ba43a085ba43a065ba43a0a9b843a0a7b843a097b843a0a6b843a096b843a076b843a0a5b843a095b843a)) else (if j < 10 then 0xba7c43b0b97c43b0a97c43b0b87c43b0a87c43b0ba6c43b0b96c43b0a96c43b0b86c43b0a86c43b0a76c43b0ba5c43b0b95c43b0a95c43b0b85c43b0b75c43b0a75c43b0975c43b0875c43b0b65c43b0a65c43b0965c43b0865c43b0765c43b086cb73a076cb73a086ca73a0a9cb43a0a7cb43a097cb43a087cb43a0a6cb43a096cb43a086cb43a0b9ca43a0b7ca43a097ca43a087ca43a0b6ca43a096ca43a086ca43a065ca43a0bac843a0b9c843a0a9c843a0b7c843a0a7c843a097c843a else (if j < 11 then 0x86db53a0a9dc43a0b7dc43a0a7dc43a097dc43a087dc43a0a6dc43a096dc43a0a9db43a0a7db43a097db43a087db43a0a6db43a096db43a086db43a0c9da43a0b9da43a0b7da43a097da43a087da43a0b6da43a096da43a086da43a0b5da43a085da43a0cbd843a0bad843a0c9d843a0b9d843a0a9d843a0c7d843a0b7d843a0a7d843a0b6d843a0a6d843a096d843a0b5d843a086d743a0bad543a0b9d543a0a9d543a0a7d543a097d543a087d543a0ba9c43b0ba8c43b0b98c43b0a98c43b else 0x765e43b086ed73a0cbad43b0cb9d43b0ca9d43b0ba9d43b0cb8d43b0ca8d43b0ba8d43b0c98d43b0b98d43b0cb7d43b0ca7d43b0ba7d43b0c97d43b0b97d43b0a97d43b0c87d43b0b87d43b0a87d43b0cb6d43b0ca6d43b0ba6d43b0c96d43b0b96d43b0a96d43b0c86d43b0b86d43b0a86d43b0c76d43b0a76d43b0cb5d43b0ca5d43b0ba5d43b0b95d43b0a95d43b0c85d43b0a75d43b0875d43b0c65d43b0b65d43b0a65d43b0865d43b0765d43b086dc73a086db73a086da73a086dc53a)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0xd85f43b0875f43b0dcbe43b0dcae43b0dbae43b0cbae43b0db9e43b0da9e43b0ca9e43b0ba9e43b0dc8e43b0db8e43b0cb8e43b0da8e43b0d98e43b0dc7e43b0db7e43b0cb7e43b0da7e43b0ca7e43b0ba7e43b0d97e43b0c97e43b0b97e43b0d87e43b0c87e43b0b87e43b0a87e43b0dc6e43b0db6e43b0da6e43b0ca6e43b0ba6e43b0b96e43b0d86e43b0b86e43b0a86e43b0b76e43b0dc5e43b0db5e43b0cb5e43b0da5e43b0ca5e43b0ba5e43b0d85e43b0a85e43b0b75e43b0875e43b else (if j < 14 then 0xa86d54b0a98cb4b0b98ca4b0985b84b0edcf43b0edbf43b0ecbf43b0dcbf43b0edaf43b0ecaf43b0dcaf43b0ebaf43b0dbaf43b0cbaf43b0ed8f43b0ec8f43b0ed7f43b0ec7f43b0dc7f43b0eb7f43b0db7f43b0cb7f43b0ea7f43b0da7f43b0ca7f43b0ba7f43b0e87f43b0d87f43b0c87f43b0b87f43b0a87f43b0ed6f43b0ca6f43b0ba6f43b0d86f43b0c86f43b0b86f43b0ed5f43b0ec5f43b0dc5f43b0eb5f43b0db5f43b0cb5f43b0ea5f43b0da5f43b0ca5f43b0ba5f43b0e85f43b else 0xa9edc8a0c9edb8a0a9edb8a0d9ecb8a0a9ecb8a0c9eda8a0b9eda8a0d9eca8a0b9eca8a0d9eba8a0ca9dc8b0ba9dc8b0ca9db8b0cb9da8b0a9dcb8a0b9dca8a0c9dba8a0dce876a0dbe876a0dae876a0cae876a0cbd876a0cad876a0bad876a0c9d876a0b9d876a0a9d876a0bac876a0b9c876a0a9c876a0a9b876a0c98ed5b0a98ed5b098eda5a0b98dc5b0a98dc5b0c98db5b0a98db5b0c98da5b098dca5a098dba5a0a98cb5b0b98ca5b0c98db4b0b98da4b0c87da4b0c87d54b0a87d54b)) else (if j < 16 then 0xdcba5490b9da76a0b96da5b0eda540900ba532800965438009653280cbd873a00fcb62800fcb96800fcba680b6d872a0cb9d87b0a87d42b00b973280dcba84900fecb6800fecb9800fb93280dc9fe8b0db9fe8b0cb9fe8b0ec9fd8b0ed9fc8b0ed9fb8b0ec9fb8b0ed9fa8b0ec9fa8b0db9fa8b0c9fed8a0b9fed8a0a9fed8a0c9feb8a0a9feb8a0cb9ed8b0ca9ed8b0ba9ed8b0dc9ec8b0db9ec8b0da9ec8b0ba9ec8b0dc9eb8b0da9eb8b0ca9eb8b0dc9ea8b0db9ea8b0cb9ea8b0b9edc8a else (if j < 17 then 0xcbfed8a00c96328000da87300cba7680dcba8090dcba859000a984300a8543800ba96580659842a00b973180b6da75a00a853280b97d85b0b6d853a0fd8540900cb6328000dba810b6da83a000cba8400cb96580659832a00c9731800cb65280b6d875a0b6da53a009753280c97da5b00fedb8800fedb3800fedba800fedb9800fedb6800fed43800fcb32800fcb868000ed98500fed86800fed93800fa932800fcba980cbaed8b000ba87600ba7328000a87430eda7409000a873300feda88 else 0xca62180a6b932a00fdba6800b974380edba8490edba8090974a80b096b873a0edb7409096b732a000b863100fdb838000edb8500fedb78000cb86400fed7680cbfedaa00ba731800cba658065a732a062a731a00c96218096a732a00cba9680ba9d87b0098543800a973180dba85490cbfed9a0ba7d85b00a753280b6d975a000da8710dba84090b6d732a0cbad87b00cb621800cba628062a841a0b6d873a00cb8728000dba71000a76350b6da73a0cbda76a00feda7800fedcb800fedc98))) else (if j < 21 then (if j < 19 then 0xb9e853a0fe8540900b8532800c653280c6da75a0c97d85b000edba500da732800ba742800cba7380cbafe8b000a98030b9e873a0db9e87b00db93280cbfea8a0fea74090eb974090b9ea73a0edba749000dba8500feb8680fdba409000a7403086ba32a000d8745000ed841000edb87000eb84200fdb868000b874100fdb738096fdb5a00f963280edba40900fdba8800fdba9800fca9680cafeb8a00fdb5380edb5409000b873100fdb628000fdb8400fdb76800fdb968000b962200cb9328 else (if j < 20 then 0xca7428000a932200a974380ed97409000ba833000dcba1000cba8600ca63280dca8409000a732200cba32800a973280bae853a00098322096a832a0a6b832a00dba96800dba65800feba68000a965200ca932800ca7328000854030ca9d87b009853280c6d975a0ca7d85b00a75318096b832a0659732a00ca65280edba54900c6521800feb9680eda8409000a973700cba438000874030dcb84090edba5090c6d875a0b9ea53a0fea54090edba8590cb9da7b0dcb854900c9732800cb9318 else 0xa95b84b0ba975090dbae87b00ba75380754a80b0975a80b0008753700ba853800db8438000b85410008740500087501000db86200cb54380cbd875a00fec968000ba54100dba43800eba438000ba845000feba50a875409000a8755009754380c97ea5b000fdcb600feb838000da862000b8743000eda8500feda980a9db76a0a96db5b00feba98000eba85096a873a00feb4380a97b42b0c9d873a00fc9328000cb9850009732000feb93800fedca800fedc68000db96000fed9680eba7409)) else (if j < 23 then (if j < 22 then 0xfeb54090a6d873a0009753200ca9538000fdba50cb8eb5b0007531100c6531800087542096a853a00dba738096ba73a0e8754090ba75409000ca65600ca5438000a540300ca96580b8754090a9b873a0ca9db5b0edb840900ba9328000eb857000a96500654980b00c65438000cb656000dba6000feda68000edb83000feb850ca9d85b00a9543800a975380da7e85b00a754380754980b00fda9680cbda95a000dba84000ba8430009732200075403000754070fda74090cbda75a00087535 else 0x97da92a000b965100b6543800b954380654a80b0edca80900da953800dca9680ca954090007532100b65328000edc8700fed858000ec842000c87410edc54090b97dc5b0d8754090edc7409085dc73a096a875a0bafed8a00fba9680edca40900fb96580b9dc76a000edc85000dc862000b54030edcb40900dcba880cba540900dba768096dba5a0c97db5b0c9db76a0c96db5b000ca966000da8600cafed8a000fedb60ed854090a6d853a0a97db5b00fed838000db832000fedc4000fedc2) else (if j < 24 then 0xba8d87b0edca50900dc9658096c873a0b6da95a0a9754090a9c873a0ca975090ba9d85b000dcb92000cba9300dca7680b97c85b0edc97590fdca859000dcba200dc8438000dca640ba7c85b000a93260dc8540900dca65800087541000854070db7540900b9632800ba6328000edcb5000dcb62000a65340c8754090f8754090edc84090edc8509000dca6000b753280b6c975a0b6dc75a0dcae87b000dba910dc9e87b00fdc9680a9c853a0dcaf87b0b6ca75a0da9e87b00da9328000da976 else 0xdcbea8b0edcb809000b98030edcba89000ba8030edca54900d973280dc8ea5b0dceba8a0eba54090dcfea8a097dba5a00fdcb9800b85438000875460dc8eb5b00dba3280008750300a9621800dcb968000cb5430dcfeb8a00fdca9800dcba980edcb85900c85438000dc85500dc54380da8ec5b000eca850fec54090dafec8a00feca9800fda928000cba850dbfec8a00fecba8000cba920ecb54090a9b542a000dca860a54b40b0eca54090dbeca8a000ca5430edca85900ba8438000a8403))))) else (if j < 38 then (if j < 31 then (if j < 28 then (if j < 26 then 0xdc9628096cb75a00da63280a97c85b0a97d85b0dcbfe8b0cb854090a97b85b000b732200fdcba800a96328000b9326000b965200db6318000db976097db92a00a654380a6b875a0a6b975a00dca438000ca84100dcba6800dcb76800db7328000ba846000a8735000a98370007631100d963180db7ea5b096d875a009653180dbea76a000cb843000cba8100db93180edb97090654970b0b6c875a00fdcb68000dcba600db6328096ba75a000ba74600dcb65800b754380db7e85b0dcafe8b else (if j < 27 then 0xb865409000ca73700985218085ba32a00dcb85800da5418000da85600dca8680daecb8a0a96cb5b000fdc8400eb8438000b8403000dc856096dca5a0ecba4090fecb40900fec8580ba85409000ca850000dca55000cb873000dcb840edcba490dcaeb8b00ca84380feba409096cba5a000b8733000b97370da7eb5b0daeb76a00fdca680a6d875a000dca840754b80b000c98430dcbe85b0dcbe87b00cb732800cb7538000753130fdcb4090a9cb75a0954b80b0a6db95a00a65318000dca92 else 0xcba74090fdcba09000dcb7500cba8680865a73b00dc8658000c7635065b873a000a87410b6ca73a0dbec86a000c8755000edc81000dc8760cb97509000c753500a653280a6dc75a0edb8509000ba873096b875a0b9ca73a0cb97409000ecb87000a87450feca4090b96ca5b00db9438000b9841000ecb800dcbec8b000dba920da7ec5b0eb85409000c8735000c9837000765410a965409000c87430009765100db965800a963180dbaec8b0fec74090daec76a0eca7409000c873300dcb868)) else (if j < 29 then 0x96b853a000dba6200db95380b95c84b0db9e85b000a75300cba750900dba5380a6b873a0a75b80b000b8755096c875a0b6c873a0a6c875a0edcba090ba97409000841010edc81090ba9c87b0b92c81b00dba93800fdb9280fdba8090b97c84b000dba940a9d873a0974b80b00a974280edcb5090eda85090ca97409000edcb300fec868000fecb50feb7409000eba75000db871000dba7500dba8680009865600d8532800dcb7380ecb74090daec86a065a873a00eca6580a9dc76a085ba73a else (if j < 30 then 0xb6c832a00db6218096c832a00cb742800cb8438000dcb85000b7403000cb87700dcb75800fa965800fc9658000cb73300fecb880baec76a00feba88000db764000db975000feb840dcb7409000fdcb1000dc873000ba8410b6e873a00cb7438000eb87100feb6580654b80b000ca843000ba9600ba654090a6c873a0006540300cb6438000b640300fcb438000fec85065c873a00fec658000b9637000b76350c6eb73a0dceb76a00dc632800dcb438000cb841000dba64000975300b85c84b else 0x87525000dba86000b76550a7b932a0a9b932a000a73200db9eb7b0edb9749000e87350bac832a000a921200dba218000cb833065b932a000b975300a652180a6c975a0dc9f87b0a6dc95a095c832a000952120b9c832a000c98330009752200b9752800db921800db95280753840b000dcb810a6b732a065b732a00a96528000b763100db7528000edcb400965218065b832a00fcb7580edcb849000cb876000fcb840a9cb76a000dc871000edc84000eb735000ecb72085cb32a00da6218))) else (if j < 34 then (if j < 32 then 0x86ba72a0edafc8b00eda9680fcb540900db5328000f87350edbf87b000edca5000e8535000a8635096ca75a000dcba5000b863500feb7680feb840900075402000853220975b84b0fedcb890edcfb8b000b87350a6db75a00cb9438000b9630000b9403000c980300dca9380975c84b0a97cb4b00da97380a6d975a00dcb938000b9635000b9735000983200b94c80b0fedc80900fa63280b75c84b0a6f875a00dca628000973140fedc8490cb97549000dcb8600b962180009731600097210 else (if j < 33 then 0xedba98000d9631065dc32a00ed65180edfca8a00eda32800eda7680a7dc32a065a832a065a721a000da8310a71c40b0865a71b00eda8680feda74900eda65800edcba8096dc32a000c840300ed96580fedc7490fcb74090875dc4b000cb5410fedc549087dc53a000c5403000cb403086dc32a00ed86580ba9754900dcb7280a96b75b00d963280fedb549096dcb5a000cba41000cb84600edcb88000dcb820edfcb8a000edb840fcba4090fedba490fedc409000c7403000ca403087dc32a else 0xa865200ba8658000dcba7086a732a000dba870caed76a00da9658000dca9700ec965800ecba980ecbfd8b00ec86580cbad76b00ba832800ca83280ecafd8b00eba65800098652000dca8100eda838000ca876000a873100eb932800eb96580b9ca76a000b963100edcb980ecfda8a0cbeda8a00cb86580fedb409086db32a0feda409086da32a000c7322000dc73500edc768000a9635000a963300edc3280fedcb490fedca4900dc732800ba62180edbfc8b0a6dc32a00ed932800edb768)) else (if j < 36 then (if j < 35 then 0x762110873a40b0dcba409000ecba500ecb768000eca8400eca7680dcba7590dcb75490d865409000eda7500fe86580cba8409000dcb8700fc8658000873260a6b872a0fed74090009865400edb858000ba852085a732a0dba740900edb84800edb838000ba9850a96b42b0009621200ea92180fdb74090a9cb72a000dca8700edca98000fdc8700edba8800edba580bac865a00ca86580caedb8a0ecfdb8a00ea9658000dcb95000fdc80000d8733000da737000d8633000d9637000d8635 else 0x96eda5a00edc43800edb43800ecb43800eda43800ca943800da843800dc743800db743800da743800ba743800da543800ba543800e8543800d8543800b9742800eb632800ea632800e96328000ec985000dc985000db985000da985000ca985000b9853000a9853000b7651000a765100097656000d9843000b9843000d8743000c8745000b8745000b8645000d9837000d9833000b9837000a8631000d76350008653400076531000d9823000a982700098622000b76250009632200065326) else (if j < 37 then 0xebfda8a097d832a000972120edbfa8b0fedba890b9da32a000ba76000d962180fed8549072a840a0b6d832a0a7d832a0b7d832a00cb720800edb6580cb7d85b000ba652096da75a000cb96000edc96800ba7218000a9727087ba32a000dcba30cbad84b00cb9218097ba32a0659721a00c9721800ba651800cb6518065ba32a000752110fdba8490fed840900edb9680b9d832a0853a40b000ba9620dcba749000b862200ecb6280fda54090dcbed8b086a532a00ecb968096ba32a00e96218 else 0xdc96200d972180d97ea5b00edb86800edca8800eb92180ecbfa8b00ec93280edcfa8b000dca53000dca410b97ca5b000fedc5000cb9620cbedc9a000dca3300edcb680feda549096da32a000dba53097da32a000edcb700ca53280fdc854900dc92180c9ea52a000ecb850feca549087ca53a087ca32a096ca32a00b652180b9da83a00ec9218000b9626000b9624000fecb40ebfdc8a0fdca409086ca32a000eda84000dcb900c9d862a0dca5409000b932400edc8680b9da73a0b9ed73a)))) else (if j < 44 then (if j < 41 then (if j < 39 then 0x853b40b00a97218000cba6200096535000ba9660a6cb85a0ca6eb5b0c97eb5b0a6c832a0edcfe8b000eb870000edb93000ecb970edb8549000ca847000c8545000dcba40fedca89000da9620dbfca8a000db962000fdcb40b9ca86a000fedb10fca5409000ba40300edca78000fdcb5086cba5a00fdc868000dba4100eba768000cba430dba54090ba5dc4b000a8531087a532a0ba4c40b000fedb500fedc88000ba5450ebfec8a0b97ca3b000fedb4000edca10ecfea8a000ecb90097ca32a else (if j < 40 then 0xda9650fba7409000dc86600dc6528065b872a000edc940edfba8a000dca83000dcb41000cb8450edafb8b0ca9d76b000dca850dcaed8b0cadb76a000ecb84000fdb850c9da76a0fedca090dca74090cbda86a000edb750fedba09000db870000ecb94096d873a000dba97000dca950edcb7490a6cb75a000ea873000eb87700ca9318097ba85a000753220a7b832a00ca721800da72180edca7590edcb54900cb5328097c832a0a97cb5b0da6eb5b0975cb4b0eda75490edc854900c85328 else 0xedbfcab000ea96400ba6528000edca40fdc74090fca7409000fedc300edca68000ca74100da83280badc76a000cba950baedc8a000d8735000fda8500fda6580caed86a0cadb86a0a6db32a000a6531000ca960000a752200cba5280b6da32a0c9da86a00db8658000ba737000cba330b6ca32a0dbea86a0a6d832a000cba9600096531000cb964097a832a00edba68000975200fedb8490a9db32a0873b40b00ca92180feda84900ca95280edca8490b9ca32a000db876000eda86000db843)) else (if j < 42 then 0x6521000d7532800dca52800ecba680bac875a000753200edcf87b00dc75280754c80b086cb32a0a6cb32a000ca83100fba868096cb32a0dcbe76b0a9cb32a00da921800ba9528000965330529731a00dba528052a731a000ecba1000eca73000eba7700dca3280ecba849000ecb7300eb7328000cb8710ba9c76b0ba9d76b000edb730b74ca0b000cba87000ca804000a84010fedcb09000dcba00fedb749000dcb73096db32a0ecb840900cb95280ba8dc4b0873c40b0a9dc32a00ba9218 else (if j < 43 then 0xedba4086b532a000854000b6dc85a000c85330b96dc5b00085402000b8545000eda870a96dc5b000c8531000c5407000ca407096b842a0dbeca7a000db8410a97dc5b000754000a75b84b0fedc5090cba97590cba75490ba7dc5b00fba7680975a84b00fdc768000a75350dcaec8b000dca77000dca750b97ca4b000cb8700da974090a9dc73a00dca5380cba850900dcb3280cbe873a0a9cb73a000dc766000cb8030974c80b0975c80b000ecb750b74c80b00065316075dc42a000c7525 else 0xa97c32b0a95c83b0db975490edb9659000dba960a7c832a0edba759000a7212000a83220a9c832a00b953280539840a000cb97100feca68000a94030b7ca32a000eba860b7c832a00db721800dc7538000a97530fedc859000cb853096dc75a00c75328000ca541000a9627000edca3000feca50db8ea5b0b9da86a087c532a096b872a087b532a097b832a0a9b832a0dafed8a00dca728087dca5a0a53c40b0ed8fc4b000db8330a97dc3b0a9d832a0853c40b0b85dc4b0a87c42b0ba8dc5b))) else (if j < 47 then (if j < 45 then 0xedba600cba7580feda80900cb72180872a40b0b7da32a087db32a000973240dca97590a9b532a000fecb60dca7549000b75450dc975490c7dba5a096a532a0feda7590feda859000853050008540100da5328000dba330cb7da5b0cb8da5b0975ba4b0b87da5b0daedc8a0dcaeb5b0a6db85a087cba3a087cb32a00dc8618087cba5a0a53b40b086a531a0eda85490ba9c85b0ba7c95b0ba9d42b000a932000ba9628000ca9350a9c532a000ca631000dca62000dc96000a95328000c8322 else (if j < 46 then 0xbad832a000c732400eda938000c9723096db75a00da7528000edca6000b8407000c86060629530a000c62040c6da92a0ec975490dbafe8b000b5402087da32a000db755000b7202000ba4020cb5da4b000dba4300edc53800da85380feda509000dca510fed8509087da53a0fba5409087ba53a0eda87590fc85409000b5401000b75030edafe8b097a853a0b9c853a00da75380b7d853a00ca75280ed9f87b00ed96280008753300cb96280c6da95a000da8370cb9e87b0edaf87b000dca73 else 0xdb875490ca7db5b000ba862000ba856000dba830ca7ed5b0dcb975900ed5328000da5370cb8ed5b097cba5a0dca8509087d532a0da97509000edb55000a932400eca9680a9d532a0ca8ed5b0fed8209000a73240dca75090fed85290fed853900085320000da833000da97100eda92800cba728097db85a0ca8db5b000d8537000db5330dcb54090fedb85900098212000ed8550fed5409000dc8330b6ca95a00cba92800eda218000da926096a842a000d96240c7d832a00a9752800cba218)) else (if j < 49 then (if j < 48 then 0xea8530cad853a0a7d853a00eca328000975340a9b853a0bad853a0fedb80900db75380c97d53b097b853a00fca5380b9ca53a0cafdb8a097ca53a0da8540900eda5380cbaed5b00eb9628087db53a000da9350a97d53b0b97ed5b0a96d53b0ba7ed5b00eba3280cbad53b0b87d53b0fdb5409000dc97700ed853800fec7680c7ed53a0db854090a9b852a0b9c732a00eda82800eca928000ca92200fec9280c97ed5b000da9770da97549000da531087dba5a000d87550dca8549000d8531 else 0xa8752000ba3220b9d873a00ecb328000db87300ecba88096eb85a0dba974900cb8328000dba730b6ed85a096ed85a0b97da4b000a7525075ba32a0c6da85a000feda400fea86800ca96280a97d42b000975030dca95090dca965900ca7318000da541000a750300098505000ba505000ba801000ca764000a97030ca8d54b000db5430a7b850a0754840b0754850b0a75d84b0a6b853a000a75240b75d84b0bad873a0ba5d84b00cba53800b96538096a753a0a95d84b00fed538000ed857) else (if j < 50 then 0xea93280a97ed5b000dcb970dcb7509000ecb86000b9322000edcb60cbd832a00ecb218000b92120dcb87590edfeb8a000dcb530a6edb5a0cb5d84b0cb8ed4b0cb9d85b0b97d41b000dcb930a6cb95a0cbedcaa0953b80b0a9db75a0db97209000feca400fea96800cb95380b95d84b0b9d853a0cb9e85b000edcb20fb85409000edc86097d853a000edb860fecb5490fecb8590fecb8090fecb849000ca9730c9d832a0ec9f87b000edca20cad875a0a9db73a000dcb3300edc858000fed85 else 0xeba928096edc5a0fdc5409000dc5410a6c753a0a6c853a0dc754090c8ed53a00eba968096c872a0ba8ed5b0baedc9a00eba6280629841a0a6c532a0a6c732a000dc531000dc843000eda90097db32a0db975090fec840900edc938000cb8620ba965490a9cb53a00ecb86800ea96280eafdc8a000b753000ecb53800ea6218))))))
  (block >>> (i % 48 * 32)) % 4294967296
def saved (i : Nat) : Nat :=
  let j := i / 32
  ((if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then [0x28,0x48,0x12c02a,0x944030,0x4a,0x2a,0x6a,0x244050,0x24c052,0x124c092,0x264058,0x23406c,0x4540f4,0x24a,0x11b424c,0x9c4250,0x11c4250,0x11d4254,0x2bd4af2,0x2c54af4,0xcf5,0xd15,0x3458cf7,0x3c58cf7,0x3c58d17,0x3460cf9,0x3c60cf9,0x3c60d19,0x3468cfb,0x3c68cfb,0x3470cfd,0x3c70d1d] else (if j < 2 then [0x34d8cf7,0x3cd8d37,0x3ce0d39,0x34e8cfb,0x3ce8d3b,0x34d8d17,0x34e0d19,0x34e8d1b,0x34f0d1d,0x3ce0f19,0x3cf0f1d,0x134824e,0x13c8250,0x1bc8270,0x2bc82b0,0x2d0,0x1b4846e,0x1bc8470,0x2b484ae,0x2bc84b0,0x4d0,0x234868e,0x23c8690,0x2b486ae,0x2bc86b0,0x6d0,0x8d0,0xad0,0x1136,0x1138,0x113a,0x113c] else [0x113e,0x4560f16,0x4568f16,0x4570f16,0x4578f16,0x45e8f18,0x45f0f18,0x45f8f18,0x4670f1a,0x4678f1a,0x4680f1a,0x46f8f1c,0x4700f1c,0x4780f1e,0x4d60f36,0x4d68f36,0x4d70f36,0x4d78f36,0x4de8f38,0x4df0f38,0x4df8f38,0x4e00f38,0x4e70f3a,0x4e78f3a,0x4e80f3a,0x4ef8f3c,0x68d,0x68f,0x8d2,0x691,0x8f2,0x693])) else (if j < 4 then [0x695,0x697,0x699,0x69b,0x69d,0x69f,0x6a1,0x1abc46d,0x1ac446d,0x1acc46d,0x1ad446d,0x1adc46d,0x1ae446d,0x1aec46d,0x1af446d,0x46f,0x6d2,0x1bcc471,0x1bd4471,0x1bdc471,0x1be4471,0x1bec471,0x1bf4471,0x1c5c473,0x1c64473,0x1c6c473,0x1c74473,0x1c7c473,0x1c84473,0x1cdc475,0x1ce4475,0x1cec475] else (if j < 5 then [0x1cf4475,0x1d64477,0x1d6c477,0x1d74477,0x1df4479,0x1dfc479,0x22ec48d,0x491,0x246c493,0x2474493,0x25ec499,0x25f4499,0x25fc499,0x268449b,0x26fc49d,0x12bc24d,0xaf312c424d,0xaf712c424d,0xb1d12cc24d,0x33dc24f,0xd1d134c24f,0xd3b135424f,0xd5b135c24f,0xf1713cc251,0xf1b13cc251,0xf1d13cc251,0xf2113cc251,0xf3913d4251,0xf7d13e4251,0x137d14e4255,0x139d14ec255,0xb191acc26d] else [0xf171bcc271,0xf191bcc271,0xf1b1bcc271,0xf1d1bcc271,0xf5b1bdc271,0xf5d1bdc271,0xf7d1be4271,0xf7f1be4271,0xfbf1bf4271,0x137b1ce4275,0xaf322c428d,0xb1722cc28d,0xb1922cc28d,0xb1b22cc28d,0xb1d22cc28d,0xb1f22cc28d,0xb5922dc28d,0xb5b22dc28d,0xb5d22dc28d,0xb9d22ec28d,0x3c5c291,0x3c64291,0x3c6c291,0x3c74291,0x3c84291,0x119d246c293,0x11bf2474293,0x1be126fc29d,0xcf722bc08d,0xcf922bc08d,0xcfb22bc08d,0xb1522cc08d]))) else (if j < 9 then (if j < 7 then [0x11593c5c091,0x115b3c5c091,0x115d3c5c091,0x115f3c5c091,0x11613c5c091,0x117b3c64091,0x117d3c64091,0x117f3c64091,0x11813c64091,0x119d3c6c091,0x119f3c6c091,0x11a13c6c091,0x11bf3c74091,0x11c13c74091,0x11e13c7c091,0x13592454093,0x135b2454093,0x137b2454093,0x137d2454093,0x139d2454093,0x13592c540b3,0x135b2c540b3,0x137b2c540b3,0x137d2c540b3,0x139d2c540b3,0x157b4d64115,0x157d4d64115,0x157f4d64115,0x159d4d6c115,0x159f4d6c115,0x15bf4d74115,0x179d4dec115] else (if j < 8 then [0x179f4dec115,0x17bf4df4115,0x19bf4e74115,0x1be14efc115,0x17bf45f4d19,0x1be146fcd1d,0x13592c548b3,0x137b2c548b3,0x137d2c548b3,0x139d2c548b3,0x157d4564f17,0x157f4564f17,0x159d456cf17,0x15c14574f17,0x179d45ecf19,0x17bf45f4f19,0x19bf4674f1b,0x19c14674f1b,0x19e1467cf1b,0x157b4d64915,0x157d4d64915,0x157f4d64915,0x159d4d6c915,0x15bf4d74915,0x179d4dec915,0x179f4dec915,0x17bf4df4915,0x19bf4e74915,0x157b4d64b15,0x157d4d64b15,0x157f4d64b15,0x159d4d6cb15] else [0x15bf4d74b15,0x179d4decb15,0x17bf4df4b15,0x19bf4e74b15,0x179d55ed359,0x17bf55f5359,0x19bf567535b,0x1be156fd35d,0x19bf5e7537b,0x19e15e7d37b,0x1be15efd37d,0x1be166fd39d,0x11b408c,0x8ae093c08c,0x6b0094406c,0x8b0094408c,0x8b011c408c,0x93c070,0x11c4090,0x4b10934090,0x93c090,0x8af024008d,0x11c40b0,0x93c0b0,0x8b2094c08c,0x11cc092,0x4d3093c092,0x4f30944092,0x6b309b4092,0x6f309c4092,0x11cc0b2,0x6b4095406c])) else (if j < 11 then (if j < 10 then [0x6f40954070,0x9140954092,0x11d4094,0x11d4114,0x4d5093c114,0x6d509bc114,0x6f509c4114,0x8b50a34114,0x6b6095c06c,0x916095c092,0x11dc096,0x4b70934096,0x4f70944096,0x5370954096,0xf170258091,0xf1702d8091,0x11dc116,0x4b70934116,0x5370954116,0x6f709c4116,0x73709d4116,0x8b8045408c,0x11e4098,0x4f90944098,0x6b909b4098,0xf190260091,0xf1902e0091,0x11e4118,0x6f909c4118,0x73909d4118,0xf190560091,0x9150560093] else [0x11ec09a,0x4fb094409a,0xf1b0268091,0xf1b02e8091,0x11ec11a,0x126c11a,0x4fb094411a,0x6db09bc11a,0xf1b0568091,0xf1b05e8091,0x6b009b024f,0x8b011c428c,0x8b00a3024f,0x8b211cc28c,0x8b411d428c,0x8f411d4290,0x8b611dc28c,0xad523d04af,0xad513c84af,0xcf71ad846c,0x7161454472,0xcf71cd8474,0xcf91ae046c,0xcf91d60476,0xd5923e04d7,0x13591454498,0xcfb1ae846c,0xad524506af,0xaf524506b1,0xad51bc86af,0x33dc8b6,0x345c8b6]) else (if j < 12 then [0xd3722d86d5,0xf1722d86f3,0xf3722d86f5,0xad723d86af,0xd3723d86d5,0xad724586af,0xaf724586b1,0x33dc916,0xd3724586d5,0xf3724586f5,0x33dc6af,0xd172b4c6af,0xd372b546af,0xf172bcc6b1,0xf372bd46b1,0x2c546b3,0x33e48b8,0x34648b8,0xd3922e06d5,0xd5922e06d7,0xf1922e06f3,0xf3922e06f5,0xf5922e06f7,0x135922e0737,0xad923e06af,0x34648f8,0xd3923e06d5,0xd5923e06d7,0x135923e0737,0xad924606af,0xaf924606b1,0xb3924606b5] else [0xb5924606b7,0x33e4918,0xd3924606d5,0xd5924606d7,0xf3924606f5,0xf5924606f7,0x13592460737,0xad925606af,0xb1925606b3,0x33e4958,0x3464958,0xd3925606d5,0xf1925606f3,0xf3925606f5,0xcf92d606b6,0xd192d606b6,0xf5834646f6,0x33e46af,0xd192b4c6af,0xd392b546af,0xd592b5c6af,0xf192bcc6b1,0xf392bd46b1,0xf592bdc6b1,0x11592c5c6b3,0x13592cdc6b5,0x4564d17,0x135934dc6d5,0x11593c5c6f3,0x13593cdc6f5,0x346c8ba,0xd5b22e86d7])))) else (if j < 20 then (if j < 16 then (if j < 14 then [0xf1b22e86f3,0xf3b22e86f5,0xf5b22e86f7,0x117b22e8719,0x135b22e8737,0x137b22e8739,0x157b22e8759,0xd3b23e86d5,0x135b23e8737,0xafb24686b1,0xb3b24686b5,0xb5b24686b7,0xd3b24686d5,0xd5b24686d7,0xd7b24686d9,0xf3b24686f5,0xf5b24686f7,0xf7b24686f9,0x135b2468737,0x137b2468739,0x157b2468759,0xadb25686af,0x346c95a,0xd3b25686d5,0xd7b25686d9,0xf1b25686f3,0xf3b25686f5,0xf7b25686f9,0x137b2568739,0x346c97a,0xd3b25e86d5,0xd5b25e86d7] else (if j < 15 then [0xf1b25e86f3,0xf3b25e86f5,0xf5b25e86f7,0x135b25e8737,0xf5a346c6f6,0xf7a33ec6f8,0xf7a346c6f8,0x33ec6af,0xd1b2b4c6af,0xd3b2b546af,0xd5b2b5c6af,0xd7b2b646af,0xf1b2bcc6b1,0xf3b2bd46b1,0xf5b2bdc6b1,0xf7b2be46b1,0x117b2c646b3,0x135b2cdc6b5,0x137b2ce46b5,0x157b2d646b7,0x3d6ccf7,0x456cd17,0x45ecd19,0x135b34dc6d5,0x137b34e46d5,0x157b35646d7,0x115b3c5c6f3,0x117b3c646f3,0x135b3cdc6f5,0x137b3ce46f5,0x157b3d646f7,0x4d6c715] else [0x4dec715,0x157b4564717,0x157b4d64737,0xf1d22f06f3,0xf3d22f06f5,0xf5d22f06f7,0x135d22f0737,0x137d22f0739,0x157d22f0759,0x34748fc,0xb7d24706b9,0xd3d24706d5,0xd5d24706d7,0xd7d24706d9,0xf5d24706f7,0xf7d24706f9,0xf9d24706fb,0x135d2470737,0x137d2470739,0x139d247073b,0x157d2470759,0x179d247077b,0xb1d25706b3,0xb7d25706b9,0x347495c,0xd3d25706d5,0xd7d25706d9,0xf1d25706f3,0xf3d25706f5,0xf7d25706f9,0x137d2570739,0x139d257073b])) else (if j < 18 then (if j < 17 then [0x347497c,0xd3d25f06d5,0xd5d25f06d7,0xf1d25f06f3,0xf3d25f06f5,0xf5d25f06f7,0x135d25f0737,0xd3d26706d5,0xd5d26706d7,0xf1d26706f3,0xf3d26706f5,0xf5d26706f7,0xf7d26706f9,0x135d2670737,0xd1d2df06b8,0xd1d2e706ba,0xf5c34746f6,0xf7c34746f8,0xf9c34746fa,0x33f46af,0xd1d2b4c6af,0xd5d2b5c6af,0xd7d2b646af,0xd9d2b6c6af,0xf1d2bcc6b1,0xf5d2bdc6b1,0x119d2c6c6b3,0x135d2cdc6b5,0x137d2ce46b5,0x157d2d646b7,0x159d2d6c6b7,0x179d2dec6b9] else [0x3d74cf7,0x3e74cfb,0x4574d17,0x45f4d19,0x4674d1b,0x135d34dc6d5,0x137d34e46d5,0x139d34ec6d5,0x157d35646d7,0x159d356c6d7,0x179d35ec6d9,0x115d3c5c6f3,0x117d3c646f3,0x119d3c6c6f3,0x135d3cdc6f5,0x137d3ce46f5,0x139d3cec6f5,0x157d3d646f7,0x159d3d6c6f7,0x179d3dec6f9,0x4df4715,0x4e74715,0x157d4564717,0x159d456c717,0x179d45ec719,0x157d4d64737,0x159d4d6c737,0x179d4dec739,0x179d55ec759,0xfbe347c6fc,0x33fc6af,0xf1f2bcc6b1]) else (if j < 19 then [0xf7f2be46b1,0x115f2c5c6b3,0x11bf2c746b3,0x157f2d646b7,0x159f2d6c6b7,0x15bf2d746b7,0x179f2dec6b9,0x17bf2df46b9,0x19bf2e746bb,0x3dfccf9,0x457cd17,0x45fcd19,0x46fcd1d,0x137f34e46d5,0x157f35646d7,0x159f356c6d7,0x15bf35746d7,0x17bf35f46d9,0x19bf36746db,0x115f3c5c6f3,0x117f3c646f3,0x119f3c6c6f3,0x11bf3c746f3,0x137f3ce46f5,0x139f3cec6f5,0x13bf3cf46f5,0x157f3d646f7,0x159f3d6c6f7,0x15bf3d746f7,0x179f3dec6f9,0x17bf3df46f9,0x19bf3e746fb] else [0x4efc715,0x15bf4574717,0x179f45ec719,0x17bf45f4719,0x19bf467471b,0x157f4d64737,0x159f4d6c737,0x15bf4d74737,0x17bf4df4739,0x179f55ec759,0x17bf55f4759,0x19bf567475b,0x19bf5e7477b,0xf212bcc6b1,0x11c12c746b3,0x11e12c7c6b3,0x15812d646b7,0x15a12d6c6b7,0x15c12d746b7,0x15e12d7c6b7,0x17a12dec6b9,0x17c12df46b9,0x17e12dfc6b9,0x19c12e746bb,0x19e12e7c6bb,0x1be12efc6bd,0x4604d19,0x4684d1b,0x4704d1d,0x158135646d7,0x15a1356c6d7,0x1be136fc6dd]))) else (if j < 23 then (if j < 21 then [0x11613c5c6f3,0x11813c646f3,0x11a13c6c6f3,0x11c13c746f3,0x11e13c7c6f3,0x15813d646f7,0x15a13d6c6f7,0x15c13d746f7,0x15e13d7c6f7,0x17a13dec6f9,0x17c13df46f9,0x17e13dfc6f9,0x19c13e746fb,0x19e13e7c6fb,0x1be13efc6fd,0x19e1467c71b,0x1be146fc71d,0x17a155ec759,0x17c155f4759,0x17e155fc759,0x19c1567475b,0x19e1567c75b,0x1be156fc75d,0x19c15e7477b,0x19e15e7c77b,0x1be15efc77d,0x1be166fc79d,0xb1524608b3,0x137b2568915,0x135b25e8915,0x115d345c8bc,0x115d3c5c8bc] else (if j < 22 then [0x119d3c6c8bc,0x119d3c6c95c,0x137d2570915,0x139d25f0915,0x137b2d68b15,0x135b2de8b15,0x157c2d60b15,0x159c2d68b15,0x139d2d70b15,0x135d2df0b15,0x139d2df0b15,0x135d2e70b15,0x137d2e70b15,0x15be2d70b15,0x135f2ef8b15,0x139f2ef8b15,0x13593c60d37,0x135b3c68d37,0x137b3c68d39,0x157b3c68d59,0x135d3c70d37,0x137d3c70d39,0x139d3c70d3b,0x157d3c70d59,0x159d3c70d5b,0x179d3c70d7b,0x159f3c78d5b,0x15bf3c78d5d,0x17bf3c78d7d,0x19bf3c78d9d,0x157c4e75158,0x159c4df515a] else [0x179c4d7517a,0x179d4ded15c,0x159d4d6d17c,0x157d4d6519c,0x159d4d6d19c,0x157e4efd158,0x159e4dfd15a,0x159e4efd15a,0x15be4dfd15c,0x15be4e7d15c,0x179e4d7d17a,0x179e4efd17a,0x17be4d7d17c,0x17be4e7d17c,0x19be4d7d19c,0x19be4dfd19c,0x179f4ded15e,0x17bf4df515e,0x19bf4e7515e,0x159f4d6d17e,0x15bf4d7517e,0x19bf4e7517e,0x157f4d6519e,0x15bf4d7519e,0x17bf4df519e,0x19bf4e7519e,0x157f4d651be,0x159f4d6d1be,0x179f4ded1be,0x17e04d8517e,0x17e04e8517e,0x1be04d851be])) else (if j < 25 then (if j < 24 then [0x1be04e051be,0x1be04e851be,0x17c14df5160,0x19e14e7d160,0x1be14efd160,0x19e14e7d180,0x1be14efd180,0x1be14efd1a0,0x19e14e7d1c0,0x17a14ded1e0,0x17c14df51e0,0x19c14e751e0,0x46fcf1d,0x6f819e05e7979d,0x5e8179d55f537d3c70d7d1dec49c,0xcf72b506ae,0x6f8179d55ed37d3c5cd391bcc6ae,0x6f80f173474471,0x1be05ef97a05e7d79d,0x56fd39d3cecb581ac046c,0x179d56fd39d4df517d4570f1c35f46f3,0x11c135f48b31b6446d,0x1be066f97a14df517d3d70f5835f46f3,0x6f819be5e8537d45f4f7d3d70d7d,0x6f817a145f4d7d1bc86d9,0x5e7557d3efcf5d3c70d7d35e86f30a48271,0x1be05e8579d55f537d46fd15935f4d7a34e86f611c0270,0x1be05e8557d3d746f7,0x1be066f97a155f537d45f4f5d35f4d7a,0x6f819be5ef979f,0x5f017bf5e746d8,0x17bf3df4f1834e8d39] else [0x5efd57d4564f38,0x5f017bf5e7559d4e74f1c,0x5efcf7d23e4719,0x5f017bf22e446d,0x17e05f0157c4d6917e1bcc6d5,0x17e05f017bf5e7559d4e749bf,0x17e05f0557d45f06f3,0x17e05f057bf55f517c,0x17a15e7537f45ecf1c3c5c8f71bd8091,0x17bf5e8579d55f537f45ecf1c23dc6f61bc8091,0x179d4d60f1c23d86d5,0x5efd7a15e7557d4dfd17b3c708f71bd8091,0x139d46fcf5c3cecd9d2c609161ab846c,0x17bf5e8579d55f557b4e7537f46fd17b4564f5c36747371ab8470,0x15e14dfc8b71ce446d,0x17bf5e8579d55f539d4dfd1bf45ecd9d1ab8091,0x5f817bf5e8579d55f539d46fd17b3674091,0x17bf5e7557d4decf1c,0x5efd7a15e7557d4e7537f46fd17b4574d9d2b5c470,0x17bf5e8579d55f539d4dfd1bf45ecd9d3568090,0x17e05f057bf5e8579d567557d4e74d9d,0x5e7517b34e8d39,0x5f8159d55f13bf46fcf5936747181c58714135c4d511c0092,0x159d46fcf5b3cf0d9d2c509141ab846c,0x17e05e8579d567557c4efd39d46fd17b3674090,0x6f819be5f817a155f11bf45ecd7c,0x5f8117a13d0475,0x5f8139d3c70f1911d0471,0x17e04e7535a4d6517a4564f1c,0x6f819be5f817bf5e851bf,0x17bf4d74d3733e446c,0x1be067019be5f817bf]) else (if j < 26 then [0x67817e15efd79d56fd39d3c70d3722e008d,0x6f817bf46f8d18,0x1be067817e15efd79d4e74d3722e008d,0x139d45f08b8,0x11582bcc8b311c408d,0x5efd57d4564f373c786b002c408d,0x17bf5e7539d4d691e145ecd362cdcaf311c408d,0x17bf5e755c14e7535a4564f1e3c70d3622e08b311c008d,0x5efd79d570539d4d68f1e3c70d3622e08b311c008d,0x17bf5e755bf4e7535c4d691e13c70d3622e008d,0x5efd79d56fd39d4d691e13c70d3622e008d,0x56fd3bf3cd8d9d2c78adb1bd8470045008d,0x6f819e05f857bf5e7559d4e74d9d22e008d,0x6f817bf5e7559d4e7535b3674b7e2df008d,0x179d56fcf1c3674af62b6c8b11cdc6d511c408d,0x17bf5e755bf4e7535a3d64f1c3674d5a22c4471045008d,0x17bf5e755bf4e7535a3c70d9d35688b322c4471045008d,0x5efd79d56fd39d4d68f1c3674d5a22cc471045008d,0x5efd79d56fd59d4e74f371bd46f3024c08d,0xf1c3c5cd9d22c46f31ab808d,0x17e15f057bf5e7d79d55f539d4de8f3b3cdcf1c3674b7e22c46f3024c08d,0x5f857c15efd79f5e755bf567539d4d68f1c3674b7e2c70470024c08d,0x3c70d9d2bc86ae,0x6f819be4564f1c11c408d,0x6f817bf46f86f8,0x6f819be11c408d,0x6f819be3c7008d,0x6f815be4d691be1b54091,0x6f817c14e7535a46f8d3a2564091,0x1be066f808d,0x6f817bf46f808d,0x13804df4f9c2b5008d] else [0x66fd37d3c5c95b1bcc091,0x1be03c7408d,0xf1c35f4af21ab8470,0x19bf56fd15b34d8ad82b5cad51ab808d,0x135c3d7473614d8470,0x56fd35d3c788b11ac008d,0x66fd5bf4df515b3c80f1e35ecd3a34d8b1a2b6491622c447011b408d,0x6f817be3c58ad522c4470024408d,0x66fd57d34d8ad41b5c093,0x6f817be4d6cf5b2bdc91a11c008d,0x66fd57d4df519c2bd491611c008d,0x66fd37b4d6119d456cd3a34d8af5246891611c008d,0x6f817be3c58470024408d,0x157d55ed3592c7028d,0x66fd57d55ed15b34d8b1c22c0471,0x19c166fd59d456cf2035ecad922c408d,0x1be05ef8f16024408d,0x3c70d7d2bc86ae,0x6f817be024408d,0x66fd37d45606f51bcc093,0x19bf55f537d46fcaf72bd48b311c008d,0x1be05ef808d,0x5efd57d2d6cb171bcc08d,0x19bf5670f1c3c5cb591bcc08d,0x19e055e935b2dec537123008d,0x6f8159c2e708b21bcc08d,0x66fd57e55e93582dfcb191bcc08d,0x66fd57a4d611592dfcb191bcc08d,0x159c3c64b7f2c548ba1bcc08d,0x1be056708b211c008d,0x6f808b211c008d,0x19bf5e7559d45ecd582c7091811c008d]))))) else (if j < 40 then (if j < 33 then (if j < 30 then (if j < 28 then [0x5efd79c567515b3df4f392c688b322c008d,0x17bf5e7159d4de915b4564f372bd891a23e06f302c408d,0x66fd7bf5e7159d467517b4564f7d22cc6d711c008d,0x19bf5efd59d4674f1c3c608b311c008d,0x5efd79c5670f16356091a24608b111c008d,0x17bf4df4f183564ad522c408d,0x137c3df473814e0470,0x5efd79c5670f1a3c60f1624688b111c008d,0x17bf5e7159c3c68f183c58b1a24688b311c008d,0x6f8179d567117b3d74f372c688b322c008d,0x6f8159c4e7135a3de8f1e2be097a1bd8470045808d,0x6f819c14674f1811c008d,0x1be04674f1811c008d,0x19c0567139c3c6891a,0x1be04d6d17e3cdcf1a3c64b1a246847409c008d,0x1be0567119d11c008d,0x6f8119d11c008d,0x19bf5674b9c256c08d,0x1be045f8b5a2b54470025c08d,0x15bf567935c467917a4574ad525ec8b9026408d,0x6f8117e2b548b711c008d,0x1be045f8ad511c008d,0x6f8117e11c008d,0x5efd17d3d6cf171bcc091,0x6f80ad411c008d,0x179c55f0f1b3c60ad522bc6ae09c008d,0x1be04d64ad711c008d,0x6f80f1611c008d,0x1be011c008d,0x5efd79c4678f183c5cad511c408d,0x6f8119e3c60d382b5408d,0xf1b2bcc8b311c408d] else (if j < 29 then [0x1be04678f182b5408d,0x17bf56fd358467917d33e89161abc091,0x6f8119e3c6008d,0x670579d46711583e706af11c4159,0x670519c45e91583e708f71acc6af11c4159,0x19bf4d7517a3e70d3b33e8099,0x19c166fd79d56fd19e4670f9c1abc4710564099,0x6f8119e2b5008d,0x6f8179c3c64471,0x6f8119e3c5c08d,0x6f8135c467808d,0x1be0467808d,0x19bf5efd5bf4d74f1c3568af22b5c91a1bc8091,0x66fd79d4d7117b2bc8ad52460091,0x19c15efd35c4d60f1a2bc8ad51ce06f211d0091,0x66fd7bf4d70f1a3c60d7a2bc8ad51bc8091,0x6f80af22b5408d,0xf192bcc8b311c408d,0x19bf5e7517b4564cf62bcc6b002c408d,0x17bf5e715bf4564f373c60af324688b11bc86b602c408d,0x6f8135c2bcc08d,0x17bf4dec8b322c0471,0x1be02b5408d,0x5efd79c3c68d382b5091a1bc8091,0x67051e03c58d5a1bc86af,0x1be05e7008d,0x66fd79d4674f171bd8091,0x66fcf7e367c6f8,0x67057e05e751e04674091,0x19c066fd7e0456cf1c3c68f1911d0471,0x19bf5f8179d4780f1c3c68d5934e4471,0x66fd79d467cf1f3c70ad411c408d] else [0x1be045f8f7e2b5808d,0x6f80f7e356408d,0x1be0356008d,0x6f8008d,0x6f817e05f04f1c3c60d592b506f21b64091,0x6f80f7f3c70d592b508f91bc8091,0x66fd7e04e7117e3c70d592b4897a1bcc093,0x1be05f80f1c3c64d5933e0ad41be46f30264093,0x6f819bf5f057bf45f4f7b3c70d5d2b506f91bcc093,0x1be03dfcf1c3564ad423e4091,0x19bf5e7559c45ecf7b3c70ad41bcc093,0x66fd7bf5e70f1a3c60d7b3564ad41bcc093,0x1be05efd19e3c70f182b509182458091,0x19bf5efd59c45ecf7b3c70f1a3c60d592b60ad41bcc093,0x17bf5e7157a3c68f182b5091a1bc8091,0x6f80f7f3c70d592b50091,0x66fd79d567117b3decf1a2b506f811c024e,0x66fd7bf567117b3decf1c3c68f183564ad82b506f811c024e,0x6f8119e3c70f183564d3933e86fb11c824e,0x6f817e045e8f9c3decd5933e86fb1be46f3,0x6f80f7f3c70f1b3564ad4,0x6f8117a3dfcf1c3564ad4,0x6f80f7f3de8f1c3564ad4,0x5efd19d3decaf82b507181be4090,0x1be03dfcf1c3564ad4,0x66fd7bf4ded19d2bd06b112c0472,0x67059bf5efd37b4674f1c3574d5b3564af41ac44ae11c8090,0x5efcaf82bd46b1,0x66fd7bf567137d467517b3decf383564af811b0090,0x19bf55f157b46749141d64536,0x1be066fd7bf55f137d4ded19d2be0090,0x6f819bf5efd57c4ded19d2be0090])) else (if j < 31 then [0x66fd7bf5e7137c4674d5b3564af811c8090,0x19bf5efd79c46747391b54093,0x19bf5efd79c567137c4674d591ce4472,0x66fd7bf5e7159c4df119d3564739,0x19bf5efd79c55f137c4674d59,0x19bf5e7519d35f0738,0x6f819bf5efd35d4674ad724686f21acc091,0x6f819bf5efd79d4d7519d2b5c6f41acc6b111cc091,0x1be166fd79d4674091,0x66fd7bf5e7535d4674ad711cc091,0x19bf5efd79d55e935d46746d511cc091,0x19bf5efd79d567119d1b54473,0x19bf5e755bf4e713584564f1e33d8b1e2b5491811c046c,0x6f819bf5efd35c4674ad511cc470,0x6f819bf5efd79c46746d511cc090,0x1be066fd7bf4d7519d11cc090,0x6f819bf5efd19d11cc090,0x19bf5efd19d11cc090,0x33e4ad4,0x5e84b7c2dec8b9,0x6f8535c4680f162bc8ad5,0x6f859bf3d60f1d346495b23ec6f3,0x1be15e7117a45606f3,0x1be15e711bf45e86f3,0x6f8579c45e86f3,0x1be15e7157a45e8ad5,0x55ed17a3d64091,0x1be15e7117a,0x6f859bf4d6517b2b50091,0x6f8579c55e8ad4,0x6f8557d3df4f5935708f712bc470,0x1be156f957d3d6cd5c3470cf61e706f312bc47a11d84720abc09a] else (if j < 32 then [0x1be14d60ad41e706d511e8090,0x6f853582b5079c1b54090,0x1be156fcd1d25744d3,0x1be15efcd1d25f44d3,0x66f95be55f519f467515c3c68cf62b486f31b544d311d8474,0x6f859be5e711be3c68ad62b5071611c824e,0x55ed1c046f8f1a3568d371c584af11c824e,0x179d56f959d55ed1c046f91a12b486f3134c47611c824e,0x159e55e91c045ecf1a3c60d37,0x179d56f957d47011be4684fbe2b486f3134c47611c824e,0x6f859be55f51a13474ad21bcc4d3,0x179d55e937b47011be3c68ad4,0x17be5e74d3934d8ad211c824e,0x6f851a13474ad21bcc4d3,0x6f859be5e7515d34dcd1d2b487191bcc4d3,0x1be166f979d4d6517c34dcd1d2b484d3,0x1be166f979d45f0f5934dcd1d2b484d3,0x6f859be5e7557a34e4d1d2b484d3,0x55e91c045ecf1e3c68f1834dc9181bc86af,0x159f55ed37a3474916,0x56f957b4de919f45ecf5d245c091,0x179d567537a467d17b3ef8f1a3c60d373474ad211c4091,0x3474ad42b4c6ae,0x179d567957b3c60d3734746f3,0x5e7559e55ecd3734746f3,0x179d55ecf1934746f3,0x248091,0x3c8091,0x458115,0x460115,0x468115,0x94024f] else [0x1ab84af,0x1b50475,0x33e44f8,0x13544d2,0x14d8517,0x1470515,0x1ac06af,0x2b486ae,0x33dc6f6,0x33e46f8,0x33ec6fa,0x33f46fc,0x1c5c6d6,0x1cd8717,0x1ce0719,0x1c68715,0x1ce871b,0x1c70715,0x1cf071d,0x22c88b1,0x3464918,0x245c8f6,0x3c5c8f6,0x3c5c916,0x24648f8,0x3c648f8,0x3c64918,0x3c6c8fa,0x3c6c91a,0x3c748fc,0x2458915,0x2460915]))) else (if j < 36 then (if j < 34 then [0x2468915,0x2470915,0x2bd4ad4,0x2bd4ad4,0x2bdcad6,0x2be4ad8,0x2b54ad2,0x2c58b15,0x2c60b15,0x4d65158,0x4d6d15a,0x4d7515c,0x4ded17a,0x4df517c,0x4e7519c,0x4e7d19e,0x4efd1be,0x34d86d4,0x34e06d4,0x34e86d4,0x34f06d4,0x34f86d4,0x35606d6,0x35686d6,0x35706d6,0x35786d6,0x35e86d8,0x35f06d8,0x35f86d8,0x36706da,0x3cd88f4,0x3ce08f4] else (if j < 35 then [0x2bd08b0,0x2bd88b0,0x2be08b0,0x2c508b2,0x2c588b2,0x2c608b2,0x2c708b2,0x2c788b2,0x2cd88b4,0x2ce08b4,0x2d608b6,0x2d708b6,0x2de88b8,0x3cd88f4,0x3d608f6,0x3d708f6,0x3df08f8,0x3e708fa,0x4560916,0x4568916,0x4570916,0x45e8918,0x45f0918,0x45f8918,0x4d68936,0x55e8958,0x55f0958,0x567095a,0x56f895c,0x5e7097a,0x5e7897a,0x5ef897c] else [0x66f899c,0x6f809be,0x19be5ef979f45ed15c34744d3,0x5ef979d45ecf1734747581bcc096,0x567d57b3c68d373474916,0x66f97be4de91a1467d17b4570d3f34748b71bcc4d3,0x5e7979d4de919f4570cf61bdc4d8,0x179d55ecd3934746f3,0xf172bcc6b30944096,0x1be155f51bf34e09592474539,0x17c15efd79d55f539d46fd17b4564f5c3cecd9d2b5c46c,0x179d55ed37a3c70d382564250,0x179d55ed37b3c70470,0x5e7557b3c70f162564250,0x6f8579d55f557b3c70f161d706d514dc250,0x6f8537c45809581bcc6d5,0x6f8579d55f557b3c70d3a1d7075814dc250,0x1be14df4f1734e08fd1ce4471,0x15be567517b4570d3a34e06f314e4472,0x6f855bf4df4539,0x567537b3d68d39345c8b7,0x56f937d4570d391bcc53b,0x56f937d4570d3b1bcc539,0x67857be567d59d4decf1b3c5cd381bcc4d3,0x159f4df4f1b3c5cd381bcc4d3,0x67819bf5ef959d4578f1a3c5cd3822dc71411c84700258070,0xf172b604ae11b0090,0x19be5e715bf55f539d4580f1a3c5c8b71c504d511c8096,0x19e066f97be4df51604570f1a34e8d3822dc4720258070,0x19e04df515c3c68d381bcc096,0x19e066fd59d4df519d4578f1734e08b711c0097,0x67819be4df537b4570d381bcc097])) else (if j < 38 then (if j < 37 then [0x19e066f937d4570d381bcc097,0x678137d4570d381bcc097,0x19bf5ef959d4e7937b3c5c6f31b54097,0x1be166f937b457095a1cec6d511d0097,0x137d4570d381bcc097,0x6f8559d4df517b4570d3814e4096,0x4df937d14e0070,0x67859be4ded15c34e0096,0x19e166f915c34e0096,0x6f857bf458115834e06f3,0x6f8515c34e0096,0x5ef915c34e0096,0x4df137b1d6871a11c8070,0x19bf55fd37c3c5cd381d6871a1bcc096,0x66fd57f4df119d4570f1734e06f3,0x5f853bf3c6cf171bcc097,0x17c15efd19e45f515a256c097,0x17bf55ed3bf45709591bcc097,0x17bf567157f4efcf1b3c5c6f311b0097,0x17bf5670f1734f49581bcc46c,0x5f817bf3c6cf171bcc097,0x17be55f4f583c5cb5925648b71c5c097,0x19bf5ef915a33d895d256c6f7026c097,0x5ef915c4568f5833d89591bdc097,0x17c04570d381bcc097,0x5f017be5e7515a2d60ad52b4c9591bcc097,0x5ef979c4de915c25746f3026c097,0x17be3c5c9591bcc097,0x66fd7be4decf1734e4b581bcc097,0x567537b34e4d1722dc6f7,0x5f0137b3c5cb581bcc097,0x137b3c5c9581bcc097] else [0x66fd37c4de8f1b3c5cd381bcc097,0x19bf5e7559c25ec097,0x5f0579c3c5c9591bcc097,0x19bf5f0559c4de8f171bcc097,0x66fd79c5674f171bcc097,0x66fd79c567515b34f495a24586f3,0x1be05e715bf567537d456cf392bd8ad91bdc6f3,0x19bf5e7159d1bcc097,0x19bf4674d5b35604d6,0x19bf5e70f3b3c7cf1a356c6f3,0x678117a3cecf1a356cb7e2de871a1acc6ae11c846c,0x66fd79d567119d3564ad62b546af,0x19bf4674f193564cf82b504d611c8090,0x19bf5e7519d3c64d5b1abc091,0x66fd79d4674f19356c6af,0x19bf5e7519d356c6af,0x19bf5e7519d2b506ae,0x6f859bf5e7519d,0x66fd79d4674f5d3cecb7c2c648b11ac04f4,0x19bf5e7559c4674f5d3c64d5d2bccad71bcc472,0x19bf5e7519d45ecaf5,0x6f8157c3dfcf1c2b50916,0x1be067019bf55f157a45fcf1f3c70f1a3c589181ac4274,0x3ce4f361bd0118,0x19bf5e755bf3c78918,0x66fd79d3c78918,0x457cf17,0x4784f1f,0x19bf5e74918,0x45fcf19,0x1be066fd79d4670f9c1abc471,0x179c45e915d33e06f9]) else (if j < 39 then [0x4d68d3a2b687161c504b111c8090,0x6f819be5e7d17c456c8f91c646af12c4472,0x159d55f0d362b50091,0x139f4ded3593c74f1a2b58091,0x5674d362b50091,0x66f91604570f1c34e0ad41b54097,0x55ed39f3c68d391b54097,0x159d34e8ad62b50091,0x159d46f8d382b50091,0x1be15e751be456095923dc6af025c091,0x1be15efd57d3c74091,0x6f8579d4570d7d3458097,0x1be15e7559d3c74d3934dc9171abc091,0x6f8559d3c74d3934dc9171abc091,0x5674f1d34ecd3934dc9171abc091,0x1be066f979d56f91be34dccf8,0x17be567d1c0456cfbe3564d3733f0091,0x179f4d691c046f919f456d1593ef8f7d34dccfc2b58091,0x179e5e7559d4de91c0456cf1a34dcad6,0x5674f1d2b58ad41abc091,0x1be15efd59d46fd15b2b586d70264091,0x159d4e711bf456cf7c2b586d71abc091,0x66fd59d4df137a45ed15b1abc093,0x567539c456cf1c34dcad61abc091,0x66f939c45811583c70cfa2b58ad41b5c091,0x1be166fd59d4580091,0x1be066fd7bf3d68f1c3c6cf1725686af12bc091,0x5efd79c4de919d4578cf62b6091a23dc091,0x159d2b58ad41abc091,0x66fd7bf4de919d457915825688f71abc091,0x19bf5674ad41abc091,0x1be066f935c457115833d8ad423dc091] else [0x17bf5674ad41abc091,0x159d34e4ad41abc091,0x5674ad41abc091,0x159d1abc091,0x19bf55ecd382454093,0x19bf5e7557b45786f3,0x19bf5674d3834d8d1624546f3,0x19be5e7135a34d89171ad46af12b8090,0x66f979d567535a3c58d5834e8d3625f4919245c6b51abc472,0x5674d382b546af,0x5e7559d4decf1a34d8ad41bcc24e,0x179d567537b3c68cfc2b506f31b5424e,0x157b4564d37245c4d5,0x17be4df515c34e06f3,0x157b4564d371b544d5,0x19be5674d3833f0ad41bcc24e,0x159d34e06af,0x1be166fd59d45806f3,0x5e7159d3c5c6af,0x179c56746af,0x19bf56746af,0x159d46706af,0x6f8516035f0ad21d604d312bc476,0x6f8559d55ecf172b486af,0x159d55ecf172b486af,0x1be066f957b4570f1a34e4d161d6024e,0x159d55ecf171abc097,0x567557b3c5c6af,0x159d3c5c6af,0x1be14574f192b5871c1bcc4d7,0x1be166f979d567557a4574d393458ad21bcc24e,0x567557a45ec6d71abc093])))) else (if j < 47 then (if j < 43 then (if j < 41 then [0x6f8559d55e8f1835686af,0x1be1567557a46fc6af,0x1be1567517c3574d1825f424e,0x6f8559d55e86af,0x6f817bf5e7539d3c60d39,0x1be056746af,0x157b3c74f1a3568d371c586f312bc24e,0x56746af,0x6f8557b34e46f31abc473,0x6f8579c55ecf1a356cd39,0x6f8557b46711593574ad623ec6d7,0x55ed3593c60d39,0x1be155f557b4d611a0467117f33e8ad623ec7161bec472,0x6f8557b34e4ad61bcc6af,0x1be166fd57b23ec7171bcc6af,0x1be155ecd391bcc6af,0x6f859bf55ecf1634e46af,0x1be166fd57b34e46af,0x6f8557b34e46af,0x1be166f957b1abc091,0x1be146fcd5d24744d7,0x6f84d5d3560d362b587141bcc24e,0x6f859be55ec6af,0x6f8557b1b586af,0x4decad51abc4af,0x6f8557b2b586af,0x6f8557b1abc091,0x1be155ec6af,0x6f859bf3c6cd381abc090,0x1be166fcd381abc090,0x6f84d382b546b51abc090,0x1be15e74f1c35f424e] else (if j < 42 then [0x1be134e06d51abc090,0x5ef979d55f0d3933e0ad41b54090,0x6f846d51abc090,0x6f859bf5e746f3,0x1be11abc090,0x5e7535b4d64d3733e0091,0x1be13c64d362b50091,0x1be166f979d2b506af,0x6f859bf5e74091,0x1be15e746af,0x6f846af,0xad51abc093,0x179c55ecf191abc091,0x5efcf7c3c60d7b1abc091,0x17bf4d6117d24586d71abc091,0x17bf5e713581abc091,0x5e713581abc091,0x55f53591abc091,0x5e7157b1abc091,0x5efd79c34e4d362b50091,0x5e70f1b1abc091,0x179c1abc091,0x5efd79c4d64f182b506af,0x17bf45f4f5b3c5c6f3,0x159f55ed15b4564f1c34dcad41abc090,0x5efd59e55ed19f4564d5834dcad41c586f61abc090,0x17bf567957b4564d5834dcad41c586f61abc090,0x56fd57b3c70d592b506af,0x17bf5e70f182b506af,0x5efd79c3c646af,0x17bf5e706af,0x179c2b546af] else [0x179c34e46af,0x5e706af,0x34e06af,0x34d86af,0xd1a2b5c6f31abc4af,0x1bcc6af11e0090,0x6f31abc090,0x1bcc6af,0x2b5c6af,0x6af,0xad2,0x4af,0x66fcad6,0xf9c22c44b011c411a,0x179e5670f1a3c60ad724684b10934116,0x1be166fd19d3e706f2,0x6f819bf46746f2,0x179e5670f373c68f183c58ad71bc84f211d046c,0x19bf46746f2,0x179c5670f1b11c446d,0x1be166fc6f2,0x1be05efd59c4d7119e3c586f21b54290,0x1be05efd59c4efd35c46786f21b54290,0x670579d55ecf9c3c6c091,0x66fc6f2,0x1be0567959c55f515a1bcc097,0x6f8159e567158155f4f373c6c6f3025c091,0x19bf3d60f1b33d8091,0x1be14d711a03c6cf162bd846c,0x6f8557d468119c3d64f1b3c58b9c2670474,0x6f859bf55ecf593c6c091,0x1be055f157b4678d5834d8474])) else (if j < 45 then (if j < 44 then [0x19bf55ecf593c6c091,0x1be05e7119e3c58d592bc8ad725ec091,0x6f8179c55f13594678f593c6cf163564ad725ec091,0x19bf5e70f593c6c091,0x66fd79d25ec093,0x5efd79c3c6cf1724646f3025c093,0x66fcf1b2464091,0x19bf3c6c091,0x6f8559c46fcf1724606f3,0x1be166fcf1b246009b,0x6f817be3d64f1c3c6cb9c,0x6f8157c467917d3d74f372c70b181aec6b0,0x1be066fd79c3c70f1b3c58b1c2c609181bd86bb,0x1be066fd79c3c70f1b3c58b1824606b3,0x6f819bf5e70f1b3c58b1824606b3,0x19bf5e70f1b2460093,0x6f817be55f557b4d60f1b2e706f30938093,0x17bf5e7157d3c6c9191bcc093,0x6f819bf5e7157d3c6c093,0x17bf5e7115a3c6c9191bcc093,0x1be066fd79c3c6c093,0x66fd79c3c6c093,0x5ef957c3cdcf1b3c60b9c2b5c092,0x6f8559c55f51bf2e706f311b4092,0x6f8559c55f51bf2e706f3024808d,0x1be1567157d46fcb9c22c849a11b008c,0x6f857be56711bf3c5cad51be06f31acc24e,0x6f859bf5ef91bf3df4f1b3c6099c1268092,0x1be155f535c4680f1b3c58b1c1acc4f611b009a,0x6f8557d468119c3c6cf162c7079c1c706b311c846c0268070,0x1be15ef91bf468119c3c6cf183c58b9c2b5c79c1acc47211b009a0248070,0x6f857be46fd1a04670f1b3c60f162e70ad71e7047211b009a0248070] else [0x1be166fd7be46fcf7d3c6cf182474092,0x17be5670f1d3c6cf183c5c6f3134c46c094409a,0x6f857be468119c3d6cf1b3c60f162b5c79c1ac447a11b0070,0x1be166fd79c3c6c919,0x137d3c6cb1b2bec251026808c,0x6f817bf5e711be4574d36,0x4d64f392e70af51c604720950250,0x6f817bf5e7159c55f115d3ce4d362e70af51bcc4720950250,0x5e713593ce4af522c46f313c824e,0x6f8179c4574f1b3c64d361bcc251,0x6f819bf5efd79c4d64f1b3c58251,0x1be066fd7bf5e713593c6cf1634d8718,0x6f819bf5efd79c4d64f1b3c58d36,0x1be066fd7bf5e713593c6cf16,0x6f819bf5efd79c3c6cf16,0x6f819bf5e70f1b3c58d37,0x6f817be5e7115c45688b71bdc6f3,0x1be066fd79c5674f1b3c5cd39,0x5efd79c5670f1734f46f3134c46c,0x6f819bf5e70f1b3c5cd39,0x1be066fd79c3c6cd37,0x6f859bf5e70f17,0x1be166fd7be5e70f1b,0x1be166fcf183564afa24606b1,0x6f859bf5e70f1a2b546b1,0x1be166fd79c3c6846c,0x5e70f593cdcb1a2c60af5,0x1be166fcf1a,0x1be166fc6f3,0x66fd7bf5e70f1b,0x19bf5efd79c45ecf17,0x17bf5e7159d456cf373c68d3924586b313e008c]) else (if j < 46 then [0x66fd7bf5e7137c24506d514e0474,0x19bf5efd79c567515b4564f7b,0x66fd7bf5e7157d4df535b4564f7b,0x67059bf5e70f1f3c68d5b,0x19bf5efd19d3decb1e24506b51ac04f8,0x66fd7bf5e7159c55f137d4d6cf7b24507181c58472,0x19bf5efd79c4df535b45ec914,0x66fd7bf5e7117b34e0916,0x19bf5efd79c4df0917,0x17bf55f4d392bccad524586b1,0x5efd57d3cdcd392bcc91613d808c,0x66fd7bf5e7137c,0x19bf5efd79c,0x19bf5ef935c4d6caf31c68092,0x19bf5e7159c4d6d19d3d6c75b1354092,0x66fd79c34e0917,0x19bf5e70d39,0x19bf5e70f1b,0x66fd79c5670f37,0x66fd79c5670092,0x19bf5e7159c,0x66fd79c,0x19bf567519d,0x66fd35c4d6c536,0x19bf56f919d,0x19bf4674af3,0x66fd19d,0x19bf4d7135b,0x66fd59e34dcaf2,0x19bf56fd59c,0x66fd5be,0x66fc6f3] else [0x19bf,0x99c,0x56fd59d3c6c6f3,0x1be155f515c3c68f173460b5c2bd4af322dc46c0944096,0x6f855bf3c5ccf82be44700260097,0x6f855bf3c68f172be4af52bcc47011b0251026006d,0x6f855bf3c68af92bdcaf52bcc47011b0251026006d,0x5efd57d45646f5,0x5efd59d3e74f162c70afb1bdc6f5135446c026006d,0x15bf5674af31ac046c0944098,0x6f815bf3c5caf511c046c0940098,0x17bf5674f391c586f513d4098,0x6f8159d46fd15933d87161bd446c0940098,0x6f815bf5674af511c046c0940098,0x1be15efd5bf567515b1bdc6f3,0x6f857bf56fd59d2bec6f71bcc4f311e046c,0xf191d606f313cc098,0x6f855bf3df4f1a3c5ccf82be44f311c0098,0x56fd59d2bcc6b011b0098,0x1be156fd59d457515b3c80f1c2b64ad51d706f31ac4250,0x1be05f057a155f51bf45ed1593cecf1e11c046c,0x15bf567517d45ed15d456d1593c80f1e3c70cf61d706f31ac446c0940098,0x56fd59d45f517b457515b4564f203c78f1c33d86f31ac446c0940098,0x6f815bf567557c4de8af311b0098,0x1be056fd59d55f0af311b0098,0x6f815bf5674af311b0098,0x15bf5674af311b0098,0x5e755bf4574f7d3c7075811c046d,0x56fcf172bcc470026008d,0x15bf2bcc8b111b4116,0x15bf4574f7d3c70b1a2bd475811c046d,0x15bf5674af311c0098]))) else (if j < 50 then (if j < 48 then [0x56fd59d2bcc098,0x15bf567515d2bcc46d,0x56fd59d3c5caf92bd46b611c008d,0x56fd59d2bcc46d,0x56fd59d3c5cafb2be4af511c008d,0x1be15efd57d45806f3,0x1be156fcf172df495822e46f311b0099,0x1be156fd1bf4570f1a2bcc8b911b0099,0x6f855bf4570f1a2bcc8b911b0099,0x56fd59d4570af3,0x6f817c155f51bf457515911c046c,0x1be056fd57c4d711bf3cecaf51c604f4135446c,0x1be056fd57c4de91bf45f4f593cecd1a2bcc73713d047011b0099,0x6f815bf5674af31bd0470,0x159d55f135a456cd381c586f5,0x1be0567557c46fd15b3d64f181c586f511c046c,0x1be056fd59d2bcc6f3,0xaf31bc846c,0x1be156fd59d46fd15b33e0b1a24588b31bcc6b011d846c,0x15bf5674af3,0x1be156f8f593c80f1c3c68af82b5491c24609161cdc476,0x159d4e74f3b3c7073613e8470,0x6f855be567517d456cf5d3c80f1c3c68ad92b546b111c0093,0x1be1567535d2bcc9161ac446c,0x6f8559d2bcc9161ac446c,0x157d3c70f1a2bd8ad515604d4093806c,0x157d55e855814d8092,0x159d4d74d7b2b64255024806c,0x1be15674af31ac446c,0x6f8559d4d6d1bf1ac04f611b0092,0x1be14d7535a46fcaf51450472,0x1be15e753582efcb7b2c647591bcc08d] else (if j < 49 then [0x1be15e7559d46fd15b45648b21bcc53713d847611c846c,0x6f855be56751bf1bcc6b011b0092,0x1be156f959d46fc6f31ac046c,0x1be15e7159d2bcc8b214dc46c,0x567957a4700f1a3c60d37,0x1be15e7559d4d7535a4700b172bd46f314dc46c,0x55e935a470115b3c68d372ef8b7d2c5c6f3134c46c,0x6f84f1d2efc8bd22c046c,0x5e7559d4d691c0456cd372ef8b172bcc46c,0x6f857bf3c7497d22e48b0,0x6f8579d4560f3b3c74f192bd48b01bcc6b7134c476,0x6f8559d2bcc8b214dc46c,0x5e755be4560f182be46f31acc472,0x678179d55f535a46f91592ef8af72bd4470,0x179d56f959d46f8f182ef8af92bdcaf522cc6f314dc46c,0x15be567557d4ded1593cdcaf51bcc6b311c824e,0x6f855be56751be3c60bbe2be4af72bd48b31bcc53711b024e,0x1be14560f1d3c64af522c06f3134c46c,0x1be156f959d46f8af92bdcaf522cc8b01bcc53711b028c,0x6f8559d4564af314dc46c,0x6f857bf3c74af325f49591adc6b0,0x6f8559d2bcc537134c46c,0x1be15674af314dc46c,0x1be15efd59d4d751be2bd497d,0x567535d46f8af72bd48b1,0x17be567539d4d6d1be4674cf62bdcaf51bcc46c,0x6f8559d2bcc46c,0x19e05ef939e4e7537e4d691c046f915b4564bbe2bdcaf511c046d,0x159d4d7535a46f8bbe2bdcaf51bcc46d,0x678519f3c64b7d1bcc46d,0x159e567557b4df8f1a34dcaf711c8470,0x678559d4df91c03c68d372df4b5d2bdc6f311c846d] else [0x179f56f957b46f8bbe1bcc6b6,0x19e05ef957a4e7939d4df935a47011be45ecbbe2bdcaf511c046d,0x15be567539d4d691be3cecbbe2bdcaf51bcc46d,0x56f8f3a3cdcbbe11c046d,0x159d3cecf371bd446d,0x56f959d4df91be34ecd372ef8af72b548b71bcc46d,0x15be567535a46f8bbe2bdcaf51bcc46d,0x6f8559d46f8af52bcc6f3,0x567caf62bd408d,0x56f959d46fcbbe1bcc46d,0x15be5674bbe1bcc46d,0x17bf22c446d,0x6f855be4d68f203c70f1a2cdcaf82bd891c24609161d606b011d828c,0x135d4d68f1c2cdc91c1bc828c,0x6f855be55f535a3c80f1c3c68f162cdcaf82bd891c24609161bc86b61ac028c,0x159d2bd046d,0x159d22c446d,0x159d4d686f311b4115,0x567535a11b4115,0x567535a1bc846d,0x159d4d6846d,0x159d1bcc46d,0x567446d,0x159d4d6caf5,0x5674af5,0x5e7559d4d693593564af3,0x1be056f959d55f135a,0x6f8159d55f135a,0x1be0567535a,0x1be14570f582b544b10944096,0x6f8559d55f515c3c7495c,0x1be156fd59d55f4f1d])) else (if j < 52 then (if j < 51 then [0x6f855be567557d4570096,0x4574f17,0x5e7959f467515b3c74af22b64091,0x179e567d19d456cf1d2bc8ad9,0x159d55f535a3c74096,0x5e7959d4d6919d456cf1d,0x4674f1b,0x179e567535a4674f1d,0x6f857be3c5cd3823f4739,0x1be15e7d5be55f519f3c5cd3a23f4097,0x55f535a4d64290,0x56f959d4d693583c74d36,0x567517e34e4958,0x567557d4d68f1d,0x6f8559d55f557a4d60f1c,0x1be15ef95bf4de915c3c70af22b54290,0x4584f17,0x1be15e7557d3c70f172bc8ad5,0x5e7537d3cdcf1e3c7047811c4116,0x159d55f535a,0x5ef957c4d68af21bcc46c,0x6f857bf55f135a3c58af22b54470,0x159d4d68470,0x159d4d69158,0x1be15efd35a4574f1934d88f41be0091,0x1be15efd35a4d6515d34d86f81bc8091,0x567535a,0x5e7d35b45ecf1d3568091,0x159d11c4091,0x159d2bc8091,0x5674091,0x5674af3] else [0x159d55f51bf,0x56751be,0x159d,0x115a,0x1be0,0x135a,0x159f,0x15bf,0xd5a,0xf5a,0xd17,0x715,0x115c,0xcf7,0xf17,0x1158,0x115e,0x678539d46fcf3b2bd091422cc092,0x678579f46fd17b,0x17bf2bd06b0,0x3c68af2,0x678579f46fc46c,0x46fcf3d3c648b31ac808d,0x19e146fcf192c5446d,0x19e15e7d1bf,0x46fcf1922cc46d,0x5e7d1bf3c6446d,0x5e7d35f45f4b151b5408d,0x17be5e7cf1e34e0cf82c78b1c1ac84b011d008d,0x5efd35945f4b181ac86b0,0x5e7d35946fc46d,0x17be5e74f1c3564d3833e0b1c247091411b008d]) else (if j < 53 then [0x179f3c70f1811b008d,0x17bf5e7519d45f446c,0x179f45ecd3934d8718,0x179d4df4f1c3564af411b0092,0x5e7537d3ce4f1c2bd45380a7008c,0x179f3c70f18246446c,0x5e7537d3df4f593c70d59246046c024808c,0x179f3d64f1c3c6046c,0x5e7d3593d64f1c,0x179e5e74d361c70718134c092,0x55f0f1c,0x179d3decf1d2bcc6f2,0x5ef979d4d64f3b3c74b7b2bcc8bd1b5447411b4270,0x5e7979d4d6517b3c74d59,0x179e5e74f373c6cf192bcc46c,0x179d4d7919c34d897b,0x34dcaf2,0x179e5e753593c74d59,0x5e793593c74d59,0x5e7957c,0x5e748b91cdc46d,0x179f4d7919c,0x5e7d35e,0x4704f1d,0x5ef957c1bc84d5,0x5ef957c1bcc46d,0x17be55f06f3,0x5ef957c,0x55f06f2,0x157c,0x179d,0x157a] else [0x117c,0x179f,0xd7a,0x4d7cf1d2ef8b1a2bcc46c,0x11bf46744d7,0xf1d2ef8b1a2bcc46c,0x34e86f3135c46c,0x34e8d361bcc46c,0x139c3560d3b34d824f,0x4674f1d34ec6f3135446c,0x139c4674d361bcc46c,0x4670d36,0x6f31b5446c,0x1bcc6d5,0x1bcc46d,0x6f3,0x470,0x46c,0xf1b,0xd59,0x6d7,0x0])))))))[i % 32]?.getD 0
def readInput (i : Nat) : Mask := mask (premise (inputCode i))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section0 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 0, Sat v (unpack (saved i))) :
    ∀ i < 24, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 0) hp h 0x3002001 (by decide +kernel)
  have h := advance (base := 2432) (i := 1) hp h 0x3002004 (by decide +kernel)
  have h := advance (base := 2432) (i := 2) hp h 0x3005 (by decide +kernel)
  have h := advance (base := 2432) (i := 3) hp h 0x3006 (by decide +kernel)
  have h := advance (base := 2432) (i := 4) hp h 0x982008007 (by decide +kernel)
  have h := advance (base := 2432) (i := 5) hp h 0x985983 (by decide +kernel)
  have h := advance (base := 2432) (i := 6) hp h 0x982008009 (by decide +kernel)
  have h := advance (base := 2432) (i := 7) hp h 0x98500a (by decide +kernel)
  have h := advance (base := 2432) (i := 8) hp h 0x98500b (by decide +kernel)
  have h := advance (base := 2432) (i := 9) hp h 0x98500c (by decide +kernel)
  have h := advance (base := 2432) (i := 10) hp h 0x98500d (by decide +kernel)
  have h := advance (base := 2432) (i := 11) hp h 0x98700e (by decide +kernel)
  have h := advance (base := 2432) (i := 12) hp h 0x1000f (by decide +kernel)
  have h := advance (base := 2432) (i := 13) hp h 0x2008011 (by decide +kernel)
  have h := advance (base := 2432) (i := 14) hp h 0x2012 (by decide +kernel)
  have h := advance (base := 2432) (i := 15) hp h 0x2013 (by decide +kernel)
  have h := advance (base := 2432) (i := 16) hp h 0x2014 (by decide +kernel)
  have h := advance (base := 2432) (i := 17) hp h 0x2015 (by decide +kernel)
  have h := advance (base := 2432) (i := 18) hp h 0x10016 (by decide +kernel)
  have h := advance (base := 2432) (i := 19) hp h 0x10017 (by decide +kernel)
  have h := advance (base := 2432) (i := 20) hp h 0x19010018 (by decide +kernel)
  have h := advance (base := 2432) (i := 21) hp h 0x1901001a (by decide +kernel)
  have h := advance (base := 2432) (i := 22) hp h 0x1901b (by decide +kernel)
  have h := advance (base := 2432) (i := 23) hp h 0x1901c (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section24 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 24, Sat v (unpack (saved i))) :
    ∀ i < 48, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 24) hp h 0x1901d (by decide +kernel)
  have h := advance (base := 2432) (i := 25) hp h 0x1901e (by decide +kernel)
  have h := advance (base := 2432) (i := 26) hp h 0x1901f (by decide +kernel)
  have h := advance (base := 2432) (i := 27) hp h 0x19020 (by decide +kernel)
  have h := advance (base := 2432) (i := 28) hp h 0x19021 (by decide +kernel)
  have h := advance (base := 2432) (i := 29) hp h 0x19022 (by decide +kernel)
  have h := advance (base := 2432) (i := 30) hp h 0x19023 (by decide +kernel)
  have h := advance (base := 2432) (i := 31) hp h 0x19024 (by decide +kernel)
  have h := advance (base := 2432) (i := 32) hp h 0x995025 (by decide +kernel)
  have h := advance (base := 2432) (i := 33) hp h 0x995026 (by decide +kernel)
  have h := advance (base := 2432) (i := 34) hp h 0x995027 (by decide +kernel)
  have h := advance (base := 2432) (i := 35) hp h 0x995028 (by decide +kernel)
  have h := advance (base := 2432) (i := 36) hp h 0x995029 (by decide +kernel)
  have h := advance (base := 2432) (i := 37) hp h 0x99602a (by decide +kernel)
  have h := advance (base := 2432) (i := 38) hp h 0x99602b (by decide +kernel)
  have h := advance (base := 2432) (i := 39) hp h 0x99602c (by decide +kernel)
  have h := advance (base := 2432) (i := 40) hp h 0x99602d (by decide +kernel)
  have h := advance (base := 2432) (i := 41) hp h 0x1002e (by decide +kernel)
  have h := advance (base := 2432) (i := 42) hp h 0x1002f (by decide +kernel)
  have h := advance (base := 2432) (i := 43) hp h 0x996030 (by decide +kernel)
  have h := advance (base := 2432) (i := 44) hp h 0x10031 (by decide +kernel)
  have h := advance (base := 2432) (i := 45) hp h 0x10032 (by decide +kernel)
  have h := advance (base := 2432) (i := 46) hp h 0x10033 (by decide +kernel)
  have h := advance (base := 2432) (i := 47) hp h 0x19010034 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section48 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 48, Sat v (unpack (saved i))) :
    ∀ i < 72, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 48) hp h 0x996035 (by decide +kernel)
  have h := advance (base := 2432) (i := 49) hp h 0x10036 (by decide +kernel)
  have h := advance (base := 2432) (i := 50) hp h 0x996037 (by decide +kernel)
  have h := advance (base := 2432) (i := 51) hp h 0x10038 (by decide +kernel)
  have h := advance (base := 2432) (i := 52) hp h 0x19010039 (by decide +kernel)
  have h := advance (base := 2432) (i := 53) hp h 0x99603a (by decide +kernel)
  have h := advance (base := 2432) (i := 54) hp h 0x1003b (by decide +kernel)
  have h := advance (base := 2432) (i := 55) hp h 0x99603c (by decide +kernel)
  have h := advance (base := 2432) (i := 56) hp h 0x1003d (by decide +kernel)
  have h := advance (base := 2432) (i := 57) hp h 0x1901003e (by decide +kernel)
  have h := advance (base := 2432) (i := 58) hp h 0x1901003f (by decide +kernel)
  have h := advance (base := 2432) (i := 59) hp h 0x19010040 (by decide +kernel)
  have h := advance (base := 2432) (i := 60) hp h 0x19010041 (by decide +kernel)
  have h := advance (base := 2432) (i := 61) hp h 0x19010042 (by decide +kernel)
  have h := advance (base := 2432) (i := 62) hp h 0x19010043 (by decide +kernel)
  have h := advance (base := 2432) (i := 63) hp h 0x19010044 (by decide +kernel)
  have h := advance (base := 2432) (i := 64) hp h 0x19010045 (by decide +kernel)
  have h := advance (base := 2432) (i := 65) hp h 0x19046 (by decide +kernel)
  have h := advance (base := 2432) (i := 66) hp h 0x19047 (by decide +kernel)
  have h := advance (base := 2432) (i := 67) hp h 0x19048 (by decide +kernel)
  have h := advance (base := 2432) (i := 68) hp h 0x19049 (by decide +kernel)
  have h := advance (base := 2432) (i := 69) hp h 0x1904a (by decide +kernel)
  have h := advance (base := 2432) (i := 70) hp h 0x1904b (by decide +kernel)
  have h := advance (base := 2432) (i := 71) hp h 0x1904c (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section72 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 72, Sat v (unpack (saved i))) :
    ∀ i < 96, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 72) hp h 0x1904d (by decide +kernel)
  have h := advance (base := 2432) (i := 73) hp h 0x1904e (by decide +kernel)
  have h := advance (base := 2432) (i := 74) hp h 0x1904f (by decide +kernel)
  have h := advance (base := 2432) (i := 75) hp h 0x19050 (by decide +kernel)
  have h := advance (base := 2432) (i := 76) hp h 0x19051 (by decide +kernel)
  have h := advance (base := 2432) (i := 77) hp h 0x19052 (by decide +kernel)
  have h := advance (base := 2432) (i := 78) hp h 0x995053 (by decide +kernel)
  have h := advance (base := 2432) (i := 79) hp h 0x995054 (by decide +kernel)
  have h := advance (base := 2432) (i := 80) hp h 0x995055 (by decide +kernel)
  have h := advance (base := 2432) (i := 81) hp h 0x995056 (by decide +kernel)
  have h := advance (base := 2432) (i := 82) hp h 0x995057 (by decide +kernel)
  have h := advance (base := 2432) (i := 83) hp h 0x995058 (by decide +kernel)
  have h := advance (base := 2432) (i := 84) hp h 0x995059 (by decide +kernel)
  have h := advance (base := 2432) (i := 85) hp h 0x99505a (by decide +kernel)
  have h := advance (base := 2432) (i := 86) hp h 0x99505b (by decide +kernel)
  have h := advance (base := 2432) (i := 87) hp h 0x99505c (by decide +kernel)
  have h := advance (base := 2432) (i := 88) hp h 0x99505d (by decide +kernel)
  have h := advance (base := 2432) (i := 89) hp h 0x99505e (by decide +kernel)
  have h := advance (base := 2432) (i := 90) hp h 0x300200805f (by decide +kernel)
  have h := advance (base := 2432) (i := 91) hp h 0x3002008060 (by decide +kernel)
  have h := advance (base := 2432) (i := 92) hp h 0x9dc9b6 (by decide +kernel)
  have h := advance (base := 2432) (i := 93) hp h 0x3002008061 (by decide +kernel)
  have h := advance (base := 2432) (i := 94) hp h 0x9de9b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 95) hp h 0x3002008062 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section96 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 96, Sat v (unpack (saved i))) :
    ∀ i < 120, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 96) hp h 0x3002008063 (by decide +kernel)
  have h := advance (base := 2432) (i := 97) hp h 0x3002008064 (by decide +kernel)
  have h := advance (base := 2432) (i := 98) hp h 0x3002008065 (by decide +kernel)
  have h := advance (base := 2432) (i := 99) hp h 0x3002008066 (by decide +kernel)
  have h := advance (base := 2432) (i := 100) hp h 0x3002008067 (by decide +kernel)
  have h := advance (base := 2432) (i := 101) hp h 0x3002008068 (by decide +kernel)
  have h := advance (base := 2432) (i := 102) hp h 0x3002008069 (by decide +kernel)
  have h := advance (base := 2432) (i := 103) hp h 0x300206a (by decide +kernel)
  have h := advance (base := 2432) (i := 104) hp h 0x300206b (by decide +kernel)
  have h := advance (base := 2432) (i := 105) hp h 0x300206c (by decide +kernel)
  have h := advance (base := 2432) (i := 106) hp h 0x300206d (by decide +kernel)
  have h := advance (base := 2432) (i := 107) hp h 0x300206e (by decide +kernel)
  have h := advance (base := 2432) (i := 108) hp h 0x300206f (by decide +kernel)
  have h := advance (base := 2432) (i := 109) hp h 0x3002070 (by decide +kernel)
  have h := advance (base := 2432) (i := 110) hp h 0x3002071 (by decide +kernel)
  have h := advance (base := 2432) (i := 111) hp h 0x30029ba072 (by decide +kernel)
  have h := advance (base := 2432) (i := 112) hp h 0x9f09b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 113) hp h 0x3002073 (by decide +kernel)
  have h := advance (base := 2432) (i := 114) hp h 0x3002074 (by decide +kernel)
  have h := advance (base := 2432) (i := 115) hp h 0x3002075 (by decide +kernel)
  have h := advance (base := 2432) (i := 116) hp h 0x3002076 (by decide +kernel)
  have h := advance (base := 2432) (i := 117) hp h 0x3002077 (by decide +kernel)
  have h := advance (base := 2432) (i := 118) hp h 0x3002078 (by decide +kernel)
  have h := advance (base := 2432) (i := 119) hp h 0x3002079 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section120 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 120, Sat v (unpack (saved i))) :
    ∀ i < 144, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 120) hp h 0x300207a (by decide +kernel)
  have h := advance (base := 2432) (i := 121) hp h 0x300207b (by decide +kernel)
  have h := advance (base := 2432) (i := 122) hp h 0x300207c (by decide +kernel)
  have h := advance (base := 2432) (i := 123) hp h 0x300207d (by decide +kernel)
  have h := advance (base := 2432) (i := 124) hp h 0x300207e (by decide +kernel)
  have h := advance (base := 2432) (i := 125) hp h 0x300207f (by decide +kernel)
  have h := advance (base := 2432) (i := 126) hp h 0x3002080 (by decide +kernel)
  have h := advance (base := 2432) (i := 127) hp h 0x3002081 (by decide +kernel)
  have h := advance (base := 2432) (i := 128) hp h 0x3002082 (by decide +kernel)
  have h := advance (base := 2432) (i := 129) hp h 0x3002083 (by decide +kernel)
  have h := advance (base := 2432) (i := 130) hp h 0x3002084 (by decide +kernel)
  have h := advance (base := 2432) (i := 131) hp h 0x3002085 (by decide +kernel)
  have h := advance (base := 2432) (i := 132) hp h 0x3002086 (by decide +kernel)
  have h := advance (base := 2432) (i := 133) hp h 0x3002087 (by decide +kernel)
  have h := advance (base := 2432) (i := 134) hp h 0x398e088 (by decide +kernel)
  have h := advance (base := 2432) (i := 135) hp h 0x398e9df089 (by decide +kernel)
  have h := advance (base := 2432) (i := 136) hp h 0x398e08a (by decide +kernel)
  have h := advance (base := 2432) (i := 137) hp h 0x398e08b (by decide +kernel)
  have h := advance (base := 2432) (i := 138) hp h 0x398e08c (by decide +kernel)
  have h := advance (base := 2432) (i := 139) hp h 0x398e08d (by decide +kernel)
  have h := advance (base := 2432) (i := 140) hp h 0x398e08e (by decide +kernel)
  have h := advance (base := 2432) (i := 141) hp h 0x398e08f (by decide +kernel)
  have h := advance (base := 2432) (i := 142) hp h 0x398e090 (by decide +kernel)
  have h := advance (base := 2432) (i := 143) hp h 0x39bc091 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section144 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 144, Sat v (unpack (saved i))) :
    ∀ i < 168, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 144) hp h 0x3092 (by decide +kernel)
  have h := advance (base := 2432) (i := 145) hp h 0x3093 (by decide +kernel)
  have h := advance (base := 2432) (i := 146) hp h 0x3094 (by decide +kernel)
  have h := advance (base := 2432) (i := 147) hp h 0x39b5095 (by decide +kernel)
  have h := advance (base := 2432) (i := 148) hp h 0x3096 (by decide +kernel)
  have h := advance (base := 2432) (i := 149) hp h 0x3097 (by decide +kernel)
  have h := advance (base := 2432) (i := 150) hp h 0x3098 (by decide +kernel)
  have h := advance (base := 2432) (i := 151) hp h 0x3099 (by decide +kernel)
  have h := advance (base := 2432) (i := 152) hp h 0x309a (by decide +kernel)
  have h := advance (base := 2432) (i := 153) hp h 0x309b (by decide +kernel)
  have h := advance (base := 2432) (i := 154) hp h 0x309c (by decide +kernel)
  have h := advance (base := 2432) (i := 155) hp h 0x309d (by decide +kernel)
  have h := advance (base := 2432) (i := 156) hp h 0x309e (by decide +kernel)
  have h := advance (base := 2432) (i := 157) hp h 0x309f (by decide +kernel)
  have h := advance (base := 2432) (i := 158) hp h 0x30a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 159) hp h 0x9810a1 (by decide +kernel)
  have h := advance (base := 2432) (i := 160) hp h 0x9810a2 (by decide +kernel)
  have h := advance (base := 2432) (i := 161) hp h 0x9810a3 (by decide +kernel)
  have h := advance (base := 2432) (i := 162) hp h 0x9810a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 163) hp h 0x9810a5 (by decide +kernel)
  have h := advance (base := 2432) (i := 164) hp h 0x9810a6 (by decide +kernel)
  have h := advance (base := 2432) (i := 165) hp h 0x9810a7 (by decide +kernel)
  have h := advance (base := 2432) (i := 166) hp h 0x9810a8 (by decide +kernel)
  have h := advance (base := 2432) (i := 167) hp h 0x9810a9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section168 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 168, Sat v (unpack (saved i))) :
    ∀ i < 192, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 168) hp h 0x9810aa (by decide +kernel)
  have h := advance (base := 2432) (i := 169) hp h 0x9810ab (by decide +kernel)
  have h := advance (base := 2432) (i := 170) hp h 0x9860ac (by decide +kernel)
  have h := advance (base := 2432) (i := 171) hp h 0x9860ad (by decide +kernel)
  have h := advance (base := 2432) (i := 172) hp h 0x9860ae (by decide +kernel)
  have h := advance (base := 2432) (i := 173) hp h 0x9860af (by decide +kernel)
  have h := advance (base := 2432) (i := 174) hp h 0x9860b0 (by decide +kernel)
  have h := advance (base := 2432) (i := 175) hp h 0x9860b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 176) hp h 0x9860b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 177) hp h 0x9860b3 (by decide +kernel)
  have h := advance (base := 2432) (i := 178) hp h 0x9860b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 179) hp h 0x9860b5 (by decide +kernel)
  have h := advance (base := 2432) (i := 180) hp h 0x9869df0b6 (by decide +kernel)
  have h := advance (base := 2432) (i := 181) hp h 0x9869df0b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 182) hp h 0x9869df0b8 (by decide +kernel)
  have h := advance (base := 2432) (i := 183) hp h 0x9869df0b9 (by decide +kernel)
  have h := advance (base := 2432) (i := 184) hp h 0x9869df0ba (by decide +kernel)
  have h := advance (base := 2432) (i := 185) hp h 0x9860bb (by decide +kernel)
  have h := advance (base := 2432) (i := 186) hp h 0x9860bc (by decide +kernel)
  have h := advance (base := 2432) (i := 187) hp h 0x9860bd (by decide +kernel)
  have h := advance (base := 2432) (i := 188) hp h 0x9bc0be (by decide +kernel)
  have h := advance (base := 2432) (i := 189) hp h 0x9bc0bf (by decide +kernel)
  have h := advance (base := 2432) (i := 190) hp h 0x9bc0c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 191) hp h 0x9bd0c1 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section192 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 192, Sat v (unpack (saved i))) :
    ∀ i < 216, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 192) hp h 0x9df0c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 193) hp h 0x9df0c3 (by decide +kernel)
  have h := advance (base := 2432) (i := 194) hp h 0x9df0c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 195) hp h 0x9df0c5 (by decide +kernel)
  have h := advance (base := 2432) (i := 196) hp h 0x9df0c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 197) hp h 0x9df0c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 198) hp h 0x9df0c8 (by decide +kernel)
  have h := advance (base := 2432) (i := 199) hp h 0x9df0c9 (by decide +kernel)
  have h := advance (base := 2432) (i := 200) hp h 0x9df0ca (by decide +kernel)
  have h := advance (base := 2432) (i := 201) hp h 0x9df0cb (by decide +kernel)
  have h := advance (base := 2432) (i := 202) hp h 0x9df0cc (by decide +kernel)
  have h := advance (base := 2432) (i := 203) hp h 0x9df0cd (by decide +kernel)
  have h := advance (base := 2432) (i := 204) hp h 0x9df0ce (by decide +kernel)
  have h := advance (base := 2432) (i := 205) hp h 0x9df0cf (by decide +kernel)
  have h := advance (base := 2432) (i := 206) hp h 0x9df0d0 (by decide +kernel)
  have h := advance (base := 2432) (i := 207) hp h 0x9bd0d1 (by decide +kernel)
  have h := advance (base := 2432) (i := 208) hp h 0x9bd0d2 (by decide +kernel)
  have h := advance (base := 2432) (i := 209) hp h 0x9be0d3 (by decide +kernel)
  have h := advance (base := 2432) (i := 210) hp h 0x9be0d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 211) hp h 0x9bf0d5 (by decide +kernel)
  have h := advance (base := 2432) (i := 212) hp h 0x9bd0d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 213) hp h 0x9bd0d7 (by decide +kernel)
  have h := advance (base := 2432) (i := 214) hp h 0x9be0d8 (by decide +kernel)
  have h := advance (base := 2432) (i := 215) hp h 0x9be0d9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section216 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 216, Sat v (unpack (saved i))) :
    ∀ i < 240, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 216) hp h 0x9bf0da (by decide +kernel)
  have h := advance (base := 2432) (i := 217) hp h 0x9bd0db (by decide +kernel)
  have h := advance (base := 2432) (i := 218) hp h 0x9bd0dc (by decide +kernel)
  have h := advance (base := 2432) (i := 219) hp h 0x9bd0dd (by decide +kernel)
  have h := advance (base := 2432) (i := 220) hp h 0x9bd0de (by decide +kernel)
  have h := advance (base := 2432) (i := 221) hp h 0x9bd0df (by decide +kernel)
  have h := advance (base := 2432) (i := 222) hp h 0x9bd0e0 (by decide +kernel)
  have h := advance (base := 2432) (i := 223) hp h 0x9be0e1 (by decide +kernel)
  have h := advance (base := 2432) (i := 224) hp h 0x9be0e2 (by decide +kernel)
  have h := advance (base := 2432) (i := 225) hp h 0x9be0e3 (by decide +kernel)
  have h := advance (base := 2432) (i := 226) hp h 0x9bf0e4 (by decide +kernel)
  have h := advance (base := 2432) (i := 227) hp h 0x9c00e5 (by decide +kernel)
  have h := advance (base := 2432) (i := 228) hp h 0x9f10e6 (by decide +kernel)
  have h := advance (base := 2432) (i := 229) hp h 0x9f10e7 (by decide +kernel)
  have h := advance (base := 2432) (i := 230) hp h 0x9bd0e8 (by decide +kernel)
  have h := advance (base := 2432) (i := 231) hp h 0x9be0e9 (by decide +kernel)
  have h := advance (base := 2432) (i := 232) hp h 0x9be0ea (by decide +kernel)
  have h := advance (base := 2432) (i := 233) hp h 0x9bf0eb (by decide +kernel)
  have h := advance (base := 2432) (i := 234) hp h 0x9df0ec (by decide +kernel)
  have h := advance (base := 2432) (i := 235) hp h 0x9df0ed (by decide +kernel)
  have h := advance (base := 2432) (i := 236) hp h 0x9df0ee (by decide +kernel)
  have h := advance (base := 2432) (i := 237) hp h 0x9df0ef (by decide +kernel)
  have h := advance (base := 2432) (i := 238) hp h 0x9df0f0 (by decide +kernel)
  have h := advance (base := 2432) (i := 239) hp h 0x9df0f1 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section240 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 240, Sat v (unpack (saved i))) :
    ∀ i < 264, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 240) hp h 0x9df0f2 (by decide +kernel)
  have h := advance (base := 2432) (i := 241) hp h 0x9df0f3 (by decide +kernel)
  have h := advance (base := 2432) (i := 242) hp h 0x9df0f4 (by decide +kernel)
  have h := advance (base := 2432) (i := 243) hp h 0x9bd0f5 (by decide +kernel)
  have h := advance (base := 2432) (i := 244) hp h 0x9bd0f6 (by decide +kernel)
  have h := advance (base := 2432) (i := 245) hp h 0x9bd0f7 (by decide +kernel)
  have h := advance (base := 2432) (i := 246) hp h 0x9bd0f8 (by decide +kernel)
  have h := advance (base := 2432) (i := 247) hp h 0x9bd0f9 (by decide +kernel)
  have h := advance (base := 2432) (i := 248) hp h 0x9be0fa (by decide +kernel)
  have h := advance (base := 2432) (i := 249) hp h 0x9be0fb (by decide +kernel)
  have h := advance (base := 2432) (i := 250) hp h 0x9be0fc (by decide +kernel)
  have h := advance (base := 2432) (i := 251) hp h 0x9bf0fd (by decide +kernel)
  have h := advance (base := 2432) (i := 252) hp h 0x9bd0fe (by decide +kernel)
  have h := advance (base := 2432) (i := 253) hp h 0x9bd0ff (by decide +kernel)
  have h := advance (base := 2432) (i := 254) hp h 0x9bd100 (by decide +kernel)
  have h := advance (base := 2432) (i := 255) hp h 0x9bd101 (by decide +kernel)
  have h := advance (base := 2432) (i := 256) hp h 0x9bd102 (by decide +kernel)
  have h := advance (base := 2432) (i := 257) hp h 0x9be103 (by decide +kernel)
  have h := advance (base := 2432) (i := 258) hp h 0x9be104 (by decide +kernel)
  have h := advance (base := 2432) (i := 259) hp h 0x9bf105 (by decide +kernel)
  have h := advance (base := 2432) (i := 260) hp h 0x9bd106 (by decide +kernel)
  have h := advance (base := 2432) (i := 261) hp h 0x9bd107 (by decide +kernel)
  have h := advance (base := 2432) (i := 262) hp h 0x9bd108 (by decide +kernel)
  have h := advance (base := 2432) (i := 263) hp h 0x9bd109 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section264 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 264, Sat v (unpack (saved i))) :
    ∀ i < 288, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 264) hp h 0x9be10a (by decide +kernel)
  have h := advance (base := 2432) (i := 265) hp h 0x9be10b (by decide +kernel)
  have h := advance (base := 2432) (i := 266) hp h 0x9be10c (by decide +kernel)
  have h := advance (base := 2432) (i := 267) hp h 0x9bf10d (by decide +kernel)
  have h := advance (base := 2432) (i := 268) hp h 0x300210e (by decide +kernel)
  have h := advance (base := 2432) (i := 269) hp h 0x310f (by decide +kernel)
  have h := advance (base := 2432) (i := 270) hp h 0x3110 (by decide +kernel)
  have h := advance (base := 2432) (i := 271) hp h 0x3111 (by decide +kernel)
  have h := advance (base := 2432) (i := 272) hp h 0x982112 (by decide +kernel)
  have h := advance (base := 2432) (i := 273) hp h 0x39b5113 (by decide +kernel)
  have h := advance (base := 2432) (i := 274) hp h 0x3002114 (by decide +kernel)
  have h := advance (base := 2432) (i := 275) hp h 0x3115 (by decide +kernel)
  have h := advance (base := 2432) (i := 276) hp h 0x39b5116 (by decide +kernel)
  have h := advance (base := 2432) (i := 277) hp h 0x9bc117 (by decide +kernel)
  have h := advance (base := 2432) (i := 278) hp h 0x3002118 (by decide +kernel)
  have h := advance (base := 2432) (i := 279) hp h 0x39b5119 (by decide +kernel)
  have h := advance (base := 2432) (i := 280) hp h 0x311a (by decide +kernel)
  have h := advance (base := 2432) (i := 281) hp h 0x300211b (by decide +kernel)
  have h := advance (base := 2432) (i := 282) hp h 0x311c (by decide +kernel)
  have h := advance (base := 2432) (i := 283) hp h 0x311d (by decide +kernel)
  have h := advance (base := 2432) (i := 284) hp h 0x98111e (by decide +kernel)
  have h := advance (base := 2432) (i := 285) hp h 0x98111f (by decide +kernel)
  have h := advance (base := 2432) (i := 286) hp h 0x3002120 (by decide +kernel)
  have h := advance (base := 2432) (i := 287) hp h 0x3121 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section288 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 288, Sat v (unpack (saved i))) :
    ∀ i < 312, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 288) hp h 0x3122 (by decide +kernel)
  have h := advance (base := 2432) (i := 289) hp h 0x3123 (by decide +kernel)
  have h := advance (base := 2432) (i := 290) hp h 0x3002124 (by decide +kernel)
  have h := advance (base := 2432) (i := 291) hp h 0x3002125 (by decide +kernel)
  have h := advance (base := 2432) (i := 292) hp h 0x3126 (by decide +kernel)
  have h := advance (base := 2432) (i := 293) hp h 0x981127 (by decide +kernel)
  have h := advance (base := 2432) (i := 294) hp h 0x981128 (by decide +kernel)
  have h := advance (base := 2432) (i := 295) hp h 0x986129 (by decide +kernel)
  have h := advance (base := 2432) (i := 296) hp h 0x312a (by decide +kernel)
  have h := advance (base := 2432) (i := 297) hp h 0x312b (by decide +kernel)
  have h := advance (base := 2432) (i := 298) hp h 0x300212c (by decide +kernel)
  have h := advance (base := 2432) (i := 299) hp h 0x312d (by decide +kernel)
  have h := advance (base := 2432) (i := 300) hp h 0x312e (by decide +kernel)
  have h := advance (base := 2432) (i := 301) hp h 0x312f (by decide +kernel)
  have h := advance (base := 2432) (i := 302) hp h 0x9df130 (by decide +kernel)
  have h := advance (base := 2432) (i := 303) hp h 0x9df131 (by decide +kernel)
  have h := advance (base := 2432) (i := 304) hp h 0x3002132 (by decide +kernel)
  have h := advance (base := 2432) (i := 305) hp h 0x3133 (by decide +kernel)
  have h := advance (base := 2432) (i := 306) hp h 0x3134 (by decide +kernel)
  have h := advance (base := 2432) (i := 307) hp h 0x981135 (by decide +kernel)
  have h := advance (base := 2432) (i := 308) hp h 0x981136 (by decide +kernel)
  have h := advance (base := 2432) (i := 309) hp h 0x9be137 (by decide +kernel)
  have h := advance (base := 2432) (i := 310) hp h 0x3002138 (by decide +kernel)
  have h := advance (base := 2432) (i := 311) hp h 0x3139 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section312 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 312, Sat v (unpack (saved i))) :
    ∀ i < 336, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 312) hp h 0x98113a (by decide +kernel)
  have h := advance (base := 2432) (i := 313) hp h 0x9df13b (by decide +kernel)
  have h := advance (base := 2432) (i := 314) hp h 0x9df13c (by decide +kernel)
  have h := advance (base := 2432) (i := 315) hp h 0x300213d (by decide +kernel)
  have h := advance (base := 2432) (i := 316) hp h 0x98113e (by decide +kernel)
  have h := advance (base := 2432) (i := 317) hp h 0x98113f (by decide +kernel)
  have h := advance (base := 2432) (i := 318) hp h 0x9df140 (by decide +kernel)
  have h := advance (base := 2432) (i := 319) hp h 0x9be141 (by decide +kernel)
  have h := advance (base := 2432) (i := 320) hp h 0x3002142 (by decide +kernel)
  have h := advance (base := 2432) (i := 321) hp h 0x3143 (by decide +kernel)
  have h := advance (base := 2432) (i := 322) hp h 0x9df144 (by decide +kernel)
  have h := advance (base := 2432) (i := 323) hp h 0x9df145 (by decide +kernel)
  have h := advance (base := 2432) (i := 324) hp h 0x3002146 (by decide +kernel)
  have h := advance (base := 2432) (i := 325) hp h 0x398e147 (by decide +kernel)
  have h := advance (base := 2432) (i := 326) hp h 0x3148 (by decide +kernel)
  have h := advance (base := 2432) (i := 327) hp h 0x981149 (by decide +kernel)
  have h := advance (base := 2432) (i := 328) hp h 0x9df14a (by decide +kernel)
  have h := advance (base := 2432) (i := 329) hp h 0x9df14b (by decide +kernel)
  have h := advance (base := 2432) (i := 330) hp h 0x9b514c (by decide +kernel)
  have h := advance (base := 2432) (i := 331) hp h 0x214d (by decide +kernel)
  have h := advance (base := 2432) (i := 332) hp h 0x9b514e (by decide +kernel)
  have h := advance (base := 2432) (i := 333) hp h 0x214f (by decide +kernel)
  have h := advance (base := 2432) (i := 334) hp h 0x2150 (by decide +kernel)
  have h := advance (base := 2432) (i := 335) hp h 0x2151 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section336 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 336, Sat v (unpack (saved i))) :
    ∀ i < 360, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 336) hp h 0x2152 (by decide +kernel)
  have h := advance (base := 2432) (i := 337) hp h 0xa08153 (by decide +kernel)
  have h := advance (base := 2432) (i := 338) hp h 0x10154 (by decide +kernel)
  have h := advance (base := 2432) (i := 339) hp h 0x9b5155 (by decide +kernel)
  have h := advance (base := 2432) (i := 340) hp h 0x9bd156 (by decide +kernel)
  have h := advance (base := 2432) (i := 341) hp h 0x9b5157 (by decide +kernel)
  have h := advance (base := 2432) (i := 342) hp h 0x9b5158 (by decide +kernel)
  have h := advance (base := 2432) (i := 343) hp h 0x9b5159 (by decide +kernel)
  have h := advance (base := 2432) (i := 344) hp h 0xa0815a (by decide +kernel)
  have h := advance (base := 2432) (i := 345) hp h 0x9bd15b (by decide +kernel)
  have h := advance (base := 2432) (i := 346) hp h 0x9b515c (by decide +kernel)
  have h := advance (base := 2432) (i := 347) hp h 0x9e015d (by decide +kernel)
  have h := advance (base := 2432) (i := 348) hp h 0x9e015e (by decide +kernel)
  have h := advance (base := 2432) (i := 349) hp h 0x1015f (by decide +kernel)
  have h := advance (base := 2432) (i := 350) hp h 0x9db9ba160 (by decide +kernel)
  have h := advance (base := 2432) (i := 351) hp h 0x9db9f1161 (by decide +kernel)
  have h := advance (base := 2432) (i := 352) hp h 0x9db162 (by decide +kernel)
  have h := advance (base := 2432) (i := 353) hp h 0x9db163 (by decide +kernel)
  have h := advance (base := 2432) (i := 354) hp h 0x9db164 (by decide +kernel)
  have h := advance (base := 2432) (i := 355) hp h 0x9de165 (by decide +kernel)
  have h := advance (base := 2432) (i := 356) hp h 0x9de166 (by decide +kernel)
  have h := advance (base := 2432) (i := 357) hp h 0x9e0167 (by decide +kernel)
  have h := advance (base := 2432) (i := 358) hp h 0x9e0168 (by decide +kernel)
  have h := advance (base := 2432) (i := 359) hp h 0x9e09ba169 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section360 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 360, Sat v (unpack (saved i))) :
    ∀ i < 384, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 360) hp h 0x9e016a (by decide +kernel)
  have h := advance (base := 2432) (i := 361) hp h 0x9e016b (by decide +kernel)
  have h := advance (base := 2432) (i := 362) hp h 0x9e29bc16c (by decide +kernel)
  have h := advance (base := 2432) (i := 363) hp h 0x9e216d (by decide +kernel)
  have h := advance (base := 2432) (i := 364) hp h 0x9e216e (by decide +kernel)
  have h := advance (base := 2432) (i := 365) hp h 0x9e216f (by decide +kernel)
  have h := advance (base := 2432) (i := 366) hp h 0x9e2170 (by decide +kernel)
  have h := advance (base := 2432) (i := 367) hp h 0x9e29bd171 (by decide +kernel)
  have h := advance (base := 2432) (i := 368) hp h 0x9db9ba172 (by decide +kernel)
  have h := advance (base := 2432) (i := 369) hp h 0x9db9f1173 (by decide +kernel)
  have h := advance (base := 2432) (i := 370) hp h 0x9db174 (by decide +kernel)
  have h := advance (base := 2432) (i := 371) hp h 0x9db175 (by decide +kernel)
  have h := advance (base := 2432) (i := 372) hp h 0x9db176 (by decide +kernel)
  have h := advance (base := 2432) (i := 373) hp h 0x9db177 (by decide +kernel)
  have h := advance (base := 2432) (i := 374) hp h 0x9db178 (by decide +kernel)
  have h := advance (base := 2432) (i := 375) hp h 0x9db179 (by decide +kernel)
  have h := advance (base := 2432) (i := 376) hp h 0x9de17a (by decide +kernel)
  have h := advance (base := 2432) (i := 377) hp h 0x9de9f117b (by decide +kernel)
  have h := advance (base := 2432) (i := 378) hp h 0x9de17c (by decide +kernel)
  have h := advance (base := 2432) (i := 379) hp h 0x9de17d (by decide +kernel)
  have h := advance (base := 2432) (i := 380) hp h 0x9de17e (by decide +kernel)
  have h := advance (base := 2432) (i := 381) hp h 0x9e017f (by decide +kernel)
  have h := advance (base := 2432) (i := 382) hp h 0x9e0180 (by decide +kernel)
  have h := advance (base := 2432) (i := 383) hp h 0x9e0181 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section384 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 384, Sat v (unpack (saved i))) :
    ∀ i < 408, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 384) hp h 0x9e0182 (by decide +kernel)
  have h := advance (base := 2432) (i := 385) hp h 0x9e09ba183 (by decide +kernel)
  have h := advance (base := 2432) (i := 386) hp h 0x9e0184 (by decide +kernel)
  have h := advance (base := 2432) (i := 387) hp h 0x9e0185 (by decide +kernel)
  have h := advance (base := 2432) (i := 388) hp h 0x9e0186 (by decide +kernel)
  have h := advance (base := 2432) (i := 389) hp h 0x9e0187 (by decide +kernel)
  have h := advance (base := 2432) (i := 390) hp h 0x9e0188 (by decide +kernel)
  have h := advance (base := 2432) (i := 391) hp h 0x9e2189 (by decide +kernel)
  have h := advance (base := 2432) (i := 392) hp h 0x9e218a (by decide +kernel)
  have h := advance (base := 2432) (i := 393) hp h 0x9e29ba18b (by decide +kernel)
  have h := advance (base := 2432) (i := 394) hp h 0x9e29f118c (by decide +kernel)
  have h := advance (base := 2432) (i := 395) hp h 0x9e218d (by decide +kernel)
  have h := advance (base := 2432) (i := 396) hp h 0x9e218e (by decide +kernel)
  have h := advance (base := 2432) (i := 397) hp h 0x9e218f (by decide +kernel)
  have h := advance (base := 2432) (i := 398) hp h 0x9ba190 (by decide +kernel)
  have h := advance (base := 2432) (i := 399) hp h 0x9f1191 (by decide +kernel)
  have h := advance (base := 2432) (i := 400) hp h 0x9f1192 (by decide +kernel)
  have h := advance (base := 2432) (i := 401) hp h 0x9e39bc193 (by decide +kernel)
  have h := advance (base := 2432) (i := 402) hp h 0x9e3194 (by decide +kernel)
  have h := advance (base := 2432) (i := 403) hp h 0x9e3195 (by decide +kernel)
  have h := advance (base := 2432) (i := 404) hp h 0x9e3196 (by decide +kernel)
  have h := advance (base := 2432) (i := 405) hp h 0x9e3197 (by decide +kernel)
  have h := advance (base := 2432) (i := 406) hp h 0x9e3198 (by decide +kernel)
  have h := advance (base := 2432) (i := 407) hp h 0x9e3199 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section408 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 408, Sat v (unpack (saved i))) :
    ∀ i < 432, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 408) hp h 0x9e319a (by decide +kernel)
  have h := advance (base := 2432) (i := 409) hp h 0x9e319b (by decide +kernel)
  have h := advance (base := 2432) (i := 410) hp h 0x9e39f119c (by decide +kernel)
  have h := advance (base := 2432) (i := 411) hp h 0x9e319d (by decide +kernel)
  have h := advance (base := 2432) (i := 412) hp h 0x9e319e (by decide +kernel)
  have h := advance (base := 2432) (i := 413) hp h 0x9e319f (by decide +kernel)
  have h := advance (base := 2432) (i := 414) hp h 0x9db9f11a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 415) hp h 0x9db1a1 (by decide +kernel)
  have h := advance (base := 2432) (i := 416) hp h 0x9db1a2 (by decide +kernel)
  have h := advance (base := 2432) (i := 417) hp h 0x9db1a3 (by decide +kernel)
  have h := advance (base := 2432) (i := 418) hp h 0x9db1a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 419) hp h 0x9db1a5 (by decide +kernel)
  have h := advance (base := 2432) (i := 420) hp h 0x9db1a6 (by decide +kernel)
  have h := advance (base := 2432) (i := 421) hp h 0x9db1a7 (by decide +kernel)
  have h := advance (base := 2432) (i := 422) hp h 0x9db1a8 (by decide +kernel)
  have h := advance (base := 2432) (i := 423) hp h 0x9de1a9 (by decide +kernel)
  have h := advance (base := 2432) (i := 424) hp h 0x9de1aa (by decide +kernel)
  have h := advance (base := 2432) (i := 425) hp h 0x9e01ab (by decide +kernel)
  have h := advance (base := 2432) (i := 426) hp h 0x9e01ac (by decide +kernel)
  have h := advance (base := 2432) (i := 427) hp h 0x9e01ad (by decide +kernel)
  have h := advance (base := 2432) (i := 428) hp h 0x9e01ae (by decide +kernel)
  have h := advance (base := 2432) (i := 429) hp h 0x9e01af (by decide +kernel)
  have h := advance (base := 2432) (i := 430) hp h 0x9e01b0 (by decide +kernel)
  have h := advance (base := 2432) (i := 431) hp h 0x9e01b1 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section432 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 432, Sat v (unpack (saved i))) :
    ∀ i < 456, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 432) hp h 0x9e01b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 433) hp h 0x9e01b3 (by decide +kernel)
  have h := advance (base := 2432) (i := 434) hp h 0x9e01b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 435) hp h 0x9e01b5 (by decide +kernel)
  have h := advance (base := 2432) (i := 436) hp h 0x9e01b6 (by decide +kernel)
  have h := advance (base := 2432) (i := 437) hp h 0x9e21b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 438) hp h 0x9e29f11b8 (by decide +kernel)
  have h := advance (base := 2432) (i := 439) hp h 0x9e21b9 (by decide +kernel)
  have h := advance (base := 2432) (i := 440) hp h 0x9e21ba (by decide +kernel)
  have h := advance (base := 2432) (i := 441) hp h 0x9e21bb (by decide +kernel)
  have h := advance (base := 2432) (i := 442) hp h 0x9e21bc (by decide +kernel)
  have h := advance (base := 2432) (i := 443) hp h 0x9e21bd (by decide +kernel)
  have h := advance (base := 2432) (i := 444) hp h 0x9e21be (by decide +kernel)
  have h := advance (base := 2432) (i := 445) hp h 0x9e39f11bf (by decide +kernel)
  have h := advance (base := 2432) (i := 446) hp h 0x9e31c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 447) hp h 0x9e31c1 (by decide +kernel)
  have h := advance (base := 2432) (i := 448) hp h 0x9e31c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 449) hp h 0x9e31c3 (by decide +kernel)
  have h := advance (base := 2432) (i := 450) hp h 0x9e31c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 451) hp h 0x9e31c5 (by decide +kernel)
  have h := advance (base := 2432) (i := 452) hp h 0x9f11c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 453) hp h 0x9ba1c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 454) hp h 0x9f11c8 (by decide +kernel)
  have h := advance (base := 2432) (i := 455) hp h 0x9e49bc1c9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section456 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 456, Sat v (unpack (saved i))) :
    ∀ i < 480, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 456) hp h 0x9e41ca (by decide +kernel)
  have h := advance (base := 2432) (i := 457) hp h 0x9e41cb (by decide +kernel)
  have h := advance (base := 2432) (i := 458) hp h 0x9e41cc (by decide +kernel)
  have h := advance (base := 2432) (i := 459) hp h 0x9e41cd (by decide +kernel)
  have h := advance (base := 2432) (i := 460) hp h 0x9e41ce (by decide +kernel)
  have h := advance (base := 2432) (i := 461) hp h 0x9e41cf (by decide +kernel)
  have h := advance (base := 2432) (i := 462) hp h 0x9e41d0 (by decide +kernel)
  have h := advance (base := 2432) (i := 463) hp h 0x9e41d1 (by decide +kernel)
  have h := advance (base := 2432) (i := 464) hp h 0x9e41d2 (by decide +kernel)
  have h := advance (base := 2432) (i := 465) hp h 0x9e41d3 (by decide +kernel)
  have h := advance (base := 2432) (i := 466) hp h 0x9e41d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 467) hp h 0x9e41d5 (by decide +kernel)
  have h := advance (base := 2432) (i := 468) hp h 0x9e49ba1d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 469) hp h 0x9e49f11d7 (by decide +kernel)
  have h := advance (base := 2432) (i := 470) hp h 0x9e49f11d8 (by decide +kernel)
  have h := advance (base := 2432) (i := 471) hp h 0x9e41d9 (by decide +kernel)
  have h := advance (base := 2432) (i := 472) hp h 0x9e41da (by decide +kernel)
  have h := advance (base := 2432) (i := 473) hp h 0x9e41db (by decide +kernel)
  have h := advance (base := 2432) (i := 474) hp h 0x9e41dc (by decide +kernel)
  have h := advance (base := 2432) (i := 475) hp h 0x9e41dd (by decide +kernel)
  have h := advance (base := 2432) (i := 476) hp h 0x9e41de (by decide +kernel)
  have h := advance (base := 2432) (i := 477) hp h 0x9e41df (by decide +kernel)
  have h := advance (base := 2432) (i := 478) hp h 0x9e41e0 (by decide +kernel)
  have h := advance (base := 2432) (i := 479) hp h 0x9e49bd1e1 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section480 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 480, Sat v (unpack (saved i))) :
    ∀ i < 504, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 480) hp h 0x9e49be1e2 (by decide +kernel)
  have h := advance (base := 2432) (i := 481) hp h 0x9e41e3 (by decide +kernel)
  have h := advance (base := 2432) (i := 482) hp h 0x9e41e4 (by decide +kernel)
  have h := advance (base := 2432) (i := 483) hp h 0x9db1e5 (by decide +kernel)
  have h := advance (base := 2432) (i := 484) hp h 0x9db1e6 (by decide +kernel)
  have h := advance (base := 2432) (i := 485) hp h 0x9db1e7 (by decide +kernel)
  have h := advance (base := 2432) (i := 486) hp h 0x9db1e8 (by decide +kernel)
  have h := advance (base := 2432) (i := 487) hp h 0x9db1e9 (by decide +kernel)
  have h := advance (base := 2432) (i := 488) hp h 0x9db1ea (by decide +kernel)
  have h := advance (base := 2432) (i := 489) hp h 0x9de9f11eb (by decide +kernel)
  have h := advance (base := 2432) (i := 490) hp h 0x9e01ec (by decide +kernel)
  have h := advance (base := 2432) (i := 491) hp h 0x9e01ed (by decide +kernel)
  have h := advance (base := 2432) (i := 492) hp h 0x9e01ee (by decide +kernel)
  have h := advance (base := 2432) (i := 493) hp h 0x9e01ef (by decide +kernel)
  have h := advance (base := 2432) (i := 494) hp h 0x9e01f0 (by decide +kernel)
  have h := advance (base := 2432) (i := 495) hp h 0x9e01f1 (by decide +kernel)
  have h := advance (base := 2432) (i := 496) hp h 0x9e01f2 (by decide +kernel)
  have h := advance (base := 2432) (i := 497) hp h 0x9e01f3 (by decide +kernel)
  have h := advance (base := 2432) (i := 498) hp h 0x9e01f4 (by decide +kernel)
  have h := advance (base := 2432) (i := 499) hp h 0x9e01f5 (by decide +kernel)
  have h := advance (base := 2432) (i := 500) hp h 0x9e01f6 (by decide +kernel)
  have h := advance (base := 2432) (i := 501) hp h 0x9e01f7 (by decide +kernel)
  have h := advance (base := 2432) (i := 502) hp h 0x9e21f8 (by decide +kernel)
  have h := advance (base := 2432) (i := 503) hp h 0x9e21f9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section504 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 504, Sat v (unpack (saved i))) :
    ∀ i < 528, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 504) hp h 0x9e29f11fa (by decide +kernel)
  have h := advance (base := 2432) (i := 505) hp h 0x9e21fb (by decide +kernel)
  have h := advance (base := 2432) (i := 506) hp h 0x9e21fc (by decide +kernel)
  have h := advance (base := 2432) (i := 507) hp h 0x9e21fd (by decide +kernel)
  have h := advance (base := 2432) (i := 508) hp h 0x9e21fe (by decide +kernel)
  have h := advance (base := 2432) (i := 509) hp h 0x9e21ff (by decide +kernel)
  have h := advance (base := 2432) (i := 510) hp h 0x9e2200 (by decide +kernel)
  have h := advance (base := 2432) (i := 511) hp h 0x9e2201 (by decide +kernel)
  have h := advance (base := 2432) (i := 512) hp h 0x9e39f1202 (by decide +kernel)
  have h := advance (base := 2432) (i := 513) hp h 0x9e3203 (by decide +kernel)
  have h := advance (base := 2432) (i := 514) hp h 0x9e3204 (by decide +kernel)
  have h := advance (base := 2432) (i := 515) hp h 0x9e3205 (by decide +kernel)
  have h := advance (base := 2432) (i := 516) hp h 0x9e3206 (by decide +kernel)
  have h := advance (base := 2432) (i := 517) hp h 0x9e3207 (by decide +kernel)
  have h := advance (base := 2432) (i := 518) hp h 0x9e3208 (by decide +kernel)
  have h := advance (base := 2432) (i := 519) hp h 0x9e4209 (by decide +kernel)
  have h := advance (base := 2432) (i := 520) hp h 0x9e420a (by decide +kernel)
  have h := advance (base := 2432) (i := 521) hp h 0x9e420b (by decide +kernel)
  have h := advance (base := 2432) (i := 522) hp h 0x9e420c (by decide +kernel)
  have h := advance (base := 2432) (i := 523) hp h 0x9e420d (by decide +kernel)
  have h := advance (base := 2432) (i := 524) hp h 0x9e420e (by decide +kernel)
  have h := advance (base := 2432) (i := 525) hp h 0x9e420f (by decide +kernel)
  have h := advance (base := 2432) (i := 526) hp h 0x9f1210 (by decide +kernel)
  have h := advance (base := 2432) (i := 527) hp h 0x9f1211 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section528 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 528, Sat v (unpack (saved i))) :
    ∀ i < 552, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 528) hp h 0x9f1212 (by decide +kernel)
  have h := advance (base := 2432) (i := 529) hp h 0x9f1213 (by decide +kernel)
  have h := advance (base := 2432) (i := 530) hp h 0x9f1214 (by decide +kernel)
  have h := advance (base := 2432) (i := 531) hp h 0x9e59bc215 (by decide +kernel)
  have h := advance (base := 2432) (i := 532) hp h 0x9e5216 (by decide +kernel)
  have h := advance (base := 2432) (i := 533) hp h 0x9e5217 (by decide +kernel)
  have h := advance (base := 2432) (i := 534) hp h 0x9e5218 (by decide +kernel)
  have h := advance (base := 2432) (i := 535) hp h 0x9e5219 (by decide +kernel)
  have h := advance (base := 2432) (i := 536) hp h 0x9e521a (by decide +kernel)
  have h := advance (base := 2432) (i := 537) hp h 0x9e521b (by decide +kernel)
  have h := advance (base := 2432) (i := 538) hp h 0x9e521c (by decide +kernel)
  have h := advance (base := 2432) (i := 539) hp h 0x9e521d (by decide +kernel)
  have h := advance (base := 2432) (i := 540) hp h 0x9e521e (by decide +kernel)
  have h := advance (base := 2432) (i := 541) hp h 0x9e521f (by decide +kernel)
  have h := advance (base := 2432) (i := 542) hp h 0x9e5220 (by decide +kernel)
  have h := advance (base := 2432) (i := 543) hp h 0x9e5221 (by decide +kernel)
  have h := advance (base := 2432) (i := 544) hp h 0x9e59ba222 (by decide +kernel)
  have h := advance (base := 2432) (i := 545) hp h 0x9e59ba223 (by decide +kernel)
  have h := advance (base := 2432) (i := 546) hp h 0x9e59f1224 (by decide +kernel)
  have h := advance (base := 2432) (i := 547) hp h 0x9e59f1225 (by decide +kernel)
  have h := advance (base := 2432) (i := 548) hp h 0x9e59f1226 (by decide +kernel)
  have h := advance (base := 2432) (i := 549) hp h 0x9e5227 (by decide +kernel)
  have h := advance (base := 2432) (i := 550) hp h 0x9e5228 (by decide +kernel)
  have h := advance (base := 2432) (i := 551) hp h 0x9e5229 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section552 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 552, Sat v (unpack (saved i))) :
    ∀ i < 576, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 552) hp h 0x9e522a (by decide +kernel)
  have h := advance (base := 2432) (i := 553) hp h 0x9e522b (by decide +kernel)
  have h := advance (base := 2432) (i := 554) hp h 0x9e522c (by decide +kernel)
  have h := advance (base := 2432) (i := 555) hp h 0x9e522d (by decide +kernel)
  have h := advance (base := 2432) (i := 556) hp h 0x9e522e (by decide +kernel)
  have h := advance (base := 2432) (i := 557) hp h 0x9e522f (by decide +kernel)
  have h := advance (base := 2432) (i := 558) hp h 0x9e5230 (by decide +kernel)
  have h := advance (base := 2432) (i := 559) hp h 0x9e5231 (by decide +kernel)
  have h := advance (base := 2432) (i := 560) hp h 0x9e5232 (by decide +kernel)
  have h := advance (base := 2432) (i := 561) hp h 0x9e5233 (by decide +kernel)
  have h := advance (base := 2432) (i := 562) hp h 0x9e5234 (by decide +kernel)
  have h := advance (base := 2432) (i := 563) hp h 0x9e5235 (by decide +kernel)
  have h := advance (base := 2432) (i := 564) hp h 0x9e59be236 (by decide +kernel)
  have h := advance (base := 2432) (i := 565) hp h 0x9e59bf237 (by decide +kernel)
  have h := advance (base := 2432) (i := 566) hp h 0x9e5238 (by decide +kernel)
  have h := advance (base := 2432) (i := 567) hp h 0x9e5239 (by decide +kernel)
  have h := advance (base := 2432) (i := 568) hp h 0x9e523a (by decide +kernel)
  have h := advance (base := 2432) (i := 569) hp h 0x9e523b (by decide +kernel)
  have h := advance (base := 2432) (i := 570) hp h 0x9e523c (by decide +kernel)
  have h := advance (base := 2432) (i := 571) hp h 0x9e523d (by decide +kernel)
  have h := advance (base := 2432) (i := 572) hp h 0x9e523e (by decide +kernel)
  have h := advance (base := 2432) (i := 573) hp h 0x9f123f (by decide +kernel)
  have h := advance (base := 2432) (i := 574) hp h 0x9e69bc240 (by decide +kernel)
  have h := advance (base := 2432) (i := 575) hp h 0x9e6241 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section576 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 576, Sat v (unpack (saved i))) :
    ∀ i < 600, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 576) hp h 0x9e6242 (by decide +kernel)
  have h := advance (base := 2432) (i := 577) hp h 0x9e6243 (by decide +kernel)
  have h := advance (base := 2432) (i := 578) hp h 0x9e6244 (by decide +kernel)
  have h := advance (base := 2432) (i := 579) hp h 0x9e6245 (by decide +kernel)
  have h := advance (base := 2432) (i := 580) hp h 0x9e6246 (by decide +kernel)
  have h := advance (base := 2432) (i := 581) hp h 0x9e6247 (by decide +kernel)
  have h := advance (base := 2432) (i := 582) hp h 0x9e6248 (by decide +kernel)
  have h := advance (base := 2432) (i := 583) hp h 0x9e6249 (by decide +kernel)
  have h := advance (base := 2432) (i := 584) hp h 0x9e624a (by decide +kernel)
  have h := advance (base := 2432) (i := 585) hp h 0x9e69ba24b (by decide +kernel)
  have h := advance (base := 2432) (i := 586) hp h 0x9e69f124c (by decide +kernel)
  have h := advance (base := 2432) (i := 587) hp h 0x9e69f124d (by decide +kernel)
  have h := advance (base := 2432) (i := 588) hp h 0x9e69f124e (by decide +kernel)
  have h := advance (base := 2432) (i := 589) hp h 0x9e624f (by decide +kernel)
  have h := advance (base := 2432) (i := 590) hp h 0x9e6250 (by decide +kernel)
  have h := advance (base := 2432) (i := 591) hp h 0x9e6251 (by decide +kernel)
  have h := advance (base := 2432) (i := 592) hp h 0x9e6252 (by decide +kernel)
  have h := advance (base := 2432) (i := 593) hp h 0x9e6253 (by decide +kernel)
  have h := advance (base := 2432) (i := 594) hp h 0x9e6254 (by decide +kernel)
  have h := advance (base := 2432) (i := 595) hp h 0x9e6255 (by decide +kernel)
  have h := advance (base := 2432) (i := 596) hp h 0x9e6256 (by decide +kernel)
  have h := advance (base := 2432) (i := 597) hp h 0x9e6257 (by decide +kernel)
  have h := advance (base := 2432) (i := 598) hp h 0x9e6258 (by decide +kernel)
  have h := advance (base := 2432) (i := 599) hp h 0x9e6259 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section600 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 600, Sat v (unpack (saved i))) :
    ∀ i < 624, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 600) hp h 0x9e625a (by decide +kernel)
  have h := advance (base := 2432) (i := 601) hp h 0x9e625b (by decide +kernel)
  have h := advance (base := 2432) (i := 602) hp h 0x9e625c (by decide +kernel)
  have h := advance (base := 2432) (i := 603) hp h 0x9e625d (by decide +kernel)
  have h := advance (base := 2432) (i := 604) hp h 0x9e625e (by decide +kernel)
  have h := advance (base := 2432) (i := 605) hp h 0x9e625f (by decide +kernel)
  have h := advance (base := 2432) (i := 606) hp h 0x9e6260 (by decide +kernel)
  have h := advance (base := 2432) (i := 607) hp h 0x9e6261 (by decide +kernel)
  have h := advance (base := 2432) (i := 608) hp h 0x9e69c0262 (by decide +kernel)
  have h := advance (base := 2432) (i := 609) hp h 0x9e6263 (by decide +kernel)
  have h := advance (base := 2432) (i := 610) hp h 0x9e6264 (by decide +kernel)
  have h := advance (base := 2432) (i := 611) hp h 0x9e6265 (by decide +kernel)
  have h := advance (base := 2432) (i := 612) hp h 0x9e6266 (by decide +kernel)
  have h := advance (base := 2432) (i := 613) hp h 0x9e6267 (by decide +kernel)
  have h := advance (base := 2432) (i := 614) hp h 0x9e6268 (by decide +kernel)
  have h := advance (base := 2432) (i := 615) hp h 0x9e6269 (by decide +kernel)
  have h := advance (base := 2432) (i := 616) hp h 0x9e626a (by decide +kernel)
  have h := advance (base := 2432) (i := 617) hp h 0x9e626b (by decide +kernel)
  have h := advance (base := 2432) (i := 618) hp h 0x9e626c (by decide +kernel)
  have h := advance (base := 2432) (i := 619) hp h 0x9e626d (by decide +kernel)
  have h := advance (base := 2432) (i := 620) hp h 0x9e626e (by decide +kernel)
  have h := advance (base := 2432) (i := 621) hp h 0x9e726f (by decide +kernel)
  have h := advance (base := 2432) (i := 622) hp h 0x9e7270 (by decide +kernel)
  have h := advance (base := 2432) (i := 623) hp h 0x9e7271 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section624 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 624, Sat v (unpack (saved i))) :
    ∀ i < 648, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 624) hp h 0x9e7272 (by decide +kernel)
  have h := advance (base := 2432) (i := 625) hp h 0x9e7273 (by decide +kernel)
  have h := advance (base := 2432) (i := 626) hp h 0x9e7274 (by decide +kernel)
  have h := advance (base := 2432) (i := 627) hp h 0x9e7275 (by decide +kernel)
  have h := advance (base := 2432) (i := 628) hp h 0x9e7276 (by decide +kernel)
  have h := advance (base := 2432) (i := 629) hp h 0x9e7277 (by decide +kernel)
  have h := advance (base := 2432) (i := 630) hp h 0x9e7278 (by decide +kernel)
  have h := advance (base := 2432) (i := 631) hp h 0x9e7279 (by decide +kernel)
  have h := advance (base := 2432) (i := 632) hp h 0x9e727a (by decide +kernel)
  have h := advance (base := 2432) (i := 633) hp h 0x9e727b (by decide +kernel)
  have h := advance (base := 2432) (i := 634) hp h 0x9e79f127c (by decide +kernel)
  have h := advance (base := 2432) (i := 635) hp h 0x9e79f127d (by decide +kernel)
  have h := advance (base := 2432) (i := 636) hp h 0x9e79f127e (by decide +kernel)
  have h := advance (base := 2432) (i := 637) hp h 0x9e727f (by decide +kernel)
  have h := advance (base := 2432) (i := 638) hp h 0x9e7280 (by decide +kernel)
  have h := advance (base := 2432) (i := 639) hp h 0x9e7281 (by decide +kernel)
  have h := advance (base := 2432) (i := 640) hp h 0x9e7282 (by decide +kernel)
  have h := advance (base := 2432) (i := 641) hp h 0x9e7283 (by decide +kernel)
  have h := advance (base := 2432) (i := 642) hp h 0x9e7284 (by decide +kernel)
  have h := advance (base := 2432) (i := 643) hp h 0x9e7285 (by decide +kernel)
  have h := advance (base := 2432) (i := 644) hp h 0x9e7286 (by decide +kernel)
  have h := advance (base := 2432) (i := 645) hp h 0x9e7287 (by decide +kernel)
  have h := advance (base := 2432) (i := 646) hp h 0x9e7288 (by decide +kernel)
  have h := advance (base := 2432) (i := 647) hp h 0x9e7289 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section648 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 648, Sat v (unpack (saved i))) :
    ∀ i < 672, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 648) hp h 0x9e728a (by decide +kernel)
  have h := advance (base := 2432) (i := 649) hp h 0x9e728b (by decide +kernel)
  have h := advance (base := 2432) (i := 650) hp h 0x9e728c (by decide +kernel)
  have h := advance (base := 2432) (i := 651) hp h 0x9e728d (by decide +kernel)
  have h := advance (base := 2432) (i := 652) hp h 0x9e728e (by decide +kernel)
  have h := advance (base := 2432) (i := 653) hp h 0x9e728f (by decide +kernel)
  have h := advance (base := 2432) (i := 654) hp h 0x9e7290 (by decide +kernel)
  have h := advance (base := 2432) (i := 655) hp h 0x9e7291 (by decide +kernel)
  have h := advance (base := 2432) (i := 656) hp h 0x9e7292 (by decide +kernel)
  have h := advance (base := 2432) (i := 657) hp h 0x9e7293 (by decide +kernel)
  have h := advance (base := 2432) (i := 658) hp h 0x9e7294 (by decide +kernel)
  have h := advance (base := 2432) (i := 659) hp h 0x9e7295 (by decide +kernel)
  have h := advance (base := 2432) (i := 660) hp h 0x9e7296 (by decide +kernel)
  have h := advance (base := 2432) (i := 661) hp h 0x9e7297 (by decide +kernel)
  have h := advance (base := 2432) (i := 662) hp h 0x9e7298 (by decide +kernel)
  have h := advance (base := 2432) (i := 663) hp h 0x9e7299 (by decide +kernel)
  have h := advance (base := 2432) (i := 664) hp h 0x9e729a (by decide +kernel)
  have h := advance (base := 2432) (i := 665) hp h 0x9e729b (by decide +kernel)
  have h := advance (base := 2432) (i := 666) hp h 0x9e729c (by decide +kernel)
  have h := advance (base := 2432) (i := 667) hp h 0x9be29d (by decide +kernel)
  have h := advance (base := 2432) (i := 668) hp h 0x9be29e (by decide +kernel)
  have h := advance (base := 2432) (i := 669) hp h 0x9bd29f (by decide +kernel)
  have h := advance (base := 2432) (i := 670) hp h 0x9dd2a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 671) hp h 0x9df2a1 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section672 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 672, Sat v (unpack (saved i))) :
    ∀ i < 696, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 672) hp h 0x9df2a2 (by decide +kernel)
  have h := advance (base := 2432) (i := 673) hp h 0x9df2a3 (by decide +kernel)
  have h := advance (base := 2432) (i := 674) hp h 0x9be2a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 675) hp h 0x9bf2a5 (by decide +kernel)
  have h := advance (base := 2432) (i := 676) hp h 0x9be2a6 (by decide +kernel)
  have h := advance (base := 2432) (i := 677) hp h 0x9bd2a7 (by decide +kernel)
  have h := advance (base := 2432) (i := 678) hp h 0x9c02a8 (by decide +kernel)
  have h := advance (base := 2432) (i := 679) hp h 0x9c02a9 (by decide +kernel)
  have h := advance (base := 2432) (i := 680) hp h 0x9bf2aa (by decide +kernel)
  have h := advance (base := 2432) (i := 681) hp h 0x9bd2ab (by decide +kernel)
  have h := advance (base := 2432) (i := 682) hp h 0x9bf2ac (by decide +kernel)
  have h := advance (base := 2432) (i := 683) hp h 0x9bd2ad (by decide +kernel)
  have h := advance (base := 2432) (i := 684) hp h 0x9be2ae (by decide +kernel)
  have h := advance (base := 2432) (i := 685) hp h 0x9c12af (by decide +kernel)
  have h := advance (base := 2432) (i := 686) hp h 0x9bd2b0 (by decide +kernel)
  have h := advance (base := 2432) (i := 687) hp h 0x9bf2b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 688) hp h 0x192b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 689) hp h 0x192b3 (by decide +kernel)
  have h := advance (base := 2432) (i := 690) hp h 0x192b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 691) hp h 0x192b5 (by decide +kernel)
  have h := advance (base := 2432) (i := 692) hp h 0x192b6 (by decide +kernel)
  have h := advance (base := 2432) (i := 693) hp h 0x192b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 694) hp h 0x192b8 (by decide +kernel)
  have h := advance (base := 2432) (i := 695) hp h 0x192b9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section696 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 696, Sat v (unpack (saved i))) :
    ∀ i < 720, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 696) hp h 0x192ba (by decide +kernel)
  have h := advance (base := 2432) (i := 697) hp h 0x192bb (by decide +kernel)
  have h := advance (base := 2432) (i := 698) hp h 0x192bc (by decide +kernel)
  have h := advance (base := 2432) (i := 699) hp h 0x192bd (by decide +kernel)
  have h := advance (base := 2432) (i := 700) hp h 0x192be (by decide +kernel)
  have h := advance (base := 2432) (i := 701) hp h 0x192bf (by decide +kernel)
  have h := advance (base := 2432) (i := 702) hp h 0x9bf2c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 703) hp h 0x9be2c1 (by decide +kernel)
  have h := advance (base := 2432) (i := 704) hp h 0x9bd2c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 705) hp h 0x9be2c3 (by decide +kernel)
  have h := advance (base := 2432) (i := 706) hp h 0x9bd2c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 707) hp h 0x9bd2c5 (by decide +kernel)
  have h := advance (base := 2432) (i := 708) hp h 0x9bd2c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 709) hp h 0x9c02c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 710) hp h 0x9be2c8 (by decide +kernel)
  have h := advance (base := 2432) (i := 711) hp h 0x9c02c9 (by decide +kernel)
  have h := advance (base := 2432) (i := 712) hp h 0x9be2ca (by decide +kernel)
  have h := advance (base := 2432) (i := 713) hp h 0x9bf2cb (by decide +kernel)
  have h := advance (base := 2432) (i := 714) hp h 0x9bd2cc (by decide +kernel)
  have h := advance (base := 2432) (i := 715) hp h 0x9c02cd (by decide +kernel)
  have h := advance (base := 2432) (i := 716) hp h 0x9bd2ce (by decide +kernel)
  have h := advance (base := 2432) (i := 717) hp h 0x9bf2cf (by decide +kernel)
  have h := advance (base := 2432) (i := 718) hp h 0x9bd2d0 (by decide +kernel)
  have h := advance (base := 2432) (i := 719) hp h 0x9be2d1 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section720 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 720, Sat v (unpack (saved i))) :
    ∀ i < 744, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 720) hp h 0x9be2d2 (by decide +kernel)
  have h := advance (base := 2432) (i := 721) hp h 0x9be2d3 (by decide +kernel)
  have h := advance (base := 2432) (i := 722) hp h 0x9bf2d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 723) hp h 0x9bd2d5 (by decide +kernel)
  have h := advance (base := 2432) (i := 724) hp h 0x9bd2d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 725) hp h 0x9bf2d7 (by decide +kernel)
  have h := advance (base := 2432) (i := 726) hp h 0x9bd2d8 (by decide +kernel)
  have h := advance (base := 2432) (i := 727) hp h 0x9bd2d9 (by decide +kernel)
  have h := advance (base := 2432) (i := 728) hp h 0x9be2da (by decide +kernel)
  have h := advance (base := 2432) (i := 729) hp h 0x9bf2db (by decide +kernel)
  have h := advance (base := 2432) (i := 730) hp h 0x9bd2dc (by decide +kernel)
  have h := advance (base := 2432) (i := 731) hp h 0x9bd2dd (by decide +kernel)
  have h := advance (base := 2432) (i := 732) hp h 0x9be2de (by decide +kernel)
  have h := advance (base := 2432) (i := 733) hp h 0x9bd2df (by decide +kernel)
  have h := advance (base := 2432) (i := 734) hp h 0x9bf2e0 (by decide +kernel)
  have h := advance (base := 2432) (i := 735) hp h 0x9bd2e1 (by decide +kernel)
  have h := advance (base := 2432) (i := 736) hp h 0x9be2e2 (by decide +kernel)
  have h := advance (base := 2432) (i := 737) hp h 0x9bf2e3 (by decide +kernel)
  have h := advance (base := 2432) (i := 738) hp h 0x9be2e4 (by decide +kernel)
  have h := advance (base := 2432) (i := 739) hp h 0x9bf2e5 (by decide +kernel)
  have h := advance (base := 2432) (i := 740) hp h 0x9c02e6 (by decide +kernel)
  have h := advance (base := 2432) (i := 741) hp h 0x9bf2e7 (by decide +kernel)
  have h := advance (base := 2432) (i := 742) hp h 0x9c02e8 (by decide +kernel)
  have h := advance (base := 2432) (i := 743) hp h 0x9c02e9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section744 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 744, Sat v (unpack (saved i))) :
    ∀ i < 768, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 744) hp h 0x9bf2ea (by decide +kernel)
  have h := advance (base := 2432) (i := 745) hp h 0x9be2eb (by decide +kernel)
  have h := advance (base := 2432) (i := 746) hp h 0x9be2ec (by decide +kernel)
  have h := advance (base := 2432) (i := 747) hp h 0x9bf2ed (by decide +kernel)
  have h := advance (base := 2432) (i := 748) hp h 0xbd7a4d9b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 749) hp h 0x2f02efc3aa60bbcaa42eec61c6d (by decide +kernel)
  have h := advance (base := 2432) (i := 750) hp h 0xc3ac36c382f92f82f72f69f22f5c422f4a852f32f29cf9c2aea2f1 (by decide +kernel)
  have h := advance (base := 2432) (i := 751) hp h 0x9db2fb2faa3da8d (by decide +kernel)
  have h := advance (base := 2432) (i := 752) hp h 0xbacae2302301300bdd2ffc702fe2fdbc6a8d2fc (by decide +kernel)
  have h := advance (base := 2432) (i := 753) hp h 0x9df3049f4a93b91a43303301 (by decide +kernel)
  have h := advance (base := 2432) (i := 754) hp h 0x9e59c0314ba4313a0531231131030fa0f30e30da6fc6fc6d30cc5d30bc6030a2f7a01309bba3083079c2306c729b2305bacc71301aebbdd2ff (by decide +kernel)
  have h := advance (base := 2432) (i := 755) hp h 0x3162fc315bc6 (by decide +kernel)
  have h := advance (base := 2432) (i := 756) hp h 0x9f0c3a320c36bad9c6bb631f9c431ec4231dae2a219f89d331c300bb031b31a319318aeec749eca8d3172fd (by decide +kernel)
  have h := advance (base := 2432) (i := 757) hp h 0x9eaa8d322321 (by decide +kernel)
  have h := advance (base := 2432) (i := 758) hp h 0x9f09bd9db3333323319f2bad3059c6330c6d9cdc37c3a32f320b6ea0ac75ba332e9979c232d32c2f132ba85ab432aae93299cf328aea327326319325ae7c76316324323bc3 (by decide +kernel)
  have h := advance (base := 2432) (i := 759) hp h 0x9ba9f0332337c779b29f4336335334320 (by decide +kernel)
  have h := advance (base := 2432) (i := 760) hp h 0x9ae9b2339990a93c6da1aa47330338 (by decide +kernel)
  have h := advance (base := 2432) (i := 761) hp h 0x3409c2c389f2a9ea26a2933f30533e33d33c33b33a (by decide +kernel)
  have h := advance (base := 2432) (i := 762) hp h 0x9f09dbc6dc389cd32034f33d34e33b34d34c31934b34a349a75a7e348347346345c76bb03249d3bc3344343bda342341add (by decide +kernel)
  have h := advance (base := 2432) (i := 763) hp h 0xba1bb2bdd32d350 (by decide +kernel)
  have h := advance (base := 2432) (i := 764) hp h 0x9f0c7c332331320b6ec799f2bad3029c69c2330bcdc6da3b99fc37351c7bc7a (by decide +kernel)
  have h := advance (base := 2432) (i := 765) hp h 0x332310353314311312ba4c73c78c7d352c3a330c6d (by decide +kernel)
  have h := advance (base := 2432) (i := 766) hp h 0x9f19f0356320355c3a354c6d (by decide +kernel)
  have h := advance (base := 2432) (i := 767) hp h 0x9f0bdf32f359afb9f2358357a9534b (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section768 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 768, Sat v (unpack (saved i))) :
    ∀ i < 792, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 768) hp h 0x9de35da869cf35c35baea35a2f2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 769) hp h 0xc7fbd23669cdc37c39365a65a7099a364c80363362a62be9aa5aa4361360c422f432e9c2c8135f35e (by decide +kernel)
  have h := advance (base := 2432) (i := 770) hp h 0xbdf358367a939b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 771) hp h 0x9eda8d369368 (by decide +kernel)
  have h := advance (base := 2432) (i := 772) hp h 0x36d36cb1db1c9c336b36a (by decide +kernel)
  have h := advance (base := 2432) (i := 773) hp h 0x9df9f0c82377c6d376354375374355373c43372af2b0bc833713649f5b129b2c842faad7bc837036fc85beb36ead8aab (by decide +kernel)
  have h := advance (base := 2432) (i := 774) hp h 0x9df37c9c23049c7c13bd5b0d37b37a379aaba953789ac (by decide +kernel)
  have h := advance (base := 2432) (i := 775) hp h 0x9df9c737c9c230437dc879b29f4a93b11a4837b (by decide +kernel)
  have h := advance (base := 2432) (i := 776) hp h 0xa3532ea44c423819d338037f37ead0361 (by decide +kernel)
  have h := advance (base := 2432) (i := 777) hp h 0x9bd37d387c899c235bc81386385a4faa4384383382 (by decide +kernel)
  have h := advance (base := 2432) (i := 778) hp h 0xa08388ae533d349 (by decide +kernel)
  have h := advance (base := 2432) (i := 779) hp h 0x38a303389c8a9f2 (by decide +kernel)
  have h := advance (base := 2432) (i := 780) hp h 0x38e38dbc338c38bae7316 (by decide +kernel)
  have h := advance (base := 2432) (i := 781) hp h 0x9dba869cf39535c35bc81386329aeaab5394393392391c8d9eaa8d39038f (by decide +kernel)
  have h := advance (base := 2432) (i := 782) hp h 0x9eca8d397396 (by decide +kernel)
  have h := advance (base := 2432) (i := 783) hp h 0x9df9e29f0a869cfc6dc3732fc8bc8c39d9fe9f49b237936e39c39b39a38a303c8e9c232ea44ab0ae2c423813999d3361b05392c8f38dc74398aee (by decide +kernel)
  have h := advance (base := 2432) (i := 784) hp h 0x9f09dfc6dc3732f38aa8639ba5439ab0339fc90adc32831cae9c4239e (by decide +kernel)
  have h := advance (base := 2432) (i := 785) hp h 0xc422f432ec819c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 786) hp h 0x9f0a869cfc6dc3732fc8b37d30539d38abddba332e9979c232d35cc8eae6 (by decide +kernel)
  have h := advance (base := 2432) (i := 787) hp h 0x9f0a869cfc6dc3732fc8b37da9330539d9fec923619d39b238abce31cbd83923a33a2c939c4bd4ae23813a1c8fc74aee9b4398a943a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 788) hp h 0x9f0c88a70be43549c6c6dc37c3932fc91a9534bc9439fb033a439aa9a (by decide +kernel)
  have h := advance (base := 2432) (i := 789) hp h 0x9f09dfbb932fb0339a39ba9aa953a434b (by decide +kernel)
  have h := advance (base := 2432) (i := 790) hp h 0x9db9b2c6da9aa9e3b33b23b13b03af3aea76a7f3adbe6bdbadc3473ac3ab3aa3a9a8d3463a838dbdabc3a9d3a73a63a5add (by decide +kernel)
  have h := advance (base := 2432) (i := 791) hp h 0x3a838dbc33a73a6add342 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section792 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 792, Sat v (unpack (saved i))) :
    ∀ i < 816, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 792) hp h 0x9f09dbc6dc37c9639fc3fbb93bc3bb3bac393b932fb1b99732dbb6a93a9536034bc97a5439a3b8b04b06ae93af3ae3ab3b73b0ae6be63b6a5ca7faa43473ac3a93b5bd8bda9d3c6ac989eaa8d3b438f (by decide +kernel)
  have h := advance (base := 2432) (i := 793) hp h 0x9f09dfa089db9de3c5c6dc393b9331c3732f3bbc3fb1b99732d3323c43bac963c339f3c2c9939ba5439a3b8b04ae93af3ae3b0ae6be63c1a5ca7f3c0aa43473ac3bf3a93b63be37f3bd9d3c98c6a9eaa8d3b438f (by decide +kernel)
  have h := advance (base := 2432) (i := 794) hp h 0x9be9c6a363c89d33c79ffad0a933c637f (by decide +kernel)
  have h := advance (base := 2432) (i := 795) hp h 0x9f2a933caa483c9c5f (by decide +kernel)
  have h := advance (base := 2432) (i := 796) hp h 0x9e39f09d09c6c3732f3cca0db1c3cb36bc9bc9c9b2bd5b1d36a9c3 (by decide +kernel)
  have h := advance (base := 2432) (i := 797) hp h 0x9e59f03313c43c533230fc86c95c3fc6dc37c3a32f320bd2c9a9c6a70c43c9d3cf3b0a6c3ce3cdbd5 (by decide +kernel)
  have h := advance (base := 2432) (i := 798) hp h 0xb12ad72fabc83d0 (by decide +kernel)
  have h := advance (base := 2432) (i := 799) hp h 0x9e59df3323c53313c430fc863d7c95c3fb1bc9e35437530b9c7c433d637b3d53d4c83af23d3b923d29f59b2b1d9c336a36b3d1c9f9eda8db8f368 (by decide +kernel)
  have h := advance (base := 2432) (i := 800) hp h 0x9f09e29db3e3c373e232f3e1ae9ae13e02fd3df3de3ddc29c923dc9c23479d33963db3daaf63d9a2c3d8acc392 (by decide +kernel)
  have h := advance (base := 2432) (i := 801) hp h 0x35430b3e4 (by decide +kernel)
  have h := advance (base := 2432) (i := 802) hp h 0xaf2ca2c6dc35ca13d2 (by decide +kernel)
  have h := advance (base := 2432) (i := 803) hp h 0x9e09db9df9c73e8af53e79b2347a93a97a593e63e5 (by decide +kernel)
  have h := advance (base := 2432) (i := 804) hp h 0x9f23ea9c23e93dba2cacc (by decide +kernel)
  have h := advance (base := 2432) (i := 805) hp h 0x9db3ee3ed35b3ec3eb3d9 (by decide +kernel)
  have h := advance (base := 2432) (i := 806) hp h 0x9df9db9d09f2a93a973f139b3e6a4f3e539aa59347ca5ca63b0b073f03ef3ac3d9acfa2b (by decide +kernel)
  have h := advance (base := 2432) (i := 807) hp h 0x9f09db9cd3213e79d0c3732f3e33f7aea3923f638b3ac3d9af83f53f43b0c8bca63f3ae73f2 (by decide +kernel)
  have h := advance (base := 2432) (i := 808) hp h 0x9dbca43e33e29cd321ca83f89c2c923db9d33d9af638b392 (by decide +kernel)
  have h := advance (base := 2432) (i := 809) hp h 0x9dbca4a709c63e33e2bb63fa3f9ca79b2c05ca9347329a59c29a9f2fd3b3ae23ac9c2af83953b0 (by decide +kernel)
  have h := advance (base := 2432) (i := 810) hp h 0xcaaa5fbe8aa43ac (by decide +kernel)
  have h := advance (base := 2432) (i := 811) hp h 0x9db3b5389bda3fd3a73fc3fb (by decide +kernel)
  have h := advance (base := 2432) (i := 812) hp h 0x9f09db3e3af2ca2c6d9cdc37c39c3a3e232f3b9320405ca3af3af4bd29a13c34043c2403ca4402401caba5da803a93479cf32138fa8540032d3ffaf7aa8cac9f2acc3f13fb3fe (by decide +kernel)
  have h := advance (base := 2432) (i := 813) hp h 0x9f09dbc2b3473aaa5dbbbc4340caa4ad6402a7035440b3ff40a4099c6c6daa8a85a86c37c39c3a3a932dc963b9320b06b04bd23af4043c34084033c2407406398cac9f2acc3f13fb3fe (by decide +kernel)
  have h := advance (base := 2432) (i := 814) hp h 0xa939f239838c40e30340dc8b (by decide +kernel)
  have h := advance (base := 2432) (i := 815) hp h 0x9f09e29dba939f2aa43acc3732f33d41339ccaf41240641140741040f36e3cdc3fa41 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section816 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 816, Sat v (unpack (saved i))) :
    ∀ i < 840, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 816) hp h 0x9f09dba979f49f2c3732f9d0cb0416415c9231c407406398ca53f1414ca6 (by decide +kernel)
  have h := advance (base := 2432) (i := 817) hp h 0x9f09dbc3732f9d09f2a97cb14183d9accca53ea3ef3eba2c4173b035b (by decide +kernel)
  have h := advance (base := 2432) (i := 818) hp h 0xae3aea4103b839e9c3c42b1d9d3c3fb0e36e (by decide +kernel)
  have h := advance (base := 2432) (i := 819) hp h 0x3dba219af39841a419 (by decide +kernel)
  have h := advance (base := 2432) (i := 820) hp h 0x9f03f53f4c3732f9cca54a8641cc8b3f337936eb0cb0d31c9c69c8adc41b39a401a4fcb49c23f7ca6c8d9e9 (by decide +kernel)
  have h := advance (base := 2432) (i := 821) hp h 0x9f09dbc3732fa549d09b2cb32f23923f62f438b3ac3d93f5cb53bbc3fa419c33b8ae940f349adcb0739a9c640ea229af39841a419 (by decide +kernel)
  have h := advance (base := 2432) (i := 822) hp h 0x9b93989e938d (by decide +kernel)
  have h := advance (base := 2432) (i := 823) hp h 0x9f09bd9dba93a41a979f2331422332c6ec7e3c43c5421ca0cad368c2b3473aaa54420cae9d0c37c3932f3b93cd41f40f403adccb238532c3493ef3d9cb73f140e41441e9c69ce41dca7 (by decide +kernel)
  have h := advance (base := 2432) (i := 824) hp h 0x35442430bca2423b92afac83 (by decide +kernel)
  have h := advance (base := 2432) (i := 825) hp h 0x9db9f0331422332c6ec7e3c43c5421ca0cad368c2b3473aaa549f5a93cb9c6dc37cb832f9c2c3fca5aafc9236ecb7b0cadc31c (by decide +kernel)
  have h := advance (base := 2432) (i := 826) hp h 0x9db9f0cba331422332c6ec7e3c43c5421ca0cad368c2b3473aaa54420cae9d04289ccc39c3a4273b9320cb6bd24033d2404426425c35b049ea40f39a316adc9c6b16cb7 (by decide +kernel)
  have h := advance (base := 2432) (i := 827) hp h 0x3013d2a43ba69c336b429 (by decide +kernel)
  have h := advance (base := 2432) (i := 828) hp h 0x9f030b42b32f3b9cbcbd13d342a9c4b1baafc3f37a (by decide +kernel)
  have h := advance (base := 2432) (i := 829) hp h 0x9db4214223c43313c5332c6ec7eca0428cad420368caecbbc6dc62ca2cb99d9b0bbdf42e3d93f5cbd42d42ca3e2fb (by decide +kernel)
  have h := advance (base := 2432) (i := 830) hp h 0x9c0cbe43630b435b3e30c3c2ca2cb9af2b0bb579f54349b2433c413d23d39c4b1dae2302432410431b5f36e43042faebc70 (by decide +kernel)
  have h := advance (base := 2432) (i := 831) hp h 0x9db4382fb437a3f (by decide +kernel)
  have h := advance (base := 2432) (i := 832) hp h 0xb5baafc40439 (by decide +kernel)
  have h := advance (base := 2432) (i := 833) hp h 0x9e59c09df9dbcbe30f377c6d37630c43644544430bc60c6144330a4359d6442a01b1fb37309441b909eecbf311312c2d440bba3a83d93f543f43e43d9f69b2cc0cc19c243c43b43a (by decide +kernel)
  have h := advance (base := 2432) (i := 834) hp h 0x9b4318447446 (by decide +kernel)
  have h := advance (base := 2432) (i := 835) hp h 0x9db44f44e44644d40744c9eba5f44b44a449448 (by decide +kernel)
  have h := advance (base := 2432) (i := 836) hp h 0x4524514503c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 837) hp h 0xa5f4533fb3fe (by decide +kernel)
  have h := advance (base := 2432) (i := 838) hp h 0x9e99eacc69d1459aea3923f645840a45745644944b4553ec454 (by decide +kernel)
  have h := advance (base := 2432) (i := 839) hp h 0x9f09df39b46a469353468cc2311c364673129c233fae99c3a53c38466cbe465310464adc463cc34624614149c9c3e46045fb2db2e45e403cc4cc745daddae7b2a45c45445bb3045a43e3b53f6449b2934840a (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section840 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 840, Sat v (unpack (saved i))) :
    ∀ i < 864, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 840) hp h 0x3ad32840fc44a8746046bb2e (by decide +kernel)
  have h := advance (base := 2432) (i := 841) hp h 0x9f09e09dbcbea87cc2312c38466465471470b2eb33b3146f45e3053b738940346e46d46ccc5347a81 (by decide +kernel)
  have h := advance (base := 2432) (i := 842) hp h 0x9b29c9c44b219cf441aea4402f2 (by decide +kernel)
  have h := advance (base := 2432) (i := 843) hp h 0x9db9cfaea2f23923f647447340a46c457b33329472449 (by decide +kernel)
  have h := advance (base := 2432) (i := 844) hp h 0x9df9f09dbcbe312cc2c3846639b311c364679c233fae9cc99c3998465471477cc83d93fcccb460b2dccc476a87cca475 (by decide +kernel)
  have h := advance (base := 2432) (i := 845) hp h 0x9dba5a478aa83ff (by decide +kernel)
  have h := advance (base := 2432) (i := 846) hp h 0x9dba973d9acccce9cf4793eb44944b (by decide +kernel)
  have h := advance (base := 2432) (i := 847) hp h 0x44b4553ec454 (by decide +kernel)
  have h := advance (base := 2432) (i := 848) hp h 0x9f09df9db31139ba533e6cc2312c38466c36467cbe4654713104649cc9c29c333fae9cc9adc463ccd9f2a9741f3e5403a58cc43473184273f1ccf462a2b46141447dcc69d147c45947b45c458457cd044947a44840aacf (by decide +kernel)
  have h := advance (base := 2432) (i := 849) hp h 0x9b93189e9446 (by decide +kernel)
  have h := advance (base := 2432) (i := 850) hp h 0x9f09df9dbcc2311c36467cbe4654773123109cc39ba53cd1480a42a44ab0aafc40c5343947f9d7b3bb38c2547e347adc427cd2ca53db2f23d9323 (by decide +kernel)
  have h := advance (base := 2432) (i := 851) hp h 0x9e09c2482b5bbd4481c40c534399d7b3b (by decide +kernel)
  have h := advance (base := 2432) (i := 852) hp h 0x9b23aa4273233432f2305cd4b1b33f997ccbaea4609d0b31a87475 (by decide +kernel)
  have h := advance (base := 2432) (i := 853) hp h 0x9f09dbcc29cccbe465311312477bb5c36467cd3a933f59b23d93fccd5347329c25c2da58a7e441a9f4843b3ae1ae240a9c3b25483449 (by decide +kernel)
  have h := advance (base := 2432) (i := 854) hp h 0x3959c2b5bae241048636e485b0d9c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 855) hp h 0x32eb1dae24884314879c9432b41433 (by decide +kernel)
  have h := advance (base := 2432) (i := 856) hp h 0x48c48b48a489 (by decide +kernel)
  have h := advance (base := 2432) (i := 857) hp h 0x9dbcbecc2347cd6329c28cd7c27cd89c49c39c2497496495c2c9c9a073d2bd649449349249149048fc26cd948ea7db5c36c9c748d (by decide +kernel)
  have h := advance (base := 2432) (i := 858) hp h 0x4993cf4984209c6af5 (by decide +kernel)
  have h := advance (base := 2432) (i := 859) hp h 0x499cdb4983ce9c6bd5 (by decide +kernel)
  have h := advance (base := 2432) (i := 860) hp h 0xb219c9af5bd549c420c2649b49a (by decide +kernel)
  have h := advance (base := 2432) (i := 861) hp h 0x9df9dbcbe347a849d7cd6a834974a33294a29b2cc2c28cd7c27cd89989c2475cda441b21b22b239c93f63b745f4a13824a049fa9fb26b27a98cdccdd9c6c31498b2449e49d3a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 862) hp h 0x9df9db9b2cd6cbe46a3473294a34973d9a849d7cde4839c3b1dbd4ae24104ab439c25b3bb3a4aa9c94a94a83964a74a64a54a436e498b0d9c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 863) hp h 0x9be9dba879b24b04afbcbbd44ae9979c2aa44ad4ac3ac34e32d44cb07b062fb3493ab43c45a3a64143fc (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section864 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 864, Sat v (unpack (saved i))) :
    ∀ i < 888, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 864) hp h 0x9db3d94b34744b24a438f4b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 865) hp h 0x9f04b84a449d4b1c05c3d3eeca64b74b64b59e9b2f2fa4b4b08 (by decide +kernel)
  have h := advance (base := 2432) (i := 866) hp h 0x9f09db4b8a879d03aa4604bf46945fa719b24bec813f735bb053f63acab5ce13f53f43ec358ce2c33b344674bdae94bc383cc94bbc0541444e4b14ba4b9 (by decide +kernel)
  have h := advance (base := 2432) (i := 867) hp h 0x9bd9b09db9f03aa4609c64bf99b9cc4279b2c393b9b04ce04cab324c9ce39c24c8bd4ae24c7302a21c524c64c59fe382b344a449d4a6b03396c094c44c34b33db9af4c241a2fb4c1a3db084c04b44b7b2f (by decide +kernel)
  have h := advance (base := 2432) (i := 868) hp h 0x9e09e29f09db4cd4ccae8475b313b73054824664cbb2eb3546b4a0a86c8135b3eeb0544c4143f62fb40a43cb33449 (by decide +kernel)
  have h := advance (base := 2432) (i := 869) hp h 0x9dba623fb4074d04cf4ce414383 (by decide +kernel)
  have h := advance (base := 2432) (i := 870) hp h 0x4d23824d13c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 871) hp h 0x9f099b4cab324d84c99c64bf9b2ce5c344994d7c314d6b2db0349db344d5ce7a62ce6aa64d447e4b4c6cb2fc054d3c3d (by decide +kernel)
  have h := advance (base := 2432) (i := 872) hp h 0x9e29db4cd4ccae8475b313059c64da99b4cab324c9ce83d93fc4b346e4b24994d738f4d9c6c3b59d7b30 (by decide +kernel)
  have h := advance (base := 2432) (i := 873) hp h 0x9dbcc29cc4273d93fc4dd4dc49a3d24db3fd38f (by decide +kernel)
  have h := advance (base := 2432) (i := 874) hp h 0x9f09db4494e134a3d24e0c3c4df4de2fbb4044c46b (by decide +kernel)
  have h := advance (base := 2432) (i := 875) hp h 0x9bf9e09be9e29db9f09c6cbecd6cdfa713aa46945f460cc2ce49b24eeb5bce94af4cd4ccae8475b313894bfa899d3b053b5cea4ed4aeaa4361be93924824ac4ec4db38fc054eb4ea4583e34e94e8434abd4e74e6cebb444e5c324523ff4d64534e4b3f4034e347e4e2adc (by decide +kernel)
  have h := advance (base := 2432) (i := 876) hp h 0x9e29be9f09dbcbecdf3aa46046945fa719b2cd6cc29c64bfce44cd4ee4ccb5bae8475b31389ce9a894af9d34aeb053b5392ceacec49a4f0c32b2e4d64deb2db0345731c4584074144d04ef (by decide +kernel)
  have h := advance (base := 2432) (i := 877) hp h 0x9f049a457c32b2d4d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 878) hp h 0x9bf9f09dbcbec564eccc2b33c324dd4524d63d9c55b2d40e40347e9af4efadc41a4e2 (by decide +kernel)
  have h := advance (base := 2432) (i := 879) hp h 0x9b09e29db9f0cbea71cdf3aa46945f460ced9b2bd5a229aa4f44f39ffc569d7b303b5cef4c5af5cc24cd4ccae8475b31389cee49b420c0c4494e1ae93d24c44f23fc40e9b44c24472fb2faa3eae64f146b4deb2e (by decide +kernel)
  have h := advance (base := 2432) (i := 880) hp h 0x9e0cdf3aa9b2cbea71ced4fbb0dbd54fa4f9c56cf04f89c34f7b1dae23024814a8bdb4f64a732d49baeb457c704f5 (by decide +kernel)
  have h := advance (base := 2432) (i := 881) hp h 0x9db4fc439411410 (by decide +kernel)
  have h := advance (base := 2432) (i := 882) hp h 0x9e09b2cf19c9b41cc29cd506cdf3aa5055044e69c8b0db5ccbe9cc427503b3acf2bd65023c2c4c5015004324ff4fe4fd (by decide +kernel)
  have h := advance (base := 2432) (i := 883) hp h 0x50850048a4904915073fa (by decide +kernel)
  have h := advance (base := 2432) (i := 884) hp h 0x9e09b29c8b5ccf19c9b41cc29cd506cdf3aa5055044e6c413d2b0daf5cbe9cc427503b3acf2bd6cd641036ecf3486cf49c4b5bcd8c4842f3c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 885) hp h 0x9e09b29c8b5ccf19c9b41cc29cd506cdf3aa5055044e6c413d250ca2daf5cbe9cc427503b3acf2bd6cf550bae050a509cf4493 (by decide +kernel)
  have h := advance (base := 2432) (i := 886) hp h 0x9e09dbcbecc29cccdf427cf15039b29c9b3acf2b415129cd5063aaa40cd69c8505b5c4f45044e650c511c413d2cf62fba3da3e5104754ca9b350fbdea10a0350850e9c450db1d302beb432b5f430 (by decide +kernel)
  have h := advance (base := 2432) (i := 887) hp h 0x9df304b5b513485 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section888 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 888, Sat v (unpack (saved i))) :
    ∀ i < 912, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 888) hp h 0x9df9b09bc9db9f0cd6cdf3aa9b2cf7bd59c740bcbecc29cc427cf15039c9b3acf2a234c5bd6c5951a5195182fb3d9b03a3da3fa964625174759afc35c3141a3d24c1cf89c25163f736cae648d3af515b045144de (by decide +kernel)
  have h := advance (base := 2432) (i := 889) hp h 0x9bb51c40751b4623b09afa5a41a4cb4e24cf (by decide +kernel)
  have h := advance (base := 2432) (i := 890) hp h 0x9bf9dbcd69b2cf19c9bd6c599d4cdf3aacf7bd59c740bb053b551f51e51da00cc2b074d94523d9c584624034ef (by decide +kernel)
  have h := advance (base := 2432) (i := 891) hp h 0x9e19dbcd69b2cf19c9bd6c59525cdf3aacf7bd59c740b524cf9adccbe523522b21a239989c2516430b06389cfa4d0cfb5213b036c3d243c48d4624923fc520 (by decide +kernel)
  have h := advance (base := 2432) (i := 892) hp h 0x9dfcd69b2cdf3aacf19c9bd6b3ac59cf7529bd59c7cf9cfc528b5bae24814854865272ef48d526363 (by decide +kernel)
  have h := advance (base := 2432) (i := 893) hp h 0x9db9dfa933e6a973e59c752e4a3c599d49caa379f430452da42ca548552c51349d52b52a382ad0 (by decide +kernel)
  have h := advance (base := 2432) (i := 894) hp h 0x9df9f09dbcd6cfda9339b9c740bcbe9c6522cfe9c23f75169f2adec599d49caa37cc29cc534533a979f646749dae953252a3b03d9ad0b074624529b9c589e953140353052f (by decide +kernel)
  have h := advance (base := 2432) (i := 895) hp h 0x462535acca2e (by decide +kernel)
  have h := advance (base := 2432) (i := 896) hp h 0x9df9dbcfd9cacd6a933e6a973e59c752e4a3d00cff52c (by decide +kernel)
  have h := advance (base := 2432) (i := 897) hp h 0x9df9e09f039b40b9ca51a482ae65163af36cb0448d4de515514 (by decide +kernel)
  have h := advance (base := 2432) (i := 898) hp h 0x9ba9db9df9f0cd6c599cacfda933e6a973e539b9f653a9f49f2cc2cbe9c69c752252e40b4a3d009b99e9d015182fab035394d64b4c35c313d2d0253839e9c4a42485513b455375364b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 899) hp h 0x9f59f453f53e53db4753c53b (by decide +kernel)
  have h := advance (base := 2432) (i := 900) hp h 0xa939f4d0450c432541540 (by decide +kernel)
  have h := advance (base := 2432) (i := 901) hp h 0x9f0542c414d6433b3f (by decide +kernel)
  have h := advance (base := 2432) (i := 902) hp h 0x9f0a939f59f253e433d04b47a415459c35444de493543b40 (by decide +kernel)
  have h := advance (base := 2432) (i := 903) hp h 0x9ba9bc9969db9dfcfda93d03abfabaa463d4cc29cc5345339cd506cbec5a9f653a9f551954947e3d934740e4279b99e95482fad063d2d075475465089c4304a41d05 (by decide +kernel)
  have h := advance (base := 2432) (i := 904) hp h 0x9dfa93a463d49f59f4511c41547b113d25465089c4304a41540432 (by decide +kernel)
  have h := advance (base := 2432) (i := 905) hp h 0x9df9bacfd9f4336a93d03abfcc29cd9cc534506d0953f32d3d4cbe5519f553353eb4755054f54e54d54c54bd08a4154ac46ae03c242f4c2a313dbacc (by decide +kernel)
  have h := advance (base := 2432) (i := 906) hp h 0x9df9dbcbecfda93d03a48d0a9c34f89c4abad09433d089caa373e6a973e59d13d2553329d0043c449b44552452ad0 (by decide +kernel)
  have h := advance (base := 2432) (i := 907) hp h 0x9dbcfda939f2cd6cc2cbe9cad03abbd08aded095543e3368d0bc58c2a403347d009b94ef9e9530 (by decide +kernel)
  have h := advance (base := 2432) (i := 908) hp h 0xa08557c55a5fa48aa49c64cf3bf3ac40aa87a864f04a0b354cba894af4db9d3556a4f555453 (by decide +kernel)
  have h := advance (base := 2432) (i := 909) hp h 0x9be4b04afa444ae9c243caa44ad452349b07 (by decide +kernel)
  have h := advance (base := 2432) (i := 910) hp h 0x45238247ac52558a449c29c343cc814493834b1a4f (by decide +kernel)
  have h := advance (base := 2432) (i := 911) hp h 0x9df9869bd9d1ade9b99e953039b5609c955f4609c652c4cf4bfd0e49d4b94cbb3455ed0f9929feaa455d55c385a6255b55a9d49c2559a35ad0 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section912 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 912, Sat v (unpack (saved i))) :
    ∀ i < 936, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 912) hp h 0x9ba9f09dfcfd9f2adecbea9339bd0ca4b9c94609f4336cd6cc29b9565cd29e94b75305644ef563403d0d9d1d103d4a3654ca48abfd09c5656245732d49b54b54e54d4a8a419c343c4f83b044956147aad0452 (by decide +kernel)
  have h := advance (base := 2432) (i := 913) hp h 0x40e566acca2d (by decide +kernel)
  have h := advance (base := 2432) (i := 914) hp h 0x9db4ad32d4af5673fc4144ed4ea4e8 (by decide +kernel)
  have h := advance (base := 2432) (i := 915) hp h 0x9f03f1a2b414ca6c3c5694de5684cbb354314a0ad1 (by decide +kernel)
  have h := advance (base := 2432) (i := 916) hp h 0x9df9ba9dbcbecfda979f43369f23f1a933e63e5d0ca4b9c945f497ca5d129c6d1356b39b460cd69d13d2d143d93fc3eb3ef35b49943056a (by decide +kernel)
  have h := advance (base := 2432) (i := 917) hp h 0x9dba973d9acc532a309d4a6256caa844d (by decide +kernel)
  have h := advance (base := 2432) (i := 918) hp h 0x9ba9df9db9f0cbecfda933e6a973e5d0ca4b9c945f49739b4609f43369f39f2cd6cc2d113f13eaca5572d129c6571d13d15c354d657049db34d16a2b414cc638a40356fce656e38256dacf (by decide +kernel)
  have h := advance (base := 2432) (i := 919) hp h 0x9f04675184d4b2da62c524b447eaa6a44b2f4d33cdc3d328a4fa86c6c5734d7c34 (by decide +kernel)
  have h := advance (base := 2432) (i := 920) hp h 0x9c35444b146b (by decide +kernel)
  have h := advance (base := 2432) (i := 921) hp h 0x9ba9e39f09dfd17cbecfda9339bd0ca4b9c94609f43369f2cd6cc2575d09574d18c33b034a44d6c35c31d154999b9c349e94662fab2e5394b4b2f4b7c3d4c0a4fd19304a443804a6 (by decide +kernel)
  have h := advance (base := 2432) (i := 922) hp h 0x9df304a44a414b04a89c63c1abf387562 (by decide +kernel)
  have h := advance (base := 2432) (i := 923) hp h 0x9ba9f0579578577576 (by decide +kernel)
  have h := advance (base := 2432) (i := 924) hp h 0x4db49b9c6a48 (by decide +kernel)
  have h := advance (base := 2432) (i := 925) hp h 0x9dfa9339b9c9460a48c9c4f8cee (by decide +kernel)
  have h := advance (base := 2432) (i := 926) hp h 0x9df9f09f4a939c9d1b9c3c3a32057a9ff39b4609f2d1dd1e9c6568c963b9c37c39cee (by decide +kernel)
  have h := advance (base := 2432) (i := 927) hp h 0x9bc9dc9db9e39e09df9f4a93a4b9c9d1b9c22fb581c3a58057f43357ea8931c5193d99f59f2a4f41457d9b99e92fa57c57b54438634ed1cd1f40154e505372 (by decide +kernel)
  have h := advance (base := 2432) (i := 928) hp h 0x9ba9f0cbecfd9f4a93d0ca4b9c9d1ad1b9c3d179f55799f2cc2c564f847e46b47d5824d64dec354f13d2 (by decide +kernel)
  have h := advance (base := 2432) (i := 929) hp h 0x9ba9db9f0d17cbed1aa8931c2fbcfd9f5579a939f2cc2583d21a483595684d64dec354f13d2 (by decide +kernel)
  have h := advance (base := 2432) (i := 930) hp h 0x9df9bacd6cbecc2cfdd0cd17d1ad209f4336a93a4b9c9d1b9c24ad32d3ee39b4609c3585a8931c5843afc35ae6d152fa9b99e9 (by decide +kernel)
  have h := advance (base := 2432) (i := 931) hp h 0x9de9f09dbcbecc2cfd9f2a93d0cd172fbd1ac3a320d204ea58a589d23d2258854e9c65874af586 (by decide +kernel)
  have h := advance (base := 2432) (i := 932) hp h 0x9e29df9f09b239bd24a8d2fab48c383df3129c756853940b3b958758bc3958a3c5a4fc6b5183594d6c35c313d2d02a4bc34d1f499 (by decide +kernel)
  have h := advance (base := 2432) (i := 933) hp h 0x9f0bcac383123585914b736454ed24a8d2fa9cc9ae9b2a28d259aaa48d0959037b58f58e58d518b13b47c9ed1f53b58c (by decide +kernel)
  have h := advance (base := 2432) (i := 934) hp h 0x9f0b3eb4153b46049bcee4f8c399c33b9b1dbcf4a8 (by decide +kernel)
  have h := advance (base := 2432) (i := 935) hp h 0xd24a8d2fab48b5cbd537bc5ec5fb13597596c35c373d2331d274334ca595bde594508c0e9c4593b1d592 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section936 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 936, Sat v (unpack (saved i))) :
    ∀ i < 960, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 936) hp h 0x9f040bd24a8d2fab48b325954609c9bd6c5948d518c0eb035144d63d2c35 (by decide +kernel)
  have h := advance (base := 2432) (i := 937) hp h 0x9bc9df9f039bd24a8d519316bc1c38312bca35859a54e364d269f24c9d289c69c740bb043b94dec393c5d295995989c9a8946031cb03c964d6c37c35cee3d24dbc3cc05 (by decide +kernel)
  have h := advance (base := 2432) (i := 938) hp h 0xa8959b4ea31ca71460c05c964dbc37cee (by decide +kernel)
  have h := advance (base := 2432) (i := 939) hp h 0x9f09c9c344604d7499b2fc314b74d6c3db2dc0547ec6c (by decide +kernel)
  have h := advance (base := 2432) (i := 940) hp h 0x9e09f03e8d24a8d2fab48c59518b034d6c35c313d2d02 (by decide +kernel)
  have h := advance (base := 2432) (i := 941) hp h 0xd2b4b4d2c (by decide +kernel)
  have h := advance (base := 2432) (i := 942) hp h 0x9f0499d18c313594d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 943) hp h 0x9e29dfa089e09f0d24a8d2fac383df31239bd2a3723d459daf9afc59c50558b3b9c393c5d2da4b9c9c34460d2e9b2d2fa894ea31ca4f401d1f (by decide +kernel)
  have h := advance (base := 2432) (i := 944) hp h 0x9b2a894ea31cc053574db49e49ac32 (by decide +kernel)
  have h := advance (base := 2432) (i := 945) hp h 0x9b29c9c34d2ebe5a9ad314b44d74995a0c3159f49ec3d59ec0547ec6c (by decide +kernel)
  have h := advance (base := 2432) (i := 946) hp h 0xc383129c7be43b13a45a149ec35c313d236c51448dc0e (by decide +kernel)
  have h := advance (base := 2432) (i := 947) hp h 0x9be3c853ec41bde2ef3d2508c0e9c4593b1d592 (by decide +kernel)
  have h := advance (base := 2432) (i := 948) hp h 0x9969bcd30a939b2a95d24a8d519316bc12fab48549c383129cc58cbd651e5a6512b4d5a5c599fa9b4518a9450ed33b5c4f4c0c5a4d34a065a359854fbed4ff5a2 (by decide +kernel)
  have h := advance (base := 2432) (i := 949) hp h 0x9f0d359cb9c9d30a939b2c383129ccbca9c65a95a8bd54f4c0cc5ec9e49b5975a749a4f8c399c33b9b1dbcf4a8 (by decide +kernel)
  have h := advance (base := 2432) (i := 950) hp h 0x9bc9f0d36d30a939b2d24a8d519316bc1c383129ccbca5985ab4e9c0cc9ea895aa31cb04b033b94de4d6c39c355a73d249ac3c4dbc05 (by decide +kernel)
  have h := advance (base := 2432) (i := 951) hp h 0x9baa955b0bdfbb4b32bd25af5ae46059fa94be5a9a5a05ad5ac4b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 952) hp h 0x9bcc38312d24a8d519316bc1d30a93a95d359c9c34d365b44fbbe4d37d385b3360c393c5d32d315b24995b1c31 (by decide +kernel)
  have h := advance (base := 2432) (i := 953) hp h 0x9bfbe55bb5ba3b39b45b95b8bc03833825b75b6b34b53460aa05b5 (by decide +kernel)
  have h := advance (base := 2432) (i := 954) hp h 0xbe55bbd3aa945c14ef4ce5c0beebc05bf3835be5b75bd5bc (by decide +kernel)
  have h := advance (base := 2432) (i := 955) hp h 0x5c2add9d4a7b (by decide +kernel)
  have h := advance (base := 2432) (i := 956) hp h 0x45dd3c5b8a94a62aa4be9a7bbe55c4a714fba95a93436c6d4ce5305c1adc5c3d38d32 (by decide +kernel)
  have h := advance (base := 2432) (i := 957) hp h 0xbe5b35460a9aaa25c75c65c5 (by decide +kernel)
  have h := advance (base := 2432) (i := 958) hp h 0x9bc9be3c85b45cfba3997430a894b85ce4caa939b2a95436c6dd24a8d45dd3ca62a7bbe9558aa45cd5cc5cb4a0d3e4cb4d735fd3d3605a13835ca5c95c8d39ad29fcd3b (by decide +kernel)
  have h := advance (base := 2432) (i := 959) hp h 0x9bea95a93be5a71d24a8d45dd3c3c8a89c335b44fb5c45d33f83bcd3f9d4518b5e3a33b53f6382b34a2a4605d2a9a5bbd3a3b25b7a943b05d15c155ea9c4cb5d04cf (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section960 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 960, Sat v (unpack (saved i))) :
    ∀ i < 984, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 960) hp h 0x9db9d45c24b3be54fa5c43b1a714fbc34499c314d7436c6da93a953f549e5a1a8d3a445d49d518b5ed3b3a3 (by decide +kernel)
  have h := advance (base := 2432) (i := 961) hp h 0x5d440b460b03b3449d (by decide +kernel)
  have h := advance (base := 2432) (i := 962) hp h 0x9df9f0a714fa4fbc34499c314d6d4239ba939b2a9ea9549eb5799a4cabe55c49d43b15d8d41b503a449db5eb345bb5d75d65b7d245d1a8da903165d5 (by decide +kernel)
  have h := advance (base := 2432) (i := 963) hp h 0x9f0a714fa4fbc34499c314d6d42d43a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 964) hp h 0x9e19e39f09dba71c345259d45754b84fa499a0bb574fbadac3199a4d64cad445e15e03825df5185deaa33f6a9a5dd9f2a93a974605dcade56852a532d245dbad03d9a8da395da45d5305d93f1 (by decide +kernel)
  have h := advance (base := 2432) (i := 965) hp h 0x9f09e19bd9be9bfa895ea9d3436c6dc3a320be55ba5e95e05df3613c331c3f63b39feaa3aa49f29f4a93a9a5e83854ae5e7a63aded1b4604334af5dc9d79c39c6d243c244ba36a48a8da915e6ad05305e55e43bd5e35e2c55403 (by decide +kernel)
  have h := advance (base := 2432) (i := 966) hp h 0x436c6da713ea5634efd0d403 (by decide +kernel)
  have h := advance (base := 2432) (i := 967) hp h 0x9dea9a4609fc9f9d479f25ec5c83b59c64ea4535aa589403aff3585eb (by decide +kernel)
  have h := advance (base := 2432) (i := 968) hp h 0x5ee5ed9c6a49 (by decide +kernel)
  have h := advance (base := 2432) (i := 969) hp h 0xd49d245f1a8d5f0a9a4609f9a899d3d475ec9c64bfb055efd48316 (by decide +kernel)
  have h := advance (base := 2432) (i := 970) hp h 0x9f09f19bfa9a460b2d4ec9f95f499a436c6dc3a320bd2d46be9d49d24a8dd4a34e530adcd3951847e5f3b03c565f2 (by decide +kernel)
  have h := advance (base := 2432) (i := 971) hp h 0x9f09bf9e2a9a4604cd4cc5f54eca9f45f9fc9f9436c6dc3a320bd2d469ffa899d3b2dae9449b33452d4ba939b25ec5c89c64ea5aa5eec964e9b05d2431cbdf3b5a8dadc4dd453530316403aff5eb (by decide +kernel)
  have h := advance (base := 2432) (i := 972) hp h 0x4ea4ad32d349b0634a3894e03fd4df342aff (by decide +kernel)
  have h := advance (base := 2432) (i := 973) hp h 0x9f19f09fcd24a8d5f05f8a9a4609f89b24c79c35859f95ec9c64bf9c25c85f499a5f79979d13d2aea2f23f6392383452458382b07b34d4d499d424ca49db3532fb324c94b245dae75f64b6b313ee3b74a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 974) hp h 0x9f1a9a4609f9a939b25ec9c64bfb039fcd24a8d5f05f89f84c79c25c85f499ad424ca49db324c94d84b24d5d40ce7c81383 (by decide +kernel)
  have h := advance (base := 2432) (i := 975) hp h 0x9f0a9a4609f9a939b25ec9c64bf9fc5c8436c6dc354d6d4fa894ea4afd4c9d34e9abd5f9b05346453 (by decide +kernel)
  have h := advance (base := 2432) (i := 976) hp h 0x9f0a9a4609fca939b25c8c3d4b7b2f9f84c79c35859f95ec9c64bf9c2d24a8dd503d2d4ec3c2fa4deae6afeb044b434e4ad (by decide +kernel)
  have h := advance (base := 2432) (i := 977) hp h 0x9f19f95f499aa9a4609fda939b25ec5fb9c6d515ee5fa4ca4c9b32 (by decide +kernel)
  have h := advance (base := 2432) (i := 978) hp h 0x9dbb122fb2faa3ea8d (by decide +kernel)
  have h := advance (base := 2432) (i := 979) hp h 0xbf55fd5fca8d (by decide +kernel)
  have h := advance (base := 2432) (i := 980) hp h 0x9c443c5ff5fe (by decide +kernel)
  have h := advance (base := 2432) (i := 981) hp h 0xc1bb8a604603602ac1a956019ac9ad600aad (by decide +kernel)
  have h := advance (base := 2432) (i := 982) hp h 0x9df9e3575511b0b60c60b44260a6099c2432302b5fd569cc608607c12606605aab4a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 983) hp h 0x9f0d5748e499c414fa9c9c03b1d9c45ff5feb1c60f9c64f4511af2609608607c0a60e4cad54d5360d (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section984 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 984, Sat v (unpack (saved i))) :
    ∀ i < 1008, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 984) hp h 0x9df9e360a575511af2619618c1b60b442c419d14fa9c9c03d57b1d48e9c44995ff5fed589ccb8a6176049ee616603615ac1a956019ac9ad614a90ab8613612611b13316b502fa610 (by decide +kernel)
  have h := advance (base := 2432) (i := 985) hp h 0x9df9dbd599b2a939c63d49f554761b6089cc60a4fa9c9ac3604a4ca97c419d14994323efa413d9d5561a (by decide +kernel)
  have h := advance (base := 2432) (i := 986) hp h 0x9e09df48e540482538 (by decide +kernel)
  have h := advance (base := 2432) (i := 987) hp h 0x9e39df9db5759c651160b60a3d444261cd599b29f49f59f6a93b11547b9361b608613b13d5bd5a2fb2fa510a8d (by decide +kernel)
  have h := advance (base := 2432) (i := 988) hp h 0x9df9f0a8c47e39ba46c314d6b2d5d661e9c9604a4cb88c6861d (by decide +kernel)
  have h := advance (base := 2432) (i := 989) hp h 0x9f0d5c499620c1ba8c47ed5da93a959b2b5cc314d649eb2d5d69c9c03c6861db8861f604ac1 (by decide +kernel)
  have h := advance (base := 2432) (i := 990) hp h 0xbb233734d622621 (by decide +kernel)
  have h := advance (base := 2432) (i := 991) hp h 0x62b62a621629628627bb76269849c2c11625bac613624623 (by decide +kernel)
  have h := advance (base := 2432) (i := 992) hp h 0x9bc9db32863b9feae563a5193d93f5a8d2faaeb316a959aca939b2d53614639a8c47eb3fb2db28b386385d661c637d5cd5e9c9636475b5cb5ab4d51ec0350f9c76359b49fac68634a03633a9463261d6316305ad62fb8862ed5fc0060430562dc07d605ff9c4b5b50962caec613 (by decide +kernel)
  have h := advance (base := 2432) (i := 993) hp h 0x9bc9db5193d93f5a8d2fab48a939b2d6163eac1ac563d63c6045dcb889c961dc03c68 (by decide +kernel)
  have h := advance (base := 2432) (i := 994) hp h 0xc1764063faab (by decide +kernel)
  have h := advance (base := 2432) (i := 995) hp h 0xc1a642641ab7 (by decide +kernel)
  have h := advance (base := 2432) (i := 996) hp h 0x99662a64f64e64dc4964c64b64a649648c08bb264764664532dbab2f0bbd644378643 (by decide +kernel)
  have h := advance (base := 2432) (i := 997) hp h 0xd5e646c34c336505d3c5b3b2328 (by decide +kernel)
  have h := advance (base := 2432) (i := 998) hp h 0x6536526283b23075435d3651c332ef (by decide +kernel)
  have h := advance (base := 2432) (i := 999) hp h 0x9969f0bfc655c039b8aeb62ab949b364f654a85bbd466328378baa643d67bb864b9c3c08bac645c426442ef (by decide +kernel)
  have h := advance (base := 2432) (i := 1000) hp h 0xc31c32657490656 (by decide +kernel)
  have h := advance (base := 2432) (i := 1001) hp h 0x9969f0c039f29b8b94aeb9b364f65ed6832dbb265d34d62334e65cba9ba4bad3b964365bbb9d694d665a49e6593a4ba831c658c5dc6948c (by decide +kernel)
  have h := advance (base := 2432) (i := 1002) hp h 0x9969f19f0bfc655c03bfd6669b8aebb79d6362a9a0665664a04c0fa156639a9662a016619fba6664fd6a646c33467d65ba366065fd66bb7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1003) hp h 0x9f0c5dc3366748c467ba8c69658 (by decide +kernel)
  have h := advance (base := 2432) (i := 1004) hp h 0x99664f66849ec4d3a4ba4bb9643 (by decide +kernel)
  have h := advance (base := 2432) (i := 1005) hp h 0x9f199664fd53b81d64631a156619fbbfda66666bfcc0366f436655d6b66e63066db1b66c66b4d7d6c31cd6dc31c32bad4f466ac0b490669 (by decide +kernel)
  have h := advance (base := 2432) (i := 1006) hp h 0x99664fd53d6e3679cbbb4bae5a7671670 (by decide +kernel)
  have h := advance (base := 2432) (i := 1007) hp h 0x9969df9bdb81d64679372c4d67864fd53631b79d63a15a0c677676b1b67562366b67466ad6f9ae9b2990a27a93a1d67358e672b47490655669 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1008 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1008, Sat v (unpack (saved i))) :
    ∀ i < 1032, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1008) hp h 0x9969dfb81d6467e9b3a1050e67dd70630bb237c9c267c30467b67aa93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1009) hp h 0x9f19b8aeb32d6619fbbfdb81b6ab94a15d64d6dd71ba4683643ba5a6f3ba682c31b56d6e65748b6609b268165634ea9368049067f36065b (by decide +kernel)
  have h := advance (base := 2432) (i := 1010) hp h 0x9e29f039cd6958bc3bae63b934e568 (by decide +kernel)
  have h := advance (base := 2432) (i := 1011) hp h 0x9e0bfdbcd4824f73076512ef (by decide +kernel)
  have h := advance (base := 2432) (i := 1012) hp h 0x9df39b5386849c2a436442ef3f3645 (by decide +kernel)
  have h := advance (base := 2432) (i := 1013) hp h 0x9df9f039b39abfd9b8b949f29f49f7b91bbe686685a4fd73654466baad75ae6d74543 (by decide +kernel)
  have h := advance (base := 2432) (i := 1014) hp h 0x9db2fb2fa687a8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1015) hp h 0x9f09db68d9f25f59a099b9c668c59bbae9cac3468b466b56a6dbaa99742a54368ab96660bb33056893fc688d7743cb9943f45da8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1016) hp h 0xbbd68dd78b0d4f468ebb4aab68cad8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1017) hp h 0xbbdb5cbadb0d48e3e468e9c2aab68f378a929ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1018) hp h 0x9df39b (by decide +kernel)
  have h := advance (base := 2432) (i := 1019) hp h 0x9df3e6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1020) hp h 0x9bd385 (by decide +kernel)
  have h := advance (base := 2432) (i := 1021) hp h 0x9be4ae (by decide +kernel)
  have h := advance (base := 2432) (i := 1022) hp h 0x9bf5e7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1023) hp h 0x9b0690 (by decide +kernel)
  have h := advance (base := 2432) (i := 1024) hp h 0x9f0691 (by decide +kernel)
  have h := advance (base := 2432) (i := 1025) hp h 0x9f0692 (by decide +kernel)
  have h := advance (base := 2432) (i := 1026) hp h 0x9b5693 (by decide +kernel)
  have h := advance (base := 2432) (i := 1027) hp h 0x996694 (by decide +kernel)
  have h := advance (base := 2432) (i := 1028) hp h 0x9bd695 (by decide +kernel)
  have h := advance (base := 2432) (i := 1029) hp h 0x9c0696 (by decide +kernel)
  have h := advance (base := 2432) (i := 1030) hp h 0x9ba697 (by decide +kernel)
  have h := advance (base := 2432) (i := 1031) hp h 0x9f1698 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1032 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1032, Sat v (unpack (saved i))) :
    ∀ i < 1056, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1032) hp h 0x9ba336 (by decide +kernel)
  have h := advance (base := 2432) (i := 1033) hp h 0x9ba579 (by decide +kernel)
  have h := advance (base := 2432) (i := 1034) hp h 0x9ba53a (by decide +kernel)
  have h := advance (base := 2432) (i := 1035) hp h 0x9ba699 (by decide +kernel)
  have h := advance (base := 2432) (i := 1036) hp h 0x9f169a (by decide +kernel)
  have h := advance (base := 2432) (i := 1037) hp h 0x9bd4c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1038) hp h 0x9be69b (by decide +kernel)
  have h := advance (base := 2432) (i := 1039) hp h 0x9bf5ba (by decide +kernel)
  have h := advance (base := 2432) (i := 1040) hp h 0x9bf51d (by decide +kernel)
  have h := advance (base := 2432) (i := 1041) hp h 0x9c069c (by decide +kernel)
  have h := advance (base := 2432) (i := 1042) hp h 0x9c069d (by decide +kernel)
  have h := advance (base := 2432) (i := 1043) hp h 0x9df46a (by decide +kernel)
  have h := advance (base := 2432) (i := 1044) hp h 0x9dd69e (by decide +kernel)
  have h := advance (base := 2432) (i := 1045) hp h 0x9df538 (by decide +kernel)
  have h := advance (base := 2432) (i := 1046) hp h 0x9df304 (by decide +kernel)
  have h := advance (base := 2432) (i := 1047) hp h 0x9df528 (by decide +kernel)
  have h := advance (base := 2432) (i := 1048) hp h 0x9df372 (by decide +kernel)
  have h := advance (base := 2432) (i := 1049) hp h 0x9df3d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1050) hp h 0x9df69f (by decide +kernel)
  have h := advance (base := 2432) (i := 1051) hp h 0x9df51a (by decide +kernel)
  have h := advance (base := 2432) (i := 1052) hp h 0x9df6a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1053) hp h 0x9df6a1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1054) hp h 0x9bd32a (by decide +kernel)
  have h := advance (base := 2432) (i := 1055) hp h 0x9be6a2 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1056 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1056, Sat v (unpack (saved i))) :
    ∀ i < 1080, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1056) hp h 0x9bf4ec (by decide +kernel)
  have h := advance (base := 2432) (i := 1057) hp h 0x9c06a3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1058) hp h 0x9bc519 (by decide +kernel)
  have h := advance (base := 2432) (i := 1059) hp h 0x9956a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1060) hp h 0x9bc6a5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1061) hp h 0x9bc6a6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1062) hp h 0x99664f (by decide +kernel)
  have h := advance (base := 2432) (i := 1063) hp h 0x9bd6a7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1064) hp h 0x9be6a8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1065) hp h 0x9bd677 (by decide +kernel)
  have h := advance (base := 2432) (i := 1066) hp h 0x9bd6a9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1067) hp h 0x9bd6aa (by decide +kernel)
  have h := advance (base := 2432) (i := 1068) hp h 0x9be3c8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1069) hp h 0x9be6ab (by decide +kernel)
  have h := advance (base := 2432) (i := 1070) hp h 0x9bf6ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1071) hp h 0x9bf6ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1072) hp h 0x9c030c (by decide +kernel)
  have h := advance (base := 2432) (i := 1073) hp h 0x9f04d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1074) hp h 0x9f0467 (by decide +kernel)
  have h := advance (base := 2432) (i := 1075) hp h 0x9f032f (by decide +kernel)
  have h := advance (base := 2432) (i := 1076) hp h 0x9f060f (by decide +kernel)
  have h := advance (base := 2432) (i := 1077) hp h 0x9f06ae (by decide +kernel)
  have h := advance (base := 2432) (i := 1078) hp h 0x9f0466 (by decide +kernel)
  have h := advance (base := 2432) (i := 1079) hp h 0x9f03b9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1080 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1080, Sat v (unpack (saved i))) :
    ∀ i < 1104, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1080) hp h 0x9f04de (by decide +kernel)
  have h := advance (base := 2432) (i := 1081) hp h 0x9f06af (by decide +kernel)
  have h := advance (base := 2432) (i := 1082) hp h 0x9f0320 (by decide +kernel)
  have h := advance (base := 2432) (i := 1083) hp h 0x9f04b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1084) hp h 0x9f06b0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1085) hp h 0x9f0576 (by decide +kernel)
  have h := advance (base := 2432) (i := 1086) hp h 0xa08555 (by decide +kernel)
  have h := advance (base := 2432) (i := 1087) hp h 0xa086b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1088) hp h 0x9db3d9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1089) hp h 0x9db3fc (by decide +kernel)
  have h := advance (base := 2432) (i := 1090) hp h 0x9db4b3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1091) hp h 0x9db347 (by decide +kernel)
  have h := advance (base := 2432) (i := 1092) hp h 0x9db329 (by decide +kernel)
  have h := advance (base := 2432) (i := 1093) hp h 0x9db4a3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1094) hp h 0x9db6b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1095) hp h 0x9db6b3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1096) hp h 0x9db3ff (by decide +kernel)
  have h := advance (base := 2432) (i := 1097) hp h 0x9db44d (by decide +kernel)
  have h := advance (base := 2432) (i := 1098) hp h 0x9db6b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1099) hp h 0x9db6b5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1100) hp h 0x9db3e3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1101) hp h 0x9de3be (by decide +kernel)
  have h := advance (base := 2432) (i := 1102) hp h 0x9de6b6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1103) hp h 0x9de6b7 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1104 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1104, Sat v (unpack (saved i))) :
    ∀ i < 1128, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1104) hp h 0x9de6b8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1105) hp h 0x9de6b9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1106) hp h 0x9e0482 (by decide +kernel)
  have h := advance (base := 2432) (i := 1107) hp h 0x9e04f7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1108) hp h 0x9e06ba (by decide +kernel)
  have h := advance (base := 2432) (i := 1109) hp h 0x9e059c (by decide +kernel)
  have h := advance (base := 2432) (i := 1110) hp h 0x9e03e8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1111) hp h 0x9e0505 (by decide +kernel)
  have h := advance (base := 2432) (i := 1112) hp h 0x9e16bb (by decide +kernel)
  have h := advance (base := 2432) (i := 1113) hp h 0x9e239c (by decide +kernel)
  have h := advance (base := 2432) (i := 1114) hp h 0x9e23df (by decide +kernel)
  have h := advance (base := 2432) (i := 1115) hp h 0x9e24cd (by decide +kernel)
  have h := advance (base := 2432) (i := 1116) hp h 0x9e26bc (by decide +kernel)
  have h := advance (base := 2432) (i := 1117) hp h 0x9e3575 (by decide +kernel)
  have h := advance (base := 2432) (i := 1118) hp h 0x9e36bd (by decide +kernel)
  have h := advance (base := 2432) (i := 1119) hp h 0x9e36be (by decide +kernel)
  have h := advance (base := 2432) (i := 1120) hp h 0x9e46bf (by decide +kernel)
  have h := advance (base := 2432) (i := 1121) hp h 0x9e530f (by decide +kernel)
  have h := advance (base := 2432) (i := 1122) hp h 0xb79c7e644d63 (by decide +kernel)
  have h := advance (base := 2432) (i := 1123) hp h 0xaab59bbae9cb9cabcd6c5b79bac68fae23d5c42a924109aca8d6c4de32ef6c34226456c2d63d6ebf36c1b95d776c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1124) hp h 0xae9d74db3c33 (by decide +kernel)
  have h := advance (base := 2432) (i := 1125) hp h 0x3d5b79de32ef422645d63d6eb95d776c06c6bf3a8d6c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1126) hp h 0x2ef6c7645334c08 (by decide +kernel)
  have h := advance (base := 2432) (i := 1127) hp h 0xd7a9c659bbae9cb9cabcd9c73546c599cbbda859f2b79c336cad79de5d962f16c99c2305bacae2de468eb0cdb6de69ac6c8a14de7c7e644640 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1128 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1128, Sat v (unpack (saved i))) :
    ∀ i < 1152, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1128) hp h 0xaee3daa8f6cb (by decide +kernel)
  have h := advance (base := 2432) (i := 1129) hp h 0x605c116ce6cda9a6cc (by decide +kernel)
  have h := advance (base := 2432) (i := 1130) hp h 0x6cf395ae6dc5c8d393 (by decide +kernel)
  have h := advance (base := 2432) (i := 1131) hp h 0x4f9c3a6de6dd68ea859cf33d6dc6dbaaebbdaab9ad6da9c6dcf379a933059b26d9c389cc6d85f59d36d731c6c32f76d66d56d46d36d26d1dead24350c7c3c4c7ea8dc82deb9c2ae2300c74aee9af3986d03a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1132) hp h 0xa859cfc422f432e2f29c2aea2f1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1133) hp h 0x9c232cab132bdc548e4ad2f16d9c389986eac3ad8033c991ded33d6dc9ccbbd6d8dec6c2c966e9c37331605c116ce6e8631a9a6e73aa6e66e56e46e3a8d6e26e16e045dae6ae72fa6df (by decide +kernel)
  have h := advance (base := 2432) (i := 1134) hp h 0x991ded9c2dee32c6ecb0cab1ab36cd6d76eb (by decide +kernel)
  have h := advance (base := 2432) (i := 1135) hp h 0xb0db0c9c76cd6ed (by decide +kernel)
  have h := advance (base := 2432) (i := 1136) hp h 0xd8034bdb49ccc119909ae991deddef4c7c019f8c659da6ef6ee6d76ccdf068edecaab6c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1137) hp h 0xdaed979f49f7a936f2a4367fa473f36f19c86f039f (by decide +kernel)
  have h := advance (base := 2432) (i := 1138) hp h 0x9a85f9c4a6446f33e16c3bae5bb9cac10 (by decide +kernel)
  have h := advance (base := 2432) (i := 1139) hp h 0xa1e9926f4b7fc176406ebaab (by decide +kernel)
  have h := advance (base := 2432) (i := 1140) hp h 0x648a14aebc709ac5266f5b9fa8d6c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1141) hp h 0xdaebad9c66446f86239c4302b5bc40bb331f31dae2ba7db6df54776f72ef683de86f6bae6139caaec645c0862ac706c0bf36c66c4a8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1142) hp h 0x9c4b5bc40a1e9926f47009f8daebad9c89c6ba45f9c4ac496446ffdf6db36fe6fd39fb386c859e6fcc109cabae6f36fbc156fa6f9aab (by decide +kernel)
  have h := advance (base := 2432) (i := 1143) hp h 0xbd6db0b3abaeae2d97c16705527704c25aab3799ec3a86f9703a956f34359ad5d363730bde9702310c6d9b4318658a94ad3701 (by decide +kernel)
  have h := advance (base := 2432) (i := 1144) hp h 0xbd4c52b5bc40daebad9c6baebd6b3adaf7066f7df86fc55039fc50439becaab6f9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1145) hp h 0xd97379a955d3410a8daab9c946570bbec4abc5349d2f0702c2570a9d73e145747edc4bd97094a631b2f2aa1474bf4708316707aeeaac4ba701 (by decide +kernel)
  have h := advance (base := 2432) (i := 1146) hp h 0xda670145da94aee9b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1147) hp h 0x410a8dd97379aab332710c65c1770f9da70e70dc2970c61d3a831bdfb4baaeede9c746d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1148) hp h 0x9c4d97379a955d3dae5cfbb56dd3e1c4adfcc429d36c3bb0c7eaa1df46d7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1149) hp h 0xdb39c44c79f8bd4c52b5bc40ae2c01d979f2bb5aab37968fa95dfa5d3dfd713ba87027123317116fcc1739fc49 (by decide +kernel)
  have h := advance (base := 2432) (i := 1150) hp h 0xdb3c527144364654394abc53d24310c6d49dc1db38c259d7a8d9cd3e147ebd93a8befadc2f2323cd2316aee (by decide +kernel)
  have h := advance (base := 2432) (i := 1151) hp h 0xde1db39c4b5bc40ae2c01bd4dae5cf9f2c42c513327106fcc6539f9dac4970f64071770d716b7ab7cb7dc23b38b3961d2f23926dddbcadc715cd2dc1aee3dbc74a8d (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1152 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1152, Sat v (unpack (saved i))) :
    ∀ i < 1176, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1152) hp h 0x9c44c7d8e9febd4c52daebad9c6e003616c3b7f644c7e640 (by decide +kernel)
  have h := advance (base := 2432) (i := 1153) hp h 0x9c4b5bc40ae2bd49f2e01439dffb3a9c9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1154) hp h 0x9d8ae2c019f24394abc1db3ab38b3b9c96582f2436718adc715c6dd24310cd2a8daee316 (by decide +kernel)
  have h := advance (base := 2432) (i := 1155) hp h 0xb3db3864a6ddc49b80640 (by decide +kernel)
  have h := advance (base := 2432) (i := 1156) hp h 0xdb39c44c7d8e9febd4c52b5bc40c01daebad9c89c6e0271ac646c3719e03422e046fa52768bc479ca39fbae6fb (by decide +kernel)
  have h := advance (base := 2432) (i := 1157) hp h 0x9c4d97379a939b2dd5481a9adf4df3df7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1158) hp h 0x9d571bbb0aa1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1159) hp h 0x4229c4d97379a939b2b5b71ca955d368fae2c01dd5481a9aaabdadb61c425ae4b86cde06e07c50c49c47baec16dfc7026dd (by decide +kernel)
  have h := advance (base := 2432) (i := 1160) hp h 0x9a79c4d97379a939b2c01b1d422e087136c36dd71ac3f9c6badb0d71d605 (by decide +kernel)
  have h := advance (base := 2432) (i := 1161) hp h 0xdb39a7a8b6eddf09c7605b5cc3fdad5117136dd7186389c9b41 (by decide +kernel)
  have h := advance (base := 2432) (i := 1162) hp h 0x9a79c4d97379a939b268fc01b5bb1da959ace0a71d6cdbadc409c6e06e07c47df99c9dfe718e09 (by decide +kernel)
  have h := advance (base := 2432) (i := 1163) hp h 0xe0b3019c4d97379a955d3a939b2ae2410a8dc01bd4b5b9acdd5481a9aaab6cd310725bb5c4039f724df99cadfec10723c64e09c1670559e9d8722c53465721c2570a6587204643a8bf431b3c2dfb4baaeede931671f71e (by decide +kernel)
  have h := advance (base := 2432) (i := 1164) hp h 0x9d45bb7265b7aa1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1165) hp h 0x4c79f8bd49a7aab68fe0d49d4b09c6b0dbd54f937b3b6c14 (by decide +kernel)
  have h := advance (base := 2432) (i := 1166) hp h 0x4c7d8e9fe382bd49a7488be5bece0e439b3d49d4b09c6bd5b0d37b4f6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1167) hp h 0xb3abd6b5bb1dc46c484f6527b0d7279c8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1168) hp h 0x48548d527 (by decide +kernel)
  have h := advance (base := 2432) (i := 1169) hp h 0x50136ec4c5cfb5c9c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1170) hp h 0xbd4c52bd6db0b3a302b5bbacc48bdc5274753e1aebc70ad4bc4bc54f5502db5e12b0db0c9c736348d (by decide +kernel)
  have h := advance (base := 2432) (i := 1171) hp h 0x302ae2b5bb0d7289c72fc485bc5bdc5024752faaeb (by decide +kernel)
  have h := advance (base := 2432) (i := 1172) hp h 0xb3abae302b1ddaa3cfbdb72ad24729a8d439e133c2e1436e430aebc70ad442fbc4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1173) hp h 0xb9e72f72e72da8d3a872cad49ad32da9068e72bd94a68a69646311604 (by decide +kernel)
  have h := advance (base := 2432) (i := 1174) hp h 0x439c4031164060462ab8c (by decide +kernel)
  have h := advance (base := 2432) (i := 1175) hp h 0xde073273132d4f673068e72be1771c332646bb3640648c4939f (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1176 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1176, Sat v (unpack (saved i))) :
    ∀ i < 1200, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1176) hp h 0x363e05 (by decide +kernel)
  have h := advance (base := 2432) (i := 1177) hp h 0x73568e4f53ba7349c6733badbaec4e9ca3e1669 (by decide +kernel)
  have h := advance (base := 2432) (i := 1178) hp h 0x6464773116406046f8b8a9cc (by decide +kernel)
  have h := advance (base := 2432) (i := 1179) hp h 0x302b1d66ebb2de0ae24c7b5bbac73773237ae16e18997aebb55c70d88e19e1adde615e1bdf5736c403116406046f8b8a9cc (by decide +kernel)
  have h := advance (base := 2432) (i := 1180) hp h 0xc33b3a602302ae2b5b439c40311604b8a9cc62cc07475aebc70526bf27382fca8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1181) hp h 0xbb3df5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1182) hp h 0x302ae2b5bbace1973ac33e1e71ce1de15739 (by decide +kernel)
  have h := advance (base := 2432) (i := 1183) hp h 0xb0d9c7ae27284c7d8e9fec01b5bbacc42e1fc6373b382b3d6fa71c4ee9c9bd6e11e1d6cd (by decide +kernel)
  have h := advance (base := 2432) (i := 1184) hp h 0xbd6db0722b4149d39f73c638e103c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1185) hp h 0x65e433ddb737 (by decide +kernel)
  have h := advance (base := 2432) (i := 1186) hp h 0x302b1ddaa499b5fbac37ae1ce125cf4309c7aebc70b5cd5cd243c2a8d42fad4b54 (by decide +kernel)
  have h := advance (base := 2432) (i := 1187) hp h 0xc01c63302ae2b5b4ee9c9b41e21e22e23b0d728b0c9c7db573dc07475aebc70502738bf2a8d2fc (by decide +kernel)
  have h := advance (base := 2432) (i := 1188) hp h 0x9f2439dde60cb0a4cab3c4c9b3a9c9436c6dbd4c01ae2302e207184ab49d4a4477d24311b0c4a6a8ddb5c0970abf44c345daee4c22faaebb084c04b4dbcb39 (by decide +kernel)
  have h := advance (base := 2432) (i := 1189) hp h 0x5f9a877404769f29d0aea3f640abe873fd24a8d483da83a8dde60cb0a4cab3c4c9b3a9c9436c6d73eae9db3c33c364a43114b1c05bf045ac3d4b23abdbc45dbddb39ae74b46dfb082fa (by decide +kernel)
  have h := advance (base := 2432) (i := 1190) hp h 0xbb3bdd4543254b93104b1383c05 (by decide +kernel)
  have h := advance (base := 2432) (i := 1191) hp h 0xdde9f2a875f94397409d0b3a60c476e259c29c33dd73f483742d9faead24dc57412f23f6a8d40abe8e26db5b0cae949d65ab3d474adc382316446ae7e273ab45ac05bc04b14ba4b9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1192) hp h 0xdb7635b2ea95460d7b (by decide +kernel)
  have h := advance (base := 2432) (i := 1193) hp h 0xc059ca57d9c95c89fcbe5748e29c3448c747436c6dc38312d24a8d9f24fa5d4b5c746d39499d45745a7ba83744adcdc4bd95307433b55634d9bc0316 (by decide +kernel)
  have h := advance (base := 2432) (i := 1194) hp h 0x9c65302fa56374b74ab16a20490316acb50774949e3e159e (by decide +kernel)
  have h := advance (base := 2432) (i := 1195) hp h 0xd87465be5d90b1474dadc74cd4cda0a5031b5aad7b5c19c6a94b169b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1196) hp h 0x436c6dbe5a93a959b25a1bd5c02c565ed47ed3959e4f149e3d2c35 (by decide +kernel)
  have h := advance (base := 2432) (i := 1197) hp h 0x436c6dc395f574eb4be2cb12d7bd49a48460d39c56b2e47edb9b2d4f1db23d2c35 (by decide +kernel)
  have h := advance (base := 2432) (i := 1198) hp h 0x436c6dc395f574eb4be2cb12465be5e2ed52e2d748 (by decide +kernel)
  have h := advance (base := 2432) (i := 1199) hp h 0x436c6dc395f574ea89b4be2c31ce2f9c65ee5aad39b04b03746db9db2c3cc353d2 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1200 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1200, Sat v (unpack (saved i))) :
    ∀ i < 1224, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1200) hp h 0xda32fadc1a8dd243f5d49 (by decide +kernel)
  have h := advance (base := 2432) (i := 1201) hp h 0xd495ed5eea939c69b2c02 (by decide +kernel)
  have h := advance (base := 2432) (i := 1202) hp h 0xe32d24a8d316342d947547537524333d2751750425a8f74f (by decide +kernel)
  have h := advance (base := 2432) (i := 1203) hp h 0xe32d24a8d465be5af5b16566bd5759316c567589d7bc8757e33a9074f75642549a3d249b755bf7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1204) hp h 0x436e32d24a8d49838ebc34b0bc2dc6752bcb997a899d35aab05da0be55c4465add5ef75f75e342a905f14ad3b5d5232d4dd4dc75d3d275c75b3fd75abf049a4db (by decide +kernel)
  have h := advance (base := 2432) (i := 1205) hp h 0xd24a8d2fad39ae63af (by decide +kernel)
  have h := advance (base := 2432) (i := 1206) hp h 0x9c23f7d24a8dda0bc0761e36adc43c530349563b074f0760a87 (by decide +kernel)
  have h := advance (base := 2432) (i := 1207) hp h 0xdce3b5556a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1208) hp h 0x465dd64b0bcb9977629c24ad32d3ee3f74eaa899d3b054afe3859be355eed24a8d316affd7eaa4c3c453db9452b04b073af349ae6ae9e31db44df (by decide +kernel)
  have h := advance (base := 2432) (i := 1209) hp h 0xdd659be355eed24a8d316affc3e4eae3940345ee30763530 (by decide +kernel)
  have h := advance (base := 2432) (i := 1210) hp h 0xbd4a449b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1211) hp h 0xc05a4f9b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1212) hp h 0xa89465dd6dd85ee4b04af59be356c5d24d7ea71c6da8daa4316361abee3ae3b9c24ad4acab13b6bebe374dbe3c (by decide +kernel)
  have h := advance (base := 2432) (i := 1213) hp h 0xbd5a489b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1214) hp h 0xa939c9a4be3dd997649f5b477335aa9c6abaabfb469f2e3ec56aded0747e3d2d06 (by decide +kernel)
  have h := advance (base := 2432) (i := 1215) hp h 0x4cac41d5cbde3d2508 (by decide +kernel)
  have h := advance (base := 2432) (i := 1216) hp h 0xa95a9434b3a03b231b40f (by decide +kernel)
  have h := advance (base := 2432) (i := 1217) hp h 0xb123313c4c7e3c5bb6b98c83c43bb842ddb4e41d7ba543b8adcae940f (by decide +kernel)
  have h := advance (base := 2432) (i := 1218) hp h 0x40fc43a479c6db2765ba8c45a4a3add7b3bb4b83af39ac96b0431cdb8c39c6da4ed6c (by decide +kernel)
  have h := advance (base := 2432) (i := 1219) hp h 0xc6da4ec5dc5bc6965048cc34 (by decide +kernel)
  have h := advance (base := 2432) (i := 1220) hp h 0xd7bdb240f3283ad65aa87c45765a4aba8658e43766ba731ce449ccc39c38db834ea85332a886ce621b6d (by decide +kernel)
  have h := advance (base := 2432) (i := 1221) hp h 0x31c518c42e05332767c6561d (by decide +kernel)
  have h := advance (base := 2432) (i := 1222) hp h 0xc33b0c768501 (by decide +kernel)
  have h := advance (base := 2432) (i := 1223) hp h 0xe45d7bdb447e65863aae9daf3b8481a4a9c3e3ba43a41a45c53c4ac3fba934ee4731ce46c42c6d332db164061db7a (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1224 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1224, Sat v (unpack (saved i))) :
    ∀ i < 1248, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1224) hp h 0xdb161de45d7bdb3649438ae9b7ac613b84816409c3c49a43 (by decide +kernel)
  have h := advance (base := 2432) (i := 1225) hp h 0xaeb73768e53d32daec67a61366eb81642 (by decide +kernel)
  have h := advance (base := 2432) (i := 1226) hp h 0xd9e67f76b76a769abf (by decide +kernel)
  have h := advance (base := 2432) (i := 1227) hp h 0x62376c640dbbb7b (by decide +kernel)
  have h := advance (base := 2432) (i := 1228) hp h 0xd9e67fd7b3b89c3a41a43aebd9676d648481c6de4addaddbb0bb08e4b71d6e2683a47a4a9c69cae4caec613de8d769b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1229) hp h 0xaebd9676d648c6de4d64643676e9c9ac9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1230) hp h 0xc6dd7baebd963b84819c3a43dace4e30b3d230376f331436439435b37 (by decide +kernel)
  have h := advance (base := 2432) (i := 1231) hp h 0x3d2422c6e3d1c7ebdfcb9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1232) hp h 0x65b66adb8a47770ba9c3136c (by decide +kernel)
  have h := advance (base := 2432) (i := 1233) hp h 0x76b30734ee514906569c6d9aa47673669 (by decide +kernel)
  have h := advance (base := 2432) (i := 1234) hp h 0x9ca2ef771651a6f543d69baac34db7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1235) hp h 0xe48b94e45775b12d9ec6da4ee49e4fdd3dd4dd57747733d3a4a6219cac33646e5067fe53e52dd163177259adb8642b83 (by decide +kernel)
  have h := advance (base := 2432) (i := 1236) hp h 0xa6d9c2779d7b73f6ce6ec642de1b6d3af778621b047777769c6a49 (by decide +kernel)
  have h := advance (base := 2432) (i := 1237) hp h 0x774d7bb12dd163159159adbce553314f8460e3eb2f9c64bfe3dafe4b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1238) hp h 0x77473f4603114bfe3dafe4a44b44b1b2fe3cdbcc3d (by decide +kernel)
  have h := advance (base := 2432) (i := 1239) hp h 0xc39db89ccd7ba6d7743b89c2a4aae9db3c36c33e5654c9c6e573316466cec3a39adbbafeb04b6e3af6e26ec (by decide +kernel)
  have h := advance (base := 2432) (i := 1240) hp h 0x9ccd7b63c77b3315a661d77a6cebfeb6c3af6e0db3c33646c3adbbb6e6e26ed76a9c7abf (by decide +kernel)
  have h := advance (base := 2432) (i := 1241) hp h 0x71876e9c9ac9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1242) hp h 0xb37b3aa4aa4b5a69ae9b25369909f4e3fdbca18d0953777c4b4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1243) hp h 0x4a44b44a6b2f380dbc4c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1244) hp h 0xe45d7bb48aebe48e54c37c39db83a2e589c3d97e3baafa41a4576de59439b38db3c36648e5a311e5b9c94a8460bcf34e6e0e5c4b05629c6abf (by decide +kernel)
  have h := advance (base := 2432) (i := 1245) hp h 0xd7baeb4a84603c132d730b08e5c4b05629c6abf (by decide +kernel)
  have h := advance (base := 2432) (i := 1246) hp h 0xd7be5dae63b89c3a45a41e3bae437976de45aeb5f9c53439e5a30347eb38b36db3e4f2ff6489a0311e5e9c977ee5b77d (by decide +kernel)
  have h := advance (base := 2432) (i := 1247) hp h 0x3793d2331332422303c3fc42c6e76f31cc7edb436eb0c (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1248 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1248, Sat v (unpack (saved i))) :
    ∀ i < 1272, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1248) hp h 0xaebe5dae4e45b96780d7bae63b89c3a43a41e5fe60a45e3bc526ed5189c7e4eabf9cc76a77a43077f (by decide +kernel)
  have h := advance (base := 2432) (i := 1249) hp h 0xb12e61631aebe5dae4e45b96780d7bae63b89c3a43a41e5fe60e3b37976de4e6489cc3407836467826ce781334640afedbbb7b6e2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1250) hp h 0xd7be5dae4ae63793b89c3a43a45e5fe62db3e49e46c6d (by decide +kernel)
  have h := advance (base := 2432) (i := 1251) hp h 0xd7be63adcaedb14b4aa50a52a54ac034949d6dd562 (by decide +kernel)
  have h := advance (base := 2432) (i := 1252) hp h 0xa52ac049d562 (by decide +kernel)
  have h := advance (base := 2432) (i := 1253) hp h 0x4b04f99c6b0d (by decide +kernel)
  have h := advance (base := 2432) (i := 1254) hp h 0xd9f5f9bec785a789c33fae3ba6eb1d53de6649de28aab68fe0c784c525b79d4aa1b5e (by decide +kernel)
  have h := advance (base := 2432) (i := 1255) hp h 0xd879d0aef9e8332710b4cdfb7019c4a947875b95fe786b9c (by decide +kernel)
  have h := advance (base := 2432) (i := 1256) hp h 0x6ddbb63b33ac9d0e64a939b29c29c39c42f1bb834978ebbab1ab1e78d78678ce41b983c4642787c1a78bab75fe9c778a789788aa1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1257) hp h 0xdb3790e64a939b2d87da7adcaedb4aaecd9fda0a7742be676ddbb6a54c24a9a31b3a2b15e68a7978f319b08e69aeebacb1d9b453da9468e3a0e0bb983c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1258) hp h 0xa60aa4bbc3283ada8534e35f360c39c6dc04d6c (by decide +kernel)
  have h := advance (base := 2432) (i := 1259) hp h 0xc42bac9c2e6b775ae97912f1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1260) hp h 0x684b62a9a3b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1261) hp h 0xe05e0c (by decide +kernel)
  have h := advance (base := 2432) (i := 1262) hp h 0xae9e6d (by decide +kernel)
  have h := advance (base := 2432) (i := 1263) hp h 0x64951831c5d3db3c50baee6c7405ae332c34db7635e6ebac9c2e6f3283ad65a650a88c5b621c11b6d7926cea9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1264) hp h 0xe64a939b2a95b94db35d3e6a31ce70a87beca8940f791e28e6faab9c2702e3b47ec53 (by decide +kernel)
  have h := advance (base := 2432) (i := 1265) hp h 0x7186379c9b3a (by decide +kernel)
  have h := advance (base := 2432) (i := 1266) hp h 0x740e71b14e64a959aca939b2aebd87e3baeec013029b4bb3a946485ad6464a4477bece28795aab6d16f94b479459fe723117934c0aecc0953b4a6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1267) hp h 0xe71e64a939b2a95740e739c3774baec33c346464a4477bece2878573f4b1aabae6311e3c6e0c3d4b459f794 (by decide +kernel)
  have h := advance (base := 2432) (i := 1268) hp h 0xe74e64a959aca939b2aebbece3dd995aa7649c64e9e3eb0d4f84f99c332db1d30279653dbdba02aec4a86f953b (by decide +kernel)
  have h := advance (base := 2432) (i := 1269) hp h 0xe75e74e71e64a959aca939b25a56f3729b49613d72de8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1270) hp h 0x3786d17976e26ed (by decide +kernel)
  have h := advance (base := 2432) (i := 1271) hp h 0xe64a95e74a939b2e71de8613c6dc3a33cbbdb14d87aee9b4a945ad4c79f8c019acc116e6e77aab68eb0bb087976e26ed (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1272 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1272, Sat v (unpack (saved i))) :
    ∀ i < 1296, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1272) hp h 0xe74bbde64a939b2e71de8e76baee75a95613c6de78331422c373e1db434be476c2aab (by decide +kernel)
  have h := advance (base := 2432) (i := 1273) hp h 0x3314227983e1db434be476c2aab (by decide +kernel)
  have h := advance (base := 2432) (i := 1274) hp h 0xe64a95e71e75a939b2e76baebace74bbde79aece7ac0168ee4cb08b0d6e29c76ed (by decide +kernel)
  have h := advance (base := 2432) (i := 1275) hp h 0xe71b14e64d87aee9b4a945ada939b2c01bace76baee75e74a953bbbbde79aec62376c33ce7ac17e7baab6d17996e26ed6059c7b0d (by decide +kernel)
  have h := advance (base := 2432) (i := 1276) hp h 0xe75e74e71e64a959aca939b2aebb1d302e7c32d53dbb2c06aecc3f331d7277a613 (by decide +kernel)
  have h := advance (base := 2432) (i := 1277) hp h 0xc025ec7769f9621792 (by decide +kernel)
  have h := advance (base := 2432) (i := 1278) hp h 0x9ac660d7234e613c6dc11c39db8360b04e7e9c6bb939a3b1a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1279) hp h 0xe7d9c3e743b839aae6b0434e (by decide +kernel)
  have h := advance (base := 2432) (i := 1280) hp h 0xdb879de64a95360d87aeb32db18e7d9c3bb89c2e74e71b149c69c7c96bb979cc31e80a9a3b134eae66283f75ad78ba9463079bb9e79a (by decide +kernel)
  have h := advance (base := 2432) (i := 1281) hp h 0xe7d9c3bb89c4e71b14e64a939b2a95d87c6dc11c39360e81b165ece7e9b49f9628a945ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1282) hp h 0x79f71d360c1a64279eab7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1283) hp h 0xe7d9c3bb89c4999e64a939b2e76baee75e74e71b14a95d87e7fb13b95e829ccb997a3c04b849b49fb7a2a945ad6287a1e83bad9c6e81bb97a03a4d6949e (by decide +kernel)
  have h := advance (base := 2432) (i := 1284) hp h 0x99c9c6ca2c96c6dc37 (by decide +kernel)
  have h := advance (base := 2432) (i := 1285) hp h 0xe7d9c3e75e74e71e64a939b2d87331422c6ec7ee85d9ab16bad5ec9b49f9e42 (by decide +kernel)
  have h := advance (base := 2432) (i := 1286) hp h 0xc6d7a3c04d679fb (by decide +kernel)
  have h := advance (base := 2432) (i := 1287) hp h 0xb94e64a93a959b2e71e74e76baee7d9c29c3bb8e86e843bba856542f16ec6cadb7ae6baa3a26e06e2e879ccc3ac11dbb33cb6e6e66cea9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1288) hp h 0xe885f59f89faa9a4c751e9c29c9c33c34684646db7ae65d646bb2e (by decide +kernel)
  have h := advance (base := 2432) (i := 1289) hp h 0x9c9c33c34646db75d6b2e (by decide +kernel)
  have h := advance (base := 2432) (i := 1290) hp h 0xb5ab896507a4c1b604ac1603633a95635 (by decide +kernel)
  have h := advance (base := 2432) (i := 1291) hp h 0xc317a5db2b59 (by decide +kernel)
  have h := advance (base := 2432) (i := 1292) hp h 0x6537a75ff621e8bdb77a6be0c0d7a46fb3cf (by decide +kernel)
  have h := advance (base := 2432) (i := 1293) hp h 0xe885f5d5cb5ce8ce899c89c7b4846be8ad9cbaec03512634630e8dd8db62bff9c2b5b50971c62caecc1b9cc613b8a604ac1603614a959ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1294) hp h 0xc1baebe88475b6264b9c2c07b5b50962caec9cc613b8a604ac1603614a959ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1295) hp h 0xb14e88ddcd87e89e8eb4bae4ae67a97a84cc5d69c9b4d9b4e8f6536286845add7ba94 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1296 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1296, Sat v (unpack (saved i))) :
    ∀ i < 1320, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1296) hp h 0x7aae885f5d5ce909b2a93a46e8c9c7b489c29c454446be8ad9ca72a4c61c6345ff6306217a6e8bdb7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1297) hp h 0xe909b2a939f6aebe88475ddce91d97a427a87ab50962c61caecb93613 (by decide +kernel)
  have h := advance (base := 2432) (i := 1298) hp h 0xe885f5d5cb48e909b2a93a469c8359e8cd8240ae9271c63c646670a42c33b299c2a4a7ac7a46fb3cf (by decide +kernel)
  have h := advance (base := 2432) (i := 1299) hp h 0xe887ad7a9b4b621e93db3670b585f549dd7ba52adc649328c50a4ac34db7650b6dc5b6ce (by decide +kernel)
  have h := advance (base := 2432) (i := 1300) hp h 0xc116ce792a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1301) hp h 0xdb76507ae635b6de959ccc5b7a33289fb31b (by decide +kernel)
  have h := advance (base := 2432) (i := 1302) hp h 0xe885f5e9349db61db36707ad7a9b58b4b621e94a93a959b2e96c34b5abaedbac4f7af (by decide +kernel)
  have h := advance (base := 2432) (i := 1303) hp h 0xe97c1be93db3e885f5d5cdb763ac3474ca74adcd5da93a959b249ec03c6861db8861f604ac1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1304) hp h 0xb61adc31ba52a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1305) hp h 0xe98b5ae97c1be885f5e9349ddb346bbffb2e3af7ae7b05d6c446cdc40e99328d62ae9d7ba429c2684 (by decide +kernel)
  have h := advance (base := 2432) (i := 1306) hp h 0xe97e88ddce9aae64cc5d69c9ae47a8e93db3d7b603a4ce65604c68adcb8861d (by decide +kernel)
  have h := advance (base := 2432) (i := 1307) hp h 0xe88ddc5f5d5ce93db3e97c1be9879db54e9aae4ae67a84cc5d69c9e9ba93a959b25d3b5ce8f4c7c039c79c29c4634e6f78766d4495fec447b49cf604b5dac17b37b2aa17b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1308) hp h 0xa939b2e9cd87b4db419b4638a944cbd5e49db15e995c1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1309) hp h 0xe9ce9d9c9e325d6d5eda1adc (by decide +kernel)
  have h := advance (base := 2432) (i := 1310) hp h 0xe88e9e7a9b4be9c67048bb60620d87adcda0a79a509d3a9ab1731b5c1a949b45b9b167b59c7b9d78b6cd (by decide +kernel)
  have h := advance (base := 2432) (i := 1311) hp h 0x9ccc3ac11dbb33cb6e6e66cea9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1312) hp h 0x790a939b2a95e9ce9e620e9f31c5184d4667a8b6e2ba8658ea0c6dc04c5dc6948c (by decide +kernel)
  have h := advance (base := 2432) (i := 1313) hp h 0xb03a939b2a95630b1c49e668357c4dbb4bad68c9c67b6bb9a9a3a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1314) hp h 0xa939b2a95e88e9c7bab12ea1b14b03afbd5eea2c1a78b7b99c77b8c02c6761db82642ab77b734b49eb3f5a7638670 (by decide +kernel)
  have h := advance (base := 2432) (i := 1315) hp h 0xe326389c9b41 (by decide +kernel)
  have h := advance (base := 2432) (i := 1316) hp h 0xe9ce88b12a939b2ea3db274dd5eea467048b5a7c31bb44f4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1317) hp h 0x5a7c3158ed9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1318) hp h 0x668db2a47abaa49c4d642c67b8261d (by decide +kernel)
  have h := advance (base := 2432) (i := 1319) hp h 0xea5d7be9ce88b126707a948bb4bea6db2668c4fa4aea79c639aafeb0331c518667a8bba86e2658e449ccc3a6cedbbb6e (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1320 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1320, Sat v (unpack (saved i))) :
    ∀ i < 1344, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1320) hp h 0xe327bb9c9aca (by decide +kernel)
  have h := advance (base := 2432) (i := 1321) hp h 0xea5d7be88ea9670ea8a51adc (by decide +kernel)
  have h := advance (base := 2432) (i := 1322) hp h 0xe9cea5d7beaad5e499adca50 (by decide +kernel)
  have h := advance (base := 2432) (i := 1323) hp h 0xe88adcaeda51449 (by decide +kernel)
  have h := advance (base := 2432) (i := 1324) hp h 0xd7bb124caeabaebd9aa47a467bf3145117bed5b7bd358b0b4307bc36437a (by decide +kernel)
  have h := advance (base := 2432) (i := 1325) hp h 0x9c7354c6dd7b40beace88eab3c5ddcb12591364dbcb2f4609c9a4bd2d3f74819c2e11a42 (by decide +kernel)
  have h := advance (base := 2432) (i := 1326) hp h 0xeabd7beac328354c6dc353d2e883c5b48ae6d0246ba4bb2e9c9460 (by decide +kernel)
  have h := advance (base := 2432) (i := 1327) hp h 0x499ead9c7d7beaceabaebe8847540b354afec6d4b4eae7c0d39db7eafd963f75139c2485a42 (by decide +kernel)
  have h := advance (base := 2432) (i := 1328) hp h 0xd7beace88eab3c5b48499328eb0311c40477a429c2684ae9db3c33437d9c43e (by decide +kernel)
  have h := advance (base := 2432) (i := 1329) hp h 0xd7beace88eab3c5b947bac447c1a4acc9c34db7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1330) hp h 0xeabeb1eb2312d7beacb48ead7c2e8c3ad5183afc59c34a4b (by decide +kernel)
  have h := advance (base := 2432) (i := 1331) hp h 0xd7bdb265ab03c4140ba469c7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1332) hp h 0xeabeb1eb2312daaa419c4d7beacb124cae883c5b48d9ca4b43ec59518eb4c31542d9aa463d2546508 (by decide +kernel)
  have h := advance (base := 2432) (i := 1333) hp h 0xb124caddee88eab3c5d7beaceb1eb2312eb34cbeb59c97c35a9460436574d2fc6dafed2e (by decide +kernel)
  have h := advance (base := 2432) (i := 1334) hp h 0xeab99cca2c6d9c7be4eb6a939b2a95d87b124cab50a86c313ad49e3afd395f37c57c46fcd389c9a7351ec599fa5183a4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1335) hp h 0xb5b302485bdc (by decide +kernel)
  have h := advance (base := 2432) (i := 1336) hp h 0xa939b2a95eabaebe884757cabdc7c949334a3b77c8bd65d37c7d39c33c16db72efbd07c646bae6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1337) hp h 0xdb779db54a95635a933059b2e88eab3c5bd69c9c32be5d5249074857d46be3cae66283ee6845ad7cca9e7cb (by decide +kernel)
  have h := advance (base := 2432) (i := 1338) hp h 0xa939b2db779db54eba9ca51651ea233af7cc9fa6287cb5ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1339) hp h 0xeabb12d39b5a4f1db9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1340) hp h 0xeb6a939b2a95e88eab3c5aeb47599c9c7ca2be4c6deb7499328c353d2eb89c29c33bceb9ebc635ebbb5f43051635cbd6ae69c946bbe5d52748 (by decide +kernel)
  have h := advance (base := 2432) (i := 1341) hp h 0xeb6a959aca939b2b124caaebe88475b5c7c34f4511512e4050f9c4a03b1d302378432b5fbeb430 (by decide +kernel)
  have h := advance (base := 2432) (i := 1342) hp h 0xeb6a939b2aebe88475ebe9c7ebdeb8adcaed7ceb14eac9c2d9fa7b49da9e35c9d4e99b5eb533b05b6a747cd4cb5c1b15 (by decide +kernel)
  have h := advance (base := 2432) (i := 1343) hp h 0xeabebf310b97311477312eb6e883c5d87adcaed7cee99a7ca754497019d7b52a94b4e7cf5b9 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1344 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1344, Sat v (unpack (saved i))) :
    ∀ i < 1368, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1344) hp h 0xeabebf311477eb6a939b2e883c5b48437c33be0512 (by decide +kernel)
  have h := advance (base := 2432) (i := 1345) hp h 0xe88eab3c5eb6a93a959b2ebf311312c407bab5b9c2ec0ec1db34385d3e6fc613ad328c6d46bc44c38be5db7635cc9748a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1346) hp h 0xd87ec2e88eab3c5e3d5aa9c6b169b4e3e465bbf7d2dbbbd2a89bed31c3c3adcaedadeeac3c2449d7ba9abe1c1ea9431b4335c1ab7789b967d1403c559d17d0b5daa1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1347) hp h 0xe88eab3c5ec2e3d5aa9c6e3ec56ec3b1447ed99beddb2b3f433ab759a7d3a9549e (by decide +kernel)
  have h := advance (base := 2432) (i := 1348) hp h 0xeabe883c5ec2465e3dd995aa9c65ecc83b12ec43d13d2aeb65e4304f4796a027c79f99f262834d7d5be2c06be59c453bb1daec7d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1349) hp h 0xec3b14d87ec2e88eab3c5e3d5aa9c6b169b4a945ada959ac465d995ecc83b12ec43d13d2bed7d7ec546be307d69c95a1bd6545 (by decide +kernel)
  have h := advance (base := 2432) (i := 1350) hp h 0xeabe883c5ec2465e3dd995aa9c65ecc83b12ec43d13d24f4ec3b14d87b169b4a945adec6a06ab75a44334f1b3edb9ec5b4046b (by decide +kernel)
  have h := advance (base := 2432) (i := 1351) hp h 0xec4ec2e88eab3c5e3d5aa9c6d99465aeb475b129f25ecc833d13d2ec759a433b41b439c9389e3030346bae4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1352) hp h 0xec2e88eab3c5e3d5aa9c6ec89b2a93abfaeb4759aea25d99764b12ec45a749addcae45447a8a41d1b43ed04 (by decide +kernel)
  have h := advance (base := 2432) (i := 1353) hp h 0xe88eab3c5ec2465ec89b29f5cb9c6dec946be30e3f533 (by decide +kernel)
  have h := advance (base := 2432) (i := 1354) hp h 0xecad88 (by decide +kernel)
  have h := advance (base := 2432) (i := 1355) hp h 0xecad81 (by decide +kernel)
  have h := advance (base := 2432) (i := 1356) hp h 0xecaeccda55305c1dc29e9a8d9b9d24462461a119c97da7d95dc7d8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1357) hp h 0x7db7d9a8d7d8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1358) hp h 0xab27deb2ca119b94cf9e97dd2fc7dc (by decide +kernel)
  have h := advance (base := 2432) (i := 1359) hp h 0xecaecc9b29f7d8c7e9dbea93dd2603d7b460a4a9f5d8aa979ae990ecd714a8cea95ed7185dc6045159d74cad5ca49a45d7fac67e87e77e6ac8ac77e57e49c29c3aa44acdbfdc17e373feceecf7e27e198f7e05ad7df52f5a13f1ad943c7dd44955e47a40a (by decide +kernel)
  have h := advance (base := 2432) (i := 1360) hp h 0xeca436c6d9b2a93d7b460a4a9f59f4ecdd24a8d2fa44675e3f14ef563cd24ba403310d0dd10e3ed097c3d1bd469c343c9ff4f84494527ea (by decide +kernel)
  have h := advance (base := 2432) (i := 1361) hp h 0xeca9b22fa7db5d04cf43c7dd44955e47a40a (by decide +kernel)
  have h := advance (base := 2432) (i := 1362) hp h 0x9b2a97a939ae990ecda4aed1a8cea95ed7187475dced09d7d5ca49a45e3cd7f7e87e77e67da9c3aa4abcdbfdc1a1b73f7ec7ebed29e9a8d9b9461 (by decide +kernel)
  have h := advance (base := 2432) (i := 1363) hp h 0xa97a93d7c3e59e99eca8d9b97eed00462dc4dc5acca55a32499ae07ed5099c2a42 (by decide +kernel)
  have h := advance (base := 2432) (i := 1364) hp h 0xeca9b2a93ed39c9d9c43e9ae990a19ac9a4ca379f6ecdea976ed5ca469c7634ed42fa7db5d04cf52c78d6cdc44c409cfa42d557f07efad040a (by decide +kernel)
  have h := advance (base := 2432) (i := 1365) hp h 0x9d19b2a939f59c23cd5164493b0552ad0452afd40d7ea358d097b8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1366) hp h 0x9b29f4d89a93475ed6d97a42513c48 (by decide +kernel)
  have h := advance (base := 2432) (i := 1367) hp h 0x53e53f7f1abf (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1368 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1368, Sat v (unpack (saved i))) :
    ∀ i < 1392, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1368) hp h 0xecaecd9ae9b29909f49f6a93d89d8bed39c9d9ca37a4ba1943e7f7b93ed5d2430ba8dc6d2fa7db75e5d07f64efcd24c2403310db53c2c58c599d4ed77f57f47f39c3dd0a41aafc464393c132d4b6ed849d7f252bad0382 (by decide +kernel)
  have h := advance (base := 2432) (i := 1369) hp h 0xd24a8d9c3c40c483113c236ee14 (by decide +kernel)
  have h := advance (base := 2432) (i := 1370) hp h 0xecad7bbd6d24a8d5f1edaa429c251633f43b3107f8c6dcd2316b4d (by decide +kernel)
  have h := advance (base := 2432) (i := 1371) hp h 0xac3ed9c03bd6b3a9f2dcf7317f9430305379c574399cf4755137abedb604b8ab8c9cc62a62c5ffa429c4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1372) hp h 0xeca2fa342d55b4d (by decide +kernel)
  have h := advance (base := 2432) (i := 1373) hp h 0xc447fa40adc2b8eedd9e9a8d9b9462 (by decide +kernel)
  have h := advance (base := 2432) (i := 1374) hp h 0xd5ba469c7ed9b5f302ac4ac351ed91a00c03a719f2ecdc686047fd6349dab8b3b5ede63078d7fc4cfdc1b4d4627fb342a8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1375) hp h 0x3b056fb63403452c58 (by decide +kernel)
  have h := advance (base := 2432) (i := 1376) hp h 0xecaed951ed91a009fabd6a71ecdb5fd5b64b302a46653edfd24a8d5f12fa7fb342b4d43c4cfee0c4451643a31043bcd2c6d (by decide +kernel)
  have h := advance (base := 2432) (i := 1377) hp h 0xecad24a8d2fa9c443c4cfa46abac413d23fa508491500 (by decide +kernel)
  have h := advance (base := 2432) (i := 1378) hp h 0xd7bd24312a8d5f17ffee2b4d3423167fe3ef40b9d19c7c41a46 (by decide +kernel)
  have h := advance (base := 2432) (i := 1379) hp h 0xee1ac4ac3ed9c03bd6b419f2ecd4714324994cbb1d9c4ee3c686047fdd5c5ff9daa46b8bc314cf3b55feb4d800dc1316462a8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1380) hp h 0xe3d433504 (by decide +kernel)
  have h := advance (base := 2432) (i := 1381) hp h 0x40be159c7739b0de23 (by decide +kernel)
  have h := advance (base := 2432) (i := 1382) hp h 0xed9b3ab41d7bee5ee4edc998cc1dcf379ac3ee6de03118016046ceb8a9cc (by decide +kernel)
  have h := advance (base := 2432) (i := 1383) hp h 0xecad9da09ed9bd6b41b3ad7bac3ee5ee4dcfedc379997998a14adfae8b55c70439b1bb56ba3ee7dd6dd7b0258b7063f8e2049de242ef8033645276e9802eda502e1bb7c9cc62c738bf2a8dad4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1384) hp h 0xecad98ae2b5bc0130258bc4062cdf0c07db5475c70502738bf2a8dad4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1385) hp h 0xdd7d9bed9b21805b3a80451ed91a00c03a719f2ecdc6876e6047fd6349dab8ab8b9cc3b5ee99989c45ff62ab8c305ede63078db074cf452b4d800dc1316462a8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1386) hp h 0xecad24a8d3123107facd2342b4d (by decide +kernel)
  have h := advance (base := 2432) (i := 1387) hp h 0xd24a8d3423164d94dc36c3d248d520bf9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1388) hp h 0xeca9c2bc9d24a8d2fadd7d9bed951ed91a00bd69f2ecd305389eebc595169d4b053b5eecb4d43c4cf4cbee0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1389) hp h 0xeca9c23f7998ed951e806bc9d24a8dbd69f29ccbc3eedb06731430c575169cf311310aeacd22f2b4d440316 (by decide +kernel)
  have h := advance (base := 2432) (i := 1390) hp h 0xecaed951e806bc9d24a8d2fad95a719c29c5eeec6d43bca28083123d2c4480743a (by decide +kernel)
  have h := advance (base := 2432) (i := 1391) hp h 0xd9d61eed9bd6b3add6dd7706eead24a8d80ac1c8093a8eefd98bacb5b48158b5cf439e20eda2ef527 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1392 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1392, Sat v (unpack (saved i))) :
    ∀ i < 1416, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1392) hp h 0xeca9cfd24a8d2fa9f231131080bdb35d3e6ebac9c233fe6faea43a2f243b440c6d316cd2b4d (by decide +kernel)
  have h := advance (base := 2432) (i := 1393) hp h 0xbd65169c2dd3ee6481 (by decide +kernel)
  have h := advance (base := 2432) (i := 1394) hp h 0xecad24a8d44680eef0ee8a95a71ed9471c44ef2311310ef1a5880dbc93a880c (by decide +kernel)
  have h := advance (base := 2432) (i := 1395) hp h 0x9c3dd4ee6481 (by decide +kernel)
  have h := advance (base := 2432) (i := 1396) hp h 0xecaef0504ee8a959aced9bd6b41d24a8d2faef331240b9c7b5cc415113d280fef4b5b4939c4508500bc74914903fa507 (by decide +kernel)
  have h := advance (base := 2432) (i := 1397) hp h 0xd9ded961eef0ef5604d5cb8ab5c9cc9c76ce781 (by decide +kernel)
  have h := advance (base := 2432) (i := 1398) hp h 0x81063078dc314cf5feb4dc2c800dc43163aaa8d (by decide +kernel)
  have h := advance (base := 2432) (i := 1399) hp h 0x9eca8d7ee3aadc58119c2ae2b5b73862c (by decide +kernel)
  have h := advance (base := 2432) (i := 1400) hp h 0x3aadc4dc5c288119c2ae2b5b73862c (by decide +kernel)
  have h := advance (base := 2432) (i := 1401) hp h 0xd94dc4dc5a90c288119ad9c272c812bf262c (by decide +kernel)
  have h := advance (base := 2432) (i := 1402) hp h 0x9f2b5b4c7c4062c72d6cdbf23575026e9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1403) hp h 0xeca9c7ed9c03c689dab21618b3a637ee8a9551ed91a00a719f2ecdb8bb8d3b5ef7ef82faef9efa81338eefb9989c4ede5ff30562ab8c (by decide +kernel)
  have h := advance (base := 2432) (i := 1404) hp h 0xeca2fad55eddb4d5353438146dca8f (by decide +kernel)
  have h := advance (base := 2432) (i := 1405) hp h 0x9989c45ff62a6e5c449cfefd816815aa17b1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1406) hp h 0xc689dac116efbc3efe78def74cf74fb4d535a8f814 (by decide +kernel)
  have h := advance (base := 2432) (i := 1407) hp h 0x9c2eff3243a8811c2cef79d1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1408) hp h 0xeca9c7ed9b21618b3a637c1bee8a959ac51e9fac03a71ecdc11818817a0eefc6046166027b3a8d2faf00bacb5be0c50962c3a46c46e9bf2502 (by decide +kernel)
  have h := advance (base := 2432) (i := 1409) hp h 0xeca2fab3a602bacb5be0c50952c6c4b4d81aa8f819 (by decide +kernel)
  have h := advance (base := 2432) (i := 1410) hp h 0xb4fb4dedd4cf7b278dc449cf7b1816aa1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1411) hp h 0xef6ee8a959aced9b21c03a71b3aecdc1b637618d5cb57b5c99a9c778178b631f019ccb8a6176049eeac16166027b36019ada90aadd9481bf029c2f039b9a8f5358143243a8811a67630 (by decide +kernel)
  have h := advance (base := 2432) (i := 1412) hp h 0xa8da90ac2d947e1a699b43a8b4d814a8f (by decide +kernel)
  have h := advance (base := 2432) (i := 1413) hp h 0x81cca23fab57c41 (by decide +kernel)
  have h := advance (base := 2432) (i := 1414) hp h 0x81e81d74f7d0800 (by decide +kernel)
  have h := advance (base := 2432) (i := 1415) hp h 0x9add24a8d4493b0f07be49c7b5c81fc419d13d2756508bc7 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1416 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1416, Sat v (unpack (saved i))) :
    ∀ i < 1440, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1416) hp h 0x5d561249d9a29d149ec41820b5c (by decide +kernel)
  have h := advance (base := 2432) (i := 1417) hp h 0xbd6b41b5c4f4c41e403d23fad83508491ab8500 (by decide +kernel)
  have h := advance (base := 2432) (i := 1418) hp h 0xecaed9bd6c599d49c25169c4d24a8d2faee8a9551ed91a00ecda19a90f09316b4d43cf0a4cf4cbee0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1419) hp h 0x9c4f06c6dd24a8df0b9ad821bc9ed9bd6c599d49c2516a719c377451e9faecd81e81d6eef087d0316c58b4d4034ef (by decide +kernel)
  have h := advance (base := 2432) (i := 1420) hp h 0x9c4ed9bd6b41f0cbe49c7b5cc413d23fa508491500c19ab77ec (by decide +kernel)
  have h := advance (base := 2432) (i := 1421) hp h 0xeca9c4d24a8d2faed9f0b9ad821bc9f0d807c31b1c3d2b5c81fdb550860dbc7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1422) hp h 0xeca9c39c2998d24a8d2faed9bd69f2516430f0e5214993b036c3d27beb5f43cb5c389b4d9c734248d7fb520a90bf99ad821 (by decide +kernel)
  have h := advance (base := 2432) (i := 1423) hp h 0xecad24a8d2faee8a95ed9512be051e9fa9c2f0f311312bb73b25d343780badbbc9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1424) hp h 0x311477c40e6e822e1e (by decide +kernel)
  have h := advance (base := 2432) (i := 1425) hp h 0xecaed9ae2bacb5b302f11b1d432d24a8d2faee8a959acbd6bec825e284ab795aab70a3786c26f9703511ca26e95509adb5cc6d4c28249c7de9bf438e823 (by decide +kernel)
  have h := advance (base := 2432) (i := 1426) hp h 0xecab1d432b5b5096c4b542fa42fe14502beb36ebc5aab4853789c7511b5c (by decide +kernel)
  have h := advance (base := 2432) (i := 1427) hp h 0xed9ae2bacb5b302f11b1d432d24a8dee8a959ac51e9faf12f13db53c26e9b0c3a4e12be4aab9c76c2b5cbeac4c (by decide +kernel)
  have h := advance (base := 2432) (i := 1428) hp h 0xee8a95ed9bd6b3af10ae2bacb5b4c7302301d8dbd15a1826f11c59f149a749d36373c5113c2b5cc489c748de11c16aabaae7845b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1429) hp h 0xed9d5cb5c9c7c1bae2c01e727186edddc9c9827ee8f04a95eeaee99acac16169cca8d601f029ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1430) hp h 0xf169989c373f475ed9d5cb5cc1becda7151ec03b21ef6f049fa618eeaac16167b3a8df00f039cc9b98283166015359ada90f055ef9d4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1431) hp h 0xecdb044cfdb9bee52f7da (by decide +kernel)
  have h := advance (base := 2432) (i := 1432) hp h 0xed99f2a8c9d79c95d6b303f63b5f169c373fddc4ccdde574d5cb5cb2af184cb55e40ab3344943cae9beedb57da829 (by decide +kernel)
  have h := advance (base := 2432) (i := 1433) hp h 0xecaed99f2a8c9d79c95d6b303b5f169989c373f475b31305d5c82b82a2faf1934231646e4d9499 (by decide +kernel)
  have h := advance (base := 2432) (i := 1434) hp h 0x82c4d946e499 (by decide +kernel)
  have h := advance (base := 2432) (i := 1435) hp h 0xed9ea4f169989c373f475a8c9d7d5c9f29c9f1a82b5d65dc9e9a8d82ab31b309b93053b5f1bdc17d846182d7da (by decide +kernel)
  have h := advance (base := 2432) (i := 1436) hp h 0xea4d5cb5c9c7f1cc03f17634 (by decide +kernel)
  have h := advance (base := 2432) (i := 1437) hp h 0xed9f1dbd6ef6f15f0fc599a6b5bf1450949dbece28e67aabaa27845b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1438) hp h 0xecaf1e9c9be5b5799a4caed9b5c9c89c7f1dd24a8d2fae3bae2bac4c7830c525cf488e0f9f83a1e28c3352c82f2fc4a4aee4a645dbf48234c338e82ede9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1439) hp h 0xeca4b8a8d2fac334a44b1e3cbf03ee4b6ae745d3164b27f882ea90 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1440 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1440, Sat v (unpack (saved i))) :
    ∀ i < 1464, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1440) hp h 0xf1e9c9382d42aa25b7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1441) hp h 0xecaf1e9c9be5ed9f1dd24a8d4462fa9f2a875f9bece287404b84837859d0dd9aab83255ec81dc5324d9f831aa340a752be8d4ef20db349d5bb474f21316383e3cbc04b14ba4b9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1442) hp h 0xa62aa4f1e9caed9c81a8683438340ae3ce2abe757d833 (by decide +kernel)
  have h := advance (base := 2432) (i := 1443) hp h 0xed9e3ce2ac6c9d7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1444) hp h 0xed9f1dd24a8d9f245d4b24c982eb32a8f460835 (by decide +kernel)
  have h := advance (base := 2432) (i := 1445) hp h 0xed9f1dd24a8da833a8f1e9c9be5ecd82f8388374a0d3e4d74cb3b15d8f249cebf056c836f25383add4ce (by decide +kernel)
  have h := advance (base := 2432) (i := 1446) hp h 0xb5799a4caf1f9c29c3f22ed9b5c9c7be43bc998f1e9c9f1dd24a8d9f2ecdbe9a62aa4f23430f265cd9fca9ad525cb5c840b4605f14a0383b357fe5da4cb342d3c4ce (by decide +kernel)
  have h := advance (base := 2432) (i := 1447) hp h 0x49ddb3b5799a4caf1f9c29c3f22f1e9c9be5ed99f2d9fae9449f279d4b5e3f6382f21d425bba9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1448) hp h 0xecaf1e9c95d4ba499a4ca4faf1f9c39c2998a70be55c4ed9f1dd24a8d2fa58535c460430d45d7ba9a75d4cba955c75c5839a907fb342b50d4049d3a452c6e95b542faa9b54 (by decide +kernel)
  have h := advance (base := 2432) (i := 1449) hp h 0xae7bc04b63ee (by decide +kernel)
  have h := advance (base := 2432) (i := 1450) hp h 0xecaa8d2faf2a34231683a7f86dca90 (by decide +kernel)
  have h := advance (base := 2432) (i := 1451) hp h 0xecaf1e9c94faf1f9985d4ba499a4ca9c29c3f22475be55c43bca70436c6ded9f1dd24a8d2fa9f2f29f28c3352c5e1d444cb5849a2c35d4e83883b5c7f2b4a05c5b35aaa460 (by decide +kernel)
  have h := advance (base := 2432) (i := 1452) hp h 0xecaed9f1dd24a8d2faf1e9c95d44faba4f1f99a9c29c34caf22f2ca7b83df27f284e135c83c (by decide +kernel)
  have h := advance (base := 2432) (i := 1453) hp h 0xecaa9a837841ed9f1d310311d24a8d4469f29d17d047cb5d8406ee83f2f2a90aa083e5b5316 (by decide +kernel)
  have h := advance (base := 2432) (i := 1454) hp h 0xecaed9f1df2d311bb5a9a3b3d7ba95310464312471d24a8d4469f2bae436be5c344bac6d83b59edb7635845748bd38448434033c2f2ea81a78be83a840abc33484783b5842bda835341add342a8f3436dc (by decide +kernel)
  have h := advance (base := 2432) (i := 1455) hp h 0xecaed9f1df2d310312311d24a8d9f2e6eba3bac9979c29c3bb733f785d7ba9a475a958385d37c73b2449f2f9c9c449cf43ab5d43b2f2c6dcd2b4d31683e440a90bc99ad821 (by decide +kernel)
  have h := advance (base := 2432) (i := 1456) hp h 0xed9f1df2d311477c33ba7f15db2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1457) hp h 0xecaf31f30dd3d9fdb3ae9ed9f1df2d311e6e310312d24a8d9f2a71ef6c44671aa29cf43a4497b1aea43b8462f2c6dbc9cd2440b4d316 (by decide +kernel)
  have h := advance (base := 2432) (i := 1458) hp h 0xf31f30db3ae9449ae8475f329c9ed9f1df2d3124719f2aea55e3f640a848b33847460f2f (by decide +kernel)
  have h := advance (base := 2432) (i := 1459) hp h 0xed9f1df2d312f339cfa5baa4de2a0f84a8497c7f31f30db3ae9449ae8475f329c9d7bf2fa955d3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1460) hp h 0xecaf329c9f31f30ae8d9fed9f1df2d310464312471d24a8d4469f2475f339cf3b5a7edc475284c842f34460b31b30b2b30545c84badd342 (by decide +kernel)
  have h := advance (base := 2432) (i := 1461) hp h 0xecaed9f1dd24a8d4469f2f2d311310477464f31f30dd4f329c94baf35a874839d0dc5aea7522f2474316ae7bc045445a (by decide +kernel)
  have h := advance (base := 2432) (i := 1462) hp h 0xecaf36ed9e3d5aa9c6b0d4f9e3ec56f1dd24a8d2fa4f89c3ae2b1d4ab4a870abc44f545749bc144f63b6aab (by decide +kernel)
  have h := advance (base := 2432) (i := 1463) hp h 0xed9f36e3d5aa9c65ecd8f9ff9d14527d0b5db44aa1433789 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1464 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1464, Sat v (unpack (saved i))) :
    ∀ i < 1488, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1464) hp h 0xf37436c6ded9f36e3d5aa9c65ec9f9f1decd3334034efe34 (by decide +kernel)
  have h := advance (base := 2432) (i := 1465) hp h 0xf36e3d5aa9c6e3ef39c559d1be5ed95ec9f9f37488ba399747583bf1dd24a8daf57597589f2b1656634231675649a49bbf74a14f275138975bb43a8f433750 (by decide +kernel)
  have h := advance (base := 2432) (i := 1466) hp h 0xecaed9f36e3d5aa9c65ec9f9e3ef1dd24a8d2fabe5f37488bacf39c55f3a43c449837f38 (by decide +kernel)
  have h := advance (base := 2432) (i := 1467) hp h 0xf36ed9f3b9c9b41433ab7bedf387d1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1468) hp h 0xecaed9f1df3b9c9ee8a959acf36bedb41433ab77d743530bc6dd24a8d2fa4c243c3c2b5bc48 (by decide +kernel)
  have h := advance (base := 2432) (i := 1469) hp h 0xed9f3b9c9bd6ee8a959acf36bedb41433ab77d7550e3d5aa9c6b0d4f9853a027c7c16f1dd248529ada90d94851a8daf5759758ab9465bebc58f3c449f3db4d566850a8f75084f32484e84d54a9c4b1d (by decide +kernel)
  have h := advance (base := 2432) (i := 1470) hp h 0xed9f1df3b9c9ee8a959acf36bedb41433ab77d743530bc6d8529ad465d24a8de3d5aa9c6af5759758bc8a70ecd3d2403c2a4ef8543a8b4d750a8f (by decide +kernel)
  have h := advance (base := 2432) (i := 1471) hp h 0xecaf1dd24a8d2faf36551bed465e3d5aa9c6af5b0d7594f9758f3b9c9b41bd6ee8853433a95bebab79ac8527d79ad43555030b54fc6dc14bf7f3ff3e7f58559c370ab1dc463c24c242fb4d84fa8f (by decide +kernel)
  have h := advance (base := 2432) (i := 1472) hp h 0xed9f40 (by decide +kernel)
  have h := advance (base := 2432) (i := 1473) hp h 0xf41de1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1474) hp h 0xf42f41b3abae7167296f3856640c179c4aabaaf711a956f99ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1475) hp h 0xf41e0bde94109a3c3338ea906468598589c660585771d (by decide +kernel)
  have h := advance (base := 2432) (i := 1476) hp h 0xf419b2ae270fc01737640b0de209c76466ed85a6314e9b7e (by decide +kernel)
  have h := advance (base := 2432) (i := 1477) hp h 0xc17ab8d839b2ae2bacc0170fc6585c9da84f4a585bf45aab68ff44378a929ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1478) hp h 0xf41ab8d839c9a888609d1389f469989c29c485f3d3787dc5324aea7f86e8b9b85e2f2a9047485d4346466ceaf76e14304e96ecb70631 (by decide +kernel)
  have h := advance (base := 2432) (i := 1479) hp h 0xa8635c9cfaea (by decide +kernel)
  have h := advance (base := 2432) (i := 1480) hp h 0x9989c2f4886243084fb068615043b0b1e9d0400a77842835 (by decide +kernel)
  have h := advance (base := 2432) (i := 1481) hp h 0xf4175e9b2f4399e63c31645d342828a8ff47d24331332422a90c6ed94865864863c7ea6a3ab59a9a59d93923a8a9534bc62bc3f49e3bde9c517379d3858 (by decide +kernel)
  have h := advance (base := 2432) (i := 1482) hp h 0xf41332422c6ec7e3319ad9b2e3bb1d72cc51c3fbc69d3beb3153926d4b0e6d6737aab (by decide +kernel)
  have h := advance (base := 2432) (i := 1483) hp h 0xb05504a9a78e81e9d0be4c43 (by decide +kernel)
  have h := advance (base := 2432) (i := 1484) hp h 0xf41eca422331c6dc373e1421332c6ec7eca08663c4bd9f486d4430f4c9d3a82a79bbca60344aa4bda5cdc9875c (by decide +kernel)
  have h := advance (base := 2432) (i := 1485) hp h 0xf41d80331332422c6ec7ef4b9989c29c39c4bb83d3c6dc3734bf4d3b539286986831538b42e6ee788bc6bc3bc88613248673953b0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1486) hp h 0xb56a6d7799979c27766ecc024309c7b0678b (by decide +kernel)
  have h := advance (base := 2432) (i := 1487) hp h 0xf41f4399e63cc1a86a9ccf4f9c3b1dc0172c77a6edbf19c7b0d605862 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1488 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1488, Sat v (unpack (saved i))) :
    ∀ i < 1512, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1488) hp h 0xb0d6da737aab (by decide +kernel)
  have h := advance (base := 2432) (i := 1489) hp h 0xf41c179b2ae2bac70ff45aabe0b86c86bc336e364685a (by decide +kernel)
  have h := advance (base := 2432) (i := 1490) hp h 0xf41ab775e82834245d3169b2f439c9f4a9adf4ec17a888609d1389f5081085bf5199b631f529c485f3d386e787dc5324ab1aea6e8b9b86b2f286d4746e1646 (by decide +kernel)
  have h := advance (base := 2432) (i := 1491) hp h 0xf419f2a888727879d138987175bae7f4f6db5f6454870810710bdb85bdf186f (by decide +kernel)
  have h := advance (base := 2432) (i := 1492) hp h 0xecaf41332422c6ec7e3c43315303eedeb305c7c (by decide +kernel)
  have h := advance (base := 2432) (i := 1493) hp h 0xecaf41d80bb89cc9f244638d2fa874817f543313324223c4f4dc37c96c6e3b53f63928692f234bc7e8734534526eec822f77d0f55430b1838cbdd34a3b0b0781d504a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1494) hp h 0xecaf41bb89cc9f238dd80f56c173313324223c4f4dc37bb9c96c6e3b53f63928692f234bc7e8734534526eec822f77d0f55430b1838cbdd34a3b0b0781d504a9a (by decide +kernel)
  have h := advance (base := 2432) (i := 1495) hp h 0xecaf413c438df53aee998430b1838cbddb169c6b99331c37332c96422c6ec7ec3adbbbd23c33c2bb93f1bc0bee9c29c39c49c7f579f29d3876a1cb1734a3c73a73b0bda3b53a94533ac875b07b1a504a9a5b581daa0788 (by decide +kernel)
  have h := advance (base := 2432) (i := 1496) hp h 0xf41ecaf53b169c6b99331c37332c96422c6ec7ec3adbbbd23c33c23c49ccaee9983f19f2877af038d430b1838cbdd3abf58a792f4c982f2bda (by decide +kernel)
  have h := advance (base := 2432) (i := 1497) hp h 0xf41f53b999ccb169c6aee9c23f19f2bc0331332422421c6ec7eca0c82866f59f55f48392 (by decide +kernel)
  have h := advance (base := 2432) (i := 1498) hp h 0xecaf412fa446f533f1aeeb16b99bc0bee9f29989c29c39c49c69c79ccf57f5ac17a8887286e7879d1389871d7dab1aeaae7f4f87aaa44aa2f26df4548105d087987871085ba9c6c22f46ce6cd361b73 (by decide +kernel)
  have h := advance (base := 2432) (i := 1499) hp h 0x9cca8dd249ea9e985f86edc5ab14273b687b33d4e93ed6e13ecdc3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1500) hp h 0x9b2434af1d24ae23db410dc3f45 (by decide +kernel)
  have h := advance (base := 2432) (i := 1501) hp h 0xa8dd249e94613ec87287c (by decide +kernel)
  have h := advance (base := 2432) (i := 1502) hp h 0xf419eaa8dd24a889d185f87e2f286ed7daa4dc59ccf5c42764687d382323 (by decide +kernel)
  have h := advance (base := 2432) (i := 1503) hp h 0xf41f5ba8dd24a889d1434af19ea9b2f439c9f5d9c39c485f86edc546cf5e87edc1dc22f23d387f38f4273a6474c6d3ab646f4f8706313b4f5c (by decide +kernel)
  have h := advance (base := 2432) (i := 1504) hp h 0xf5ba8dd24881f60a97880dc33dbf5e9c486e (by decide +kernel)
  have h := advance (base := 2432) (i := 1505) hp h 0xa8dd24a889d19ea88385f3d377687f5ff86e9c3dc5c6d427bfb38f882f5e99adc1dc23eb3a6a973ab9b2f4f8706313b4f5f (by decide +kernel)
  have h := advance (base := 2432) (i := 1506) hp h 0xf41d249b2ae2b1dc0170f6f5410c658866409da9ccb7d77a2f2885715884b0f6469c785a6ed4e9631b7e (by decide +kernel)
  have h := advance (base := 2432) (i := 1507) hp h 0xf419ea9ec9eea8d88bd24f629c488a3dbdc1dc3f63a93a97accab049fa2c889dc4dc6dc7dcc888c25887a316469cc569b10859e4b9c671d857 (by decide +kernel)
  have h := advance (base := 2432) (i := 1508) hp h 0xf419b2f4399e63cc01b1dae2d24f632fd6f5410c656409dab7cb7d9cc2f277a715bf164686285a88c4e9b0ab0db7e9c76316ed (by decide +kernel)
  have h := advance (base := 2432) (i := 1509) hp h 0x6ed6059c7b0d (by decide +kernel)
  have h := advance (base := 2432) (i := 1510) hp h 0xf4188ee2064064688db78758 (by decide +kernel)
  have h := advance (base := 2432) (i := 1511) hp h 0xf419c4aee75e9b2ae270f85c99e63c4c79f8c01b1d31645d82898bc1177abf1862f66607ba499a6318906e488ff67e1c86cf449ad (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1512 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1512, Sat v (unpack (saved i))) :
    ∀ i < 1536, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1512) hp h 0x9c4aee75e9b2ae2316c1770ff689ccb84b7c642640810aabaaf85b891a959ad9acf44378 (by decide +kernel)
  have h := advance (base := 2432) (i := 1513) hp h 0xf41f64f619c4aee75e82845d3169b2f43ae2b1df65892f69331332422c3fc42c6e9d3c7ebeb3a12fcc74bc6392c29b0e3a836ede9aab6d46d6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1514) hp h 0xf41422421332c6ec7eca086665cf48893a70392e3c9c6f55 (by decide +kernel)
  have h := advance (base := 2432) (i := 1515) hp h 0xf41422c6d331c373e1d2489431538ba90bc6bc36ee8615f07d03b081d (by decide +kernel)
  have h := advance (base := 2432) (i := 1516) hp h 0xecaf413c438dbe8875332422c6ec7e331a70be49c6e85876f6c316b1838cbdd34a3b0b07b1a89940b7e8a9a5b589881d897896895 (by decide +kernel)
  have h := advance (base := 2432) (i := 1517) hp h 0xf41f6aba3997f643d38839c2332c6d331422c6ec7ec82f6b430c373e1d24671ba5f613b53f63928692f23a93ac2f4f6d9c7b1631689442ea90bc89ad81f (by decide +kernel)
  have h := advance (base := 2432) (i := 1518) hp h 0x3bb9d0791aeab1e8763b83b0a9a3b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1519) hp h 0xf41eca332422c6ec7ec6dc3adbbbd23c433138d9c69c7e85bb93c3f6f3c2a80a77bda3a8c983a7bc33abadd400b0684240ba9a83575da8f75c (by decide +kernel)
  have h := advance (base := 2432) (i := 1520) hp h 0xf41332f6a3d3c6d331422c6ec7ec82c378839c39c2ba3997be2f6489a9f2f6b430f6ef70e3e5ecc55c549f99d1f6faeab1e6ca3b83b2d7b34ba95 (by decide +kernel)
  have h := advance (base := 2432) (i := 1521) hp h 0x9b23f175e (by decide +kernel)
  have h := advance (base := 2432) (i := 1522) hp h 0xf419f2a889d1aea2f26e8c1734245d3168607f8474389646f4f6e16314e986bb7086d6cea903aa (by decide +kernel)
  have h := advance (base := 2432) (i := 1523) hp h 0xf41ecaf642fa446f6a8836713d39c3c6df729f2f71c17a8885f77686e7879d1dc5324bfbc02d7dab1aeab9b99a9c6aa42f2f73beeae7872f5487189b3894545f65d0f4f710c96a9c2f46cd6ce361b73 (by decide +kernel)
  have h := advance (base := 2432) (i := 1524) hp h 0xf41b72b075feae9db3db5c3389c6465fa33d6303b6b75 (by decide +kernel)
  have h := advance (base := 2432) (i := 1525) hp h 0x89dbb13c73b53ac3a9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1526) hp h 0xf41c39db899e63c9cc6ce3b8da2781b71b6faddaffb0489f3053b7f7589e659f7645c392710b0533d9d43b6a8bb7578d (by decide +kernel)
  have h := advance (base := 2432) (i := 1527) hp h 0xecaf41f742fa446f729f2b4db99beeaee9c3b169c799862af77d9faa2addaaa9ccc11817a9ac39d7ba953603b199e63c8a36598157887b1bbb3a9f768a245c5d0710a9ca856d48a181e8a09d478da8b (by decide +kernel)
  have h := advance (base := 2432) (i := 1528) hp h 0xecaf41f742fa446f729f2b4db99beeaee9c3b169c799862af77a9a98ab9a9ccc11aaa8a7f785fe8a6ae9c318a58a4db3c334b664633d8a18a063078b5faaff89c (by decide +kernel)
  have h := advance (base := 2432) (i := 1529) hp h 0xf4134b5d3c334b664633d4f58a1b9eaa9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1530) hp h 0x8a88a1a755c6aa2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1531) hp h 0xaa0aa2b9ca778a9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1532) hp h 0xecaf41f729f24462faf74b4daeeb16b99bee99e9c99989c29c39c79ccc3963c62abb8c11b9a8aa817f77d7ba9a5b5a958a33603b1f793f778b78d8a0f7a59e3b26dd5fe815f7b2f1710f7c788bbba77f76add45c (by decide +kernel)
  have h := advance (base := 2432) (i := 1533) hp h 0x342a80a77dc46e83a640075c842a8f835 (by decide +kernel)
  have h := advance (base := 2432) (i := 1534) hp h 0xc11d923b33ac9d08157884dcb678ad6e88aca998ab (by decide +kernel)
  have h := advance (base := 2432) (i := 1535) hp h 0x8ab8afb69af56309c78ae (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1536 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1536, Sat v (unpack (saved i))) :
    ∀ i < 1560, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1536) hp h 0xc11d94dc5dc6dc78b232b8ac8b13b68b0758867f80a909ad83981f8a19c78a08ae630 (by decide +kernel)
  have h := advance (base := 2432) (i := 1537) hp h 0xf41782bcb99762ae3b9c39c2c116f88b75a5bae3163429f2d7ba9aa95838ad56e5f7e9d08b6f7f5fe8b53b25d39a3c33646f816e83aa5483a63ab75cb86a8fa905ef6127f82f18b434363078b6428b3750 (by decide +kernel)
  have h := advance (base := 2432) (i := 1538) hp h 0xf413163429f25a57826f8c11baebcbe3b8b79979c29c362af829896ce8bdb6fd863ab8bc3b78bb3a6a988ba8b96e88b83a8a80f7f5fe8b53b2f815d3646c33 (by decide +kernel)
  have h := advance (base := 2432) (i := 1539) hp h 0xf41dc5dc4f72f74f7df839cc7a3d93a018c1bbb9fb620646c25a57b9f49fa989ac6c4623671bacbae9c29c3c33b625d33b25fe8c08bf8bebfa (by decide +kernel)
  have h := advance (base := 2432) (i := 1540) hp h 0x9c6d69 (by decide +kernel)
  have h := advance (base := 2432) (i := 1541) hp h 0x9d0dac8bf8c3425671bacbfaa98bae9c29c38c28be9ac9ca32b4908c0f85bad71d66980fbf6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1542) hp h 0x9ca8c28be490f85bad71d66980fbf6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1543) hp h 0xbfa8ab8c4a909ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1544) hp h 0xf72a6d7748c58b29c2bae49f32ba98f879ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1545) hp h 0xc1a642ab743486aa909ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1546) hp h 0xb84af5badf8a66e71db9e3788c6bbd (by decide +kernel)
  have h := advance (base := 2432) (i := 1547) hp h 0xf72f74f7df839cc7a3d93a018c1bbbc04b64316d94dc4dc5dc6c2ef84a82f865fef88c308c99d88c8a04f899c3bacae2b1d623a33acd9ac6c4bf3f8b9c68c759b2efbae6459ca (by decide +kernel)
  have h := advance (base := 2432) (i := 1548) hp h 0x9c659bbae9ca99b9c2653bac72dc4264468c2ef85a645bf3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1549) hp h 0xb1b9979d04908cb3abbb232d2f1307aea2ef2f28ca (by decide +kernel)
  have h := advance (base := 2432) (i := 1550) hp h 0x9c73549c69cc7a3d93a018c1bbb9fbc049f2bb939359b81d38ebae630b9bf8db1b4be997f8e65168a8c0f85bb346e305 (by decide +kernel)
  have h := advance (base := 2432) (i := 1551) hp h 0x9f28ccbb7671baeb9bc334745d32f23b2baf5fe (by decide +kernel)
  have h := advance (base := 2432) (i := 1552) hp h 0xf419cc7a3d93a018c1bbb9d09fbc049c69c7770f8f6464b8a683a8b51f909c28cdbacae2302e1f623bb3e0bdf5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1553) hp h 0xf41b84af5f8abadc4e9d871db5c60ab0d9c28cee1c6c4aabf8b (by decide +kernel)
  have h := advance (base := 2432) (i := 1554) hp h 0x9cc7a3d93a018c1bbbb64b84f88acd9acf91af5badf8a71d80ff92b1bb1d9976239c367166abae49068a9ca6698cfbf6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1555) hp h 0xf7d316f72f74f839cc7a3d93a018c1bbb9d034245df8c8d3a2ff937f8865b84b1bb1d9979c368a8d23b8324d7b8d1a95bfaf918d056666ac1a642ab775086aa8f9ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1556) hp h 0xc1a6056428d4ab784f86aa8f9ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1557) hp h 0xf41f7d316f74f7234245df83f8c9cc8d3a2ff93f949c2bacc499d55d5646858c4a9d86237a3d93a018c1bbb9d0612b846c4f95630e1cb9eaab8c662bbbd8d5378bfa71df8fbad (by decide +kernel)
  have h := advance (base := 2432) (i := 1558) hp h 0xf74f72f7df839cc8d3b8431645d342f8ca2ff93864f949c2bacc499d5858f969aca92a9568f59ae1c642 (by decide +kernel)
  have h := advance (base := 2432) (i := 1559) hp h 0x6599cc354c43ca49d0f8a8d6 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1560 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1560, Sat v (unpack (saved i))) :
    ∀ i < 1584, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1560) hp h 0xdb19da8d7ba18658d668a9d0c5c (by decide +kernel)
  have h := advance (base := 2432) (i := 1561) hp h 0xbae9cc7a3d93a01c049f2a80c43bbbc328683a8bad40adb23b5b9b9c6c5bba8bb17319d846ec6974048cc96c5d6cd9d3bb0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1562) hp h 0xf74f729f2f7d342316f83db19cc9dab84b64c04f97d858b58dc6598d7671bacba19c3f98f99f88f9a9d08db8dabaf6513928d98d8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1563) hp h 0xf41db19da8e3ba298f9ea8e2a13a8d9ef8e14908d98e08be66a8daa1fdc57708df8de71b36c8ddf8e646 (by decide +kernel)
  have h := advance (base := 2432) (i := 1564) hp h 0xf419cc7a3d93a013ac9d09ed8ed8c2c04db19da9f2a8d9efdac6598d78ec8eb671bacba1a043922f2bae9c29c38d88ea9caf9c65168a8c0bb38e9305db38e8c338e76468e6f858e5af56698e4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1565) hp h 0xa8d9ef8e5af56698e4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1566) hp h 0xf419ca68bb56bb89973b268a8eebb3c33305646689 (by decide +kernel)
  have h := advance (base := 2432) (i := 1567) hp h 0x9ca9f2a8df9e9c6c31656657f9f6519c3bacae26456c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1568) hp h 0x3078ef9c2884bac9c6644 (by decide +kernel)
  have h := advance (base := 2432) (i := 1569) hp h 0x31d3baf9c (by decide +kernel)
  have h := advance (base := 2432) (i := 1570) hp h 0xdb19da8e3ba2dafbaef9d5fe9ed9cc8ed8c27a39fbc049f29ec8f0a8d9ef8d8bb12f28eafa08e14908d98e0a1f71b8dd2effa1ddafa29c68e566a9c3ae2e1c410 (by decide +kernel)
  have h := advance (base := 2432) (i := 1571) hp h 0xa8d9ea9d8392c4ac3087edc48f1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1572) hp h 0xa8d9ecae38f26f5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1573) hp h 0x9cc7a3d93a0164a9ed8ed8c29fbc049ec8f0a8d4106f58f57048f4fa02effa1dda4f53e0e1c72f8e49c36308f3c31bad (by decide +kernel)
  have h := advance (base := 2432) (i := 1574) hp h 0xf419ed9cc8ed8c27a39fbc04da49f29ec8f09d0f9d5fefa4fa36ddfa52f28eafa6ae0ae2ae16239c29c3db3671baefa0c3349064666af8ebad630c31 (by decide +kernel)
  have h := advance (base := 2432) (i := 1575) hp h 0x9f2f9ba8d9ef9eaf749ccb647a3c0443f8abd93dc2a01fa7c45a80765c43bbb868dc4ad640a3b546c8dfc5b8f78f67319d89d346ec69c5d48c (by decide +kernel)
  have h := advance (base := 2432) (i := 1576) hp h 0xdc282c3fb9d0a5e (by decide +kernel)
  have h := advance (base := 2432) (i := 1577) hp h 0xf419f29ef9029e99b9a8d9eac6d5a57829018acbaebcbdc89008ff9973aa62a6ce8fe3ab3053b73a68fddc240e4619c69c74dafa98fc3fe3f63a93acb728fb5fe417db3c3364633d3b68fa6305fa8f98f84ed (by decide +kernel)
  have h := advance (base := 2432) (i := 1578) hp h 0x9ef9029e99b9a8dfaa9ccfa843fdc1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1579) hp h 0x9e99b9a8d40e9c7461d245fa8f98f84ed (by decide +kernel)
  have h := advance (base := 2432) (i := 1580) hp h 0xf41eca3ed3b633d646c33db3905904f755fe3ac903acf (by decide +kernel)
  have h := advance (base := 2432) (i := 1581) hp h 0x5579033acacf (by decide +kernel)
  have h := advance (base := 2432) (i := 1582) hp h 0xf413ed908fae5fe3cdfaddb3ad1c3390764690633d (by decide +kernel)
  have h := advance (base := 2432) (i := 1583) hp h 0x98f9e99b9a11f74a8dd249ec9eb9ea994dc13fedc4a2b43f40e90e3db90d4624613a99ccc3999b9c69c79989c341d6ce887db84da78162a3b890c90b90afac78d631909faf8fafad9f25cb (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1584 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1584, Sat v (unpack (saved i))) :
    ∀ i < 1608, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1584) hp h 0xfb0a8d3fb47ba5d9d0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1585) hp h 0xf41a8dd24a649da9d098d912fb1dc2fb09e99b9f749f2fabfa88abc6d5a56f8c1fc20c21b659979c33f662a9113acb66b673ab3053b75fe3a68cfae9887910db390fdcdaf8c3364633df803b6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1586) hp h 0xf419d0fb1dc2fb09ec9e99b9f748f0a8dd24d7dd7efb29b29f4a93a97accd8949f8bb8c3a33913b455feae0db86f3ae1623a4adb3a43c339c29c36468c532cdc5387d12a2f3439c756878d8f9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1587) hp h 0xf41fb39d0fb1dc2fb09ec9e99b9f748f0a8dd249b29f4a97accd8949f8bb9178c33eba339169135fedcbdc4db8ae1915d00d12a2fca5db39149c7568c338f964678d32c343387 (by decide +kernel)
  have h := advance (base := 2432) (i := 1588) hp h 0xf41fb1dc2fb09e99b9f74ddda8dd24fb3aa43acfb49f2fabfa88abc6d5a56f8c1fc21918b679975fe62aae1b66db33ab3053b7c333a68cf6466e891033ddc6dcdaf83b6f80 (by decide +kernel)
  have h := advance (base := 2432) (i := 1589) hp h 0x9e99b9f74fb0da4fb591a9a162aa80dc4868a5dfb1dc2a8dd249f2fabfa83b58ab6e8aa7b663a6919 (by decide +kernel)
  have h := advance (base := 2432) (i := 1590) hp h 0xfb0fb1fb5a5dfb69b2a97acc91caa891bdc9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1591) hp h 0xf41993f74fb7f9b333ba1332422c6ec7e38a430f72301bac9c3bb89f2c43868bad3543b5f70 (by decide +kernel)
  have h := advance (base := 2432) (i := 1592) hp h 0xf41fb7993f74f9bde2d243324223d2a0fc6ec7e38a521fb89d08d642591da90bc86ee867788 (by decide +kernel)
  have h := advance (base := 2432) (i := 1593) hp h 0xfb7fb9316b16b999c6c31c39bb991edb8d84b0439aa9aa9b3b1360 (by decide +kernel)
  have h := advance (base := 2432) (i := 1594) hp h 0xf41eca331c3fb1b3c4332fb72fa3d240392052156f91fe3b9c3fbacb743cc6d36b429 (by decide +kernel)
  have h := advance (base := 2432) (i := 1595) hp h 0xf41eca3c4331fb7fb99943a838dc3fb19921fbbf743d3cb7c6d (by decide +kernel)
  have h := advance (base := 2432) (i := 1596) hp h 0xf41ecafb72fa3324223c4c6ec7efbc38abebf749b4cb7c6ddb1ca2cb93c2b0bbdf36e89caab922 (by decide +kernel)
  have h := advance (base := 2432) (i := 1597) hp h 0xe0baad4b6923 (by decide +kernel)
  have h := advance (base := 2432) (i := 1598) hp h 0xecaf42f419c4c6da38d9efb7fb99943a84462fa716b7c88cb77b379b29269256f3a93dbddb6c22e4b564b0c7106cdc42df29d3361924ad0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1599) hp h 0xecac6dfb7f9b9b42fac173d39c4d97622927fbf640aabfbe8919ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1600) hp h 0xecaecbf41aab38afb7f9b9b4fb99943a82fa9c464dc4ae0baaf72d52ca93a94b9fb9e9b250e526bad64667d50dbbdc134f57343e16f3669bae9ca (by decide +kernel)
  have h := advance (base := 2432) (i := 1601) hp h 0xbaca439b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1602) hp h 0xa4aa4e4ba6512f0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1603) hp h 0xfc3a939b2c04bae6514ba2f0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1604) hp h 0xecafbdfc0c6dfb7f9bdd94462fa832aa33acbbafc1671fc29c29c343c8c0349307fc4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1605) hp h 0xecafb7fbdf9b4462faa6dfc443c8c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1606) hp h 0xbaea4a9b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1607) hp h 0xecaf41fb7fbdf9b446fc74ba7102fa5659cafc69c3fc2771c96c426c3 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1608 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1608, Sat v (unpack (saved i))) :
    ∀ i < 1632, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1608) hp h 0xfc26cde6edf29b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1609) hp h 0xdb438afc264dc4a6449f83e19c6928d8ffc9b0c37ae1c6699b2a47a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1610) hp h 0x9d0bba9293acad0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1611) hp h 0xc6d9a6349623671fc2fc89c2307 (by decide +kernel)
  have h := advance (base := 2432) (i := 1612) hp h 0xecafb7fb99943a82fab09b0c92adb6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1613) hp h 0xecaecbf41fb7fbdf9bfb99943a82fad9ea38fc038afc5fcbfcc43cfc2a6bdac64dc4989e72d9feb9fb9e64afc952c526e3e646fcd68e92b4f5734fca6f39cafc7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1614) hp h 0xeca9ccfb7f9b2fadda34960543c607a6d92c3ba9c6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1615) hp h 0x9d39cc60792c52ce0b6cd640b7f924361ad0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1616) hp h 0xa45c01a939b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1617) hp h 0x9cca35e3bfc2782c42fd076afd1f666ed9b29c7a93abf (by decide +kernel)
  have h := advance (base := 2432) (i := 1618) hp h 0xd7daa49f2a932f992e35a92d361dc0873 (by decide +kernel)
  have h := advance (base := 2432) (i := 1619) hp h 0xecaf41fb7fbdf9b9d04462fafce9cc3485a5931c11fc7e3c4ba710fcf33dbbdfd29c29306ec2f132c4b6d9fd7dab16cdaa492ffd3ded361b736cea9aaa26cc6d7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1620) hp h 0xeca2fa53078d66e4cfb1dbad9c343c66a8c0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1621) hp h 0xc1a9b29d09c443c3b0b1e3f63acb0778b9c7c027765feb87642ab778978aaa1788 (by decide +kernel)
  have h := advance (base := 2432) (i := 1622) hp h 0xecaf42f41fd44b8fb7fbdf9b9b4fb99942fa9b2fd5c1a933fd6b1d302c3fbb36dd5655f6b41fc7a1277893250e6425a2ab7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1623) hp h 0xecaf41fb7fb9316fd79f47f6a93fd42fa9c2c3fd976dd76d5f6 (by decide +kernel)
  have h := advance (base := 2432) (i := 1624) hp h 0xd9aa36a497b9ad07763ac5fe934 (by decide +kernel)
  have h := advance (base := 2432) (i := 1625) hp h 0x9d0561fd99c740d8f93acd7eaa4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1626) hp h 0xecafb72fa530fbdf9bfd4fd79f29f5a93fd8a419c39c443c8c03b0fda66a78da474cf (by decide +kernel)
  have h := advance (base := 2432) (i := 1627) hp h 0xc6da4ec5c656833 (by decide +kernel)
  have h := advance (base := 2432) (i := 1628) hp h 0xecaf41fdbc43a479c6bbba5daa43bf40ac45fc7fb7fb99943a84465309f29f33ea4ba5634cf710a853b67ddfdc3a9cb79083c478da8b8f99d4e38 (by decide +kernel)
  have h := advance (base := 2432) (i := 1629) hp h 0xecaf41fddfdbc43a479c6d7bbbba5daa43bf40ac45fc7fb74465304ba5634cf710a8539a3b67ddfdc9cc3a9cb79353b53c470ab056ceb019d4b7566da8b (by decide +kernel)
  have h := advance (base := 2432) (i := 1630) hp h 0xecaf41fdbbbba5daa440a309fb72fa91a9a1dabbb8c43fb9316a47fddfdef74f9bb99332422c603a9a85c6e3b532dc7ef7038a (by decide +kernel)
  have h := advance (base := 2432) (i := 1631) hp h 0xecaf41fdbc43fdfa939b2badbbba5daa440a309fb72fa91a9a1dabbb8fb9316f74f9bb99332422c603a9a85c6e3b532dc7ef7038a (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1632 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1632, Sat v (unpack (saved i))) :
    ∀ i < 1656, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1632) hp h 0xf41ecafdbc43fdfa939b2badfb7530fe04cfbbba5daa440ac45fc74464ba710a857dda86c7e3bf3b6b758c16cec11a9af7b8a0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1633) hp h 0xf41ecafdbc43fdfa939b2badfb7530fe04cfbbba5daa440ac45fc74464ba710a857dd5639c69ccc5cc04833656 (by decide +kernel)
  have h := advance (base := 2432) (i := 1634) hp h 0xecaf41fb7530fdbc43fdfa939b2badfe04cffe2c6dfe13a9cb778d3b53c4a8b78b9d4b05 (by decide +kernel)
  have h := advance (base := 2432) (i := 1635) hp h 0xfe3f4171c (by decide +kernel)
  have h := advance (base := 2432) (i := 1636) hp h 0xfe3f413c5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1637) hp h 0xfe3f41670 (by decide +kernel)
  have h := advance (base := 2432) (i := 1638) hp h 0xfe3f41936 (by decide +kernel)
  have h := advance (base := 2432) (i := 1639) hp h 0xfe3f417ad (by decide +kernel)
  have h := advance (base := 2432) (i := 1640) hp h 0xfe3f417a9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1641) hp h 0xfe3f41736 (by decide +kernel)
  have h := advance (base := 2432) (i := 1642) hp h 0xfe4b56 (by decide +kernel)
  have h := advance (base := 2432) (i := 1643) hp h 0xfe6b60 (by decide +kernel)
  have h := advance (base := 2432) (i := 1644) hp h 0xfe8feb623 (by decide +kernel)
  have h := advance (base := 2432) (i := 1645) hp h 0xfeab55 (by decide +kernel)
  have h := advance (base := 2432) (i := 1646) hp h 0xfedfc2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1647) hp h 0xfef9c2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1648) hp h 0xfef9c5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1649) hp h 0xfe5f41ecafe95a5fc7c11a9a3aaaa2938a8d6ff530316937563bee (by decide +kernel)
  have h := advance (base := 2432) (i := 1650) hp h 0xfe8f41fe6fe5ecafe9a8a9d35a5fc7c325fedb293c93b93adc6d7eda0b03b056e8aa4713e384dc3616dd939dc1ff26ceb74b737196cd937fac530316563bee (by decide +kernel)
  have h := advance (base := 2432) (i := 1651) hp h 0xdc1316fac (by decide +kernel)
  have h := advance (base := 2432) (i := 1652) hp h 0xfe9eca9b95639e9530 (by decide +kernel)
  have h := advance (base := 2432) (i := 1653) hp h 0xf41fe5fe6ff39c6e3e93e5a5fc7ff5b16ff4566c11f7275eaf5c025ec93dc67c669f9c267569da9d86ef3a83b574fb42a8f500750 (by decide +kernel)
  have h := advance (base := 2432) (i := 1654) hp h 0xfe6fe8f41fe5e3e93e5a5fc7ff5b16ff4c325fe6e8d124dc93f3b5 (by decide +kernel)
  have h := advance (base := 2432) (i := 1655) hp h 0xfe8f41fe65a5fc7ff5c325fe940a56c2a49ff9ea979b2 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1656 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1656, Sat v (unpack (saved i))) :
    ∀ i < 1680, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1656) hp h 0xf41fe55a5fc7ff5ff39c6566ff69eaa8dff8dc4941ff7c679da (by decide +kernel)
  have h := advance (base := 2432) (i := 1657) hp h 0xf41fe55a5fc7ff5566a8d9ea941ff7c679da (by decide +kernel)
  have h := advance (base := 2432) (i := 1658) hp h 0xf41fe6a8d5a5fc7ff5ffadc4a56c2649f48aa97af59b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1659) hp h 0xf41fe6fe5fec942da9a56c26a82c2f8aea9f48a8ab3b3af33616cdb68 (by decide +kernel)
  have h := advance (base := 2432) (i := 1660) hp h 0xf419426316cd87b944361873a619435b83fbdcadc3aa86e1acc4e9 (by decide +kernel)
  have h := advance (base := 2432) (i := 1661) hp h 0xfe5a8b8f9ff49d44d98f6e38 (by decide +kernel)
  have h := advance (base := 2432) (i := 1662) hp h 0xfe7f41fe6fe55a5fc7c32ff9948947942ff5db2931e3c98f9e99ea9eba8da11ffb99b9c69c7ffcdc46e84da3aa38f5706ceffe6cdffdaa4a609d3946323dc1a2b945acf (by decide +kernel)
  have h := advance (base := 2432) (i := 1663) hp h 0xecaf419cc5a5fc7ff5f729f25306316cdb70b734e96e1dc345d3f5add9884ce9492f43c7361 (by decide +kernel)
  have h := advance (base := 2432) (i := 1664) hp h 0xfe8fe3fe9fe7ecaf41fe6fe59c79c699b9cc5a5fc7ff5f729f2530c32ff994894794c74e9425fedb298cffcdc46e83aa46c39a6cea51b04b03db9001000a8b8f99d44e394bb058423b54dddc14614ed5fa94a (by decide +kernel)
  have h := advance (base := 2432) (i := 1665) hp h 0xfe8ecafe9fe6fe5fc7ff5f729f2530c325fea8b78b8ae9d494e38eb0594db9b3b5b004dd842316affbee94a5fa (by decide +kernel)
  have h := advance (base := 2432) (i := 1666) hp h 0xdb2b037b6d7ba9aa953a449e (by decide +kernel)
  have h := advance (base := 2432) (i := 1667) hp h 0xf41ecafe5fe99ccc11a9a6cc5305a5fc7ff54ce3162f45b594d6d7b9daa0 (by decide +kernel)
  have h := advance (base := 2432) (i := 1668) hp h 0x2f494f83e6d7a905d1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1669) hp h 0xfe3fe9fe6f41fe59cc5a59429c7003000fc7c329c6c118aa5c40040006cd99b63100200094c74e7b6951a9aa3c6e46cc0050000060009d3a82a7adc4add6e845d9506e183686d835a8f (by decide +kernel)
  have h := advance (base := 2432) (i := 1670) hp h 0xfe5da09ccc11a9a005000aa26e46ccadd6d745d342a827fedc4a906e886d6e1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1671) hp h 0xfe6fe3fe9ecaf41fe59cc5a5fc7ff5f729f253094c74e942c32c118aa99b9c69c75c40020000030006310040006cd007000da0b04dba9530080006ce80ab70b73b6b6e84e97586e195245dab6addaa44ce3612f4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1672) hp h 0xfe6fe8f41ecafe9fe59cc5a5fc7ff5c325fec118aa942ff9ffff72009000e3e956b16566a22af5c025ec93e95531660ec679f9954c2a4255fc9da3a8346bf76efb85e2b6d4642a8f750 (by decide +kernel)
  have h := advance (base := 2432) (i := 1673) hp h 0xf4195aa9aa9b95949e9583a46cd6c36cca79957aa2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1674) hp h 0xfeefe6f41fe54309cc5a5940c11fc78aac32db23b000a00095a95c77178dbcc5c4c34620c3a6c76c800b00039a6ceb03b766cd6c392db73a6095baa4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1675) hp h 0x9b2f72a97a8d95d43fdc3 (by decide +kernel)
  have h := advance (base := 2432) (i := 1676) hp h 0xfe59efa8d43f8af8abdc1af8af39606cd95f95e3468f7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1677) hp h 0xfe5f41a8548c95ab5759ba6f99afc7c3168c9caff5db2bb4c10b9996396200d0009f2b647a3c04a245b3d939fbc69a019d800e00045d31695d688a98f8849e96159e7af6dd95fbb1346 (by decide +kernel)
  have h := advance (base := 2432) (i := 1678) hp h 0xfe6b4df723164f4756bb4ba068cad7 (by decide +kernel)
  have h := advance (base := 2432) (i := 1679) hp h 0xf41ff16f3947965964d84c184e67d7ab7 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1680 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1680, Sat v (unpack (saved i))) :
    ∀ i < 1704, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1680) hp h 0xfefeca9b943c9e92fa (by decide +kernel)
  have h := advance (base := 2432) (i := 1681) hp h 0xddf00f0009c6966771c4baf29ca9d2fc70110000120000100009eda8d9628af (by decide +kernel)
  have h := advance (base := 2432) (i := 1682) hp h 0xf41013000620b63c34a5afc7aa4c4f960 (by decide +kernel)
  have h := advance (base := 2432) (i := 1683) hp h 0xf4100c00095a78d630014000 (by decide +kernel)
  have h := advance (base := 2432) (i := 1684) hp h 0xfe69eda8d9678af (by decide +kernel)
  have h := advance (base := 2432) (i := 1685) hp h 0xfe3f41ecafe694c48b942daf6f359b96ab3e969a00011000af29600160002fa507968ba048aa8e80f9ac (by decide +kernel)
  have h := advance (base := 2432) (i := 1686) hp h 0xfe9fe7fe6017000fc79cac329477af965948dbad84c10b2e96ba9aa9b748961 (by decide +kernel)
  have h := advance (base := 2432) (i := 1687) hp h 0xc04a4e9b2a93 (by decide +kernel)
  have h := advance (base := 2432) (i := 1688) hp h 0xf41015000018000c4dc4ffc7ff500c000c6dc5d9d39ae9b2f72990a93a97a8da1aa4743f820dc16cd96c (by decide +kernel)
  have h := advance (base := 2432) (i := 1689) hp h 0xfe3f41fe69f200c000c6d015000c5d9d3018000c4ffc7c32c4dbad9c6be30040006cdbb03923b57a3d93a01a24b64db2ff594c48b942a8d00e00043f756dc1 (by decide +kernel)
  have h := advance (base := 2432) (i := 1690) hp h 0xfe6f41fe5015000018000c4d00c000019000c4ffc7ff5b99c32c6dc5d9d39f2b64bad9c6be36560040006cd713bb03e139201b00031683e8d8f88 (by decide +kernel)
  have h := advance (base := 2432) (i := 1691) hp h 0xf41fe6015000018000c4ffc7c32db200c000c6dc5dc4d01c0009b201a000a93876a47359 (by decide +kernel)
  have h := advance (base := 2432) (i := 1692) hp h 0xfe6f4100c000c6d01d0003549c7015000018000c4ffc7c32db2ff59b2f7247da97a8d6dd49fd12a59dc4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1693) hp h 0xf41fe500c0009abc6ddb1015000018000c4f96efc7ff5b9901d000ff4c1a3548b39c701e000b84af564260ef8aab7c2a425fac96d3a874f750a8f (by decide +kernel)
  have h := advance (base := 2432) (i := 1694) hp h 0x1f000fe365e (by decide +kernel)
  have h := advance (base := 2432) (i := 1695) hp h 0x1f000fe37ba (by decide +kernel)
  have h := advance (base := 2432) (i := 1696) hp h 0x1f000fed65c (by decide +kernel)
  have h := advance (base := 2432) (i := 1697) hp h 0x20000f41942 (by decide +kernel)
  have h := advance (base := 2432) (i := 1698) hp h 0x20000f41710 (by decide +kernel)
  have h := advance (base := 2432) (i := 1699) hp h 0x21000feec6db9931634295f46e9cf731c5b (by decide +kernel)
  have h := advance (base := 2432) (i := 1700) hp h 0x21000fe5fe9fc7c34db7b2e96fc116ce8aaa9a748 (by decide +kernel)
  have h := advance (base := 2432) (i := 1701) hp h 0xfe6b993160250009d24dd (by decide +kernel)
  have h := advance (base := 2432) (i := 1702) hp h 0xf41fe5fe99a86f3fc7ff59ca9a463c9f297297163d970bfa0260009cc7a39fb748027000c10b9b3e13a8c30 (by decide +kernel)
  have h := advance (base := 2432) (i := 1703) hp h 0xf41021000fe9fe5fe69a86f3fc7c34db7b2e96fa3a028000635974a95d7b6cea51c5b973848 (by decide +kernel)
  exact h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem section1704 {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i))
    (h : ∀ i < 1704, Sat v (unpack (saved i))) :
    ∀ i < 1718, Sat v (unpack (saved i)) := by
  have h := advance (base := 2432) (i := 1704) hp h 0xfe9f41a17a16974848975 (by decide +kernel)
  have h := advance (base := 2432) (i := 1705) hp h 0x21000fe5023000ff0fc7977c34ff59ca7a39fb59e8c4c10bfa6fc0270003aeb9b976324 (by decide +kernel)
  have h := advance (base := 2432) (i := 1706) hp h 0x21000029000fc7c3402a00049e63502b0000260009cc (by decide +kernel)
  have h := advance (base := 2432) (i := 1707) hp h 0xff0f4101f0007a4c44978 (by decide +kernel)
  have h := advance (base := 2432) (i := 1708) hp h 0xfe6b5802d00002900002c000ba8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1709) hp h 0xfe6021000f42f41fe5fe9b5802d000ba5fc799d9cac3463cdb7b2097d02e0009e99ea9ee9efa8d97c97b88b97a8ab46ca34acd979ace635748 (by decide +kernel)
  have h := advance (base := 2432) (i := 1710) hp h 0xff0022000fe6f4102f000db2c32fc7bad9c8c317a43cf6fbb219eea8d88b97e (by decide +kernel)
  have h := advance (base := 2432) (i := 1711) hp h 0x22000ff0ecafe6f41bad9c802f000db2db6c32c31fc77a43cf9806fb0300002fa84697fbf8 (by decide +kernel)
  have h := advance (base := 2432) (i := 1712) hp h 0x310009b2 (by decide +kernel)
  have h := advance (base := 2432) (i := 1713) hp h 0xeca031000024000fef2fa446f724ba43cfc702d000 (by decide +kernel)
  have h := advance (base := 2432) (i := 1714) hp h 0x33000020000032000fe3ed4 (by decide +kernel)
  have h := advance (base := 2432) (i := 1715) hp h 0x34000021000c34 (by decide +kernel)
  have h := advance (base := 2432) (i := 1716) hp h 0x34000fe9031000582 (by decide +kernel)
  have h := advance (base := 2432) (i := 1717) hp h 0x36000035000db7 (by decide +kernel)
  exact h
theorem contradiction {v : Nat → Bool} (hp : ∀ i, Sat v (readInput i)) : False := by
  have h : ∀ i < 0, Sat v (unpack (saved i)) := by intro i hi; omega
  have h := section0 hp h
  have h := section24 hp h
  have h := section48 hp h
  have h := section72 hp h
  have h := section96 hp h
  have h := section120 hp h
  have h := section144 hp h
  have h := section168 hp h
  have h := section192 hp h
  have h := section216 hp h
  have h := section240 hp h
  have h := section264 hp h
  have h := section288 hp h
  have h := section312 hp h
  have h := section336 hp h
  have h := section360 hp h
  have h := section384 hp h
  have h := section408 hp h
  have h := section432 hp h
  have h := section456 hp h
  have h := section480 hp h
  have h := section504 hp h
  have h := section528 hp h
  have h := section552 hp h
  have h := section576 hp h
  have h := section600 hp h
  have h := section624 hp h
  have h := section648 hp h
  have h := section672 hp h
  have h := section696 hp h
  have h := section720 hp h
  have h := section744 hp h
  have h := section768 hp h
  have h := section792 hp h
  have h := section816 hp h
  have h := section840 hp h
  have h := section864 hp h
  have h := section888 hp h
  have h := section912 hp h
  have h := section936 hp h
  have h := section960 hp h
  have h := section984 hp h
  have h := section1008 hp h
  have h := section1032 hp h
  have h := section1056 hp h
  have h := section1080 hp h
  have h := section1104 hp h
  have h := section1128 hp h
  have h := section1152 hp h
  have h := section1176 hp h
  have h := section1200 hp h
  have h := section1224 hp h
  have h := section1248 hp h
  have h := section1272 hp h
  have h := section1296 hp h
  have h := section1320 hp h
  have h := section1344 hp h
  have h := section1368 hp h
  have h := section1392 hp h
  have h := section1416 hp h
  have h := section1440 hp h
  have h := section1464 hp h
  have h := section1488 hp h
  have h := section1512 hp h
  have h := section1536 hp h
  have h := section1560 hp h
  have h := section1584 hp h
  have h := section1608 hp h
  have h := section1632 hp h
  have h := section1656 hp h
  have h := section1680 hp h
  have h := section1704 hp h
  have last := h 1717 (by decide)
  change Sat v [] at last
  simp [Sat] at last

end CupCapCert

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1]
  intro h hp h678 h789 hl
  refine Classical.byContradiction fun hc => ?_
  apply CupCapCert.contradiction (v := CupCapCert.value h)
  intro i
  apply CupCapCert.mask_sound
  apply CupCapCert.premise_sat (g := h) hp
  · intro r hr
    have v0 : CupCapCert.value h 1656 = h 6 7 8 := CupCapCert.value_turn h 6 7 8
    have v1 : CupCapCert.value h 1929 = h 7 8 9 := CupCapCert.value_turn h 7 8 9
    have v2 : CupCapCert.value h 18 = h 0 1 2 := CupCapCert.value_turn h 0 1 2
    have v3 : CupCapCert.value h 291 = h 1 2 3 := CupCapCert.value_turn h 1 2 3
    have v4 : CupCapCert.value h 564 = h 2 3 4 := CupCapCert.value_turn h 2 3 4
    simp only [CupCapCert.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      simp [CupCapCert.Sat, CupCapCert.Holds, v0, v1, v2, v3, v4, h678, h789, hl.1, hl.2.1, hl.2.2]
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
