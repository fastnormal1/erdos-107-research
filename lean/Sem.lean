/-
Semantics of the leaf CNF. Variables (sparse closed-form numbering, points < 16):
  vO p q r   = 1 + 256 p + 16 q + r               orientation o(p,q,r)
  vC f p x q = 4097 + 4096 f + 256 p + 16 x + q   chain of family f from p ending x, q
  vE f p q   = 32769 + 256 f + 16 p + q           some chain of family f from p to q
  vQ i       = 34561 + i                           lex prefix 0..i equal
Families f = 0..3: cups of 3..6 points (orientation false), f = 4..6: caps of 3..5 points (true).
A clause code is fam + 16 * (base-16 digits); `gen` maps it to the clause's literal mask (3 = tautology).
`sem`: under τ = tau g every generated clause is true, unless g has a hexagon (M6 g ∨ A5 g).
-/
namespace HX
open LC

def BB : Nat := 69134

def vO (p q r : Nat) : Nat := 1 + 256 * p + 16 * q + r
def vC (f p x q : Nat) : Nat := 4097 + 4096 * f + 256 * p + 16 * x + q
def vE (f p q : Nat) : Nat := 32769 + 256 * f + 16 * p + q
def vQ (i : Nat) : Nat := 34561 + i
def lit (v : Nat) (b : Bool) : Nat := 2 * v + cond b 1 0

def lm : List Nat → Nat
  | [] => 0
  | l :: t => Nat.lor (Nat.shiftLeft 1 l) (lm t)

def fb (f : Nat) : Bool := Nat.ble 4 f
def fn (f : Nat) : Nat := cond (Nat.blt f 4) f (f - 4)

def ch (g : C) (b : Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, p, x, q => Nat.blt p x && Nat.blt x q && Nat.blt q 16 && (o g p x q == b)
  | n + 1, p, x, q => Nat.blt x q && Nat.blt q 16 &&
      (List.range 16).any (fun w => ch g b n p w x && (o g w x q == b))

def ex (g : C) (b : Bool) (n p q : Nat) : Bool := (List.range 16).any (fun x => ch g b n p x q)

def sv (g : C) (i : Nat) : Bool := o g i (i + 1) (i + 2)
def qv (g : C) (i : Nat) : Bool := (List.range (i + 1)).all (fun j => sv g (6 - j) == sv g (7 + j))
/-- lex-leader: (s6, s5, .., s0) ≤ (s7, s8, .., s13) -/
def LEX (g : C) : Prop := ∀ j, j < 7 → (∀ i, i < j → sv g (6 - i) = sv g (7 + i)) →
  sv g (6 - j) = true → sv g (7 + j) = true

def tau (g : C) (v : Nat) : Bool :=
  cond (Nat.blt v 4097) (o g ((v - 1) / 256 % 16) ((v - 1) / 16 % 16) ((v - 1) % 16))
  (cond (Nat.blt v 32769)
    (ch g (fb ((v - 4097) / 4096)) (fn ((v - 4097) / 4096)) ((v - 4097) / 256 % 16) ((v - 4097) / 16 % 16)
      ((v - 4097) % 16))
  (cond (Nat.blt v 34561)
    (ex g (fb ((v - 32769) / 256)) (fn ((v - 32769) / 256)) ((v - 32769) / 16 % 16) ((v - 32769) % 16))
    (qv g (v - 34561))))

/-! ## clause generator -/

def forb (pat : Nat) : Bool := Nat.beq (11892 / 2 ^ pat % 2) 1
def bt (n i : Nat) : Bool := Nat.beq (n / 2 ^ i % 2) 1

def gPk (p q r t pat : Nat) : Nat :=
  cond (Nat.blt p q && Nat.blt q r && Nat.blt r t && Nat.blt t 16 && Nat.blt pat 16 && forb pat)
    (lm [lit (vO p q r) (bt pat 0), lit (vO p q t) (bt pat 1), lit (vO p r t) (bt pat 2),
      lit (vO q r t) (bt pat 3)]) 3

def gBase (f p q r : Nat) : Nat :=
  cond ((Nat.beq f 0 || Nat.beq f 4) && Nat.blt p q && Nat.blt q r && Nat.blt r 16)
    (lm [lit (vO p q r) (fb f), lit (vC f p q r) false]) 3

def okF (f : Nat) : Bool := Nat.beq f 0 || Nat.beq f 1 || Nat.beq f 2 || Nat.beq f 4 || Nat.beq f 5

def gExt (f p x q r : Nat) : Nat :=
  cond (okF f && Nat.blt p x && Nat.blt x q && Nat.blt q r && Nat.blt r 16)
    (lm [lit (vC f p x q) true, lit (vO x q r) (fb f), lit (vC (f + 1) p q r) false]) 3

def gNo (f p x q : Nat) : Nat :=
  cond ((Nat.beq f 3 || Nat.beq f 6) && Nat.blt p x && Nat.blt x q && Nat.blt q 16)
    (lm [lit (vC f p x q) true]) 3

def gEx (f p x q : Nat) : Nat :=
  cond (okF f && Nat.blt p x && Nat.blt x q && Nat.blt q 16)
    (lm [lit (vC f p x q) true, lit (vE f p q) false]) 3

def gPair (fi fj p q : Nat) : Nat :=
  cond (((Nat.beq fi 1 && Nat.beq fj 5) || (Nat.beq fi 2 && (Nat.beq fj 4 || Nat.beq fj 5))) &&
      Nat.blt p q && Nat.blt q 16)
    (lm [lit (vE fi p q) true, lit (vE fj p q) true]) 3

def sx (i : Nat) : Nat := vO (6 - i) (6 - i + 1) (6 - i + 2)
def sy (i : Nat) : Nat := vO (7 + i) (7 + i + 1) (7 + i + 2)

def gLex (idx kind : Nat) : Nat :=
  cond (Nat.blt idx 7 && (Nat.beq kind 0 || (Nat.blt idx 6 && (Nat.beq kind 1 || Nat.beq kind 2))))
    (lm (cond (Nat.beq idx 0) [] [lit (vQ (idx - 1)) true] ++
      cond (Nat.beq kind 0) [lit (sx idx) true, lit (sy idx) false]
        (cond (Nat.beq kind 1) [lit (sx idx) true, lit (vQ idx) false]
          [lit (sy idx) false, lit (vQ idx) false]))) 3

def gCube : List (Nat × Bool) → Nat → Nat
  | [], _ => 3
  | (s, v) :: _, 0 => cond (Nat.blt s 14) (lm [lit (vO s (s + 1) (s + 2)) (!v)]) 3
  | _ :: l, i + 1 => gCube l i

def gen (cube : List (Nat × Bool)) (c : Nat) : Nat :=
  cond (Nat.beq (c % 16) 1) (gPk (c / 16 % 16) (c / 256 % 16) (c / 4096 % 16) (c / 65536 % 16) (c / 1048576 % 16))
  (cond (Nat.beq (c % 16) 2) (gBase (c / 16 % 16) (c / 256 % 16) (c / 4096 % 16) (c / 65536 % 16))
  (cond (Nat.beq (c % 16) 3) (gExt (c / 16 % 16) (c / 256 % 16) (c / 4096 % 16) (c / 65536 % 16) (c / 1048576 % 16))
  (cond (Nat.beq (c % 16) 4) (gNo (c / 16 % 16) (c / 256 % 16) (c / 4096 % 16) (c / 65536 % 16))
  (cond (Nat.beq (c % 16) 5) (gEx (c / 16 % 16) (c / 256 % 16) (c / 4096 % 16) (c / 65536 % 16))
  (cond (Nat.beq (c % 16) 6) (gPair (c / 16 % 16) (c / 256 % 16) (c / 4096 % 16) (c / 65536 % 16))
  (cond (Nat.beq (c % 16) 7) (gLex (c / 16 % 16) (c / 256 % 16))
  (cond (Nat.beq (c % 16) 8) (gCube cube (c / 16)) 3)))))))

/-! ## masks and literals -/

theorem testBit_lm : ∀ {L : List Nat} {l : Nat}, l ∈ L → (lm L).testBit l = true
  | [], _, h => by simp at h
  | a :: t, l, h => by
    show (1 <<< a ||| lm t).testBit l = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.1 h with rfl | h
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]; rfl
    · rw [testBit_lm h, Bool.or_true]

theorem litv_lit (B : Nat) (τ : Nat → Bool) (v : Nat) (b : Bool) (h : 2 * v + 1 < B) :
    litv B τ (lit v b) = (τ v != b) := by
  unfold litv lit
  have e1 : (2 * v + cond b 1 0) / 2 = v := by cases b <;> (simp only [cond]; omega)
  have e2 : (2 * v + cond b 1 0) % 2 = cond b 1 0 := by cases b <;> (simp only [cond]; omega)
  rw [if_pos (by cases b <;> (simp only [cond]; omega)), e1, e2]
  cases b <;> rfl

theorem mt_of {τ : Nat → Bool} {L : List Nat} {v : Nat} {b : Bool} (hm : lit v b ∈ L)
    (hB : 2 * v + 1 < 69134) (h : τ v ≠ b) : MTrue BB τ (lm L) :=
  ⟨lit v b, testBit_lm hm, by rw [litv_lit BB τ v b hB]; exact bne_iff_ne.2 h⟩

theorem mem_r {a : Nat} {l1 l2 : List Nat} (h : a ∈ l2) : a ∈ l1 ++ l2 := List.mem_append.2 (Or.inr h)

theorem mt3 (τ : Nat → Bool) : MTrue BB τ 3 := mtrue3 BB (by decide) τ

theorem mt_cond {τ : Nat → Bool} {x y : Nat} {b : Bool} (hx : MTrue BB τ x) (hy : MTrue BB τ y) :
    MTrue BB τ (cond b x y) := by cases b <;> assumption

theorem mt_guard {τ : Nat → Bool} {x : Nat} {b : Bool} (h : b = true → MTrue BB τ x) :
    MTrue BB τ (cond b x 3) := by
  cases b
  · exact mt3 τ
  · exact h rfl

/-! ## decoding -/

theorem tau_vO (g : C) {p q r : Nat} (hp : p < 16) (hq : q < 16) (hr : r < 16) :
    tau g (vO p q r) = o g p q r := by
  have h : Nat.blt (vO p q r) 4097 = true := by rw [Nat.blt_eq]; unfold vO; omega
  have e1 : (vO p q r - 1) / 256 % 16 = p := by unfold vO; omega
  have e2 : (vO p q r - 1) / 16 % 16 = q := by unfold vO; omega
  have e3 : (vO p q r - 1) % 16 = r := by unfold vO; omega
  simp only [tau, h, cond_true, e1, e2, e3]

theorem tau_vC (g : C) {f p x q : Nat} (hf : f < 7) (hp : p < 16) (hx : x < 16) (hq : q < 16) :
    tau g (vC f p x q) = ch g (fb f) (fn f) p x q := by
  have h1 : Nat.blt (vC f p x q) 4097 = false := by
    cases h : Nat.blt (vC f p x q) 4097
    · rfl
    · rw [Nat.blt_eq] at h; unfold vC at h; omega
  have h2 : Nat.blt (vC f p x q) 32769 = true := by rw [Nat.blt_eq]; unfold vC; omega
  have e0 : (vC f p x q - 4097) / 4096 = f := by unfold vC; omega
  have e1 : (vC f p x q - 4097) / 256 % 16 = p := by unfold vC; omega
  have e2 : (vC f p x q - 4097) / 16 % 16 = x := by unfold vC; omega
  have e3 : (vC f p x q - 4097) % 16 = q := by unfold vC; omega
  simp only [tau, h1, h2, cond_true, cond_false, e0, e1, e2, e3]

theorem tau_vE (g : C) {f p q : Nat} (hf : f < 7) (hp : p < 16) (hq : q < 16) :
    tau g (vE f p q) = ex g (fb f) (fn f) p q := by
  have h1 : Nat.blt (vE f p q) 4097 = false := by
    cases h : Nat.blt (vE f p q) 4097
    · rfl
    · rw [Nat.blt_eq] at h; unfold vE at h; omega
  have h2 : Nat.blt (vE f p q) 32769 = false := by
    cases h : Nat.blt (vE f p q) 32769
    · rfl
    · rw [Nat.blt_eq] at h; unfold vE at h; omega
  have h3 : Nat.blt (vE f p q) 34561 = true := by rw [Nat.blt_eq]; unfold vE; omega
  have e0 : (vE f p q - 32769) / 256 = f := by unfold vE; omega
  have e1 : (vE f p q - 32769) / 16 % 16 = p := by unfold vE; omega
  have e2 : (vE f p q - 32769) % 16 = q := by unfold vE; omega
  simp only [tau, h1, h2, h3, cond_true, cond_false, e0, e1, e2]

theorem tau_vQ (g : C) (i : Nat) : tau g (vQ i) = qv g i := by
  have h1 : Nat.blt (vQ i) 4097 = false := by
    cases h : Nat.blt (vQ i) 4097
    · rfl
    · rw [Nat.blt_eq] at h; unfold vQ at h; omega
  have h2 : Nat.blt (vQ i) 32769 = false := by
    cases h : Nat.blt (vQ i) 32769
    · rfl
    · rw [Nat.blt_eq] at h; unfold vQ at h; omega
  have h3 : Nat.blt (vQ i) 34561 = false := by
    cases h : Nat.blt (vQ i) 34561
    · rfl
    · rw [Nat.blt_eq] at h; unfold vQ at h; omega
  have e : vQ i - 34561 = i := by unfold vQ; omega
  simp only [tau, h1, h2, h3, cond_false, e]

/-! ## chains -/

theorem ch_zero {g : C} {b : Bool} {p x q : Nat} :
    ch g b 0 p x q = true ↔ p < x ∧ x < q ∧ q < 16 ∧ o g p x q = b := by
  simp [ch, Nat.blt_eq, and_assoc]

theorem ch_succ {g : C} {b : Bool} {n p x q : Nat} :
    ch g b (n + 1) p x q = true ↔
      x < q ∧ q < 16 ∧ ∃ w, w < 16 ∧ ch g b n p w x = true ∧ o g w x q = b := by
  simp [ch, Nat.blt_eq, List.any_eq_true, List.mem_range, and_assoc]

theorem ex_iff {g : C} {b : Bool} {n p q : Nat} :
    ex g b n p q = true ↔ ∃ x, x < 16 ∧ ch g b n p x q = true := by
  simp [ex, List.any_eq_true, List.mem_range]

theorem qv_iff {g : C} {i : Nat} : qv g i = true ↔ ∀ j, j < i + 1 → sv g (6 - j) = sv g (7 + j) := by
  simp [qv, List.all_eq_true, List.mem_range]

theorem u6_m6 (g : C) (hp : packet g) {p x q : Nat} (h : ch g false 3 p x q = true) : M6 g := by
  obtain ⟨hxq, hq, w3, -, h3, e3⟩ := ch_succ.1 h
  obtain ⟨hw3x, -, w2, -, h2, e2⟩ := ch_succ.1 h3
  obtain ⟨hw2w3, -, w1, -, h1, e1⟩ := ch_succ.1 h2
  obtain ⟨hpw1, hw1w2, -, e0⟩ := ch_zero.1 h1
  exact cup6 g hp e0 e1 e2 e3 hpw1 hw1w2 hw2w3 hw3x hxq hq

theorem k5_a5 (g : C) (hp : packet g) {p x q : Nat} (h : ch g true 2 p x q = true) : A5 g := by
  obtain ⟨hxq, hq, w2, -, h2, e2⟩ := ch_succ.1 h
  obtain ⟨hw2x, -, w1, -, h1, e1⟩ := ch_succ.1 h2
  obtain ⟨hpw1, hw1w2, -, e0⟩ := ch_zero.1 h1
  exact cap5 g hp hpw1 hw1w2 hw2x hxq hq e0 e1 e2

theorem ex44 (g : C) (hp : packet g) {p q : Nat} (h1 : ex g false 1 p q = true)
    (h2 : ex g true 1 p q = true) : M6 g := by
  obtain ⟨x, -, hx⟩ := ex_iff.1 h1
  obtain ⟨hxq, hq, w, -, hw, e2⟩ := ch_succ.1 hx
  obtain ⟨hpw, hwx, -, e1⟩ := ch_zero.1 hw
  obtain ⟨y, -, hy⟩ := ex_iff.1 h2
  obtain ⟨hyq, -, v, -, hv, f2⟩ := ch_succ.1 hy
  obtain ⟨hpv, hvy, -, f1⟩ := ch_zero.1 hv
  exact pair44 g hp e1 e2 f1 f2 hpw hwx hxq hpv hvy hyq hq

theorem cup5 {g : C} {p q : Nat} (h : ex g false 2 p q = true) : ∃ u1 u2 u3, o g p u1 u2 = false ∧
    o g u1 u2 u3 = false ∧ o g u2 u3 q = false ∧ p < u1 ∧ u1 < u2 ∧ u2 < u3 ∧ u3 < q ∧ q < 16 := by
  obtain ⟨x, -, hx⟩ := ex_iff.1 h
  obtain ⟨hxq, hq, w2, -, h2, e2⟩ := ch_succ.1 hx
  obtain ⟨hw2x, -, w1, -, h1, e1⟩ := ch_succ.1 h2
  obtain ⟨hpw1, hw1w2, -, e0⟩ := ch_zero.1 h1
  exact ⟨w1, w2, x, e0, e1, e2, hpw1, hw1w2, hw2x, hxq, hq⟩

theorem ex53 (g : C) (hp : packet g) {p q : Nat} (h1 : ex g false 2 p q = true)
    (h2 : ex g true 0 p q = true) : M6 g := by
  obtain ⟨u1, u2, u3, e0, e1, e2, a1, a2, a3, a4, hq⟩ := cup5 h1
  obtain ⟨k, -, hk⟩ := ex_iff.1 h2
  obtain ⟨b1, b2, -, f0⟩ := ch_zero.1 hk
  exact pair53 g hp e0 e1 e2 f0 a1 a2 a3 a4 b1 b2 hq

theorem ex54 (g : C) (hp : packet g) {p q : Nat} (h1 : ex g false 2 p q = true)
    (h2 : ex g true 1 p q = true) : M6 g := by
  obtain ⟨u1, u2, u3, e0, e1, e2, a1, a2, a3, a4, hq⟩ := cup5 h1
  obtain ⟨y, -, hy⟩ := ex_iff.1 h2
  obtain ⟨hyq, -, v, -, hv, f2⟩ := ch_succ.1 hy
  obtain ⟨hpv, hvy, -, f1⟩ := ch_zero.1 hv
  exact pair54 g hp e0 e1 e2 f1 f2 a1 a2 a3 a4 hpv hvy hyq hq

/-! ## every clause family is true under tau g -/

theorem pk_dec : ∀ pat, pat < 16 → forb pat = true → ∀ a b c d : Bool,
    ((a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) →
    a ≠ bt pat 0 ∨ b ≠ bt pat 1 ∨ c ≠ bt pat 2 ∨ d ≠ bt pat 3 := by decide

theorem fam_pk (g : C) (hp : packet g) (p q r t pat : Nat) : MTrue BB (tau g) (gPk p q r t pat) := by
  unfold gPk; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hv
  obtain ⟨h1, h2, h3, h4, h5, hf⟩ := hv
  rcases pk_dec pat h5 hf _ _ _ _ (packet_pts g hp h1 h2 h3 h4) with e | e | e | e
  · exact mt_of (v := vO p q r) (b := bt pat 0) (by simp) (by unfold vO; omega)
      (by rw [tau_vO g (by omega) (by omega) (by omega)]; exact e)
  · exact mt_of (v := vO p q t) (b := bt pat 1) (by simp) (by unfold vO; omega)
      (by rw [tau_vO g (by omega) (by omega) (by omega)]; exact e)
  · exact mt_of (v := vO p r t) (b := bt pat 2) (by simp) (by unfold vO; omega)
      (by rw [tau_vO g (by omega) (by omega) (by omega)]; exact e)
  · exact mt_of (v := vO q r t) (b := bt pat 3) (by simp) (by unfold vO; omega)
      (by rw [tau_vO g (by omega) (by omega) (by omega)]; exact e)

theorem fam_base (g : C) (f p q r : Nat) : MTrue BB (tau g) (gBase f p q r) := by
  unfold gBase; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc] at hv
  obtain ⟨hf, h1, h2, h3⟩ := hv
  have hn : fn f = 0 := by rcases hf with rfl | rfl <;> rfl
  by_cases ho : o g p q r = fb f
  · refine mt_of (v := vC f p q r) (b := false) (by simp) (by unfold vC; omega) ?_
    rw [tau_vC g (by omega) (by omega) (by omega) (by omega), hn, ch_zero.2 ⟨h1, h2, h3, ho⟩]
    decide
  · exact mt_of (v := vO p q r) (b := fb f) (by simp) (by unfold vO; omega)
      (by rw [tau_vO g (by omega) (by omega) (by omega)]; exact ho)

theorem okF_iff {f : Nat} (h : okF f = true) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 5 := by
  simp only [okF, Bool.or_eq_true, Nat.beq_eq] at h; omega

theorem fam_ext (g : C) (f p x q r : Nat) : MTrue BB (tau g) (gExt f p x q r) := by
  unfold gExt; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hv
  obtain ⟨hf, h1, h2, h3, h4⟩ := hv
  have hf' := okF_iff hf
  have hs : fb (f + 1) = fb f ∧ fn (f + 1) = fn f + 1 := by
    rcases hf' with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  by_cases hc : ch g (fb f) (fn f) p x q = true
  · by_cases ho : o g x q r = fb f
    · refine mt_of (v := vC (f + 1) p q r) (b := false) (by simp) (by unfold vC; omega) ?_
      rw [tau_vC g (by omega) (by omega) (by omega) (by omega), hs.1, hs.2,
        ch_succ.2 ⟨h3, h4, x, by omega, hc, ho⟩]
      decide
    · exact mt_of (v := vO x q r) (b := fb f) (by simp) (by unfold vO; omega)
        (by rw [tau_vO g (by omega) (by omega) (by omega)]; exact ho)
  · exact mt_of (v := vC f p x q) (b := true) (by simp) (by unfold vC; omega)
      (by rw [tau_vC g (by omega) (by omega) (by omega) (by omega)]; exact hc)

theorem fam_no (g : C) (hp : packet g) (hm : ¬M6 g) (ha : ¬A5 g) (f p x q : Nat) :
    MTrue BB (tau g) (gNo f p x q) := by
  unfold gNo; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc] at hv
  obtain ⟨hf, h1, h2, h3⟩ := hv
  refine mt_of (v := vC f p x q) (b := true) (by simp) (by unfold vC; omega) ?_
  rw [tau_vC g (by omega) (by omega) (by omega) (by omega)]
  rcases hf with rfl | rfl
  · exact fun h => hm (u6_m6 g hp h)
  · exact fun h => ha (k5_a5 g hp h)

theorem fam_ex (g : C) (f p x q : Nat) : MTrue BB (tau g) (gEx f p x q) := by
  unfold gEx; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hv
  obtain ⟨hf, h1, h2, h3⟩ := hv
  have hf' := okF_iff hf
  by_cases hc : ch g (fb f) (fn f) p x q = true
  · refine mt_of (v := vE f p q) (b := false) (by simp) (by unfold vE; omega) ?_
    rw [tau_vE g (by omega) (by omega) (by omega), ex_iff.2 ⟨x, by omega, hc⟩]
    decide
  · exact mt_of (v := vC f p x q) (b := true) (by simp) (by unfold vC; omega)
      (by rw [tau_vC g (by omega) (by omega) (by omega) (by omega)]; exact hc)

theorem fam_pair (g : C) (hp : packet g) (hm : ¬M6 g) (fi fj p q : Nat) :
    MTrue BB (tau g) (gPair fi fj p q) := by
  unfold gPair; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc] at hv
  obtain ⟨hf, h1, h2⟩ := hv
  have hf7 : fi < 7 ∧ fj < 7 := by omega
  by_cases e1 : ex g (fb fi) (fn fi) p q = true
  · by_cases e2 : ex g (fb fj) (fn fj) p q = true
    · exfalso; apply hm
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact ex44 g hp e1 e2
      · exact ex53 g hp e1 e2
      · exact ex54 g hp e1 e2
    · exact mt_of (v := vE fj p q) (b := true) (by simp) (by unfold vE; omega)
        (by rw [tau_vE g hf7.2 (by omega) (by omega)]; exact e2)
  · exact mt_of (v := vE fi p q) (b := true) (by simp) (by unfold vE; omega)
      (by rw [tau_vE g hf7.1 (by omega) (by omega)]; exact e1)

theorem tau_sx (g : C) {i : Nat} (h : i < 7) : tau g (sx i) = sv g (6 - i) :=
  tau_vO g (by omega) (by omega) (by omega)

theorem tau_sy (g : C) {i : Nat} (h : i < 7) : tau g (sy i) = sv g (7 + i) :=
  tau_vO g (by omega) (by omega) (by omega)

theorem fam_lex (g : C) (hl : LEX g) (idx kind : Nat) : MTrue BB (tau g) (gLex idx kind) := by
  unfold gLex; apply mt_guard; intro hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hv
  obtain ⟨hi, hk⟩ := hv
  by_cases hpre : idx ≠ 0 ∧ qv g (idx - 1) = false
  · have hb : Nat.beq idx 0 = false := by
      cases h : Nat.beq idx 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hpre.1
    refine mt_of (v := vQ (idx - 1)) (b := true) (by simp [hb]) (by unfold vQ; omega) ?_
    rw [tau_vQ, hpre.2]; decide
  have P : ∀ i, i < idx → sv g (6 - i) = sv g (7 + i) := by
    intro i hii
    have hq : qv g (idx - 1) = true := by
      cases h : qv g (idx - 1)
      · exact absurd ⟨by omega, h⟩ hpre
      · rfl
    exact qv_iff.1 hq i (by omega)
  have L := hl idx hi P
  have Q : sv g (6 - idx) = sv g (7 + idx) → qv g idx = true := fun e => qv_iff.2 fun j hj => by
    rcases Nat.lt_or_ge j idx with h | h
    · exact P j h
    · rw [show j = idx by omega]; exact e
  have mx : sv g (6 - idx) = false → MTrue BB (tau g) (lm (cond (Nat.beq idx 0) [] [lit (vQ (idx - 1)) true] ++
      cond (Nat.beq kind 0) [lit (sx idx) true, lit (sy idx) false]
        (cond (Nat.beq kind 1) [lit (sx idx) true, lit (vQ idx) false]
          [lit (sy idx) false, lit (vQ idx) false]))) := fun hx => by
    rcases hk with rfl | ⟨h6, rfl | rfl⟩
    · exact mt_of (v := sx idx) (b := true) (mem_r (l2 := [lit (sx idx) true, lit (sy idx) false]) (by simp)) (by unfold sx vO; omega)
        (by rw [tau_sx g hi, hx]; decide)
    · exact mt_of (v := sx idx) (b := true) (mem_r (l2 := [lit (sx idx) true, lit (vQ idx) false]) (by simp)) (by unfold sx vO; omega)
        (by rw [tau_sx g hi, hx]; decide)
    · cases hy : sv g (7 + idx)
      · exact mt_of (v := vQ idx) (b := false) (mem_r (l2 := [lit (sy idx) false, lit (vQ idx) false]) (by simp)) (by unfold vQ; omega)
          (by rw [tau_vQ, Q (by rw [hx, hy])]; decide)
      · exact mt_of (v := sy idx) (b := false) (mem_r (l2 := [lit (sy idx) false, lit (vQ idx) false]) (by simp)) (by unfold sy vO; omega)
          (by rw [tau_sy g hi, hy]; decide)
  cases hx : sv g (6 - idx)
  · exact mx hx
  · have hy := L hx
    rcases hk with rfl | ⟨h6, rfl | rfl⟩
    · exact mt_of (v := sy idx) (b := false) (mem_r (l2 := [lit (sx idx) true, lit (sy idx) false]) (by simp)) (by unfold sy vO; omega)
        (by rw [tau_sy g hi, hy]; decide)
    · exact mt_of (v := vQ idx) (b := false) (mem_r (l2 := [lit (sx idx) true, lit (vQ idx) false]) (by simp)) (by unfold vQ; omega)
        (by rw [tau_vQ, Q (by rw [hx, hy])]; decide)
    · exact mt_of (v := sy idx) (b := false) (mem_r (l2 := [lit (sy idx) false, lit (vQ idx) false]) (by simp)) (by unfold sy vO; omega)
        (by rw [tau_sy g hi, hy]; decide)

theorem fam_cube (g : C) : ∀ (cube : List (Nat × Bool)), (∀ t ∈ cube, sv g t.1 = t.2) →
    ∀ i, MTrue BB (tau g) (gCube cube i)
  | [], _, _ => mt3 _
  | (s, v) :: _, h, 0 => by
    show MTrue BB (tau g) (cond (Nat.blt s 14) (lm [lit (vO s (s + 1) (s + 2)) (!v)]) 3)
    apply mt_guard; intro hv; rw [Nat.blt_eq] at hv
    have hs : sv g s = v := h (s, v) (by simp)
    refine mt_of (v := vO s (s + 1) (s + 2)) (b := !v) (by simp) (by unfold vO; omega) ?_
    rw [tau_vO g (by omega) (by omega) (by omega)]
    show sv g s ≠ !v
    rw [hs]; cases v <;> decide
  | _ :: l, h, i + 1 => fam_cube g l (fun t ht => h t (List.mem_cons_of_mem _ ht)) i

theorem sem (g : C) (hp : packet g) (hl : LEX g) (cube : List (Nat × Bool))
    (hc : ∀ t ∈ cube, sv g t.1 = t.2) (hm : ¬M6 g) (ha : ¬A5 g) : ∀ c, MTrue BB (tau g) (gen cube c) := by
  intro c; unfold gen
  exact mt_cond (fam_pk g hp ..) (mt_cond (fam_base g ..) (mt_cond (fam_ext g ..) (mt_cond (fam_no g hp hm ha ..)
    (mt_cond (fam_ex g ..) (mt_cond (fam_pair g hp hm ..) (mt_cond (fam_lex g hl ..)
      (mt_cond (fam_cube g cube hc _) (mt3 _))))))))

end HX
