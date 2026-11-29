/-
Kernel LRAT checker (v7) with a soundness proof.
Literal code l: variable l / 2, negative iff l is odd.  A clause is a bitmask over literal codes.
Literals with code ≥ B (B even) all belong to one phantom variable B / 2, so the step rule below is
sound for every bit position without any range bookkeeping.
Every node stores its clause as packed literals.  An original (rank ≤ m) is accepted only if its mask
equals `gen` of the code kept in its hint field; the leaf file proves every `gen` mask true.
-/
namespace LC

inductive T where
  | e : T
  | n : Nat → Nat → Nat → T → T → T

def T.find : T → Nat → T
  | .e, _ => .e
  | t@(.n _ _ _ l r), k => cond (Nat.beq k 1) t
      (cond (Nat.beq (Nat.land k 1) 0) (l.find (Nat.shiftRight k 1)) (r.find (Nat.shiftRight k 1)))

/-- odd bit positions below 2n -/
def oddMask : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.lor (oddMask n) (Nat.shiftLeft 1 (2 * n + 1))

def mk (LB : Nat) : Nat → Nat → Nat → Nat
  | 0, _, A => A
  | f + 1, n, A => cond (Nat.beq n 0) A
      (mk LB f (Nat.shiftRight n LB) (Nat.lor A (Nat.shiftLeft 1 (Nat.land n (Nat.pred (Nat.shiftLeft 1 LB))))))

structure P where
  gen : Nat → Nat
  m : Nat
  LB : Nat
  FL : Nat
  HB : Nat
  EV : Nat

def nmask (p : P) : T → Nat
  | .n _ c _ _ _ => mk p.LB p.FL c 0
  | .e => 3

def cmask (p : P) (t : T) (k : Nat) : Nat := match t.find k with
  | .n _ c _ _ _ => mk p.LB p.FL c 0
  | .e => 3

def crank (t : T) (k : Nat) : Nat := match t.find k with
  | .n r _ _ _ _ => r
  | .e => 0

def step (EV Af R : Nat) : Nat :=
  Nat.lor Af (cond (Nat.beq (Nat.land R EV) 0) (Nat.shiftLeft R 1) (Nat.shiftRight R 1))

def rup (p : P) (t : T) (rj : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, hs, Af => match Nat.land hs (Nat.pred (Nat.shiftLeft 1 p.HB)) with
    | 0 => false
    | k + 1 => cond (Nat.blt (crank t (k + 1)) rj)
      (cond (Nat.beq (Nat.xor (cmask p t (k + 1)) (Nat.land (cmask p t (k + 1)) Af)) 0) true
        (cond (Nat.beq (Nat.land (Nat.xor (cmask p t (k + 1)) (Nat.land (cmask p t (k + 1)) Af))
                        (Nat.pred (Nat.xor (cmask p t (k + 1)) (Nat.land (cmask p t (k + 1)) Af)))) 0)
          (rup p t rj f (Nat.shiftRight hs p.HB)
            (step p.EV Af (Nat.xor (cmask p t (k + 1)) (Nat.land (cmask p t (k + 1)) Af))))
          false))
      false

def nodeOK (p : P) (db : T) (FH r c h : Nat) : Bool :=
  cond (Nat.ble r p.m) (Nat.beq (mk p.LB p.FL c 0) (p.gen h)) (rup p db r FH h (mk p.LB p.FL c 0))

def chk (p : P) (FH : Nat) (db : T) : T → Bool
  | .e => true
  | .n r c h l rt => cond (nodeOK p db FH r c h) (cond (chk p FH db l) (chk p FH db rt) false) false

/-! ## Semantics -/

def litv (B : Nat) (τ : Nat → Bool) (l : Nat) : Bool :=
  (if l < B then τ (l / 2) else τ (B / 2)) != (l % 2 == 1)

def MTrue (B : Nat) (τ : Nat → Bool) (M : Nat) : Prop := ∃ l, M.testBit l = true ∧ litv B τ l = true
def AFalse (B : Nat) (τ : Nat → Bool) (A : Nat) : Prop := ∀ l, A.testBit l = true → litv B τ l = false

theorem testBit_oddMask (n l : Nat) : (oddMask n).testBit l = (decide (l < 2 * n) && l % 2 == 1) := by
  induction n with
  | zero => simp [oddMask]
  | succ n ih =>
    show (oddMask n ||| 1 <<< (2 * n + 1)).testBit l = _
    rw [Nat.testBit_or, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h; omega
    · intro h; omega

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · -- R = 2k, k ≥ 1
      have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · -- R odd: bits ≥ 1 of R and R - 1 agree, so R / 2 = 0
      have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

theorem litv_comp (B : Nat) (hB : B % 2 = 0) (τ : Nat → Bool) (u : Nat) :
    litv B τ (if (oddMask (B / 2)).testBit u then u - 1 else u + 1) = !litv B τ u := by
  rw [testBit_oddMask]
  by_cases h1 : u < B
  · have e1 : u < 2 * (B / 2) := by omega
    by_cases h2 : u % 2 = 1
    · have : (decide (u < 2 * (B / 2)) && u % 2 == 1) = true := by simp [e1, h2]
      rw [if_pos this]; unfold litv
      rw [if_pos (by omega), if_pos h1, show (u - 1) / 2 = u / 2 by omega,
        show (u - 1) % 2 = 0 by omega, h2]
      cases τ (u / 2) <;> rfl
    · have h2' : u % 2 = 0 := by omega
      have : (decide (u < 2 * (B / 2)) && u % 2 == 1) = false := by simp [h2']
      rw [if_neg (by simp [this])]; unfold litv
      rw [if_pos (by omega), if_pos h1, show (u + 1) / 2 = u / 2 by omega,
        show (u + 1) % 2 = 1 by omega, h2']
      cases τ (u / 2) <;> rfl
  · have e1 : ¬ u < 2 * (B / 2) := by omega
    have : (decide (u < 2 * (B / 2)) && u % 2 == 1) = false := by simp [e1]
    rw [if_neg (by simp [this])]; unfold litv
    rw [if_neg (by omega), if_neg h1]
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [show (u + 1) % 2 = 1 by omega, h2]; cases τ (B / 2) <;> rfl
    · rw [show (u + 1) % 2 = 0 by omega, h2]; cases τ (B / 2) <;> rfl

def comp (B u : Nat) : Nat := if (oddMask (B / 2)).testBit u then u - 1 else u + 1

theorem step_eq (B u A : Nat) : step (oddMask (B / 2)) A (2 ^ u) = Nat.lor A (2 ^ comp B u) := by
  unfold step comp
  by_cases h : (oddMask (B / 2)).testBit u = true
  · have hb : (Nat.land (2 ^ u) (oddMask (B / 2))).testBit u = true := by
      show (2 ^ u &&& oddMask (B / 2)).testBit u = true
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, h]; rfl
    have hne : Nat.land (2 ^ u) (oddMask (B / 2)) ≠ 0 := fun e => by
      rw [e, Nat.zero_testBit] at hb; exact Bool.false_ne_true hb
    have hbeq : Nat.beq (Nat.land (2 ^ u) (oddMask (B / 2))) 0 = false :=
      Bool.eq_false_iff.mpr (fun e => hne (Nat.eq_of_beq_eq_true e))
    have hu : 1 ≤ u := by
      rw [testBit_oddMask] at h; simp at h; omega
    rw [hbeq, if_pos h]
    show Nat.lor A (2 ^ u >>> 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, show u = (u - 1) + 1 by omega, Nat.pow_succ,
      Nat.mul_div_cancel _ (by decide), show u - 1 + 1 - 1 = u - 1 by omega]
  · have hz : Nat.land (2 ^ u) (oddMask (B / 2)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      show (2 ^ u &&& oddMask (B / 2)).testBit i = (0 : Nat).testBit i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : u = i
      · subst hi; simp at h; simp [h]
      · simp [hi]
    rw [hz, if_neg h]
    show Nat.lor A (2 ^ u <<< 1) = _
    rw [Nat.shiftLeft_eq, ← Nat.pow_add]

theorem testBit_diff (c A l : Nat) :
    (Nat.xor c (Nat.land c A)).testBit l = (c.testBit l && !A.testBit l) := by
  show (c ^^^ (c &&& A)).testBit l = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases c.testBit l <;> cases A.testBit l <;> rfl

theorem rup_sound (p : P) (B : Nat) (hB : B % 2 = 0) (hEV : p.EV = oddMask (B / 2))
    (τ : Nat → Bool) (t : T) (rj : Nat)
    (hyp : ∀ k, crank t k < rj → MTrue B τ (cmask p t k)) :
    ∀ f hs Af, AFalse B τ Af → rup p t rj f hs Af = true → False := by
  intro f
  induction f with
  | zero => intro hs Af _ h; simp [rup] at h
  | succ f ih =>
    intro hs Af hA h
    unfold rup at h
    split at h
    · simp at h
    · rename_i k _
      cases hb : Nat.blt (crank t (k + 1)) rj
      · rw [hb] at h; simp at h
      · rw [hb] at h
        obtain ⟨l0, hl0, hv0⟩ := hyp (k + 1) (by simpa using hb)
        generalize cmask p t (k + 1) = c at h hl0 hv0
        have hAl0 : Af.testBit l0 = false := by
          cases e : Af.testBit l0
          · rfl
          · have := hA l0 e; rw [hv0] at this; exact absurd this (by decide)
        have hRl0 : (Nat.xor c (Nat.land c Af)).testBit l0 = true := by
          rw [testBit_diff, hl0, hAl0]; rfl
        generalize hR : Nat.xor c (Nat.land c Af) = R at h hRl0
        cases h0 : Nat.beq R 0
        · rw [h0] at h
          cases hP : Nat.beq (Nat.land R (Nat.pred R)) 0
          · rw [hP] at h; simp at h
          · rw [hP] at h
            have hR0 : R ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at hRl0; exact Bool.false_ne_true hRl0
            obtain ⟨u, hu⟩ := pow2_of_and_pred R hR0 (Nat.eq_of_beq_eq_true hP)
            subst hu
            simp only [cond_false, cond_true] at h
            rw [hEV, step_eq] at h
            refine ih _ _ ?_ h
            have hlu : l0 = u := by
              rw [Nat.testBit_two_pow] at hRl0; simpa [eq_comm] using hRl0
            subst hlu
            intro l hl
            have hl' : (Af ||| 2 ^ comp B l0).testBit l = true := hl
            rw [Nat.testBit_or, Nat.testBit_two_pow] at hl'
            cases e : Af.testBit l
            · rw [e] at hl'; simp at hl'; subst hl'
              unfold comp; rw [litv_comp B hB τ l0, hv0]; rfl
            · exact hA l e
        · have : R = 0 := Nat.eq_of_beq_eq_true h0
          rw [this, Nat.zero_testBit] at hRl0; exact Bool.false_ne_true hRl0

inductive Sub : T → T → Prop
  | refl (t : T) : Sub t t
  | left {s : T} {r c h : Nat} {l rt : T} : Sub s l → Sub s (.n r c h l rt)
  | right {s : T} {r c h : Nat} {l rt : T} : Sub s rt → Sub s (.n r c h l rt)

theorem Sub.trans {a b c : T} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  induction h2 with
  | refl => exact h1
  | left _ ih => exact Sub.left ih
  | right _ ih => exact Sub.right ih

theorem find_sub : ∀ (t : T) (k : Nat), t.find k = .e ∨ Sub (t.find k) t := by
  intro t
  induction t with
  | e => intro k; left; rfl
  | n r c h l rt ihl ihr =>
    intro k
    unfold T.find
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · rcases ihr (k >>> 1) with e | s
        · left; exact e
        · right; exact Sub.right s
      · rcases ihl (k >>> 1) with e | s
        · left; exact e
        · right; exact Sub.left s
    · right; exact Sub.refl _

theorem chk_sub (p : P) (FH : Nat) (db : T) {s t : T} (hs : Sub s t) :
    chk p FH db t = true → chk p FH db s = true := by
  induction hs with
  | refl => exact id
  | left _ ih =>
    intro h; apply ih; unfold chk at h
    revert h; cases nodeOK p db FH _ _ _ <;> cases chk p FH db _ <;> simp
  | right _ ih =>
    intro h; apply ih; unfold chk at h
    revert h; cases nodeOK p db FH _ _ _ <;> cases chk p FH db _ <;> cases chk p FH db _ <;> simp

theorem mtrue3 (B : Nat) (hB : B % 2 = 0) (τ : Nat → Bool) : MTrue B τ 3 := by
  unfold MTrue litv
  cases e : τ 0
  · refine ⟨1, by decide, ?_⟩
    by_cases h : 1 < B
    · simp [h, e]
    · have : B = 0 := by omega
      subst this; simp [e]
  · refine ⟨0, by decide, ?_⟩
    by_cases h : 0 < B
    · simp [h, e]
    · have : B = 0 := by omega
      subst this; simp [e]

theorem cmask_eq (p : P) (t : T) (k : Nat) : cmask p t k = nmask p (t.find k) := by
  unfold cmask nmask; cases t.find k <;> rfl

theorem crank_eq (t : T) (k : Nat) : crank t k = (match t.find k with | .n r _ _ _ _ => r | .e => 0) := rfl

/-- every clause reachable in a checked database is true under any τ satisfying the originals -/
theorem all_true (p : P) (B : Nat) (hB : B % 2 = 0) (hEV : p.EV = oddMask (B / 2))
    (τ : Nat → Bool) (hgen : ∀ c, MTrue B τ (p.gen c)) (FH : Nat) (db : T)
    (hchk : chk p FH db db = true) : ∀ k, MTrue B τ (cmask p db k) := by
  have main : ∀ n, ∀ s, Sub s db → (match s with | .n r _ _ _ _ => r | .e => 0) = n →
      MTrue B τ (nmask p s) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs hn
      cases s with
      | e => exact mtrue3 B hB τ
      | n r c h l rt =>
        simp only at hn; subst hn
        show MTrue B τ (mk p.LB p.FL c 0)
        have hc := chk_sub p FH db hs hchk
        unfold chk at hc
        have hnode : nodeOK p db FH r c h = true := by
          revert hc; cases nodeOK p db FH r c h <;> simp
        unfold nodeOK at hnode
        cases hm : Nat.ble r p.m
        · rw [hm] at hnode; simp only [cond_false] at hnode
          have hyp : ∀ k, crank db k < r → MTrue B τ (cmask p db k) := by
            intro k hk
            rw [cmask_eq]; rw [crank_eq] at hk
            rcases find_sub db k with e | sb
            · rw [e]; exact mtrue3 B hB τ
            · exact ih _ hk _ sb rfl
          refine Classical.byContradiction fun hneg => ?_
          apply rup_sound p B hB hEV τ db r hyp _ _ _ ?_ hnode
          intro l hl
          cases e : litv B τ l
          · rfl
          · exact absurd ⟨l, hl, e⟩ hneg
        · rw [hm] at hnode; simp only [cond_true] at hnode
          rw [Nat.eq_of_beq_eq_true hnode]; exact hgen h
  intro k
  rw [cmask_eq]
  rcases find_sub db k with e | sb
  · rw [e]; exact mtrue3 B hB τ
  · exact main _ _ sb rfl

theorem unsat (p : P) (B : Nat) (hB : B % 2 = 0) (hEV : p.EV = oddMask (B / 2))
    (τ : Nat → Bool) (hgen : ∀ c, MTrue B τ (p.gen c)) (FH : Nat) (db : T)
    (hchk : chk p FH db db = true) (k : Nat) (h0 : cmask p db k = 0) : False := by
  obtain ⟨l, hl, _⟩ := all_true p B hB hEV τ hgen FH db hchk k
  rw [h0, Nat.zero_testBit] at hl; exact Bool.false_ne_true hl

theorem chk_intro {p : P} {FH : Nat} {db l rt : T} {r c h : Nat} (hn : nodeOK p db FH r c h = true)
    (hl : chk p FH db l = true) (hr : chk p FH db rt = true) : chk p FH db (.n r c h l rt) = true := by
  unfold chk; rw [hn, hl, hr]; rfl

theorem chk_e (p : P) (FH : Nat) (db : T) : chk p FH db .e = true := rfl

end LC
