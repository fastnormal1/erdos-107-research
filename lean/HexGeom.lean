/-
Mathlib glue for the 17-point leaf (needs Base.lean): M6 g / A5 g + apex give the hexagon conclusion of H2.
-/
namespace HX

def even (o : C) (a b c d : Fin 17) : Prop :=
  (((o a b c).xor (o a b d)).xor (o a c d)).xor (o b c d) = false

def Hex (g : C) : Prop :=
  ∃ S : Finset (Fin 17), S.card = 6 ∧ ∃ v ∈ S, (∀ a ∈ S, v ≤ a) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v < a → a < b → b < c → even g v a b c

theorem xor_pair (x y : Bool) : (((x.xor x).xor y).xor y) = false := by
  cases x <;> cases y <;> rfl

/-- six points in x-order whose every triple has the orientation of its middle point's side -/
theorem hex_mid6 (g : C) {y0 y1 y2 y3 y4 y5 : Nat}
    (o1 : y0 < y1) (o2 : y1 < y2) (o3 : y2 < y3) (o4 : y3 < y4) (o5 : y4 < y5) (o6 : y5 < 16)
    (c1 c2 c3 c4 : Bool)
    (h012 : o g y0 y1 y2 = c1) (h013 : o g y0 y1 y3 = c1) (h014 : o g y0 y1 y4 = c1)
    (h015 : o g y0 y1 y5 = c1) (h023 : o g y0 y2 y3 = c2) (h024 : o g y0 y2 y4 = c2)
    (h025 : o g y0 y2 y5 = c2) (h034 : o g y0 y3 y4 = c3) (h035 : o g y0 y3 y5 = c3)
    (h045 : o g y0 y4 y5 = c4) (h123 : o g y1 y2 y3 = c2) (h124 : o g y1 y2 y4 = c2)
    (h125 : o g y1 y2 y5 = c2) (h134 : o g y1 y3 y4 = c3) (h135 : o g y1 y3 y5 = c3)
    (h145 : o g y1 y4 y5 = c4) (h234 : o g y2 y3 y4 = c3) (h235 : o g y2 y3 y5 = c3)
    (h245 : o g y2 y4 y5 = c4) (h345 : o g y3 y4 y5 = c4) : Hex g := by
  have v0 := pt_val (i := y0) (by omega); have v1 := pt_val (i := y1) (by omega)
  have v2 := pt_val (i := y2) (by omega); have v3 := pt_val (i := y3) (by omega)
  have v4 := pt_val (i := y4) (by omega); have v5 := pt_val (i := y5) (by omega)
  refine ⟨{pt y0, pt y1, pt y2, pt y3, pt y4, pt y5}, ?_, pt y0, by simp, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff, v0, v1, v2, v3, v4, v5] <;> omega
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Fin.le_def] <;> omega
  · intro a ha b hb c hc hva hab hbc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rw [Fin.lt_def] at hva hab hbc
    unfold even
    simp only [o] at *
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (simp only [h012, h013, h014, h015, h023, h024, h025, h034, h035, h045, h123, h124, h125,
        h134, h135, h145, h234, h235, h245, h345]; exact xor_pair _ _)

/-- the apex 0 together with five points whose triples are all `true` -/
theorem hex_apex (g : C) (hap : ∀ b c : Fin 17, 0 < b → b < c → g 0 b c = true)
    {z0 z1 z2 z3 z4 : Nat}
    (o1 : z0 < z1) (o2 : z1 < z2) (o3 : z2 < z3) (o4 : z3 < z4) (o5 : z4 < 16)
    (h012 : o g z0 z1 z2 = true) (h013 : o g z0 z1 z3 = true) (h014 : o g z0 z1 z4 = true)
    (h023 : o g z0 z2 z3 = true) (h024 : o g z0 z2 z4 = true) (h034 : o g z0 z3 z4 = true)
    (h123 : o g z1 z2 z3 = true) (h124 : o g z1 z2 z4 = true) (h134 : o g z1 z3 z4 = true)
    (h234 : o g z2 z3 z4 = true) : Hex g := by
  have v0 := pt_val (i := z0) (by omega); have v1 := pt_val (i := z1) (by omega)
  have v2 := pt_val (i := z2) (by omega); have v3 := pt_val (i := z3) (by omega)
  have v4 := pt_val (i := z4) (by omega)
  refine ⟨{0, pt z0, pt z1, pt z2, pt z3, pt z4}, ?_, 0, by simp, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff, v0, v1, v2, v3, v4] <;> omega
  · intro a _; exact Fin.zero_le a
  · intro a ha b hb c hc hva hab hbc
    have e1 := hap a b hva hab; have e2 := hap a c hva (Fin.lt_def.2 (Nat.lt_trans (Fin.lt_def.1 hab) (Fin.lt_def.1 hbc)))
    have e3 := hap b c (Fin.lt_def.2 (Nat.lt_trans (Fin.lt_def.1 hva) (Fin.lt_def.1 hab))) hbc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rw [Fin.lt_def] at hva hab hbc
    unfold even
    rw [e1, e2, e3]
    simp only [o] at *
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; first | omega | (simp at hva hab hbc; done) | (simp at hva hab hbc; omega))
    | (simp only [h012, h013, h014, h023, h024, h034, h123, h124, h134, h234]; rfl)

theorem m6_hex (g : C) : M6 g → Hex g := by
  rintro ⟨y0, y1, y2, y3, y4, y5, c1, c2, c3, c4, o1, o2, o3, o4, o5, o6, h012, h013, h014, h015, h023, h024,
    h025, h034, h035, h045, h123, h124, h125, h134, h135, h145, h234, h235, h245, h345⟩
  exact hex_mid6 g o1 o2 o3 o4 o5 o6 c1 c2 c3 c4 h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124
    h125 h134 h135 h145 h234 h235 h245 h345

theorem a5_hex (g : C) (hap : ∀ b c : Fin 17, 0 < b → b < c → g 0 b c = true) : A5 g → Hex g := by
  rintro ⟨z0, z1, z2, z3, z4, o1, o2, o3, o4, o5, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  exact hex_apex g hap o1 o2 o3 o4 o5 h012 h013 h014 h023 h024 h034 h123 h124 h134 h234

end HX
