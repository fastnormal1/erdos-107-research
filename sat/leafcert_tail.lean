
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
