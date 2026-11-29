/-
Core (no Mathlib) definitions for the 17-point leaf.
CNF point i (0 ≤ i < 16) is the Fin 17 point i + 1; point 0 is the apex.
`M6 g`: six points whose every triple is oriented like its middle point (cup/cap hexagon).
`A5 g`: five points with all triples `true` (with the apex they form a hexagon).
-/
namespace HX

abbrev C := Fin 17 → Fin 17 → Fin 17 → Bool

def packet (o : C) : Prop := ∀ a b c d : Fin 17, a < b → b < c → c < d →
    (o a b c = o a b d ∧ o a b d = o a c d) ∨
    (o a b c = o a b d ∧ o a c d = o b c d) ∨
    (o a b d = o a c d ∧ o a c d = o b c d)

def pt (i : Nat) : Fin 17 := ⟨i % 16 + 1, by omega⟩

theorem pt_val {i : Nat} (h : i < 16) : (pt i).val = i + 1 := by
  simp [pt, Nat.mod_eq_of_lt h]

def o (g : C) (i j k : Nat) : Bool := g (pt i) (pt j) (pt k)

theorem packet_pts (g : C) (hp : packet g) {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < 16) :
    (o g a b c = o g a b d ∧ o g a b d = o g a c d) ∨
    (o g a b c = o g a b d ∧ o g a c d = o g b c d) ∨
    (o g a b d = o g a c d ∧ o g a c d = o g b c d) :=
  hp _ _ _ _ (by rw [Fin.lt_def, pt_val (by omega), pt_val (by omega)]; omega)
    (by rw [Fin.lt_def, pt_val (by omega), pt_val (by omega)]; omega)
    (by rw [Fin.lt_def, pt_val (by omega), pt_val h4]; omega)

def M6 (g : C) : Prop := ∃ y0 y1 y2 y3 y4 y5 : Nat, ∃ c1 c2 c3 c4 : Bool,
  y0 < y1 ∧ y1 < y2 ∧ y2 < y3 ∧ y3 < y4 ∧ y4 < y5 ∧ y5 < 16 ∧
  o g y0 y1 y2 = c1 ∧ o g y0 y1 y3 = c1 ∧ o g y0 y1 y4 = c1 ∧ o g y0 y1 y5 = c1 ∧
  o g y0 y2 y3 = c2 ∧ o g y0 y2 y4 = c2 ∧ o g y0 y2 y5 = c2 ∧ o g y0 y3 y4 = c3 ∧
  o g y0 y3 y5 = c3 ∧ o g y0 y4 y5 = c4 ∧ o g y1 y2 y3 = c2 ∧ o g y1 y2 y4 = c2 ∧
  o g y1 y2 y5 = c2 ∧ o g y1 y3 y4 = c3 ∧ o g y1 y3 y5 = c3 ∧ o g y1 y4 y5 = c4 ∧
  o g y2 y3 y4 = c3 ∧ o g y2 y3 y5 = c3 ∧ o g y2 y4 y5 = c4 ∧ o g y3 y4 y5 = c4

def A5 (g : C) : Prop := ∃ z0 z1 z2 z3 z4 : Nat,
  z0 < z1 ∧ z1 < z2 ∧ z2 < z3 ∧ z3 < z4 ∧ z4 < 16 ∧
  o g z0 z1 z2 = true ∧ o g z0 z1 z3 = true ∧ o g z0 z1 z4 = true ∧ o g z0 z2 z3 = true ∧
  o g z0 z2 z4 = true ∧ o g z0 z3 z4 = true ∧ o g z1 z2 z3 = true ∧ o g z1 z2 z4 = true ∧
  o g z1 z3 z4 = true ∧ o g z2 z3 z4 = true

/-- signotope transitivity: equal outer triples force the two inner ones -/
theorem tr (g : C) (hp : packet g) {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < 16) {v : Bool} (e1 : o g a b c = v) (e2 : o g b c d = v) :
    o g a b d = v ∧ o g a c d = v := by
  have pk := packet_pts g hp h1 h2 h3 h4
  rw [e1, e2] at pk
  revert pk
  generalize o g a b d = X
  generalize o g a c d = Y
  cases v <;> cases X <;> cases Y <;> decide

theorem ne_of_o {g : C} {p a b q : Nat} (ha : o g p a q = false) (hb : o g p b q = true) : a ≠ b := by
  intro h; subst h; rw [ha] at hb; exact Bool.noConfusion hb

end HX
