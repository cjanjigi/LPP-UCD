module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width

@[expose] public section

open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- The random width W̃_L(t) in `width`, computed from h_t in `rec`. -/
noncomputable def widthAt {Ω : Type*} {D : ℕ+} {L : TorusSize}
    (η : ℕ × Sites D (.torus L) → Ω → ℝ) (h₀ : Ω → Sites D (.torus L) → ℝ) (t : ℕ) :
    Ω → ℝ :=
  fun ω => width (D := D) (L := L) (height (D := D) (S := .torus L) η h₀ t ω)

end VarianceBound.GrowthRoughness
