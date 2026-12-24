module

public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthSq
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- The spatial width W̃_L of a torus profile in `width`. -/
noncomputable def width {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) : ℝ :=
  Real.sqrt (widthSq (D := D) (L := L) h)

end VarianceBound.GrowthRoughness
