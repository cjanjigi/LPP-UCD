module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthSq

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The spatial width W̃_L of a torus profile in `width`. -/
noncomputable def width {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) : ℝ :=
  Real.sqrt (widthSq (D := D) (L := L) h)

end VarianceBound.GrowthRoughness
