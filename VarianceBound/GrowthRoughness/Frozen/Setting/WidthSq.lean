module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.MeanHeight

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The squared width W̃_L² of a torus profile in `width`. -/
noncomputable def widthSq {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) : ℝ :=
  letI : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  (∑ x, (h x - meanHeight (D := D) (L := L) h)^2) / (L.val : ℝ) ^ (D : ℕ)

end VarianceBound.GrowthRoughness
