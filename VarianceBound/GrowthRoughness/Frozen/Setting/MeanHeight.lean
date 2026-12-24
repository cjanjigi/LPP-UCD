module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The spatial average h̄ on Λ_L in `width`. -/
noncomputable def meanHeight {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) : ℝ :=
  letI : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  (∑ x, h x) / (L.val : ℝ) ^ (D : ℕ)

end VarianceBound.GrowthRoughness
