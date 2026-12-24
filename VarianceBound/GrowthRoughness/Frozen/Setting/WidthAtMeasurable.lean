module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.GrowthRoughness.Frozen.Setting.MeanHeight
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthSq
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
import VarianceBound.GrowthRoughness.Proofs.Setting.WidthAtMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The random width W̃_L(t) from `width` and `rec` is measurable under the standing
measurability assumptions on noise and initial profiles. -/
theorem widthAt_measurable {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {L : TorusSize}
    {η : ℕ × Sites D (.torus L) → Ω → ℝ} (hη : ∀ i, Measurable (η i))
    {h₀ : Ω → Sites D (.torus L) → ℝ} (hh₀ : Measurable h₀) (t : ℕ) :
    Measurable (widthAt (D := D) (L := L) η h₀ t) :=
by exact VarianceBound.GrowthRoughness.widthAt_measurable_provider hη hh₀ t

end VarianceBound.GrowthRoughness
