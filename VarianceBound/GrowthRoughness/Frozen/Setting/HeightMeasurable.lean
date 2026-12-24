module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
import VarianceBound.GrowthRoughness.Proofs.Setting.HeightMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The profile h_t in `rec` is measurable under the standing measurability assumptions
on the noise coordinates and initial profile. -/
theorem height_measurable {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    {η : ℕ × Sites D S → Ω → ℝ} (hη : ∀ i, Measurable (η i))
    {h₀ : Ω → Sites D S → ℝ} (hh₀ : Measurable h₀) (t : ℕ) :
    Measurable (height (D := D) (S := S) η h₀ t) :=
by exact VarianceBound.GrowthRoughness.height_measurable_provider hη hh₀ t

end VarianceBound.GrowthRoughness
