module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
import VarianceBound.Proofs.Results.DensityCapPos

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The finite density cap κ of `lm:dens-var` is positive, since the density has mass one. -/
theorem density_cap_pos {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : (_a : Ω) → ℝ} {cap : ℝ≥0∞} (h : HasDensityBound P X cap) :
    0 < cap :=
by exact VarianceBound.Fluctuation.density_cap_pos_provider h

end VarianceBound.Fluctuation
