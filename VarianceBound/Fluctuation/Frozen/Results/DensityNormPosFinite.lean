module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm
import VarianceBound.Proofs.Results.DensityNormPosFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The Lebesgue essential supremum of the log-concave probability density
in `thm:lc` and `lc-var` is strictly positive and finite. -/
theorem density_norm_pos_finite {f : (_x : ℝ) → ℝ} (hf : LogConcaveDensity f) :
    0 < densityNorm (ENNReal.ofReal ∘ f) ∧ densityNorm (ENNReal.ofReal ∘ f) < ⊤ :=
by exact VarianceBound.Fluctuation.density_norm_pos_finite_provider hf

end VarianceBound.Fluctuation
