module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The one-site probability law f(x) dx of η in `sec:results`. Its underlying measure
equals `VarianceBound.μf` in `VarianceBound.Common.Basic`, which is outside the imports of this file. -/
noncomputable def noiseMarginal (f : ℝ → ℝ) (hf : LogConcaveDensity f) : ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (ENNReal.ofReal ∘ f), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (f x)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (ae_of_all _ hf.2.1), hf.2.2.2.1]
    norm_num⟩⟩

end VarianceBound.GrowthRoughness
