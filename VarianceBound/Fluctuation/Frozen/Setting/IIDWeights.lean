module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The i.i.d. field ω of `sec:setting` with common Lebesgue density f as in `thm:lc`. -/
def IIDWeights {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (f : (_x : ℝ) → ℝ) (_hf : LogConcaveDensity f) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) : Prop :=
  iIndepFun ω P ∧ ∀ x, MeasurePreserving (ω x) P (volume.withDensity (ENNReal.ofReal ∘ f))

end VarianceBound.Fluctuation
