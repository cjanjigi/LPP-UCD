module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import VarianceBound.Proofs.Results.BoundConstPos

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- The density-bound constant C_d of `thm:lc` is positive on the standing weight
model, so the denominator in `lc-var` is nonzero. -/
theorem bound_const_pos (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) : 0 < C :=
by exact VarianceBound.Fluctuation.bound_const_pos_provider c hd hC hω

end VarianceBound.Fluctuation
