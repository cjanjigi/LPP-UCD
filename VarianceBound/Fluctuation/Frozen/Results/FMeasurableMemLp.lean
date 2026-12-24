module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Setting.F
import VarianceBound.Proofs.Results.FMeasurableMemLp

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- For the common law in `thm:lc`, the passage time F of `F-reward` is measurable
and square-integrable, as required to use ordinary variance in `cor:lcvar`. -/
theorem F_measurable_memLp {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    Measurable (F ω b hb) ∧ MemLp (F ω b hb) 2 P :=
by exact VarianceBound.Fluctuation.F_measurable_memLp_provider hω b hb

end VarianceBound.Fluctuation
