module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.Gz
public import VarianceBound.Proofs.Setting.FPointRewardEqGz
public import VarianceBound.Proofs.Results.FMeasurableMemLp

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The point-to-point time G_z of `G` has the same measurability and square-integrability
properties for `cor:lcvar` as its single-endpoint reward representation. -/
theorem Gz_measurable_memLp_provider {Ω : Type*} [_mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) (z : LevelVertex d n) :
    Measurable (Gz ω z.val) ∧ MemLp (Gz ω z.val) 2 P := by
  rw [← F_pointReward_eq_Gz_provider ω z]
  exact F_measurable_memLp_provider hω _ _

end VarianceBound.Fluctuation
