module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.Gz
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import VarianceBound.Proofs.Results.VarianceGzPos

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- At positive levels the density bound of `thm:lc` gives positive variance
of G_z, as required for the logarithm in `cor:lcvar`. -/
theorem variance_Gz_pos (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) {n : ℕ} (hn : 1 ≤ n) (z : LevelVertex d n) :
    0 < variance (Gz ω z.val) P :=
by exact VarianceBound.Fluctuation.variance_Gz_pos_provider c hd hC hω hn z

end VarianceBound.Fluctuation
