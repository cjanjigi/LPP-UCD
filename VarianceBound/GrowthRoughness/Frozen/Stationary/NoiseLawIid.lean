module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
import VarianceBound.GrowthRoughness.Proofs.Stationary.NoiseLawIid

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- Coordinate noise under the product law has exactly the i.i.d. density specified in
`sec:results`. -/
theorem noiseLaw_iid (D : ℕ+) (S : Substrate) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    IIDNoise (D := D) (S := S) (noiseLaw D S f hf : Measure (ℕ × Sites D S → ℝ))
      f hf (fun i z => z i) :=
by exact VarianceBound.GrowthRoughness.noiseLaw_iid_provider D S f hf

end VarianceBound.GrowthRoughness
