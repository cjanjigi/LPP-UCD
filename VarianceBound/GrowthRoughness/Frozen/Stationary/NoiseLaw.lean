module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The joint law of the entire time-site noise field η in `sec:results`. -/
noncomputable def noiseLaw (D : ℕ+) (S : Substrate) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    ProbabilityMeasure (ℕ × Sites D S → ℝ) :=
  ⟨Measure.infinitePi (fun _ => (noiseMarginal f hf : Measure ℝ)), inferInstance⟩

end VarianceBound.GrowthRoughness
