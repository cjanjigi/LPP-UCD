module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenteredUpdateMeasurable
import all VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The kernel P in `thm:stat(a)` gives a probability law at every initial profile. -/
theorem transitionKernel_markov_provider (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    IsMarkovKernel (transitionKernel D L f hf) := by
  unfold transitionKernel
  exact Kernel.IsMarkovKernel.map _ measurable_centeredUpdate

end VarianceBound.GrowthRoughness
