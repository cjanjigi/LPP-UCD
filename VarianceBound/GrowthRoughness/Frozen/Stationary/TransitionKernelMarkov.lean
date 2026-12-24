module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel
import VarianceBound.GrowthRoughness.Proofs.Stationary.TransitionKernelMarkov

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The kernel P in `thm:stat(a)` gives a probability law at every initial profile. -/
theorem transitionKernel_markov (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    IsMarkovKernel (transitionKernel D L f hf) :=
by exact VarianceBound.GrowthRoughness.transitionKernel_markov_provider D L f hf

end VarianceBound.GrowthRoughness
