module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernelMarkov

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The law νPᵗ of the profile chain at time t in `thm:stat(a)`, from initial law ν. -/
noncomputable def lawAt {D : ℕ+} {L : TorusSize} (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (ν : ProbabilityMeasure (CenteredProfile D L)) : ℕ → ProbabilityMeasure (CenteredProfile D L)
  | 0 => ν
  | t + 1 => by
    letI := transitionKernel_markov D L f hf
    let μ : Measure (CenteredProfile D L) := lawAt f hf ν t
    letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
      (lawAt f hf ν t : Measure (CenteredProfile D L)))
    exact ⟨μ.bind (transitionKernel D L f hf),
      isProbabilityMeasure_bind (transitionKernel D L f hf).measurable.aemeasurable
        (ae_of_all _ fun _ => inferInstance)⟩

end VarianceBound.GrowthRoughness
