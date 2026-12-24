module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The predicate defining μ_L in `thm:stat(a)`: one-step invariance under P. -/
def IsStationary {D : ℕ+} {L : TorusSize} (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) : Prop :=
  lawAt f hf μ 1 = μ

end VarianceBound.GrowthRoughness
