module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
import VarianceBound.GrowthRoughness.Proof.StationaryLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- In `thm:stat(a)`, μ_L is the unique invariant probability law and attracts the
time-t profile law from every initial law in total variation. -/
theorem stationary_law (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    (∃! μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ) ∧
    (∀ μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ →
      ∀ ν : ProbabilityMeasure (CenteredProfile D L),
        Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)) :=
by exact VarianceBound.GrowthRoughness.stationary_law_provider D L f hf

end VarianceBound.GrowthRoughness
