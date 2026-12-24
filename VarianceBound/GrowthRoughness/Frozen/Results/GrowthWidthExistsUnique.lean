module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth
import VarianceBound.GrowthRoughness.Proof.GrowthWidthExistsUnique

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- For fixed positive t, `wt` defines w(t) as the unique nonnegative square root of
the limiting expected squared width from flat initial profiles. -/
theorem growth_width_exists_unique (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃! w : ℝ, IsGrowthWidth D f hf t ht w :=
by exact VarianceBound.GrowthRoughness.growth_width_exists_unique_provider D f hf t ht

end VarianceBound.GrowthRoughness
