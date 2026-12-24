module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The growth-width family w(t) appearing in `exps` consists of the widths in `wt`
at times t ≥ 2. -/
def IsGrowthWidthFamily (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (w : {t : ℕ // 2 ≤ t} → ℝ) : Prop :=
  ∀ t, IsGrowthWidth D f hf t.val (by have := t.property; omega) (w t)

end VarianceBound.GrowthRoughness
