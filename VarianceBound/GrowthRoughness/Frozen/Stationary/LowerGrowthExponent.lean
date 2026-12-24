module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidthFamily
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LogWidthRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The lower growth exponent β̲ in `exps`, on t ≥ 2. -/
noncomputable def lowerGrowthExponent {D : ℕ+} {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    (w : {t : ℕ // 2 ≤ t} → ℝ)
    (_hw : IsGrowthWidthFamily D f hf w)
    (hwPos : ∀ t, 0 < w t) : EReal :=
  liminf (fun t : {t : ℕ // 2 ≤ t} => logWidthRatio t.val t.property (w t) (hwPos t)) atTop

end VarianceBound.GrowthRoughness
