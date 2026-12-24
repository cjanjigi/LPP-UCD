module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The predicate defining the nonnegative root w(t) of the large-torus limit in `wt`.
The real expectations require finite squared widths on each torus. -/
def IsGrowthWidth (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (_ht : 1 ≤ t) (w : ℝ) : Prop :=
  0 ≤ w ∧
    ∃ hfin : ∀ L : TorusSize,
        Integrable (deterministicWidthSq (D := D) (L := L) 0 t) (noiseLaw D (.torus L) f hf).val,
      Tendsto (fun L : TorusSize => expectedWidthSq (D := D) (L := L) f hf 0 t (hfin L))
        atTop (𝓝 (w ^ 2))

end VarianceBound.GrowthRoughness
