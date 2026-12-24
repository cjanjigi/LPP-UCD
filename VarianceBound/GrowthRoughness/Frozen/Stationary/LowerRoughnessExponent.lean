module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LogWidthRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The lower roughness exponent α̲ in `exps`, on L ≥ 32. -/
noncomputable def lowerRoughnessExponent {D : ℕ+} {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    (μ : (L : {L : TorusSize // 32 ≤ L.val}) → ProbabilityMeasure (CenteredProfile D L.val))
    (hμ : ∀ L, IsStationary f hf (μ L))
    (hfin : ∀ L, Integrable (profileWidthSq (D := D) (L := L.val)) (μ L).val)
    (hsPos : ∀ L, 0 < saturationWidth (μ L) (hμ L) (hfin L)) : EReal :=
  liminf (fun L : {L : TorusSize // 32 ≤ L.val} =>
    logWidthRatio L.val.val (by have := L.property; omega)
      (saturationWidth (μ L) (hμ L) (hfin L)) (hsPos L)) atTop

end VarianceBound.GrowthRoughness
