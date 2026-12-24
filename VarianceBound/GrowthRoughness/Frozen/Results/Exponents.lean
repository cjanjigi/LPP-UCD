module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.AD
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidthFamily
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LowerGrowthExponent
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LowerRoughnessExponent
import VarianceBound.GrowthRoughness.Proof.Exponents

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- Both extended-real lower exponents in `cor:exps` are bounded below by a_D > 0,
over t ≥ 2 and L ≥ 32. -/
theorem exponents (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (w : {t : ℕ // 2 ≤ t} → ℝ)
    (hw : IsGrowthWidthFamily D f hf w)
    (μ : (L : {L : TorusSize // 32 ≤ L.val}) → ProbabilityMeasure (CenteredProfile D L.val))
    (hμ : ∀ L, IsStationary f hf (μ L)) :
    ∃ (hwPos : ∀ t, 0 < w t)
      (hfin : ∀ L, Integrable (profileWidthSq (D := D) (L := L.val)) (μ L).val),
      let sat (L : {L : TorusSize // 32 ≤ L.val}) :=
        saturationWidth (D := D) (L := L.val) (f := f) (hf := hf) (μ L) (hμ L) (hfin L)
      ∃ hsPos : ∀ L, 0 < sat L,
        (aD c hc D : EReal) ≤ lowerGrowthExponent (D := D) (f := f) (hf := hf) w hw hwPos ∧
        (aD c hc D : EReal) ≤ lowerRoughnessExponent (D := D) (f := f) (hf := hf) μ hμ hfin hsPos ∧
        0 < aD c hc D :=
by exact VarianceBound.GrowthRoughness.exponents_provider c hc _hDensity D f hf w hw μ hμ

end VarianceBound.GrowthRoughness
