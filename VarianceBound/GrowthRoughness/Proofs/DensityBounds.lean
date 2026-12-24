module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
import VarianceBound.Fluctuation.Frozen.Results.DensVar

/-! Interval and second-moment bounds for a law with a finite density cap. -/

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

/-- The interval and centered-square bounds of `lem:dens-var`, using the companion
`VarianceBound.Fluctuation.dens_var` with finite second moments. -/
theorem bounded_density_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (κ : ℝ≥0)
    (hX : HasDensityBound P X κ) :
    0 < κ ∧
    (∀ v u : ℝ, 0 < u →
      P {ω | abs (X ω - v) ≤ u} ≤ ENNReal.ofReal (2 * (κ : ℝ) * u)) ∧
    (∀ (_h₂ : MemLp X 2 P) (v : ℝ),
      1 / (12 * (κ : ℝ) ^ 2) ≤ ∫ ω, (X ω - v) ^ 2 ∂P) := by
  -- The density has mass one, so its cap is positive.
  have hκ : 0 < κ := ENNReal.coe_pos.mp (density_cap_pos hX)
  -- The companion interval bound uses the same closed event.
  obtain ⟨hBall, hInfimum, _⟩ := dens_var P X κ hX
  have hInterval (v u : ℝ) (hu : 0 < u) :
      P {ω | abs (X ω - v) ≤ u} ≤ ENNReal.ofReal (2 * (κ : ℝ) * u) :=
    hBall v u hu
  refine ⟨hκ, hInterval, ?_⟩
  intro h₂ v
  -- Specialize the companion moment bound to q = 2 with integrability.
  have hX₂ : MemLp X (ENNReal.ofReal (2 : ℝ)) P := by simpa using h₂
  have hIntegrable (a : ℝ) : Integrable (fun ω => |X ω - a| ^ (2 : ℝ)) P :=
    integrable_centered_power two_pos hX₂ a
  have hMomentInf := hInfimum 2 two_pos hX₂
  -- The nonnegative moments are bounded below, so the infimum bounds the moment at v.
  let M (a : ℝ) := centeredMoment P X hX.1 2 a two_pos (hIntegrable a)
  have hBdd : BddBelow (Set.range M) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg (X ω - a)) _
  have hAtCenter : momentInf P X hX.1 2 two_pos hX₂ ≤ M v := ciInf_le hBdd v
  have hMoment := hMomentInf.trans hAtCenter
  -- Evaluate the constant and identify the absolute second power with the square.
  have hConstant : (2 * (κ : ℝ)) ^ (-(2 : ℝ)) / (2 + 1) = 1 / (12 * (κ : ℝ) ^ 2) := by
    rw [Real.rpow_neg (mul_nonneg two_pos.le κ.coe_nonneg), Real.rpow_two, ← one_div, div_div]
    congr 1
    ring
  change (2 * (κ : ℝ)) ^ (-(2 : ℝ)) / (2 + 1) ≤ ∫ ω, |X ω - v| ^ (2 : ℝ) ∂P at hMoment
  simpa only [hConstant, Real.rpow_two, sq_abs] using hMoment

end VarianceBound.GrowthRoughness
