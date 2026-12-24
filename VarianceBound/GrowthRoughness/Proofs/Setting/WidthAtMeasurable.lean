module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.GrowthRoughness.Frozen.Setting.MeanHeight
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthSq
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.GrowthRoughness.Proofs.Setting.HeightMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The random width W̃_L(t) from `width` and `rec` is measurable under the standing
measurability assumptions on noise and initial profiles. -/
theorem widthAt_measurable_provider {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {L : TorusSize}
    {η : ℕ × Sites D (.torus L) → Ω → ℝ} (hη : ∀ i, Measurable (η i))
    {h₀ : Ω → Sites D (.torus L) → ℝ} (hh₀ : Measurable h₀) (t : ℕ) :
    Measurable (widthAt (D := D) (L := L) η h₀ t) := by
  let _ : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  -- The spatial mean and variance are finite sums of measurable coordinates.
  have hcoord (x : Sites D (.torus L)) :
      Measurable (fun ω => height (D := D) (S := .torus L) η h₀ t ω x) :=
    (measurable_pi_apply x).comp (height_measurable_provider (D := D) (S := .torus L) hη hh₀ t)
  have hmean : Measurable (fun ω =>
      meanHeight (D := D) (L := L) (height (D := D) (S := .torus L) η h₀ t ω)) := by
    unfold meanHeight
    exact (Finset.measurable_sum _ (fun x _ => hcoord x)).div_const _
  unfold widthAt width widthSq
  exact Real.continuous_sqrt.measurable.comp
    ((Finset.measurable_sum _ (fun x _ => ((hcoord x).sub hmean).pow_const 2)).div_const _)

end VarianceBound.GrowthRoughness
