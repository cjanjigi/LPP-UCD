module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
import VarianceBound.GrowthRoughness.Proofs.Setting.HeightMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- The profile h_t in `rec` is measurable under the standing measurability assumptions
on the noise coordinates and initial profile. -/
theorem height_measurable {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    {η : ℕ × Sites D S → Ω → ℝ} (hη : ∀ i, Measurable (η i))
    {h₀ : Ω → Sites D S → ℝ} (hh₀ : Measurable h₀) (t : ℕ) :
    Measurable (height (D := D) (S := S) η h₀ t) :=
by exact VarianceBound.GrowthRoughness.height_measurable_provider hη hh₀ t

end VarianceBound.GrowthRoughness
