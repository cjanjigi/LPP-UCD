module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import VarianceBound.GrowthRoughness.Proofs.Stationary.LawAtEqMap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The law νPᵗ in `thm:stat(a)` is the law of h_t modulo constants from `rec`
on every realization with an independent initial profile. -/
theorem lawAt_eq_map {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {L : TorusSize}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    {η : ℕ × Sites D (.torus L) → Ω → ℝ} (hη : IIDNoise (D := D) (S := .torus L) P f hf η)
    {h₀ : Ω → Sites D (.torus L) → ℝ}
    (hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀) (t : ℕ) :
    (lawAt f hf (P.toProbabilityMeasure.map (centerProfile (D := D) (L := L) ∘ h₀)) t).val =
      P.map (centerProfile (D := D) (L := L) ∘ height (D := D) (S := .torus L) η h₀ t) :=
by exact VarianceBound.GrowthRoughness.lawAt_eq_map_provider hη hh₀ t

end VarianceBound.GrowthRoughness
