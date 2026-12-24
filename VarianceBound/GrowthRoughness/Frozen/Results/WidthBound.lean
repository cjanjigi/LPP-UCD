module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthProbabilityBound
import VarianceBound.GrowthRoughness.Proof.WidthBound

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The small-width bound `thm:width` for A₊, uniformly over independent initial profiles. -/
theorem width_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (Cdk : ℝ≥0) (hCdk : 0 < Cdk),
      ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f)
        (L : TorusSize) (_hL : 16 * k ≤ L.val) (t : ℕ) (ht : 1 ≤ t)
        (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
        (η : ℕ × Sites D (.torus L) → Ω → ℝ) (_hη : IIDNoise (D := D) (S := .torus L) P f hf η)
        (h₀ : Ω → Sites D (.torus L) → ℝ)
        (_hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀),
        let W := widthAt (D := D) (L := L) η h₀ t
        ∀ (u : ℝ) (hu : 0 < u),
          P {ω | W ω ≤ u} ≤
            widthProbabilityBound c hc D k hk Cdk hCdk f hf (min t L.val)
              (le_min ht (by omega)) u hu :=
by exact VarianceBound.GrowthRoughness.width_bound_provider c hc _hDensity D k hk

end VarianceBound.GrowthRoughness
