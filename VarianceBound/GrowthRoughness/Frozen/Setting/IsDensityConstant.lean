module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.DensityWindow
public import VarianceBound.GrowthRoughness.Frozen.Setting.Hm
public import VarianceBound.GrowthRoughness.Frozen.Setting.Kappa
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The uniform density property of C_D in `thm:density` for the oriented recursion. -/
def IsDensityConstant (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+) (C : ℝ≥0) : Prop :=
  ∃ hC : 1 ≤ C,
    ∀ (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
      (S : Substrate) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
      (η : ℕ × Sites D S → Ω → ℝ), IIDNoise (D := D) (S := S) P f hf η →
      ∀ (m : ℕ+), DensityWindow S m →
      ∀ (x : Sites D S) (g : Sites D S → ℝ),
        HasDensityBound P (Hm (D := D) (S := S) η m x g) (kappa c hc D C hC f hf m)

end VarianceBound.GrowthRoughness
