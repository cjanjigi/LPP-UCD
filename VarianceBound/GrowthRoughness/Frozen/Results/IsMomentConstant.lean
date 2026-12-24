module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsMedian
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthLowerBound
public import VarianceBound.GrowthRoughness.Frozen.Setting.MeanWidth
public import VarianceBound.GrowthRoughness.Frozen.Setting.RmsWidth

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The uniform lower-bound property of c_D in `cor:moments`, with separate finiteness
premises for the mean and root mean square and an unconditional median bound. -/
def IsMomentConstant (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) : Prop :=
  ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (L : TorusSize) (hL : 32 ≤ L.val) (t : ℕ) (ht : 1 ≤ t)
    (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (η : ℕ × Sites D (.torus L) → Ω → ℝ) (hη : IIDNoise (D := D) (S := .torus L) P f hf η)
    (h₀ : Ω → Sites D (.torus L) → ℝ)
    (hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀),
    let W := widthAt (D := D) (L := L) η h₀ t
    let hmeas := widthAt_measurable (D := D) (L := L) (fun i => (hη.2 i).measurable) hh₀.1 t
    let b := widthLowerBound c hc D cD hcD f hf (min t L.val) (le_min ht (by omega))
    (∀ hW : Integrable W P, b ≤ meanWidth P W hW) ∧
    (∀ v : ℝ, IsMedian P W hmeas v → b ≤ v) ∧
    (∀ hW : MemLp W 2 P, b ≤ rmsWidth P W hW)

end VarianceBound.GrowthRoughness
