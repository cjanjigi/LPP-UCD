module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
import VarianceBound.GrowthRoughness.Proof.StationaryWidth

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The saturation moment under μ_L is finite and is the limit of the expected squared
width from each deterministic initial profile, as in `thm:stat(b)`. -/
theorem stationary_width (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      ∀ g : Sites D (.torus L) → ℝ,
        ∃ hfin_t : ∀ t : ℕ, Integrable (deterministicWidthSq (D := D) (L := L) g t)
            (noiseLaw D (.torus L) f hf).val,
          Tendsto (fun t => expectedWidthSq (D := D) (L := L) f hf g t (hfin_t t))
            atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)) :=
by exact VarianceBound.GrowthRoughness.stationary_width_provider D L f hf μ hμ

end VarianceBound.GrowthRoughness
