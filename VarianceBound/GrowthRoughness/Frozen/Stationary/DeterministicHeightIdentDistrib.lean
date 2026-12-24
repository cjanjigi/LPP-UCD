module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
import VarianceBound.GrowthRoughness.Proofs.Stationary.DeterministicHeightIdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The deterministic-start heights in `rec` have the same law for every realization
of the i.i.d. field, including the product realization used in `wt`. -/
theorem deterministicHeight_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ+} {S : Substrate} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {hf : LogConcaveDensity f} {η : ℕ × Sites D S → Ω → ℝ}
    (hη : IIDNoise (D := D) (S := S) P f hf η) (g : Sites D S → ℝ) (t : ℕ) :
    IdentDistrib (height (D := D) (S := S) η (fun _ => g) t)
      (deterministicHeight (D := D) (S := S) g t) P (noiseLaw D S f hf).val :=
by exact VarianceBound.GrowthRoughness.deterministicHeight_identDistrib_provider hη g t

end VarianceBound.GrowthRoughness
