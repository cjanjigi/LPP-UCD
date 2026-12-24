module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSq
import VarianceBound.GrowthRoughness.Proofs.Stationary.DeterministicWidthSqIdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The deterministic-start squared widths in `wt` and `thm:stat(b)` have the same law
on every admissible realization and on the product noise space. -/
theorem deterministicWidthSq_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ+} {L : TorusSize} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {hf : LogConcaveDensity f} {η : ℕ × Sites D (.torus L) → Ω → ℝ}
    (hη : IIDNoise (D := D) (S := .torus L) P f hf η) (g : Sites D (.torus L) → ℝ) (t : ℕ) :
    IdentDistrib (fun ω => (widthAt (D := D) (L := L) η (fun _ => g) t ω) ^ 2)
      (deterministicWidthSq (D := D) (L := L) g t) P (noiseLaw D (.torus L) f hf).val :=
by exact VarianceBound.GrowthRoughness.deterministicWidthSq_identDistrib_provider hη g t

end VarianceBound.GrowthRoughness
