module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSq

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The finite expectation of W̃_L(t)² in `wt` and `thm:stat(b)` under the
time-site noise law with deterministic initial profile g. -/
noncomputable def expectedWidthSq {D : ℕ+} {L : TorusSize}
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D (.torus L) → ℝ) (t : ℕ)
    (_hfin : Integrable (deterministicWidthSq (D := D) (L := L) g t)
      (noiseLaw D (.torus L) f hf).val) : ℝ :=
  ∫ z, deterministicWidthSq (D := D) (L := L) g t z ∂(noiseLaw D (.torus L) f hf).val

end VarianceBound.GrowthRoughness
