module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm
public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- The property of c and C_d in `thm:lc`, uniformly over the weight space, law, path
length and reward. The nonnegative real C represents a finite density-bound constant. -/
def DensityBound (c : ℝ) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0) : Prop :=
  let cap (f : (_x : ℝ) → ℝ) (n : ℕ) (_hn : 1 ≤ n) :=
    (C : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
      ENNReal.ofReal ((n : ℝ) ^ (-decayExponent c d hd))
  ∀ (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f) (_hω : IIDWeights P f hf ω),
    ∀ (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      HasDensityBound P (F ω b hb) (cap f n hn)

end VarianceBound.Fluctuation
