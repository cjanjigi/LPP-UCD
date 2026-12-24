module

public import VarianceBound.Common.Basic
public import VarianceBound.Fluctuation.Frozen.Results.LogVarianceRatio
public import VarianceBound.Fluctuation.Frozen.Results.MaxBallMass
public import VarianceBound.Fluctuation.Frozen.Results.VarianceLowerBound
public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Fluctuation.Frozen.Setting.Gz
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Proofs.Results.GzMeasurableMemLp

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- thm:lc. The density bound restricted to normalized
open-support densities, with the same quantifier order as DensityBound. -/
def NormalizedBound (c : ℝ) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (ω : Vertex d → Ω → ℝ) (hf : Normalized f),
    IIDWeights P f hf.1.1 ω →
    ∀ (n : ℕ), 1 ≤ n → ∀ (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      HasDensityBound P (F ω b hb)
        ((C : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (-decayExponent c d hd)))

/-- cor:lcvar. The finite-length variance and
interval-mass conclusions. The ball-mass expression takes the
measurability proof supplied by Gz_measurable_memLp_provider. -/
def LcvarFinite (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {ω : Vertex d → Ω → ℝ} {hf : LogConcaveDensity f}
    (hω : IIDWeights P f hf ω) (hCpos : 0 < C)
    (hMpos : 0 < densityNorm (ENNReal.ofReal ∘ f))
    (hMfinite : densityNorm (ENNReal.ofReal ∘ f) < ⊤) : Prop :=
  let α := decayExponent c d hd
  let M := densityNorm (ENNReal.ofReal ∘ f)
  (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n),
    MemLp (Gz ω z.val) 2 P ∧
      varianceLowerBound C M α n hn hCpos hMpos hMfinite ≤ variance (Gz ω z.val) P) ∧
  (∀ (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
    MemLp (F ω b hb) 2 P ∧
      varianceLowerBound C M α n hn hCpos hMpos hMfinite ≤ variance (F ω b hb) P) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ (z : LevelVertex d n) (s : ℝ), 0 < s →
    maxBallMass P (Gz ω z.val) (Gz_measurable_memLp_provider hω z).1 s ≤
      2 * (C : ℝ≥0∞) * M * ENNReal.ofReal (s * (n : ℝ) ^ (-α)))

/-- cor:lcvar. The two asymptotic
conclusions, retaining the square-integrability and positivity witnesses for
the logarithmic ratio and the measurability arguments. -/
def LcvarLimits (c : ℝ) {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {ω : Vertex d → Ω → ℝ} {hf : LogConcaveDensity f}
    (hω : IIDWeights P f hf ω) : Prop :=
  let α := decayExponent c d hd
  (∀ z : (n : ℕ) → LevelVertex d n,
    ∃ (hL2 : ∀ n, MemLp (Gz ω (z (n + 2)).val) 2 P)
      (hpos : ∀ n, 0 < variance (Gz ω (z (n + 2)).val) P),
      ((2 * α : ℝ) : EReal) ≤
        liminf (fun n : ℕ =>
          (logVarianceRatio P (Gz ω (z (n + 2)).val)
            (Gz_measurable_memLp_provider hω (z (n + 2))).1 (n + 2)
            (Nat.le_add_left 2 n) (hL2 n) (hpos n) : EReal)) atTop) ∧
  (∀ (z : (n : ℕ) → LevelVertex d n) (s : ℕ → ℝ),
    Asymptotics.IsLittleO atTop s (fun n : ℕ => (n : ℝ) ^ α) →
    Tendsto (fun n => maxBallMass P (Gz ω (z n).val)
      (Gz_measurable_memLp_provider hω (z n)).1 (s n)) atTop (𝓝 0))

end VarianceBound.Fluctuation
