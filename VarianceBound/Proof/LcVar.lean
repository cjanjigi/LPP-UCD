module

public import VarianceBound.Fluctuation.Frozen.Results.BoundConstPos
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.Fluctuation.Frozen.Results.FMeasurableMemLp
public import VarianceBound.Fluctuation.Frozen.Results.GzMeasurableMemLp
public import VarianceBound.Fluctuation.Frozen.Results.VarianceGzPos
public import VarianceBound.Common.Final
import VarianceBound.Proof.VarianceBounds
import VarianceBound.Proof.VarianceLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

set_option linter.unusedVariables false in
/-- Combine the finite bounds of `cor:lcvar` from `lcvar_finite` with
its two limits from `lcvar_limits`, using the moment guards. -/
theorem lcvar_provider_of_deps
    (h_lcvar_limits : ∀ (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
      (hC : DensityBound.{u} c d hd C)
      {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
      (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f)
      (hω : IIDWeights P f hf ω),
    LcvarLimits c hd hω)
    (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f) (hω : IIDWeights P f hf ω) :
    let α := decayExponent c d hd
    let M := densityNorm (ENNReal.ofReal ∘ f)
    let hM := density_norm_pos_finite hf
    let lowerBound (n : ℕ) (hn : 1 ≤ n) :=
      varianceLowerBound C M α n hn (bound_const_pos c hd hC hω) hM.1 hM.2
    let intervalCap (n : ℕ) (_hn : 1 ≤ n) (s : ℝ) :=
      2 * (C : ℝ≥0∞) * M * ENNReal.ofReal (s * (n : ℝ) ^ (-α))
    let passageVariance (X : (_a : Ω) → ℝ) (_hL2 : MemLp X 2 P) := variance X P
    let measurableGz {n : ℕ} (z : LevelVertex d n) : Measurable (Gz ω z.val) :=
      (Gz_measurable_memLp hω z).1
    (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n),
      lowerBound n hn ≤ passageVariance (Gz ω z.val) (Gz_measurable_memLp hω z).2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      lowerBound n hn ≤ passageVariance (F ω b hb) (F_measurable_memLp hω b hb).2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n) (s : ℝ) (_hs : 0 < s),
      maxBallMass P (Gz ω z.val) (measurableGz z) s ≤ intervalCap n hn s) ∧
    (∀ z : (n : ℕ) → LevelVertex d n,
      ((2 * α : ℝ) : EReal) ≤
        liminf (fun n : ℕ =>
          (logVarianceRatio P (Gz ω (z (n + 2)).val) (measurableGz (z (n + 2))) (n + 2)
            (Nat.le_add_left 2 n) (Gz_measurable_memLp hω (z (n + 2))).2
            (variance_Gz_pos c hd hC hω ((Nat.le_succ 1).trans (Nat.le_add_left 2 n))
              (z (n + 2))) : EReal)) atTop) ∧
    (∀ (z : (n : ℕ) → LevelVertex d n) (s : (_n : ℕ) → ℝ),
      ∀ _hs : Asymptotics.IsLittleO atTop s (fun n : ℕ => (n : ℝ) ^ α),
        Tendsto (fun n => maxBallMass P (Gz ω (z n).val) (measurableGz (z n)) (s n))
          atTop (𝓝 0)) := by
  -- Use the supplied density cap to obtain the finite bounds of cor:lcvar.
  have hFinite := lcvar_finite c hc d hd C hC P f ω hf hω
  obtain ⟨hCpos, hMpos, hMfinite, hGz, hF, hBall⟩ := hFinite
  -- Apply both asymptotic conclusions with the same density cap.
  have hLimits := h_lcvar_limits c hc d hd C hC P f ω hf hω
  obtain ⟨hLog, hSmall⟩ := hLimits
  -- Proof irrelevance identifies the moment and positivity witnesses.
  refine ⟨fun n hn z => (hGz n hn z).2, fun n hn b hb => (hF n hn b hb).2,
    hBall, ?_, hSmall⟩
  intro z
  obtain ⟨hL2, hPos, hRatio⟩ := hLog z
  exact hRatio

/-- The two variance bounds, the uniform interval-mass bound, and the two asymptotic
conclusions of `cor:lcvar`, with the constants from `thm:lc`. Square integrability follows from the common
log-concave law. -/
theorem lcvar_provider (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f) (hω : IIDWeights P f hf ω) :
    let α := decayExponent c d hd
    let M := densityNorm (ENNReal.ofReal ∘ f)
    let hM := density_norm_pos_finite hf
    let lowerBound (n : ℕ) (hn : 1 ≤ n) :=
      varianceLowerBound C M α n hn (bound_const_pos c hd hC hω) hM.1 hM.2
    let intervalCap (n : ℕ) (_hn : 1 ≤ n) (s : ℝ) :=
      2 * (C : ℝ≥0∞) * M * ENNReal.ofReal (s * (n : ℝ) ^ (-α))
    let passageVariance (X : (_a : Ω) → ℝ) (_hL2 : MemLp X 2 P) := variance X P
    let measurableGz {n : ℕ} (z : LevelVertex d n) : Measurable (Gz ω z.val) :=
      (Gz_measurable_memLp hω z).1
    (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n),
      lowerBound n hn ≤ passageVariance (Gz ω z.val) (Gz_measurable_memLp hω z).2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥),
      lowerBound n hn ≤ passageVariance (F ω b hb) (F_measurable_memLp hω b hb).2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n) (s : ℝ) (_hs : 0 < s),
      maxBallMass P (Gz ω z.val) (measurableGz z) s ≤ intervalCap n hn s) ∧
    (∀ z : (n : ℕ) → LevelVertex d n,
      ((2 * α : ℝ) : EReal) ≤
        liminf (fun n : ℕ =>
          (logVarianceRatio P (Gz ω (z (n + 2)).val) (measurableGz (z (n + 2))) (n + 2)
            (Nat.le_add_left 2 n) (Gz_measurable_memLp hω (z (n + 2))).2
            (variance_Gz_pos c hd hC hω ((Nat.le_succ 1).trans (Nat.le_add_left 2 n))
              (z (n + 2))) : EReal)) atTop) ∧
    (∀ (z : (n : ℕ) → LevelVertex d n) (s : (_n : ℕ) → ℝ),
      ∀ _hs : Asymptotics.IsLittleO atTop s (fun n : ℕ => (n : ℝ) ^ α),
        Tendsto (fun n => maxBallMass P (Gz ω (z n).val) (measurableGz (z n)) (s n))
          atTop (𝓝 0)) :=
  lcvar_provider_of_deps lcvar_limits c hc d hd C hC P f ω hf hω

end VarianceBound.Fluctuation
