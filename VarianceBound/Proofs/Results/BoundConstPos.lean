module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.Level
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
public import VarianceBound.Proofs.Results.DensityCapPos

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- The density-bound constant C_d of `thm:lc` is positive on the standing weight
model, so the denominator in `lc-var` is nonzero. -/
theorem bound_const_pos_provider (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) : 0 < C := by
  -- At length one a finite zero reward gives a probability density with positive cap.
  let b : Reward d 1 := fun _ => (0 : ℝ)
  let i : Fin d := ⟨0, by omega⟩
  have hb : ∃ z, b z ≠ ⊥ :=
    ⟨⟨Pi.single i 1, by simp [level, Pi.single_apply]⟩, WithBot.coe_ne_bot⟩
  have h := density_cap_pos_provider (hC Ω P f ω hf hω 1 le_rfl b hb)
  by_contra! hzero
  have hCzero : C = 0 := le_antisymm hzero bot_le
  simp [hCzero] at h

end VarianceBound.Fluctuation
