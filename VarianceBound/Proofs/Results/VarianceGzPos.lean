module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.Gz
public import VarianceBound.Fluctuation.Frozen.Setting.PointReward
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Proofs.Setting.FPointRewardEqGz
public import VarianceBound.Proofs.Results.GzMeasurableMemLp

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

private theorem variance_pos_of_density {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : Ω → ℝ} {cap : ℝ≥0∞} (hX : HasDensityBound P X cap)
    (hL2 : MemLp X 2 P) : 0 < variance X P := by
  -- Zero variance would give an atom of mass one at the mean.
  by_contra! h
  have hmean := ae_eq_integral_of_variance_eq_zero hL2 (le_antisymm h (variance_nonneg _ _))
  have hnull : Measure.map X P {∫ x, X x ∂P} = 0 :=
    hX.2.1.absolutelyContinuous (measure_singleton _)
  rw [Measure.map_apply hX.1 (measurableSet_singleton _)] at hnull
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull, hmean] with _ hx he
    exact hx he
  exact IsProbabilityMeasure.ne_zero P (by simpa using hfalse)

/-- At positive levels the density bound of `thm:lc` gives positive variance
of G_z, as required for the logarithm in `cor:lcvar`. -/
theorem variance_Gz_pos_provider (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] {P : Measure Ω} [_hP : IsProbabilityMeasure P]
    {f : (_x : ℝ) → ℝ} {hf : LogConcaveDensity f} {ω : (_x : Vertex d) → (_a : Ω) → ℝ}
    (hω : IIDWeights P f hf ω) {n : ℕ} (hn : 1 ≤ n) (z : LevelVertex d n) :
    0 < variance (Gz ω z.val) P := by
  -- Use the given density bound for the single-endpoint reward.
  classical
  have hz : ∃ v, pointReward z v ≠ ⊥ := ⟨z, by simp [pointReward]⟩
  have h := hC Ω P f ω hf hω n hn (pointReward z) hz
  rw [F_pointReward_eq_Gz_provider ω z] at h
  exact variance_pos_of_density h (Gz_measurable_memLp_provider hω z).2

end VarianceBound.Fluctuation
