module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm
public import VarianceBound.Proofs.Results.DensityGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

private theorem density_norm_pos {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    0 < densityNorm (ENNReal.ofReal ∘ f) := by
  by_contra! h
  have hzero := ENNReal.essSup_eq_zero_iff.mp (le_antisymm h bot_le)
  have hzero' : f =ᵐ[volume] 0 := by
    filter_upwards [hzero] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hf.2.1 x)
  have hmass := hf.2.2.2.1
  rw [integral_congr_ae hzero'] at hmass
  simp at hmass

private theorem density_norm_finite {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    densityNorm (ENNReal.ofReal ∘ f) < ⊤ := by
  obtain ⟨B, _, hB⟩ := logConcave_bounded hf
  have hcap := essSup_le_of_ae_le (ENNReal.ofReal B)
    (ae_of_all volume fun x => ENNReal.ofReal_le_ofReal (hB x))
  exact hcap.trans_lt ENNReal.ofReal_lt_top

/-- The Lebesgue essential supremum of the log-concave probability density
in `thm:lc` and `lc-var` is strictly positive and finite. -/
theorem density_norm_pos_finite_provider {f : (_x : ℝ) → ℝ} (hf : LogConcaveDensity f) :
    0 < densityNorm (ENNReal.ofReal ∘ f) ∧ densityNorm (ENNReal.ofReal ∘ f) < ⊤ :=
  ⟨density_norm_pos hf, density_norm_finite hf⟩

end VarianceBound.Fluctuation
