module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The finite density cap κ of `lm:dens-var` is positive, since the density has mass one. -/
theorem density_cap_pos_provider {Ω : Type*} [_mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [_hP : IsProbabilityMeasure P] {X : (_a : Ω) → ℝ} {cap : ℝ≥0∞} (h : HasDensityBound P X cap) :
    0 < cap := by
  obtain ⟨_, hpdf, hcap⟩ := h
  let := hpdf
  -- An essential bound of zero would give the law mass zero.
  by_contra! hzero
  have hzeroPdf : pdf X P volume =ᵐ[volume] 0 :=
    ENNReal.essSup_eq_zero_iff.mp (le_antisymm (hcap.trans hzero) bot_le)
  have hmass : (∫⁻ x, pdf X P volume x ∂volume) = P univ := pdf.lintegral_eq_measure_univ
  rw [lintegral_congr_ae hzeroPdf] at hmass
  simp at hmass

end VarianceBound.Fluctuation
