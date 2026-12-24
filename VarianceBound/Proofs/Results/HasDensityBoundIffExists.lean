module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The PDF bound in `thm:lc` and `lm:dens-var` is equivalent to the existence
of a nonnegative real density of the law with that same essential bound. -/
theorem hasDensityBound_iff_exists_provider {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (cap : ℝ≥0∞) :
    HasDensityBound P X cap ↔ Measurable X ∧
      ∃ f : (_x : ℝ) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
        Measure.map X P = volume.withDensity (ENNReal.ofReal ∘ f) ∧
        densityNorm (ENNReal.ofReal ∘ f) ≤ cap := by
  constructor
  · rintro ⟨hm, hpdf, hcap⟩
    let := hpdf
    -- The canonical density is finite almost everywhere for a probability law.
    have heq : (ENNReal.ofReal ∘ fun x => (pdf X P volume x).toReal) =ᵐ[volume]
        pdf X P volume := pdf.ofReal_toReal_ae_eq
    refine ⟨hm, ⟨fun x => (pdf X P volume x).toReal,
      (measurable_pdf X P volume).ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩⟩
    · rw [withDensity_congr_ae heq, ← map_eq_withDensity_pdf X P volume]
    · exact (essSup_congr_ae heq).trans_le hcap
  · rintro ⟨hm, f, hf, _, hmap, hcap⟩
    -- Uniqueness almost everywhere transfers the bound to the canonical density.
    have hmf : Measurable (ENNReal.ofReal ∘ f) := hf.ennreal_ofReal
    let hpdf := hasPDF_of_map_eq_withDensity hm.aemeasurable _ hmf.aemeasurable hmap
    have heq := (pdf.eq_of_map_eq_withDensity' _ hmf.aemeasurable).mp hmap
    exact ⟨hm, hpdf, (essSup_congr_ae heq).trans_le hcap⟩

end VarianceBound.Fluctuation
