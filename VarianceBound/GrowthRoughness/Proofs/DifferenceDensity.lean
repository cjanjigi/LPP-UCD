module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBoundIffExists

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- The independent-difference clause of `lem:dens-var`. Averaging the translated
density of X against the law of Y preserves its cap. The representative is
clipped first. -/
theorem hasDensityBound_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (κ : ℝ≥0) (hX : HasDensityBound P X κ)
    (hY : Measurable Y) (hXY : IndepFun X Y P) :
    HasDensityBound P (fun ω => X ω - Y ω) κ := by
  obtain ⟨hXm, fX, hfX, _, hXlaw, hXcap⟩ := (hasDensityBound_iff_exists P X κ).mp hX
  -- Clip the representative without changing the law of X.
  let f : ℝ → ℝ≥0∞ := fun x => min (ENNReal.ofReal (fX x)) κ
  have hf : Measurable f := hfX.ennreal_ofReal.min measurable_const
  have hfCap (x : ℝ) : f x ≤ κ := min_le_right _ _
  have hfAe : f =ᵐ[volume] ENNReal.ofReal ∘ fX :=
    (ENNReal.ae_le_essSup (μ := volume) (ENNReal.ofReal ∘ fX)).mono fun x hx =>
      min_eq_left (hx.trans hXcap)
  have hfLaw : P.map X = volume.withDensity f :=
    hXlaw.trans (withDensity_congr_ae hfAe).symm
  -- Push the independent product law forward by subtraction.
  let ν := P.map Y
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr
    inferInstance
  let sub : ℝ × ℝ → ℝ := fun p => p.1 - p.2
  have hsub : Measurable sub := measurable_fst.sub measurable_snd
  have hDiffProduct : P.map (fun ω => X ω - Y ω) = ((volume.withDensity f).prod ν).map sub := by
    rw [← hfLaw, ← hXY.map_prod_eq_prod_map_map hXm.aemeasurable hY.aemeasurable,
      Measure.map_map hsub (hXm.prodMk hY)]
    rfl
  -- Average the translated density. The probability law of Y preserves the cap.
  let g : ℝ → ℝ≥0∞ := fun v => ∫⁻ y, f (v + y) ∂ν
  have hg : Measurable g :=
    (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  have hgCap (v : ℝ) : g v ≤ κ := calc
    g v ≤ ∫⁻ _ : ℝ, (κ : ℝ≥0∞) ∂ν := lintegral_mono fun y => hfCap (v + y)
    _ = κ := by simp
  have hgReal : (ENNReal.ofReal ∘ fun v => (g v).toReal) = g :=
    funext fun v => ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hgCap v))
  -- Identify the density on every measurable set by translation and Tonelli.
  have hDiffLaw : P.map (fun ω => X ω - Y ω) = volume.withDensity g := by
    rw [hDiffProduct]
    ext s hs
    rw [prod_withDensity_left hf, withDensity_apply _ hs, ← lintegral_indicator hs,
      ← lintegral_indicator_one hs]
    let test : ℝ → ℝ≥0∞ := s.indicator 1
    have htest : Measurable test := measurable_const.indicator hs
    let shifted : ℝ × ℝ → ℝ≥0∞ := fun p => s.indicator (fun v => f (v + p.2)) p.1
    have hshifted : Measurable shifted :=
      (hf.comp (measurable_fst.add measurable_snd)).indicator (measurable_fst hs)
    calc
      _ = ∫⁻ p, f p.1 * test (sub p) ∂(volume.prod ν) := by
        rw [lintegral_map htest hsub]
        exact lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_fst) (htest.comp hsub)
      _ = ∫⁻ y, ∫⁻ x, f x * test (x - y) ∂volume ∂ν :=
        lintegral_prod_symm' _ ((hf.comp measurable_fst).mul (htest.comp hsub))
      _ = ∫⁻ y, ∫⁻ v, shifted (v, y) ∂volume ∂ν := by
        apply lintegral_congr
        intro y
        -- For a fixed y, set v = x - y and use translation invariance.
        rw [← lintegral_sub_right_eq_self (fun v => shifted (v, y)) y]
        apply lintegral_congr
        intro x
        by_cases hx : x - y ∈ s <;> simp [test, shifted, hx]
      _ = ∫⁻ v, ∫⁻ y, shifted (v, y) ∂ν ∂volume :=
        (lintegral_prod_symm' shifted hshifted).symm.trans (lintegral_prod _ hshifted.aemeasurable)
      _ = ∫⁻ v, s.indicator g v ∂volume := by
        apply lintegral_congr
        intro v
        by_cases hv : v ∈ s <;> simp [shifted, g, hv]
  -- Use the finite average as a real representative with the same essential cap.
  refine (hasDensityBound_iff_exists P _ κ).mpr
    ⟨hXm.sub hY, fun v => (g v).toReal, hg.ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
      ?_, ?_⟩
  · rw [hgReal, hDiffLaw]
  · rw [hgReal]
    exact essSup_le_of_ae_le _ (Eventually.of_forall hgCap)

end VarianceBound.GrowthRoughness
