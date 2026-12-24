module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Basic
import VarianceBound.Analysis.MarginalFinite
import VarianceBound.Analysis.MarginalSupport

@[expose] public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace VarianceBound

local notation "LC" => LogConcave₀
private abbrev lineCoord := LinearEquiv.funUnique (Fin 1) ℝ ℝ

variable {I : Type*} [Fintype I] {p : ℝ × V I → ℝ≥0∞}

/-- The singleton coordinate carries real
Lebesgue measure. -/
private theorem line_volume : MeasurePreserving lineCoord (volume : Measure (Fin 1 → ℝ)) volume :=
  volume_preserving_funUnique (Fin 1) ℝ

/-- Finiteness of the peak, in the order needed for the fiber peak bound.
Swap the factors and express the line using a singleton coordinate. -/
private theorem marginal_bounded_left (hm : Measurable p) (hl : LC p)
    (h0 : 0 < LInt p) (hf : LInt p < ⊤) :
    ∃ C : ℝ≥0, ∀ y, (∫⁻ s, p (s, y)) ≤ C := by
  let e :=
    ((LinearEquiv.refl ℝ (V I)).prodCongr lineCoord).trans (LinearEquiv.prodComm ℝ (V I) ℝ)
  -- The chart preserves volume, so the pullback has the same joint mass.
  have he : MeasurePreserving ⇑e volume volume :=
    measurePreserving_swap.comp ((MeasurePreserving.id volume).prod line_volume)
  have hmass : LInt (p ∘ e) = LInt p := he.lintegral_comp hm
  obtain ⟨C, hC⟩ := marginal_bounded (hm.comp he.measurable) (lc_pull hl e.toAffineEquiv.toAffineMap)
    (hmass.symm ▸ h0) (hmass.symm ▸ hf)
  -- The inner integral is also unchanged under the line coordinate map.
  refine ⟨C, fun y => ?_⟩
  have hsection := line_volume.lintegral_comp (hm.comp (measurable_prodMk_right (y := y)))
  exact hsection ▸ hC y

/-- Bound for the joint density
after joining the two coordinate fields. -/
private theorem joint_bounded (hm : Measurable p) (hl : LC p)
    (h0 : 0 < LInt p) (hf : LInt p < ⊤) :
    ∃ C : ℝ≥0, ∀ w, p w ≤ C := by
  let e : V (Fin 1 ⊕ I) ≃ₗ[ℝ] ℝ × V I :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin 1) I ℝ ℝ).trans
      (lineCoord.prodCongr (LinearEquiv.refl ℝ (V I)))
  -- Joining the coordinates and evaluating the singleton both preserve volume.
  have he : MeasurePreserving ⇑e volume volume :=
    (line_volume.prod (MeasurePreserving.id volume)).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 1 ⊕ I => ℝ))
  have hmass : LInt (p ∘ e) = LInt p := he.lintegral_comp hm
  obtain ⟨C, hC⟩ := lc_bounded _ (hm.comp he.measurable) (lc_pull hl e.toAffineEquiv.toAffineMap)
    (hmass.symm ▸ h0) (hmass.symm ▸ hf)
  -- The chart is onto, so the pullback bound holds on the original product.
  exact ⟨C, fun w => by simpa only [Function.comp_apply, e.apply_symm_apply] using hC (e.symm w)⟩

/-- The peak bound on the reference line. -/
private theorem lc_half_integral_line {q : ℝ → ℝ≥0∞} (hm : Measurable q) (hl : LC q)
    (h0 : 0 < LInt q) (hf : LInt q < ⊤) :
    (0 < ∫⁻ s, q s ^ (1 / 2 : ℝ)) ∧ (∫⁻ s, q s ^ (1 / 2 : ℝ)) < ⊤ := by
  -- Transfer the mass and the square-root integral through the same line coordinate.
  have hmass : LInt (q ∘ lineCoord) = LInt q := line_volume.lintegral_comp hm
  have hroot := line_volume.lintegral_comp (hm.pow_const (1 / 2 : ℝ))
  obtain ⟨hB0, hBfin, _⟩ := lc_half_integral _ (hm.comp line_volume.measurable)
    (lc_pull hl lineCoord.toAffineEquiv.toAffineMap) (hmass.symm ▸ h0) (hmass.symm ▸ hf)
  exact hroot ▸ ⟨hB0, hBfin⟩

/-- The midpoint bound on the reference line. -/
private theorem half_dilation_line {q : ℝ → ℝ≥0∞} (hq : Measurable q) (s : ℝ) :
    (∫⁻ u, q ((1 / 2 : ℝ) • (s + u))) = 2 * LInt q := by
  let x : (Fin 1 → ℝ) := lineCoord.symm s
  -- The coordinate map sends the vector midpoint to the real midpoint.
  have hmidpoint (u : (Fin 1 → ℝ)) :
      lineCoord ((1 / 2 : ℝ) • (x + u)) = (1 / 2 : ℝ) • (s + lineCoord u) := by
    rw [map_smul, map_add, lineCoord.apply_symm_apply]
  have hchange := line_volume.lintegral_comp
    (show Measurable (fun u : ℝ => q ((1 / 2 : ℝ) • (s + u))) from
      hq.comp (measurable_const_smul _ |>.comp (measurable_const_add s)))
  calc
    _ = ∫⁻ u : (Fin 1 → ℝ), q ((1 / 2 : ℝ) • (s + lineCoord u)) := hchange.symm
    _ = ∫⁻ u : (Fin 1 → ℝ), q (lineCoord ((1 / 2 : ℝ) • (x + u))) :=
      lintegral_congr fun u => congrArg q (hmidpoint u).symm
    _ = 2 * LInt q := by
      simpa only [Fintype.card_fin, pow_one, Function.comp_apply, line_volume.lintegral_comp hq] using
        half_dilation (q ∘ lineCoord) (hq.comp line_volume.measurable) x

/-- The fiber essential peak of
a measurable log-concave density of positive finite mass has positive finite mass. -/
theorem peak_mass (hm : Measurable p) (hl : LC p)
    (h0 : 0 < LInt p) (hf : LInt p < ⊤) : 0 < LInt (Peak p) ∧ LInt (Peak p) < ⊤ := by
  let g (y : V I) := ∫⁻ s, p (s, y)
  have hP : Measurable (Peak p) := measurable_peak hm
  have hg : Measurable g := hm.lintegral_prod_left'
  -- Tonelli gives the mass of the reference marginal.
  have hmass : LInt g = LInt p := (lintegral_prod_symm p hm.aemeasurable).symm
  have hgmass : 0 < LInt g := hmass.symm ▸ h0
  -- Bound the joint square root and choose a positive finite reference section.
  obtain ⟨C, hC⟩ := joint_bounded hm hl h0 hf
  let D : ℝ≥0∞ := (max (C : ℝ≥0∞) 1) ^ (1 / 2 : ℝ)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hD : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg hhalf.le (by simp)
  have hroot (w : ℝ × V I) : p w ^ (1 / 2 : ℝ) ≤ D :=
    ENNReal.rpow_le_rpow ((hC w).trans (le_max_left _ _)) hhalf.le
  have hy : ∃ y, 0 < g y := by
    by_contra! hzero
    have heq : g = 0 := funext fun y => (hzero y).antisymm bot_le
    exact hgmass.ne' (heq.symm ▸ lintegral_zero)
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨Cg, hCg⟩ := marginal_bounded_left hm hl h0 hf
  have hy₀fin : g y₀ < ⊤ := (hCg y₀).trans_lt ENNReal.coe_lt_top
  have hmsection : Measurable (fun u : ℝ => p (u, y₀)) :=
    hm.comp measurable_prodMk_right
  have hlsection : LC (fun u : ℝ => p (u, y₀)) := by
    intro s u a b ha hb hab
    have h := hl (s, y₀) (u, y₀) a b ha hb hab
    change _ ≤ p (a • s + b • u, a • y₀ + b • y₀) at h
    simpa only [← add_smul, hab, one_smul] using h
  let B₀ := ∫⁻ u, p (u, y₀) ^ (1 / 2 : ℝ)
  have hB₀ : 0 < B₀ ∧ B₀ < ⊤ := lc_half_integral_line hmsection hlsection hy₀ hy₀fin
  obtain ⟨hB₀pos, hB₀fin⟩ := hB₀
  -- Integrate the midpoint inequality along the reference line.
  have hmidpoint (s u : ℝ) (y : V I) :
      p (s, y) ^ (1 / 2 : ℝ) * p (u, y₀) ^ (1 / 2 : ℝ) ≤
        p ((1 / 2 : ℝ) • (s + u), (1 / 2 : ℝ) • (y + y₀)) := by
    simp only [smul_add]
    exact hl (s, y) (u, y₀) _ _ hhalf hhalf (by norm_num)
  have hrootB (s : ℝ) (y : V I) :
      p (s, y) ^ (1 / 2 : ℝ) * B₀ ≤ 2 * g ((1 / 2 : ℝ) • (y + y₀)) := calc
    _ = ∫⁻ u, p (s, y) ^ (1 / 2 : ℝ) * p (u, y₀) ^ (1 / 2 : ℝ) :=
      (lintegral_const_mul _ (hmsection.pow_const _)).symm
    _ ≤ ∫⁻ u, p ((1 / 2 : ℝ) • (s + u), (1 / 2 : ℝ) • (y + y₀)) :=
      lintegral_mono (fun u => hmidpoint s u y)
    _ = _ := half_dilation_line (hm.comp measurable_prodMk_right) s
  -- Multiply by the joint square root, bound that factor, and divide by B₀.
  have hcap (s : ℝ) (y : V I) :
      p (s, y) ≤ (2 * D / B₀) * g ((1 / 2 : ℝ) • (y + y₀)) := by
    have hsquare : p (s, y) ^ (1 / 2 : ℝ) * p (s, y) ^ (1 / 2 : ℝ) = p (s, y) := by
      rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [ENNReal.rpow_one]
    have hproduct : p (s, y) * B₀ ≤ (2 * D) * g ((1 / 2 : ℝ) • (y + y₀)) := calc
      _ = p (s, y) ^ (1 / 2 : ℝ) * (p (s, y) ^ (1 / 2 : ℝ) * B₀) := by
        rw [← mul_assoc, hsquare]
      _ ≤ D * (2 * g ((1 / 2 : ℝ) • (y + y₀))) := mul_le_mul' (hroot _) (hrootB s y)
      _ = _ := by ac_rfl
    have hdiv := (ENNReal.le_div_iff_mul_le (.inl hB₀pos.ne') (.inl hB₀fin.ne)).2 hproduct
    simpa only [div_eq_mul_inv, mul_right_comm (2 * D)] using hdiv
  have hpeak_cap (y : V I) :
      Peak p y ≤ (2 * D / B₀) * g ((1 / 2 : ℝ) • (y₀ + y)) := by
    rw [add_comm y₀]
    exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun s => hcap s y)
  -- Integrate this peak bound using the midpoint dilation on the base.
  have hfinite : LInt (Peak p) < ⊤ := calc
    _ ≤ ∫⁻ y, (2 * D / B₀) * g ((1 / 2 : ℝ) • (y₀ + y)) := lintegral_mono hpeak_cap
    _ = (2 * D / B₀) * ((2 : ℝ≥0∞) ^ Fintype.card I * LInt g) := by
      have hmidmeas : Measurable (fun y => g ((1 / 2 : ℝ) • (y₀ + y))) :=
        hg.comp ((measurable_const_smul _).comp (measurable_const_add y₀))
      rw [lintegral_const_mul _ hmidmeas, half_dilation g hg y₀]
    _ < ⊤ := ENNReal.mul_lt_top
      (ENNReal.div_lt_top (ENNReal.mul_lt_top (by simp) hD).ne hB₀pos.ne')
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) (hmass.symm ▸ hf))
  -- A zero peak integral would force almost every section and the joint mass to vanish.
  refine ⟨pos_iff_ne_zero.mpr fun hzero => ?_, hfinite⟩
  have hPzero := (lintegral_eq_zero_iff hP).mp hzero
  have hgzero : g =ᵐ[volume] 0 := hPzero.mono fun y hy => by
    have hsection := ENNReal.essSup_eq_zero_iff.mp hy
    exact lintegral_eq_zero_of_ae_eq_zero hsection
  exact hgmass.ne' ((lintegral_eq_zero_iff hg).mpr hgzero)

/-- The essential-supremum form of the fiber peak bound.
The essential supremum of the line marginal is bounded by the integrated
fiber essential peak. -/
theorem marginal_le_peak (hm : Measurable p) :
    essSup (fun s : ℝ => ∫⁻ y, p (s, y)) volume ≤ LInt (Peak p) := by
  -- The sectionwise peak bound holds outside a measurable exceptional set.
  have hP := measurable_peak hm
  have hset : MeasurableSet {w : ℝ × V I | p w ≤ Peak p w.2} :=
    measurableSet_le hm (hP.comp measurable_snd)
  have hsections : ∀ᵐ y ∂(volume : Measure (V I)), ∀ᵐ s ∂(volume : Measure ℝ),
      p (s, y) ≤ Peak p y :=
    Filter.Eventually.of_forall fun y => ENNReal.ae_le_essSup (fun s : ℝ => p (s, y))
  -- Tonelli interchanges the almost-everywhere section order.
  have hreverse := (ae_ae_comm hset).mpr hsections
  exact essSup_le_of_ae_le _ (hreverse.mono fun _ hs => lintegral_mono_ae hs)

end VarianceBound
