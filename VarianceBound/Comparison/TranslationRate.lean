module

public import VarianceBound.Comparison.TranslationRateAux
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Analysis.MarginalSupport
import VarianceBound.Comparison.Distances

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound

noncomputable section

local notation "LC" => LogConcave₀

variable {I : Type*} [Fintype I]

private theorem lintegral_level_length {f : ℝ → ℝ≥0∞} (hm : Measurable f)
    (hf : ∀ x, f x < ⊤) :
    (∫⁻ h in Ioi (0 : ℝ), volume {s | ENNReal.ofReal h < f s}) = ∫⁻ s, f s := by
  let g : ℝ → ℝ := fun s => (f s).toReal
  have hg (s : ℝ) : ENNReal.ofReal (g s) = f s := ENNReal.ofReal_toReal (hf s).ne
  have hcake := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ)
    (f := g) (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hm.ennreal_toReal.aemeasurable
  simp only [hg] at hcake
  refine (lintegral_congr_ae ?_).trans hcake.symm
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with h hh
  congr 1
  ext s
  change ENNReal.ofReal h < f s ↔ h < g s
  rw [← hg s, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hh)]

private theorem half_lintegral_edist_shift {f : ℝ → ℝ≥0∞} (hm : Measurable f)
    (hf : (∫⁻ s, f s) < ⊤) (t : ℝ) :
    (∫⁻ s, edist (f s) (f (s - t))) / 2 =
      (∫⁻ s, f s) - (∫⁻ s, min (f s) (f (s - t))) := by
  let g : ℝ → ℝ≥0∞ := fun s => f (s - t)
  let m : ℝ → ℝ≥0∞ := fun s => min (f s) (g s)
  have hg : Measurable g := hm.comp (measurable_id.sub_const t)
  have hmg : Measurable m := hm.min hg
  have hmfin : (∫⁻ s, m s) ≠ ⊤ :=
    ((lintegral_mono fun _ => min_le_left ..).trans_lt hf).ne
  have hmass : (∫⁻ s, g s) = ∫⁻ s, f s := lintegral_sub_right_eq_self f t
  have he (s : ℝ) : edist (f s) (g s) = (f s - m s) + (g s - m s) := by
    rw [ENNReal.edist_eq_max]
    rcases le_total (f s) (g s) with h | h
    · simp [m, min_eq_left h, tsub_eq_zero_of_le h]
    · simp [m, min_eq_right h, tsub_eq_zero_of_le h]
  change (∫⁻ s, edist (f s) (g s)) / 2 = _
  simp_rw [he]
  change (∫⁻ s, (f - m) s + (g - m) s) / 2 = (∫⁻ s, f s) - ∫⁻ s, m s
  rw [lintegral_add_left (hm.sub hmg)]
  change ((∫⁻ s, f s - m s) + (∫⁻ s, g s - m s)) / 2 = _
  rw [lintegral_sub hmg hmfin (ae_of_all _ fun _ => min_le_left ..),
    lintegral_sub hmg hmfin (ae_of_all _ fun _ => min_le_right ..), hmass, ← two_mul,
    mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- The fiber identity in lem:translations (tv-fiber). Each height contributes
the volume lost by translating the strict superlevel interval. -/
theorem fiber_tv (p : PDF (ℝ × V I)) (hl : LC p) (t : ℝ) (ht : 0 ≤ t) :
    ∀ y, (∫⁻ s, edist (p (s,y)) (p (s-t,y))) / 2 =
      ∫⁻ h in Set.Ioi (0 : ℝ),
        min (ENNReal.ofReal t) (volume {s : ℝ | ENNReal.ofReal h < p (s,y)}) := by
  intro y
  let f : ℝ → ℝ≥0∞ := fun s => p (s, y)
  let m : ℝ → ℝ≥0∞ := fun s => min (f s) (f (s - t))
  obtain ⟨C, a, hC, ha, henv⟩ := lc_envelope_prod p hl
  have hbound (s : ℝ) : f s ≤ ENNReal.ofReal (C * Real.exp (-a * |s|)) := by
    refine (henv (s, y)).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    exact mul_le_mul_of_nonpos_left (le_max_left ‖s‖ ‖y‖) (neg_nonpos.mpr ha.le)
  have hf : ∀ s, f s < ⊤ := fun s => (hbound s).trans_lt ENNReal.ofReal_lt_top
  have hfm : Measurable f := p.measurable_density.comp measurable_prodMk_right
  have hmm : Measurable m := hfm.min (hfm.comp (measurable_id.sub_const t))
  have hfinite : (∫⁻ s, f s) < ⊤ :=
    (lintegral_mono hbound).trans_lt ((integrable_exp_neg_abs ha).const_mul C).lintegral_lt_top
  let S (h : ℝ) := {s : ℝ | ENNReal.ofReal h < f s}
  let T (h : ℝ) := {s : ℝ | ENNReal.ofReal h < m s}
  -- Log-concavity makes the cuts convex, and the exponential cap bounds their endpoints.
  have hconv (h : ℝ) : Convex ℝ (S h) := by
    let L : ℝ →ₗ[ℝ] ℝ × V I := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod 0
    let A₀ := L.toAffineMap + AffineMap.const ℝ ℝ (0, y)
    have hA : p.density ∘ A₀ = f := by
      funext s
      change p ((s, (0 : V I)) + (0, y)) = p (s, y)
      simp
    have hf' : LC f := hA ▸ lc_pull hl A₀
    exact lc_levels hf' _
  have hloss (h : ℝ) (hh : 0 < h) :
      volume (T h) + min (ENNReal.ofReal t) (volume (S h)) = volume (S h) := by
    have hends : ∃ R : ℝ, S h ⊆ Icc (-R) R := by
      refine ⟨(Real.log C - Real.log h) / a, fun s hs => ?_⟩
      have hlt := (show ENNReal.ofReal h < f s from hs).trans_le (hbound s)
      have hslt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hh.le).mp hlt
      have hlog := Real.strictMonoOn_log (show h ∈ Ioi 0 from hh)
        (show C * Real.exp (-a * |s|) ∈ Ioi 0 from mul_pos hC (Real.exp_pos _)) hslt
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      exact abs_le.mp ((lt_div_iff₀ ha).2 (by linarith)).le
    obtain ⟨R, hR⟩ := hends
    have hset : T h = S h ∩ (fun s : ℝ => s - t) ⁻¹' S h := by
      ext s
      change ENNReal.ofReal h < min (f s) (f (s - t)) ↔
        ENNReal.ofReal h < f s ∧ ENNReal.ofReal h < f (s - t)
      exact lt_min_iff
    rw [hset, volume_inter_sub_preimage (hconv h)
      ⟨-R, fun _ hs => (hR hs).1⟩ ⟨R, fun _ hs => (hR hs).2⟩ ht,
      tsub_add_cancel_of_le (min_le_right ..)]
  -- Layer cake gives the original and overlapping lengths at the same heights.
  have hS := lintegral_level_length hfm hf
  have hT := lintegral_level_length hmm (fun s => (min_le_left ..).trans_lt (hf s))
  have hmT : Measurable (fun h => volume (T h)) :=
    measurable_measure_prodMk_right (s := {z : ℝ × ℝ | ENNReal.ofReal z.2 < m z.1})
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hmm.comp measurable_fst))
  have hsum : (∫⁻ h in Ioi (0 : ℝ), volume (T h)) +
      (∫⁻ h in Ioi (0 : ℝ), min (ENNReal.ofReal t) (volume (S h))) =
      ∫⁻ h in Ioi (0 : ℝ), volume (S h) := by
    rw [← lintegral_add_left hmT]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with h hh
    exact hloss h hh
  change (∫⁻ s, edist (f s) (f (s - t))) / 2 = _
  rw [half_lintegral_edist_shift hfm hfinite, ← hS, ← hT, ← hsum,
    ENNReal.add_sub_cancel_left]
  rw [hT]
  exact ((lintegral_mono fun _ => min_le_left ..).trans_lt hfinite).ne

/-- This restates the private `lt_peak_iff` in `VarianceBound.Analysis.MarginalSupport`
and could be replaced by that lemma if it is ever exported. -/
private theorem lt_peak_iff_volume_pos (p : PDF (ℝ × V I)) (y : V I) (c : ℝ≥0∞) :
    c < Peak p y ↔ 0 < volume {s : ℝ | c < p (s, y)} := by
  have hae : Peak p y ≤ c ↔ ∀ᵐ s ∂(volume : Measure ℝ), p (s, y) ≤ c :=
    ⟨fun h => (ENNReal.ae_le_essSup (fun s : ℝ => p (s, y))).mono
      (fun _ hs => hs.trans h), essSup_le_of_ae_le c⟩
  rw [← not_le, hae, ae_iff]
  simp only [not_le, pos_iff_ne_zero]

private theorem peak_lintegral_pos_finite (p : PDF (ℝ × V I)) (hl : LC p) :
    0 < LInt (Peak p) ∧ LInt (Peak p) < ⊤ ∧ (∀ y, Peak p y < ⊤) := by
  obtain ⟨C, a, hC, ha, henv⟩ := lc_envelope_prod p hl
  have hcap (y : V I) : Peak p y ≤ ENNReal.ofReal (C * Real.exp (-a * ‖y‖)) := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun s =>
      (henv (s, y)).trans (ENNReal.ofReal_le_ofReal ?_))
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    exact mul_le_mul_of_nonpos_left (le_max_right ‖s‖ ‖y‖) (neg_nonpos.mpr ha.le)
  refine ⟨?_, (lintegral_mono hcap).trans_lt ((integrable_exp_neg_pi_norm ha).const_mul C).lintegral_lt_top, fun y => (hcap y).trans_lt ENNReal.ofReal_lt_top⟩
  by_contra! h
  have hzero := (lintegral_eq_zero_iff (measurable_peak p.measurable_density)).1
    (nonpos_iff_eq_zero.mp h)
  have hy : ∀ᵐ y ∂(volume : Measure (V I)), (∫⁻ s, p (s, y)) = 0 := by
    filter_upwards [hzero] with y hy
    apply (lintegral_eq_zero_iff (p.measurable_density.comp measurable_prodMk_right)).2
    exact (ENNReal.ae_le_essSup (fun s : ℝ => p (s, y))).mono fun _ hs =>
      nonpos_iff_eq_zero.mp (hs.trans_eq hy)
  have hmass := p.unit_mass
  rw [show LInt p.density = ∫⁻ y, ∫⁻ s, p (s, y) from
      lintegral_prod_symm _ p.measurable_density.aemeasurable,
    lintegral_congr_ae hy, lintegral_zero] at hmass
  exact zero_ne_one hmass

private theorem U_eq_lintegral_level (p : PDF (ℝ × V I)) (hl : LC p)
    (t : ℝ) (ht : 0 ≤ t) :
    U p sumDirection t = (∫⁻ y, ∫⁻ h in Ioi (0 : ℝ),
      min (ENNReal.ofReal t) (volume {s : ℝ | ENNReal.ofReal h < p (s,y)})).toReal := by
  -- Tonelli integrates the fiber formula, with the shift only in the first coordinate.
  let f : ℝ × V I → ℝ≥0∞ := fun z => edist (p z) (translate p (t • sumDirection.vec) z)
  have hm : Measurable f := by
    dsimp only [f]
    simp only [ENNReal.edist_eq_max]
    let hg := (translate p (t • sumDirection.vec)).measurable_density
    exact (p.measurable_density.sub hg).max (hg.sub p.measurable_density)
  change ((∫⁻ z, f z ∂(volume : Measure ℝ).prod (volume : Measure (V I))) / 2).toReal = _
  rw [lintegral_prod_symm _ hm.aemeasurable, div_eq_mul_inv,
    ← lintegral_mul_const _ (hm.lintegral_prod_left')]
  congr 1
  apply lintegral_congr
  intro y
  have hy := fiber_tv p hl t ht y
  rw [div_eq_mul_inv] at hy
  simpa only [f, translate, sumDirection, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
    Prod.mk_sub_mk, sub_zero] using hy

/-- positive translation times for eq:A. -/
abbrev PosTime := Set.Ioi (0 : ℝ)

/-- right-hand filter on positive times for eq:A. -/
def rightTime : Filter PosTime :=
  Filter.comap (Subtype.val : PosTime → ℝ) (𝓝[>] (0 : ℝ))

/-- difference quotient on positive times for eq:A. -/
def rightQuot (u : ℝ → ℝ) (t : PosTime) : ℝ :=
  u t.val / t.val

private theorem posTime_range : range (Subtype.val : PosTime → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
  rw [Subtype.range_coe]
  exact self_mem_nhdsWithin

/-- The positive-time filter in is nontrivial. -/
instance rightTime_neBot : NeBot rightTime :=
  (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem posTime_range

/-- positive-time convergence is equivalent to the real right limit in eq:A. -/
theorem tendsto_rightQuot_iff (u : ℝ → ℝ) (a : ℝ) :
    Tendsto (rightQuot u) rightTime (𝓝 a) ↔
      Tendsto (fun t : ℝ => u t / t) (𝓝[>] 0) (𝓝 a) :=
  tendsto_comap'_iff (m := fun t : ℝ => u t / t) posTime_range

/-- limit value for eq:A, defined when the positive-time quotient converges. -/
def rightRate (u : ℝ → ℝ)
    (h : ∃ a : ℝ, Tendsto (rightQuot u) rightTime (𝓝 a)) : ℝ := by
  letI : Nonempty ℝ := h.nonempty
  exact Filter.limUnder rightTime (rightQuot u)

/-- The right derivative and upper bound in eq:peak. It is the integral of
the fiber essential peaks, which is positive and finite. -/
theorem rate_peak (p : PDF (ℝ × V I)) (hl : LC p) :
    let a := (LInt (Peak p)).toReal
    0 < LInt (Peak p) ∧ LInt (Peak p) < ⊤ ∧
      Tendsto (fun t : ℝ => U p sumDirection t / t) (𝓝[>] 0) (𝓝 a) ∧
      ∀ t ≥ 0, U p sumDirection t ≤ t * a := by
  classical
  obtain ⟨hpos, hfin, hfiber⟩ := peak_lintegral_pos_finite p hl
  let ν : Measure (V I × ℝ) := volume.prod (volume.restrict (Ioi 0))
  let ℓ (z : V I × ℝ) : ℝ≥0∞ := volume {s : ℝ | ENNReal.ofReal z.2 < p (s, z.1)}
  have hm : Measurable ℓ :=
    measurable_measure_prodMk_right
      (s := {w : ℝ × (V I × ℝ) | ENNReal.ofReal w.2.2 < p (w.1, w.2.1)})
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (p.measurable_density.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  let b (z : V I × ℝ) : ℝ≥0∞ := if 0 < ℓ z then 1 else 0
  have hb : Measurable b := measurable_const.ite (measurableSet_lt measurable_const hm)
    measurable_const
  -- The heights with positive section length range from zero to the essential peak.
  have hheight : (∫⁻ z, b z ∂ν) = LInt (Peak p) := by
    rw [lintegral_prod _ hb.aemeasurable]
    refine lintegral_congr fun y => ?_
    let r := (Peak p y).toReal
    have heq : (fun h => b (y, h)) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
        (Iio r).indicator (1 : ℝ → ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with h hh
      have hcut : 0 < ℓ (y, h) ↔ h < r :=
        (lt_peak_iff_volume_pos p y _).symm.trans
          (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hh) (hfiber y).ne)
      simp [b, hcut, Set.indicator]
    rw [lintegral_congr_ae heq, lintegral_indicator_one measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio, inter_comm, Ioi_inter_Iio, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_toReal (hfiber y).ne]
  have hU (t : ℝ) (ht : 0 ≤ t) :
      U p sumDirection t = (∫⁻ z, min (ENNReal.ofReal t) (ℓ z) ∂ν).toReal := by
    rw [U_eq_lintegral_level p hl t ht, lintegral_prod _ (measurable_const.min hm).aemeasurable]
  have hclip (t : ℝ) (ht : 0 ≤ t) :
      (∫⁻ z, min (ENNReal.ofReal t) (ℓ z) ∂ν) ≤ ENNReal.ofReal t * LInt (Peak p) := by
    rw [← hheight, ← lintegral_const_mul _ hb]
    apply lintegral_mono
    intro z
    by_cases hz : 0 < ℓ z
    · simp [b, hz]
    · simp [b, nonpos_iff_eq_zero.mp (le_of_not_gt hz)]
  refine ⟨hpos, hfin, ?_, fun t ht => ?_⟩
  · let F (t : PosTime) (z : V I × ℝ) := min 1 (ℓ z / ENNReal.ofReal t.val)
    have hF (t : PosTime) : Measurable (F t) := measurable_const.min (hm.div_const _)
    have hanti {s t : PosTime} (hst : s.val ≤ t.val) (z : V I × ℝ) : F t z ≤ F s z :=
      min_le_min_left _ (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hst) _)
    have hupper (t : PosTime) (z : V I × ℝ) : F t z ≤ b z := by
      by_cases hz : 0 < ℓ z
      · simp [F, b, hz]
      · simp [F, b, nonpos_iff_eq_zero.mp (le_of_not_gt hz)]
    -- On a decreasing cofinal sequence of positive times, the clipped quotients
    -- increase to the indicator of positive section length.
    let τ (n : ℕ) : PosTime := ⟨1 / (n + 1), by
      change 0 < (1 : ℝ) / (n + 1)
      positivity⟩
    have hτlim : Tendsto (fun n => (τ n).val) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hτanti : Antitone (fun n => (τ n).val) := by
      intro i j hij
      dsimp [τ]
      gcongr
    have hsups (z : V I × ℝ) : (⨆ n, F (τ n) z) = b z := by
      refine le_antisymm (iSup_le fun n => hupper (τ n) z) ?_
      by_cases hz : 0 < ℓ z
      · have hsmall : ∀ᶠ n in (atTop : Filter ℕ), ENNReal.ofReal (τ n).val < ℓ z :=
          (tendsto_order.mp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hτlim)).2
            (ℓ z) (by simpa only [ENNReal.ofReal_zero] using hz)
        obtain ⟨n, hn⟩ := hsmall.exists
        have hden : ENNReal.ofReal (τ n).val ≠ 0 := (ENNReal.ofReal_pos.mpr (τ n).property).ne'
        have hle : 1 ≤ ℓ z / ENNReal.ofReal (τ n).val := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hden) (Or.inl ENNReal.ofReal_ne_top), one_mul]
          exact hn.le
        simpa only [b, ite_eq_left hz, F, min_eq_left hle] using
          (le_iSup (fun n => F (τ n) z) n)
      · simp [b, hz]
    have hsup : (⨆ n, ∫⁻ z, F (τ n) z ∂ν) = LInt (Peak p) := by
      rw [← lintegral_iSup (fun n => hF (τ n)) (fun i j hij z => hanti (hτanti hij) z),
        ← hheight]
      exact lintegral_congr hsups
    -- Monotonicity extends the sequence limit to all real times approaching from above.
    have hv : Tendsto (Subtype.val : PosTime → ℝ) rightTime (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have hlim : Tendsto (fun t => ∫⁻ z, F t z ∂ν) rightTime (𝓝 (LInt (Peak p))) := by
      refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
      · rw [← hsup] at hr
        obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
        filter_upwards [(tendsto_order.mp hv).2 (τ n).val (τ n).property] with t ht
        exact hn.trans_le (lintegral_mono (hanti ht.le))
      · exact Eventually.of_forall fun t =>
          (show (∫⁻ z, F t z ∂ν) ≤ LInt (Peak p) from
            hheight ▸ lintegral_mono (hupper t)).trans_lt hr
    apply (tendsto_rightQuot_iff (U p sumDirection) _).mp
    refine ((ENNReal.tendsto_toReal hfin.ne).comp hlim).congr fun t => ?_
    have hden : ENNReal.ofReal t.val ≠ 0 := (ENNReal.ofReal_pos.mpr t.property).ne'
    have hdiv (z : V I × ℝ) :
        min (ENNReal.ofReal t.val) (ℓ z) / ENNReal.ofReal t.val = F t z := by
      simp only [div_eq_mul_inv, min_mul, ENNReal.mul_inv_cancel hden ENNReal.ofReal_ne_top, F]
    change (∫⁻ z, F t z ∂ν).toReal = U p sumDirection t.val / t.val
    simp_rw [← hdiv]
    have he : (∫⁻ z, min (ENNReal.ofReal t.val) (ℓ z) ∂ν).toReal / t.val =
        ((∫⁻ z, min (ENNReal.ofReal t.val) (ℓ z) ∂ν) / ENNReal.ofReal t.val).toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal t.property.le]
    rw [hU t.val t.property.le, he]
    congr 1
    simp only [div_eq_mul_inv, lintegral_mul_const _ (measurable_const.min hm)]
  · rw [hU t ht]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (hclip t ht)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The coordinate normalization in lem:translations. Any nonzero
vector determines a unit shift in the first coordinate of a linear chart. -/
theorem direction_exists [FiniteDimensional ℝ X] (v : X) (hv : v ≠ 0) :
    ∃ e : Direction X, e.vec = v := by
  let L := Submodule.span ℝ ({v} : Set X)
  obtain ⟨M, hM⟩ := L.exists_isCompl
  let K := Fin (Module.finrank ℝ M)
  let e₁ : ℝ ≃ₗ[ℝ] L := LinearEquiv.toSpanNonzeroSingleton ℝ X v hv
  let e₂ : V K ≃ₗ[ℝ] M := (Module.finBasis ℝ M).equivFun.symm
  let e : (ℝ × V K) ≃ₗ[ℝ] X :=
    (e₁.prodCongr e₂).trans (L.prodEquivOfIsCompl M hM)
  refine ⟨⟨Module.finrank ℝ M, v, e.symm.toContinuousLinearEquiv, ?_⟩, rfl⟩
  change e.symm v = (1, 0)
  apply e.injective
  rw [e.apply_symm_apply]
  simp [e, e₁, Submodule.coe_prodEquivOfIsCompl']
  change v = (1 : ℝ) • v
  rw [one_smul]

/-- realizes a nonzero vector as a direction for eq:A. -/
def directionFor [FiniteDimensional ℝ X] (v : X) (hv : v ≠ 0) : Direction X :=
  Classical.choose (direction_exists v hv)

/-- The direction chosen in retains the prescribed vector. -/
theorem directionFor_vec [FiniteDimensional ℝ X] (v : X) (hv : v ≠ 0) :
    (directionFor v hv).vec = v :=
  Classical.choose_spec (direction_exists v hv)

variable [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]

private theorem chart_U_eq (p : PDF X) (v : Direction X)
    (c : ℝ≥0∞) (q : PDF (ℝ × V (Fin v.dim)))
    (hmap : volume.map v.chart = c • (volume : Measure (ℝ × V (Fin v.dim))))
    (hq : ∀ z, q z = c * p (v.chart.symm z)) (t : ℝ) :
    U p v t = U q sumDirection t := by
  -- The chart converts the translated argument into a shift by (t, 0).
  have hshift (z : ℝ × V (Fin v.dim)) :
      v.chart.symm (z - t • sumDirection.vec) = v.chart.symm z - t • v.vec := by
    apply v.chart.injective
    rw [map_sub v.chart.symm, map_sub v.chart, map_sub v.chart, map_smul v.chart.symm,
      map_smul v.chart, map_smul v.chart, v.chart.apply_symm_apply, v.chart.apply_symm_apply,
      v.chart_vec]
    rfl
  let f (z : ℝ × V (Fin v.dim)) :=
    min (p (v.chart.symm z)) (p (v.chart.symm z - t • v.vec))
  have hm : Measurable f :=
    (p.measurable_density.comp v.chart.symm.continuous.measurable).min
      (p.measurable_density.comp (v.chart.symm.continuous.measurable.sub_const (t • v.vec)))
  -- Move the overlap integral to the pushforward of volume and absorb its scalar.
  have hchange : (∫⁻ x, min (p x) (p (x - t • v.vec))) = ∫⁻ z, c * f z := by
    calc
      _ = ∫⁻ z, f z ∂(volume.map v.chart) := by
        rw [lintegral_map hm v.chart.continuous.measurable]
        simp only [f, v.chart.symm_apply_apply]
      _ = ∫⁻ z, c * f z := by
        rw [hmap, lintegral_smul_measure, lintegral_const_mul _ hm]
        rfl
  simp only [U, tv_eq_one_sub_overlap, translate]
  rw [hchange]
  congr 2
  refine lintegral_congr fun z => ?_
  rw [hq, hq, hshift, mul_min]

/-- The existence and upper bound of the right translation rate in eq:A and
eq:peak, in the general chart. -/
theorem rate_exists (p : PDF X) (hl : LC p) (v : Direction X) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (rightQuot (U p v)) rightTime (𝓝 a) ∧
      ∀ t ≥ 0, U p v t ≤ t*a := by
  obtain ⟨c, q, _, _, hmap, hq, hlq⟩ := exists_chart_pdf p hl v.chart
  obtain ⟨hpos, hfin, hlim, hbound⟩ := rate_peak q hlq
  have hU : U p v = U q sumDirection :=
    funext (chart_U_eq p v c q hmap hq)
  rw [hU]
  exact ⟨_, ENNReal.toReal_pos hpos.ne' hfin.ne, (tendsto_rightQuot_iff _ _).mpr hlim, hbound⟩

/-- The translation rate in eq:A, on log-concave PDFs and normalized directions. -/
def A (p : PDF X) (hl : LC p) (v : Direction X) : ℝ :=
  rightRate (U p v) <|
    (rate_exists p hl v).imp fun _ ha => ha.2.1

/-- The rate in eq:A is positive, is the right limit, and satisfies the upper
bound in eq:peak with the same witness. -/
theorem A_spec (p : PDF X) (hl : LC p) (v : Direction X) :
    0 < A p hl v ∧ Tendsto (rightQuot (U p v)) rightTime (𝓝 (A p hl v)) ∧
      ∀ t ≥ 0, U p v t ≤ t * A p hl v := by
  obtain ⟨a, ha, hlim, hbound⟩ := rate_exists p hl v
  have heq : A p hl v = a := hlim.limUnder_eq
  rw [heq]
  exact ⟨ha, hlim, hbound⟩

end

end VarianceBound
