module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import VarianceBound.GrowthRoughness.Proofs.ProbabilityTV

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

/-- Layer cake and the event formula from `thm:stat(a)` bound the difference of the
truncated expectations used in `thm:stat(b)`. -/
private theorem abs_integral_sub_le_tvDist_of_bounded {α : Type*} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) {f : α → ℝ} {M : ℝ}
    (hf : Measurable f) (hf₀ : ∀ a, 0 ≤ f a) (hfM : ∀ a, f a ≤ M) (hM : 0 ≤ M)
    (hμ : Integrable f μ.val) (hν : Integrable f ν.val) :
    |(∫ a, f a ∂μ.val) - ∫ a, f a ∂ν.val| ≤ (M / 2) * tvDist μ.val ν.val := by
  have : IsProbabilityMeasure μ.val := μ.property
  have : IsProbabilityMeasure ν.val := ν.property
  -- The event formula bounds every level-set difference with the same constant.
  have hEventBound : BddAbove (range fun s : {s : Set α // MeasurableSet s} =>
      |μ.val.real s.val - ν.val.real s.val|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.2
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
        (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  let tail (ρ : ProbabilityMeasure α) (r : ℝ) := ρ.val.real {a | r ≤ f a}
  have hTailInt (ρ : ProbabilityMeasure α) : IntegrableOn (tail ρ) (Ioc 0 M) := by
    have : IsProbabilityMeasure ρ.val := ρ.property
    have hAnti : Antitone (tail ρ) := fun _ _ hrs =>
      measureReal_mono (fun _ ha => hrs.trans ha)
    refine Integrable.of_bound hAnti.measurable.aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tail ρ r from measureReal_nonneg)]
      exact measureReal_le_one
  have hTailDiff (r : ℝ) : |tail μ r - tail ν r| ≤ tvDist μ.val ν.val / 2 := by
    rw [tvDist_eq_two_iSup_event, mul_comm, mul_div_cancel_right₀ _ two_ne_zero]
    exact le_ciSup hEventBound ⟨{a | r ≤ f a}, measurableSet_le measurable_const hf⟩
  -- Integrate the discrepancy on the cutoff interval.
  rw [hμ.integral_eq_integral_Ioc_meas_le (ae_of_all _ hf₀) (ae_of_all _ hfM),
    hν.integral_eq_integral_Ioc_meas_le (ae_of_all _ hf₀) (ae_of_all _ hfM),
    ← integral_sub (hTailInt μ) (hTailInt ν)]
  calc
    _ ≤ ∫ r in Ioc 0 M, |tail μ r - tail ν r| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc 0 M, tvDist μ.val ν.val / 2 :=
      integral_mono_ae ((hTailInt μ).sub (hTailInt ν)).abs (integrable_const _)
        (ae_of_all _ hTailDiff)
    _ = (M / 2) * tvDist μ.val ν.val := by
      rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hM, smul_eq_mul]
      ring

/-- The positive part above the cutoff has vanishing expectation for the
nonnegative integrable majorants in the truncation argument for `thm:stat(b)`. -/
private theorem tendsto_integral_tail {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf₀ : ∀ᵐ a ∂μ, 0 ≤ f a) :
    Tendsto (fun n : ℕ => ∫ a, max (f a - (n : ℝ)) 0 ∂μ) atTop (𝓝 0) := by
  -- The excess is bounded by f and is eventually zero at every point.
  suffices Tendsto (fun n : ℕ => ∫ a, max (f a - (n : ℝ)) 0 ∂μ) atTop
      (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) by
    simpa only [integral_zero] using this
  refine tendsto_integral_of_dominated_convergence f
    (fun n => ((hf.aemeasurable.sub aemeasurable_const).max
      aemeasurable_const).aestronglyMeasurable) hf (fun n => ?_) ?_
  · filter_upwards [hf₀] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg n)) ha
  · refine ae_of_all _ fun a => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (f a)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
    exact (max_eq_right (sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hn)))).symm

/-- Removing a cutoff costs the integral of the excess in the proof of `thm:stat(b)`. -/
private theorem dist_integral_integral_min {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (n : ℕ)
    (hcut : Integrable (fun a => min (f a) (n : ℝ)) μ) :
    dist (∫ a, f a ∂μ) (∫ a, min (f a) (n : ℝ) ∂μ) =
      ∫ a, max (f a - (n : ℝ)) 0 ∂μ := by
  rw [Real.dist_eq, ← integral_sub hf hcut]
  have hExcess : (fun a => f a - min (f a) (n : ℝ)) = fun a => max (f a - (n : ℝ)) 0 := by
    funext a
    rcases le_total (f a) (n : ℝ) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rw [hExcess, abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)]

/-- Total variation and the common integrable tail bound give the moment convergence
used in `thm:stat(b)`. -/
theorem integral_tendsto_of_tv_tail {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℕ → ProbabilityMeasure α) (ν : ProbabilityMeasure α)
    (hTV : Tendsto (fun t => tvDist (μ t).val ν.val) atTop (𝓝 0))
    (g : α → ℝ) (hg : Measurable g) (hg₀ : ∀ a, 0 ≤ g a)
    (X : ℕ → Ω → ℝ) (hX : ∀ t, Integrable (X t) P)
    (hmap : ∀ t, P.map (X t) = (μ t).val.map g)
    (R : Ω → ℝ) (hR : Integrable R P) (hR₀ : ∀ᵐ ω ∂P, 0 ≤ R ω)
    (hdom : ∀ᶠ t in atTop, ∃ Rₜ : Ω → ℝ,
      IdentDistrib Rₜ R P P ∧ ∀ᵐ ω ∂P, X t ω ≤ Rₜ ω) :
    Integrable g ν.val ∧
      Tendsto (fun t => ∫ ω, X t ω ∂P) atTop (𝓝 (∫ a, g a ∂ν.val)) := by
  -- Equality of observable laws also transfers each bounded truncation.
  have hLaw (t : ℕ) : IdentDistrib (X t) g P (μ t).val :=
    ⟨(hX t).aemeasurable, hg.aemeasurable, hmap t⟩
  have hCutLaw (t n : ℕ) :
      IdentDistrib (fun ω => min (X t ω) (n : ℝ)) (fun a => min (g a) (n : ℝ)) P (μ t).val :=
    (hLaw t).comp (measurable_id.min measurable_const)
  have hCut₀ (n : ℕ) (a : α) : 0 ≤ min (g a) (n : ℝ) :=
    le_min (hg₀ a) (Nat.cast_nonneg n)
  have hCutInt (ρ : ProbabilityMeasure α) (n : ℕ) :
      Integrable (fun a => min (g a) (n : ℝ)) ρ.val := by
    have : IsProbabilityMeasure ρ.val := ρ.property
    refine Integrable.of_bound (hg.min measurable_const).aestronglyMeasurable n ?_
    exact ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hCut₀ n a)]
      exact min_le_right _ _
  -- For a fixed cutoff, the layer-cake estimate tends to zero by total variation.
  have hCutLimit (n : ℕ) :
      Tendsto (fun t => ∫ ω, min (X t ω) (n : ℝ) ∂P) atTop
        (𝓝 (∫ a, min (g a) (n : ℝ) ∂ν.val)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun t => ((n : ℝ) / 2) * tvDist (μ t).val ν.val)
      (fun _ => dist_nonneg) (fun t => ?_) ?_
    · rw [Real.dist_eq, (hCutLaw t n).integral_eq]
      exact abs_integral_sub_le_tvDist_of_bounded (μ t) ν (hg.min measurable_const) (hCut₀ n)
        (fun _ => min_le_right _ _) (Nat.cast_nonneg n) (hCutInt (μ t) n) (hCutInt ν n)
    · simpa only [mul_zero] using hTV.const_mul ((n : ℝ) / 2)
  -- All stationary truncated moments inherit the same integrable upper bound.
  have hCutBound (n : ℕ) : (∫ a, min (g a) (n : ℝ) ∂ν.val) ≤ ∫ ω, R ω ∂P := by
    apply le_of_tendsto (hCutLimit n)
    filter_upwards [hdom] with t ht
    obtain ⟨Rₜ, hRtLaw, hXRt⟩ := ht
    rw [← hRtLaw.integral_eq]
    exact integral_mono_ae ((hCutLaw t n).integrable_iff.mpr (hCutInt (μ t) n))
      (hRtLaw.integrable_iff.mpr hR) (hXRt.mono fun _ h => (min_le_left _ _).trans h)
  -- The cutoffs increase to g, so monotone convergence proves stationary integrability.
  have hgInt : Integrable g ν.val := by
    have hSup : (fun a => ENNReal.ofReal (g a)) =
        fun a => ⨆ n : ℕ, ENNReal.ofReal (min (g a) (n : ℝ)) := by
      funext a
      obtain ⟨N, hN⟩ := exists_nat_ge (g a)
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      exact le_iSup_of_le N (by rw [min_eq_left hN])
    refine (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (ae_of_all _ hg₀)).1 ?_
    rw [hSup, lintegral_iSup (fun n => (hg.min measurable_const).ennreal_ofReal)
      (fun m n hmn a => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ ω, R ω ∂P))
      ENNReal.ofReal_ne_top (iSup_le fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hCutInt ν n) (ae_of_all _ (hCut₀ n))]
    exact ENNReal.ofReal_le_ofReal (hCutBound n)
  -- Comparing excesses above the cutoff uses the same law of R at every late time.
  have hTailBound (n : ℕ) : ∀ᶠ t in atTop,
      (∫ ω, max (X t ω - (n : ℝ)) 0 ∂P) ≤ ∫ ω, max (R ω - (n : ℝ)) 0 ∂P := by
    filter_upwards [hdom] with t ht
    obtain ⟨Rₜ, hRtLaw, hXRt⟩ := ht
    have hExcessLaw : IdentDistrib (fun ω => max (Rₜ ω - (n : ℝ)) 0)
        (fun ω => max (R ω - (n : ℝ)) 0) P P :=
      hRtLaw.comp ((measurable_id.sub measurable_const).max measurable_const)
    rw [← hExcessLaw.integral_eq]
    exact integral_mono_ae (((hX t).sub (integrable_const _)).pos_part)
      (hExcessLaw.integrable_iff.mpr ((hR.sub (integrable_const _)).pos_part))
      (hXRt.mono fun _ h => max_le_max_right _ (sub_le_sub_right h _))
  -- Choose one cutoff for both tails, then take time large for that cutoff.
  refine ⟨hgInt, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have hε₃ : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨n, hRn, hgn⟩ :=
    (((tendsto_integral_tail hR hR₀).eventually_lt_const hε₃).and
      ((tendsto_integral_tail hgInt (ae_of_all _ hg₀)).eventually_lt_const hε₃)).exists
  filter_upwards [hTailBound n, Metric.tendsto_nhds.1 (hCutLimit n) (ε / 3) hε₃] with t ht htn
  have hLeft := dist_integral_integral_min (hX t) n
    ((hCutLaw t n).integrable_iff.mpr (hCutInt (μ t) n))
  have hRight := dist_integral_integral_min hgInt n (hCutInt ν n)
  calc
    _ ≤ _ := dist_triangle4 (∫ ω, X t ω ∂P) (∫ ω, min (X t ω) (n : ℝ) ∂P)
      (∫ a, min (g a) (n : ℝ) ∂ν.val) (∫ a, g a ∂ν.val)
    _ < ε := by
      rw [hLeft, dist_comm (∫ a, min (g a) (n : ℝ) ∂ν.val), hRight]
      linarith only [ht.trans_lt hRn, htn, hgn]

end VarianceBound.GrowthRoughness
