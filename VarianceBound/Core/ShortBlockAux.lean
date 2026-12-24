module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import VarianceBound.Common.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import VarianceBound.Analysis.LogConcavity
import VarianceBound.Core.SegmentTailAux
import VarianceBound.Core.Survival

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {f : ℝ → ℝ}

private theorem log_concave_on (hf : OpenDensity f) :
    ConcaveOn ℝ {x | 0 < f x} (Real.log ∘ f) := by
  apply ((lc_log hf.1.2.1).mp ?_).2
  intro x y a b ha hb hab
  have h : b = 1 - a := by linarith
  subst b
  simp only [Function.comp_apply, smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (hf.1.2.1 _) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (hf.1.2.1 _) hb.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.1.2.1 _) _)]
  exact ENNReal.ofReal_le_ofReal (hf.1.2.2.2.2 x y a ha (by linarith))

private theorem locallyLipschitz_density (hf : OpenDensity f) :
    LocallyLipschitzOn {x | 0 < f x} f := by
  have hlog := (log_concave_on hf).locallyLipschitzOn hf.2
  have hexp : LocallyLipschitz Real.exp := locallyLipschitzOn_univ.mp
    ((Real.contDiff_exp.contDiffOn : ContDiffOn ℝ 1 Real.exp univ).locallyLipschitzOn
      convex_univ)
  apply locallyLipschitzOn_iff_restrict.mpr
  convert hexp.comp hlog.restrict using 1
  funext x
  exact (Real.exp_log x.property).symm

private theorem normalized_le_one (hf : Normalized f) (x : ℝ) : f x ≤ 1 := by
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), f y ≤ 1 := by
    have h := ENNReal.ae_le_essSup (μ := volume) (ENNReal.ofReal ∘ f)
    change ∀ᵐ y ∂(volume : Measure ℝ), ENNReal.ofReal (f y) ≤ densityNorm _ at h
    rw [hf.2] at h
    filter_upwards [h] with y hy
    exact ENNReal.ofReal_le_one.mp hy
  by_contra! hx
  have hcx := (locallyLipschitz_density hf.1).continuousOn.continuousAt
    (hf.1.2.mem_nhds (zero_lt_one.trans hx))
  have hpos : {y | 1 < f y} ∈ 𝓝 x := hcx (Ioi_mem_nhds hx)
  exact (measure_pos_of_mem_nhds volume hpos).ne' (by simpa only [ae_iff, not_le] using hae)

variable [Fact (LogConcaveDensity f)]

/-- The survival probability is the integral of the density on the upper tail.
This restates the equality in the private `Q_eq_tail_integral` from `VarianceBound.Core.Survival`. -/
private theorem Q_tail (hf : OpenDensity f) (x : ℝ) :
    Q f x = ∫ y in Ioi x, f y := by
  change ((volume.withDensity (ENNReal.ofReal ∘ f)) (Ioi x)).toReal = _
  rw [withDensity_apply _ measurableSet_Ioi, Function.comp_def,
    ← ofReal_integral_eq_lintegral_ofReal hf.1.2.2.1.integrableOn (ae_of_all _ hf.1.2.1),
    ENNReal.toReal_ofReal (integral_nonneg hf.1.2.1)]

private theorem hasDerivAt_Q (hf : OpenDensity f) {x : ℝ} (hx : 0 < f x) :
    HasDerivAt (Q f) (-f x) x := by
  have hint := hf.1.2.2.1
  have hd := intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable (a := x)
    (b := x)) (hint.1.stronglyMeasurableAtFilter)
    ((locallyLipschitz_density hf).continuousOn.continuousAt (hf.2.mem_nhds hx))
  convert hd.const_sub (Q f x) using 1
  funext y
  rw [Q_tail hf x, Q_tail hf y, ← intervalIntegral.integral_Ioi_sub_Ioi'
    hint.integrableOn hint.integrableOn]
  ring

private theorem contDiffOn_Q (hf : OpenDensity f) :
    ContDiffOn ℝ 1 (Q f) {x | 0 < f x} := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen hf.2]
  refine ⟨fun x hx => (hasDerivAt_Q hf hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (locallyLipschitz_density hf).continuousOn.neg.congr
    (fun _ hx => (hasDerivAt_Q hf hx).deriv)

private theorem compact_section_ibp (hf : Normalized f) {l r a τ : ℝ} (hlr : l ≤ r)
    (hs : Icc l r ⊆ {x | 0 < f x}) (ha : 0 ≤ a) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (h01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hright : Integrable (fun x => f x * (2 / (Q f x + a + τ)))) :
    (∫ x in Icc l r, f x * (Q f x / (Q f x + a + τ) * deriv ψ x)) ≤
      Q f r / τ + ∫ x in Icc l r, f x * (2 / (Q f x + a + τ)) := by
  let R := fun x => Q f x + a + τ
  let u := fun x => Q f x / R x
  have hR (x : ℝ) : 0 < R x := by
    dsimp [R]
    linarith [show 0 ≤ Q f x from measureReal_nonneg]
  have hlog := (log_concave_on hf.1).locallyLipschitzOn hf.1.2
  obtain ⟨_, hlogLip⟩ := (hlog.mono hs).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨_, hfLip⟩ :=
    ((locallyLipschitz_density hf.1).mono hs).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hACLog : AbsolutelyContinuousOnInterval (Real.log ∘ f) l r :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hlr])
  have hACf : AbsolutelyContinuousOnInterval f l r := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rwa [uIcc_of_le hlr]
  have hq : ContDiffOn ℝ 1 (Q f) (Icc l r) := (contDiffOn_Q hf.1).mono hs
  have hu : ContDiffOn ℝ 1 u (Icc l r) :=
    hq.div ((hq.add contDiffOn_const).add contDiffOn_const) (fun x _ => (hR x).ne')
  have hACu : AbsolutelyContinuousOnInterval u l r := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le hlr]
  have hACψ : AbsolutelyContinuousOnInterval ψ l r :=
    hψ.contDiffOn.absolutelyContinuousOnInterval
  have hAC := hACf.fun_mul hACu
  -- Bound the interior term at points where the log-density has a derivative.
  have hderiv : ∀ᵐ x ∂(volume.restrict (Icc l r)),
      -(deriv (fun y => f y * u y) x * ψ x) ≤ f x * (2 / R x) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hACLog.ae_differentiableAt] with x hx hxI
    have hxd := (hx (by rwa [uIcc_of_le hlr])).hasDerivAt
    have hfx := hs hxI
    have hfd : HasDerivAt f (f x * deriv (Real.log ∘ f) x) x := by
      have hexp := (Real.hasDerivAt_exp (Real.log (f x))).comp x hxd
      rw [Real.exp_log hfx] at hexp
      exact hexp.congr_of_eventuallyEq (by
        filter_upwards [hf.1.2.mem_nhds hfx] with y hy
        exact (Real.exp_log hy).symm)
    have hQd := hasDerivAt_Q hf.1 hfx
    have hUd : HasDerivAt u (-f x / R x + Q f x * f x / (R x)^2) x := by
      convert hQd.div ((hQd.add_const a).add_const τ) (hR x).ne' using 1
      dsimp [R]
      field_simp [(show Q f x + a + τ ≠ 0 from (hR x).ne')]
      ring
    have hlogBound := survival_log_deriv hf.1 hfx hxd
    have hfCap := normalized_le_one hf x
    have hterm₁ : -(u x * deriv (Real.log ∘ f) x) ≤ 1 / R x := by
      calc
        _ = (-(Q f x) * deriv (Real.log ∘ f) x) / R x := by dsimp [u]; ring
        _ ≤ 1 / R x := div_le_div_of_nonneg_right (hlogBound.trans hfCap) (hR x).le
    have hterm₂ : -(-f x / R x + Q f x * f x / (R x)^2) ≤ 1 / R x := by
      have hnonneg := div_nonneg (mul_nonneg (show 0 ≤ Q f x from measureReal_nonneg) hfx.le)
        (sq_nonneg (R x))
      have hle := div_le_div_of_nonneg_right hfCap (hR x).le
      rw [neg_div]
      linarith
    have hbound : -deriv (fun y => f y * u y) x ≤ f x * (2 / R x) := by
      change -deriv (f * u) x ≤ _
      rw [(hfd.mul hUd).deriv]
      calc
        _ = f x * (-(u x * deriv (Real.log ∘ f) x) +
            -(-f x / R x + Q f x * f x / (R x)^2)) := by ring
        _ ≤ f x * (2 / R x) := by
          apply mul_le_mul_of_nonneg_left _ hfx.le
          rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
          exact add_le_add hterm₁ hterm₂
    rw [← neg_mul]
    exact (mul_le_mul_of_nonneg_right hbound (h01 x).1).trans
      (mul_le_of_le_one_right (mul_nonneg hfx.le (div_nonneg (by norm_num) (hR x).le)) (h01 x).2)
  have hIntDeriv : IntervalIntegrable (fun x => -(deriv (fun y => f y * u y) x * ψ x))
      volume l r :=
    (hAC.intervalIntegrable_deriv.mul_continuousOn hACψ.continuousOn).neg
  have hInterior := intervalIntegral.integral_mono_ae_restrict hlr hIntDeriv
    (hright.intervalIntegrable (a := l) (b := r)) hderiv
  -- The lower endpoint contributes a nonpositive term, and Q controls the upper one.
  have hLo : 0 ≤ f l * u l * ψ l :=
    mul_nonneg (mul_nonneg (hf.1.1.2.1 _) (div_nonneg measureReal_nonneg (hR l).le))
      (h01 l).1
  have hHi : f r * u r * ψ r ≤ Q f r / τ := by
    have hu0 : 0 ≤ u r := div_nonneg measureReal_nonneg (hR r).le
    calc
      _ ≤ u r := (mul_le_of_le_one_right (mul_nonneg (hf.1.1.2.1 _) hu0) (h01 r).2).trans
        (mul_le_of_le_one_left hu0 (normalized_le_one hf r))
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (show 0 ≤ Q f r from measureReal_nonneg) hτ
        dsimp [R]
        linarith [show 0 ≤ Q f r from measureReal_nonneg]
  have hibp := hAC.integral_mul_deriv_eq_deriv_mul hACψ
  simp only [intervalIntegral.integral_of_le hlr, setIntegral_congr_set Ioc_ae_eq_Icc] at hibp ⊢
  simp_rw [← mul_assoc]
  change (∫ x in Icc l r, (f x * u x) * deriv ψ x) ≤ _
  rw [hibp]
  simp only [intervalIntegral.integral_of_le hlr,
    setIntegral_congr_set Ioc_ae_eq_Icc, integral_neg] at hInterior
  linarith

private theorem compact_section_exhaustion {S : Set ℝ} (ho : IsOpen S)
    (hord : S.OrdConnected) (hne : S.Nonempty) :
    ∃ l r : ℕ → ℝ, (∀ k, l k ≤ r k) ∧ (∀ k, Icc (l k) (r k) ⊆ S) ∧
      Monotone (fun k => Icc (l k) (r k)) ∧ (⋃ k, Icc (l k) (r k)) = S := by
  obtain ⟨x, hx⟩ := hne
  let : LocallyCompactSpace S := ho.locallyCompactSpace
  let K := CompactExhaustion.choice S
  let C (k : ℕ) := insert x (Subtype.val '' K k)
  have hC (k : ℕ) : IsCompact (C k) := ((K.isCompact k).image continuous_subtypeVal).insert _
  have hneC (k : ℕ) : (C k).Nonempty := ⟨x, mem_insert _ _⟩
  have hCS (k : ℕ) : C k ⊆ S := by
    rintro z (rfl | ⟨v, _, rfl⟩)
    · exact hx
    · exact v.property
  have hCm : Monotone C := fun i j hij => insert_subset_insert (image_mono (K.subset hij))
  let l (k : ℕ) := sInf (C k)
  let r (k : ℕ) := sSup (C k)
  have hl k := (hC k).sInf_mem (hneC k)
  have hr k := (hC k).sSup_mem (hneC k)
  have hinterval (k : ℕ) : C k ⊆ Icc (l k) (r k) :=
    fun _ hz => ⟨csInf_le (hC k).bddBelow hz, le_csSup (hC k).bddAbove hz⟩
  have hsub (k : ℕ) : Icc (l k) (r k) ⊆ S := hord.out (hCS k (hl k)) (hCS k (hr k))
  refine ⟨l, r, fun k => (hinterval k (hl k)).2, hsub, ?_, ?_⟩
  · exact fun i j hij => Icc_subset_Icc ((hinterval j (hCm hij (hl i))).1)
      ((hinterval j (hCm hij (hr i))).2)
  · refine Subset.antisymm (iUnion_subset hsub) fun z hz => ?_
    obtain ⟨k, hk⟩ := K.exists_mem ⟨z, hz⟩
    exact mem_iUnion.mpr ⟨k, hinterval k (mem_insert_of_mem _ ⟨⟨z, hz⟩, hk, rfl⟩)⟩

/-- In `eq:small`, integration by parts on the compact interior truncations of a
feasible section bounds the regularized test derivative by the survival majorant. -/
theorem shortBlock_section_bound (hf : Normalized f) {S : Set ℝ} (ho : IsOpen S)
    (hord : S.OrdConnected) (hS : S ⊆ {x | 0 < f x})
    (hup : ∀ x ∈ S, ∀ y ≥ x, 0 < f y → y ∈ S)
    {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (h01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (hC : ∃ C, ∀ x, ‖deriv ψ x‖ ≤ C) :
    (∫ x in S, Q f x / (Q f x + a + τ) * deriv ψ x ∂μf f) ≤
      ∫ x in S, 2 / (Q f x + a + τ) ∂μf f := by
  obtain ⟨C, hC⟩ := hC
  let g := fun x => Q f x / (Q f x + a + τ) * deriv ψ x
  let k := fun x => (2 : ℝ) / (Q f x + a + τ)
  have hmQ : Measurable (Q f) := measurable_Q
  have hR (x : ℝ) : τ ≤ Q f x + a + τ := by
    linarith [show 0 ≤ Q f x from measureReal_nonneg]
  have hgM : Measurable g := (hmQ.div ((hmQ.add_const a).add_const τ)).mul
    (hψ.continuous_deriv (by decide)).measurable
  have hkM : Measurable k := measurable_const.div ((hmQ.add_const a).add_const τ)
  have hgI : Integrable g (μf f) := by
    apply Integrable.of_bound hgM.aestronglyMeasurable C
    exact ae_of_all _ fun x => by
      have hq : 0 ≤ Q f x := measureReal_nonneg
      have hden := hτ.trans_le (hR x)
      rw [show g x = _ from rfl, norm_mul, Real.norm_of_nonneg (div_nonneg hq hden.le)]
      have hu : Q f x / (Q f x + a + τ) ≤ 1 := (div_le_one hden).mpr (by linarith)
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hC x)
  have hkI : Integrable k (μf f) := by
    apply Integrable.of_bound hkM.aestronglyMeasurable (2 / τ)
    exact ae_of_all _ fun x => by
      rw [show k x = _ from rfl,
        Real.norm_of_nonneg (div_nonneg (by norm_num) (hτ.trans_le (hR x)).le)]
      exact div_le_div_of_nonneg_left (by norm_num) hτ (hR x)
  by_cases he : S.Nonempty
  · have hm : Measurable (ENNReal.ofReal ∘ f) := hf.1.1.1.ennreal_ofReal
    have htop : ∀ᵐ x ∂(volume : Measure ℝ), (ENNReal.ofReal ∘ f) x < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have hconvert (v : ℝ → ℝ) (hv : Integrable v (μf f)) :
        Integrable (fun x => f x * v x) :=
      ((integrable_withDensity_iff_integrable_smul' hm htop).mp hv).congr
        (ae_of_all _ fun x => by simp [ENNReal.toReal_ofReal (hf.1.1.2.1 x), smul_eq_mul])
    have hg := hconvert g hgI
    have hk := hconvert k hkI
    have hset (v : ℝ → ℝ) :
        (∫ x in S, v x ∂μf f) = ∫ x in S, f x * v x := by
      rw [μf, setIntegral_withDensity_eq_setIntegral_toReal_smul hm (ae_restrict_of_ae htop) _ ho.measurableSet]
      simp [ENNReal.toReal_ofReal (hf.1.1.2.1 _), smul_eq_mul]
    rw [hset g, hset k]
    obtain ⟨l, r, hlr, hsub, hmono, hUnion⟩ := compact_section_exhaustion ho hord he
    let J (j : ℕ) := Icc (l j) (r j)
    have hlim (v : ℝ → ℝ) (hv : Integrable v) :
        Tendsto (fun j => ∫ x in J j, v x) atTop (𝓝 (∫ x in S, v x)) := by
      rw [← hUnion]
      exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hmono hv.integrableOn
    -- The upper tail equals the part of the feasible section above the cutoff.
    have htail (j : ℕ) : Q f (r j) ≤ (∫ x in S, f x) - ∫ x in J j, f x := by
      have hrS : r j ∈ S := hsub j ⟨hlr j, le_rfl⟩
      have heq : Q f (r j) = ∫ x in S ∩ Ioi (r j), f x := by
        rw [Q_tail hf.1, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator (ho.measurableSet.inter measurableSet_Ioi)]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          by_cases hx : x ∈ Ioi (r j)
          · by_cases hfx : 0 < f x
            · simp [hx, hup _ hrS _ (le_of_lt hx) hfx]
            · have hz : f x = 0 := le_antisymm (le_of_not_gt hfx) (hf.1.1.2.1 x)
              rw [Set.indicator_apply_eq_zero.mpr (fun _ => hz),
                Set.indicator_apply_eq_zero.mpr (fun _ => hz)]
          · simp [hx]
      rw [heq, le_sub_iff_add_le, add_comm, ← setIntegral_union
        (show Disjoint (J j) (S ∩ Ioi (r j)) from disjoint_left.mpr
          fun _ hx hy => (not_lt_of_ge hx.2) hy.2)
        (ho.measurableSet.inter measurableSet_Ioi) hf.1.1.2.2.1.integrableOn
        hf.1.1.2.2.1.integrableOn]
      exact setIntegral_mono_set hf.1.1.2.2.1.integrableOn
        (ae_of_all _ hf.1.1.2.1)
        (ae_of_all _ (union_subset (hsub j) inter_subset_left))
    have htailLim : Tendsto (fun j => Q f (r j)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => measureReal_nonneg) htail (by
        simpa only [sub_self] using (hlim f hf.1.1.2.2.1).const_sub (∫ x in S, f x))
    -- The compact estimates pass to the limit with the integrable dominators.
    apply le_of_tendsto_of_tendsto (hlim _ hg)
      (by simpa only [zero_div, zero_add] using (htailLim.div_const τ).add (hlim _ hk))
    exact Eventually.of_forall fun j =>
      compact_section_ibp hf (hlr j) ((hsub j).trans hS) ha hτ hψ h01 hk
  · simp [Set.not_nonempty_iff_eq_empty.mp he]

end
end VarianceBound.Fluctuation
