module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Integral.Layercake
import VarianceBound.GrowthRoughness.Proofs.ProbabilityTV
import VarianceBound.GrowthRoughness.Proofs.ProbabilityTVLimit
import VarianceBound.GrowthRoughness.Proofs.ResetCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- Applying r steps and then t steps gives the law at time r + t in `thm:stat(a)`. -/
private theorem lawAt_add {D : ℕ+} {L : TorusSize} {f : ℝ → ℝ}
    (hf : LogConcaveDensity f) (ν : ProbabilityMeasure (CenteredProfile D L)) (r t : ℕ) :
    lawAt f hf (lawAt f hf ν r) t = lawAt f hf ν (r + t) := by
  induction t with
  | zero => rw [Nat.add_zero, lawAt]
  | succ t ih =>
    apply ProbabilityMeasure.toMeasure_injective
    change (lawAt f hf (lawAt f hf ν r) t).val.bind (transitionKernel D L f hf) =
      (lawAt f hf ν (r + t)).val.bind (transitionKernel D L f hf)
    rw [ih]

/-- Layer cake gives the bound for tests valued in [0,1] used in `thm:stat(a)`. -/
private theorem abs_integral_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) {g : α → ℝ} (hg : Measurable g)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1) :
    Integrable g μ.val ∧ Integrable g ν.val ∧
      |(∫ x, g x ∂μ.val) - ∫ x, g x ∂ν.val| ≤ tvDist μ.val ν.val / 2 := by
  let A (c : ℝ) : Set α := {x | c ≤ g x}
  let I := Set.Ioc (0 : ℝ) 1
  have hA (c : ℝ) : MeasurableSet (A c) := measurableSet_le measurable_const hg
  have hgInt (ρ : ProbabilityMeasure α) : Integrable g ρ.val := by
    let : IsProbabilityMeasure ρ.val := ρ.property
    exact Integrable.of_mem_Icc 0 1 hg.aemeasurable (ae_of_all _ fun x => ⟨hg₀ x, hg₁ x⟩)
  -- Apply bounded layer cake on (0,1] and record integrability of the level-set masses.
  have hLayer (ρ : ProbabilityMeasure α) :
      IntegrableOn (fun c => ρ.val.real (A c)) I ∧
      (∫ x, g x ∂ρ.val) = ∫ c in I, ρ.val.real (A c) := by
    let : IsProbabilityMeasure ρ.val := ρ.property
    have hAnti : Antitone (fun c => ρ.val (A c)) :=
      fun _ _ hcd => measure_mono (fun _ hd => hcd.trans hd)
    exact ⟨Integrable.of_mem_Icc 0 1 hAnti.measurable.ennreal_toReal.aemeasurable
      (ae_of_all _ fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩),
      (hgInt ρ).integral_eq_integral_Ioc_meas_le (ae_of_all _ hg₀) (ae_of_all _ hg₁)⟩
  -- TVSET bounds each level-set difference by half the total variation distance.
  let : IsProbabilityMeasure μ.val := μ.property
  let : IsProbabilityMeasure ν.val := ν.property
  let d (s : {s : Set α // MeasurableSet s}) : ℝ := |μ.val.real s.val - ν.val.real s.val|
  have hBounded : BddAbove (Set.range d) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.2
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
        (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  have hEvent (c : ℝ) : |μ.val.real (A c) - ν.val.real (A c)| ≤ tvDist μ.val ν.val / 2 := by
    rw [tvDist_eq_two_iSup_event, mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num)]
    exact le_ciSup hBounded ⟨A c, hA c⟩
  -- Integrate the uniform bound over an interval of length one.
  obtain ⟨hμInt, hμLayer⟩ := hLayer μ
  obtain ⟨hνInt, hνLayer⟩ := hLayer ν
  refine ⟨hgInt μ, hgInt ν, ?_⟩
  rw [hμLayer, hνLayer, ← integral_sub hμInt hνInt]
  calc
    _ ≤ ∫ c in I, |μ.val.real (A c) - ν.val.real (A c)| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in I, tvDist μ.val ν.val / 2 :=
      integral_mono (hμInt.sub hνInt).abs (integrable_const _) hEvent
    _ = tvDist μ.val ν.val / 2 := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num

/-- In `thm:stat(a)` the Markov transition contracts TV, by TVSET and layer cake. -/
private theorem tvDist_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Kernel α β) [IsMarkovKernel P] (μ ν : ProbabilityMeasure α) :
    tvDist (μ.val.bind P) (ν.val.bind P) ≤ tvDist μ.val ν.val := by
  let μP : ProbabilityMeasure β := ⟨μ.val.bind P, by
    let : IsProbabilityMeasure μ.val := μ.property
    exact isProbabilityMeasure_bind P.measurable.aemeasurable (ae_of_all _ fun _ => inferInstance)⟩
  let νP : ProbabilityMeasure β := ⟨ν.val.bind P, by
    let : IsProbabilityMeasure ν.val := ν.property
    exact isProbabilityMeasure_bind P.measurable.aemeasurable (ae_of_all _ fun _ => inferInstance)⟩
  -- On each measurable event B the new mass is the integral of P(x,B).
  have hEvent (B : Set β) (hB : MeasurableSet B) :
      |μP.val.real B - νP.val.real B| ≤ tvDist μ.val ν.val / 2 := by
    have hMeas : Measurable (fun x => P x B) := P.measurable_coe hB
    have hEval (ρ : ProbabilityMeasure α) :
        (ρ.val.bind P).real B = ∫ x, (P x B).toReal ∂ρ.val := by
      change (ρ.val.bind P B).toReal = _
      rw [Measure.bind_apply hB P.measurable.aemeasurable,
        integral_toReal hMeas.aemeasurable (ae_of_all _ fun x => measure_lt_top (P x) B)]
    change |(μ.val.bind P).real B - (ν.val.bind P).real B| ≤ _
    rw [hEval μ, hEval ν]
    exact (abs_integral_sub_le_tvDist μ ν hMeas.ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg)
      (fun x => measureReal_le_one (μ := P x) (s := B))).2.2
  -- Take the supremum over events and restore the TVSET factor of two.
  have hSup : (⨆ B : {s : Set β // MeasurableSet s}, |μP.val.real B.val - νP.val.real B.val|) ≤
      tvDist μ.val ν.val / 2 :=
    ciSup_le (f := fun B : {s : Set β // MeasurableSet s} => |μP.val.real B.val - νP.val.real B.val|)
      (fun B => hEvent B.val B.property)
  change tvDist μP.val νP.val ≤ _
  rw [tvDist_eq_two_iSup_event μP νP]
  calc
    _ ≤ 2 * (tvDist μ.val ν.val / 2) := mul_le_mul_of_nonneg_left hSup zero_le_two
    _ = _ := by ring

/-- A measurable change of carrier preserves the TV distance in `thm:stat(a)`. -/
private theorem tvDist_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : ProbabilityMeasure α) :
    tvDist (μ.map e).val (ν.map e).val = tvDist μ.val ν.val := by
  let preimage (B : {s : Set β // MeasurableSet s}) : {s : Set α // MeasurableSet s} :=
    ⟨e ⁻¹' B.val, e.measurable B.property⟩
  have hSurj : Function.Surjective preimage := by
    intro A
    exact ⟨⟨e.symm ⁻¹' A.val, e.symm.measurable A.property⟩,
      Subtype.ext (e.symm.symm_preimage_preimage A.val)⟩
  have hMass (ρ : ProbabilityMeasure α) (B : {s : Set β // MeasurableSet s}) :
      (ρ.map e).val.real B.val = ρ.val.real (preimage B).val :=
    congrArg ENNReal.toReal (ρ.map_apply' e.measurable.aemeasurable B.property)
  rw [tvDist_eq_two_iSup_event (μ.map e) (ν.map e), tvDist_eq_two_iSup_event μ ν]
  apply congrArg (fun r : ℝ => 2 * r)
  simp_rw [hMass]
  let d (A : {s : Set α // MeasurableSet s}) := |μ.val.real A.val - ν.val.real A.val|
  change sSup (Set.range (d ∘ preimage)) = sSup (Set.range d)
  rw [hSurj.range_comp]

set_option linter.unusedVariables false in
/-- In `thm:stat(a)`, the invariant probability law is unique and attracts every initial law.
This core uses `lawAt_coupling_bound` for the common reset and
`exists_probability_tv_limit` for the probability limit. -/
theorem stationary_law_provider_of_deps
    (h_lawAt_coupling_bound : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f),
      ∃ p : ℝ, p ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∀ (μ ν : ProbabilityMeasure (CenteredProfile D L)) (t : ℕ),
          tvDist (lawAt f hf μ t).val (lawAt f hf ν t).val ≤
            2 * (1 - p) ^ (t / (2 * (diameterSteps D L).val)))
    (h_exists_probability_tv_limit : ∀ {α : Type*} [MeasurableSpace α]
      (μ : ℕ → ProbabilityMeasure α)
      (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        tvDist (μ m).val (μ n).val < ε),
      ∃ ν : ProbabilityMeasure α,
        Tendsto (fun n => tvDist (μ n).val ν.val) atTop (𝓝 0))
    (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    (∃! μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ) ∧
    (∀ μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ →
      ∀ ν : ProbabilityMeasure (CenteredProfile D L),
        Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)) := by
  -- The single reset probability in contract gives geometric decay along the block index.
  obtain ⟨p, hp, hCouple⟩ := h_lawAt_coupling_bound D L f hf
  let b := 2 * (diameterSteps D L).val
  have hb : b ≠ 0 := (Nat.mul_pos (by decide) (diameterSteps D L).property).ne'
  have hDecay : Tendsto (fun t : ℕ => 2 * (1 - p) ^ (t / b)) atTop (𝓝 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hp.2) (sub_lt_self (1 : ℝ) hp.1)
    simpa only [mul_zero, Function.comp_apply] using
      (hPow.comp (Nat.tendsto_div_const_atTop hb)).const_mul (2 : ℝ)
  -- Compare the chosen initial law with its r-step iterate, uniformly in r.
  let ν₀ : ProbabilityMeasure (CenteredProfile D L) :=
    ⟨Measure.dirac ⟨0, rfl⟩, Measure.dirac.isProbabilityMeasure⟩
  let μt := lawAt f hf ν₀
  have hOrdered (m n : ℕ) (hmn : m ≤ n) :
      tvDist (μt m).val (μt n).val ≤ 2 * (1 - p) ^ (m / b) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hIter : μt (m + r) = lawAt f hf (μt r) m := by
      rw [Nat.add_comm m r]
      exact (lawAt_add hf ν₀ r m).symm
    rw [hIter]
    exact hCouple ν₀ (μt r) m
  have hCauchy (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → tvDist (μt m).val (μt n).val < ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hDecay.eventually_lt_const hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · exact (hOrdered m n hmn).trans_lt (hN m hm)
    · rw [tvDist_comm]
      exact (hOrdered n m hnm).trans_lt (hN n hn)
  -- Transport the Cauchy sequence to the universe of TVLIMIT and bring its limit back.
  let e : CenteredProfile D L ≃ᵐ ULift (CenteredProfile D L) := MeasurableEquiv.ulift.symm
  obtain ⟨μUp, hLimitUp⟩ := h_exists_probability_tv_limit (fun t => (μt t).map e) (by
    simpa only [tvDist_map_equiv] using hCauchy)
  let μ := μUp.map e.symm
  have hLimit : Tendsto (fun t => tvDist (μt t).val μ.val) atTop (𝓝 0) := by
    have hBack (t : ℕ) : ((μt t).map e).map e.symm = μt t :=
      ProbabilityMeasure.toMeasure_injective (MeasurableEquiv.map_symm_map e)
    refine hLimitUp.congr' (Eventually.of_forall fun t => ?_)
    calc
      _ = tvDist (((μt t).map e).map e.symm).val μ.val :=
        (tvDist_map_equiv e.symm _ _).symm
      _ = _ := by rw [hBack]
  -- Contraction compares μP with the shifted iterates, which still converge to μ.
  have hShift : Tendsto (fun t => tvDist (μt (t + 1)).val μ.val) atTop (𝓝 0) :=
    hLimit.comp (tendsto_add_atTop_nat 1)
  have hInvariantBound (t : ℕ) :
      tvDist (lawAt f hf μ 1).val μ.val ≤
        tvDist (μt t).val μ.val + tvDist (μt (t + 1)).val μ.val := by
    have hIter : lawAt f hf (μt t) 1 = μt (t + 1) := lawAt_add hf ν₀ t 1
    let : IsProbabilityMeasure (μt (t + 1)).val := (μt (t + 1)).property
    calc
      _ ≤ tvDist (lawAt f hf μ 1).val (μt (t + 1)).val +
          tvDist (μt (t + 1)).val μ.val := tvDist_triangle _ _ _
      _ ≤ _ := by
        let : IsMarkovKernel (transitionKernel D L f hf) := transitionKernel_markov D L f hf
        have hContract : tvDist (lawAt f hf μ 1).val (lawAt f hf (μt t) 1).val ≤
            tvDist μ.val (μt t).val := tvDist_bind_le (transitionKernel D L f hf) μ (μt t)
        rw [hIter, tvDist_comm μ.val (μt t).val] at hContract
        exact add_le_add_left hContract _
  have hSum : Tendsto (fun t =>
      tvDist (μt t).val μ.val + tvDist (μt (t + 1)).val μ.val) atTop (𝓝 0) := by
    simpa only [add_zero] using hLimit.add hShift
  have hStationary : IsStationary f hf μ := by
    change lawAt f hf μ 1 = μ
    apply ProbabilityMeasure.toMeasure_injective
    exact tvDist_eq_zero_iff.mp (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hSum hInvariantBound) tvDist_nonneg)
  -- An invariant law is fixed at all times, so coupling to it gives attraction.
  have hFixed (ρ : ProbabilityMeasure (CenteredProfile D L)) (hρ : IsStationary f hf ρ)
      (t : ℕ) : lawAt f hf ρ t = ρ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← lawAt_add hf ρ t 1, ih]
      exact hρ
  have hAttract (ρ : ProbabilityMeasure (CenteredProfile D L)) (hρ : IsStationary f hf ρ)
      (ν : ProbabilityMeasure (CenteredProfile D L)) :
      Tendsto (fun t => tvDist (lawAt f hf ν t).val ρ.val) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => tvDist_nonneg) (fun t => ?_) hDecay
    rw [← hFixed ρ hρ t]
    exact hCouple ν ρ t
  -- Starting from another invariant law makes that convergent TV distance constant.
  refine ⟨⟨μ, hStationary, fun ρ hρ => ?_⟩, hAttract⟩
  have hConst : Tendsto (fun _ : ℕ => tvDist ρ.val μ.val) atTop (𝓝 0) := by
    simpa only [hFixed ρ hρ] using hAttract μ hStationary ρ
  exact ProbabilityMeasure.toMeasure_injective
    (tvDist_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hConst))

/-- In `thm:stat(a)`, the unique stationary law attracts every initial law in total variation. -/
theorem stationary_law_provider (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    (∃! μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ) ∧
    (∀ μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ →
      ∀ ν : ProbabilityMeasure (CenteredProfile D L),
        Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)) :=
  stationary_law_provider_of_deps.{0} lawAt_coupling_bound exists_probability_tv_limit D L f hf

end VarianceBound.GrowthRoughness
