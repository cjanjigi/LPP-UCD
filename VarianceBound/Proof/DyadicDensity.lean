module

public import VarianceBound.Core.Apriori
public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent

import VarianceBound.Core.ParameterChoices
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Core.ConditionalDensity
import VarianceBound.Proofs.Setting.PathFinite

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n}

private theorem strict_cell_selector (hf : Normalized f) (hb : ∃ z, b z ≠ ⊥) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    letI : MeasurableSpace (Option (Cell f b hn)) := ⊤
    ∃ select : W d n → Option (Cell f b hn), Measurable select ∧
      (∀ c, select ⁻¹' {some c} = Strict f b c.val) ∧
      μ f (select ⁻¹' {none}) = 0 := by
  classical
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let : MeasurableSpace (Option (Cell f b hn)) := ⊤
  let select (w : W d n) : Option (Cell f b hn) :=
    if h : ∃ c : Cell f b hn, w ∈ Strict f b c.val then some h.choose else none
  -- Strict score inequalities identify every nonempty label fiber.
  have hfiber (c : Cell f b hn) : select ⁻¹' {some c} = Strict f b c.val := by
    ext w
    change select w = some c ↔ w ∈ Strict f b c.val
    by_cases h : ∃ a : Cell f b hn, w ∈ Strict f b a.val
    · simp only [select, dite_eq_left h, Option.some.injEq]
      refine ⟨fun heq => heq ▸ h.choose_spec, fun hw => ?_⟩
      apply Subtype.ext
      by_contra hne
      exact (not_lt_of_gt (hw.2 _ hne)) (h.choose_spec.2 _ (Ne.symm hne))
    · simp only [select, dite_eq_right h, reduceCtorEq, false_iff]
      exact fun hw => h ⟨c, hw⟩
  have hnone : select ⁻¹' {none} = (⋃ c : Cell f b hn, Strict f b c.val)ᶜ := by
    ext w
    change select w = none ↔ w ∉ ⋃ c : Cell f b hn, Strict f b c.val
    simp only [mem_iUnion, select]
    split <;> simp_all
  have hE (c : Cell f b hn) : MeasurableSet (Strict f b c.val) :=
    (cell_law (hb := hb) hf.1 c).1
  have hselect : Measurable select := measurable_to_countable' fun a => by
    cases a with
    | none => rw [hnone]; exact (MeasurableSet.iUnion hE).compl
    | some c => rw [hfiber]; exact hE c
  -- The residual label has zero box-law mass by the almost-sure strict partition.
  refine ⟨select, hselect, hfiber, ?_⟩
  rw [hnone]
  exact compl_mem_ae_iff.mp
    ((strict_partition (hn := hn) hb hf.1).mono fun _ ⟨c, hc, _⟩ hout =>
      hout (mem_iUnion.mpr ⟨c, hc⟩))

private theorem density_of_cell_mixture [Fact (LogConcaveDensity f)]
    (hf : Normalized f) (hb : ∃ z, b z ≠ ⊥)
    (hmix : (∑ c : Cell f b hn, μ f (Strict f b c.val) • (Pπ c).map (incl c)) = μ f) :
    HasDensityBound (μ f) (Fbox b hb)
      (∑ c : Cell f b hn, μ f (Strict f b c.val) * ENNReal.ofReal (A_D hf.1 c (fullBlock hn))) := by
  let F := Fbox b hb
  let K := ∑ c : Cell f b hn, μ f (Strict f b c.val) * ENNReal.ofReal (A_D hf.1 c (fullBlock hn))
  have hF : Measurable F := by
    let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
    unfold F Fbox
    exact Measurable.iSup fun π =>
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply (π.val.scoredSite i)).add_const _
  -- Apply the conditional cap to each Borel event in the mixture.
  have hdom (H : Set ℝ) (hH : MeasurableSet H) : (μ f).map F H ≤ K * volume H := by
    rw [Measure.map_apply hF hH]
    conv_lhs => rw [← hmix]
    dsimp only [K]
    rw [_root_.sum_apply, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c _
    have hIncl : Measurable (incl c) := measurable_subtypeVal
    rw [smul_apply, smul_eq_mul, mul_assoc, Measure.map_apply hIncl (hF hH)]
    apply mul_le_mul' le_rfl
    have hcap := conditional_cap (hb := hb) hf.1 c
    let Fc : Ωπ c → ℝ := F ∘ incl c
    have hFc : Measurable Fc := hcap.1
    let : HasPDF Fc (Pπ c) volume := hcap.2.1
    change (Pπ c) (Fc ⁻¹' H) ≤ _
    rw [← Measure.map_apply hFc hH, map_eq_setLIntegral_pdf Fc (Pπ c) volume hH,
      ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae
      ((ENNReal.ae_le_essSup _).mono fun _ hx => hx.trans hcap.2.2))
  -- Domination gives absolute continuity and bounds the Lebesgue PDF almost everywhere.
  have hAC : (μ f).map F ≪ (volume : Measure ℝ) :=
    Measure.AbsolutelyContinuous.mk fun H hH hnull =>
      le_antisymm ((hdom H hH).trans_eq (by rw [hnull, mul_zero])) zero_le
  let : IsProbabilityMeasure ((μ f).map F) := inferInstance
  let : HasPDF F (μ f) volume :=
    ⟨hF.aemeasurable, Measure.haveLebesgueDecomposition_of_sigmaFinite _ _, hAC⟩
  refine ⟨hF, inferInstance, essSup_le_of_ae_le K ?_⟩
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_pdf _ _ _)
  intro H hH _
  rw [← map_eq_setLIntegral_pdf _ _ _ hH, setLIntegral_const]
  exact hdom H hH

/-- Markov's inequality and Cauchy–Schwarz for the high-rate event in the dyadic
step of `thm:lc`. The event is covered by the bad cells and the large maximum. -/
private theorem rate_mean_le {ι : Type*} [MeasurableSpace ι] (P : Measure ι)
    [IsProbabilityMeasure P] {A M : ι → ℝ≥0∞} (hA : Measurable A) (hM : Measurable M)
    (hAM : A ≤ M) {B : Set ι} {s t C₂ : ℝ≥0∞}
    (hbad : P B ≤ s^2) (hM₂ : (∫⁻ i, M i ^ (2 : ℕ) ∂P) ≤ C₂)
    (ht₀ : t ≠ 0) (ht_top : t ≠ ⊤) (ht : t⁻¹ = s)
    (hsplit : {i | s ≤ A i} ⊆ B ∪ {i | t ≤ M i}) :
    (∫⁻ i, A i ∂P) ≤ (1 + (1 + C₂)) * s := by
  classical
  let H := {i | s ≤ A i}
  have hH : MeasurableSet H := measurableSet_le measurable_const hA
  -- Apply Markov to the square of the maximum rate.
  have hMarkov : P {i | t ≤ M i} ≤ C₂ * s^2 := by
    calc
      _ ≤ P {i | t^2 ≤ M i ^ (2 : ℕ)} :=
        measure_mono fun i hi =>
          show t ^ (2 : ℕ) ≤ M i ^ (2 : ℕ) from pow_le_pow_left (show t ≤ M i from hi) 2
      _ ≤ (∫⁻ i, M i ^ (2 : ℕ) ∂P) / t^2 :=
        meas_ge_le_lintegral_div (hM.pow_const 2).aemeasurable (pow_ne_zero _ ht₀)
          (ENNReal.pow_ne_top ht_top)
      _ ≤ C₂ * s^2 := by
        rw [div_eq_mul_inv, ENNReal.inv_pow, ht]
        exact mul_le_mul' hM₂ le_rfl
  have htail : P H ≤ (1 + C₂) * s^2 := by
    calc
      _ ≤ P B + P {i | t ≤ M i} := (measure_mono hsplit).trans (measure_union_le _ _)
      _ ≤ s^2 + C₂ * s^2 := add_le_add hbad hMarkov
      _ = _ := by rw [add_mul, one_mul]
  -- The low-rate contribution is at most s. For the high-rate contribution
  -- apply Cauchy–Schwarz to the rate and the event indicator.
  let I := H.indicator (fun _ => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hH
  have hI₂ : (∫⁻ i, I i ^ (2 : ℝ) ∂P) = P H := by
    have hsq : (fun i => I i ^ (2 : ℝ)) = I := by
      funext i
      by_cases hi : i ∈ H <;> simp [I, hi]
    rw [hsq, lintegral_indicator hH, setLIntegral_const, one_mul]
  have hA₂ : (∫⁻ i, A i ^ (2 : ℝ) ∂P) ≤ C₂ := by
    simp only [ENNReal.rpow_two]
    exact (lintegral_mono fun i => pow_le_pow_left (hAM i) 2).trans hM₂
  have hroot (x : ℝ≥0∞) : (x^2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hhigh : (∫⁻ i, (A * I) i ∂P) ≤ (1 + C₂) * s := by
    calc
      _ ≤ (∫⁻ i, A i ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
          (∫⁻ i, I i ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          hA.aemeasurable hI.aemeasurable
      _ ≤ (1 + C₂) ^ (1 / 2 : ℝ) * ((1 + C₂) * s^2) ^ (1 / 2 : ℝ) := by
        rw [hI₂]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hA₂.trans (le_add_self)) (by norm_num))
          (ENNReal.rpow_le_rpow htail (by norm_num))
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hroot, ← mul_assoc,
          ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two, hroot]
  calc
    _ ≤ ∫⁻ i, s + (A * I) i ∂P := by
      apply lintegral_mono
      intro i
      by_cases hi : i ∈ H
      · simpa only [Pi.mul_apply, I, indicator_of_mem hi, mul_one] using
          (le_add_self : A i ≤ s + A i)
      · exact (lt_of_not_ge hi).le.trans le_self_add
    _ = s + ∫⁻ i, (A * I) i ∂P := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ s + (1 + C₂) * s := add_le_add le_rfl hhigh
    _ = _ := by rw [add_mul 1 (1 + C₂) s, one_mul]

/-- The dyadic-length step of `thm:lc` bounds the normalized passage-time density,
using `polynomial_bad_mass` for the common eligibility witness in
`eq:Apriori` and the bad-cell bound from `eq:finalcount`. -/
theorem dyadic_density_of_deps
    (h_polynomial_bad_mass :
      ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
        ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∃ J₀ : ℕ,
          ∃ hA : Apriori d C₀ (2^J₀) C₂, c/(d:ℝ)^2 < 1 ∧
            ∀ (J : ℕ) (hJ : J₀ ≤ J) f (hf : Normalized f) (b : Reward d (2^J))
              (_hb : ∃ z, b z ≠ ⊥),
              badMass hf b C₀ ((hA (2^J) (Nat.pow_le_pow_right Nat.zero_lt_two hJ)).choose)
                (c/(d:ℝ)^2) ≤ ((2^J : ℕ) : ℝ)^(-2 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ (C : ℝ≥0) (J₀ : ℕ),
      ∀ J ≥ J₀, ∀ f (hf : Normalized f) (b : Reward d (2^J)) (hb : ∃ z, b z ≠ ⊥),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        HasDensityBound (μ f) (Fbox b hb)
          ((C : ℝ≥0∞) * ENNReal.ofReal (((2^J : ℕ) : ℝ)^(-decayExponent c d hd))) := by
  classical
  obtain ⟨c, hc, hbudget⟩ := h_polynomial_bad_mass
  refine ⟨c, hc, fun d hd => ?_⟩
  obtain ⟨C₀, C₂, _, _, J₀, hA, hδ, hbudget⟩ := hbudget d hd
  refine ⟨1 + (1 + Real.toNNReal C₂), J₀, ?_⟩
  intro J hJ f hf b hb
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let n := 2^J
  let δ := decayExponent c d hd
  have hδlt : δ < 1 := hδ
  -- Keep the eligibility witness from the parameter choice and the moment bound.
  let hN := Nat.pow_le_pow_right Nat.zero_lt_two hJ
  let he := (hA n hN).choose
  let hn := eligible_pos he
  let CellIndex := Cell f b hn
  let E (a : CellIndex) := Strict f b a.val
  let : MeasurableSpace (Option CellIndex) := ⊤
  obtain ⟨select, hselect, hfiber, hnull⟩ := strict_cell_selector (hn := hn) hf hb
  let P := (μ f).map select
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure ((μ f).map select))
  have hmean (g : Option CellIndex → ℝ≥0∞) :
      (∫⁻ a, g a ∂P) = ∑ a : CellIndex, μ f (E a) * g (some a) := by
    rw [lintegral_fintype, Fintype.sum_option]
    have hPnone : P {none} = 0 :=
      (Measure.map_apply hselect (MeasurableSet.singleton _)).trans hnull
    rw [hPnone, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro a _
    have hPa : P {some a} = μ f (E a) := by
      change (μ f).map select {some a} = μ f (E a)
      rw [Measure.map_apply hselect (MeasurableSet.singleton _), hfiber]
    rw [hPa, mul_comm]
  let A (a : Option CellIndex) := a.elim 0 fun a => ENNReal.ofReal (A_D hf.1 a (fullBlock hn))
  let M (a : Option CellIndex) := a.elim 0 fun a => ENNReal.ofReal (Amax hf.1 a C₀ he)
  have hfull (a : CellIndex) : A_D hf.1 a (fullBlock hn) ≤ Amax hf.1 a C₀ he :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (fullBlock_eligible hn he))
  have hAM : A ≤ M := fun a => by
    cases a with
    | none => exact le_rfl
    | some a => exact ENNReal.ofReal_le_ofReal (hfull a)
  -- The discrete cell law turns the real weighted bound of eq:Apriori into a second moment.
  have hM₂ : (∫⁻ a, M a ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal C₂ := by
    have hpos (a : CellIndex) : 0 ≤ Amax hf.1 a C₀ he :=
      (A_D_pos hf.1 a (fullBlock hn)).le.trans (hfull a)
    calc
      _ = ∑ a : CellIndex, μ f (E a) * ENNReal.ofReal (Amax hf.1 a C₀ he)^2 := hmean _
      _ = ENNReal.ofReal (∑ a : CellIndex, mass (μ f) (E a) * (Amax hf.1 a C₀ he)^2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun a _ =>
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg (Amax hf.1 a C₀ he)))]
        apply Finset.sum_congr rfl
        intro a _
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_pow (hpos a)]
      _ ≤ ENNReal.ofReal C₂ := ENNReal.ofReal_le_ofReal ((hA n hN).choose_spec f hf b hb)
  let s := ENNReal.ofReal ((n : ℝ)^(-δ))
  let t := ENNReal.ofReal ((n : ℝ)^δ)
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hs : 0 < s := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hnPos _)
  have ht₀ : t ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hnPos δ)).ne'
  have ht : t⁻¹ = s := by
    change (ENNReal.ofReal ((n : ℝ)^δ))⁻¹ = ENNReal.ofReal ((n : ℝ)^(-δ))
    rw [Real.rpow_neg hnPos.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hnPos _)]
  -- A high full-block rate either satisfies both bad-cell inequalities or has a large maximum.
  let B : Set (Option CellIndex) :=
    ⋃ a : {a : CellIndex // badCell hf.1 a C₀ he δ}, {some a.val}
  have hsplit : {i | s ≤ A i} ⊆ B ∪ {i | t ≤ M i} := by
    intro a ha
    cases a with
    | none => exact (not_le_of_gt hs ha).elim
    | some a =>
      have hlarge : (n : ℝ)^(-δ) ≤ A_D hf.1 a (fullBlock hn) :=
        (ENNReal.ofReal_le_ofReal_iff (A_D_pos hf.1 a (fullBlock hn)).le).mp ha
      by_cases hmax : Amax hf.1 a C₀ he ≤ (n : ℝ)^δ
      · exact Or.inl (mem_iUnion.mpr ⟨⟨a, hlarge, hmax⟩, rfl⟩)
      · exact Or.inr (ENNReal.ofReal_le_ofReal (lt_of_not_ge hmax).le)
  have hbad : P B ≤ s^2 := by
    have hB : MeasurableSet B := MeasurableSet.iUnion fun _ => MeasurableSet.singleton _
    rw [Measure.map_apply hselect hB]
    simp only [B, preimage_iUnion, hfiber]
    -- The bad union has its original box-law mass. Since δ < 1, n⁻² is at most s².
    have hmass := hbudget J hJ f hf b hb
    have hpow : (n : ℝ)^(-2 : ℝ) ≤ ((n : ℝ)^(-δ))^2 := by
      rw [← Real.rpow_mul_natCast hnPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num; linarith only [hδlt])
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hnPos.le _)]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (Real.rpow_nonneg hnPos.le _)).2 hmass |>.trans (ENNReal.ofReal_le_ofReal hpow)
  have haverage := rate_mean_le P (measurable_of_countable A) (measurable_of_countable M)
    hAM hbad hM₂ ht₀ ENNReal.ofReal_ne_top ht hsplit
  -- Use the same strict-cell weights to mix the conditional passage-time laws.
  have hcond (a : CellIndex) : ProbabilityTheory.cond (μ f) (E a) = (Pπ a).map (incl a) := by
    change ProbabilityTheory.cond (μ f) (Strict f b a.val) = (Pπ a).map (incl a)
    rw [ProbabilityTheory.cond, Pπ, incl, Measure.map_smul _ measurable_subtypeVal.aemeasurable,
      map_comap_subtypeVal (cell_law (hb := hb) hf.1 a).1]
  have hmix : (∑ a : CellIndex, μ f (E a) • (Pπ a).map (incl a)) = μ f := by
    calc
      _ = ∑ a : CellIndex, μ f (select ⁻¹' {some a}) •
          ProbabilityTheory.cond (μ f) (select ⁻¹' {some a}) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hfiber]
        exact congrArg (fun v : Measure (W d n) => μ f (E a) • v) (hcond a).symm
      _ = μ f := by
        simpa only [Fintype.sum_option, hnull, zero_smul, zero_add] using
          sum_meas_smul_cond_fiber hselect (μ f : Measure (W d n))
  obtain ⟨hF, hpdf, hcap⟩ := density_of_cell_mixture (hn := hn) hf hb hmix
  refine ⟨hF, hpdf, hcap.trans ?_⟩
  rw [hmean] at haverage
  change (∑ a : CellIndex, μ f (E a) * A (some a)) ≤
    ((↑(1 + (1 + Real.toNNReal C₂) : ℝ≥0) : ℝ≥0∞) * s)
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofNNReal_toNNReal]
  exact haverage

/-- The dyadic-length step in `thm:lc` bounds the normalized passage-time density. -/
theorem dyadic_density :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ (C : ℝ≥0) (J₀ : ℕ),
      ∀ J ≥ J₀, ∀ f (hf : Normalized f) (b : Reward d (2^J)) (hb : ∃ z, b z ≠ ⊥),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        HasDensityBound (μ f) (Fbox b hb)
          ((C : ℝ≥0∞) * ENNReal.ofReal (((2^J : ℕ) : ℝ)^(-decayExponent c d hd))) :=
  dyadic_density_of_deps polynomial_bad_mass

end
end VarianceBound.Fluctuation
