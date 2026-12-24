module

public import VarianceBound.Common.Final
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import VarianceBound.Proof.VarianceBounds
import VarianceBound.Proofs.Results.GzMeasurableMemLp
import VarianceBound.Proofs.Setting.FPointRewardEqGz

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- For the small-ball limit in `cor:lcvar`, a nonpositive radius has zero mass
when the passage time has a Lebesgue density. -/
private theorem maxBallMass_eq_zero_of_nonpos {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hPDF : HasPDF X P volume) {s : ℝ} (hs : s ≤ 0) :
    maxBallMass P X hX s = 0 := by
  refine le_antisymm (iSup_le fun a => ?_) bot_le
  change P {x | |X x - a| ≤ s} ≤ 0
  rcases hs.lt_or_eq with hsNeg | rfl
  · -- A negative radius gives an empty event.
    have hEmpty : {x | |X x - a| ≤ s} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (not_lt_of_ge (abs_nonneg (X x - a))) (hx.trans_lt hsNeg)
    rw [hEmpty, measure_empty]
  · -- At zero radius the event is the preimage of a Lebesgue-null singleton.
    have hEvent : {x | |X x - a| ≤ 0} = X ⁻¹' {a} := by
      ext x
      simp only [mem_ofPred_eq, abs_nonpos_iff, sub_eq_zero, mem_preimage, mem_singleton_iff]
    rw [hEvent, ← Measure.map_apply hX (measurableSet_singleton a)]
    exact (hPDF.absolutelyContinuous' (measure_singleton a)).le

/-- The logarithmic variance liminf and the little-o small-ball limit in
`cor:lcvar`. The finite estimates, with the square-integrability assumed, supply the bounds at the same constants as in `lc-var`. -/
theorem lcvar_limits (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f)
    (hω : IIDWeights P f hf ω) :
    LcvarLimits c hd hω := by
  obtain ⟨hCpos, hMpos, hMfinite, hVar, _, hBall⟩ := lcvar_finite c hc d hd C hC P f ω hf hω
  let α := decayExponent c d hd
  let M := densityNorm (ENNReal.ofReal ∘ f)
  dsimp only [LcvarLimits]
  constructor
  · intro z
    -- At n+2 the finite estimate gives both witnesses for the logarithmic ratio.
    let D : ℝ := 12 * (C : ℝ)^2 * M.toReal^2
    have hD : 0 < D := by
      have hCr : 0 < (C : ℝ) := NNReal.coe_pos.mpr hCpos
      have hMr : 0 < M.toReal := ENNReal.toReal_pos hMpos.ne' hMfinite.ne
      positivity
    have hOne (n : ℕ) : (1 : ℝ) < (n + 2 : ℕ) := by exact_mod_cast (show 1 < n + 2 by omega)
    have hN (n : ℕ) : (0 : ℝ) < (n + 2 : ℕ) := zero_lt_one.trans (hOne n)
    have hBound (n : ℕ) := hVar (n + 2) (by omega) (z (n + 2))
    have hLowerPos (n : ℕ) : 0 < ((n + 2 : ℕ) : ℝ) ^ (2 * α) / D :=
      div_pos (Real.rpow_pos_of_pos (hN n) _) hD
    have hL2 (n : ℕ) : MemLp (Gz ω (z (n + 2)).val) 2 P := (hBound n).1
    have hPos (n : ℕ) : 0 < variance (Gz ω (z (n + 2)).val) P :=
      (hLowerPos n).trans_le (hBound n).2
    refine ⟨hL2, hPos, ?_⟩
    -- Take logarithms and divide by the positive logarithm of the length.
    have hRatio (n : ℕ) : 2 * α - Real.log D / Real.log (n + 2 : ℕ) ≤
        logVarianceRatio P (Gz ω (z (n + 2)).val)
          (Gz_measurable_memLp_provider hω (z (n + 2))).1 (n + 2)
          (Nat.le_add_left 2 n) (hL2 n) (hPos n) := by
      have hLogPos : 0 < Real.log (n + 2 : ℕ) :=
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hOne n))).trans_le
          (Real.one_sub_inv_le_log_of_pos (hN n))
      have hLog := Real.log_le_log (hLowerPos n) (hBound n).2
      rw [Real.log_div (Real.rpow_pos_of_pos (hN n) _).ne' hD.ne',
        Real.log_rpow (hN n)] at hLog
      unfold logVarianceRatio
      simpa only [sub_div, mul_div_cancel_right₀ _ hLogPos.ne'] using
        div_le_div_of_nonneg_right hLog hLogPos.le
    -- The constant divided by log(n+2) vanishes, giving the EReal liminf bound.
    have hLogTop : Tendsto (fun n : ℕ => Real.log (n + 2 : ℕ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hLimit : Tendsto (fun n : ℕ => 2 * α - Real.log D / Real.log (n + 2 : ℕ))
        atTop (𝓝 (2 * α)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := 2 * α)).sub (hLogTop.const_div_atTop (Real.log D))
    rw [← (EReal.tendsto_coe.mpr hLimit).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hRatio n))
  · intro z s hs
    -- On the positive lengths, little-o gives a vanishing absolute-radius majorant.
    have hLength : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have hDenom : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≠ 0 :=
      hLength.mono fun n hn =>
        (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _).ne'
    have hQuotient := (Asymptotics.isLittleO_iff_tendsto'
      (hDenom.mono fun _ hn h => (hn h).elim)).mp hs.abs_left
    have hRadius : Tendsto (fun n : ℕ => |s n| * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
      refine hQuotient.congr fun n => ?_
      rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
    let K : ℝ≥0∞ := 2 * (C : ℝ≥0∞) * M
    have hK : K ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hMfinite.ne
    have hMajorant : Tendsto (fun n : ℕ => K * ENNReal.ofReal (|s n| * (n : ℝ) ^ (-α)))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, mul_zero] using
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hRadius) (Or.inr hK)
    -- Squeeze between zero and the majorant, using the density cap at radius zero.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajorant
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hLength] with n hn
    by_cases hsPos : 0 < s n
    · simpa only [abs_of_pos hsPos] using hBall n hn (z n) (s n) hsPos
    · have hCap := hC Ω P f ω hf hω n hn (pointReward (z n)) (pointReward_finite_provider (z n))
      rw [F_pointReward_eq_Gz_provider ω (z n)] at hCap
      rw [maxBallMass_eq_zero_of_nonpos _ hCap.2.1 (le_of_not_gt hsPos)]
      exact bot_le

end VarianceBound.Fluctuation
