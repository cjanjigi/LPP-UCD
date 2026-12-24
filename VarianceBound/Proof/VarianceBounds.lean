module

public import VarianceBound.Common.Final
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import Mathlib.Probability.Independence.InfinitePi
import VarianceBound.Analysis.DensityEnvelope
import VarianceBound.Proof.DensVar
import VarianceBound.Proofs.Results.BoundConstPos
import VarianceBound.Proofs.Results.FMeasurableMemLp
import VarianceBound.Proofs.Results.GzMeasurableMemLp
import VarianceBound.Proofs.Setting.FPointRewardEqGz

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.Fluctuation

universe u

/-- Fill the denominator positivity step in `lc-var` for `C`. The variance proof
plan tests the density bound at length one on the canonical product field. -/
private theorem bound_const_pos_on_product (c : ℝ) {d : ℕ} (hd : 2 ≤ d) {C : ℝ≥0}
    (hC : DensityBound.{u} c d hd C) {f : ℝ → ℝ} (hf : LogConcaveDensity f) : 0 < C := by
  -- The common density defines the probability law of each coordinate.
  let : Fact (LogConcaveDensity f) := ⟨hf⟩
  let Q := Measure.infinitePi (fun _ : Vertex d => μf f)
  -- Lift the product law to the universe quantified by hC.
  let e : ULift.{u} (Vertex d → ℝ) ≃ᵐ (Vertex d → ℝ) := MeasurableEquiv.ulift
  let P := Q.map e.symm
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have hQ : P.map e = Q := e.map_map_symm
  let ω : Vertex d → ULift.{u} (Vertex d → ℝ) → ℝ := fun x a => e a x
  have hEval (x : Vertex d) : MeasurePreserving (ω x) P (μf f) := by
    change MeasurePreserving ((fun a : Vertex d → ℝ => a x) ∘ e) P (μf f)
    exact (measurePreserving_eval_infinitePi (fun _ : Vertex d => μf f) x).comp
      ⟨e.measurable, hQ⟩
  -- The joint pushforward is the product of the evaluation laws.
  have hIndep : iIndepFun ω P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun x => (hEval x).measurable)).mpr
    change P.map e = Measure.infinitePi (fun x => P.map (ω x))
    simpa only [funext (fun x => (hEval x).map_eq)] using hQ
  -- Test the density bound at length one on this field.
  exact bound_const_pos_provider c hd hC (show IIDWeights P f hf ω from ⟨hIndep, hEval⟩)

set_option linter.unusedVariables false in
/-- The finite-length part of `cor:lcvar` (`lc-var` and the positive-radius
bound), obtained from `thm:lc` and `lm:dens-var`. The passage-moment providers
supply the square-integrability premises. The premise `hc` belongs to the
shared `cor:lcvar` interface. At finite length, `hC` supplies the cap directly
for the given `c`. -/
theorem lcvar_finite (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ≥0)
    (hC : DensityBound.{u} c d hd C)
    {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (f : (_x : ℝ) → ℝ) (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (hf : LogConcaveDensity f) (hω : IIDWeights P f hf ω) :
    ∃ (hCpos : 0 < C) (hMpos : 0 < densityNorm (ENNReal.ofReal ∘ f))
      (hMfinite : densityNorm (ENNReal.ofReal ∘ f) < ⊤),
      LcvarFinite c hd hω hCpos hMpos hMfinite := by
  -- Establish the shared positivity and finiteness witnesses.
  have hCpos := bound_const_pos_on_product c hd hC hf
  obtain ⟨hMpos, hMfinite, _⟩ := density_support hf
  refine ⟨hCpos, hMpos, hMfinite, ?_⟩
  let α := decayExponent c d hd
  let M := densityNorm (ENNReal.ofReal ∘ f)
  have hMne : M ≠ ⊤ := hMfinite.ne
  -- Express the cap from `target` as the finite NNReal required by `lm:dens-var`.
  let κ (n : ℕ) : ℝ≥0 := C * M.toNNReal * ((n : ℝ) ^ (-α)).toNNReal
  have hPow (n : ℕ) : 0 ≤ (n : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hκ (n : ℕ) : (κ n : ℝ≥0∞) = (C : ℝ≥0∞) * M * ENNReal.ofReal ((n : ℝ) ^ (-α)) := by
    simp only [κ, ENNReal.coe_mul, ENNReal.coe_toNNReal hMne, ENNReal.ofReal]
  have hκreal (n : ℕ) : (κ n : ℝ) = (C : ℝ) * M.toReal * (n : ℝ) ^ (-α) := by
    simp only [κ, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal _ (hPow n)]
  have hFcap (n : ℕ) (hn : 1 ≤ n) (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
      HasDensityBound P (F ω b hb) (κ n) := by
    rw [hκ n]
    exact hC Ω P f ω hf hω n hn b hb
  -- The single-endpoint reward transfers the same density bound to G_z.
  have hGcap (n : ℕ) (hn : 1 ≤ n) (z : LevelVertex d n) :
      HasDensityBound P (Gz ω z.val) (κ n) := by
    rw [← F_pointReward_eq_Gz_provider ω z]
    exact hFcap n hn (pointReward z) (pointReward_finite_provider z)
  -- Substitution of κ into the variance bound of `lm:dens-var` gives `lc-var`.
  have hVariance (n : ℕ) (hn : 1 ≤ n) :
      varianceLowerBound C M α n hn hCpos hMpos hMfinite = 1 / (12 * (κ n : ℝ)^2) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hSquare : (n : ℝ) ^ (2 * α) = ((n : ℝ) ^ α)^2 := by
      rw [mul_comm, Real.rpow_mul hnpos.le]
      exact Real.rpow_natCast _ 2
    unfold varianceLowerBound
    push_cast
    rw [hSquare, hκreal n, Real.rpow_neg hnpos.le, mul_pow, mul_pow, inv_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Apply the variance bound to the square-integrable endpoint passage time.
    intro n hn z
    have hL2 := (Gz_measurable_memLp_provider hω z).2
    refine ⟨hL2, ?_⟩
    rw [hVariance n hn]
    exact (dens_var_provider P _ (κ n) (hGcap n hn z)).2.2 hL2
  · -- Apply the variance bound to the square-integrable rewarded passage time.
    intro n hn b hb
    have hL2 := (F_measurable_memLp_provider hω b hb).2
    refine ⟨hL2, ?_⟩
    rw [hVariance n hn]
    exact (dens_var_provider P _ (κ n) (hFcap n hn b hb)).2.2 hL2
  · -- Apply the interval clause at each center and take the supremum.
    intro n hn z s hs
    apply iSup_le
    intro a
    have hInterval := (dens_var_provider P _ (κ n) (hGcap n hn z)).1 a s hs
    have hIntervalCap : ENNReal.ofReal (2 * (κ n : ℝ) * s) =
        2 * (C : ℝ≥0∞) * M * ENNReal.ofReal (s * (n : ℝ) ^ (-α)) := by
      rw [ENNReal.ofReal_mul' (q := s) hs.le, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_coe_nnreal, hκ n, ENNReal.ofReal_mul hs.le, ENNReal.ofReal_ofNat]
      ac_rfl
    exact hInterval.trans_eq hIntervalCap

end VarianceBound.Fluctuation
