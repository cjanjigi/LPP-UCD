module

public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
import VarianceBound.GrowthRoughness.Proofs.OrthantLaw
import VarianceBound.Proof.Lc
import all VarianceBound.GrowthRoughness.Frozen.Setting.Hm
import Mathlib.Probability.Independence.InfinitePi
import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

universe u

/-- The absolute exponent numerator c and dimension-dependent finite cap constant C_D
of `thm:density` for A₊, using the rewarded passage-time bound of `thm:lc`,
the law in `thm:density#transport`and the choice of constants. -/
theorem density_provider :
    ∃ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1),
      ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C := by
  -- The orthant product lives in Type 0, so its constants are independent of the height space.
  obtain ⟨cVN, hcVN, hForDimension⟩ := lc_provider.{0}
  let c := min 1 cVN
  have hc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one hcVN, min_le_left _ _⟩
  refine ⟨c, hc, ?_⟩
  intro D
  have hd : 2 ≤ (D : ℕ) + 1 := Nat.succ_le_succ D.property
  obtain ⟨CVN, hDensity⟩ := hForDimension ((D : ℕ) + 1) hd
  let C : ℝ≥0 := max 1 CVN
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ S f hf η hη m hm x g
  have hlength : 1 ≤ m.val := m.property
  -- Use the terminal reward and law supplied by the orthant correspondence.
  obtain ⟨b, hb, _, _, hlaw⟩ := Hm_identDistrib_orthant P f hf η hη m hm x g
  let ν := Measure.infinitePi
    (fun _ : Vertex ((D : ℕ) + 1) => (noiseMarginal f hf : Measure ℝ))
  let eval (z : Vertex ((D : ℕ) + 1)) (w : Vertex ((D : ℕ) + 1) → ℝ) := w z
  let : IsProbabilityMeasure ν := by
    dsimp only [ν]
    infer_instance
  -- Apply the variance-note bound to the full i.i.d. orthant product.
  have heval : IIDWeights ν f hf eval :=
    ⟨iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id),
      measurePreserving_eval_infinitePi (fun _ => (noiseMarginal f hf : Measure ℝ))⟩
  obtain ⟨hFmeas, hFpdf, hFcap⟩ := hDensity _ ν f eval hf heval m.val hlength b hb
  -- The height is a measurable maximum of finitely many path scores.
  have hHm : Measurable (Hm η m x g) := by
    let : Finite (Paths m x) := paths_finite
    let : Fintype (Paths m x) := Fintype.ofFinite _
    unfold Hm
    dsimp only
    generalize_proofs
    have hpaths : (Finset.univ : Finset (Paths m x)).Nonempty := by assumption
    let score (p : Paths m x) (ω : Ω) :=
      (∑ j : Fin m.val, η (m.val - 1 - j.val, p.val j.castSucc) ω) + g (p.val (Fin.last m))
    have hscore (p : Paths m x) : Measurable (score p) :=
      (Finset.measurable_sum _ fun j _ =>
        (hη.2 (m.val - 1 - j.val, p.val j.castSucc)).measurable).add_const _
    convert Finset.measurable_sup' hpaths (fun p _ => hscore p) using 1
    funext ω
    exact (Finset.sup'_apply hpaths score ω).symm
  -- Equal pushforward laws give the same density and the same essential supremum.
  have hmap : P.map (Hm η m x g) = ν.map (F eval b hb) := hlaw.map_eq
  refine ⟨hHm, (Real.hasPDF_iff_of_aemeasurable hHm.aemeasurable).mpr ?_, ?_⟩
  · rw [hmap]
    exact (Real.hasPDF_iff_of_aemeasurable hFmeas.aemeasurable).mp hFpdf
  · rw [pdf_def, hmap, ← pdf_def]
    -- For m ≥ 1, reducing the exponent numerator can only increase the cap.
    have ha : aD c hc D ≤ decayExponent cVN ((D : ℕ) + 1) hd :=
      div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlength
    have hpow := Real.rpow_le_rpow_of_exponent_le hmReal (neg_le_neg ha)
    have hCVN : (CVN : ℝ≥0∞) ≤ (C : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_right _ _)
    obtain ⟨hMpos, hMfinite⟩ := density_norm_pos_finite hf
    exact hFcap.trans
      (mul_le_mul' ((ENNReal.mul_le_mul_iff_left hMpos.ne' hMfinite.ne).mpr hCVN)
        (ENNReal.ofReal_le_ofReal hpow))

end VarianceBound.GrowthRoughness
