module

public import VarianceBound.Common.Final
public import VarianceBound.Common.Lattice
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Fluctuation.Model.Continuation
import VarianceBound.Fluctuation.Model.OriginDensity
import VarianceBound.Fluctuation.Model.ProductLaw
import VarianceBound.Proof.DyadicDensity
import VarianceBound.Proofs.Setting.PathFinite

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal

namespace VarianceBound.Fluctuation

noncomputable section

universe u

private theorem fbox_measurable {d n : ℕ} (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) :
    Measurable (Fbox b hb) := by
  let : Finite (Path (0 : Vertex d) n) := Path.finite_provider
  unfold Fbox
  exact Measurable.iSup fun π =>
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply (π.val.scoredSite i)).add_const _

private theorem decay_le_scaled {α x y k : ℝ} (hα : 0 ≤ α)
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (hxy : y ≤ k * x) :
    x ^ (-α) ≤ k ^ α * y ^ (-α) := by
  calc
    x ^ (-α) = k ^ α * (k * x) ^ (-α) := by
      rw [Real.mul_rpow hk.le hx.le, ← mul_assoc, ← Real.rpow_add hk,
        add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ k ^ α * y ^ (-α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hxy (neg_nonpos.mpr hα))
        (Real.rpow_nonneg hk.le _)

private theorem map_apply_le_of_densityBound {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {F : X → ℝ} {K : ℝ≥0∞}
    (h : HasDensityBound P F K) {H : Set ℝ} (hH : MeasurableSet H) :
    P.map F H ≤ K * volume H := by
  let := h.2.1
  rw [map_eq_setLIntegral_pdf F P volume hH, ← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae
    ((ENNReal.ae_le_essSup _).mono fun _ ht => ht.trans h.2.2))

private theorem cut_map_apply_le {d m n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [Fact (LogConcaveDensity f)]
    {ω : Vertex d → Ω → ℝ} (hω : IIDWeights P f Fact.out ω)
    (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) (hm : m ≤ n) (K : ℝ≥0∞)
    (hprefix : ∀ (b' : Reward d m) (hb' : ∃ y, b' y ≠ ⊥),
      HasDensityBound (μ f) (Fbox b' hb') K)
    {H : Set ℝ} (hH : MeasurableSet H) :
    P.map (F ω b hb) H ≤ K * volume H := by
  -- The continuation collects only scored tail levels, including the empty tail.
  obtain ⟨b', _, hb', hsplit, _⟩ := continuation_spec (b := b) (hb := hb) hm
  let cut := Cut (d := d) m n hm
  let G : W d m × Tail d m n → ℝ := Fbox b hb ∘ cut.symm
  have hG : Measurable G := (fbox_measurable b hb).comp cut.symm.measurable
  have hG_apply (w : W d m) (w' : Tail d m n) : G (w, w') = Fbox (b' w') (hb' w') w := by
    simpa [G, cut] using hsplit (cut.symm (w, w'))
  -- Transfer the passage-time law to the product of the early and late fields.
  obtain ⟨hfield, hbox⟩ := box_law (b := b) (hb := hb) hω
  have hmfield : Measurable (field (n := n) ω) :=
    measurable_pi_iff.2 fun x => (hω.2 x.val).measurable
  have hfactor : Fbox b hb = G ∘ cut := by
    funext w
    simp [G]
  let tail := tailLaw (d := d) f hm
  let : IsProbabilityMeasure tail := by
    unfold tail tailLaw
    infer_instance
  let : SFinite tail := by
    unfold tail tailLaw
    infer_instance
  have hlaw : P.map (F ω b hb) = ((μ f).prod tail).map G := by
    rw [hbox, ← Measure.map_map (fbox_measurable b hb) hmfield, hfield.map_eq,
      hfactor, ← Measure.map_map hG cut.measurable]
    exact congrArg (fun ν : Measure (W d m × Tail d m n) => ν.map G) (cut_law (f := f) hm)
  -- Apply Tonelli to the event, then use the density bound for every fixed tail.
  let event := G ⁻¹' H
  have hevent : MeasurableSet event := hG hH
  let I := event.indicator (fun _ => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hevent
  have hsection (w' : Tail d m n) :
      (∫⁻ w, I (w, w') ∂μ f) = (μ f).map (Fbox (b' w') (hb' w')) H := by
    let F' := Fbox (b' w') (hb' w')
    have hpre : MeasurableSet (F' ⁻¹' H) := (fbox_measurable _ _) hH
    have hslice : (fun w => I (w, w')) = (F' ⁻¹' H).indicator (fun _ => (1 : ℝ≥0∞)) := by
      classical
      funext w
      have hmem : (w, w') ∈ event ↔ w ∈ F' ⁻¹' H := by
        change G (w, w') ∈ H ↔ F' w ∈ H
        rw [hG_apply]
      exact if_congr hmem rfl rfl
    rw [hslice, lintegral_indicator hpre, setLIntegral_const, one_mul,
      Measure.map_apply (fbox_measurable _ _) hH]
  calc
    P.map (F ω b hb) H = ∫⁻ z, I z ∂(μ f).prod tail := by
      rw [hlaw, Measure.map_apply hG hH, lintegral_indicator hevent, setLIntegral_const, one_mul]
    _ = ∫⁻ w', ∫⁻ w, I (w, w') ∂μ f ∂tail := lintegral_prod_symm I hI.aemeasurable
    _ ≤ ∫⁻ _ : Tail d m n, K * volume H ∂tail := by
      apply lintegral_mono
      intro w'
      change (∫⁻ w, I (w, w') ∂μ f) ≤ K * volume H
      rw [hsection]
      exact map_apply_le_of_densityBound (hprefix (b' w') (hb' w')) hH
    _ = K * volume H := by rw [lintegral_const, measure_univ, mul_one]

/-- The dyadic reduction in `thm:lc` extends the normalized density bound
to all positive lengths, assuming `dyadic_density`. -/
theorem normalized_density_of_deps
    (h_dyadic_density :
      ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ (C : ℝ≥0) (J₀ : ℕ),
        ∀ J ≥ J₀, ∀ f (hf : Normalized f) (b : Reward d (2^J)) (hb : ∃ z, b z ≠ ⊥),
          letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
          HasDensityBound (μ f) (Fbox b hb)
            ((C : ℝ≥0∞) * ENNReal.ofReal (((2^J : ℕ) : ℝ)^(-decayExponent c d hd)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, NormalizedBound.{u} c d hd C := by
  obtain ⟨c, hc, hdyadic⟩ := h_dyadic_density
  refine ⟨c, hc, fun d hd => ?_⟩
  obtain ⟨C, J₀, hdyadic⟩ := hdyadic d hd
  let α := decayExponent c d hd
  have hα : 0 ≤ α := div_nonneg hc.le (sq_nonneg (d : ℝ))
  let Cdyadic : ℝ≥0 := C * Real.toNNReal ((2 : ℝ) ^ α)
  let Corigin : ℝ≥0 := Real.toNNReal (((2 ^ J₀ : ℕ) : ℝ) ^ α)
  refine ⟨max Cdyadic Corigin, ?_⟩
  intro Ω _ P _ f ω hf hω n hn b hb
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  -- The origin supplies a PDF for every positive length and a cap of one.
  obtain ⟨hF, hpdf, horigin⟩ := origin_cap (b := b) (hb := hb) hn hω
  rw [hf.2] at horigin
  let := hpdf
  refine ⟨hF, hpdf, ?_⟩
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Take the largest dyadic prefix and compare it with the cutoff.
  let J := Nat.log 2 n
  let m := 2 ^ J
  have hm : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnDouble : n < 2 * m := by
    simpa only [m, J, Nat.pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_cases hJ : J₀ ≤ J
  · let K := (C : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) ^ (-α))
    have hprefix (b' : Reward d m) (hb' : ∃ y, b' y ≠ ⊥) :
        HasDensityBound (μ f) (Fbox b' hb') K := hdyadic J hJ f hf b' hb'
    -- Averaged domination on Borel sets bounds the PDF almost everywhere.
    have hcap : densityNorm (pdf (F ω b hb) P volume) ≤ K := by
      apply essSup_le_of_ae_le K
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_pdf _ _ _)
      intro H hH _
      rw [← map_eq_setLIntegral_pdf _ _ _ hH, setLIntegral_const]
      exact cut_map_apply_le hω b hb hm K hprefix hH
    have hmPos : (0 : ℝ) < m := by positivity
    have hpow := decay_le_scaled hα hmPos hnPos zero_lt_two (by exact_mod_cast hnDouble.le)
    -- Absorb the ratio between the original and dyadic lengths into the dimension constant.
    calc
      densityNorm (pdf (F ω b hb) P volume) ≤ K := hcap
      _ ≤ (Cdyadic : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (-α)) := by
        calc
          K ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ α * (n : ℝ) ^ (-α)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow) _
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc]
            rfl
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left Cdyadic Corigin)) _
  · -- Below the dyadic cutoff the origin bound is enough.
    have hnCutoff : n ≤ (2 ^ J₀ : ℕ) := hnDouble.le.trans (by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega))
    have hpow := decay_le_scaled hα zero_lt_one hnPos
      (show (0 : ℝ) < (2 ^ J₀ : ℕ) by positivity)
      (by rw [mul_one]; exact_mod_cast hnCutoff)
    calc
      densityNorm (pdf (F ω b hb) P volume) ≤ 1 := horigin
      _ ≤ (Corigin : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (-α)) := by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) ^ (-α)) by simp]
        exact (ENNReal.ofReal_le_ofReal hpow).trans_eq (ENNReal.ofReal_mul (by positivity))
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right Cdyadic Corigin)) _

/-- The dyadic reduction in `thm:lc` gives the normalized density bound
for every positive length. -/
theorem normalized_density :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, NormalizedBound.{u} c d hd C :=
  normalized_density_of_deps dyadic_density

end

end VarianceBound.Fluctuation
