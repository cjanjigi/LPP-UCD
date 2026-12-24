module

public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.HeightMeasurable
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeightIdentDistrib
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
public import VarianceBound.GrowthRoughness.Proofs.DensityBounds
public import VarianceBound.GrowthRoughness.Proofs.HeightWindow
public import VarianceBound.GrowthRoughness.Proofs.HeightMoments
import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

universe u

/-- The density cap in `thm:growth#site-bound` is finite by `density_norm_pos_finite`. -/
theorem flat_variance_cap_lt_top (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (D : ℕ+) (C : ℝ≥0) (hC : 1 ≤ C) (f : ℝ → ℝ)
    (hf : LogConcaveDensity f) (m : ℕ+) : kappa c hc D C hC f hf m < ⊤ := by
  -- Each factor in the density cap is finite.
  unfold kappa
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (density_norm_pos_finite hf).2)
    ENNReal.ofReal_lt_top

/-- The full window with zero terminal reward gives the capped origin law in
`thm:growth#site-bound`. The measurable lift lets `IsDensityConstant` act on the
canonical noise law at its quantified universe. -/
private theorem flat_origin_hasDensityBound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (D : ℕ+) (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) :
    @HasDensityBound _ _ (noiseLaw D .infinite f hf).val (noiseLaw D .infinite f hf).property
      (fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0)
      (kappa c hc D C hC f hf ⟨t, ht⟩) := by
  -- Lift the product law without changing the time-site coordinates.
  let Ω := ℕ × Sites D .infinite → ℝ
  let P := (noiseLaw D .infinite f hf).val
  let : IsProbabilityMeasure P := (noiseLaw D .infinite f hf).property
  let e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let Q := P.map e.symm
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have he : MeasurePreserving e Q P := ⟨e.measurable, e.map_map_symm⟩
  let η : ℕ × Sites D .infinite → ULift.{u} Ω → ℝ := fun i z => e z i
  have hiid := noiseLaw_iid D .infinite f hf
  have hEval (i : ℕ × Sites D .infinite) :
      MeasurePreserving (η i) Q (volume.withDensity (ENNReal.ofReal ∘ f)) :=
    (hiid.2 i).comp he
  -- The lifted joint law is still the product of the unchanged coordinate laws.
  have hIndep : iIndepFun η Q := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hEval i).measurable)).mpr
    change Q.map e = Measure.infinitePi (fun i => Q.map (η i))
    rw [he.map_eq]
    have hJoint := hiid.1.map_fun_eq_infinitePi_map (fun i => (hiid.2 i).measurable)
    change P.map id = Measure.infinitePi (fun i => P.map (fun z => z i)) at hJoint
    rw [Measure.map_id] at hJoint
    exact hJoint.trans (congrArg Measure.infinitePi (funext fun i =>
      (hiid.2 i).map_eq.trans (hEval i).map_eq.symm))
  have hη : IIDNoise (D := D) (S := .infinite) Q f hf η := ⟨hIndep, hEval⟩
  let m : ℕ+ := ⟨t, ht⟩
  let X : Ω → ℝ := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
  let Y := fun z => height η (fun _ => 0) t z 0
  -- At depth m = t the window starts at time zero and its terminal reward is zero.
  have hWindow : Y = Hm η m 0 0 := by
    have hTime : t - m.val = 0 := Nat.sub_self t
    funext z
    simpa only [Y, hTime, zero_add, Prod.mk.eta, height]
      using (height_eq_Hm η (fun _ => 0) t m (le_refl t) z 0)
  -- The density witness supplies the cap on the lifted window.
  obtain ⟨hC', hDensity⟩ := hcap
  have hLifted : HasDensityBound Q Y (kappa c hc D C hC f hf m) := by
    rw [hWindow]
    exact hDensity (ULift.{u} Ω) Q .infinite f hf η hη m trivial 0 0
  -- The deterministic height law is the same in both realizations, including at the origin.
  have hLaw : Q.map Y = P.map X :=
    ((deterministicHeight_identDistrib hη 0 t).comp (measurable_pi_apply 0)).map_eq
  have hX : Measurable X :=
    (measurable_pi_apply 0).comp
      (height_measurable (D := D) (S := .infinite) (η := fun i (z : Ω) => z i)
        (fun i => (hiid.2 i).measurable) measurable_const t)
  -- The common law has the same Radon–Nikodym derivative and hence the same cap.
  refine ⟨hX, (hasPDF_iff_of_aemeasurable hX.aemeasurable).mpr ?_, ?_⟩
  · rw [← hLaw]
    exact (hasPDF_iff_of_aemeasurable hLifted.1.aemeasurable).mp hLifted.2.1
  · rw [pdf_def, ← hLaw, ← pdf_def]
    exact hLifted.2.2

/-- The flat infinite origin satisfies the variance bound in `thm:growth#site-bound`.
The second-moment premise is `deterministicHeight_memLp`. -/
theorem flat_origin_variance_lower_of_deps
    (h_deterministicHeight_memLp : ∀ (D : ℕ+) (S : Substrate)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D S → ℝ) (t : ℕ) (x : Sites D S),
      MemLp (fun z => deterministicHeight g t z x) 2 (noiseLaw D S f hf).val)
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (D : ℕ+) (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    let κ := kappa c hc D C hC f hf (⟨t, ht⟩ : ℕ+)
    κ < ⊤ ∧ 0 < κ ∧
      ∃ _h₂ : MemLp X 2 P, 1 / (12 * κ.toReal ^ 2) ≤ variance X P := by
  dsimp only
  let P := (noiseLaw D .infinite f hf).val
  let : IsProbabilityMeasure P := (noiseLaw D .infinite f hf).property
  let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
  let κ := kappa c hc D C hC f hf (⟨t, ht⟩ : ℕ+)
  -- The density cap of the full window is finite and can be used as an NNReal.
  have hκtop : κ < ⊤ := flat_variance_cap_lt_top c hc D C hC f hf ⟨t, ht⟩
  have hDensity : HasDensityBound P X κ := flat_origin_hasDensityBound c hc D C hC hcap f hf t ht
  have hκcoe : (κ.toNNReal : ℝ≥0∞) = κ := ENNReal.coe_toNNReal hκtop.ne
  have hDensityNNReal : HasDensityBound P X κ.toNNReal := hκcoe.symm ▸ hDensity
  -- Use the second moment at the flat origin and take the centered-square bound at its mean.
  have h₂ : MemLp X 2 P := h_deterministicHeight_memLp D .infinite f hf 0 t 0
  obtain ⟨hκpos, _, hCentered⟩ := bounded_density_bounds P X κ.toNNReal hDensityNNReal
  have hκpos' : 0 < κ := hκcoe ▸ ENNReal.coe_pos.mpr hκpos
  have hVariance : 1 / (12 * κ.toReal ^ 2) ≤ variance X P := by
    rw [variance_eq_integral hDensity.1.aemeasurable]
    exact hCentered h₂ (∫ z, X z ∂P)
  exact ⟨hκtop, hκpos', h₂, hVariance⟩

/-- The flat infinite origin satisfies the variance lower bound in `thm:growth#site-bound`. -/
theorem flat_origin_variance_lower (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (D : ℕ+) (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    let κ := kappa c hc D C hC f hf (⟨t, ht⟩ : ℕ+)
    κ < ⊤ ∧ 0 < κ ∧
      ∃ _h₂ : MemLp X 2 P, 1 / (12 * κ.toReal ^ 2) ≤ variance X P := by
  exact flat_origin_variance_lower_of_deps deterministicHeight_memLp c hc D C hC hcap f hf t ht

end VarianceBound.GrowthRoughness
