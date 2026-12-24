module

public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
import VarianceBound.GrowthRoughness.Frozen.Setting.HeightMeasurable
import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable
import VarianceBound.GrowthRoughness.Proofs.ConditionalHeights
import VarianceBound.GrowthRoughness.Proofs.DensityBounds
import VarianceBound.GrowthRoughness.Proofs.FarGeometry
import VarianceBound.GrowthRoughness.Proofs.SampleSites

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

universe u

private def closeHeights {k : ℕ} (j : Fin k) (r : ℝ) : Set (Fin k → ℝ) :=
  {z | ∀ i, i ≠ j → |z i - z j| ≤ r}

private theorem measurableSet_closeHeights {k : ℕ} (j : Fin k) (r : ℝ) :
    MeasurableSet (closeHeights j r) := by
  classical
  have hInter : closeHeights j r =
      ⋂ i : {i : Fin k // i ≠ j}, {z : Fin k → ℝ | |z i - z j| ≤ r} := by
    ext z
    simp [closeHeights]
  rw [hInter]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (((measurable_pi_apply i.val).sub (measurable_pi_apply j)).abs)
      measurable_const

/-- The interval clause of `lem:dens-var` applies to a marginal dominated by
a finite multiple of Lebesgue measure. -/
private theorem marginal_interval_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ : ℝ≥0∞) (hκ : κ ≠ ⊤) (hμ : μ ≤ κ • (volume : Measure ℝ))
    (v r : ℝ) (hr : 0 < r) :
    μ {z | |z - v| ≤ r} ≤ ENNReal.ofReal (2 * κ.toReal * r) := by
  have hPDF : HasPDF id μ (volume : Measure ℝ) := by
    apply (Real.hasPDF_iff_of_aemeasurable measurable_id.aemeasurable).2
    rw [Measure.map_id]
    exact Measure.absolutelyContinuous_of_le_smul hμ
  have hBound : HasDensityBound μ id (κ.toNNReal : ℝ≥0∞) := by
    refine ⟨measurable_id, hPDF, ?_⟩
    rw [ENNReal.coe_toNNReal hκ]
    refine essSup_le_of_ae_le _ ?_ ⟨⊥, fun _ _ => bot_le⟩
    rw [pdf_def, Measure.map_id]
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv volume) ?_
    intro s _ _
    calc
      (∫⁻ z in s, μ.rnDeriv volume z) ≤ μ s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ (κ • (volume : Measure ℝ)) s := hμ s
      _ = ∫⁻ _ in s, κ := by rw [smul_apply, smul_eq_mul, lintegral_const,
        Measure.restrict_apply_univ]
  exact (bounded_density_bounds μ id κ.toNNReal hBound).2.1 v r hr

/-- The product-law step of `thm:width#upper` integrates the other height
intervals against the first height's law. -/
private theorem pi_closeHeights_le {k : ℕ} (j : Fin k) (μ : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (κ : ℝ≥0∞) (hκ : κ ≠ ⊤)
    (hμ : ∀ i, μ i ≤ κ • (volume : Measure ℝ)) (r : ℝ) (hr : 0 < r) :
    Measure.pi μ (closeHeights j r) ≤ (ENNReal.ofReal (2 * κ.toReal * r)) ^ (k - 1) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    -- Split the finite product law into the first height and the remaining heights.
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    let ν := Measure.pi fun i : Fin n => μ (j.succAbove i)
    let B := e.symm ⁻¹' closeHeights j r
    have hB : MeasurableSet B := e.symm.measurable (measurableSet_closeHeights j r)
    have hLaw : Measure.map e (Measure.pi μ) = (μ j).prod ν :=
      (measurePreserving_piFinSuccAbove μ j).map_eq
    have hMeasure : Measure.pi μ (closeHeights j r) = ((μ j).prod ν) B := by
      rw [← hLaw, Measure.map_apply e.measurable hB]
      rw [show e ⁻¹' B = closeHeights j r by
        exact e.symm.symm_preimage_preimage _]
    rw [hMeasure, ← one_mul (((μ j).prod ν) B), ← lintegral_indicator_const hB]
    rw [lintegral_prod _ (measurable_const.indicator hB).aemeasurable]
    -- At a fixed first height the section is a rectangle.
    have hSection (v : ℝ) :
        Prod.mk v ⁻¹' B = Set.univ.pi (fun _ : Fin n => {z : ℝ | |z - v| ≤ r}) := by
      ext z
      change (∀ i, i ≠ j → |e.symm (v, z) i - e.symm (v, z) j| ≤ r) ↔ _
      rw [j.forall_iff_succAbove]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Set.mem_pi]
    calc
      (∫⁻ v, ∫⁻ z, B.indicator (fun _ => 1) (v, z) ∂ν ∂μ j)
          = ∫⁻ v, ∏ i : Fin n, μ (j.succAbove i) {z | |z - v| ≤ r} ∂μ j := by
            apply lintegral_congr
            intro v
            change (∫⁻ z, (Prod.mk v ⁻¹' B).indicator (fun _ => 1) z ∂ν) = _
            rw [lintegral_indicator_const (measurable_prodMk_left hB), one_mul,
              hSection, Measure.pi_pi]
      _ ≤ ∫⁻ _ : ℝ, (ENNReal.ofReal (2 * κ.toReal * r)) ^ n ∂μ j := by
        apply lintegral_mono
        intro v
        calc
          _ ≤ ∏ _ : Fin n, ENNReal.ofReal (2 * κ.toReal * r) :=
            Finset.prod_le_prod fun i _ => marginal_interval_bound _ κ hκ (hμ _) v r hr
          _ = _ := by simp
      _ = _ := by simp

set_option linter.unusedVariables false in
/-- The tuple average in `low` and `thm:width#upper` bounds the small-width probability.
The inputs are `sample_far_close`, `far_disjoint`,
and `conditional_height_laws`. -/
theorem width_small_ball_window_of_deps
    (h_sample_far_close : ∀ {D : ℕ+} {L : TorusSize}
      (k : ℕ) (hk : 2 ≤ k) (m : ℕ+) (hL : 16 * k * m.val ≤ L.val)
      (g : Sites D (.torus L) → ℝ) (u : ℝ) (hu : 0 < u) (hg : width g ≤ u),
      (2 : ℝ)⁻¹ ^ k ≤
        (Nat.card {x : Fin k → Sites D (.torus L) //
          Pairwise (fun i j => far m (x i) (x j)) ∧
            ∀ i : Fin k, i.val ≠ 0 →
              abs (g (x i) - g (x ⟨0, by omega⟩)) ≤ 4 * u} : ℝ) /
          (L.val : ℝ) ^ (D.val * k))
    (h_far_disjoint : ∀ {D : ℕ+} {L : TorusSize}
      (m : ℕ+) (x y : Sites D (.torus L)) (hxy : far m x y),
      Disjoint (scoredBall m x) (scoredBall m y))
    (h_conditional_height_laws : ∀ {Ω : Type u} [MeasurableSpace Ω]
      {D : ℕ+} {S : Substrate} (P : Measure Ω) [IsProbabilityMeasure P]
      (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
      (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f)
      (η : ℕ × Sites D S → Ω → ℝ) (hη : IIDNoise P f hf η)
      (h₀ : Ω → Sites D S → ℝ) (hh₀ : IsIndependentInitial P η h₀)
      (t : ℕ) (m : ℕ+) (hmt : m.val ≤ t) (hm : DensityWindow S m)
      (k : ℕ) (x : Fin k → Sites D S)
      (hdisj : Pairwise (fun i j => Disjoint (scoredBall m (x i)) (scoredBall m (x j)))),
      let past := fun ω => (h₀ ω, fun i : Fin (t - m.val) × Sites D S => η (i.1.val, i.2) ω)
      ∃ K : Fin k → Kernel (Sites D S → ℝ) ℝ,
        (∀ i, IsMarkovKernel (K i)) ∧
        (∀ i p, K i p ≤ kappa c hc D C hC f hf m • (volume : Measure ℝ)) ∧
        ∀ (A : Set ((Sites D S → ℝ) × (Fin (t - m.val) × Sites D S → ℝ)))
          (_hA : MeasurableSet A) (B : Set (Fin k → ℝ)) (_hB : MeasurableSet B),
          P {ω | past ω ∈ A ∧ (fun i => height η h₀ t ω (x i)) ∈ B} =
            ∫⁻ ω in past ⁻¹' A,
              Measure.pi (fun i => K i (height η h₀ (t - m.val) ω)) B ∂P)
    {Ω : Type u} [MeasurableSpace Ω]
    {D : ℕ+} {L : TorusSize} (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (η : ℕ × Sites D (.torus L) → Ω → ℝ) (hη : IIDNoise P f hf η)
    (h₀ : Ω → Sites D (.torus L) → ℝ) (hh₀ : IsIndependentInitial P η h₀)
    (k : ℕ) (hk : 2 ≤ k) (t : ℕ) (m : ℕ+) (hmt : m.val ≤ t)
    (hL : 16 * k * m.val ≤ L.val) (u : ℝ) (hu : 0 < u) :
    let κ := kappa c hc D C hC f hf m
    κ < ⊤ ∧ P {ω | widthAt η h₀ t ω ≤ u} ≤
      ENNReal.ofReal ((32 * κ.toReal * u) ^ (k - 1)) := by
  classical
  dsimp only
  let κ := kappa c hc D C hC f hf m
  have hκ : κ ≠ ⊤ := by
    unfold κ kappa
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (density_norm_pos_finite hf).2.ne)
      ENNReal.ofReal_ne_top
  refine ⟨lt_top_iff_ne_top.mpr hκ, ?_⟩
  let j : Fin k := ⟨0, by omega⟩
  let g := height η h₀ t
  let W : Set Ω := {ω | widthAt η h₀ t ω ≤ u}
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  let X := Fin k → Sites D (.torus L)
  let E (x : X) : Set Ω :=
    {ω | Pairwise (fun i l => far m (x i) (x l)) ∧
      (fun i => g ω (x i)) ∈ closeHeights j (4 * u)}
  let N := Fintype.card X
  -- Count all torus tuples and check the width and tuple events are measurable.
  have hN : N = L.val ^ (D.val * k) := by
    change Fintype.card (Fin k → Fin D.val → ZMod L.val) = _
    rw [Fintype.card_pi_const, Fintype.card_pi_const, ZMod.card, ← pow_mul]
  have hNpos : 0 < N := Fintype.card_pos
  have hηmeas (i : ℕ × Sites D (.torus L)) : Measurable (η i) := (hη.2 i).measurable
  have hgmeas : Measurable g := height_measurable hηmeas hh₀.1 t
  have hW : MeasurableSet W :=
    measurableSet_le (widthAt_measurable hηmeas hh₀.1 t) measurable_const
  have hE (x : X) : MeasurableSet (E x) := by
    have htuple : Measurable (fun ω i => g ω (x i)) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply (x i)).comp hgmeas
    by_cases hfar : Pairwise (fun i l => far m (x i) (x l))
    · have hEq : E x = (fun ω i => g ω (x i)) ⁻¹' closeHeights j (4 * u) := by
        ext ω
        simp [E, hfar]
      rw [hEq]
      exact htuple (measurableSet_closeHeights j (4 * u))
    · simp [E, hfar]
  -- Apply the sampling lower bound to each profile on the small-width event.
  let a : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k
  have hCount (ω : Ω) (hω : ω ∈ W) :
      a * (N : ℝ≥0∞) ≤ ∑ x : X, (E x).indicator (fun _ => 1) ω := by
    have hSample := h_sample_far_close k hk m hL (g ω) u hu hω
    have hSub : Nat.card {x : X // ω ∈ E x} =
        Nat.card {x : X // Pairwise (fun i l => far m (x i) (x l)) ∧
          ∀ i : Fin k, i.val ≠ 0 → |g ω (x i) - g ω (x j)| ≤ 4 * u} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      simp [E, closeHeights, j, Fin.ext_iff]
    have hMul : (2 : ℝ)⁻¹ ^ k * (N : ℝ) ≤ (Nat.card {x : X // ω ∈ E x} : ℝ) := by
      rw [hSub]
      apply (le_div_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < N)).mp
      simpa only [hN, Nat.cast_pow] using hSample
    have hCast := ENNReal.ofReal_le_ofReal hMul
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at hCast
    simpa [a, Set.indicator_apply, Finset.sum_boole] using hCast
  have hLow : (a * (N : ℝ≥0∞)) * P W ≤ ∑ x : X, P (E x) := by
    calc
      _ = ∫⁻ ω, W.indicator (fun _ => a * (N : ℝ≥0∞)) ω ∂P :=
        (lintegral_indicator_const hW _).symm
      _ ≤ ∫⁻ ω, ∑ x : X, (E x).indicator (fun _ => 1) ω ∂P := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ W
        · simpa only [Set.indicator_of_mem hω] using hCount ω hω
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
      _ = _ := by
        rw [lintegral_finsetSum Finset.univ (fun x _ => measurable_const.indicator (hE x))]
        simp only [lintegral_indicator_const (hE _), one_mul]
  -- A far tuple has disjoint scored balls and the conditional product law.
  let b := ENNReal.ofReal (8 * κ.toReal * u)
  have hUpper (x : X) : P (E x) ≤ b ^ (k - 1) := by
    by_cases hfar : Pairwise (fun i l => far m (x i) (x l))
    · have hm : DensityWindow (.torus L) m := by
        change m.val ≤ L.val
        exact (Nat.le_mul_of_pos_left m.val (by omega : 0 < 16 * k)).trans hL
      have hDisj : Pairwise (fun i l => Disjoint (scoredBall m (x i)) (scoredBall m (x l))) :=
        fun i l hil => h_far_disjoint m (x i) (x l) (hfar hil)
      obtain ⟨K, hMarkov, hCap, hLaw⟩ :=
        h_conditional_height_laws P c hc C hC hcap f hf η hη h₀ hh₀ t m hmt hm k x hDisj
      have hEvent : P (E x) =
          ∫⁻ ω, Measure.pi (fun i => K i (height η h₀ (t - m.val) ω))
            (closeHeights j (4 * u)) ∂P := by
        simpa [E, g, hfar] using hLaw Set.univ MeasurableSet.univ _
          (measurableSet_closeHeights j (4 * u))
      have hIntervalConstant : 2 * κ.toReal * (4 * u) = 8 * κ.toReal * u := by ring
      rw [hEvent]
      calc
        _ ≤ ∫⁻ _ : Ω, b ^ (k - 1) ∂P := by
          apply lintegral_mono
          intro ω
          let (i : Fin k) : IsMarkovKernel (K i) := hMarkov i
          have hBall := pi_closeHeights_le j (fun i => K i (height η h₀ (t - m.val) ω))
            κ hκ (fun i => hCap i _) (4 * u) (by positivity)
          simpa only [hIntervalConstant, b] using hBall
        _ = b ^ (k - 1) := by simp
    · simp [E, hfar]
  have hSumUpper : ∑ x : X, P (E x) ≤ (N : ℝ≥0∞) * b ^ (k - 1) := by
    calc
      _ ≤ ∑ _ : X, b ^ (k - 1) := Finset.sum_le_sum fun x _ => hUpper x
      _ = _ := by simp [N, nsmul_eq_mul]
  -- Cancel the tuple count, then absorb the sampling loss into the interval bound.
  have hNzero : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hScaled : a * P W ≤ b ^ (k - 1) := by
    apply (ENNReal.mul_le_mul_iff_right hNzero (ENNReal.natCast_ne_top N)).mp
    simpa only [mul_comm a (N : ℝ≥0∞), mul_assoc] using hLow.trans hSumUpper
  have hTwo : (2 : ℝ≥0∞) ^ k * a = 1 := by
    rw [show a = (2⁻¹ : ℝ≥0∞) ^ k from rfl, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow]
  have hUnscaled : P W ≤ (2 : ℝ≥0∞) ^ k * b ^ (k - 1) := by
    simpa only [← mul_assoc, hTwo, one_mul] using
      mul_le_mul_right hScaled ((2 : ℝ≥0∞) ^ k)
  have hPower : (2 : ℝ≥0∞) ^ k ≤ 4 ^ (k - 1) := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    P W ≤ (2 : ℝ≥0∞) ^ k * b ^ (k - 1) := hUnscaled
    _ ≤ 4 ^ (k - 1) * b ^ (k - 1) := mul_le_mul_left hPower _
    _ = ENNReal.ofReal ((32 * κ.toReal * u) ^ (k - 1)) := by
      rw [← mul_pow, ENNReal.ofReal_pow (by positivity)]
      congr 1
      unfold b
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring

/-- The tuple average in `low` and `thm:width#upper` bounds the small-width probability at an admissible depth. -/
theorem width_small_ball_window {Ω : Type u} [MeasurableSpace Ω]
    {D : ℕ+} {L : TorusSize} (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (η : ℕ × Sites D (.torus L) → Ω → ℝ) (hη : IIDNoise P f hf η)
    (h₀ : Ω → Sites D (.torus L) → ℝ) (hh₀ : IsIndependentInitial P η h₀)
    (k : ℕ) (hk : 2 ≤ k) (t : ℕ) (m : ℕ+) (hmt : m.val ≤ t)
    (hL : 16 * k * m.val ≤ L.val) (u : ℝ) (hu : 0 < u) :
    let κ := kappa c hc D C hC f hf m
    κ < ⊤ ∧ P {ω | widthAt η h₀ t ω ≤ u} ≤
      ENNReal.ofReal ((32 * κ.toReal * u) ^ (k - 1)) :=
  width_small_ball_window_of_deps sample_far_close far_disjoint conditional_height_laws P c hc C hC hcap f hf η hη h₀ hh₀ k hk t m hmt hL u hu

end VarianceBound.GrowthRoughness
