module

public import VarianceBound.Common.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal

namespace VarianceBound

private theorem exists_two_coordinate_minor {I : Type*} {a b : V I}
    (hab : LinearIndependent ℝ ![a, b]) :
    ∃ i j, a i * b j - a j * b i ≠ 0 := by
  classical
  have ha : a ≠ 0 := by simpa using hab.ne_zero (0 : Fin 2)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  -- If every minor vanishes, the two normals are proportional.
  by_contra! h
  have hprop : (b i) • a = (a i) • b := by
    ext j
    change b i * a j = a i * b j
    rw [mul_comm (b i)]
    exact (sub_eq_zero.mp (h i j)).symm
  exact hi (hab.eq_zero_of_pair' hprop).2

private theorem pi_fin_two_le_volume {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≤ volume) : Measure.pi (fun _ : Fin 2 => μ) ≤ volume := by
  -- Compare the two measures after identifying the pair with a binary product.
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hμe := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have hve := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  refine Measure.le_iff'.mpr fun s => ?_
  rw [← (hμe.symm e).measure_preimage_equiv s, ← (hve.symm e).measure_preimage_equiv s]
  exact Measure.le_iff'.mp (Measure.prod_mono hμ hμ) _

private theorem matrix_rectangle_mass (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (c : Fin 2 → ℝ) (h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    volume (M.mulVecLin ⁻¹' Icc c (c + ![h, k])) =
      ENNReal.ofReal (|M.det|⁻¹ * h * k) := by
  -- The matrix contributes the inverse determinant and the rectangle contributes its widths.
  have hm : Measurable M.mulVecLin := M.mulVecLin.continuous_of_finiteDimensional.measurable
  rw [← Measure.map_apply hm measurableSet_Icc, Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
    smul_apply, smul_eq_mul, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Pi.add_apply, add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one, abs_inv]
  rw [ENNReal.ofReal_mul' hk, ENNReal.ofReal_mul' hh, mul_assoc]

/-- At eq:cost and eq:stop, two strips with fixed independent normals have joint
product probability bounded by a constant times the product of their widths.
The constant is uniform over both strip centers. -/
theorem two_strips {I : Type*} [Fintype I]
    (p : ℝ → ℝ≥0∞) (hp : Measurable p) (h1 : LInt p = 1)
    (hcap : ∀ x, p x ≤ 1) (a b : V I) (hab : LinearIndependent ℝ ![a, b]) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v h k : ℝ, 0 ≤ h → 0 ≤ k →
      ((Measure.pi (fun _ : I => volume.withDensity p))
        {w | (∑ i, a i * w i) ∈ Icc u (u + h) ∧
          (∑ i, b i * w i) ∈ Icc v (v + k)}).toReal ≤ C * h * k := by
  classical
  -- Select two coordinates whose matrix is nonsingular.
  obtain ⟨i, j, hij⟩ := exists_two_coordinate_minor hab
  have hne : i ≠ j := by
    rintro rfl
    exact hij (sub_self _)
  let f : Fin 2 → I := ![i, j]
  have hf : Function.Injective f := by
    intro i₁ i₂ he
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [f, Ne.symm hne]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a i, a j; b i, b j]
  have hM : M.det ≠ 0 := by simpa [M, Matrix.det_fin_two_of] using hij
  refine ⟨|M.det|⁻¹, inv_pos.mpr (abs_pos.mpr hM), ?_⟩
  intro u v h k hh hk
  -- Split the product into the selected pair and its exterior.
  let density : PDF ℝ := ⟨p, hp, h1⟩
  let μ : Measure ℝ := volume.withDensity p
  let : IsProbabilityMeasure μ := show IsProbabilityMeasure density.law from inferInstance
  let μ₂ := Measure.pi (fun _ : Fin 2 => μ)
  let E := {q : I // q ∉ range f}
  let μE := Measure.pi (fun _ : E => μ)
  let : Fintype (range f) := Subtype.fintype (· ∈ range f)
  let e := Equiv.ofInjective f hf
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (· ∈ range f)
  let pair := MeasurableEquiv.piCongrLeft (fun _ : range f => ℝ) e
  let coordinates : V I → V (Fin 2) × V E := fun w => (pair.symm (split w).1, (split w).2)
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (· ∈ range f)
  have hpair := (measurePreserving_piCongrLeft (fun _ : range f => μ) e).symm pair
  have hcoordinates : MeasurePreserving coordinates (Measure.pi fun _ : I => μ) (μ₂.prod μE) :=
    (hpair.prod (MeasurePreserving.id μE)).comp hsplit
  let exterior (d : V I) (y : V E) : ℝ := ∑ q : E, d q * y q
  have hsum (d w : V I) :
      ∑ q, d q * w q = (d i * (coordinates w).1 0 + d j * (coordinates w).1 1) +
        exterior d (coordinates w).2 := by
    have hs := Fintype.sum_subtype_add_sum_subtype (· ∈ range f) (fun q => d q * w q)
    have hp₂ := e.sum_comp (fun q : range f => d q * w q)
    rw [← hs, ← hp₂, Fin.sum_univ_two]
    rfl
  have hrow₀ (x : V (Fin 2)) : M.mulVecLin x 0 = a i * x 0 + a j * x 1 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrow₁ (x : V (Fin 2)) : M.mulVecLin x 1 = b i * x 0 + b j * x 1 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let H : Set (V (Fin 2) × V E) :=
    ((fun z => M.mulVecLin z.1 0 + exterior a z.2) ⁻¹' Icc u (u + h)) ∩
    ((fun z => M.mulVecLin z.1 1 + exterior b z.2) ⁻¹' Icc v (v + k))
  have hH : MeasurableSet H := by
    have hm : Continuous M.mulVecLin := M.mulVecLin.continuous_of_finiteDimensional
    apply MeasurableSet.inter <;> apply measurableSet_Icc.preimage <;>
      dsimp [exterior] <;> fun_prop
  have hevent : coordinates ⁻¹' H =
      {w | (∑ q, a q * w q) ∈ Icc u (u + h) ∧
        (∑ q, b q * w q) ∈ Icc v (v + k)} := by
    ext w
    simp only [mem_preimage, H, mem_inter_iff, mem_ofPred_eq, hrow₀, hrow₁, hsum]
  -- With the exterior fixed, the two forms cut out a translated rectangle.
  have hμ : μ ≤ volume := by
    rw [← withDensity_one (μ := (volume : Measure ℝ))]
    exact withDensity_mono (Filter.Eventually.of_forall hcap)
  have hbound (y : V E) :
      μ₂ ((fun x => (x, y)) ⁻¹' H) ≤ ENNReal.ofReal (|M.det|⁻¹ * h * k) := by
    let c : Fin 2 → ℝ := ![u - exterior a y, v - exterior b y]
    have hsection : (fun x => (x, y)) ⁻¹' H = M.mulVecLin ⁻¹' Icc c (c + ![h, k]) := by
      ext x
      simp only [mem_preimage, H, mem_inter_iff, mem_Icc, Pi.le_def, Pi.add_apply,
        Fin.forall_fin_two, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨ha₁, hb₁⟩, ha₂, hb₂⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hsection]
    exact (Measure.le_iff'.mp (pi_fin_two_le_volume hμ) _).trans_eq
      (matrix_rectangle_mass M hM c h k hh hk)
  -- Integrate the uniform section bound against the exterior probability law.
  rw [← hevent]
  change ((Measure.pi fun _ : I => μ) (coordinates ⁻¹' H)).toReal ≤ _
  rw [hcoordinates.measure_preimage hH.nullMeasurableSet, Measure.prod_apply_symm hH]
  have hle : (∫⁻ y, μ₂ ((fun x => (x, y)) ⁻¹' H) ∂μE) ≤
      ENNReal.ofReal (|M.det|⁻¹ * h * k) := by
    calc
      _ ≤ ∫⁻ _ : V E, ENNReal.ofReal (|M.det|⁻¹ * h * k) ∂μE := lintegral_mono hbound
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) hh) hk))

end VarianceBound
