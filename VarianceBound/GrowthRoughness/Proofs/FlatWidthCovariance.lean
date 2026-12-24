module

public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Proofs.WidthPairs
public import VarianceBound.GrowthRoughness.Proofs.FlatHeightLaw
public import VarianceBound.GrowthRoughness.Proofs.HeightMoments
public import VarianceBound.GrowthRoughness.Proofs.FlatLocality

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

private theorem covariance_le_common_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {σ2 : ℝ}
    (hvarX : variance X P = σ2) (hvarY : variance Y P = σ2) :
    covariance X Y P ≤ σ2 := by
  -- Center both variables and represent them in the real L² space.
  let center (Z : Ω → ℝ) : Ω → ℝ := fun ω => Z ω - ∫ a, Z a ∂P
  have hcenter (Z : Ω → ℝ) (hZ : MemLp Z 2 P) : MemLp (center Z) 2 P :=
    hZ.sub (memLp_const _)
  let Z₂ (Z : Ω → ℝ) (hZ : MemLp Z 2 P) := (hcenter Z hZ).toLp (center Z)
  have hinner (U V : Ω → ℝ) (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
      ⟪Z₂ U hU, Z₂ V hV⟫_ℝ = covariance U V P := by
    rw [L2.inner_def, covariance]
    apply integral_congr_ae
    filter_upwards [(hcenter U hU).coeFn_toLp, (hcenter V hV).coeFn_toLp] with ω hUω hVω
    change ⟪(Z₂ U hU) ω, (Z₂ V hV) ω⟫_ℝ = _
    rw [show (Z₂ U hU) ω = center U ω from hUω,
      show (Z₂ V hV) ω = center V ω from hVω, Real.inner_apply]
  -- The centered L² norms are the square roots of the one-site variances.
  have hnorm (Z : Ω → ℝ) (hZ : MemLp Z 2 P) :
      ‖Z₂ Z hZ‖ = Real.sqrt (variance Z P) := by
    have hsq : ‖Z₂ Z hZ‖ ^ 2 = variance Z P := by
      rw [← real_inner_self_eq_norm_sq, hinner Z Z hZ hZ, covariance_self hZ.aemeasurable]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  -- Cauchy–Schwarz bounds the covariance by the common variance.
  have hσ2 : 0 ≤ σ2 := hvarX ▸ variance_nonneg X P
  rw [← hinner X Y hX hY]
  calc
    _ ≤ ‖Z₂ X hX‖ * ‖Z₂ Y hY‖ := real_inner_le_norm _ _
    _ = σ2 := by
      rw [hnorm X hX, hnorm Y hY, hvarX, hvarY, ← pow_two, Real.sq_sqrt hσ2]

-- The premise names inside the dependency types are fixed by the interfaces.
set_option linter.unusedVariables false in
/-- The covariance estimate in `thm:growth#covariance` bounds the error in the expected
squared width. The inputs are `flat_height_identDistrib`,
`deterministicHeight_memLp` and `deterministicWidthSq_integrable`,
and `flat_height_locality`. -/
theorem flat_width_variance_error_of_deps
    (h_flat_height_identDistrib : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
      (hL : 2 * t ≤ L.val) (x : Sites D (.torus L)),
      IdentDistrib (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z x)
        (fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0)
        (noiseLaw D (.torus L) f hf).val (noiseLaw D .infinite f hf).val)
    (h_deterministicHeight_memLp : ∀ (D : ℕ+) (S : Substrate)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D S → ℝ) (t : ℕ) (x : Sites D S),
      MemLp (fun z => deterministicHeight g t z x) 2 (noiseLaw D S f hf).val)
    (h_deterministicWidthSq_integrable : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (g : Sites D (.torus L) → ℝ) (t : ℕ),
      Integrable (deterministicWidthSq g t) (noiseLaw D (.torus L) f hf).val)
    (h_flat_height_locality : ∀ (D : ℕ+) (L : TorusSize)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
      (x : Sites D (.torus L)),
      ∃ bad : Finset (Sites D (.torus L)), bad.card ≤ (4 * t) ^ D.val ∧
        ∀ y, y ∉ bad →
          IndepFun (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z x)
            (fun z => deterministicHeight (D := D) (S := .torus L) 0 t z y)
            (noiseLaw D (.torus L) f hf).val)
    (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) (hL : 2 * t ≤ L.val) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ (_h₂ : MemLp X 2 P)
      (hfin : Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
        (noiseLaw D (.torus L) f hf).val),
      let e := variance X P - expectedWidthSq (L := L) f hf 0 t hfin
      0 ≤ e ∧ e ≤ (4 * (t : ℝ)) ^ D.val * variance X P / (L.val : ℝ) ^ D.val := by
  classical
  intro P X
  let Q := (noiseLaw D (.torus L) f hf).val
  let _ : IsProbabilityMeasure Q := (noiseLaw D (.torus L) f hf).prop
  let Y := fun (x : Sites D (.torus L)) z =>
    deterministicHeight (D := D) (S := .torus L) 0 t z x
  let σ2 := variance X P
  -- Use the deterministic flat start for all moment witnesses and law transfers.
  have h₂ : MemLp X 2 P := h_deterministicHeight_memLp D .infinite f hf 0 t 0
  have hY (x : Sites D (.torus L)) : MemLp (Y x) 2 Q :=
    h_deterministicHeight_memLp D (.torus L) f hf 0 t x
  have hfin := h_deterministicWidthSq_integrable D L f hf 0 t
  refine ⟨h₂, hfin, ?_⟩
  have hlaw (x : Sites D (.torus L)) : IdentDistrib (Y x) X Q P :=
    h_flat_height_identDistrib D L f hf t ht hL x
  have hmean (x : Sites D (.torus L)) : (∫ z, Y x z ∂Q) = ∫ z, X z ∂P :=
    (hlaw x).integral_eq
  have hvar (x : Sites D (.torus L)) : variance (Y x) Q = σ2 :=
    (hlaw x).variance_eq
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  let N : ℝ := (L.val : ℝ) ^ D.val
  have hN : 0 < N := by
    have hpos : 0 < L.val := by have := L.property; omega
    dsimp [N]
    positivity
  have hcard : (Fintype.card (Sites D (.torus L)) : ℝ) = N := by
    change (Fintype.card (Fin D.val → ZMod L.val) : ℝ) = (L.val : ℝ) ^ D.val
    rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
  let C := fun x y => covariance (Y x) (Y y) Q
  let A := fun z => meanHeight (D := D) (L := L) (deterministicHeight 0 t z)
  -- Expand the spatial-mean variance by bilinearity of covariance.
  have hsum : MemLp (fun z => ∑ x, Y x z) 2 Q :=
    memLp_finsetSum Finset.univ fun x _ => hY x
  have hvarMean : variance A Q = (∑ x, ∑ y, C x y) / N ^ 2 := by
    have hsumFun : (fun z => ∑ x, Y x z) = ∑ x, Y x :=
      funext fun z => by rw [Finset.sum_apply]
    change variance (fun z => (∑ x, Y x z) / N) Q = _
    simp_rw [div_eq_inv_mul]
    rw [variance_const_mul, ← covariance_self hsum.aemeasurable, hsumFun,
      covariance_sum_sum hY hY, inv_pow]
  -- The common one-site mean makes every pair difference have mean zero.
  have hpair (x y : Sites D (.torus L)) :
      (∫ z, (Y x z - Y y z) ^ 2 ∂Q) = 2 * σ2 - 2 * C x y := by
    have hzero : (∫ z, Y x z - Y y z ∂Q) = 0 := by
      rw [integral_sub ((hY x).integrable one_le_two) ((hY y).integrable one_le_two),
        hmean x, hmean y, sub_self]
    rw [← variance_of_integral_eq_zero (X := fun z => Y x z - Y y z)
      ((hY x).sub (hY y)).aemeasurable hzero,
      variance_fun_sub (hY x) (hY y), hvar x, hvar y]
    change σ2 - 2 * C x y + σ2 = _
    ring
  -- Apply the ordered-pair width identity and integrate the finite sums.
  have hwidth z : deterministicWidthSq (D := D) (L := L) 0 t z =
      (∑ x, ∑ y, (Y x z - Y y z) ^ 2) / (2 * N ^ 2) := by
    rw [deterministicWidthSq, width, Real.sq_sqrt]
    · exact widthSq_eq_pairs _
    · unfold widthSq
      positivity
  have hwidthMean : expectedWidthSq (L := L) f hf 0 t hfin = σ2 - variance A Q := by
    change (∫ z, deterministicWidthSq 0 t z ∂Q) = _
    have hpairInt (x y : Sites D (.torus L)) :
        Integrable (fun z => (Y x z - Y y z) ^ 2) Q := ((hY x).sub (hY y)).integrable_sq
    have hinnerSum (x : Sites D (.torus L)) :
        (∫ z, ∑ y, (Y x z - Y y z) ^ 2 ∂Q) = ∑ y, (2 * σ2 - 2 * C x y) := by
      rw [integral_finsetSum Finset.univ (fun y _ => hpairInt x y)]
      simp_rw [hpair]
    simp_rw [hwidth]
    rw [integral_div, integral_finsetSum, hvarMean]
    · simp_rw [hinnerSum]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, ← Finset.mul_sum]
      field_simp [hN.ne']
    · exact fun x _ => integrable_finsetSum Finset.univ fun y _ => hpairInt x y
  have herr : σ2 - expectedWidthSq (L := L) f hf 0 t hfin = variance A Q := by
    rw [hwidthMean, sub_sub_cancel]
  change 0 ≤ σ2 - expectedWidthSq (L := L) f hf 0 t hfin ∧
    σ2 - expectedWidthSq (L := L) f hf 0 t hfin ≤ (4 * (t : ℝ)) ^ D.val * σ2 / N
  rw [herr]
  refine ⟨variance_nonneg _ _, ?_⟩
  -- Locality removes all covariances outside the bounded set in each row.
  have hrow (x : Sites D (.torus L)) :
      (∑ y, C x y) ≤ (4 * (t : ℝ)) ^ D.val * σ2 := by
    obtain ⟨bad, hbad, hindep⟩ := h_flat_height_locality D L f hf t ht x
    have hbadReal : (bad.card : ℝ) ≤ (4 * (t : ℝ)) ^ D.val := by exact_mod_cast hbad
    calc
      (∑ y, C x y) = ∑ y ∈ bad, C x y := by
        symm
        exact Finset.sum_subset (Finset.subset_univ bad) fun y _ hy =>
          (hindep y hy).covariance_eq_zero (hY x) (hY y)
      _ ≤ ∑ _y ∈ bad, σ2 :=
        Finset.sum_le_sum fun y _ => covariance_le_common_variance (hY x) (hY y) (hvar x) (hvar y)
      _ = (bad.card : ℝ) * σ2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (t : ℝ)) ^ D.val * σ2 :=
        mul_le_mul_of_nonneg_right hbadReal (variance_nonneg X P)
  -- Sum the row bounds and cancel one factor of the torus cardinality.
  have htotal : (∑ x, ∑ y, C x y) ≤ N * ((4 * (t : ℝ)) ^ D.val * σ2) := calc
    _ ≤ ∑ _x : Sites D (.torus L), (4 * (t : ℝ)) ^ D.val * σ2 :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [hvarMean]
  calc
    _ ≤ N * ((4 * (t : ℝ)) ^ D.val * σ2) / N ^ 2 :=
      div_le_div_of_nonneg_right htotal (sq_nonneg N)
    _ = _ := by field_simp [hN.ne']

/-- The covariance estimate in `thm:growth#covariance` bounds the error in the expected squared width. -/
theorem flat_width_variance_error (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t) (hL : 2 * t ≤ L.val) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ (_h₂ : MemLp X 2 P)
      (hfin : Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
        (noiseLaw D (.torus L) f hf).val),
      let e := variance X P - expectedWidthSq (L := L) f hf 0 t hfin
      0 ≤ e ∧ e ≤ (4 * (t : ℝ)) ^ D.val * variance X P / (L.val : ℝ) ^ D.val := by
  exact flat_width_variance_error_of_deps flat_height_identDistrib deterministicHeight_memLp
    deterministicWidthSq_integrable flat_height_locality D L f hf t ht hL

end VarianceBound.GrowthRoughness
