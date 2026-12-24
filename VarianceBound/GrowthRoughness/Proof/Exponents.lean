module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.AD
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthLowerBound
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthProbabilityBound
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidthFamily
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LowerGrowthExponent
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LowerRoughnessExponent
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
public import VarianceBound.GrowthRoughness.Proofs.GeometryDefs
public import VarianceBound.GrowthRoughness.Proofs.LogLowerLimit
public import VarianceBound.GrowthRoughness.Proof.WidthMoments
public import VarianceBound.GrowthRoughness.Proof.Growth
public import VarianceBound.GrowthRoughness.Proof.StationaryLowerBound

@[expose] public section

namespace VarianceBound.GrowthRoughness
open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology
universe u

section

-- Resolve numeral powers over ℕ before elaborating the nested growth hypothesis.
local macro (priority := high) x:term:81 " ^ " n:num : term => do
  let exponent : Lean.TSyntax `term := ⟨n.raw⟩
  `(HPow.hPow $x ($exponent : ℕ))

set_option linter.unusedVariables false in
/-- The exponent bounds of `cor:exps`, assuming `width_moments_provider`, `growth_provider`, and
`stationary_lower_bound_provider`. -/
theorem exponents_provider_of_deps
    (h_width_moments_provider : ∀ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
      (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+),
      ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD)
    (h_growth_provider : ∀ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
      (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
      (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
      (w : ℝ) (_hw : IsGrowthWidth D f hf t ht w),
      let P := (noiseLaw D .infinite f hf).val
      let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
      ∃ _hX : MemLp X 2 P,
        w ^ 2 = variance X P ∧ widthLowerBound c hc D cD hcD f hf t ht ≤ w)
    (h_stationary_lower_bound_provider : ∀ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
      (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
      (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
      (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
      (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ),
      ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
        widthLowerBound c hc D cD hcD f hf L.val (by omega) ≤
          saturationWidth μ hμ hfin)
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (w : {t : ℕ // 2 ≤ t} → ℝ)
    (hw : IsGrowthWidthFamily D f hf w)
    (μ : (L : {L : TorusSize // 32 ≤ L.val}) → ProbabilityMeasure (CenteredProfile D L.val))
    (hμ : ∀ L, IsStationary f hf (μ L)) :
    ∃ (hwPos : ∀ t, 0 < w t)
      (hfin : ∀ L, Integrable (profileWidthSq (D := D) (L := L.val)) (μ L).val),
      let sat (L : {L : TorusSize // 32 ≤ L.val}) :=
        saturationWidth (D := D) (L := L.val) (f := f) (hf := hf) (μ L) (hμ L) (hfin L)
      ∃ hsPos : ∀ L, 0 < sat L,
        (aD c hc D : EReal) ≤ lowerGrowthExponent (D := D) (f := f) (hf := hf) w hw hwPos ∧
        (aD c hc D : EReal) ≤ lowerRoughnessExponent (D := D) (f := f) (hf := hf) μ hμ hfin hsPos ∧
        0 < aD c hc D := by
  -- Fix the same moment witness for the two bounds.
  obtain ⟨cD, hcD, hMoment⟩ := h_width_moments_provider c hc _hDensity D
  have hN := width_moments_density_norm_pos hf
  let A := cD * (densityNorm (ENNReal.ofReal ∘ f)).toReal⁻¹
  have hA : 0 < A := mul_pos hcD (inv_pos.mpr hN)
  have hGrowth (t : {t : ℕ // 2 ≤ t}) : A * (t.val : ℝ) ^ aD c hc D ≤ w t := by
    have h := (h_growth_provider c hc _hDensity D cD hcD hMoment f hf t.val (by omega) (w t) (hw t)).choose_spec.2
    exact h
  have hwPos : ∀ t, 0 < w t := by
    intro t
    exact lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < t.val by omega)) _)) (hGrowth t)
  -- The stationary lower bound provides its integrability witness at each size.
  have hStat := fun L : {L : TorusSize // 32 ≤ L.val} =>
    h_stationary_lower_bound_provider c hc _hDensity D cD hcD hMoment L.val L.property f hf (μ L) (hμ L)
  choose hfin hLower using hStat
  have hsPos : ∀ L, 0 < saturationWidth (μ L) (hμ L) (hfin L) := by
    intro L
    exact lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < L.val.val by have := L.property; omega)) _)) (hLower L)
  have : Nonempty {t : ℕ // 2 ≤ t} := ⟨⟨2, le_rfl⟩⟩
  have : Nonempty {L : TorusSize // 32 ≤ L.val} := ⟨⟨⟨32, by omega⟩, le_rfl⟩⟩
  have hGrowthIndex : Tendsto (fun t : {t : ℕ // 2 ≤ t} => t.val) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact eventually_atTop.2 ⟨⟨max n 2, by omega⟩, fun t ht => le_trans (le_max_left _ _) ht⟩
  have hTorusIndex : Tendsto (fun L : {L : TorusSize // 32 ≤ L.val} => L.val.val) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact eventually_atTop.2 ⟨⟨⟨max n 32, by omega⟩, le_max_right n 32⟩, fun L hL => le_trans (le_max_left _ _) hL⟩
  refine ⟨hwPos, hfin, hsPos, ?_, ?_, ?_⟩
  · -- Take logarithms along the cofinal growth indices.
    exact le_liminf_logWidthRatio (fun t : {t : ℕ // 2 ≤ t} => t.val) (fun t => t.property) hGrowthIndex w hwPos (aD c hc D) A hA (Filter.Eventually.of_forall hGrowth)
  · -- Take logarithms along the cofinal torus sizes.
    exact le_liminf_logWidthRatio (fun L : {L : TorusSize // 32 ≤ L.val} => L.val.val) (fun L => by have := L.property; omega) hTorusIndex _ hsPos (aD c hc D) A hA (Filter.Eventually.of_forall hLower)
  · -- The exponent is positive because c and D + 1 are positive.
    dsimp [aD, decayExponent]
    have hcpos : 0 < c := hc.1
    have hd : (0 : ℝ) < ((D : ℕ) + 1 : ℕ) := by exact_mod_cast (show 0 < (D : ℕ) + 1 by omega)
    positivity

end

/-- The growth and roughness exponent bounds of `cor:exps`. -/
theorem exponents_provider (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (w : {t : ℕ // 2 ≤ t} → ℝ)
    (hw : IsGrowthWidthFamily D f hf w)
    (μ : (L : {L : TorusSize // 32 ≤ L.val}) → ProbabilityMeasure (CenteredProfile D L.val))
    (hμ : ∀ L, IsStationary f hf (μ L)) :
    ∃ (hwPos : ∀ t, 0 < w t)
      (hfin : ∀ L, Integrable (profileWidthSq (D := D) (L := L.val)) (μ L).val),
      let sat (L : {L : TorusSize // 32 ≤ L.val}) :=
        saturationWidth (D := D) (L := L.val) (f := f) (hf := hf) (μ L) (hμ L) (hfin L)
      ∃ hsPos : ∀ L, 0 < sat L,
        (aD c hc D : EReal) ≤ lowerGrowthExponent (D := D) (f := f) (hf := hf) w hw hwPos ∧
        (aD c hc D : EReal) ≤ lowerRoughnessExponent (D := D) (f := f) (hf := hf) μ hμ hfin hsPos ∧
        0 < aD c hc D := by
  exact exponents_provider_of_deps width_moments_provider growth_provider
    stationary_lower_bound_provider c hc _hDensity D f hf w hw μ hμ

end VarianceBound.GrowthRoughness
