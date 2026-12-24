module

public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi
import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable
import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicWidthSqIdentDistrib
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Proofs.FlatWidthLimit

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

universe u

/-- For the proof of `thm:growth`, the supplied constant of `cor:moments`
bounds the flat torus RMS when the side length is at least both 32 and the time. -/
private theorem flat_rms_lower (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (L : TorusSize) (hL32 : 32 ≤ L.val) (hLt : t ≤ L.val)
    (hfin : Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
      (noiseLaw D (.torus L) f hf).val) :
    widthLowerBound c hc D cD hcD f hf t ht ≤
      Real.sqrt (expectedWidthSq (L := L) f hf 0 t hfin) := by
  -- Realize canonical torus noise in the universe of the supplied moment constant.
  let A := ℕ × Sites D (.torus L) → ℝ
  let Q := (noiseLaw D (.torus L) f hf).val
  let : IsProbabilityMeasure Q := (noiseLaw D (.torus L) f hf).property
  let e : ULift.{u} A ≃ᵐ A := MeasurableEquiv.ulift
  let P := Q.map e.symm
  let : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hPQ : P.map e = Q := e.map_map_symm
  let η (i : ℕ × Sites D (.torus L)) (z : ULift.{u} A) := e z i
  have hEval (i : ℕ × Sites D (.torus L)) : Measurable (η i) :=
    (measurable_pi_apply i).comp e.measurable
  -- The lift preserves the coordinate laws and the joint product law.
  have hη : IIDNoise P f hf η := by
    have hBase := noiseLaw_iid D (.torus L) f hf
    have hCoord (i : ℕ × Sites D (.torus L)) :
        P.map (η i) = Q.map (fun z : A => z i) := by
      change P.map ((fun z : A => z i) ∘ e) = _
      rw [← Measure.map_map (measurable_pi_apply i) e.measurable, hPQ]
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hEval).2 ?_,
      fun i => ⟨hEval i, (hCoord i).trans (hBase.2 i).map_eq⟩⟩
    simp_rw [hCoord]
    have hProd := hBase.1.map_fun_eq_infinitePi_map fun i => (hBase.2 i).measurable
    change Q.map id = _ at hProd
    rw [Measure.map_id] at hProd
    exact hPQ.trans hProd
  -- For the flat start, transfer finiteness and the expectation of squared width.
  let h₀ := fun _ : ULift.{u} A => (0 : Sites D (.torus L) → ℝ)
  have hh₀ : IsIndependentInitial P η h₀ := ⟨measurable_const, indepFun_const_left _ _⟩
  have hW := widthAt_measurable hEval hh₀.1 t
  have hLaw := deterministicWidthSq_identDistrib hη (0 : Sites D (.torus L) → ℝ) t
  have hW₂ := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).2
    (hLaw.integrable_iff.mpr hfin)
  have hLower := (hMoment f hf L hL32 t ht _ P η hη h₀ hh₀).2.2 hW₂
  simp only [min_eq_left hLt, rmsWidth] at hLower
  change widthLowerBound c hc D cD hcD f hf t ht ≤
    Real.sqrt (∫ z, deterministicWidthSq (D := D) (L := L) 0 t z ∂Q)
  rw [← hLaw.integral_eq]
  exact hLower

section

-- Resolve the real topology before elaborating the nested flat-limit hypothesis.
local notation (priority := high) "𝓝" =>
  (@nhds ℝ Real.pseudoMetricSpace.toUniformSpace.toTopologicalSpace)

set_option linter.unusedVariables false in
/-- In `thm:growth`, the flat-profile limit is the infinite-origin variance by
`flat_width_tendsto_variance`. This
passes the flat torus RMS bound from the supplied `IsMomentConstant` to this limit. -/
theorem growth_provider_of_deps
    (h_flat_width_tendsto_variance : ∀ (D : ℕ+) (f : ℝ → ℝ)
      (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t),
      let P := (noiseLaw D .infinite f hf).val
      let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
      ∃ (_h₂ : MemLp X 2 P)
        (hfin : ∀ L : TorusSize, Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
          (noiseLaw D (.torus L) f hf).val),
        Tendsto (fun L : TorusSize => expectedWidthSq (L := L) f hf 0 t (hfin L))
          atTop (𝓝 (variance X P)))
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (w : ℝ) (_hw : IsGrowthWidth D f hf t ht w) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ _hX : MemLp X 2 P,
      w ^ 2 = variance X P ∧ widthLowerBound c hc D cD hcD f hf t ht ≤ w := by
  let : Nonempty TorusSize := ⟨⟨2, le_rfl⟩⟩
  -- The two limits in wt concern the same expectation sequence.
  obtain ⟨h₂, hfin, hVarianceLimit⟩ := h_flat_width_tendsto_variance D f hf t ht
  obtain ⟨hwNonneg, _, hwLimit⟩ := _hw
  have hVariance := tendsto_nhds_unique hwLimit hVarianceLimit
  -- Square root sends the squared-width limit to the supplied nonnegative width.
  have hRmsLimit : Tendsto
      (fun L : TorusSize => Real.sqrt (expectedWidthSq f hf 0 t (hfin L)))
      atTop (𝓝 w) := by
    simpa only [Function.comp_def, Real.sqrt_sq hwNonneg] using
      (Real.continuous_sqrt.tendsto (w ^ 2)).comp hwLimit
  -- The bound holds eventually with the same moment constant and fixed time.
  refine ⟨h₂, hVariance, ge_of_tendsto hRmsLimit ?_⟩
  filter_upwards [eventually_ge_atTop (⟨max 32 t, by omega⟩ : TorusSize)] with L hL
  exact flat_rms_lower c hc D cD hcD _hMoment f hf t ht L
    ((le_max_left 32 t).trans hL) ((le_max_right 32 t).trans hL) (hfin L)

/-- In `thm:growth`, the flat-profile limit is the one-site height variance on ℤ^D,
and w(t) satisfies the lower bound with the c_D of `cor:moments`. -/
theorem growth_provider (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (w : ℝ) (_hw : IsGrowthWidth D f hf t ht w) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ _hX : MemLp X 2 P,
      w ^ 2 = variance X P ∧ widthLowerBound c hc D cD hcD f hf t ht ≤ w := by
  exact growth_provider_of_deps flat_width_tendsto_variance c hc _hDensity D cD hcD
    _hMoment f hf t ht w _hw

end

end VarianceBound.GrowthRoughness
