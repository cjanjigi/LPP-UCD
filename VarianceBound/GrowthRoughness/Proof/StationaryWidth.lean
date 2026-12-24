module

public import Mathlib.MeasureTheory.Function.L2Space
public import VarianceBound.GrowthRoughness.Frozen.Setting.HeightMeasurable
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAtEqMap
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSqCenter
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
public import VarianceBound.GrowthRoughness.Proofs.DirectedReachability
public import VarianceBound.GrowthRoughness.Proofs.RangeMoments
public import VarianceBound.GrowthRoughness.Proofs.SpanBound
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileRegularity
public import VarianceBound.GrowthRoughness.Proofs.TVTruncation
public import VarianceBound.GrowthRoughness.Frozen.Results.StationaryLaw

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

/-- The saturation moment under μ_L is finite and is the limit of the expected squared
width from each deterministic initial profile, as in `thm:stat(b)`. The hypothesis
`h_stationary_law_provider` supplies `thm:stat(a)`. -/
theorem stationary_width_provider_of_deps
    (h_stationary_law_provider : ∀ (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f),
      (∃! μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ) ∧
      (∀ μ : ProbabilityMeasure (CenteredProfile D L), IsStationary f hf μ →
        ∀ ν : ProbabilityMeasure (CenteredProfile D L),
          Tendsto (fun t => tvDist (lawAt f hf ν t).val μ.val) atTop (𝓝 0)))
    (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      ∀ g : Sites D (.torus L) → ℝ,
        ∃ hfin_t : ∀ t : ℕ, Integrable (deterministicWidthSq (D := D) (L := L) g t)
            (noiseLaw D (.torus L) f hf).val,
          Tendsto (fun t => expectedWidthSq (D := D) (L := L) f hf g t (hfin_t t))
            atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)) := by
  let P := (noiseLaw D (.torus L) f hf).val
  let : IsProbabilityMeasure P := (noiseLaw D (.torus L) f hf).property
  let q := (diameterSteps D L).val
  let R := fun z => noiseRange q (D := D) (L := L) le_rfl z ^ 2
  -- The reference range has a finite second moment, and all later blocks share its law.
  have hR : Integrable R P :=
    (noiseRange_memLp_identDistrib D L f hf q le_rfl).1.integrable_sq
  have hR₀ : ∀ᵐ z ∂P, 0 ≤ R z := ae_of_all _ fun _ => sq_nonneg _
  have hdom (g : Sites D (.torus L) → ℝ) :
      ∀ᶠ t in atTop, ∃ Rt, IdentDistrib Rt R P P ∧
        ∀ᵐ z ∂P, deterministicWidthSq g t z ≤ Rt z := by
    filter_upwards [eventually_ge_atTop q] with t ht
    refine ⟨fun z => noiseRange t ht z ^ 2,
      (noiseRange_memLp_identDistrib D L f hf t ht).2.sq, ae_of_all _ ?_⟩
    intro z
    have hspan := deterministicWidth_le_noiseRange_of_deps exists_q_path g t ht z
    have hWidthRange := hspan.1.trans hspan.2
    have hWidth₀ : 0 ≤ width (deterministicHeight g t z) := Real.sqrt_nonneg _
    exact pow_le_pow_left₀ hWidth₀ hWidthRange 2
  -- Deterministic-start squared widths are integrable at every time, including t < q.
  have hfin_t (g : Sites D (.torus L) → ℝ) (t : ℕ) :
      Integrable (deterministicWidthSq g t) P :=
    deterministicWidthSq_integrable D L f hf g t
  -- The squared width is measurable on the centered profile space.
  have hWidthMeas : Measurable (profileWidthSq (D := D) (L := L)) :=
    (widthAt_measurable (η := fun _ (_ : CenteredProfile D L) => 0)
      (fun _ => measurable_const) measurable_subtypeVal 0).pow_const 2
  have hProfileWidth₀ (a : CenteredProfile D L) : 0 ≤ profileWidthSq a := sq_nonneg _
  have hη := noiseLaw_iid D (.torus L) f hf
  have hLimit (g : Sites D (.torus L) → ℝ) :
      Integrable (profileWidthSq (D := D) (L := L)) μ.val ∧
        Tendsto (fun t => ∫ z, deterministicWidthSq g t z ∂P) atTop
          (𝓝 (∫ a, profileWidthSq a ∂μ.val)) := by
    -- Start the quotient chain at the law of the constant centered initial profile.
    have hg : IsIndependentInitial (D := D) (S := .torus L) P
        (fun i z => z i) (fun _ => g) :=
      ⟨measurable_const, indepFun_const_left g id⟩
    let ν := P.toProbabilityMeasure.map (fun _ => centerProfile g)
    let μt := lawAt f hf ν
    have hTV : Tendsto (fun t => tvDist (μt t).val μ.val) atTop (𝓝 0) :=
      (h_stationary_law_provider D L f hf).2 μ hμ ν
    -- Centering preserves the squared width, giving the observable law of the quotient chain.
    have hmap (t : ℕ) : P.map (deterministicWidthSq g t) = (μt t).val.map profileWidthSq := by
      have hHeight : Measurable (deterministicHeight g t) :=
        height_measurable (fun i => (hη.2 i).measurable) hg.1 t
      have hCentered : Measurable (centerProfile ∘ deterministicHeight g t) :=
        measurable_centerProfile.comp hHeight
      have hLaw : (μt t).val = P.map (centerProfile ∘ deterministicHeight g t) :=
        lawAt_eq_map hη hg t
      rw [hLaw, Measure.map_map hWidthMeas hCentered]
      exact congrArg P.map (funext fun z => (profileWidthSq_center (deterministicHeight g t z)).symm)
    -- Bounded truncations under TV and the common tail bound give the finite moment limit.
    exact integral_tendsto_of_tv_tail P μt μ hTV profileWidthSq hWidthMeas hProfileWidth₀
      (deterministicWidthSq g) (hfin_t g) hmap R hR hR₀ (hdom g)
  -- Expose the stationary integrability witness before forming the saturation width.
  have hfin := (hLimit 0).1
  have hSat : saturationWidth μ hμ hfin ^ 2 = ∫ a, profileWidthSq a ∂μ.val :=
    Real.sq_sqrt (integral_nonneg hProfileWidth₀)
  refine ⟨hfin, fun g => ⟨hfin_t g, ?_⟩⟩
  rw [hSat]
  exact (hLimit g).2

/-- The saturation moment is finite and is the limit of deterministic-start expected squared widths, as in `thm:stat(b)`. -/
theorem stationary_width_provider (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      ∀ g : Sites D (.torus L) → ℝ,
        ∃ hfin_t : ∀ t : ℕ, Integrable (deterministicWidthSq (D := D) (L := L) g t)
            (noiseLaw D (.torus L) f hf).val,
          Tendsto (fun t => expectedWidthSq (D := D) (L := L) f hf g t (hfin_t t))
            atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)) :=
  stationary_width_provider_of_deps VarianceBound.GrowthRoughness.stationary_law D L f hf μ hμ

end VarianceBound.GrowthRoughness
