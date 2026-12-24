module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth
public import Mathlib.Probability.Moments.Variance
public import VarianceBound.GrowthRoughness.Proofs.FlatWidthLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness
open VarianceBound.Fluctuation

-- Mark the local bindings as nondependent, as in the elaborated flat-limit interface.
set_option linter.unusedVariables false in
/-- The unique nonnegative growth width in `wt`, using the variance limit
`thm:growth#limit` supplied by `flat_width_tendsto_variance`. -/
theorem growth_width_exists_unique_provider_of_deps
    (h_flat_width_tendsto_variance : ∀ (D : ℕ+) (f : ℝ → ℝ)
      (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t),
      let +nondep P := (noiseLaw D .infinite f hf).val
      let +nondep X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
      ∃ (_h₂ : MemLp X 2 P)
        (hfin : ∀ L : TorusSize, Integrable (deterministicWidthSq (D := D) (L := L) 0 t)
          (noiseLaw D (.torus L) f hf).val),
        Tendsto (fun L : TorusSize => expectedWidthSq (L := L) f hf 0 t (hfin L))
          atTop (𝓝 (variance X P)))
    (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃! w : ℝ, IsGrowthWidth D f hf t ht w := by
  -- At fixed t, the flat limit gives the one-site variance and all-torus integrability.
  obtain ⟨_h₂, hfin, hlim⟩ := h_flat_width_tendsto_variance D f hf t ht
  let P := (noiseLaw D .infinite f hf).val
  let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
  let σSq := variance X P
  have hσSq : 0 ≤ σSq := variance_nonneg X P
  -- The nonnegative square root realizes the limiting width.
  have hrootSq : (Real.sqrt σSq) ^ 2 = σSq := Real.sq_sqrt hσSq
  refine ⟨Real.sqrt σSq, ⟨Real.sqrt_nonneg σSq, hfin, ?_⟩, ?_⟩
  · rw [hrootSq]
    exact hlim
  · intro w hw
    obtain ⟨hw₀, _hfin', hwlim⟩ := hw
    -- Side length two inhabits the linearly ordered torus sizes, so atTop is nontrivial.
    let : Nonempty TorusSize := ⟨⟨2, le_rfl⟩⟩
    -- Proof irrelevance identifies the expectations in the two limits.
    have hwSq : w ^ 2 = σSq := tendsto_nhds_unique hwlim hlim
    -- Equal squares determine equal nonnegative roots.
    exact (sq_eq_sq₀ hw₀ (Real.sqrt_nonneg σSq)).mp (hwSq.trans hrootSq.symm)

/-- For fixed positive t, `wt` defines the unique nonnegative growth width. -/
theorem growth_width_exists_unique_provider (D : ℕ+) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃! w : ℝ, IsGrowthWidth D f hf t ht w := by
  exact growth_width_exists_unique_provider_of_deps flat_width_tendsto_variance D f hf t ht

end VarianceBound.GrowthRoughness
