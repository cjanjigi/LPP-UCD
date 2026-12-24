module

import VarianceBound.Proof.GeneralDensity
public import VarianceBound.Common.Final
public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import VarianceBound.Fluctuation.Model.Normalization

@[expose] public section

open scoped NNReal

namespace VarianceBound.Fluctuation

universe u

/-- Obtain the density bound of `thm:lc` from `normalized_density` by applying `denormalize` (`sec:lc`). -/
theorem lc_provider_of_deps
    (h_normalized_density :
      ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, NormalizedBound.{u} c d hd C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, DensityBound.{u} c d hd C := by
  -- Take the absolute exponent from the normalized estimate for all lengths.
  obtain ⟨c, hc, hForDimension⟩ := h_normalized_density
  refine ⟨c, hc, ?_⟩
  intro d hd
  obtain ⟨C, hNormalized⟩ := hForDimension d hd
  -- Undo the normalization with the same exponent and dimension-dependent constant.
  have hDensity := denormalize c d hd C hNormalized
  exact ⟨C, hDensity⟩

/-- The passage-time density satisfies the polynomial upper bound of `thm:lc`. -/
theorem lc_provider :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, DensityBound.{u} c d hd C := by
  exact lc_provider_of_deps normalized_density

end VarianceBound.Fluctuation
