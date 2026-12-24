module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The squared width is the square of the width in `lem:sample`. -/
theorem sample_width_sq {D : ℕ+} {L : TorusSize} (g : Sites D (.torus L) → ℝ) :
    width g ^ 2 = widthSq g := by
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  have hnonneg : 0 ≤ widthSq g := by
    unfold widthSq
    positivity
  exact Real.sq_sqrt hnonneg

end VarianceBound.GrowthRoughness
