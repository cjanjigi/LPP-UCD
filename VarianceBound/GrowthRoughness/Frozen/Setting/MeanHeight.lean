module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The spatial average h̄ on Λ_L in `width`. -/
noncomputable def meanHeight {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) : ℝ :=
  letI : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  (∑ x, h x) / (L.val : ℝ) ^ (D : ℕ)

end VarianceBound.GrowthRoughness
