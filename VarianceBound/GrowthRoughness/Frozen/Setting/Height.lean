module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Update

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The height profile h_t in `rec` from initial profile h₀ and noise η. -/
noncomputable def height {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : (ℕ × Sites D S) → Ω → ℝ) (h₀ : Ω → Sites D S → ℝ) : ℕ → Ω → Sites D S → ℝ
  | 0 => h₀
  | t + 1 => fun ω => update (D := D) (S := S) (height (D := D) (S := S) η h₀ t ω) (fun x => η (t, x) ω)

end VarianceBound.GrowthRoughness
