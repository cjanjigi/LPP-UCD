module

public import VarianceBound.Fluctuation.Frozen.Setting.PathsTo
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace VarianceBound.Fluctuation

noncomputable section

/-- The last-passage time G(x,y) in `G`, on coordinatewise ordered pairs of sites. -/
noncomputable def G {Ω : Type*} {d : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (x y : Vertex d) (hxy : x ≤ y) (a : Ω) : ℝ :=
  ⨆ π : PathsTo x y hxy, pathWeight ω π.val a

end

end VarianceBound.Fluctuation
