module

public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace VarianceBound.Fluctuation

noncomputable section

/-- The weight sum of π in `G` and `F-reward`, including the start and excluding the end. -/
noncomputable def pathWeight {Ω : Type*} {d n : ℕ} {x : Vertex d}
    (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (π : Path x n) (a : Ω) : ℝ :=
  ∑ j : Fin n, ω (π.vertex j.castSucc) a

end

end VarianceBound.Fluctuation
