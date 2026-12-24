module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The common lower bound for Var G_z and Var F in `lc-var`, with M = ‖f‖∞
finite and positive. -/
noncomputable def varianceLowerBound (C : ℝ≥0) (M : ℝ≥0∞) (α : ℝ) (n : ℕ)
    (_hn : 1 ≤ n) (_hC : 0 < C) (_hM : 0 < M) (_hMfinite : M < ⊤) : ℝ :=
  (n : ℝ) ^ (((2 : ℕ) : ℝ) * α) / (((12 : ℕ) : ℝ) * (C : ℝ)^2 * M.toReal^2)

end VarianceBound.Fluctuation
