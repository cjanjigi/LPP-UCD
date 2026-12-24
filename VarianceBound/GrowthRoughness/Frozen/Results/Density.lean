module

public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
import VarianceBound.GrowthRoughness.Proof.Density

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The absolute exponent numerator c and dimension-dependent finite cap constant C_D
of `thm:density` for A₊. -/
theorem density :
    ∃ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1),
      ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C :=
by exact VarianceBound.GrowthRoughness.density_provider

end VarianceBound.GrowthRoughness
