module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The exponent a_D = c/(D+1)² in `aD`, using the variance-note exponent at d = D+1. -/
noncomputable abbrev aD (c : ℝ) (_hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+) : ℝ :=
  decayExponent c ((D : ℕ) + 1) (Nat.succ_le_succ D.property)

end VarianceBound.GrowthRoughness
