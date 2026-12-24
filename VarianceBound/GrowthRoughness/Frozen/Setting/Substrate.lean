module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import Mathlib.Tactic.Attr.Core

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The two kinds of substrate Λ in `sec:results`. -/
inductive Substrate where
  | infinite
  | torus (L : TorusSize)

end VarianceBound.GrowthRoughness
