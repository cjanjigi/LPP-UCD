module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.Subtype
public import Mathlib.Tactic.ToAdditive

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The admissible substrates for a positive m-step density bound in `thm:density`. -/
def DensityWindow (S : Substrate) (m : ℕ+) : Prop :=
  match S with
  | .infinite => True
  | .torus L => (m : ℕ) ≤ L.val

end VarianceBound.GrowthRoughness
