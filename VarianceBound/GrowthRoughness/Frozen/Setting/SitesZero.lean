module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The origin of Λ in `steps`. -/
instance sitesZero (D : ℕ+) (S : Substrate) : Zero (Sites D S) :=
  match S with
  | .infinite => inferInstanceAs (Zero (Fin (D : ℕ) → ℤ))
  | .torus L => inferInstanceAs (Zero (Fin (D : ℕ) → ZMod (L : ℕ)))

end VarianceBound.GrowthRoughness
