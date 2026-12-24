module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The representative h − h(0) of a profile modulo constants in `thm:stat`. -/
def centerProfile {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    CenteredProfile D L :=
  ⟨fun x => h x - h 0, sub_self _⟩

end VarianceBound.GrowthRoughness
