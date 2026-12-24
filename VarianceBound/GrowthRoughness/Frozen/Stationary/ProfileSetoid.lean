module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The relation defining ℝ^Λ_L / ℝ1 in `thm:stat`: two profiles differ by a constant. -/
def profileSetoid (D : ℕ+) (L : TorusSize) : Setoid (Sites D (.torus L) → ℝ) where
  r h g := ∃ b : ℝ, ∀ x, h x = g x + b
  iseqv := ⟨fun h => ⟨0, fun x => (add_zero (h x)).symm⟩,
    fun ⟨b, hb⟩ => ⟨-b, fun x => by linarith [hb x]⟩,
    fun ⟨b, hb⟩ ⟨a, ha⟩ => ⟨a + b, fun x => by linarith [hb x, ha x]⟩⟩

end VarianceBound.GrowthRoughness
